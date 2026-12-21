use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

use oxc::allocator::Allocator;
use oxc::ast::ast::{ImportDeclaration, ImportDeclarationSpecifier, ModuleExportName};
use oxc::parser::Parser;
use oxc::span::SourceType;
use tla_core::{Symbol, intern, intern_label};
use tla_oxc::{
    CyclePolicy, DiscoveredModule, ExportedFunction, GraphError, JsDocTag, JsDocTagKind,
    ModuleGraph, UnresolvedImport, UnresolvedImportKind, discover_module_graph,
    extract_module_plan, is_type_only_import,
};

use crate::domains::{ArgTemplate, DomainOptions, TypeEnv, generate_param_tuples};
use crate::error::HeapError;
use crate::ir::{
    ActionFairness, DepModule, FnDef, HeapAction, HeapInvariant, HeapModule, HeapTemporalKind,
    HeapTemporalProp, ImportBinding,
};
use crate::lower_class::{ClassInstanceCtx, ClassInstanceOut};
use crate::lower_stmt::{DepModuleOut, EntryStmtCtx, EntryStmtOut};
use crate::lower_types::TypeAliasResolver;
use crate::value::FnId;

/// Options controlling TypeScript lowering in `tla-heap`.
#[derive(Debug, Clone, Copy, Default)]
pub struct LowerOptions {
    pub domains: DomainOptions,
    pub explicit_invariants: bool,
    pub fail_on_skip: bool,
}

pub(crate) struct Lowerer {
    pub(crate) functions: Vec<FnDef>,
    pub(crate) skipped: Vec<String>,
    pub(crate) path: String,
}

impl Lowerer {
    pub(crate) fn alloc_fn(&mut self, def: FnDef) -> FnId {
        let id = u32::try_from(self.functions.len()).expect("function table overflow");
        self.functions.push(def);
        FnId(id)
    }
}

fn format_unresolved_import(issue: &UnresolvedImport) -> String {
    match &issue.kind {
        UnresolvedImportKind::NonSource { target } => format!(
            "{}: cannot lower non-source import '{}' (resolved to {})",
            issue.path,
            issue.specifier,
            target.display()
        ),
        UnresolvedImportKind::Cycle { cycle } => {
            format!("{}: circular value import '{}' ({cycle})", issue.path, issue.specifier)
        }
        UnresolvedImportKind::ResolveFailed { message } => {
            format!("{}: failed to resolve import '{}': {message}", issue.path, issue.specifier)
        }
    }
}

fn map_graph_error(err: GraphError) -> HeapError {
    match err {
        GraphError::Io { path, source, .. } => HeapError::Io { path, source },
        GraphError::Parse { path, diagnostics, .. } => HeapError::Parse {
            path,
            message: diagnostics.into_iter().next().map_or_default(|diag| diag.message),
        },
        GraphError::ImportCycle(issue) => {
            HeapError::SkippedWithFailOnSkip(vec![format_unresolved_import(&issue)])
        }
    }
}

/// Reads and lowers a TypeScript/JavaScript file from disk into a `HeapModule`,
/// resolving local and workspace imports via `tla_oxc::WorkspaceResolver`.
pub fn lower_typescript_file(path: &Path, options: LowerOptions) -> Result<HeapModule, HeapError> {
    let graph = discover_module_graph(path, CyclePolicy::Record).map_err(map_graph_error)?;
    lower_module_graph(&graph, options)
}

/// Lowers an in-memory TypeScript/JavaScript source string into a `HeapModule`.
pub fn lower_typescript_source(
    path: &Path,
    source: &str,
    options: LowerOptions,
) -> Result<HeapModule, HeapError> {
    let graph = ModuleGraph {
        modules: vec![DiscoveredModule {
            path: path.to_path_buf(),
            display_path: path.display().to_string(),
            source: source.to_owned(),
            resolved_specifiers: HashMap::new(),
            value_targets: HashSet::new(),
            is_value_reached: true,
        }],
        entry_path: path.to_path_buf(),
        unresolved: Vec::new(),
    };
    lower_module_graph(&graph, options)
}

pub(crate) fn module_export_name_str(name: &ModuleExportName<'_>) -> String {
    match name {
        ModuleExportName::IdentifierName(id) => id.name.as_str().to_owned(),
        ModuleExportName::IdentifierReference(id) => id.name.as_str().to_owned(),
        ModuleExportName::StringLiteral(lit) => lit.value.as_str().to_owned(),
    }
}

pub(crate) fn collect_import_bindings(
    import_decl: &ImportDeclaration<'_>,
    resolved_specifiers: &HashMap<String, PathBuf>,
    mod_index_by_path: &HashMap<PathBuf, usize>,
    out_imports: &mut Vec<ImportBinding>,
) -> bool {
    if is_type_only_import(import_decl) {
        return true;
    }
    let spec = import_decl.source.value.as_str();
    let Some(target_path) = resolved_specifiers.get(spec) else {
        return false;
    };
    let Some(&source_mod) = mod_index_by_path.get(target_path) else {
        return false;
    };
    if let Some(specifiers) = &import_decl.specifiers {
        for item in specifiers {
            match item {
                ImportDeclarationSpecifier::ImportSpecifier(named) => {
                    if named.import_kind.is_type() {
                        continue;
                    }
                    let imported = module_export_name_str(&named.imported);
                    out_imports.push(ImportBinding::Named {
                        local: intern(named.local.name.as_str()),
                        source_mod,
                        exported: intern(&imported),
                    });
                }
                ImportDeclarationSpecifier::ImportDefaultSpecifier(default_spec) => {
                    out_imports.push(ImportBinding::Default {
                        local: intern(default_spec.local.name.as_str()),
                        source_mod,
                    });
                }
                ImportDeclarationSpecifier::ImportNamespaceSpecifier(ns_spec) => {
                    out_imports.push(ImportBinding::Namespace {
                        local: intern(ns_spec.local.name.as_str()),
                        source_mod,
                    });
                }
            }
        }
    }
    true
}

pub(crate) fn format_action_label(name: &str, args: &[ArgTemplate]) -> &'static str {
    if args.is_empty() {
        return intern_label(name);
    }
    let formatted: Vec<String> = args.iter().map(ToString::to_string).collect();
    intern_label(&format!("{name}({})", formatted.join(", ")))
}

fn lower_dep_modules(
    graph: &ModuleGraph,
    lowerer: &mut Lowerer,
) -> Result<(Vec<DepModule>, HashMap<PathBuf, usize>), HeapError> {
    let mut dep_modules = Vec::new();
    let mut mod_index_by_path = HashMap::new();

    for discovered in &graph.modules {
        if !discovered.is_value_reached || discovered.path == graph.entry_path {
            continue;
        }
        let source_type =
            SourceType::from_path(&discovered.path).unwrap_or_else(|_| SourceType::tsx());
        let allocator = Allocator::default();
        let parser_ret = Parser::new(&allocator, &discovered.source, source_type).parse();
        if let Some(err) = parser_ret.diagnostics.first() {
            return Err(HeapError::Parse {
                path: discovered.path.clone(),
                message: err.to_string(),
            });
        }
        lowerer.path.clone_from(&discovered.display_path);
        let mut dep_out =
            DepModuleOut { imports: Vec::new(), stmts: Vec::new(), exports: Vec::new() };

        for stmt in &parser_ret.program.body {
            lowerer.lower_dep_top_level_stmt(
                stmt,
                &discovered.resolved_specifiers,
                &mod_index_by_path,
                &mut dep_out,
            )?;
        }

        let mod_idx = dep_modules.len();
        dep_modules.push(DepModule {
            imports: dep_out.imports,
            stmts: dep_out.stmts,
            exports: dep_out.exports,
        });
        mod_index_by_path.insert(discovered.path.clone(), mod_idx);
    }

    Ok((dep_modules, mod_index_by_path))
}

fn lower_temporal_property(
    exported: &ExportedFunction,
    tag: &JsDocTag,
    type_env: &TypeEnv,
    options: LowerOptions,
    path: &str,
) -> Result<HeapTemporalProp, String> {
    let sym = intern(&exported.name);
    let label = intern_label(&exported.name);
    let (kind, arg_tuples) = match tag.kind {
        JsDocTagKind::Always => {
            if exported.params.is_empty() {
                (HeapTemporalKind::Always, vec![Vec::new()])
            } else if exported.params.len() == 1 {
                (HeapTemporalKind::AlwaysAction, Vec::new())
            } else {
                return Err(format!(
                    "{path}: temporal property '{}' (@always) supports 0 or 1 parameter",
                    exported.name
                ));
            }
        }
        JsDocTagKind::Eventually
        | JsDocTagKind::AlwaysEventually
        | JsDocTagKind::EventuallyAlways => {
            let kind = match tag.kind {
                JsDocTagKind::Eventually => HeapTemporalKind::Eventually,
                JsDocTagKind::AlwaysEventually => HeapTemporalKind::AlwaysEventually,
                _ => HeapTemporalKind::EventuallyAlways,
            };
            let tuples = generate_param_tuples(&exported.params, type_env, options.domains)
                .map_err(|reason| {
                    format!("{path}: temporal property '{}': {reason}", exported.name)
                })?;
            (kind, tuples)
        }
        JsDocTagKind::LeadsTo => {
            let target_name =
                tag.detail.as_deref().and_then(|d| d.split_whitespace().next()).unwrap_or("");
            if target_name.is_empty() {
                return Err(format!(
                    "{path}: temporal property '{}' (@leadsTo) is missing target function",
                    exported.name
                ));
            }
            let target = intern(target_name);
            let tuples = generate_param_tuples(&exported.params, type_env, options.domains)
                .map_err(|reason| {
                    format!("{path}: temporal property '{}': {reason}", exported.name)
                })?;
            (HeapTemporalKind::LeadsTo { target }, tuples)
        }
        _ => {
            return Err(format!(
                "{path}: temporal property '{}' is not supported by tla-heap",
                exported.name
            ));
        }
    };
    Ok(HeapTemporalProp { name: label, symbol: sym, kind, arg_tuples })
}

struct EntryExportsOut {
    actions: Vec<HeapAction>,
    invariants: Vec<HeapInvariant>,
    temporal_properties: Vec<HeapTemporalProp>,
}

fn lower_entry_exports(
    exported_functions: &[ExportedFunction],
    fn_mutates: &HashMap<Symbol, bool>,
    type_env: &TypeEnv,
    options: LowerOptions,
    lowerer: &mut Lowerer,
) -> Result<EntryExportsOut, HeapError> {
    let mut actions = Vec::new();
    let mut invariants = Vec::new();
    let mut temporal_properties = Vec::new();

    for exported in exported_functions {
        if let Some(tag) = exported.tags.iter().find(|tag| tag.kind.is_temporal()) {
            match lower_temporal_property(exported, tag, type_env, options, &lowerer.path) {
                Ok(prop) => temporal_properties.push(prop),
                Err(msg) => lowerer.skipped.push(msg),
            }
            continue;
        }
        let is_explicit_inv = exported.tags.iter().any(|tag| tag.kind == JsDocTagKind::Invariant);
        let expects_throw = exported.tags.iter().any(|tag| tag.kind == JsDocTagKind::Throws);
        let fairness = if exported.tags.iter().any(|tag| tag.kind == JsDocTagKind::StrongFair) {
            ActionFairness::Strong
        } else if exported.tags.iter().any(|tag| tag.kind == JsDocTagKind::Fair) {
            ActionFairness::Weak
        } else {
            ActionFairness::None
        };

        let sym = intern(&exported.name);
        let label = intern_label(&exported.name);
        let mutates = fn_mutates.get(&sym).copied().unwrap_or(true);
        let is_zero_arg = exported.params.is_empty();
        let is_implicit_inv = !options.explicit_invariants && is_zero_arg && !mutates;

        if is_explicit_inv || is_implicit_inv {
            invariants.push(HeapInvariant { name: label, symbol: sym });
        } else {
            let arg_tuples = generate_param_tuples(&exported.params, type_env, options.domains)
                .map_err(|reason| HeapError::Domain { name: exported.name.clone(), reason })?;
            let arg_labels =
                arg_tuples.iter().map(|tuple| format_action_label(&exported.name, tuple)).collect();
            actions.push(HeapAction {
                name: label,
                symbol: sym,
                arg_tuples,
                arg_labels,
                expects_throw,
                fairness,
            });
        }
    }

    Ok(EntryExportsOut { actions, invariants, temporal_properties })
}

fn lower_module_graph(graph: &ModuleGraph, options: LowerOptions) -> Result<HeapModule, HeapError> {
    let mut type_resolver = TypeAliasResolver::from_graph(graph)?;

    let mut lowerer = Lowerer {
        functions: Vec::new(),
        skipped: graph.unresolved.iter().map(format_unresolved_import).collect(),
        path: graph.entry_path.display().to_string(),
    };
    let (dep_modules, mod_index_by_path) = lower_dep_modules(graph, &mut lowerer)?;

    let entry = graph.modules.iter().find(|m| m.path == graph.entry_path).ok_or_else(|| {
        HeapError::Runtime {
            message: String::from("entry module missing from discovered module graph"),
        }
    })?;

    let plan = extract_module_plan(&entry.path, &entry.source);
    if let Some(diag) = plan.diagnostics.iter().find(|item| item.phase == "parse") {
        return Err(HeapError::Parse {
            path: entry.path.clone(),
            message: format!("line {}: {}", diag.line, diag.message),
        });
    }

    let source_type = SourceType::from_path(&entry.path).unwrap_or_else(|_| SourceType::tsx());
    let allocator = Allocator::default();
    let parser_ret = Parser::new(&allocator, &entry.source, source_type).parse();
    if let Some(err) = parser_ret.diagnostics.first() {
        return Err(HeapError::Parse { path: entry.path.clone(), message: err.to_string() });
    }

    let type_env = type_resolver.build_entry_type_env(&entry.path);
    lowerer.path.clone_from(&entry.display_path);

    let is_in_memory = entry.resolved_specifiers.is_empty() && graph.unresolved.is_empty();
    let entry_ctx = EntryStmtCtx {
        type_env: &type_env,
        options,
        resolved_specifiers: &entry.resolved_specifiers,
        mod_index_by_path: &mod_index_by_path,
        is_in_memory,
    };
    let mut entry_out =
        EntryStmtOut { imports: Vec::new(), top_level: Vec::new(), uninit_vars: Vec::new() };

    for stmt in &parser_ret.program.body {
        lowerer.lower_top_level_stmt(stmt, &entry_ctx, &mut entry_out)?;
    }

    let fn_mutates =
        lowerer.compute_export_mutation_flags(&entry_out.top_level, &entry_out.uninit_vars);
    let mut exports_out = lower_entry_exports(
        &plan.exported_functions,
        &fn_mutates,
        &type_env,
        options,
        &mut lowerer,
    )?;

    let class_ctx = ClassInstanceCtx {
        source: &entry.source,
        type_env: &type_env,
        options,
        had_standalone_actions: !exports_out.actions.is_empty(),
    };
    let mut class_out = ClassInstanceOut {
        top_level: &mut entry_out.top_level,
        actions: &mut exports_out.actions,
        invariants: &mut exports_out.invariants,
    };
    lowerer.register_exported_class_instances(
        &parser_ret.program.body,
        &class_ctx,
        &mut class_out,
    )?;

    if options.fail_on_skip && !lowerer.skipped.is_empty() {
        return Err(HeapError::SkippedWithFailOnSkip(lowerer.skipped));
    }

    Ok(HeapModule {
        functions: lowerer.functions,
        dep_modules,
        entry_imports: entry_out.imports,
        top_level: entry_out.top_level,
        uninit_vars: entry_out.uninit_vars,
        actions: exports_out.actions,
        invariants: exports_out.invariants,
        temporal_properties: exports_out.temporal_properties,
        skipped: lowerer.skipped,
    })
}
