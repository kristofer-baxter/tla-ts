use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};

use oxc::allocator::Allocator;
use oxc::ast::ast::{
    ArrowFunctionExpression, BindingPattern, Declaration, ExportDeclaration,
    ExportDefaultDeclaration, ExportDefaultDeclarationKind, Expression, FormalParameters, Function,
    Statement, VariableDeclaration, VariableDeclarationKind, VariableDeclarator,
};
use oxc::parser::Parser;
use oxc::span::{SourceType, Span};
use tla_core::{Value, intern, intern_label, lmap_new, lset_new};
use tla_oxc::{
    CyclePolicy, DiscoveredModule, DomainDescriptor, ExportedFunction, GraphError, JsDocTag,
    JsDocTagKind, ModuleGraph, ParamPlan, UnresolvedImport, UnresolvedImportKind,
    discover_module_graph, extract_module_plan,
};

use crate::domains::{
    DomainOptions, DomainResolution, TypeEnv, generate_param_tuples, resolve_state_domain,
};
use crate::error::{EvalError, EvalUnsupported};
use crate::eval::eval_const_expr;
use crate::ir::{
    ActionDef, ActionFairness, HelperFn, InvariantDef, LoweredModule, StateVarDef, Stmt,
    TemporalPropDef, TemporalPropKind,
};
use crate::lower_deps::{
    ModuleBindings, bind_module_imports, lower_dependency_module, module_export_name,
};
use crate::lower_expr::lower_expr;
use crate::lower_stmt::{
    LoweredFnBody, lower_fn_body, lower_stmt, stmt_span, validate_local_mutations,
};
use crate::lower_types::{
    ModuleTypeSurface, build_type_surfaces, collect_type_aliases, extract_param_plans,
    lower_ts_type,
};
use crate::model::format_action_label;

/// Options controlling TypeScript lowering and model construction.
#[derive(Debug, Clone, Copy, Default)]
pub struct LowerOptions {
    pub domains: DomainOptions,
    pub explicit_invariants: bool,
    pub fail_on_skip: bool,
}

#[derive(Debug, Default, Clone)]
pub(crate) struct ModuleExports {
    pub(crate) constants: BTreeMap<String, usize>,
    pub(crate) state_vars: BTreeMap<String, usize>,
    pub(crate) helpers: BTreeMap<String, usize>,
    pub(crate) type_aliases: BTreeMap<String, DomainDescriptor>,
    pub(crate) up_to_aliases: BTreeSet<String>,
    pub(crate) all_type_aliases: BTreeMap<String, DomainDescriptor>,
    pub(crate) all_up_to_aliases: BTreeSet<String>,
    pub(crate) namespaces: BTreeMap<String, ModuleExports>,
}

pub(crate) struct PendingInitGuard {
    pub(crate) stmt: Stmt,
    pub(crate) local_count: usize,
    pub(crate) called_helpers: Vec<usize>,
    pub(crate) path: String,
    pub(crate) line: u32,
    pub(crate) column: u32,
}

pub(crate) struct GraphLowerState {
    pub(crate) state_vars: Vec<StateVarDef>,
    pub(crate) constants: Vec<Value>,
    pub(crate) helpers: Vec<HelperFn>,
    pub(crate) helper_wrote_state: Vec<bool>,
    pub(crate) helper_callees: Vec<Vec<usize>>,
    pub(crate) helper_errors: Vec<Option<EvalUnsupported>>,
    pub(crate) pending_init_guards: Vec<PendingInitGuard>,
    pub(crate) skipped: Vec<EvalUnsupported>,
    pub(crate) module_exports: HashMap<PathBuf, ModuleExports>,
    pub(crate) type_surfaces: HashMap<PathBuf, ModuleTypeSurface>,
}

impl GraphLowerState {
    fn new(
        unresolved: Vec<EvalUnsupported>,
        type_surfaces: HashMap<PathBuf, ModuleTypeSurface>,
    ) -> Self {
        Self {
            state_vars: Vec::new(),
            constants: Vec::new(),
            helpers: Vec::new(),
            helper_wrote_state: Vec::new(),
            helper_callees: Vec::new(),
            helper_errors: Vec::new(),
            pending_init_guards: Vec::new(),
            skipped: unresolved,
            module_exports: HashMap::new(),
            type_surfaces,
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) enum FnLike<'a> {
    Function(&'a Function<'a>),
    Arrow(&'a ArrowFunctionExpression<'a>),
}

impl<'a> FnLike<'a> {
    pub(crate) fn is_async(self) -> bool {
        match self {
            Self::Function(f) => f.r#async,
            Self::Arrow(a) => a.r#async,
        }
    }

    pub(crate) fn params(self) -> &'a FormalParameters<'a> {
        match self {
            Self::Function(f) => &f.params,
            Self::Arrow(a) => &a.params,
        }
    }

    pub(crate) fn span(self) -> Span {
        match self {
            Self::Function(f) => f.span,
            Self::Arrow(a) => a.span,
        }
    }
}

pub(crate) struct ModuleLowerEnv<'a> {
    pub(crate) path: &'a str,
    pub(crate) line_index: &'a LineIndex,
    pub(crate) const_slots: &'a HashMap<String, usize>,
    pub(crate) state_slots: &'a HashMap<String, usize>,
    pub(crate) helper_slots: &'a HashMap<String, usize>,
    pub(crate) namespace_imports: &'a HashMap<String, ModuleExports>,
}

impl ModuleLowerEnv<'_> {
    pub(crate) fn unsupported(
        &self,
        span: Span,
        feature: &str,
        detail: impl Into<String>,
    ) -> EvalUnsupported {
        let (line, column) = self.line_index.line_col(span.start);
        EvalUnsupported {
            path: self.path.to_owned(),
            feature: feature.to_owned(),
            detail: detail.into(),
            line,
            column,
        }
    }
}

pub(crate) struct LocalScope {
    pub(crate) bindings: HashMap<String, usize>,
    pub(crate) next_slot: usize,
    pub(crate) wrote_state: bool,
    pub(crate) called_helpers: Vec<usize>,
}

impl LocalScope {
    pub(crate) fn new() -> Self {
        Self {
            bindings: HashMap::new(),
            next_slot: 0,
            wrote_state: false,
            called_helpers: Vec::new(),
        }
    }

    pub(crate) fn declare(&mut self, name: &str) -> usize {
        let slot = self.next_slot;
        self.next_slot += 1;
        self.bindings.insert(name.to_owned(), slot);
        slot
    }

    pub(crate) fn lookup(&self, name: &str) -> Option<usize> {
        self.bindings.get(name).copied()
    }

    pub(crate) fn record_helper_call(&mut self, helper_idx: usize) {
        if !self.called_helpers.contains(&helper_idx) {
            self.called_helpers.push(helper_idx);
        }
    }
}

pub(crate) struct LineIndex {
    line_starts: Vec<u32>,
}

impl LineIndex {
    pub(crate) fn new(source: &str) -> Self {
        let mut line_starts = vec![0u32];
        for (idx, byte) in source.bytes().enumerate() {
            if byte == b'\n'
                && let Ok(next) = u32::try_from(idx + 1)
            {
                line_starts.push(next);
            }
        }
        Self { line_starts }
    }

    pub(crate) fn line_col(&self, offset: u32) -> (u32, u32) {
        let pos = self.line_starts.partition_point(|&start| start <= offset);
        let line_idx = pos.saturating_sub(1);
        let line_start = self.line_starts[line_idx];
        let line = u32::try_from(line_idx + 1).unwrap_or(u32::MAX);
        let col = offset.saturating_sub(line_start) + 1;
        (line, col)
    }
}

fn map_unresolved_import(issue: &UnresolvedImport) -> EvalUnsupported {
    let (feature, detail) = match &issue.kind {
        UnresolvedImportKind::NonSource { target } => (
            "import",
            format!(
                "cannot lower non-source import '{}' (resolved to {})",
                issue.specifier,
                target.display()
            ),
        ),
        UnresolvedImportKind::Cycle { cycle } => {
            ("import cycle", format!("circular import '{}' ({cycle})", issue.specifier))
        }
        UnresolvedImportKind::ResolveFailed { message } => {
            ("unresolved import", format!("failed to resolve '{}': {message}", issue.specifier))
        }
    };
    EvalUnsupported {
        path: issue.path.clone(),
        feature: feature.to_owned(),
        detail,
        line: issue.line,
        column: issue.column,
    }
}

fn map_graph_error(err: GraphError) -> EvalError {
    match err {
        GraphError::Io { display_path, source, .. } => {
            EvalError::Io { path: display_path, message: source.to_string() }
        }
        GraphError::Parse { display_path, diagnostics, .. } => EvalError::Parse {
            path: display_path,
            diagnostics: diagnostics
                .into_iter()
                .map(|diag| format!("{}:{}: {}", diag.line, diag.column, diag.message))
                .collect(),
        },
        GraphError::ImportCycle(issue) => EvalError::Unsupported(map_unresolved_import(&issue)),
    }
}

/// Parses and lowers a TypeScript/TSX file from disk, recursively resolving
/// local and workspace imports via `tla_oxc::WorkspaceResolver`.
pub fn lower_typescript_file(
    entry_path: &Path,
    options: LowerOptions,
) -> Result<LoweredModule, EvalError> {
    let graph = discover_module_graph(entry_path, CyclePolicy::Error).map_err(map_graph_error)?;
    lower_module_graph(&graph, options)
}

/// Parses and lowers an in-memory TypeScript/TSX source string into a `LoweredModule`.
pub fn lower_typescript_source(
    path: &Path,
    source: &str,
    options: LowerOptions,
) -> Result<LoweredModule, EvalError> {
    let graph = ModuleGraph {
        modules: vec![DiscoveredModule {
            path: path.to_path_buf(),
            display_path: path.to_string_lossy().into_owned(),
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

fn compute_module_prefixes(modules: &[DiscoveredModule]) -> Vec<Option<String>> {
    let entry_idx = modules.len().saturating_sub(1);
    let mut stem_counts: HashMap<String, usize> = HashMap::new();
    for module in &modules[..entry_idx] {
        if !module.is_value_reached {
            continue;
        }
        let stem = module.path.file_stem().and_then(|s| s.to_str()).unwrap_or("module").to_owned();
        *stem_counts.entry(stem).or_insert(0) += 1;
    }

    let mut used_prefixes: HashSet<String> = HashSet::new();
    let mut prefixes = Vec::with_capacity(modules.len());
    for (idx, module) in modules.iter().enumerate() {
        if idx == entry_idx || !module.is_value_reached {
            prefixes.push(None);
            continue;
        }
        let stem = module.path.file_stem().and_then(|s| s.to_str()).unwrap_or("module").to_owned();
        let candidate = if stem_counts.get(&stem).copied().unwrap_or(0) <= 1 {
            stem
        } else {
            let parent_prefix = module
                .path
                .parent()
                .and_then(|p| p.file_name())
                .and_then(|n| n.to_str())
                .map(|parent| format!("{parent}_{stem}"));
            match parent_prefix {
                Some(ref pref) if !used_prefixes.contains(pref) => pref.clone(),
                _ => format!("{stem}_{idx}"),
            }
        };
        used_prefixes.insert(candidate.clone());
        prefixes.push(Some(candidate));
    }
    prefixes
}

fn propagate_helper_state_writes(
    helper_wrote_state: &mut [bool],
    helper_callees: &[Vec<usize>],
    helper_errors: &[Option<EvalUnsupported>],
) -> Vec<Option<usize>> {
    let mut reaches_failed_helper: Vec<Option<usize>> =
        helper_errors.iter().enumerate().map(|(idx, err)| err.as_ref().map(|_| idx)).collect();
    loop {
        let mut changed = false;
        for idx in 0..helper_wrote_state.len() {
            if !helper_wrote_state[idx]
                && helper_callees[idx].iter().any(|&callee| helper_wrote_state[callee])
            {
                helper_wrote_state[idx] = true;
                changed = true;
            }
            if reaches_failed_helper[idx].is_none()
                && let Some(failed_idx) =
                    helper_callees[idx].iter().find_map(|&callee| reaches_failed_helper[callee])
            {
                reaches_failed_helper[idx] = Some(failed_idx);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    reaches_failed_helper
}

pub(crate) fn extract_fn_like<'a>(expr: &'a Expression<'a>) -> Option<FnLike<'a>> {
    match unwrap_ts_expr(expr) {
        Expression::ArrowFunctionExpression(arrow) => Some(FnLike::Arrow(arrow)),
        Expression::FunctionExpression(func) => Some(FnLike::Function(func)),
        _ => None,
    }
}

pub(crate) fn unwrap_ts_expr<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match expr {
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            Expression::TSAsExpression(a) => expr = &a.expression,
            Expression::TSNonNullExpression(n) => expr = &n.expression,
            Expression::TSSatisfiesExpression(s) => expr = &s.expression,
            Expression::TSTypeAssertion(t) => expr = &t.expression,
            _ => return expr,
        }
    }
}

pub(crate) fn is_mutable_collection_init(expr: &Expression<'_>) -> bool {
    if let Expression::NewExpression(new_expr) = unwrap_ts_expr(expr)
        && let Expression::Identifier(ident) = unwrap_ts_expr(&new_expr.callee)
    {
        return matches!(ident.name.as_str(), "Map" | "Set");
    }
    false
}

pub(crate) fn eval_top_level_init(
    expr: &Expression<'_>,
    constants: &[Value],
    const_slots: &HashMap<String, usize>,
    namespace_imports: &HashMap<String, ModuleExports>,
    path: &str,
    line_index: &LineIndex,
) -> Result<Value, EvalError> {
    if let Expression::NewExpression(new_expr) = unwrap_ts_expr(expr)
        && let Expression::Identifier(ident) = unwrap_ts_expr(&new_expr.callee)
    {
        match ident.name.as_str() {
            "Map" if new_expr.arguments.is_empty() => return Ok(lmap_new()),
            "Set" if new_expr.arguments.is_empty() => return Ok(lset_new()),
            _ => {}
        }
    }
    let empty_state = HashMap::new();
    let empty_helpers = HashMap::new();
    let env = ModuleLowerEnv {
        path,
        line_index,
        const_slots,
        state_slots: &empty_state,
        helper_slots: &empty_helpers,
        namespace_imports,
    };
    let mut scope = LocalScope::new();
    let ir_expr = lower_expr(expr, &env, &mut scope).map_err(EvalError::Unsupported)?;
    eval_const_expr(&ir_expr, constants).map_err(|message| EvalError::Runtime { message })
}

pub(crate) fn lower_module_helpers(
    local_helper_nodes: &[(String, FnLike<'_>)],
    env: &ModuleLowerEnv<'_>,
    graph_state: &mut GraphLowerState,
) {
    for (name, fn_like) in local_helper_nodes {
        match lower_fn_body(name, *fn_like, env) {
            Ok(lowered) => {
                graph_state.helper_wrote_state.push(lowered.wrote_state);
                graph_state.helper_callees.push(lowered.called_helpers);
                graph_state.helper_errors.push(None);
                graph_state.helpers.push(HelperFn {
                    name: name.clone(),
                    param_slots: lowered.param_slots,
                    local_count: lowered.local_count,
                    body: lowered.body,
                    unsupported: None,
                });
            }
            Err(unsupported) => {
                graph_state.skipped.push(unsupported.clone());
                graph_state.helper_wrote_state.push(false);
                graph_state.helper_callees.push(Vec::new());
                graph_state.helper_errors.push(Some(unsupported));
                graph_state.helpers.push(HelperFn {
                    name: name.clone(),
                    param_slots: Vec::new(),
                    local_count: 0,
                    body: Vec::new(),
                    unsupported: Some(format!("unsupported helper function '{name}'")),
                });
            }
        }
    }
}

pub(crate) fn collect_module_init_guards(
    body: &[Statement<'_>],
    env: &ModuleLowerEnv<'_>,
    path_str: &str,
    graph_state: &mut GraphLowerState,
) -> Result<(), EvalError> {
    for stmt in body {
        if let Statement::IfStatement(_) = stmt {
            let mut scope = LocalScope::new();
            let lowered = lower_stmt(stmt, env, &mut scope).map_err(EvalError::Unsupported)?;
            validate_local_mutations(
                std::slice::from_ref(&lowered),
                scope.next_slot,
                0,
                env,
                stmt_span(stmt),
            )
            .map_err(EvalError::Unsupported)?;
            let (line, column) = env.line_index.line_col(stmt_span(stmt).start);
            graph_state.pending_init_guards.push(PendingInitGuard {
                stmt: lowered,
                local_count: scope.next_slot,
                called_helpers: scope.called_helpers,
                path: path_str.to_owned(),
                line,
                column,
            });
        }
    }
    Ok(())
}

fn lower_module_graph(
    graph: &ModuleGraph,
    options: LowerOptions,
) -> Result<LoweredModule, EvalError> {
    let prefixes = compute_module_prefixes(&graph.modules);
    let type_surfaces = build_type_surfaces(graph);
    let unresolved = graph.unresolved.iter().map(map_unresolved_import).collect();
    let mut graph_state = GraphLowerState::new(unresolved, type_surfaces);
    let entry_idx = graph.modules.len().saturating_sub(1);

    for (idx, discovered) in graph.modules[..entry_idx].iter().enumerate() {
        if discovered.is_value_reached {
            lower_dependency_module(
                discovered,
                prefixes[idx].as_deref(),
                options,
                &mut graph_state,
            )?;
        }
    }

    let entry = &graph.modules[entry_idx];
    lower_entry_module(entry, options, graph_state)
}

struct EntryDeclCtx<'a, 'ast> {
    path_str: &'a str,
    options: LowerOptions,
    line_index: &'a LineIndex,
    base_helper_idx: usize,
    bindings: ModuleBindings,
    local_helper_nodes: Vec<(String, FnLike<'ast>)>,
    export_nodes: Vec<(String, FnLike<'ast>, Span)>,
    pending_named_exports: Vec<(String, String, Span)>,
    pending_default_exports: Vec<(String, Span)>,
}

fn collect_entry_var_decl<'ast>(
    decl: &'ast VariableDeclaration<'ast>,
    export_span: Option<Span>,
    ctx: &mut EntryDeclCtx<'_, 'ast>,
    graph_state: &mut GraphLowerState,
) -> Result<(), EvalError> {
    let is_let = decl.kind == VariableDeclarationKind::Let;
    let is_exported = export_span.is_some();
    for declarator in &decl.declarations {
        let BindingPattern::BindingIdentifier(ident) = &declarator.id else {
            let (line, col) = ctx.line_index.line_col(declarator.span.start);
            let (feature, detail) = if is_exported {
                ("exported destructuring", "exported destructuring declaration is not supported")
            } else {
                ("destructuring declaration", "top-level destructuring is not supported")
            };
            graph_state.skipped.push(EvalUnsupported {
                path: ctx.path_str.to_owned(),
                feature: feature.to_owned(),
                detail: detail.to_owned(),
                line,
                column: col,
            });
            continue;
        };
        let name = ident.name.as_str().to_owned();
        if let Some(init) = &declarator.init {
            collect_entry_initialized_var(name, init, is_let, export_span, ctx, graph_state)?;
        } else if is_let {
            collect_entry_uninitialized_let(name, declarator, is_exported, ctx, graph_state)?;
        } else {
            let (line, col) = ctx.line_index.line_col(declarator.span.start);
            let (feature, detail) = if is_exported {
                (
                    "export declaration",
                    format!("uninitialized exported variable '{name}' is not supported"),
                )
            } else {
                (
                    "variable declaration",
                    format!("uninitialized non-let variable '{name}' is not supported"),
                )
            };
            graph_state.skipped.push(EvalUnsupported {
                path: ctx.path_str.to_owned(),
                feature: feature.to_owned(),
                detail,
                line,
                column: col,
            });
        }
    }
    Ok(())
}

fn collect_entry_initialized_var<'ast>(
    name: String,
    init: &'ast Expression<'ast>,
    is_let: bool,
    export_span: Option<Span>,
    ctx: &mut EntryDeclCtx<'_, 'ast>,
    graph_state: &mut GraphLowerState,
) -> Result<(), EvalError> {
    if (export_span.is_some() || !is_let)
        && let Some(fn_like) = extract_fn_like(init)
    {
        let global_idx = ctx.base_helper_idx + ctx.local_helper_nodes.len();
        ctx.bindings.helper_slots.insert(name.clone(), global_idx);
        if let Some(span) = export_span {
            ctx.local_helper_nodes.push((name.clone(), fn_like));
            ctx.export_nodes.push((name, fn_like, span));
        } else {
            ctx.local_helper_nodes.push((name, fn_like));
        }
        return Ok(());
    }
    if is_let || is_mutable_collection_init(init) {
        let init_val = eval_top_level_init(
            init,
            &graph_state.constants,
            &ctx.bindings.const_slots,
            &ctx.bindings.namespace_imports,
            ctx.path_str,
            ctx.line_index,
        )?;
        let slot = graph_state.state_vars.len();
        ctx.bindings.state_slots.insert(name.clone(), slot);
        graph_state.state_vars.push(StateVarDef {
            symbol: intern(&name),
            name,
            initial_values: vec![init_val],
        });
        return Ok(());
    }
    let const_val = eval_top_level_init(
        init,
        &graph_state.constants,
        &ctx.bindings.const_slots,
        &ctx.bindings.namespace_imports,
        ctx.path_str,
        ctx.line_index,
    )?;
    let idx = graph_state.constants.len();
    ctx.bindings.const_slots.insert(name.clone(), idx);
    ctx.bindings.type_env.const_values.insert(name, const_val.clone());
    graph_state.constants.push(const_val);
    Ok(())
}

fn collect_entry_uninitialized_let(
    name: String,
    declarator: &VariableDeclarator<'_>,
    is_exported: bool,
    ctx: &mut EntryDeclCtx<'_, '_>,
    graph_state: &mut GraphLowerState,
) -> Result<(), EvalError> {
    let Some(type_ann) = &declarator.type_annotation else {
        let (line, col) = ctx.line_index.line_col(declarator.span.start);
        let detail = if is_exported {
            format!("'export let {name}' has no initializer or type annotation")
        } else {
            format!("'let {name}' has no initializer or type annotation")
        };
        return Err(EvalError::Unsupported(EvalUnsupported {
            path: ctx.path_str.to_owned(),
            feature: "uninitialized state variable".to_owned(),
            detail,
            line,
            column: col,
        }));
    };
    let desc = lower_ts_type(&type_ann.type_annotation);
    match resolve_state_domain(&desc, &ctx.bindings.type_env, ctx.options.domains) {
        DomainResolution::Finite(vals) => {
            let slot = graph_state.state_vars.len();
            ctx.bindings.state_slots.insert(name.clone(), slot);
            graph_state.state_vars.push(StateVarDef {
                symbol: intern(&name),
                name,
                initial_values: vals,
            });
            Ok(())
        }
        DomainResolution::Unsupported(reason) => {
            let (line, col) = ctx.line_index.line_col(declarator.span.start);
            Err(EvalError::Unsupported(EvalUnsupported {
                path: ctx.path_str.to_owned(),
                feature: "state variable domain".to_owned(),
                detail: format!("'{name}': {reason}"),
                line,
                column: col,
            }))
        }
    }
}

fn collect_entry_export_decl<'ast>(
    export_decl: &'ast ExportDeclaration<'ast>,
    ctx: &mut EntryDeclCtx<'_, 'ast>,
    graph_state: &mut GraphLowerState,
) -> Result<(), EvalError> {
    match &export_decl.declaration {
        Declaration::TSTypeAliasDeclaration(_) | Declaration::TSInterfaceDeclaration(_) => Ok(()),
        Declaration::FunctionDeclaration(func) => {
            if let Some(id) = &func.id {
                let name = id.name.as_str().to_owned();
                let global_idx = ctx.base_helper_idx + ctx.local_helper_nodes.len();
                ctx.bindings.helper_slots.insert(name.clone(), global_idx);
                ctx.local_helper_nodes.push((name.clone(), FnLike::Function(func)));
                ctx.export_nodes.push((name, FnLike::Function(func), export_decl.span));
            } else {
                let (line, col) = ctx.line_index.line_col(export_decl.span.start);
                graph_state.skipped.push(EvalUnsupported {
                    path: ctx.path_str.to_owned(),
                    feature: "export declaration".to_owned(),
                    detail: "anonymous exported function declaration is not supported".to_owned(),
                    line,
                    column: col,
                });
            }
            Ok(())
        }
        Declaration::VariableDeclaration(var_decl) => {
            collect_entry_var_decl(var_decl, Some(export_decl.span), ctx, graph_state)
        }
        _ => {
            let (line, col) = ctx.line_index.line_col(export_decl.span.start);
            graph_state.skipped.push(EvalUnsupported {
                path: ctx.path_str.to_owned(),
                feature: "export declaration".to_owned(),
                detail: "exported declaration kind is not supported".to_owned(),
                line,
                column: col,
            });
            Ok(())
        }
    }
}

fn collect_entry_export_default<'ast>(
    export_default: &'ast ExportDefaultDeclaration<'ast>,
    ctx: &mut EntryDeclCtx<'_, 'ast>,
    graph_state: &mut GraphLowerState,
) {
    if let ExportDefaultDeclarationKind::FunctionDeclaration(func) = &export_default.declaration {
        let name =
            func.id.as_ref().map_or_else(|| "default".to_owned(), |id| id.name.as_str().to_owned());
        if let Some(id) = &func.id {
            let helper_name = id.name.as_str().to_owned();
            let global_idx = ctx.base_helper_idx + ctx.local_helper_nodes.len();
            ctx.bindings.helper_slots.insert(helper_name.clone(), global_idx);
            ctx.local_helper_nodes.push((helper_name, FnLike::Function(func)));
        }
        ctx.export_nodes.push((name, FnLike::Function(func), export_default.span));
    } else if let Some(expr) = export_default.declaration.as_expression() {
        if let Some(fn_like) = extract_fn_like(expr) {
            ctx.export_nodes.push(("default".to_owned(), fn_like, export_default.span));
        } else if let Expression::Identifier(ident) = unwrap_ts_expr(expr) {
            ctx.pending_default_exports.push((ident.name.as_str().to_owned(), export_default.span));
        } else {
            let (line, col) = ctx.line_index.line_col(export_default.span.start);
            graph_state.skipped.push(EvalUnsupported {
                path: ctx.path_str.to_owned(),
                feature: "default export".to_owned(),
                detail: "default export expression is not a function".to_owned(),
                line,
                column: col,
            });
        }
    } else {
        let (line, col) = ctx.line_index.line_col(export_default.span.start);
        graph_state.skipped.push(EvalUnsupported {
            path: ctx.path_str.to_owned(),
            feature: "default export".to_owned(),
            detail: "default export declaration kind is not supported".to_owned(),
            line,
            column: col,
        });
    }
}

fn collect_entry_declarations<'ast>(
    body: &'ast [Statement<'ast>],
    ctx: &mut EntryDeclCtx<'_, 'ast>,
    graph_state: &mut GraphLowerState,
) -> Result<(), EvalError> {
    for stmt in body {
        match stmt {
            Statement::TSTypeAliasDeclaration(_)
            | Statement::TSInterfaceDeclaration(_)
            | Statement::ImportDeclaration(_)
            | Statement::EmptyStatement(_)
            | Statement::IfStatement(_) => {}
            Statement::VariableDeclaration(decl) => {
                collect_entry_var_decl(decl, None, ctx, graph_state)?;
            }
            Statement::FunctionDeclaration(func) => {
                if let Some(id) = &func.id {
                    let name = id.name.as_str().to_owned();
                    let global_idx = ctx.base_helper_idx + ctx.local_helper_nodes.len();
                    ctx.bindings.helper_slots.insert(name.clone(), global_idx);
                    ctx.local_helper_nodes.push((name, FnLike::Function(func)));
                } else {
                    let (line, col) = ctx.line_index.line_col(func.span.start);
                    graph_state.skipped.push(EvalUnsupported {
                        path: ctx.path_str.to_owned(),
                        feature: "function declaration".to_owned(),
                        detail: "anonymous top-level function declaration is not supported"
                            .to_owned(),
                        line,
                        column: col,
                    });
                }
            }
            Statement::ExportDeclaration(export_decl) => {
                collect_entry_export_decl(export_decl, ctx, graph_state)?;
            }
            Statement::ExportNamedDeclaration(export_named) => {
                if !export_named.export_kind.is_type() {
                    for spec in &export_named.specifiers {
                        if spec.export_kind.is_type() {
                            continue;
                        }
                        let local_name = module_export_name(&spec.local);
                        let exported_name = module_export_name(&spec.exported);
                        ctx.pending_named_exports.push((
                            local_name,
                            exported_name,
                            export_named.span,
                        ));
                    }
                }
            }
            Statement::ExportDefaultDeclaration(export_default) => {
                collect_entry_export_default(export_default, ctx, graph_state);
            }
            other => {
                let (line, col) = ctx.line_index.line_col(stmt_span(other).start);
                graph_state.skipped.push(EvalUnsupported {
                    path: ctx.path_str.to_owned(),
                    feature: "top-level statement".to_owned(),
                    detail: "top-level statement kind is not supported by tla-eval".to_owned(),
                    line,
                    column: col,
                });
            }
        }
    }
    resolve_entry_pending_exports(ctx, graph_state);
    Ok(())
}

fn resolve_entry_pending_exports(
    ctx: &mut EntryDeclCtx<'_, '_>,
    graph_state: &mut GraphLowerState,
) {
    let pending_named = std::mem::take(&mut ctx.pending_named_exports);
    for (local_name, exported_name, span) in pending_named {
        if let Some(&global_idx) = ctx.bindings.helper_slots.get(&local_name)
            && global_idx >= ctx.base_helper_idx
        {
            ctx.export_nodes.push((
                exported_name,
                ctx.local_helper_nodes[global_idx - ctx.base_helper_idx].1,
                span,
            ));
        } else {
            let (line, col) = ctx.line_index.line_col(span.start);
            graph_state.skipped.push(EvalUnsupported {
                path: ctx.path_str.to_owned(),
                feature: "named export".to_owned(),
                detail: format!(
                    "exported specifier '{local_name}' does not refer to a local function"
                ),
                line,
                column: col,
            });
        }
    }

    let pending_default = std::mem::take(&mut ctx.pending_default_exports);
    for (ident_name, span) in pending_default {
        if let Some(&global_idx) = ctx.bindings.helper_slots.get(&ident_name)
            && global_idx >= ctx.base_helper_idx
        {
            ctx.export_nodes.push((
                ident_name,
                ctx.local_helper_nodes[global_idx - ctx.base_helper_idx].1,
                span,
            ));
        } else {
            let (line, col) = ctx.line_index.line_col(span.start);
            graph_state.skipped.push(EvalUnsupported {
                path: ctx.path_str.to_owned(),
                feature: "default export".to_owned(),
                detail: format!(
                    "default export identifier '{ident_name}' does not refer to a local function"
                ),
                line,
                column: col,
            });
        }
    }
}

fn lower_entry_helpers(
    local_helper_nodes: &[(String, FnLike<'_>)],
    env: &ModuleLowerEnv<'_>,
    graph_state: &mut GraphLowerState,
) {
    lower_module_helpers(local_helper_nodes, env, graph_state);
}

fn lower_init_guards(
    body: &[Statement<'_>],
    env: &ModuleLowerEnv<'_>,
    path_str: &str,
    reaches_failed_helper: &[Option<usize>],
    graph_state: &mut GraphLowerState,
) -> Result<Vec<(Stmt, usize)>, EvalError> {
    collect_module_init_guards(body, env, path_str, graph_state)?;
    let pending = std::mem::take(&mut graph_state.pending_init_guards);
    let mut init_guards = Vec::with_capacity(pending.len());
    for guard in pending {
        if let Some(failed_idx) = guard
            .called_helpers
            .iter()
            .find_map(|&idx| reaches_failed_helper.get(idx).copied().flatten())
        {
            let failed_name = &graph_state.helpers[failed_idx].name;
            return Err(EvalError::Unsupported(EvalUnsupported {
                path: guard.path,
                feature: "unsupported helper call".to_owned(),
                detail: format!("init guard calls unsupported helper '{failed_name}'"),
                line: guard.line,
                column: guard.column,
            }));
        }
        init_guards.push((guard.stmt, guard.local_count));
    }
    Ok(init_guards)
}

fn lower_temporal_property_kind(
    name: &str,
    tag: &JsDocTag,
    params: &[ParamPlan],
    ctx: &EntryExportEnv<'_>,
    helper_errors: &[Option<EvalUnsupported>],
) -> Result<(TemporalPropKind, Vec<Vec<Value>>), String> {
    match tag.kind {
        JsDocTagKind::Always => {
            if params.is_empty() {
                Ok((TemporalPropKind::Always, vec![Vec::new()]))
            } else if params.len() == 1 {
                Ok((TemporalPropKind::AlwaysAction, Vec::new()))
            } else {
                Err(format!("'{name}': @always supports 0 parameters or 1 'before' parameter"))
            }
        }
        JsDocTagKind::Eventually
        | JsDocTagKind::AlwaysEventually
        | JsDocTagKind::EventuallyAlways => {
            let kind = match tag.kind {
                JsDocTagKind::Eventually => TemporalPropKind::Eventually,
                JsDocTagKind::AlwaysEventually => TemporalPropKind::AlwaysEventually,
                _ => TemporalPropKind::EventuallyAlways,
            };
            generate_param_tuples(params, ctx.type_env, ctx.options.domains)
                .map(|tuples| (kind, tuples))
                .map_err(|reason| format!("'{name}': {reason}"))
        }
        JsDocTagKind::LeadsTo => {
            let target_name =
                tag.detail.as_deref().and_then(|d| d.split_whitespace().next()).unwrap_or("");
            if let Some(&target_helper) = ctx.module_env.helper_slots.get(target_name)
                && helper_errors[target_helper].is_none()
                && ctx.reaches_failed_helper.get(target_helper).copied().flatten().is_none()
            {
                generate_param_tuples(params, ctx.type_env, ctx.options.domains)
                    .map(|tuples| (TemporalPropKind::LeadsTo { target_helper }, tuples))
                    .map_err(|reason| format!("'{name}': {reason}"))
            } else {
                Err(format!("'{name}': @leadsTo target '{target_name}' could not be resolved"))
            }
        }
        _ => Err(format!("'{name}': unsupported temporal tag")),
    }
}

struct EntryExportsOut {
    actions: Vec<ActionDef>,
    invariants: Vec<InvariantDef>,
    temporal_properties: Vec<TemporalPropDef>,
}

struct EntryExportEnv<'a> {
    path_str: &'a str,
    options: LowerOptions,
    line_index: &'a LineIndex,
    type_env: &'a TypeEnv,
    export_meta: &'a HashMap<String, &'a ExportedFunction>,
    module_env: &'a ModuleLowerEnv<'a>,
    reaches_failed_helper: &'a [Option<usize>],
}

fn build_temporal_export(
    name: &str,
    tag: &JsDocTag,
    params: &[ParamPlan],
    lowered_fn: LoweredFnBody,
    ctx: &EntryExportEnv<'_>,
    helper_errors: &[Option<EvalUnsupported>],
) -> Result<TemporalPropDef, String> {
    let (kind, arg_tuples) = lower_temporal_property_kind(name, tag, params, ctx, helper_errors)?;
    Ok(TemporalPropDef {
        name: intern_label(name),
        kind,
        param_slots: lowered_fn.param_slots,
        local_count: lowered_fn.local_count,
        body: lowered_fn.body,
        arg_tuples,
    })
}

fn build_action_export(
    name: &str,
    params: Vec<ParamPlan>,
    lowered_fn: LoweredFnBody,
    expects_throw: bool,
    fairness: ActionFairness,
    ctx: &EntryExportEnv<'_>,
) -> Result<ActionDef, String> {
    let arg_tuples = generate_param_tuples(&params, ctx.type_env, ctx.options.domains)?;
    let static_name = intern_label(name);
    let arg_labels: Vec<&'static str> =
        arg_tuples.iter().map(|args| format_action_label(static_name, args)).collect();

    Ok(ActionDef {
        name: static_name,
        param_names: params.into_iter().map(|p| p.name).collect(),
        param_slots: lowered_fn.param_slots,
        local_count: lowered_fn.local_count,
        body: lowered_fn.body,
        arg_tuples,
        arg_labels,
        expects_throw,
        fairness,
    })
}

impl EntryExportEnv<'_> {
    fn push_skipped(
        &self,
        span: Span,
        feature: &str,
        detail: String,
        skipped: &mut Vec<EvalUnsupported>,
    ) {
        let (line, col) = self.line_index.line_col(span.start);
        skipped.push(EvalUnsupported {
            path: self.path_str.to_owned(),
            feature: feature.to_owned(),
            detail,
            line,
            column: col,
        });
    }
}

fn lower_single_entry_export(
    name: &str,
    fn_like: FnLike<'_>,
    export_span: Span,
    ctx: &EntryExportEnv<'_>,
    graph_state: &mut GraphLowerState,
    out: &mut EntryExportsOut,
) {
    let meta = ctx.export_meta.get(name).copied();
    let tags = meta.map_or(&[][..], |m| m.tags.as_slice());

    if fn_like.is_async() {
        ctx.push_skipped(
            export_span,
            "async export",
            format!("'{name}' is async"),
            &mut graph_state.skipped,
        );
        return;
    }

    let temporal_tag = tags.iter().find(|t| t.kind.is_temporal());
    let is_explicit_invariant = tags.iter().any(|t| t.kind == JsDocTagKind::Invariant);
    let expects_throw = tags.iter().any(|t| t.kind == JsDocTagKind::Throws);
    let fairness = if tags.iter().any(|t| t.kind == JsDocTagKind::StrongFair) {
        ActionFairness::Strong
    } else if tags.iter().any(|t| t.kind == JsDocTagKind::Fair) {
        ActionFairness::Weak
    } else {
        ActionFairness::None
    };

    let lowered_fn = match lower_fn_body(name, fn_like, ctx.module_env) {
        Ok(res) => res,
        Err(unsupported) => {
            if ctx
                .module_env
                .helper_slots
                .get(name)
                .is_none_or(|&idx| graph_state.helper_errors[idx].is_none())
            {
                graph_state.skipped.push(unsupported);
            }
            return;
        }
    };
    if let Some(failed_idx) = lowered_fn
        .called_helpers
        .iter()
        .find_map(|&idx| ctx.reaches_failed_helper.get(idx).copied().flatten())
    {
        let failed_name = &graph_state.helpers[failed_idx].name;
        ctx.push_skipped(
            export_span,
            "unsupported helper call",
            format!("'{name}' calls unsupported helper '{failed_name}'"),
            &mut graph_state.skipped,
        );
        return;
    }
    let did_write_state = lowered_fn.wrote_state
        || lowered_fn
            .called_helpers
            .iter()
            .any(|&idx| graph_state.helper_wrote_state.get(idx).copied().unwrap_or(false));

    let params: Vec<ParamPlan> =
        meta.map_or_else(|| extract_param_plans(fn_like.params()), |m| m.params.clone());

    if let Some(tag) = temporal_tag {
        match build_temporal_export(name, tag, &params, lowered_fn, ctx, &graph_state.helper_errors)
        {
            Ok(prop) => out.temporal_properties.push(prop),
            Err(detail) => {
                ctx.push_skipped(
                    export_span,
                    "temporal property",
                    detail,
                    &mut graph_state.skipped,
                );
            }
        }
        return;
    }

    let return_is_bool = meta.and_then(|m| m.return_domain.as_ref()).is_some_and(|dom| {
        matches!(dom, DomainDescriptor::Boolean | DomainDescriptor::BooleanLiteral { .. })
    }) || lowered_fn.returns_bool_expr;

    if is_explicit_invariant
        || (!ctx.options.explicit_invariants
            && params.is_empty()
            && !did_write_state
            && return_is_bool)
    {
        out.invariants.push(InvariantDef {
            name: intern_label(name),
            local_count: lowered_fn.local_count,
            body: lowered_fn.body,
        });
        return;
    }

    match build_action_export(name, params, lowered_fn, expects_throw, fairness, ctx) {
        Ok(action) => out.actions.push(action),
        Err(reason) => ctx.push_skipped(
            export_span,
            "parameter domain",
            format!("'{name}': {reason}"),
            &mut graph_state.skipped,
        ),
    }
}

fn lower_entry_exports(
    export_nodes: Vec<(String, FnLike<'_>, Span)>,
    ctx: &EntryExportEnv<'_>,
    graph_state: &mut GraphLowerState,
) -> EntryExportsOut {
    let mut out = EntryExportsOut {
        actions: Vec::new(),
        invariants: Vec::new(),
        temporal_properties: Vec::new(),
    };
    for (name, fn_like, export_span) in export_nodes {
        lower_single_entry_export(&name, fn_like, export_span, ctx, graph_state, &mut out);
    }
    out
}

fn lower_entry_module(
    discovered: &DiscoveredModule,
    options: LowerOptions,
    mut graph_state: GraphLowerState,
) -> Result<LoweredModule, EvalError> {
    let path = &discovered.path;
    let path_str = discovered.display_path.clone();
    let source = &discovered.source;
    let frame_plan = extract_module_plan(path, source);

    let parse_errors: Vec<String> = frame_plan
        .diagnostics
        .iter()
        .filter(|diag| diag.phase == "parse")
        .map(|diag| format!("{}:{}: {}", diag.line, diag.column, diag.message))
        .collect();
    if !parse_errors.is_empty() {
        return Err(EvalError::Parse { path: path_str, diagnostics: parse_errors });
    }

    let source_type = SourceType::from_path(path).unwrap_or_else(|_| SourceType::tsx());
    let allocator = Allocator::default();
    let parser_ret = Parser::new(&allocator, source, source_type).parse();
    let program = &parser_ret.program;
    let line_index = LineIndex::new(source);

    let mut bindings = ModuleBindings::default();
    bind_module_imports(&program.body, discovered, &line_index, &mut graph_state, &mut bindings);
    collect_type_aliases(&program.body, &mut bindings.type_env);

    let mut export_meta: HashMap<String, &ExportedFunction> = HashMap::new();
    for func in &frame_plan.exported_functions {
        export_meta.insert(func.name.clone(), func);
    }

    let mut decl_ctx = EntryDeclCtx {
        path_str: &path_str,
        options,
        line_index: &line_index,
        base_helper_idx: graph_state.helpers.len(),
        bindings,
        local_helper_nodes: Vec::new(),
        export_nodes: Vec::new(),
        pending_named_exports: Vec::new(),
        pending_default_exports: Vec::new(),
    };
    collect_entry_declarations(&program.body, &mut decl_ctx, &mut graph_state)?;

    let env = ModuleLowerEnv {
        path: &path_str,
        line_index: &line_index,
        const_slots: &decl_ctx.bindings.const_slots,
        state_slots: &decl_ctx.bindings.state_slots,
        helper_slots: &decl_ctx.bindings.helper_slots,
        namespace_imports: &decl_ctx.bindings.namespace_imports,
    };

    lower_entry_helpers(&decl_ctx.local_helper_nodes, &env, &mut graph_state);

    let reaches_failed_helper = propagate_helper_state_writes(
        &mut graph_state.helper_wrote_state,
        &graph_state.helper_callees,
        &graph_state.helper_errors,
    );

    let init_guards = lower_init_guards(
        &program.body,
        &env,
        &path_str,
        &reaches_failed_helper,
        &mut graph_state,
    )?;

    let export_env = EntryExportEnv {
        path_str: &path_str,
        options,
        line_index: &line_index,
        type_env: &decl_ctx.bindings.type_env,
        export_meta: &export_meta,
        module_env: &env,
        reaches_failed_helper: &reaches_failed_helper,
    };
    let exports_out = lower_entry_exports(decl_ctx.export_nodes, &export_env, &mut graph_state);

    if options.fail_on_skip && !graph_state.skipped.is_empty() {
        return Err(EvalError::SkippedWithFailOnSkip {
            path: path_str,
            skipped: graph_state.skipped,
        });
    }

    Ok(LoweredModule {
        path: path_str,
        state_vars: graph_state.state_vars,
        constants: graph_state.constants,
        helpers: graph_state.helpers,
        init_guards,
        actions: exports_out.actions,
        invariants: exports_out.invariants,
        temporal_properties: exports_out.temporal_properties,
        skipped: graph_state.skipped,
    })
}
