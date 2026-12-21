use std::collections::HashMap;
use std::path::{Path, PathBuf};

use oxc::allocator::Allocator;
use oxc::ast::ast::{
    BindingPattern, Declaration, ExportAllDeclaration, ExportDeclaration, ExportDefaultDeclaration,
    ExportDefaultDeclarationKind, ExportFromDeclaration, Expression, ImportDeclarationSpecifier,
    ModuleExportName, Statement, VariableDeclaration, VariableDeclarationKind,
};
use oxc::parser::Parser;
use oxc::span::{SourceType, Span};
use tla_core::{Value, intern};
use tla_oxc::DiscoveredModule;

use crate::domains::{DomainResolution, TypeEnv, resolve_state_domain};
use crate::error::{EvalError, EvalUnsupported};
use crate::ir::StateVarDef;
use crate::lower::{
    FnLike, GraphLowerState, LineIndex, LowerOptions, ModuleExports, ModuleLowerEnv,
    collect_module_init_guards, eval_top_level_init, extract_fn_like, is_mutable_collection_init,
    lower_module_helpers, unwrap_ts_expr,
};
use crate::lower_stmt::stmt_span;
use crate::lower_types::{
    ModuleTypeSurface, bind_imported_type, bind_imported_type_surface, bind_namespace_type_surface,
    bind_namespace_types, collect_exported_type_aliases, collect_type_aliases, lower_ts_type,
    merge_surface_support_into_exports,
};

#[derive(Default)]
pub(crate) struct ModuleBindings {
    pub(crate) type_env: TypeEnv,
    pub(crate) const_slots: HashMap<String, usize>,
    pub(crate) state_slots: HashMap<String, usize>,
    pub(crate) helper_slots: HashMap<String, usize>,
    pub(crate) namespace_imports: HashMap<String, ModuleExports>,
}

pub(crate) fn module_export_name(name: &ModuleExportName<'_>) -> String {
    match name {
        ModuleExportName::IdentifierName(id) => id.name.as_str().to_owned(),
        ModuleExportName::IdentifierReference(id) => id.name.as_str().to_owned(),
        ModuleExportName::StringLiteral(lit) => lit.value.as_str().to_owned(),
    }
}

fn bind_imported_value(
    imported_name: &str,
    local_name: &str,
    target_exports: &ModuleExports,
    constants: &[Value],
    bindings: &mut ModuleBindings,
) -> bool {
    if let Some(&helper_idx) = target_exports.helpers.get(imported_name) {
        bindings.helper_slots.insert(local_name.to_owned(), helper_idx);
        return true;
    }
    if let Some(&state_slot) = target_exports.state_vars.get(imported_name) {
        bindings.state_slots.insert(local_name.to_owned(), state_slot);
        return true;
    }
    if let Some(&const_slot) = target_exports.constants.get(imported_name) {
        bindings.const_slots.insert(local_name.to_owned(), const_slot);
        if let Some(val) = constants.get(const_slot) {
            bindings.type_env.const_values.insert(local_name.to_owned(), val.clone());
        }
        return true;
    }
    if let Some(ns_exports) = target_exports.namespaces.get(imported_name) {
        bind_namespace_types(local_name, ns_exports, &mut bindings.type_env);
        bindings.namespace_imports.insert(local_name.to_owned(), ns_exports.clone());
        return true;
    }
    bind_imported_type(imported_name, local_name, target_exports, &mut bindings.type_env)
}

struct ImportBindingCtx<'a> {
    discovered: &'a DiscoveredModule,
    specifier: &'a str,
    target_path: &'a Path,
    decl_span: Span,
    decl_is_type: bool,
    line_index: &'a LineIndex,
    target_exports: Option<ModuleExports>,
}

fn report_missing_import_target(
    ctx: &ImportBindingCtx<'_>,
    reported_missing_target: &mut bool,
    skipped: &mut Vec<EvalUnsupported>,
) {
    if *reported_missing_target {
        return;
    }
    *reported_missing_target = true;
    let (line, col) = ctx.line_index.line_col(ctx.decl_span.start);
    skipped.push(EvalUnsupported {
        path: ctx.discovered.display_path.clone(),
        feature: "import".to_owned(),
        detail: format!(
            "resolved module '{}' for import '{}' was not lowered before '{}'",
            ctx.target_path.display(),
            ctx.specifier,
            ctx.discovered.display_path
        ),
        line,
        column: col,
    });
}

fn bind_import_specifier(
    spec: &ImportDeclarationSpecifier<'_>,
    ctx: &ImportBindingCtx<'_>,
    reported_missing_target: &mut bool,
    graph_state: &mut GraphLowerState,
    bindings: &mut ModuleBindings,
) {
    let target_surface = graph_state.type_surfaces.get(ctx.target_path);
    match spec {
        ImportDeclarationSpecifier::ImportSpecifier(named) => {
            let imported_name = module_export_name(&named.imported);
            let local_name = named.local.name.as_str();
            if ctx.decl_is_type || named.import_kind.is_type() {
                if let Some(surface) = target_surface {
                    bind_imported_type_surface(
                        &imported_name,
                        local_name,
                        surface,
                        &mut bindings.type_env,
                    );
                }
            } else if let Some(ref exports) = ctx.target_exports {
                if !bind_imported_value(
                    &imported_name,
                    local_name,
                    exports,
                    &graph_state.constants,
                    bindings,
                ) {
                    let (line, col) = ctx.line_index.line_col(named.span.start);
                    graph_state.skipped.push(EvalUnsupported {
                        path: ctx.discovered.display_path.clone(),
                        feature: "import".to_owned(),
                        detail: format!(
                            "'{imported_name}' is not an exported value or type from '{}'",
                            ctx.specifier
                        ),
                        line,
                        column: col,
                    });
                }
            } else {
                report_missing_import_target(
                    ctx,
                    reported_missing_target,
                    &mut graph_state.skipped,
                );
            }
        }
        ImportDeclarationSpecifier::ImportDefaultSpecifier(def) => {
            let local_name = def.local.name.as_str();
            if ctx.decl_is_type {
                if let Some(surface) = target_surface {
                    bind_imported_type_surface(
                        "default",
                        local_name,
                        surface,
                        &mut bindings.type_env,
                    );
                }
            } else if let Some(ref exports) = ctx.target_exports {
                if !bind_imported_value(
                    "default",
                    local_name,
                    exports,
                    &graph_state.constants,
                    bindings,
                ) {
                    let (line, col) = ctx.line_index.line_col(def.span.start);
                    graph_state.skipped.push(EvalUnsupported {
                        path: ctx.discovered.display_path.clone(),
                        feature: "import".to_owned(),
                        detail: format!("'{}' has no supported default export", ctx.specifier),
                        line,
                        column: col,
                    });
                }
            } else {
                report_missing_import_target(
                    ctx,
                    reported_missing_target,
                    &mut graph_state.skipped,
                );
            }
        }
        ImportDeclarationSpecifier::ImportNamespaceSpecifier(ns) => {
            let local_name = ns.local.name.as_str();
            if ctx.decl_is_type {
                if let Some(surface) = target_surface {
                    bind_namespace_type_surface(local_name, surface, &mut bindings.type_env);
                }
            } else if let Some(ref exports) = ctx.target_exports {
                bind_namespace_types(local_name, exports, &mut bindings.type_env);
                bindings.namespace_imports.insert(local_name.to_owned(), exports.clone());
            } else {
                report_missing_import_target(
                    ctx,
                    reported_missing_target,
                    &mut graph_state.skipped,
                );
            }
        }
    }
}

pub(crate) fn bind_module_imports(
    program_body: &[Statement<'_>],
    discovered: &DiscoveredModule,
    line_index: &LineIndex,
    graph_state: &mut GraphLowerState,
    bindings: &mut ModuleBindings,
) {
    for stmt in program_body {
        let Statement::ImportDeclaration(import_decl) = stmt else {
            continue;
        };
        let specifier = import_decl.source.value.as_str();
        let Some(target_path) = discovered.resolved_specifiers.get(specifier) else {
            continue;
        };
        let Some(specs) = &import_decl.specifiers else {
            continue;
        };
        let ctx = ImportBindingCtx {
            discovered,
            specifier,
            target_path,
            decl_span: import_decl.span,
            decl_is_type: import_decl.import_kind.is_type(),
            line_index,
            target_exports: graph_state.module_exports.get(target_path).cloned(),
        };
        let mut reported_missing_target = false;
        for spec in specs {
            bind_import_specifier(spec, &ctx, &mut reported_missing_target, graph_state, bindings);
        }
    }
}

struct DepModuleCtx<'a, 'ast> {
    discovered: &'a DiscoveredModule,
    prefix: Option<&'a str>,
    options: LowerOptions,
    line_index: &'a LineIndex,
    base_helper_idx: usize,
    bindings: ModuleBindings,
    this_exports: ModuleExports,
    local_helper_nodes: Vec<(String, FnLike<'ast>)>,
    pending_named_exports: Vec<(String, String, Span)>,
    pending_default_exports: Vec<(String, Span)>,
}

impl DepModuleCtx<'_, '_> {
    fn scope_name(&self, name: &str) -> String {
        match self.prefix {
            Some(pref) => format!("{pref}.{name}"),
            None => name.to_owned(),
        }
    }

    fn path_str(&self) -> &str {
        &self.discovered.display_path
    }
}

fn collect_dep_var_decl<'ast>(
    decl: &'ast VariableDeclaration<'ast>,
    is_exported: bool,
    ctx: &mut DepModuleCtx<'_, 'ast>,
    graph_state: &mut GraphLowerState,
) -> Result<(), EvalError> {
    let is_let = decl.kind == VariableDeclarationKind::Let;
    for declarator in &decl.declarations {
        let BindingPattern::BindingIdentifier(ident) = &declarator.id else {
            let (line, col) = ctx.line_index.line_col(declarator.span.start);
            let (feature, detail) = if is_exported {
                ("exported destructuring", "exported destructuring declaration is not supported")
            } else {
                ("destructuring declaration", "top-level destructuring is not supported")
            };
            graph_state.skipped.push(EvalUnsupported {
                path: ctx.path_str().to_owned(),
                feature: feature.to_owned(),
                detail: detail.to_owned(),
                line,
                column: col,
            });
            continue;
        };
        let name = ident.name.as_str().to_owned();
        if let Some(init) = &declarator.init {
            collect_dep_initialized_var(name, init, is_let, is_exported, ctx, graph_state)?;
        } else if is_let {
            collect_dep_uninitialized_let(name, declarator, is_exported, ctx, graph_state)?;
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
                path: ctx.path_str().to_owned(),
                feature: feature.to_owned(),
                detail,
                line,
                column: col,
            });
        }
    }
    Ok(())
}

fn collect_dep_initialized_var<'ast>(
    name: String,
    init: &'ast Expression<'ast>,
    is_let: bool,
    is_exported: bool,
    ctx: &mut DepModuleCtx<'_, 'ast>,
    graph_state: &mut GraphLowerState,
) -> Result<(), EvalError> {
    if (is_exported || !is_let)
        && let Some(fn_like) = extract_fn_like(init)
    {
        let global_idx = ctx.base_helper_idx + ctx.local_helper_nodes.len();
        ctx.bindings.helper_slots.insert(name.clone(), global_idx);
        if is_exported {
            ctx.this_exports.helpers.insert(name.clone(), global_idx);
        }
        let scoped = ctx.scope_name(&name);
        ctx.local_helper_nodes.push((scoped, fn_like));
        return Ok(());
    }
    if is_let || is_mutable_collection_init(init) {
        let init_val = eval_top_level_init(
            init,
            &graph_state.constants,
            &ctx.bindings.const_slots,
            &ctx.bindings.namespace_imports,
            ctx.path_str(),
            ctx.line_index,
        )?;
        let slot = graph_state.state_vars.len();
        let scoped = ctx.scope_name(&name);
        ctx.bindings.state_slots.insert(name.clone(), slot);
        if is_exported {
            ctx.this_exports.state_vars.insert(name, slot);
        }
        graph_state.state_vars.push(StateVarDef {
            symbol: intern(&scoped),
            name: scoped,
            initial_values: vec![init_val],
        });
        return Ok(());
    }
    let const_val = eval_top_level_init(
        init,
        &graph_state.constants,
        &ctx.bindings.const_slots,
        &ctx.bindings.namespace_imports,
        ctx.path_str(),
        ctx.line_index,
    )?;
    let idx = graph_state.constants.len();
    ctx.bindings.const_slots.insert(name.clone(), idx);
    if is_exported {
        ctx.this_exports.constants.insert(name.clone(), idx);
    }
    ctx.bindings.type_env.const_values.insert(name, const_val.clone());
    graph_state.constants.push(const_val);
    Ok(())
}

fn collect_dep_uninitialized_let(
    name: String,
    declarator: &oxc::ast::ast::VariableDeclarator<'_>,
    is_exported: bool,
    ctx: &mut DepModuleCtx<'_, '_>,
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
            path: ctx.path_str().to_owned(),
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
            let scoped = ctx.scope_name(&name);
            ctx.bindings.state_slots.insert(name.clone(), slot);
            if is_exported {
                ctx.this_exports.state_vars.insert(name, slot);
            }
            graph_state.state_vars.push(StateVarDef {
                symbol: intern(&scoped),
                name: scoped,
                initial_values: vals,
            });
            Ok(())
        }
        DomainResolution::Unsupported(reason) => {
            let (line, col) = ctx.line_index.line_col(declarator.span.start);
            Err(EvalError::Unsupported(EvalUnsupported {
                path: ctx.path_str().to_owned(),
                feature: "state variable domain".to_owned(),
                detail: format!("'{name}': {reason}"),
                line,
                column: col,
            }))
        }
    }
}

fn collect_dep_export_decl<'ast>(
    export_decl: &'ast ExportDeclaration<'ast>,
    ctx: &mut DepModuleCtx<'_, 'ast>,
    graph_state: &mut GraphLowerState,
) -> Result<(), EvalError> {
    match &export_decl.declaration {
        Declaration::TSTypeAliasDeclaration(_) | Declaration::TSInterfaceDeclaration(_) => Ok(()),
        Declaration::FunctionDeclaration(func) => {
            if let Some(id) = &func.id {
                let name = id.name.as_str().to_owned();
                let global_idx = ctx.base_helper_idx + ctx.local_helper_nodes.len();
                ctx.bindings.helper_slots.insert(name.clone(), global_idx);
                ctx.this_exports.helpers.insert(name.clone(), global_idx);
                let scoped = ctx.scope_name(&name);
                ctx.local_helper_nodes.push((scoped, FnLike::Function(func)));
            } else {
                let (line, col) = ctx.line_index.line_col(export_decl.span.start);
                graph_state.skipped.push(EvalUnsupported {
                    path: ctx.path_str().to_owned(),
                    feature: "export declaration".to_owned(),
                    detail: "anonymous exported function declaration is not supported".to_owned(),
                    line,
                    column: col,
                });
            }
            Ok(())
        }
        Declaration::VariableDeclaration(var_decl) => {
            collect_dep_var_decl(var_decl, true, ctx, graph_state)
        }
        _ => {
            let (line, col) = ctx.line_index.line_col(export_decl.span.start);
            graph_state.skipped.push(EvalUnsupported {
                path: ctx.path_str().to_owned(),
                feature: "export declaration".to_owned(),
                detail: "exported declaration kind is not supported".to_owned(),
                line,
                column: col,
            });
            Ok(())
        }
    }
}

fn collect_dep_export_default<'ast>(
    export_default: &'ast ExportDefaultDeclaration<'ast>,
    ctx: &mut DepModuleCtx<'_, 'ast>,
    graph_state: &mut GraphLowerState,
) {
    if let ExportDefaultDeclarationKind::FunctionDeclaration(func) = &export_default.declaration {
        let global_idx = ctx.base_helper_idx + ctx.local_helper_nodes.len();
        let helper_name =
            func.id.as_ref().map_or_else(|| "default".to_owned(), |id| id.name.as_str().to_owned());
        if let Some(id) = &func.id {
            ctx.bindings.helper_slots.insert(id.name.as_str().to_owned(), global_idx);
        }
        ctx.this_exports.helpers.insert("default".to_owned(), global_idx);
        let scoped = ctx.scope_name(&helper_name);
        ctx.local_helper_nodes.push((scoped, FnLike::Function(func)));
    } else if let Some(expr) = export_default.declaration.as_expression() {
        if let Some(fn_like) = extract_fn_like(expr) {
            let global_idx = ctx.base_helper_idx + ctx.local_helper_nodes.len();
            ctx.this_exports.helpers.insert("default".to_owned(), global_idx);
            let scoped = ctx.scope_name("default");
            ctx.local_helper_nodes.push((scoped, fn_like));
        } else if let Expression::Identifier(ident) = unwrap_ts_expr(expr) {
            ctx.pending_default_exports.push((ident.name.as_str().to_owned(), export_default.span));
        } else {
            let (line, col) = ctx.line_index.line_col(export_default.span.start);
            graph_state.skipped.push(EvalUnsupported {
                path: ctx.path_str().to_owned(),
                feature: "default export".to_owned(),
                detail: "default export expression is not a function".to_owned(),
                line,
                column: col,
            });
        }
    } else {
        let (line, col) = ctx.line_index.line_col(export_default.span.start);
        graph_state.skipped.push(EvalUnsupported {
            path: ctx.path_str().to_owned(),
            feature: "default export".to_owned(),
            detail: "default export declaration kind is not supported".to_owned(),
            line,
            column: col,
        });
    }
}

fn collect_dep_declarations<'ast>(
    body: &'ast [Statement<'ast>],
    ctx: &mut DepModuleCtx<'_, 'ast>,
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
                collect_dep_var_decl(decl, false, ctx, graph_state)?;
            }
            Statement::FunctionDeclaration(func) => {
                if let Some(id) = &func.id {
                    let name = id.name.as_str().to_owned();
                    let global_idx = ctx.base_helper_idx + ctx.local_helper_nodes.len();
                    ctx.bindings.helper_slots.insert(name.clone(), global_idx);
                    let scoped = ctx.scope_name(&name);
                    ctx.local_helper_nodes.push((scoped, FnLike::Function(func)));
                } else {
                    let (line, col) = ctx.line_index.line_col(func.span.start);
                    graph_state.skipped.push(EvalUnsupported {
                        path: ctx.path_str().to_owned(),
                        feature: "function declaration".to_owned(),
                        detail: "anonymous top-level function declaration is not supported"
                            .to_owned(),
                        line,
                        column: col,
                    });
                }
            }
            Statement::ExportDeclaration(export_decl) => {
                collect_dep_export_decl(export_decl, ctx, graph_state)?;
            }
            Statement::ExportNamedDeclaration(export_named) => {
                if !export_named.export_kind.is_type() {
                    for spec in &export_named.specifiers {
                        let local_name = module_export_name(&spec.local);
                        let exported_name = module_export_name(&spec.exported);
                        if spec.export_kind.is_type() {
                            if let Some(desc) = ctx.bindings.type_env.aliases.get(&local_name) {
                                ctx.this_exports
                                    .type_aliases
                                    .insert(exported_name.clone(), desc.clone());
                            }
                            if ctx.bindings.type_env.up_to_aliases.contains_key(&local_name) {
                                ctx.this_exports.up_to_aliases.insert(exported_name);
                            }
                            continue;
                        }
                        ctx.pending_named_exports.push((
                            local_name,
                            exported_name,
                            export_named.span,
                        ));
                    }
                }
            }
            Statement::ExportFromDeclaration(export_from) => {
                reexport_named(
                    export_from,
                    ctx.discovered,
                    ctx.line_index,
                    &graph_state.module_exports,
                    &graph_state.type_surfaces,
                    &mut ctx.this_exports,
                    &mut graph_state.skipped,
                );
            }
            Statement::ExportAllDeclaration(export_all) => {
                reexport_all(
                    export_all,
                    ctx.discovered,
                    ctx.line_index,
                    &graph_state.module_exports,
                    &graph_state.type_surfaces,
                    &mut ctx.this_exports,
                    &mut graph_state.skipped,
                );
            }
            Statement::ExportDefaultDeclaration(export_default) => {
                collect_dep_export_default(export_default, ctx, graph_state);
            }
            other => {
                let (line, col) = ctx.line_index.line_col(stmt_span(other).start);
                graph_state.skipped.push(EvalUnsupported {
                    path: ctx.path_str().to_owned(),
                    feature: "top-level statement".to_owned(),
                    detail: "top-level statement kind is not supported by tla-eval".to_owned(),
                    line,
                    column: col,
                });
            }
        }
    }
    Ok(())
}

fn resolve_dep_pending_exports(ctx: &mut DepModuleCtx<'_, '_>, graph_state: &mut GraphLowerState) {
    let pending_named = std::mem::take(&mut ctx.pending_named_exports);
    for (local_name, exported_name, span) in pending_named {
        if let Some(&helper_idx) = ctx.bindings.helper_slots.get(&local_name) {
            ctx.this_exports.helpers.insert(exported_name, helper_idx);
        } else if let Some(&state_slot) = ctx.bindings.state_slots.get(&local_name) {
            ctx.this_exports.state_vars.insert(exported_name, state_slot);
        } else if let Some(&const_slot) = ctx.bindings.const_slots.get(&local_name) {
            ctx.this_exports.constants.insert(exported_name, const_slot);
        } else if let Some(ns_exports) = ctx.bindings.namespace_imports.get(&local_name) {
            ctx.this_exports.namespaces.insert(exported_name, ns_exports.clone());
        } else if let Some(desc) = ctx.bindings.type_env.aliases.get(&local_name) {
            ctx.this_exports.type_aliases.insert(exported_name, desc.clone());
        } else if ctx.bindings.type_env.up_to_aliases.contains_key(&local_name) {
            ctx.this_exports.up_to_aliases.insert(exported_name);
        } else {
            let (line, col) = ctx.line_index.line_col(span.start);
            graph_state.skipped.push(EvalUnsupported {
                path: ctx.path_str().to_owned(),
                feature: "named export".to_owned(),
                detail: format!("exported specifier '{local_name}' is not defined"),
                line,
                column: col,
            });
        }
    }

    let pending_default = std::mem::take(&mut ctx.pending_default_exports);
    for (ident_name, span) in pending_default {
        if let Some(&helper_idx) = ctx.bindings.helper_slots.get(&ident_name) {
            ctx.this_exports.helpers.insert("default".to_owned(), helper_idx);
        } else if let Some(&state_slot) = ctx.bindings.state_slots.get(&ident_name) {
            ctx.this_exports.state_vars.insert("default".to_owned(), state_slot);
        } else if let Some(&const_slot) = ctx.bindings.const_slots.get(&ident_name) {
            ctx.this_exports.constants.insert("default".to_owned(), const_slot);
        } else {
            let (line, col) = ctx.line_index.line_col(span.start);
            graph_state.skipped.push(EvalUnsupported {
                path: ctx.path_str().to_owned(),
                feature: "default export".to_owned(),
                detail: format!("default export identifier '{ident_name}' is not defined"),
                line,
                column: col,
            });
        }
    }
}

pub(crate) fn lower_dependency_module(
    discovered: &DiscoveredModule,
    prefix: Option<&str>,
    options: LowerOptions,
    graph_state: &mut GraphLowerState,
) -> Result<(), EvalError> {
    let source_type = SourceType::from_path(&discovered.path).unwrap_or_else(|_| SourceType::tsx());
    let allocator = Allocator::default();
    let parser_ret = Parser::new(&allocator, &discovered.source, source_type).parse();
    let program = &parser_ret.program;
    let line_index = LineIndex::new(&discovered.source);

    let mut bindings = ModuleBindings::default();
    bind_module_imports(&program.body, discovered, &line_index, graph_state, &mut bindings);

    let mut this_exports = ModuleExports::default();
    collect_type_aliases(&program.body, &mut bindings.type_env);
    collect_exported_type_aliases(&program.body, &bindings.type_env, &mut this_exports);

    let mut ctx = DepModuleCtx {
        discovered,
        prefix,
        options,
        line_index: &line_index,
        base_helper_idx: graph_state.helpers.len(),
        bindings,
        this_exports,
        local_helper_nodes: Vec::new(),
        pending_named_exports: Vec::new(),
        pending_default_exports: Vec::new(),
    };

    collect_dep_declarations(&program.body, &mut ctx, graph_state)?;
    resolve_dep_pending_exports(&mut ctx, graph_state);

    let env = ModuleLowerEnv {
        path: &discovered.display_path,
        line_index: &line_index,
        const_slots: &ctx.bindings.const_slots,
        state_slots: &ctx.bindings.state_slots,
        helper_slots: &ctx.bindings.helper_slots,
        namespace_imports: &ctx.bindings.namespace_imports,
    };

    lower_module_helpers(&ctx.local_helper_nodes, &env, graph_state);
    collect_module_init_guards(&program.body, &env, &discovered.display_path, graph_state)?;

    graph_state.module_exports.insert(discovered.path.clone(), ctx.this_exports);
    Ok(())
}

fn reexport_named(
    export_from: &ExportFromDeclaration<'_>,
    discovered: &DiscoveredModule,
    line_index: &LineIndex,
    module_exports: &HashMap<PathBuf, ModuleExports>,
    type_surfaces: &HashMap<PathBuf, ModuleTypeSurface>,
    this_exports: &mut ModuleExports,
    skipped: &mut Vec<EvalUnsupported>,
) {
    let specifier = export_from.source.value.as_str();
    let Some(target_path) = discovered.resolved_specifiers.get(specifier) else {
        return;
    };
    let target_exports = module_exports.get(target_path);
    let target_surface = type_surfaces.get(target_path);
    let decl_is_type = export_from.export_kind.is_type();
    let mut reported_missing_target = false;
    let mut used_type_surface = false;
    for spec in &export_from.specifiers {
        let local_name = module_export_name(&spec.local);
        let exported_name = module_export_name(&spec.exported);
        if decl_is_type || spec.export_kind.is_type() {
            if let Some(surface) = target_surface {
                if let Some(desc) = surface.type_aliases.get(&local_name) {
                    this_exports.type_aliases.insert(exported_name.clone(), desc.clone());
                    used_type_surface = true;
                }
                if surface.up_to_aliases.contains(&local_name) {
                    this_exports.up_to_aliases.insert(exported_name.clone());
                    used_type_surface = true;
                }
                if let Some(ns_surface) = surface.namespaces.get(&local_name) {
                    this_exports.namespaces.insert(exported_name, ns_surface.to_module_exports());
                    used_type_surface = true;
                }
            }
            continue;
        }
        let Some(target_exports) = target_exports else {
            if !reported_missing_target {
                reported_missing_target = true;
                let (line, col) = line_index.line_col(export_from.span.start);
                skipped.push(EvalUnsupported {
                    path: discovered.display_path.clone(),
                    feature: "re-export".to_owned(),
                    detail: format!(
                        "resolved module '{}' for re-export '{specifier}' was not lowered before '{}'",
                        target_path.display(),
                        discovered.display_path
                    ),
                    line,
                    column: col,
                });
            }
            continue;
        };
        if let Some(&idx) = target_exports.helpers.get(&local_name) {
            this_exports.helpers.insert(exported_name, idx);
        } else if let Some(&slot) = target_exports.state_vars.get(&local_name) {
            this_exports.state_vars.insert(exported_name, slot);
        } else if let Some(&slot) = target_exports.constants.get(&local_name) {
            this_exports.constants.insert(exported_name, slot);
        } else if let Some(ns) = target_exports.namespaces.get(&local_name) {
            this_exports.namespaces.insert(exported_name, ns.clone());
        } else if let Some(desc) = target_exports.type_aliases.get(&local_name) {
            this_exports.type_aliases.insert(exported_name, desc.clone());
        } else if target_exports.up_to_aliases.contains(&local_name) {
            this_exports.up_to_aliases.insert(exported_name);
        } else {
            let (line, col) = line_index.line_col(spec.span.start);
            skipped.push(EvalUnsupported {
                path: discovered.display_path.clone(),
                feature: "re-export".to_owned(),
                detail: format!("'{local_name}' is not exported by '{specifier}'"),
                line,
                column: col,
            });
        }
    }
    if used_type_surface && let Some(surface) = target_surface {
        merge_surface_support_into_exports(surface, this_exports);
    }
    if let Some(target_exports) = target_exports {
        for (name, desc) in &target_exports.all_type_aliases {
            this_exports.all_type_aliases.entry(name.clone()).or_insert_with(|| desc.clone());
        }
        for name in &target_exports.all_up_to_aliases {
            this_exports.all_up_to_aliases.insert(name.clone());
        }
    }
}

fn reexport_all(
    export_all: &ExportAllDeclaration<'_>,
    discovered: &DiscoveredModule,
    line_index: &LineIndex,
    module_exports: &HashMap<PathBuf, ModuleExports>,
    type_surfaces: &HashMap<PathBuf, ModuleTypeSurface>,
    this_exports: &mut ModuleExports,
    skipped: &mut Vec<EvalUnsupported>,
) {
    let specifier = export_all.source.value.as_str();
    let Some(target_path) = discovered.resolved_specifiers.get(specifier) else {
        return;
    };
    if export_all.export_kind.is_type() {
        if let Some(surface) = type_surfaces.get(target_path) {
            if let Some(exported) = &export_all.exported {
                this_exports
                    .namespaces
                    .insert(module_export_name(exported), surface.to_module_exports());
            } else {
                for (name, desc) in &surface.type_aliases {
                    if name != "default" {
                        this_exports.type_aliases.insert(name.clone(), desc.clone());
                    }
                }
                for name in &surface.up_to_aliases {
                    if name != "default" {
                        this_exports.up_to_aliases.insert(name.clone());
                    }
                }
                for (name, ns) in &surface.namespaces {
                    if name != "default" {
                        this_exports.namespaces.insert(name.clone(), ns.to_module_exports());
                    }
                }
                merge_surface_support_into_exports(surface, this_exports);
            }
        }
        return;
    }
    let Some(target_exports) = module_exports.get(target_path) else {
        let (line, col) = line_index.line_col(export_all.span.start);
        skipped.push(EvalUnsupported {
            path: discovered.display_path.clone(),
            feature: "re-export".to_owned(),
            detail: format!(
                "resolved module '{}' for re-export '{specifier}' was not lowered before '{}'",
                target_path.display(),
                discovered.display_path
            ),
            line,
            column: col,
        });
        return;
    };
    if let Some(exported) = &export_all.exported {
        this_exports.namespaces.insert(module_export_name(exported), target_exports.clone());
        return;
    }
    for (name, &idx) in &target_exports.helpers {
        if name != "default" {
            this_exports.helpers.insert(name.clone(), idx);
        }
    }
    for (name, &slot) in &target_exports.state_vars {
        if name != "default" {
            this_exports.state_vars.insert(name.clone(), slot);
        }
    }
    for (name, &slot) in &target_exports.constants {
        if name != "default" {
            this_exports.constants.insert(name.clone(), slot);
        }
    }
    for (name, desc) in &target_exports.type_aliases {
        if name != "default" {
            this_exports.type_aliases.insert(name.clone(), desc.clone());
        }
    }
    for name in &target_exports.up_to_aliases {
        if name != "default" {
            this_exports.up_to_aliases.insert(name.clone());
        }
    }
    for (name, ns) in &target_exports.namespaces {
        if name != "default" {
            this_exports.namespaces.insert(name.clone(), ns.clone());
        }
    }
    for (name, desc) in &target_exports.all_type_aliases {
        this_exports.all_type_aliases.entry(name.clone()).or_insert_with(|| desc.clone());
    }
    for name in &target_exports.all_up_to_aliases {
        this_exports.all_up_to_aliases.insert(name.clone());
    }
}
