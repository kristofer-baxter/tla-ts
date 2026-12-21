use std::collections::{BTreeSet, HashMap};
use std::path::PathBuf;

use oxc::ast::ast::{
    ArrowFunctionBody, ArrowFunctionExpression, BindingPattern, Declaration, ExportDeclaration,
    ExportDefaultDeclaration, ExportDefaultDeclarationKind, ForStatement, ForStatementInit,
    ForStatementLeft, FormalParameters, Function, FunctionBody, Statement, SwitchStatement,
    TryStatement, VariableDeclaration, VariableDeclarationKind,
};
use tla_core::intern;
use tla_oxc::is_type_only_import;

use crate::domains::{TypeEnv, resolve_domain};
use crate::error::HeapError;
use crate::ir::{
    ExportBinding, FnDef, ImportBinding, ParamDef, Pattern, Stmt, SwitchCase, UninitStateVar,
    VarDeclarator,
};
use crate::lower::{LowerOptions, Lowerer, collect_import_bindings, module_export_name_str};
use crate::lower_expr::property_key_static;
use crate::lower_mutation::collect_pattern_bindings;
use crate::lower_types::lower_ts_type;
use crate::value::FnId;

pub(crate) struct DepModuleOut {
    pub(crate) imports: Vec<ImportBinding>,
    pub(crate) stmts: Vec<Stmt>,
    pub(crate) exports: Vec<ExportBinding>,
}

pub(crate) struct EntryStmtCtx<'a> {
    pub(crate) type_env: &'a TypeEnv,
    pub(crate) options: LowerOptions,
    pub(crate) resolved_specifiers: &'a HashMap<String, PathBuf>,
    pub(crate) mod_index_by_path: &'a HashMap<PathBuf, usize>,
    pub(crate) is_in_memory: bool,
}

pub(crate) struct EntryStmtOut {
    pub(crate) imports: Vec<ImportBinding>,
    pub(crate) top_level: Vec<Stmt>,
    pub(crate) uninit_vars: Vec<UninitStateVar>,
}

impl Lowerer {
    fn lower_dep_var_decl(
        &mut self,
        var_decl: &VariableDeclaration<'_>,
        out: &mut Vec<Stmt>,
    ) -> Result<(), HeapError> {
        let mut decls = Vec::with_capacity(var_decl.declarations.len());
        for declarator in &var_decl.declarations {
            let pattern = self.lower_binding_pattern(&declarator.id)?;
            let init = declarator.init.as_ref().map(|expr| self.lower_expr(expr)).transpose()?;
            decls.push(VarDeclarator { pattern, init });
        }
        if !decls.is_empty() {
            out.push(Stmt::VarDecl {
                decls,
                is_var: var_decl.kind == VariableDeclarationKind::Var,
            });
        }
        Ok(())
    }

    fn lower_dep_export_decl(
        &mut self,
        export: &ExportDeclaration<'_>,
        out: &mut DepModuleOut,
    ) -> Result<(), HeapError> {
        match &export.declaration {
            Declaration::VariableDeclaration(var_decl) => {
                self.lower_dep_var_decl(var_decl, &mut out.stmts)?;
                for declarator in &var_decl.declarations {
                    let pat = self.lower_binding_pattern(&declarator.id)?;
                    let mut names = BTreeSet::new();
                    collect_pattern_bindings(&pat, &mut names);
                    for name in names {
                        out.exports.push(ExportBinding::Local { exported: name, local: name });
                    }
                }
            }
            Declaration::FunctionDeclaration(func) => {
                let fn_id = self.lower_function(func)?;
                if let Some(ident) = &func.id {
                    let name = intern(ident.name.as_str());
                    out.stmts.push(Stmt::FnDecl { name, fn_id });
                    out.exports.push(ExportBinding::Local { exported: name, local: name });
                }
            }
            Declaration::ClassDeclaration(class) => {
                let class_def = self.lower_class(class)?;
                let name = class_def.name;
                out.stmts.push(Stmt::ClassDecl(class_def));
                out.exports.push(ExportBinding::Local { exported: name, local: name });
            }
            Declaration::TSTypeAliasDeclaration(_) | Declaration::TSInterfaceDeclaration(_) => {}
            _ => {
                self.skipped.push(format!(
                    "{}: exported declaration is not supported by tla-heap",
                    self.path
                ));
            }
        }
        Ok(())
    }

    fn lower_dep_export_default(
        &mut self,
        export: &ExportDefaultDeclaration<'_>,
        out: &mut DepModuleOut,
    ) -> Result<(), HeapError> {
        let default_sym = intern("default");
        match &export.declaration {
            ExportDefaultDeclarationKind::FunctionDeclaration(func) => {
                let fn_id = self.lower_function(func)?;
                let local =
                    func.id.as_ref().map_or(default_sym, |ident| intern(ident.name.as_str()));
                out.stmts.push(Stmt::FnDecl { name: local, fn_id });
                out.exports.push(ExportBinding::Local { exported: default_sym, local });
            }
            ExportDefaultDeclarationKind::ClassDeclaration(class) => {
                let class_def = self.lower_class(class)?;
                let local = class_def.name;
                out.stmts.push(Stmt::ClassDecl(class_def));
                out.exports.push(ExportBinding::Local { exported: default_sym, local });
            }
            other => {
                if let Some(expr) = other.as_expression() {
                    let lowered = self.lower_expr(expr)?;
                    let local = intern("__default_export");
                    out.stmts.push(Stmt::VarDecl {
                        decls: vec![VarDeclarator {
                            pattern: Pattern::Ident(local),
                            init: Some(lowered),
                        }],
                        is_var: false,
                    });
                    out.exports.push(ExportBinding::Local { exported: default_sym, local });
                }
            }
        }
        Ok(())
    }

    pub(crate) fn lower_dep_top_level_stmt(
        &mut self,
        stmt: &Statement<'_>,
        resolved_specifiers: &HashMap<String, PathBuf>,
        mod_index_by_path: &HashMap<PathBuf, usize>,
        out: &mut DepModuleOut,
    ) -> Result<(), HeapError> {
        match stmt {
            Statement::ExportDeclaration(export) => self.lower_dep_export_decl(export, out)?,
            Statement::TSTypeAliasDeclaration(_) | Statement::TSInterfaceDeclaration(_) => {}
            Statement::ImportDeclaration(import_decl) => {
                let _ = collect_import_bindings(
                    import_decl,
                    resolved_specifiers,
                    mod_index_by_path,
                    &mut out.imports,
                );
            }
            Statement::ExportNamedDeclaration(export_named) => {
                if !export_named.export_kind.is_type() {
                    for spec in &export_named.specifiers {
                        if spec.export_kind.is_type() {
                            continue;
                        }
                        let local = intern(&module_export_name_str(&spec.local));
                        let exported = intern(&module_export_name_str(&spec.exported));
                        out.exports.push(ExportBinding::Local { exported, local });
                    }
                }
            }
            Statement::ExportFromDeclaration(export_from) => {
                if !export_from.export_kind.is_type()
                    && let Some(target) = resolved_specifiers.get(export_from.source.value.as_str())
                    && let Some(&source_mod) = mod_index_by_path.get(target)
                {
                    for spec in &export_from.specifiers {
                        if spec.export_kind.is_type() {
                            continue;
                        }
                        let source_exported = intern(&module_export_name_str(&spec.local));
                        let exported = intern(&module_export_name_str(&spec.exported));
                        out.exports.push(ExportBinding::ReExport {
                            exported,
                            source_mod,
                            source_exported,
                        });
                    }
                }
            }
            Statement::ExportAllDeclaration(export_all) => {
                if !export_all.export_kind.is_type()
                    && let Some(target) = resolved_specifiers.get(export_all.source.value.as_str())
                    && let Some(&source_mod) = mod_index_by_path.get(target)
                {
                    out.exports.push(ExportBinding::ReExportAll { source_mod });
                }
            }
            Statement::ExportDefaultDeclaration(export) => {
                self.lower_dep_export_default(export, out)?;
            }
            Statement::VariableDeclaration(var_decl) => {
                self.lower_dep_var_decl(var_decl, &mut out.stmts)?;
            }
            Statement::FunctionDeclaration(func) => {
                let fn_id = self.lower_function(func)?;
                if let Some(ident) = &func.id {
                    out.stmts.push(Stmt::FnDecl { name: intern(ident.name.as_str()), fn_id });
                }
            }
            Statement::ClassDeclaration(class) => {
                let class_def = self.lower_class(class)?;
                out.stmts.push(Stmt::ClassDecl(class_def));
            }
            other => {
                out.stmts.push(self.lower_stmt(other)?);
            }
        }
        Ok(())
    }

    pub(crate) fn lower_top_level_stmt(
        &mut self,
        stmt: &Statement<'_>,
        ctx: &EntryStmtCtx<'_>,
        out: &mut EntryStmtOut,
    ) -> Result<(), HeapError> {
        match stmt {
            Statement::ExportDeclaration(export) => {
                self.lower_declaration(
                    &export.declaration,
                    ctx.type_env,
                    ctx.options,
                    &mut out.top_level,
                    &mut out.uninit_vars,
                )?;
            }
            Statement::TSTypeAliasDeclaration(_)
            | Statement::TSInterfaceDeclaration(_)
            | Statement::ExportNamedDeclaration(_) => {}
            Statement::ImportDeclaration(import_decl) => {
                if is_type_only_import(import_decl) {
                    return Ok(());
                }
                let bound = collect_import_bindings(
                    import_decl,
                    ctx.resolved_specifiers,
                    ctx.mod_index_by_path,
                    &mut out.imports,
                );
                if !bound && ctx.is_in_memory {
                    self.skipped.push(format!(
                        "{}: import from '{}' is not resolved by tla-heap",
                        self.path, import_decl.source.value
                    ));
                }
            }
            Statement::ExportFromDeclaration(export_from) => {
                let is_type_only = export_from.export_kind.is_type()
                    || (!export_from.specifiers.is_empty()
                        && export_from.specifiers.iter().all(|spec| spec.export_kind.is_type()));
                if !is_type_only && ctx.is_in_memory {
                    self.skipped.push(format!(
                        "{}: re-export from '{}' is not supported by tla-heap",
                        self.path, export_from.source.value
                    ));
                }
            }
            Statement::ExportAllDeclaration(export_all) => {
                if !export_all.export_kind.is_type() && ctx.is_in_memory {
                    self.skipped.push(format!(
                        "{}: export * from '{}' is not supported by tla-heap",
                        self.path, export_all.source.value
                    ));
                }
            }
            Statement::ExportDefaultDeclaration(export) => match &export.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(func) => {
                    let fn_id = self.lower_function(func)?;
                    let name = func
                        .id
                        .as_ref()
                        .map_or_else(|| intern("default"), |ident| intern(ident.name.as_str()));
                    out.top_level.push(Stmt::FnDecl { name, fn_id });
                }
                ExportDefaultDeclarationKind::ClassDeclaration(class) => {
                    let class_def = self.lower_class(class)?;
                    out.top_level.push(Stmt::ClassDecl(class_def));
                }
                other => {
                    if let Some(expr) = other.as_expression() {
                        let lowered = self.lower_expr(expr)?;
                        out.top_level.push(Stmt::VarDecl {
                            decls: vec![VarDeclarator {
                                pattern: Pattern::Ident(intern("default")),
                                init: Some(lowered),
                            }],
                            is_var: false,
                        });
                    }
                }
            },
            Statement::VariableDeclaration(var_decl) => {
                self.lower_top_level_var_decl(
                    var_decl,
                    ctx.type_env,
                    ctx.options,
                    &mut out.top_level,
                    &mut out.uninit_vars,
                )?;
            }
            Statement::FunctionDeclaration(func) => {
                let fn_id = self.lower_function(func)?;
                if let Some(ident) = &func.id {
                    out.top_level.push(Stmt::FnDecl { name: intern(ident.name.as_str()), fn_id });
                }
            }
            Statement::ClassDeclaration(class) => {
                let class_def = self.lower_class(class)?;
                out.top_level.push(Stmt::ClassDecl(class_def));
            }
            other => {
                out.top_level.push(self.lower_stmt(other)?);
            }
        }
        Ok(())
    }

    fn lower_declaration(
        &mut self,
        decl: &Declaration<'_>,
        type_env: &TypeEnv,
        options: LowerOptions,
        out: &mut Vec<Stmt>,
        uninit_vars: &mut Vec<UninitStateVar>,
    ) -> Result<(), HeapError> {
        match decl {
            Declaration::VariableDeclaration(var_decl) => {
                self.lower_top_level_var_decl(var_decl, type_env, options, out, uninit_vars)?;
            }
            Declaration::FunctionDeclaration(func) => {
                let fn_id = self.lower_function(func)?;
                if let Some(ident) = &func.id {
                    out.push(Stmt::FnDecl { name: intern(ident.name.as_str()), fn_id });
                }
            }
            Declaration::ClassDeclaration(class) => {
                let class_def = self.lower_class(class)?;
                out.push(Stmt::ClassDecl(class_def));
            }
            Declaration::TSTypeAliasDeclaration(_) | Declaration::TSInterfaceDeclaration(_) => {}
            _ => {
                self.skipped.push(format!(
                    "{}: exported declaration is not supported by tla-heap",
                    self.path
                ));
            }
        }
        Ok(())
    }

    fn lower_top_level_var_decl(
        &mut self,
        var_decl: &VariableDeclaration<'_>,
        type_env: &TypeEnv,
        options: LowerOptions,
        out: &mut Vec<Stmt>,
        uninit_vars: &mut Vec<UninitStateVar>,
    ) -> Result<(), HeapError> {
        let mut decls = Vec::new();
        for declarator in &var_decl.declarations {
            if declarator.init.is_none()
                && let BindingPattern::BindingIdentifier(ident) = &declarator.id
                && let Some(type_ann) = &declarator.type_annotation
            {
                let descriptor = lower_ts_type(&type_ann.type_annotation);
                let domain = resolve_domain(&descriptor, type_env, options.domains)
                    .map_err(|reason| HeapError::Domain { name: ident.name.to_string(), reason })?;
                uninit_vars.push(UninitStateVar { name: intern(ident.name.as_str()), domain });
                continue;
            }
            let pattern = self.lower_binding_pattern(&declarator.id)?;
            let init = declarator.init.as_ref().map(|expr| self.lower_expr(expr)).transpose()?;
            decls.push(VarDeclarator { pattern, init });
        }
        if !decls.is_empty() {
            out.push(Stmt::VarDecl {
                decls,
                is_var: var_decl.kind == VariableDeclarationKind::Var,
            });
        }
        Ok(())
    }

    fn lower_var_decl_stmt(
        &mut self,
        var_decl: &VariableDeclaration<'_>,
    ) -> Result<Stmt, HeapError> {
        let mut decls = Vec::with_capacity(var_decl.declarations.len());
        for declarator in &var_decl.declarations {
            let pattern = self.lower_binding_pattern(&declarator.id)?;
            let init = declarator.init.as_ref().map(|expr| self.lower_expr(expr)).transpose()?;
            decls.push(VarDeclarator { pattern, init });
        }
        Ok(Stmt::VarDecl { decls, is_var: var_decl.kind == VariableDeclarationKind::Var })
    }

    fn lower_for_stmt(&mut self, for_stmt: &ForStatement<'_>) -> Result<Stmt, HeapError> {
        let init = match &for_stmt.init {
            None => None,
            Some(ForStatementInit::VariableDeclaration(var_decl)) => {
                Some(Box::new(self.lower_var_decl_stmt(var_decl)?))
            }
            Some(other) => Some(Box::new(Stmt::Expr(self.lower_expr(other.to_expression())?))),
        };
        let test = for_stmt.test.as_ref().map(|expr| self.lower_expr(expr)).transpose()?;
        let update = for_stmt.update.as_ref().map(|expr| self.lower_expr(expr)).transpose()?;
        let body = Box::new(self.lower_stmt(&for_stmt.body)?);
        Ok(Stmt::For { init, test, update, body })
    }

    fn lower_switch_stmt(&mut self, switch_stmt: &SwitchStatement<'_>) -> Result<Stmt, HeapError> {
        let discriminant = self.lower_expr(&switch_stmt.discriminant)?;
        let mut cases = Vec::with_capacity(switch_stmt.cases.len());
        for case in &switch_stmt.cases {
            let test = case.test.as_ref().map(|expr| self.lower_expr(expr)).transpose()?;
            let mut consequent = Vec::with_capacity(case.consequent.len());
            for item in &case.consequent {
                consequent.push(self.lower_stmt(item)?);
            }
            cases.push(SwitchCase { test, consequent });
        }
        Ok(Stmt::Switch { discriminant, cases })
    }

    fn lower_try_stmt(&mut self, try_stmt: &TryStatement<'_>) -> Result<Stmt, HeapError> {
        let mut block = Vec::with_capacity(try_stmt.block.body.len());
        for item in &try_stmt.block.body {
            block.push(self.lower_stmt(item)?);
        }
        let (catch_param, catch_body) = if let Some(handler) = &try_stmt.handler {
            let param = handler
                .param
                .as_ref()
                .map(|p| self.lower_binding_pattern(&p.pattern))
                .transpose()?;
            let mut body = Vec::with_capacity(handler.body.body.len());
            for item in &handler.body.body {
                body.push(self.lower_stmt(item)?);
            }
            (param, Some(body))
        } else {
            (None, None)
        };
        let finally_body = if let Some(finalizer) = &try_stmt.finalizer {
            let mut body = Vec::with_capacity(finalizer.body.len());
            for item in &finalizer.body {
                body.push(self.lower_stmt(item)?);
            }
            Some(body)
        } else {
            None
        };
        Ok(Stmt::Try { block, catch_param, catch_body, finally_body })
    }

    pub(crate) fn lower_stmt(&mut self, stmt: &Statement<'_>) -> Result<Stmt, HeapError> {
        match stmt {
            Statement::EmptyStatement(_)
            | Statement::TSTypeAliasDeclaration(_)
            | Statement::TSInterfaceDeclaration(_) => Ok(Stmt::Empty),
            Statement::ExpressionStatement(expr_stmt) => {
                Ok(Stmt::Expr(self.lower_expr(&expr_stmt.expression)?))
            }
            Statement::BlockStatement(block) => {
                let mut stmts = Vec::with_capacity(block.body.len());
                for item in &block.body {
                    stmts.push(self.lower_stmt(item)?);
                }
                Ok(Stmt::Block(stmts))
            }
            Statement::VariableDeclaration(var_decl) => self.lower_var_decl_stmt(var_decl),
            Statement::FunctionDeclaration(func) => {
                let fn_id = self.lower_function(func)?;
                let name = func
                    .id
                    .as_ref()
                    .map_or_else(|| intern(""), |ident| intern(ident.name.as_str()));
                Ok(Stmt::FnDecl { name, fn_id })
            }
            Statement::ClassDeclaration(class) => Ok(Stmt::ClassDecl(self.lower_class(class)?)),
            Statement::IfStatement(if_stmt) => {
                let test = self.lower_expr(&if_stmt.test)?;
                let consequent = Box::new(self.lower_stmt(&if_stmt.consequent)?);
                let alternate = if_stmt
                    .alternate
                    .as_ref()
                    .map(|alt| self.lower_stmt(alt).map(Box::new))
                    .transpose()?;
                Ok(Stmt::If { test, consequent, alternate })
            }
            Statement::WhileStatement(while_stmt) => Ok(Stmt::While {
                test: self.lower_expr(&while_stmt.test)?,
                body: Box::new(self.lower_stmt(&while_stmt.body)?),
            }),
            Statement::DoWhileStatement(do_stmt) => Ok(Stmt::DoWhile {
                body: Box::new(self.lower_stmt(&do_stmt.body)?),
                test: self.lower_expr(&do_stmt.test)?,
            }),
            Statement::ForStatement(for_stmt) => self.lower_for_stmt(for_stmt),
            Statement::ForOfStatement(for_of) => {
                let binding = self.lower_for_left(&for_of.left)?;
                let iterable = self.lower_expr(&for_of.right)?;
                let body = Box::new(self.lower_stmt(&for_of.body)?);
                Ok(Stmt::ForOf { binding, iterable, body })
            }
            Statement::ForInStatement(for_in) => {
                let binding = self.lower_for_left(&for_in.left)?;
                let object = self.lower_expr(&for_in.right)?;
                let body = Box::new(self.lower_stmt(&for_in.body)?);
                Ok(Stmt::ForIn { binding, object, body })
            }
            Statement::SwitchStatement(switch_stmt) => self.lower_switch_stmt(switch_stmt),
            Statement::TryStatement(try_stmt) => self.lower_try_stmt(try_stmt),
            Statement::ReturnStatement(ret) => Ok(Stmt::Return(
                ret.argument.as_ref().map(|expr| self.lower_expr(expr)).transpose()?,
            )),
            Statement::ThrowStatement(throw_stmt) => {
                Ok(Stmt::Throw(self.lower_expr(&throw_stmt.argument)?))
            }
            Statement::BreakStatement(_) => Ok(Stmt::Break),
            Statement::ContinueStatement(_) => Ok(Stmt::Continue),
            other => Err(HeapError::Unsupported {
                feature: String::from("statement"),
                detail: format!("{other:?}"),
            }),
        }
    }

    fn lower_for_left(&mut self, left: &ForStatementLeft<'_>) -> Result<Pattern, HeapError> {
        match left {
            ForStatementLeft::VariableDeclaration(var_decl) => {
                let first =
                    var_decl.declarations.first().ok_or_else(|| HeapError::Unsupported {
                        feature: String::from("for-loop binding"),
                        detail: String::from("empty declarator"),
                    })?;
                self.lower_binding_pattern(&first.id)
            }
            ForStatementLeft::AssignmentTargetIdentifier(ident) => {
                Ok(Pattern::Ident(intern(ident.name.as_str())))
            }
            other => Err(HeapError::Unsupported {
                feature: String::from("for-loop binding"),
                detail: format!("{other:?}"),
            }),
        }
    }

    fn lower_binding_pattern(
        &mut self,
        pattern: &BindingPattern<'_>,
    ) -> Result<Pattern, HeapError> {
        match pattern {
            BindingPattern::BindingIdentifier(ident) => {
                Ok(Pattern::Ident(intern(ident.name.as_str())))
            }
            BindingPattern::ArrayPattern(arr) => {
                let mut elements = Vec::with_capacity(arr.elements.len());
                for elem in &arr.elements {
                    elements.push(
                        elem.as_ref().map(|pat| self.lower_binding_pattern(pat)).transpose()?,
                    );
                }
                let rest = arr
                    .rest
                    .as_ref()
                    .map(|r| self.lower_binding_pattern(&r.argument).map(Box::new))
                    .transpose()?;
                Ok(Pattern::Array { elements, rest })
            }
            BindingPattern::ObjectPattern(obj) => {
                let mut props = Vec::with_capacity(obj.properties.len());
                for prop in &obj.properties {
                    let key = property_key_static(&prop.key)?;
                    let (pat, default) = match &prop.value {
                        BindingPattern::AssignmentPattern(assign) => (
                            self.lower_binding_pattern(&assign.left)?,
                            Some(self.lower_expr(&assign.right)?),
                        ),
                        other => (self.lower_binding_pattern(other)?, None),
                    };
                    props.push((key, pat, default));
                }
                let rest = match &obj.rest {
                    Some(rest_elem) => match &rest_elem.argument {
                        BindingPattern::BindingIdentifier(ident) => {
                            Some(intern(ident.name.as_str()))
                        }
                        _ => None,
                    },
                    None => None,
                };
                Ok(Pattern::Object { props, rest })
            }
            BindingPattern::AssignmentPattern(assign) => Ok(Pattern::Assign {
                left: Box::new(self.lower_binding_pattern(&assign.left)?),
                default: Box::new(self.lower_expr(&assign.right)?),
            }),
        }
    }

    fn lower_params(&mut self, params: &FormalParameters<'_>) -> Result<Vec<ParamDef>, HeapError> {
        let mut out = Vec::with_capacity(params.items.len() + usize::from(params.rest.is_some()));
        for item in &params.items {
            if item.accessibility.is_some() || item.readonly || item.r#override {
                return Err(HeapError::Unsupported {
                    feature: String::from("constructor parameter property"),
                    detail: String::from(
                        "TypeScript parameter property modifiers (public/private/protected/readonly/override) are not supported; assign `this.field = field` explicitly in the constructor",
                    ),
                });
            }
            let (pattern, default) = if let Some(init) = &item.initializer {
                (self.lower_binding_pattern(&item.pattern)?, Some(self.lower_expr(init)?))
            } else {
                match &item.pattern {
                    BindingPattern::AssignmentPattern(assign) => (
                        self.lower_binding_pattern(&assign.left)?,
                        Some(self.lower_expr(&assign.right)?),
                    ),
                    other => (self.lower_binding_pattern(other)?, None),
                }
            };
            out.push(ParamDef { pattern, default, is_rest: false });
        }
        if let Some(rest) = &params.rest {
            out.push(ParamDef {
                pattern: self.lower_binding_pattern(&rest.rest.argument)?,
                default: None,
                is_rest: true,
            });
        }
        Ok(out)
    }

    fn lower_fn_body(&mut self, body: &FunctionBody<'_>) -> Result<Vec<Stmt>, HeapError> {
        let mut out = Vec::with_capacity(body.statements.len());
        for stmt in &body.statements {
            out.push(self.lower_stmt(stmt)?);
        }
        Ok(out)
    }

    pub(crate) fn lower_function(&mut self, func: &Function<'_>) -> Result<FnId, HeapError> {
        let name = func.id.as_ref().map(|ident| intern(ident.name.as_str()));
        let params = self.lower_params(&func.params)?;
        let body = match &func.body {
            Some(fn_body) => self.lower_fn_body(fn_body)?,
            None => Vec::new(),
        };
        Ok(self.alloc_fn(FnDef { name, params, body, is_async: func.r#async, is_arrow: false }))
    }

    pub(crate) fn lower_arrow(
        &mut self,
        arrow: &ArrowFunctionExpression<'_>,
    ) -> Result<FnId, HeapError> {
        let params = self.lower_params(&arrow.params)?;
        let body = match &arrow.body {
            ArrowFunctionBody::FunctionBody(fn_body) => self.lower_fn_body(fn_body)?,
            other => match other.as_expression() {
                Some(expr) => vec![Stmt::Return(Some(self.lower_expr(expr)?))],
                None => Vec::new(),
            },
        };
        Ok(self.alloc_fn(FnDef {
            name: None,
            params,
            body,
            is_async: arrow.r#async,
            is_arrow: true,
        }))
    }
}
