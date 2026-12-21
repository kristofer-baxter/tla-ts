use std::collections::HashMap;
use std::path::Path;

use oxc::allocator::Allocator;
use oxc::ast::CommentKind;
use oxc::ast::ast::{
    BindingPattern, Declaration, ExportDefaultDeclarationKind, Expression, FormalParameters,
    Function, ModuleExportName, PropertyKey, Statement, TSFunctionType, TSLiteral, TSSignature,
    TSTupleElement, TSType, TSTypeName, TSTypeOperatorOperator, VariableDeclarationKind,
};
use oxc::parser::Parser;
use oxc::semantic::SemanticBuilder;
use oxc::span::{SourceType, Span};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SourceSpan {
    pub start: u32,
    pub end: u32,
    pub line: u32,
    pub column: u32,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum DomainDescriptor {
    Number,
    Boolean,
    String,
    Null,
    Undefined,
    Void,
    Any,
    Unknown,
    Never,
    BigInt,
    Symbol,
    NumberLiteral { value: f64 },
    StringLiteral { value: String },
    BooleanLiteral { value: bool },
    Union { members: Vec<DomainDescriptor> },
    Intersection { members: Vec<DomainDescriptor> },
    Array { element: Box<DomainDescriptor>, readonly: bool },
    Tuple { elements: Vec<DomainDescriptor> },
    Set { element: Box<DomainDescriptor>, readonly: bool },
    Map { key: Box<DomainDescriptor>, value: Box<DomainDescriptor>, readonly: bool },
    Object { fields: Vec<ObjectFieldDescriptor> },
    Function { params: Vec<ParamPlan>, return_domain: Box<DomainDescriptor> },
    Reference { name: String, type_args: Vec<DomainDescriptor> },
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ObjectFieldDescriptor {
    pub name: String,
    pub domain: DomainDescriptor,
    pub optional: bool,
    pub readonly: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum JsDocTagKind {
    Invariant,
    Always,
    Eventually,
    AlwaysEventually,
    EventuallyAlways,
    LeadsTo,
    Fair,
    StrongFair,
    Throws,
}

impl JsDocTagKind {
    /// Returns `true` when this `JSDoc` tag introduces a temporal/liveness property.
    #[inline]
    #[must_use]
    pub const fn is_temporal(self) -> bool {
        matches!(
            self,
            Self::Always
                | Self::Eventually
                | Self::AlwaysEventually
                | Self::EventuallyAlways
                | Self::LeadsTo
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct JsDocTag {
    pub kind: JsDocTagKind,
    pub detail: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ParamPlan {
    pub name: String,
    pub domain: Option<DomainDescriptor>,
    pub optional: bool,
    pub is_rest: bool,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct StateVariable {
    pub name: String,
    pub domain: Option<DomainDescriptor>,
    pub has_initializer: bool,
    pub span: SourceSpan,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ExportedFunction {
    pub name: String,
    pub params: Vec<ParamPlan>,
    pub return_domain: Option<DomainDescriptor>,
    pub is_async: bool,
    pub is_default: bool,
    pub tags: Vec<JsDocTag>,
    pub span: SourceSpan,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ImportEdge {
    pub source: String,
    pub specifiers: Vec<String>,
    pub is_type_only: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExportEdge {
    pub name: String,
    pub local_name: Option<String>,
    pub source: Option<String>,
    pub is_type_only: bool,
    pub is_star: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FrontendDiagnostic {
    pub phase: String,
    pub message: String,
    pub line: u32,
    pub column: u32,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FramePlan {
    pub path: String,
    pub state_variables: Vec<StateVariable>,
    pub exported_functions: Vec<ExportedFunction>,
    pub imports: Vec<ImportEdge>,
    pub exports: Vec<ExportEdge>,
    pub diagnostics: Vec<FrontendDiagnostic>,
}

/// Parses a TypeScript/TSX/JS/JSX module with OXC and extracts its `FramePlan`.
pub fn extract_module_plan(path: &Path, source: &str) -> FramePlan {
    let source_type = SourceType::from_path(path).unwrap_or_else(|_| SourceType::tsx());
    let allocator = Allocator::default();
    let parser_ret = Parser::new(&allocator, source, source_type).parse();
    let line_index = LineIndex::new(source);

    let mut diagnostics = Vec::new();
    collect_oxc_diagnostics("parse", &parser_ret.diagnostics, &line_index, &mut diagnostics);

    let semantic_ret =
        SemanticBuilder::new().with_check_syntax_error(true).build(&parser_ret.program);
    collect_oxc_diagnostics("semantic", &semantic_ret.diagnostics, &line_index, &mut diagnostics);

    let program = &parser_ret.program;
    let comments = &program.comments;

    let mut state_variables = Vec::new();
    let mut exported_functions = Vec::new();
    let mut imports = Vec::new();
    let mut exports = Vec::new();
    let mut local_functions: HashMap<String, ExportedFunction> = HashMap::new();

    for stmt in &program.body {
        collect_local_functions(stmt, source, comments, &line_index, &mut local_functions);
    }

    for stmt in &program.body {
        extract_top_level_statement(
            stmt,
            source,
            comments,
            &line_index,
            &local_functions,
            &mut state_variables,
            &mut exported_functions,
            &mut imports,
            &mut exports,
        );
    }

    FramePlan {
        path: path.to_string_lossy().into_owned(),
        state_variables,
        exported_functions,
        imports,
        exports,
        diagnostics,
    }
}

fn collect_local_functions(
    stmt: &Statement<'_>,
    source: &str,
    comments: &[oxc::ast::Comment],
    line_index: &LineIndex,
    local_functions: &mut HashMap<String, ExportedFunction>,
) {
    match stmt {
        Statement::VariableDeclaration(decl) if decl.kind != VariableDeclarationKind::Let => {
            collect_local_function_inits(decl, source, comments, line_index, local_functions);
        }
        Statement::FunctionDeclaration(func) => {
            if let Some(id) = &func.id {
                let tags = extract_jsdoc_tags(source, comments, func.span.start);
                let extracted =
                    extract_function_plan(id.name.as_str(), func, false, tags, line_index);
                local_functions.insert(id.name.as_str().to_owned(), extracted);
            }
        }
        Statement::ExportDeclaration(export_decl) => match &export_decl.declaration {
            Declaration::VariableDeclaration(var_decl)
                if var_decl.kind != VariableDeclarationKind::Let =>
            {
                let outer_tags = extract_jsdoc_tags(source, comments, export_decl.span.start);
                for declarator in &var_decl.declarations {
                    if let BindingPattern::BindingIdentifier(ident) = &declarator.id
                        && let Some(init) = &declarator.init
                        && let Some(func_plan) = extract_expr_function_plan(
                            ident.name.as_str(),
                            init,
                            false,
                            outer_tags.clone(),
                            line_index,
                        )
                    {
                        local_functions.insert(ident.name.as_str().to_owned(), func_plan);
                    }
                }
            }
            Declaration::FunctionDeclaration(func) => {
                if let Some(id) = &func.id {
                    let tags = extract_jsdoc_tags(source, comments, export_decl.span.start);
                    let extracted =
                        extract_function_plan(id.name.as_str(), func, false, tags, line_index);
                    local_functions.insert(id.name.as_str().to_owned(), extracted);
                }
            }
            _ => {}
        },
        Statement::ExportDefaultDeclaration(export_default) => {
            if let ExportDefaultDeclarationKind::FunctionDeclaration(func) =
                &export_default.declaration
                && let Some(id) = &func.id
            {
                let tags = extract_jsdoc_tags(source, comments, export_default.span.start);
                let extracted =
                    extract_function_plan(id.name.as_str(), func, false, tags, line_index);
                local_functions.insert(id.name.as_str().to_owned(), extracted);
            }
        }
        _ => {}
    }
}

#[expect(clippy::too_many_arguments, reason = "internal AST collector state")]
fn extract_top_level_statement(
    stmt: &Statement<'_>,
    source: &str,
    comments: &[oxc::ast::Comment],
    line_index: &LineIndex,
    local_functions: &HashMap<String, ExportedFunction>,
    state_variables: &mut Vec<StateVariable>,
    exported_functions: &mut Vec<ExportedFunction>,
    imports: &mut Vec<ImportEdge>,
    exports: &mut Vec<ExportEdge>,
) {
    match stmt {
        Statement::VariableDeclaration(decl) => {
            if decl.kind == VariableDeclarationKind::Let {
                collect_let_bindings(decl, line_index, state_variables);
            }
        }
        Statement::ImportDeclaration(import_decl) => {
            imports.push(extract_import_edge(import_decl));
        }
        Statement::ExportDeclaration(export_decl) => {
            let outer_tags = extract_jsdoc_tags(source, comments, export_decl.span.start);
            extract_export_declaration(
                export_decl,
                outer_tags,
                line_index,
                state_variables,
                exported_functions,
                exports,
            );
        }
        Statement::ExportNamedDeclaration(export_decl) => {
            let outer_tags = extract_jsdoc_tags(source, comments, export_decl.span.start);
            extract_export_named(
                export_decl,
                &outer_tags,
                local_functions,
                exported_functions,
                exports,
            );
        }
        Statement::ExportFromDeclaration(export_decl) => {
            extract_export_from(export_decl, exports);
        }
        Statement::ExportDefaultDeclaration(export_default) => {
            let outer_tags = extract_jsdoc_tags(source, comments, export_default.span.start);
            extract_export_default(
                export_default,
                outer_tags,
                local_functions,
                line_index,
                exported_functions,
                exports,
            );
        }
        Statement::ExportAllDeclaration(export_all) => {
            let name =
                export_all.exported.as_ref().map_or_else(|| "*".to_owned(), module_export_name);
            exports.push(ExportEdge {
                name,
                local_name: None,
                source: Some(export_all.source.value.as_str().to_owned()),
                is_type_only: export_all.export_kind.is_type(),
                is_star: true,
            });
        }
        _ => {}
    }
}

fn collect_oxc_diagnostics(
    phase: &str,
    items: &[oxc::diagnostics::OxcDiagnostic],
    line_index: &LineIndex,
    out: &mut Vec<FrontendDiagnostic>,
) {
    for err in items {
        let offset = err.labels.first().map_or(0, oxc::diagnostics::LabeledSpan::offset) as usize;
        let (line, column) = line_index.line_col(offset);
        out.push(FrontendDiagnostic {
            phase: phase.to_owned(),
            message: err.to_string(),
            line,
            column,
        });
    }
}

fn extract_import_edge(import_decl: &oxc::ast::ast::ImportDeclaration<'_>) -> ImportEdge {
    let mut specifiers = Vec::new();
    if let Some(specs) = &import_decl.specifiers {
        for spec in specs {
            match spec {
                oxc::ast::ast::ImportDeclarationSpecifier::ImportSpecifier(named) => {
                    specifiers.push(named.local.name.as_str().to_owned());
                }
                oxc::ast::ast::ImportDeclarationSpecifier::ImportDefaultSpecifier(def) => {
                    specifiers.push(format!("default as {}", def.local.name));
                }
                oxc::ast::ast::ImportDeclarationSpecifier::ImportNamespaceSpecifier(ns) => {
                    specifiers.push(format!("* as {}", ns.local.name));
                }
            }
        }
    }
    ImportEdge {
        source: import_decl.source.value.as_str().to_owned(),
        specifiers,
        is_type_only: import_decl.import_kind.is_type(),
    }
}

fn extract_export_declaration(
    export_decl: &oxc::ast::ast::ExportDeclaration<'_>,
    outer_tags: Vec<JsDocTag>,
    line_index: &LineIndex,
    state_variables: &mut Vec<StateVariable>,
    exported_functions: &mut Vec<ExportedFunction>,
    exports: &mut Vec<ExportEdge>,
) {
    match &export_decl.declaration {
        Declaration::VariableDeclaration(var_decl) => {
            if var_decl.kind == VariableDeclarationKind::Let {
                collect_let_bindings(var_decl, line_index, state_variables);
            }
            for declarator in &var_decl.declarations {
                if let BindingPattern::BindingIdentifier(ident) = &declarator.id {
                    let name = ident.name.as_str().to_owned();
                    exports.push(ExportEdge {
                        name: name.clone(),
                        local_name: Some(name.clone()),
                        source: None,
                        is_type_only: false,
                        is_star: false,
                    });
                    if let Some(init) = &declarator.init
                        && let Some(func_plan) = extract_expr_function_plan(
                            &name,
                            init,
                            false,
                            outer_tags.clone(),
                            line_index,
                        )
                    {
                        exported_functions.push(func_plan);
                    }
                }
            }
        }
        Declaration::FunctionDeclaration(func) => {
            if let Some(id) = &func.id {
                let name = id.name.as_str().to_owned();
                exports.push(ExportEdge {
                    name: name.clone(),
                    local_name: Some(name.clone()),
                    source: None,
                    is_type_only: false,
                    is_star: false,
                });
                exported_functions
                    .push(extract_function_plan(&name, func, false, outer_tags, line_index));
            }
        }
        Declaration::ClassDeclaration(class_decl) => {
            if let Some(id) = &class_decl.id {
                let name = id.name.as_str().to_owned();
                exports.push(ExportEdge {
                    name: name.clone(),
                    local_name: Some(name),
                    source: None,
                    is_type_only: false,
                    is_star: false,
                });
            }
        }
        Declaration::TSTypeAliasDeclaration(alias) => {
            let name = alias.id.name.as_str().to_owned();
            exports.push(ExportEdge {
                name: name.clone(),
                local_name: Some(name),
                source: None,
                is_type_only: true,
                is_star: false,
            });
        }
        Declaration::TSInterfaceDeclaration(iface) => {
            let name = iface.id.name.as_str().to_owned();
            exports.push(ExportEdge {
                name: name.clone(),
                local_name: Some(name),
                source: None,
                is_type_only: true,
                is_star: false,
            });
        }
        Declaration::TSEnumDeclaration(enum_decl) => {
            let name = enum_decl.id.name.as_str().to_owned();
            exports.push(ExportEdge {
                name: name.clone(),
                local_name: Some(name),
                source: None,
                is_type_only: false,
                is_star: false,
            });
        }
        _ => {}
    }
}

fn extract_export_named(
    export_decl: &oxc::ast::ast::ExportNamedDeclaration<'_>,
    outer_tags: &[JsDocTag],
    local_functions: &HashMap<String, ExportedFunction>,
    exported_functions: &mut Vec<ExportedFunction>,
    exports: &mut Vec<ExportEdge>,
) {
    let is_type_only = export_decl.export_kind.is_type();
    for spec in &export_decl.specifiers {
        let exported_name = module_export_name(&spec.exported);
        let local_name = module_export_name(&spec.local);
        let spec_is_type = is_type_only || spec.export_kind.is_type();
        exports.push(ExportEdge {
            name: exported_name.clone(),
            local_name: Some(local_name.clone()),
            source: None,
            is_type_only: spec_is_type,
            is_star: false,
        });
        if !spec_is_type && let Some(local_fn) = local_functions.get(&local_name) {
            let mut reexported = local_fn.clone();
            reexported.name = exported_name;
            if !outer_tags.is_empty() && reexported.tags.is_empty() {
                reexported.tags = outer_tags.to_vec();
            }
            exported_functions.push(reexported);
        }
    }
}

fn extract_export_from(
    export_decl: &oxc::ast::ast::ExportFromDeclaration<'_>,
    exports: &mut Vec<ExportEdge>,
) {
    let is_type_only = export_decl.export_kind.is_type();
    let reexport_source = export_decl.source.value.as_str().to_owned();
    for spec in &export_decl.specifiers {
        let exported_name = module_export_name(&spec.exported);
        let local_name = module_export_name(&spec.local);
        let spec_is_type = is_type_only || spec.export_kind.is_type();
        exports.push(ExportEdge {
            name: exported_name,
            local_name: Some(local_name),
            source: Some(reexport_source.clone()),
            is_type_only: spec_is_type,
            is_star: false,
        });
    }
}

fn extract_export_default(
    export_default: &oxc::ast::ast::ExportDefaultDeclaration<'_>,
    outer_tags: Vec<JsDocTag>,
    local_functions: &HashMap<String, ExportedFunction>,
    line_index: &LineIndex,
    exported_functions: &mut Vec<ExportedFunction>,
    exports: &mut Vec<ExportEdge>,
) {
    exports.push(ExportEdge {
        name: "default".to_owned(),
        local_name: None,
        source: None,
        is_type_only: false,
        is_star: false,
    });
    match &export_default.declaration {
        ExportDefaultDeclarationKind::FunctionDeclaration(func) => {
            let name = func
                .id
                .as_ref()
                .map_or_else(|| "default".to_owned(), |id| id.name.as_str().to_owned());
            exported_functions
                .push(extract_function_plan(&name, func, true, outer_tags, line_index));
        }
        ExportDefaultDeclarationKind::ArrowFunctionExpression(arrow) => {
            exported_functions
                .push(extract_arrow_plan("default", arrow, true, outer_tags, line_index));
        }
        ExportDefaultDeclarationKind::FunctionExpression(func) => {
            let name = func
                .id
                .as_ref()
                .map_or_else(|| "default".to_owned(), |id| id.name.as_str().to_owned());
            exported_functions
                .push(extract_function_plan(&name, func, true, outer_tags, line_index));
        }
        ExportDefaultDeclarationKind::Identifier(ident) => {
            if let Some(local_fn) = local_functions.get(ident.name.as_str()) {
                let mut def_fn = local_fn.clone();
                def_fn.is_default = true;
                if !outer_tags.is_empty() && def_fn.tags.is_empty() {
                    def_fn.tags = outer_tags;
                }
                exported_functions.push(def_fn);
            }
        }
        _ => {}
    }
}

fn collect_let_bindings(
    decl: &oxc::ast::ast::VariableDeclaration<'_>,
    line_index: &LineIndex,
    out: &mut Vec<StateVariable>,
) {
    for declarator in &decl.declarations {
        let domain =
            declarator.type_annotation.as_ref().map(|ann| lower_ts_type(&ann.type_annotation));
        let has_initializer = declarator.init.is_some();
        collect_binding_pattern(&declarator.id, domain, has_initializer, line_index, out);
    }
}

fn collect_binding_pattern(
    pattern: &BindingPattern<'_>,
    domain: Option<DomainDescriptor>,
    has_initializer: bool,
    line_index: &LineIndex,
    out: &mut Vec<StateVariable>,
) {
    match pattern {
        BindingPattern::BindingIdentifier(ident) => {
            out.push(StateVariable {
                name: ident.name.as_str().to_owned(),
                domain,
                has_initializer,
                span: line_index.span(ident.span),
            });
        }
        BindingPattern::AssignmentPattern(assign) => {
            collect_binding_pattern(&assign.left, domain, true, line_index, out);
        }
        BindingPattern::ObjectPattern(obj) => {
            for prop in &obj.properties {
                collect_binding_pattern(&prop.value, None, has_initializer, line_index, out);
            }
            if let Some(rest) = &obj.rest {
                collect_binding_pattern(&rest.argument, None, has_initializer, line_index, out);
            }
        }
        BindingPattern::ArrayPattern(arr) => {
            for elem in arr.elements.iter().flatten() {
                collect_binding_pattern(elem, None, has_initializer, line_index, out);
            }
            if let Some(rest) = &arr.rest {
                collect_binding_pattern(&rest.argument, None, has_initializer, line_index, out);
            }
        }
    }
}

fn collect_local_function_inits(
    decl: &oxc::ast::ast::VariableDeclaration<'_>,
    source: &str,
    comments: &[oxc::ast::Comment],
    line_index: &LineIndex,
    local_functions: &mut HashMap<String, ExportedFunction>,
) {
    let tags = extract_jsdoc_tags(source, comments, decl.span.start);
    for declarator in &decl.declarations {
        if let BindingPattern::BindingIdentifier(ident) = &declarator.id
            && let Some(init) = &declarator.init
            && let Some(plan) = extract_expr_function_plan(
                ident.name.as_str(),
                init,
                false,
                tags.clone(),
                line_index,
            )
        {
            local_functions.insert(ident.name.as_str().to_owned(), plan);
        }
    }
}

fn extract_expr_function_plan(
    name: &str,
    expr: &Expression<'_>,
    is_default: bool,
    tags: Vec<JsDocTag>,
    line_index: &LineIndex,
) -> Option<ExportedFunction> {
    match expr {
        Expression::ArrowFunctionExpression(arrow) => {
            Some(extract_arrow_plan(name, arrow, is_default, tags, line_index))
        }
        Expression::FunctionExpression(func) => {
            Some(extract_function_plan(name, func, is_default, tags, line_index))
        }
        Expression::ParenthesizedExpression(paren) => {
            extract_expr_function_plan(name, &paren.expression, is_default, tags, line_index)
        }
        _ => None,
    }
}

fn extract_function_plan(
    name: &str,
    func: &Function<'_>,
    is_default: bool,
    tags: Vec<JsDocTag>,
    line_index: &LineIndex,
) -> ExportedFunction {
    ExportedFunction {
        name: name.to_owned(),
        params: extract_params(&func.params),
        return_domain: func.return_type.as_ref().map(|ret| lower_ts_type(&ret.type_annotation)),
        is_async: func.r#async,
        is_default,
        tags,
        span: line_index.span(func.span),
    }
}

fn extract_arrow_plan(
    name: &str,
    arrow: &oxc::ast::ast::ArrowFunctionExpression<'_>,
    is_default: bool,
    tags: Vec<JsDocTag>,
    line_index: &LineIndex,
) -> ExportedFunction {
    ExportedFunction {
        name: name.to_owned(),
        params: extract_params(&arrow.params),
        return_domain: arrow.return_type.as_ref().map(|ret| lower_ts_type(&ret.type_annotation)),
        is_async: arrow.r#async,
        is_default,
        tags,
        span: line_index.span(arrow.span),
    }
}

fn extract_params(params: &FormalParameters<'_>) -> Vec<ParamPlan> {
    let mut out = Vec::with_capacity(params.items.len() + usize::from(params.rest.is_some()));
    for item in &params.items {
        let name = binding_pattern_name(&item.pattern);
        let domain = item.type_annotation.as_ref().map(|ann| lower_ts_type(&ann.type_annotation));
        let optional =
            item.optional || matches!(item.pattern, BindingPattern::AssignmentPattern(_));
        out.push(ParamPlan { name, domain, optional, is_rest: false });
    }
    if let Some(rest) = &params.rest {
        let name = binding_pattern_name(&rest.rest.argument);
        let domain = rest.type_annotation.as_ref().map(|ann| lower_ts_type(&ann.type_annotation));
        out.push(ParamPlan { name, domain, optional: false, is_rest: true });
    }
    out
}

fn binding_pattern_name(pattern: &BindingPattern<'_>) -> String {
    match pattern {
        BindingPattern::BindingIdentifier(ident) => ident.name.as_str().to_owned(),
        BindingPattern::AssignmentPattern(assign) => binding_pattern_name(&assign.left),
        BindingPattern::ObjectPattern(_) => "{...}".to_owned(),
        BindingPattern::ArrayPattern(_) => "[...]".to_owned(),
    }
}

fn module_export_name(name: &ModuleExportName<'_>) -> String {
    match name {
        ModuleExportName::IdentifierName(id) => id.name.as_str().to_owned(),
        ModuleExportName::IdentifierReference(id) => id.name.as_str().to_owned(),
        ModuleExportName::StringLiteral(lit) => lit.value.as_str().to_owned(),
    }
}

fn lower_ts_type(ts_type: &TSType<'_>) -> DomainDescriptor {
    match ts_type {
        TSType::TSNumberKeyword(_) => DomainDescriptor::Number,
        TSType::TSBooleanKeyword(_) => DomainDescriptor::Boolean,
        TSType::TSStringKeyword(_) => DomainDescriptor::String,
        TSType::TSNullKeyword(_) => DomainDescriptor::Null,
        TSType::TSUndefinedKeyword(_) => DomainDescriptor::Undefined,
        TSType::TSVoidKeyword(_) => DomainDescriptor::Void,
        TSType::TSAnyKeyword(_) => DomainDescriptor::Any,
        TSType::TSNeverKeyword(_) => DomainDescriptor::Never,
        TSType::TSBigIntKeyword(_) => DomainDescriptor::BigInt,
        TSType::TSSymbolKeyword(_) => DomainDescriptor::Symbol,
        TSType::TSParenthesizedType(paren) => lower_ts_type(&paren.type_annotation),
        TSType::TSLiteralType(lit) => lower_ts_literal(&lit.literal),
        TSType::TSUnionType(union) => {
            DomainDescriptor::Union { members: union.types.iter().map(lower_ts_type).collect() }
        }
        TSType::TSIntersectionType(inter) => DomainDescriptor::Intersection {
            members: inter.types.iter().map(lower_ts_type).collect(),
        },
        TSType::TSArrayType(arr) => DomainDescriptor::Array {
            element: Box::new(lower_ts_type(&arr.element_type)),
            readonly: false,
        },
        TSType::TSTypeOperatorType(op) => {
            let inner = lower_ts_type(&op.type_annotation);
            if op.operator == TSTypeOperatorOperator::Readonly {
                match inner {
                    DomainDescriptor::Array { element, .. } => {
                        DomainDescriptor::Array { element, readonly: true }
                    }
                    other => other,
                }
            } else {
                inner
            }
        }
        TSType::TSTupleType(tuple) => DomainDescriptor::Tuple {
            elements: tuple.element_types.iter().map(lower_ts_tuple_member).collect(),
        },
        TSType::TSTypeLiteral(literal) => lower_ts_type_literal(literal),
        TSType::TSFunctionType(func) => lower_ts_function_type(func),
        TSType::TSTypeReference(reference) => lower_ts_type_reference(reference),
        _ => DomainDescriptor::Unknown,
    }
}

fn lower_ts_type_literal(literal: &oxc::ast::ast::TSTypeLiteral<'_>) -> DomainDescriptor {
    let mut fields = Vec::new();
    for member in &literal.members {
        if let TSSignature::TSPropertySignature(prop) = member {
            let Some(name) = property_key_name(&prop.key) else {
                continue;
            };
            let domain = prop
                .type_annotation
                .as_ref()
                .map_or(DomainDescriptor::Any, |ann| lower_ts_type(&ann.type_annotation));
            fields.push(ObjectFieldDescriptor {
                name,
                domain,
                optional: prop.optional,
                readonly: prop.readonly,
            });
        }
    }
    DomainDescriptor::Object { fields }
}

fn lower_ts_type_reference(reference: &oxc::ast::ast::TSTypeReference<'_>) -> DomainDescriptor {
    let name = ts_type_name(&reference.type_name);
    let type_args: Vec<DomainDescriptor> = reference
        .type_arguments
        .as_ref()
        .map_or_default(|args| args.params.iter().map(lower_ts_type).collect());

    match name.as_str() {
        "Array" if type_args.len() == 1 => {
            DomainDescriptor::Array { element: Box::new(type_args[0].clone()), readonly: false }
        }
        "ReadonlyArray" if type_args.len() == 1 => {
            DomainDescriptor::Array { element: Box::new(type_args[0].clone()), readonly: true }
        }
        "Set" if type_args.len() == 1 => {
            DomainDescriptor::Set { element: Box::new(type_args[0].clone()), readonly: false }
        }
        "ReadonlySet" if type_args.len() == 1 => {
            DomainDescriptor::Set { element: Box::new(type_args[0].clone()), readonly: true }
        }
        "Map" if type_args.len() == 2 => DomainDescriptor::Map {
            key: Box::new(type_args[0].clone()),
            value: Box::new(type_args[1].clone()),
            readonly: false,
        },
        "ReadonlyMap" if type_args.len() == 2 => DomainDescriptor::Map {
            key: Box::new(type_args[0].clone()),
            value: Box::new(type_args[1].clone()),
            readonly: true,
        },
        _ => DomainDescriptor::Reference { name, type_args },
    }
}

fn lower_ts_tuple_member(elem: &TSTupleElement<'_>) -> DomainDescriptor {
    match elem {
        TSTupleElement::TSOptionalType(opt) => lower_ts_type(&opt.type_annotation),
        TSTupleElement::TSRestType(rest) => lower_ts_type(&rest.type_annotation),
        TSTupleElement::TSNamedTupleMember(named) => lower_ts_tuple_member(&named.element_type),
        other => other.as_ts_type().map_or(DomainDescriptor::Unknown, lower_ts_type),
    }
}

fn lower_ts_function_type(func: &TSFunctionType<'_>) -> DomainDescriptor {
    DomainDescriptor::Function {
        params: extract_params(&func.params),
        return_domain: Box::new(lower_ts_type(&func.return_type.type_annotation)),
    }
}

fn lower_ts_literal(lit: &TSLiteral<'_>) -> DomainDescriptor {
    match lit {
        TSLiteral::NumericLiteral(num) => DomainDescriptor::NumberLiteral { value: num.value },
        TSLiteral::StringLiteral(str_lit) => {
            DomainDescriptor::StringLiteral { value: str_lit.value.as_str().to_owned() }
        }
        TSLiteral::BooleanLiteral(bool_lit) => {
            DomainDescriptor::BooleanLiteral { value: bool_lit.value }
        }
        TSLiteral::UnaryExpression(unary) => {
            if let Expression::NumericLiteral(num) = &unary.argument {
                let value = match unary.operator {
                    oxc::ast::ast::UnaryOperator::UnaryNegation => -num.value,
                    _ => num.value,
                };
                DomainDescriptor::NumberLiteral { value }
            } else {
                DomainDescriptor::Unknown
            }
        }
        TSLiteral::TemplateLiteral(tpl) if tpl.expressions.is_empty() && tpl.quasis.len() == 1 => {
            DomainDescriptor::StringLiteral {
                value: tpl.quasis[0]
                    .value
                    .cooked
                    .as_ref()
                    .map_or_else(|| tpl.quasis[0].value.raw.as_str(), |c| c.as_str())
                    .to_owned(),
            }
        }
        _ => DomainDescriptor::Unknown,
    }
}

fn property_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str().to_owned()),
        PropertyKey::StringLiteral(lit) => Some(lit.value.as_str().to_owned()),
        PropertyKey::NumericLiteral(num) => Some(num.value.to_string()),
        _ => None,
    }
}

fn ts_type_name(name: &TSTypeName<'_>) -> String {
    match name {
        TSTypeName::IdentifierReference(id) => id.name.as_str().to_owned(),
        TSTypeName::QualifiedName(qual) => {
            format!("{}.{}", ts_type_name(&qual.left), qual.right.name)
        }
        TSTypeName::ThisExpression(_) => "this".to_owned(),
    }
}

fn extract_jsdoc_tags(
    source: &str,
    comments: &[oxc::ast::Comment],
    decl_start: u32,
) -> Vec<JsDocTag> {
    let mut tags = Vec::new();
    let idx = comments.partition_point(|comment| comment.span.end <= decl_start);
    if idx == 0 {
        return tags;
    }

    let mut target_start = decl_start as usize;
    let mut cursor = idx;
    let mut leading_jsdoc = Vec::new();

    while cursor > 0 {
        cursor -= 1;
        let comment = &comments[cursor];
        let comment_end = comment.span.end as usize;
        let Some(between) = source.get(comment_end..target_start) else {
            break;
        };
        if !between.chars().all(char::is_whitespace) {
            break;
        }
        if matches!(comment.kind, CommentKind::SingleLineBlock | CommentKind::MultiLineBlock) {
            let content = comment.content_span();
            if let Some(raw) = source.get(content.start as usize..content.end as usize)
                && raw.starts_with('*')
            {
                leading_jsdoc.push(raw);
            }
        }
        target_start = comment.span.start as usize;
    }

    for raw in leading_jsdoc.into_iter().rev() {
        for line in raw.lines() {
            let trimmed = line.trim().trim_start_matches('*').trim();
            if !trimmed.starts_with('@') {
                continue;
            }
            let (tag_word, rest) = match trimmed.split_once(char::is_whitespace) {
                Some((word, tail)) => (word, tail.trim()),
                None => (trimmed, ""),
            };
            let kind = match tag_word {
                "@invariant" => Some(JsDocTagKind::Invariant),
                "@always" => Some(JsDocTagKind::Always),
                "@eventually" => Some(JsDocTagKind::Eventually),
                "@alwaysEventually" => Some(JsDocTagKind::AlwaysEventually),
                "@eventuallyAlways" => Some(JsDocTagKind::EventuallyAlways),
                "@leadsTo" => Some(JsDocTagKind::LeadsTo),
                "@fair" => Some(JsDocTagKind::Fair),
                "@strongFair" => Some(JsDocTagKind::StrongFair),
                "@throws" => Some(JsDocTagKind::Throws),
                _ => None,
            };
            if let Some(kind) = kind {
                tags.push(JsDocTag {
                    kind,
                    detail: if rest.is_empty() { None } else { Some(rest.to_owned()) },
                });
            }
        }
    }

    tags
}

pub(crate) struct LineIndex {
    line_starts: Vec<usize>,
}

impl LineIndex {
    pub(crate) fn new(source: &str) -> Self {
        let mut line_starts = vec![0];
        for (idx, byte) in source.bytes().enumerate() {
            if byte == b'\n' {
                line_starts.push(idx + 1);
            }
        }
        Self { line_starts }
    }

    pub(crate) fn line_col(&self, offset: usize) -> (u32, u32) {
        let line_idx = self.line_starts.partition_point(|&start| start <= offset).saturating_sub(1);
        let col = offset.saturating_sub(self.line_starts[line_idx]);
        (
            u32::try_from(line_idx + 1).unwrap_or(u32::MAX),
            u32::try_from(col + 1).unwrap_or(u32::MAX),
        )
    }

    fn span(&self, span: Span) -> SourceSpan {
        let (line, column) = self.line_col(span.start as usize);
        SourceSpan { start: span.start, end: span.end, line, column }
    }
}
