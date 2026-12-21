use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::PathBuf;

use oxc::allocator::Allocator;
use oxc::ast::ast::{
    BindingPattern, Declaration, Expression, FormalParameters, ImportDeclarationSpecifier,
    PropertyKey, Statement, TSLiteral, TSSignature, TSTupleElement, TSType, TSTypeAliasDeclaration,
    TSTypeName, TSTypeOperatorOperator, TSTypeQueryExprName, TSTypeReference, UnaryOperator,
};
use oxc::parser::Parser;
use oxc::span::SourceType;
use tla_oxc::{DomainDescriptor, ModuleGraph, ObjectFieldDescriptor, ParamPlan};

use crate::domains::TypeEnv;
use crate::lower::ModuleExports;
use crate::lower_deps::module_export_name;

#[derive(Debug, Default, Clone, PartialEq)]
pub(crate) struct ModuleTypeSurface {
    pub(crate) type_aliases: BTreeMap<String, DomainDescriptor>,
    pub(crate) up_to_aliases: BTreeSet<String>,
    pub(crate) all_type_aliases: BTreeMap<String, DomainDescriptor>,
    pub(crate) all_up_to_aliases: BTreeSet<String>,
    pub(crate) namespaces: BTreeMap<String, ModuleTypeSurface>,
}

impl ModuleTypeSurface {
    pub(crate) fn to_module_exports(&self) -> ModuleExports {
        ModuleExports {
            type_aliases: self.type_aliases.clone(),
            up_to_aliases: self.up_to_aliases.clone(),
            all_type_aliases: self.all_type_aliases.clone(),
            all_up_to_aliases: self.all_up_to_aliases.clone(),
            namespaces: self
                .namespaces
                .iter()
                .map(|(name, ns)| (name.clone(), ns.to_module_exports()))
                .collect(),
            ..ModuleExports::default()
        }
    }
}

enum TypeImportEdge {
    Named { target: PathBuf, imported: String, local: String },
    Namespace { target: PathBuf, local: String },
}

enum TypeReexportEdge {
    Local { local: String, exported: String },
    FromNamed { target: PathBuf, local: String, exported: String },
    FromAll { target: PathBuf, namespace: Option<String> },
}

struct ModuleTypeDecl {
    path: PathBuf,
    imports: Vec<TypeImportEdge>,
    reexports: Vec<TypeReexportEdge>,
}

pub(crate) fn bind_imported_type(
    imported_name: &str,
    local_name: &str,
    target_exports: &ModuleExports,
    type_env: &mut TypeEnv,
) -> bool {
    let mut bound = false;
    if let Some(desc) = target_exports.type_aliases.get(imported_name) {
        type_env.aliases.insert(local_name.to_owned(), desc.clone());
        bound = true;
    }
    if target_exports.up_to_aliases.contains(imported_name) {
        type_env.up_to_aliases.insert(local_name.to_owned(), true);
        bound = true;
    }
    if bound {
        merge_support_types(target_exports, type_env);
    }
    bound
}

pub(crate) fn bind_imported_type_surface(
    imported_name: &str,
    local_name: &str,
    target_surface: &ModuleTypeSurface,
    type_env: &mut TypeEnv,
) -> bool {
    let mut bound = false;
    if let Some(desc) = target_surface.type_aliases.get(imported_name) {
        type_env.aliases.insert(local_name.to_owned(), desc.clone());
        bound = true;
    }
    if target_surface.up_to_aliases.contains(imported_name) {
        type_env.up_to_aliases.insert(local_name.to_owned(), true);
        bound = true;
    }
    if let Some(ns_surface) = target_surface.namespaces.get(imported_name) {
        bind_namespace_type_surface(local_name, ns_surface, type_env);
        bound = true;
    }
    if bound {
        merge_surface_support_types_into_env(target_surface, type_env);
    }
    bound
}

pub(crate) fn bind_namespace_types(
    prefix: &str,
    ns_exports: &ModuleExports,
    type_env: &mut TypeEnv,
) {
    for (type_name, desc) in &ns_exports.type_aliases {
        type_env.aliases.insert(format!("{prefix}.{type_name}"), desc.clone());
    }
    merge_support_types(ns_exports, type_env);
}

pub(crate) fn bind_namespace_type_surface(
    prefix: &str,
    ns_surface: &ModuleTypeSurface,
    type_env: &mut TypeEnv,
) {
    for (type_name, desc) in &ns_surface.type_aliases {
        type_env.aliases.insert(format!("{prefix}.{type_name}"), desc.clone());
    }
    merge_surface_support_types_into_env(ns_surface, type_env);
}

fn merge_support_types(target_exports: &ModuleExports, type_env: &mut TypeEnv) {
    for (name, desc) in &target_exports.all_type_aliases {
        type_env.aliases.entry(name.clone()).or_insert_with(|| desc.clone());
    }
    for name in &target_exports.all_up_to_aliases {
        type_env.up_to_aliases.entry(name.clone()).or_insert(true);
    }
}

fn merge_surface_support_types_into_env(
    target_surface: &ModuleTypeSurface,
    type_env: &mut TypeEnv,
) {
    for (name, desc) in &target_surface.all_type_aliases {
        type_env.aliases.entry(name.clone()).or_insert_with(|| desc.clone());
    }
    for name in &target_surface.all_up_to_aliases {
        type_env.up_to_aliases.entry(name.clone()).or_insert(true);
    }
}

fn merge_surface_support_types(target_surface: &ModuleTypeSurface, dest: &mut ModuleTypeSurface) {
    for (name, desc) in &target_surface.all_type_aliases {
        dest.all_type_aliases.entry(name.clone()).or_insert_with(|| desc.clone());
    }
    for name in &target_surface.all_up_to_aliases {
        dest.all_up_to_aliases.insert(name.clone());
    }
}

pub(crate) fn merge_surface_support_into_exports(
    target_surface: &ModuleTypeSurface,
    this_exports: &mut ModuleExports,
) {
    for (name, desc) in &target_surface.all_type_aliases {
        this_exports.all_type_aliases.entry(name.clone()).or_insert_with(|| desc.clone());
    }
    for name in &target_surface.all_up_to_aliases {
        this_exports.all_up_to_aliases.insert(name.clone());
    }
}

fn collect_module_type_decl(
    discovered: &tla_oxc::DiscoveredModule,
) -> (ModuleTypeSurface, ModuleTypeDecl) {
    let source_type = SourceType::from_path(&discovered.path).unwrap_or_else(|_| SourceType::tsx());
    let allocator = Allocator::default();
    let parser_ret = Parser::new(&allocator, &discovered.source, source_type).parse();
    let program = &parser_ret.program;

    let mut type_env = TypeEnv::default();
    collect_type_aliases(&program.body, &mut type_env);

    let mut surface = ModuleTypeSurface {
        all_type_aliases: type_env.aliases.clone(),
        all_up_to_aliases: type_env.up_to_aliases.keys().cloned().collect(),
        ..ModuleTypeSurface::default()
    };
    let mut imports = Vec::new();
    let mut reexports = Vec::new();

    for stmt in &program.body {
        collect_stmt_type_edges(
            stmt,
            discovered,
            &type_env,
            &mut surface,
            &mut imports,
            &mut reexports,
        );
    }

    (surface, ModuleTypeDecl { path: discovered.path.clone(), imports, reexports })
}

fn collect_stmt_type_edges(
    stmt: &Statement<'_>,
    discovered: &tla_oxc::DiscoveredModule,
    type_env: &TypeEnv,
    surface: &mut ModuleTypeSurface,
    imports: &mut Vec<TypeImportEdge>,
    reexports: &mut Vec<TypeReexportEdge>,
) {
    match stmt {
        Statement::ExportDeclaration(export_decl) => match &export_decl.declaration {
            Declaration::TSTypeAliasDeclaration(alias) => {
                let name = alias.id.name.as_str().to_owned();
                if type_env.up_to_aliases.contains_key(&name) {
                    surface.up_to_aliases.insert(name);
                } else if let Some(desc) = type_env.aliases.get(&name) {
                    surface.type_aliases.insert(name, desc.clone());
                }
            }
            Declaration::TSInterfaceDeclaration(iface) => {
                let name = iface.id.name.as_str().to_owned();
                if let Some(desc) = type_env.aliases.get(&name) {
                    surface.type_aliases.insert(name, desc.clone());
                }
            }
            _ => {}
        },
        Statement::ImportDeclaration(import_decl) => {
            let specifier = import_decl.source.value.as_str();
            let Some(target) = discovered.resolved_specifiers.get(specifier) else {
                return;
            };
            let Some(specs) = &import_decl.specifiers else {
                return;
            };
            for spec in specs {
                match spec {
                    ImportDeclarationSpecifier::ImportSpecifier(named) => {
                        imports.push(TypeImportEdge::Named {
                            target: target.clone(),
                            imported: module_export_name(&named.imported),
                            local: named.local.name.as_str().to_owned(),
                        });
                    }
                    ImportDeclarationSpecifier::ImportDefaultSpecifier(def) => {
                        imports.push(TypeImportEdge::Named {
                            target: target.clone(),
                            imported: "default".to_owned(),
                            local: def.local.name.as_str().to_owned(),
                        });
                    }
                    ImportDeclarationSpecifier::ImportNamespaceSpecifier(ns) => {
                        imports.push(TypeImportEdge::Namespace {
                            target: target.clone(),
                            local: ns.local.name.as_str().to_owned(),
                        });
                    }
                }
            }
        }
        Statement::ExportNamedDeclaration(export_named) => {
            for spec in &export_named.specifiers {
                reexports.push(TypeReexportEdge::Local {
                    local: module_export_name(&spec.local),
                    exported: module_export_name(&spec.exported),
                });
            }
        }
        Statement::ExportFromDeclaration(export_from) => {
            let specifier = export_from.source.value.as_str();
            let Some(target) = discovered.resolved_specifiers.get(specifier) else {
                return;
            };
            for spec in &export_from.specifiers {
                reexports.push(TypeReexportEdge::FromNamed {
                    target: target.clone(),
                    local: module_export_name(&spec.local),
                    exported: module_export_name(&spec.exported),
                });
            }
        }
        Statement::ExportAllDeclaration(export_all) => {
            let specifier = export_all.source.value.as_str();
            let Some(target) = discovered.resolved_specifiers.get(specifier) else {
                return;
            };
            reexports.push(TypeReexportEdge::FromAll {
                target: target.clone(),
                namespace: export_all.exported.as_ref().map(module_export_name),
            });
        }
        _ => {}
    }
}

fn apply_type_import_edge(
    edge: &TypeImportEdge,
    surfaces: &HashMap<PathBuf, ModuleTypeSurface>,
    next: &mut ModuleTypeSurface,
) {
    match edge {
        TypeImportEdge::Named { target, imported, local } => {
            let Some(target_surface) = surfaces.get(target) else {
                return;
            };
            let mut found = false;
            if let Some(desc) = target_surface.type_aliases.get(imported) {
                next.all_type_aliases.entry(local.clone()).or_insert_with(|| desc.clone());
                found = true;
            }
            if target_surface.up_to_aliases.contains(imported) {
                next.all_up_to_aliases.insert(local.clone());
                found = true;
            }
            if let Some(ns_surface) = target_surface.namespaces.get(imported) {
                for (type_name, desc) in &ns_surface.type_aliases {
                    next.all_type_aliases
                        .entry(format!("{local}.{type_name}"))
                        .or_insert_with(|| desc.clone());
                }
                merge_surface_support_types(ns_surface, next);
                found = true;
            }
            if found {
                merge_surface_support_types(target_surface, next);
            }
        }
        TypeImportEdge::Namespace { target, local } => {
            let Some(target_surface) = surfaces.get(target) else {
                return;
            };
            for (type_name, desc) in &target_surface.type_aliases {
                next.all_type_aliases
                    .entry(format!("{local}.{type_name}"))
                    .or_insert_with(|| desc.clone());
            }
            merge_surface_support_types(target_surface, next);
        }
    }
}

fn apply_type_reexport_edge(
    edge: &TypeReexportEdge,
    surfaces: &HashMap<PathBuf, ModuleTypeSurface>,
    next: &mut ModuleTypeSurface,
) {
    match edge {
        TypeReexportEdge::Local { local, exported } => {
            if let Some(desc) = next.all_type_aliases.get(local).cloned() {
                next.type_aliases.insert(exported.clone(), desc);
            }
            if next.all_up_to_aliases.contains(local) {
                next.up_to_aliases.insert(exported.clone());
            }
        }
        TypeReexportEdge::FromNamed { target, local, exported } => {
            let Some(target_surface) = surfaces.get(target) else {
                return;
            };
            let mut found = false;
            if let Some(desc) = target_surface.type_aliases.get(local) {
                next.type_aliases.insert(exported.clone(), desc.clone());
                found = true;
            }
            if target_surface.up_to_aliases.contains(local) {
                next.up_to_aliases.insert(exported.clone());
                found = true;
            }
            if let Some(ns_surface) = target_surface.namespaces.get(local) {
                next.namespaces.insert(exported.clone(), ns_surface.clone());
                found = true;
            }
            if found {
                merge_surface_support_types(target_surface, next);
            }
        }
        TypeReexportEdge::FromAll { target, namespace } => {
            let Some(target_surface) = surfaces.get(target) else {
                return;
            };
            if let Some(ns_name) = namespace {
                next.namespaces.insert(ns_name.clone(), target_surface.clone());
                return;
            }
            for (name, desc) in &target_surface.type_aliases {
                if name != "default" {
                    next.type_aliases.insert(name.clone(), desc.clone());
                }
            }
            for name in &target_surface.up_to_aliases {
                if name != "default" {
                    next.up_to_aliases.insert(name.clone());
                }
            }
            for (name, ns) in &target_surface.namespaces {
                if name != "default" {
                    next.namespaces.insert(name.clone(), ns.clone());
                }
            }
            merge_surface_support_types(target_surface, next);
        }
    }
}

pub(crate) fn build_type_surfaces(graph: &ModuleGraph) -> HashMap<PathBuf, ModuleTypeSurface> {
    let mut surfaces: HashMap<PathBuf, ModuleTypeSurface> =
        HashMap::with_capacity(graph.modules.len());
    let mut decls: Vec<ModuleTypeDecl> = Vec::with_capacity(graph.modules.len());

    for discovered in &graph.modules {
        let (surface, decl) = collect_module_type_decl(discovered);
        surfaces.insert(discovered.path.clone(), surface);
        decls.push(decl);
    }

    for _ in 0..=decls.len() {
        let mut changed = false;
        for decl in &decls {
            let mut next = surfaces.get(&decl.path).cloned().unwrap_or_default();
            for import_edge in &decl.imports {
                apply_type_import_edge(import_edge, &surfaces, &mut next);
            }
            for reexport_edge in &decl.reexports {
                apply_type_reexport_edge(reexport_edge, &surfaces, &mut next);
            }
            if surfaces.get(&decl.path) != Some(&next) {
                surfaces.insert(decl.path.clone(), next);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    surfaces
}

pub(crate) fn collect_exported_type_aliases(
    body: &[Statement<'_>],
    type_env: &TypeEnv,
    exports: &mut ModuleExports,
) {
    exports.all_type_aliases.clone_from(&type_env.aliases);
    exports.all_up_to_aliases = type_env.up_to_aliases.keys().cloned().collect();
    for stmt in body {
        if let Statement::ExportDeclaration(export_decl) = stmt {
            match &export_decl.declaration {
                Declaration::TSTypeAliasDeclaration(alias) => {
                    let name = alias.id.name.as_str().to_owned();
                    if type_env.up_to_aliases.contains_key(&name) {
                        exports.up_to_aliases.insert(name);
                    } else if let Some(desc) = type_env.aliases.get(&name) {
                        exports.type_aliases.insert(name, desc.clone());
                    }
                }
                Declaration::TSInterfaceDeclaration(iface) => {
                    let name = iface.id.name.as_str().to_owned();
                    if let Some(desc) = type_env.aliases.get(&name) {
                        exports.type_aliases.insert(name, desc.clone());
                    }
                }
                _ => {}
            }
        }
    }
}

pub(crate) fn collect_type_aliases(body: &[Statement<'_>], type_env: &mut TypeEnv) {
    for stmt in body {
        match stmt {
            Statement::TSTypeAliasDeclaration(alias) => {
                register_type_alias(alias, type_env);
            }
            Statement::TSInterfaceDeclaration(iface) => {
                let fields = extract_signatures(&iface.body.body);
                type_env
                    .aliases
                    .insert(iface.id.name.as_str().to_owned(), DomainDescriptor::Object { fields });
            }
            Statement::ExportDeclaration(export_decl) => match &export_decl.declaration {
                Declaration::TSTypeAliasDeclaration(alias) => {
                    register_type_alias(alias, type_env);
                }
                Declaration::TSInterfaceDeclaration(iface) => {
                    let fields = extract_signatures(&iface.body.body);
                    type_env.aliases.insert(
                        iface.id.name.as_str().to_owned(),
                        DomainDescriptor::Object { fields },
                    );
                }
                _ => {}
            },
            _ => {}
        }
    }
}

fn register_type_alias(alias: &TSTypeAliasDeclaration<'_>, type_env: &mut TypeEnv) {
    let name = alias.id.name.as_str().to_owned();
    if matches!(alias.type_annotation, TSType::TSConditionalType(_))
        && alias.type_parameters.is_some()
        && name.eq_ignore_ascii_case("upto")
    {
        type_env.up_to_aliases.insert(name, true);
        return;
    }
    let desc = lower_ts_type(&alias.type_annotation);
    type_env.aliases.insert(name, desc);
}

pub(crate) fn extract_param_plans(params: &FormalParameters<'_>) -> Vec<ParamPlan> {
    params
        .items
        .iter()
        .map(|param| {
            let name = match &param.pattern {
                BindingPattern::BindingIdentifier(ident) => ident.name.as_str().to_owned(),
                _ => "_param".to_owned(),
            };
            let domain =
                param.type_annotation.as_ref().map(|ann| lower_ts_type(&ann.type_annotation));
            ParamPlan { name, domain, optional: param.optional, is_rest: false }
        })
        .collect()
}

fn lower_ts_literal_type(literal: &TSLiteral<'_>) -> DomainDescriptor {
    match literal {
        TSLiteral::NumericLiteral(n) => DomainDescriptor::NumberLiteral { value: n.value },
        TSLiteral::StringLiteral(s) => {
            DomainDescriptor::StringLiteral { value: s.value.as_str().to_owned() }
        }
        TSLiteral::BooleanLiteral(b) => DomainDescriptor::BooleanLiteral { value: b.value },
        TSLiteral::UnaryExpression(u) => {
            if let Expression::NumericLiteral(n) = &u.argument
                && u.operator == UnaryOperator::UnaryNegation
            {
                DomainDescriptor::NumberLiteral { value: -n.value }
            } else {
                DomainDescriptor::Unknown
            }
        }
        _ => DomainDescriptor::Unknown,
    }
}

fn lower_ts_tuple_element(elem: &TSTupleElement<'_>) -> DomainDescriptor {
    match elem {
        TSTupleElement::TSNamedTupleMember(named) => lower_ts_tuple_element(&named.element_type),
        TSTupleElement::TSOptionalType(opt) => lower_ts_type(&opt.type_annotation),
        TSTupleElement::TSRestType(rest) => lower_ts_type(&rest.type_annotation),
        other => other.as_ts_type().map_or(DomainDescriptor::Unknown, lower_ts_type),
    }
}

fn lower_ts_type_reference(type_ref: &TSTypeReference<'_>) -> DomainDescriptor {
    let name = ts_type_name_to_string(&type_ref.type_name);
    let type_args: Vec<DomainDescriptor> = type_ref
        .type_arguments
        .as_ref()
        .map_or_default(|args| args.params.iter().map(lower_ts_type).collect());
    match name.as_str() {
        "Array" | "ReadonlyArray" => DomainDescriptor::Array {
            element: Box::new(type_args.into_iter().next().unwrap_or(DomainDescriptor::Unknown)),
            readonly: name == "ReadonlyArray",
        },
        "Set" | "ReadonlySet" => DomainDescriptor::Set {
            element: Box::new(type_args.into_iter().next().unwrap_or(DomainDescriptor::Unknown)),
            readonly: name == "ReadonlySet",
        },
        "Map" | "ReadonlyMap" => {
            let mut iter = type_args.into_iter();
            DomainDescriptor::Map {
                key: Box::new(iter.next().unwrap_or(DomainDescriptor::Unknown)),
                value: Box::new(iter.next().unwrap_or(DomainDescriptor::Unknown)),
                readonly: name == "ReadonlyMap",
            }
        }
        _ => DomainDescriptor::Reference { name, type_args },
    }
}

pub(crate) fn lower_ts_type(ts_type: &TSType<'_>) -> DomainDescriptor {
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
        TSType::TSParenthesizedType(p) => lower_ts_type(&p.type_annotation),
        TSType::TSLiteralType(lit) => lower_ts_literal_type(&lit.literal),
        TSType::TSUnionType(u) => {
            DomainDescriptor::Union { members: u.types.iter().map(lower_ts_type).collect() }
        }
        TSType::TSArrayType(arr) => DomainDescriptor::Array {
            element: Box::new(lower_ts_type(&arr.element_type)),
            readonly: false,
        },
        TSType::TSTypeOperatorType(op) if op.operator == TSTypeOperatorOperator::Readonly => {
            match lower_ts_type(&op.type_annotation) {
                DomainDescriptor::Array { element, .. } => {
                    DomainDescriptor::Array { element, readonly: true }
                }
                other => other,
            }
        }
        TSType::TSTupleType(tuple) => DomainDescriptor::Tuple {
            elements: tuple.element_types.iter().map(lower_ts_tuple_element).collect(),
        },
        TSType::TSTypeLiteral(lit) => {
            DomainDescriptor::Object { fields: extract_signatures(&lit.members) }
        }
        TSType::TSTypeQuery(query) => {
            let name = match &query.expr_name {
                TSTypeQueryExprName::IdentifierReference(id) => {
                    format!("typeof {}", id.name.as_str())
                }
                _ => "typeof <expr>".to_owned(),
            };
            DomainDescriptor::Reference { name, type_args: Vec::new() }
        }
        TSType::TSTypeReference(type_ref) => lower_ts_type_reference(type_ref),
        _ => DomainDescriptor::Unknown,
    }
}

fn ts_type_name_to_string(name: &TSTypeName<'_>) -> String {
    match name {
        TSTypeName::IdentifierReference(id) => id.name.as_str().to_owned(),
        TSTypeName::QualifiedName(q) => {
            format!("{}.{}", ts_type_name_to_string(&q.left), q.right.name.as_str())
        }
        TSTypeName::ThisExpression(_) => "this".to_owned(),
    }
}

fn extract_signatures(members: &[TSSignature<'_>]) -> Vec<ObjectFieldDescriptor> {
    let mut fields = Vec::new();
    for member in members {
        if let TSSignature::TSPropertySignature(prop) = member {
            let name = match &prop.key {
                PropertyKey::StaticIdentifier(id) => id.name.as_str().to_owned(),
                PropertyKey::StringLiteral(s) => s.value.as_str().to_owned(),
                PropertyKey::NumericLiteral(n) => n.value.to_string(),
                _ => continue,
            };
            let domain = prop
                .type_annotation
                .as_ref()
                .map_or(DomainDescriptor::Unknown, |ann| lower_ts_type(&ann.type_annotation));
            fields.push(ObjectFieldDescriptor {
                name,
                domain,
                optional: prop.optional,
                readonly: prop.readonly,
            });
        }
    }
    fields
}
