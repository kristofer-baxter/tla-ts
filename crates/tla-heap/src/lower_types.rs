use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

use oxc::allocator::Allocator;
use oxc::ast::ast::{
    Declaration, Expression, ImportDeclarationSpecifier, Statement, TSLiteral, TSSignature,
    TSTupleElement, TSType, TSTypeName, TSTypeOperatorOperator, UnaryOperator,
};
use oxc::parser::Parser;
use oxc::span::SourceType;
use tla_oxc::{DomainDescriptor, ModuleGraph, ObjectFieldDescriptor, ParamPlan};

use crate::domains::TypeEnv;
use crate::error::HeapError;
use crate::lower::module_export_name_str;
use crate::lower_expr::property_key_static;

#[derive(Clone)]
enum TypeExportTarget {
    Local(String),
    ReExport(PathBuf, String),
}

struct ModuleTypeTable {
    own_aliases: HashMap<String, DomainDescriptor>,
    imports: HashMap<String, (PathBuf, String)>,
    exports: HashMap<String, TypeExportTarget>,
    export_all: Vec<PathBuf>,
}

pub(crate) struct TypeAliasResolver {
    tables: HashMap<PathBuf, ModuleTypeTable>,
    cache: HashMap<(PathBuf, String), DomainDescriptor>,
}

impl TypeAliasResolver {
    pub(crate) fn from_graph(graph: &ModuleGraph) -> Result<Self, HeapError> {
        let mut tables = HashMap::with_capacity(graph.modules.len());
        for discovered in &graph.modules {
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
            let body = &parser_ret.program.body;
            let mut own = TypeEnv::default();
            collect_type_aliases(body, &mut own);
            let mut imports = HashMap::new();
            let mut exports = HashMap::new();
            let mut export_all = Vec::new();

            for stmt in body {
                match stmt {
                    Statement::ImportDeclaration(import_decl) => {
                        if let Some(target) =
                            discovered.resolved_specifiers.get(import_decl.source.value.as_str())
                            && let Some(specifiers) = &import_decl.specifiers
                        {
                            for item in specifiers {
                                if let ImportDeclarationSpecifier::ImportSpecifier(named) = item {
                                    let imported = module_export_name_str(&named.imported);
                                    imports.insert(
                                        named.local.name.as_str().to_owned(),
                                        (target.clone(), imported),
                                    );
                                }
                            }
                        }
                    }
                    Statement::ExportDeclaration(export) => {
                        if let Declaration::TSTypeAliasDeclaration(alias) = &export.declaration {
                            let name = alias.id.name.as_str().to_owned();
                            exports.insert(name.clone(), TypeExportTarget::Local(name));
                        }
                    }
                    Statement::ExportNamedDeclaration(export_named) => {
                        for spec in &export_named.specifiers {
                            let local_name = module_export_name_str(&spec.local);
                            let exported_name = module_export_name_str(&spec.exported);
                            exports.insert(exported_name, TypeExportTarget::Local(local_name));
                        }
                    }
                    Statement::ExportFromDeclaration(export_from) => {
                        if let Some(target) =
                            discovered.resolved_specifiers.get(export_from.source.value.as_str())
                        {
                            for spec in &export_from.specifiers {
                                let source_name = module_export_name_str(&spec.local);
                                let exported_name = module_export_name_str(&spec.exported);
                                exports.insert(
                                    exported_name,
                                    TypeExportTarget::ReExport(target.clone(), source_name),
                                );
                            }
                        }
                    }
                    Statement::ExportAllDeclaration(export_all_decl) => {
                        if let Some(target) = discovered
                            .resolved_specifiers
                            .get(export_all_decl.source.value.as_str())
                        {
                            export_all.push(target.clone());
                        }
                    }
                    _ => {}
                }
            }

            tables.insert(
                discovered.path.clone(),
                ModuleTypeTable { own_aliases: own.aliases, imports, exports, export_all },
            );
        }
        Ok(Self { tables, cache: HashMap::new() })
    }

    fn resolve_exported(
        &mut self,
        path: &Path,
        exported_name: &str,
        visiting: &mut HashSet<(PathBuf, String)>,
        export_visiting: &mut HashSet<(PathBuf, String)>,
        hit_cycle: &mut bool,
    ) -> Option<DomainDescriptor> {
        let export_key = (path.to_path_buf(), exported_name.to_owned());
        if !export_visiting.insert(export_key.clone()) {
            *hit_cycle = true;
            return None;
        }
        let target_opt =
            self.tables.get(path).and_then(|table| table.exports.get(exported_name).cloned());
        let result = if let Some(target) = target_opt {
            match target {
                TypeExportTarget::Local(local_name) => {
                    self.resolve_in_scope(path, &local_name, visiting, hit_cycle)
                }
                TypeExportTarget::ReExport(target_path, source_name) => self.resolve_exported(
                    &target_path,
                    &source_name,
                    visiting,
                    export_visiting,
                    hit_cycle,
                ),
            }
        } else {
            let star_targets =
                self.tables.get(path).map_or_default(|table| table.export_all.clone());
            let mut found = None;
            for target_path in star_targets {
                if let Some(desc) = self.resolve_exported(
                    &target_path,
                    exported_name,
                    visiting,
                    export_visiting,
                    hit_cycle,
                ) {
                    found = Some(desc);
                    break;
                }
            }
            found
        };
        export_visiting.remove(&export_key);
        result
    }

    fn resolve_in_scope(
        &mut self,
        path: &Path,
        local_name: &str,
        visiting: &mut HashSet<(PathBuf, String)>,
        hit_cycle: &mut bool,
    ) -> Option<DomainDescriptor> {
        let key = (path.to_path_buf(), local_name.to_owned());
        if let Some(cached) = self.cache.get(&key) {
            return Some(cached.clone());
        }
        if !visiting.insert(key.clone()) {
            *hit_cycle = true;
            return None;
        }

        let own_desc =
            self.tables.get(path).and_then(|table| table.own_aliases.get(local_name).cloned());
        if let Some(raw_desc) = own_desc {
            let mut sub_cycle = false;
            let expanded = self.expand_in_module(path, &raw_desc, visiting, &mut sub_cycle);
            visiting.remove(&key);
            if sub_cycle {
                *hit_cycle = true;
            } else {
                self.cache.insert(key, expanded.clone());
            }
            return Some(expanded);
        }

        let import_edge =
            self.tables.get(path).and_then(|table| table.imports.get(local_name).cloned());
        if let Some((target_path, imported_name)) = import_edge {
            let mut sub_cycle = false;
            let mut export_visiting = HashSet::new();
            let res = self.resolve_exported(
                &target_path,
                &imported_name,
                visiting,
                &mut export_visiting,
                &mut sub_cycle,
            );
            visiting.remove(&key);
            if let Some(ref desc) = res {
                if sub_cycle {
                    *hit_cycle = true;
                } else {
                    self.cache.insert(key, desc.clone());
                }
            } else if sub_cycle {
                *hit_cycle = true;
            }
            return res;
        }

        visiting.remove(&key);
        None
    }

    fn expand_in_module(
        &mut self,
        path: &Path,
        desc: &DomainDescriptor,
        visiting: &mut HashSet<(PathBuf, String)>,
        hit_cycle: &mut bool,
    ) -> DomainDescriptor {
        match desc {
            DomainDescriptor::Reference { name, type_args } => {
                if type_args.is_empty()
                    && let Some(resolved) = self.resolve_in_scope(path, name, visiting, hit_cycle)
                {
                    return resolved;
                }
                DomainDescriptor::Reference {
                    name: name.clone(),
                    type_args: type_args
                        .iter()
                        .map(|arg| self.expand_in_module(path, arg, visiting, hit_cycle))
                        .collect(),
                }
            }
            DomainDescriptor::Union { members } => DomainDescriptor::Union {
                members: members
                    .iter()
                    .map(|m| self.expand_in_module(path, m, visiting, hit_cycle))
                    .collect(),
            },
            DomainDescriptor::Intersection { members } => DomainDescriptor::Intersection {
                members: members
                    .iter()
                    .map(|m| self.expand_in_module(path, m, visiting, hit_cycle))
                    .collect(),
            },
            DomainDescriptor::Array { element, readonly } => DomainDescriptor::Array {
                element: Box::new(self.expand_in_module(path, element, visiting, hit_cycle)),
                readonly: *readonly,
            },
            DomainDescriptor::Tuple { elements } => DomainDescriptor::Tuple {
                elements: elements
                    .iter()
                    .map(|el| self.expand_in_module(path, el, visiting, hit_cycle))
                    .collect(),
            },
            DomainDescriptor::Set { element, readonly } => DomainDescriptor::Set {
                element: Box::new(self.expand_in_module(path, element, visiting, hit_cycle)),
                readonly: *readonly,
            },
            DomainDescriptor::Map { key, value, readonly } => DomainDescriptor::Map {
                key: Box::new(self.expand_in_module(path, key, visiting, hit_cycle)),
                value: Box::new(self.expand_in_module(path, value, visiting, hit_cycle)),
                readonly: *readonly,
            },
            DomainDescriptor::Object { fields } => DomainDescriptor::Object {
                fields: fields
                    .iter()
                    .map(|field| ObjectFieldDescriptor {
                        name: field.name.clone(),
                        domain: self.expand_in_module(path, &field.domain, visiting, hit_cycle),
                        optional: field.optional,
                        readonly: field.readonly,
                    })
                    .collect(),
            },
            DomainDescriptor::Function { params, return_domain } => DomainDescriptor::Function {
                params: params
                    .iter()
                    .map(|param| ParamPlan {
                        name: param.name.clone(),
                        domain: param
                            .domain
                            .as_ref()
                            .map(|d| self.expand_in_module(path, d, visiting, hit_cycle)),
                        optional: param.optional,
                        is_rest: param.is_rest,
                    })
                    .collect(),
                return_domain: Box::new(self.expand_in_module(
                    path,
                    return_domain,
                    visiting,
                    hit_cycle,
                )),
            },
            other => other.clone(),
        }
    }

    pub(crate) fn build_entry_type_env(&mut self, entry_path: &Path) -> TypeEnv {
        let mut type_env = TypeEnv::default();
        let (import_names, own_names): (Vec<String>, Vec<String>) =
            self.tables.get(entry_path).map_or_else(
                || (Vec::new(), Vec::new()),
                |table| {
                    (
                        table.imports.keys().cloned().collect(),
                        table.own_aliases.keys().cloned().collect(),
                    )
                },
            );

        for name in import_names {
            let mut visiting = HashSet::new();
            let mut hit_cycle = false;
            if let Some(desc) =
                self.resolve_in_scope(entry_path, &name, &mut visiting, &mut hit_cycle)
            {
                type_env.aliases.insert(name, desc);
            }
        }
        for name in own_names {
            let mut visiting = HashSet::new();
            let mut hit_cycle = false;
            if let Some(desc) =
                self.resolve_in_scope(entry_path, &name, &mut visiting, &mut hit_cycle)
            {
                type_env.aliases.insert(name, desc);
            }
        }
        type_env
    }
}

pub(crate) fn collect_type_aliases(stmts: &[Statement<'_>], type_env: &mut TypeEnv) {
    for stmt in stmts {
        match stmt {
            Statement::TSTypeAliasDeclaration(alias) => {
                type_env
                    .aliases
                    .insert(alias.id.name.to_string(), lower_ts_type(&alias.type_annotation));
            }
            Statement::ExportDeclaration(export) => {
                if let Declaration::TSTypeAliasDeclaration(alias) = &export.declaration {
                    type_env
                        .aliases
                        .insert(alias.id.name.to_string(), lower_ts_type(&alias.type_annotation));
                }
            }
            _ => {}
        }
    }
}

pub(crate) fn lower_ts_type(ty: &TSType<'_>) -> DomainDescriptor {
    match ty {
        TSType::TSNumberKeyword(_) => DomainDescriptor::Number,
        TSType::TSBooleanKeyword(_) => DomainDescriptor::Boolean,
        TSType::TSStringKeyword(_) => DomainDescriptor::String,
        TSType::TSNullKeyword(_) => DomainDescriptor::Null,
        TSType::TSUndefinedKeyword(_) => DomainDescriptor::Undefined,
        TSType::TSVoidKeyword(_) => DomainDescriptor::Void,
        TSType::TSAnyKeyword(_) => DomainDescriptor::Any,
        TSType::TSNeverKeyword(_) => DomainDescriptor::Never,
        TSType::TSParenthesizedType(paren) => lower_ts_type(&paren.type_annotation),
        TSType::TSLiteralType(lit) => match &lit.literal {
            TSLiteral::NumericLiteral(num) => DomainDescriptor::NumberLiteral { value: num.value },
            TSLiteral::StringLiteral(text) => {
                DomainDescriptor::StringLiteral { value: text.value.to_string() }
            }
            TSLiteral::BooleanLiteral(flag) => {
                DomainDescriptor::BooleanLiteral { value: flag.value }
            }
            TSLiteral::UnaryExpression(unary) => {
                if unary.operator == UnaryOperator::UnaryNegation
                    && let Expression::NumericLiteral(num) = &unary.argument
                {
                    DomainDescriptor::NumberLiteral { value: -num.value }
                } else {
                    DomainDescriptor::Unknown
                }
            }
            _ => DomainDescriptor::Unknown,
        },
        TSType::TSUnionType(union) => {
            DomainDescriptor::Union { members: union.types.iter().map(lower_ts_type).collect() }
        }
        TSType::TSArrayType(arr) => DomainDescriptor::Array {
            element: Box::new(lower_ts_type(&arr.element_type)),
            readonly: false,
        },
        TSType::TSTupleType(tuple) => {
            let elements = tuple
                .element_types
                .iter()
                .map(|elem| match elem {
                    TSTupleElement::TSOptionalType(opt) => lower_ts_type(&opt.type_annotation),
                    TSTupleElement::TSNamedTupleMember(named) => match &named.element_type {
                        TSTupleElement::TSOptionalType(opt) => lower_ts_type(&opt.type_annotation),
                        other => lower_ts_type(other.to_ts_type()),
                    },
                    other => lower_ts_type(other.to_ts_type()),
                })
                .collect();
            DomainDescriptor::Tuple { elements }
        }
        TSType::TSTypeLiteral(lit) => {
            let mut fields = Vec::new();
            for member in &lit.members {
                if let TSSignature::TSPropertySignature(prop) = member
                    && let Ok(name) = property_key_static(&prop.key)
                    && let Some(ann) = &prop.type_annotation
                {
                    fields.push(ObjectFieldDescriptor {
                        name: name.resolve().to_string(),
                        domain: lower_ts_type(&ann.type_annotation),
                        optional: prop.optional,
                        readonly: prop.readonly,
                    });
                }
            }
            DomainDescriptor::Object { fields }
        }
        TSType::TSTypeOperatorType(op) => {
            if op.operator == TSTypeOperatorOperator::Readonly {
                lower_ts_type(&op.type_annotation)
            } else {
                DomainDescriptor::Unknown
            }
        }
        TSType::TSTypeReference(ref_ty) => {
            let name = match &ref_ty.type_name {
                TSTypeName::IdentifierReference(ident) => ident.name.to_string(),
                TSTypeName::QualifiedName(q) => q.right.name.to_string(),
                TSTypeName::ThisExpression(_) => String::from("this"),
            };
            let type_args = ref_ty
                .type_arguments
                .as_ref()
                .map_or_default(|args| args.params.iter().map(lower_ts_type).collect());
            DomainDescriptor::Reference { name, type_args }
        }
        _ => DomainDescriptor::Unknown,
    }
}
