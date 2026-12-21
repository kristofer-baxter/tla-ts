use std::collections::HashSet;

use oxc::ast::ast::{
    BindingPattern, Class, ClassElement, Declaration, ExportDefaultDeclarationKind,
    FormalParameters, MethodDefinition, MethodDefinitionKind, PropertyKey, Statement,
    TSAccessibility,
};
use tla_core::{Symbol, intern, intern_label};
use tla_oxc::ParamPlan;

use crate::domains::{TypeEnv, generate_param_tuples};
use crate::error::HeapError;
use crate::ir::{
    ActionFairness, AssignOp, AssignTarget, CallArg, ClassDef, Expr, FnDef, HeapAction,
    HeapInvariant, MemberKey, ParamDef, Pattern, Stmt, VarDeclarator,
};
use crate::lower::{LowerOptions, Lowerer, format_action_label, module_export_name_str};
use crate::lower_expr::property_key_static;
use crate::lower_types::lower_ts_type;
use crate::value::FnId;

pub(crate) struct ClassInstanceCtx<'a> {
    pub(crate) source: &'a str,
    pub(crate) type_env: &'a TypeEnv,
    pub(crate) options: LowerOptions,
    pub(crate) had_standalone_actions: bool,
}

pub(crate) struct ClassInstanceOut<'a> {
    pub(crate) top_level: &'a mut Vec<Stmt>,
    pub(crate) actions: &'a mut Vec<HeapAction>,
    pub(crate) invariants: &'a mut Vec<HeapInvariant>,
}

fn has_jsdoc_tag_before(source: &str, byte_offset: usize, tag: &str) -> bool {
    let prefix = source.get(..byte_offset).unwrap_or(source);
    let line_start = prefix.rfind('\n').map_or(0, |pos| pos + 1);
    let before_line = prefix.get(..line_start).unwrap_or_default().trim_end();
    if !before_line.ends_with("*/") {
        return false;
    }
    let Some(start) = before_line.rfind("/**") else {
        return false;
    };
    before_line.get(start..).is_some_and(|comment| comment.contains(tag))
}

fn has_temporal_jsdoc_before(source: &str, byte_offset: usize) -> bool {
    let prefix = source.get(..byte_offset).unwrap_or(source);
    let line_start = prefix.rfind('\n').map_or(0, |pos| pos + 1);
    let before_line = prefix.get(..line_start).unwrap_or_default().trim_end();
    if !before_line.ends_with("*/") {
        return false;
    }
    let Some(start) = before_line.rfind("/**") else {
        return false;
    };
    let Some(comment) = before_line.get(start..) else {
        return false;
    };
    comment.contains("@alwaysEventually")
        || comment.contains("@eventuallyAlways")
        || comment.contains("@leadsTo")
}

fn extract_method_param_plans(params: &FormalParameters<'_>) -> Vec<ParamPlan> {
    let mut out = Vec::with_capacity(params.items.len());
    for (idx, param) in params.items.iter().enumerate() {
        let (name, has_default) = match &param.pattern {
            BindingPattern::BindingIdentifier(id) => (id.name.as_str().to_owned(), false),
            BindingPattern::AssignmentPattern(assign) => {
                let inner_name = match &assign.left {
                    BindingPattern::BindingIdentifier(id) => id.name.as_str().to_owned(),
                    _ => format!("arg{idx}"),
                };
                (inner_name, true)
            }
            _ => (format!("arg{idx}"), false),
        };
        let domain = param.type_annotation.as_ref().map(|ann| lower_ts_type(&ann.type_annotation));
        out.push(ParamPlan {
            name,
            domain,
            optional: param.optional || has_default,
            is_rest: false,
        });
    }
    if let Some(rest) = &params.rest {
        let name = match &rest.rest.argument {
            BindingPattern::BindingIdentifier(id) => id.name.as_str().to_owned(),
            _ => String::from("rest"),
        };
        let domain = rest.type_annotation.as_ref().map(|ann| lower_ts_type(&ann.type_annotation));
        out.push(ParamPlan { name, domain, optional: false, is_rest: true });
    }
    out
}

fn collect_exported_classes<'a>(body: &'a [Statement<'a>]) -> Vec<&'a Class<'a>> {
    let mut named_exports: HashSet<String> = HashSet::new();
    for stmt in body {
        if let Statement::ExportNamedDeclaration(export_named) = stmt
            && !export_named.export_kind.is_type()
        {
            for spec in &export_named.specifiers {
                if !spec.export_kind.is_type() {
                    named_exports.insert(module_export_name_str(&spec.local));
                }
            }
        }
    }

    let mut exported_classes = Vec::new();
    for stmt in body {
        match stmt {
            Statement::ExportDeclaration(export) => {
                if let Declaration::ClassDeclaration(class) = &export.declaration {
                    exported_classes.push(class.as_ref());
                }
            }
            Statement::ExportDefaultDeclaration(export) => {
                if let ExportDefaultDeclarationKind::ClassDeclaration(class) = &export.declaration {
                    exported_classes.push(class.as_ref());
                }
            }
            Statement::ClassDeclaration(class) => {
                if let Some(id) = &class.id
                    && named_exports.contains(id.name.as_str())
                {
                    exported_classes.push(class.as_ref());
                }
            }
            _ => {}
        }
    }
    exported_classes
}

fn collect_class_public_methods<'a>(
    class: &'a Class<'a>,
) -> (usize, Vec<(Symbol, &'a MethodDefinition<'a>)>) {
    let mut required_ctor_args = 0usize;
    let mut public_methods = Vec::new();
    for element in &class.body.body {
        if let ClassElement::MethodDefinition(method) = element {
            match method.kind {
                MethodDefinitionKind::Constructor => {
                    for param in &method.value.params.items {
                        if !param.optional
                            && !matches!(param.pattern, BindingPattern::AssignmentPattern(_))
                        {
                            required_ctor_args += 1;
                        }
                    }
                }
                MethodDefinitionKind::Method if !method.r#static => {
                    if matches!(
                        method.accessibility,
                        Some(TSAccessibility::Private | TSAccessibility::Protected)
                    ) {
                        continue;
                    }
                    if matches!(method.key, PropertyKey::PrivateIdentifier(_)) {
                        continue;
                    }
                    if let Ok(method_sym) = property_key_static(&method.key) {
                        public_methods.push((method_sym, method.as_ref()));
                    }
                }
                _ => {}
            }
        }
    }
    (required_ctor_args, public_methods)
}

impl Lowerer {
    fn register_class_method_wrapper(
        &mut self,
        class_name_str: &str,
        inst_sym: Symbol,
        method_sym: Symbol,
        method: &MethodDefinition<'_>,
        ctx: &ClassInstanceCtx<'_>,
        out: &mut ClassInstanceOut<'_>,
    ) -> Result<(), HeapError> {
        let method_name = method_sym.resolve().to_string();
        let full_name = format!("{class_name_str}.{method_name}");
        let offset = method.span.start as usize;

        if has_temporal_jsdoc_before(ctx.source, offset) {
            self.skipped.push(format!(
                "{}: temporal property '{full_name}' is not checked by tla-heap",
                self.path
            ));
            return Ok(());
        }
        let is_explicit_inv = has_jsdoc_tag_before(ctx.source, offset, "@invariant");
        let expects_throw = has_jsdoc_tag_before(ctx.source, offset, "@throws");

        let param_plans = extract_method_param_plans(&method.value.params);
        let wrapper_sym = intern(&format!("__tla_class_{class_name_str}_{method_name}"));
        let mut wrapper_params = Vec::with_capacity(param_plans.len());
        let mut call_args = Vec::with_capacity(param_plans.len());
        for idx in 0..param_plans.len() {
            let p_sym = intern(&format!("__p{idx}"));
            wrapper_params.push(ParamDef {
                pattern: Pattern::Ident(p_sym),
                default: None,
                is_rest: false,
            });
            call_args.push(CallArg::Expr(Expr::Ident(p_sym)));
        }
        let wrapper_fn_id = self.alloc_fn(FnDef {
            name: Some(wrapper_sym),
            params: wrapper_params,
            body: vec![Stmt::Return(Some(Expr::Call {
                callee: Box::new(Expr::Member {
                    object: Box::new(Expr::Ident(inst_sym)),
                    property: MemberKey::Static(method_sym),
                    optional: false,
                }),
                args: call_args,
                optional: false,
            }))],
            is_async: false,
            is_arrow: false,
        });
        out.top_level.push(Stmt::FnDecl { name: wrapper_sym, fn_id: wrapper_fn_id });

        let label = intern_label(&full_name);
        if is_explicit_inv {
            out.invariants.push(HeapInvariant { name: label, symbol: wrapper_sym });
            return Ok(());
        }

        match generate_param_tuples(&param_plans, ctx.type_env, ctx.options.domains) {
            Ok(arg_tuples) => {
                let arg_labels =
                    arg_tuples.iter().map(|tuple| format_action_label(&full_name, tuple)).collect();
                let fairness = if has_jsdoc_tag_before(ctx.source, offset, "@strongFair") {
                    ActionFairness::Strong
                } else if has_jsdoc_tag_before(ctx.source, offset, "@fair") {
                    ActionFairness::Weak
                } else {
                    ActionFairness::None
                };
                out.actions.push(HeapAction {
                    name: label,
                    symbol: wrapper_sym,
                    arg_tuples,
                    arg_labels,
                    expects_throw,
                    fairness,
                });
                Ok(())
            }
            Err(reason) => {
                if ctx.had_standalone_actions {
                    self.skipped.push(format!(
                        "{}: class method '{full_name}' not checked: {reason}",
                        self.path
                    ));
                    Ok(())
                } else {
                    Err(HeapError::Domain { name: full_name, reason })
                }
            }
        }
    }

    pub(crate) fn register_exported_class_instances(
        &mut self,
        body: &[Statement<'_>],
        ctx: &ClassInstanceCtx<'_>,
        out: &mut ClassInstanceOut<'_>,
    ) -> Result<(), HeapError> {
        for class in collect_exported_classes(body) {
            let class_name_str = class.id.as_ref().map_or("AnonymousClass", |id| id.name.as_str());
            let class_sym = intern(class_name_str);

            let (required_ctor_args, public_methods) = collect_class_public_methods(class);
            if required_ctor_args > 0 || public_methods.is_empty() {
                continue;
            }

            let inst_sym = intern(&format!("__tla_instance_{class_name_str}"));
            out.top_level.push(Stmt::VarDecl {
                decls: vec![VarDeclarator {
                    pattern: Pattern::Ident(inst_sym),
                    init: Some(Expr::New {
                        callee: Box::new(Expr::Ident(class_sym)),
                        args: Vec::new(),
                    }),
                }],
                is_var: false,
            });

            for (method_sym, method) in public_methods {
                self.register_class_method_wrapper(
                    class_name_str,
                    inst_sym,
                    method_sym,
                    method,
                    ctx,
                    out,
                )?;
            }
        }
        Ok(())
    }

    pub(crate) fn lower_class(&mut self, class: &Class<'_>) -> Result<ClassDef, HeapError> {
        let name = class
            .id
            .as_ref()
            .map_or_else(|| intern("AnonymousClass"), |ident| intern(ident.name.as_str()));
        let super_expr =
            class.heritage.as_ref().map(|h| self.lower_expr(&h.expression)).transpose()?;

        let mut ctor = None;
        let mut instance_fields = Vec::new();
        let mut methods = Vec::new();
        let mut getters = Vec::new();
        let mut setters = Vec::new();
        let mut static_methods = Vec::new();
        let mut class_static_getters = Vec::new();
        let mut static_write_accessors = Vec::new();
        let mut static_fields = Vec::new();

        for element in &class.body.body {
            match element {
                ClassElement::MethodDefinition(method) => match method.kind {
                    MethodDefinitionKind::Constructor => {
                        let fn_id = self.lower_function(&method.value)?;
                        ctor = Some(fn_id);
                    }
                    MethodDefinitionKind::Method => {
                        let fn_id = self.lower_function(&method.value)?;
                        let key = property_key_static(&method.key)?;
                        if method.r#static {
                            static_methods.push((key, fn_id));
                        } else {
                            methods.push((key, fn_id));
                        }
                    }
                    MethodDefinitionKind::Get => {
                        let fn_id = self.lower_function(&method.value)?;
                        let key = property_key_static(&method.key)?;
                        if method.r#static {
                            class_static_getters.push((key, fn_id));
                        } else {
                            getters.push((key, fn_id));
                        }
                    }
                    MethodDefinitionKind::Set => {
                        let fn_id = self.lower_function(&method.value)?;
                        let key = property_key_static(&method.key)?;
                        if method.r#static {
                            static_write_accessors.push((key, fn_id));
                        } else {
                            setters.push((key, fn_id));
                        }
                    }
                },
                ClassElement::PropertyDefinition(prop) => {
                    let key = property_key_static(&prop.key)?;
                    let init = prop.value.as_ref().map(|expr| self.lower_expr(expr)).transpose()?;
                    if prop.r#static {
                        static_fields.push((key, init));
                    } else {
                        instance_fields.push((key, init));
                    }
                }
                ClassElement::TSIndexSignature(_) => {}
                ClassElement::StaticBlock(_) => {
                    return Err(HeapError::Unsupported {
                        feature: String::from("class static block"),
                        detail: String::from("static { ... } blocks are not supported"),
                    });
                }
                ClassElement::AccessorProperty(_) => {
                    return Err(HeapError::Unsupported {
                        feature: String::from("class accessor property"),
                        detail: String::from("auto-accessor properties are not supported"),
                    });
                }
            }
        }

        let (ctor, field_init_fn) =
            self.wire_class_instance_fields(name, super_expr.is_some(), ctor, &instance_fields);

        Ok(ClassDef {
            name,
            super_expr,
            ctor,
            field_init_fn,
            instance_fields,
            methods,
            getters,
            setters,
            static_methods,
            static_getters: class_static_getters,
            static_setters: static_write_accessors,
            static_fields,
        })
    }

    fn wire_class_instance_fields(
        &mut self,
        name: Symbol,
        has_super: bool,
        mut ctor: Option<FnId>,
        instance_fields: &[(Symbol, Option<Expr>)],
    ) -> (Option<FnId>, Option<FnId>) {
        let mut field_stmts: Vec<Stmt> = instance_fields
            .iter()
            .map(|(field_name, init)| {
                Stmt::Expr(Expr::Assign {
                    op: AssignOp::Assign,
                    target: AssignTarget::Member {
                        object: Box::new(Expr::This),
                        property: MemberKey::Static(*field_name),
                    },
                    value: Box::new(init.clone().unwrap_or(Expr::Undefined)),
                })
            })
            .collect();

        let mut field_init_fn = None;
        if has_super {
            if ctor.is_none() {
                let args_sym = intern("__args");
                let mut body = Vec::with_capacity(1 + field_stmts.len());
                body.push(Stmt::Expr(Expr::Call {
                    callee: Box::new(Expr::Super),
                    args: vec![CallArg::Spread(Expr::Ident(args_sym))],
                    optional: false,
                }));
                body.extend(field_stmts);
                ctor = Some(self.alloc_fn(FnDef {
                    name: Some(name),
                    params: vec![ParamDef {
                        pattern: Pattern::Ident(args_sym),
                        default: None,
                        is_rest: true,
                    }],
                    body,
                    is_async: false,
                    is_arrow: false,
                }));
            } else if !field_stmts.is_empty() {
                field_init_fn = Some(self.alloc_fn(FnDef {
                    name: None,
                    params: Vec::new(),
                    body: field_stmts,
                    is_async: false,
                    is_arrow: false,
                }));
            }
        } else if !field_stmts.is_empty() {
            if let Some(ctor_id) = ctor {
                let existing = std::mem::take(&mut self.functions[ctor_id.index()].body);
                field_stmts.extend(existing);
                self.functions[ctor_id.index()].body = field_stmts;
            } else {
                ctor = Some(self.alloc_fn(FnDef {
                    name: Some(name),
                    params: Vec::new(),
                    body: field_stmts,
                    is_async: false,
                    is_arrow: false,
                }));
            }
        }
        (ctor, field_init_fn)
    }
}
