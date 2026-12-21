use oxc::ast::ast::{
    Argument, ArrayExpression, ArrayExpressionElement, ArrowFunctionBody, AssignmentExpression,
    AssignmentOperator, AssignmentTarget, BinaryExpression, BinaryOperator, BindingPattern,
    CallExpression, Expression, FormalParameters, IdentifierReference, LogicalOperator,
    NewExpression, NumericLiteral, ObjectExpression, ObjectPropertyKind, PropertyKey,
    SimpleAssignmentTarget, StaticMemberExpression, TemplateLiteral, UnaryExpression,
    UnaryOperator, UpdateOperator,
};
use oxc::span::{GetSpan as _, Span};
use tla_core::{Value, intern};

use crate::error::EvalUnsupported;
use crate::ir::{
    ArrayItem, ArrowBody, ArrowFn, AssignOp, AssignTarget, BinaryOp, Callee, CollectionKind, Expr,
    IterKind, LogicalOp, ObjectProp, PathStep, UnaryOp, UpdateOp, VarRef, null_value,
    undefined_value,
};
use crate::lower::{LocalScope, ModuleExports, ModuleLowerEnv, unwrap_ts_expr};
use crate::lower_stmt::lower_function_body;

pub(crate) fn expr_span(expr: &Expression<'_>) -> Span {
    expr.span()
}

pub(crate) fn resolve_namespace_expr<'a>(
    expr: &Expression<'_>,
    env: &'a ModuleLowerEnv<'_>,
    scope: &LocalScope,
) -> Option<&'a ModuleExports> {
    match unwrap_ts_expr(expr) {
        Expression::Identifier(ident) => {
            let name = ident.name.as_str();
            if scope.lookup(name).is_some() {
                return None;
            }
            env.namespace_imports.get(name)
        }
        Expression::StaticMemberExpression(mem) => {
            let parent = resolve_namespace_expr(&mem.object, env, scope)?;
            parent.namespaces.get(mem.property.name.as_str())
        }
        _ => None,
    }
}

fn lower_numeric_literal(
    num: &NumericLiteral<'_>,
    env: &ModuleLowerEnv<'_>,
) -> Result<Expr, EvalUnsupported> {
    if num.value.fract() == 0.0
        && num.value >= -9_007_199_254_740_991.0
        && num.value <= 9_007_199_254_740_991.0
    {
        #[expect(
            clippy::cast_possible_truncation,
            reason = "value is range-checked or bit-masked before narrowing cast"
        )]
        let as_i64 = num.value as i64;
        Ok(Expr::Literal(Value::Int(as_i64)))
    } else {
        Err(env.unsupported(
            num.span,
            "floating-point literal",
            format!("non-integer literal {}", num.value),
        ))
    }
}

fn lower_identifier_expr(
    ident: &IdentifierReference<'_>,
    env: &ModuleLowerEnv<'_>,
    scope: &LocalScope,
) -> Result<Expr, EvalUnsupported> {
    let name = ident.name.as_str();
    if name == "undefined" {
        return Ok(Expr::Literal(undefined_value()));
    }
    if let Some(slot) = scope.lookup(name) {
        return Ok(Expr::LocalVar(slot));
    }
    if let Some(&slot) = env.state_slots.get(name) {
        return Ok(Expr::StateVar(slot));
    }
    if let Some(&slot) = env.const_slots.get(name) {
        return Ok(Expr::ConstRef(slot));
    }
    Err(env.unsupported(ident.span, "identifier", format!("unresolved identifier '{name}'")))
}

fn lower_template_literal(
    tpl: &TemplateLiteral<'_>,
    env: &ModuleLowerEnv<'_>,
    scope: &mut LocalScope,
) -> Result<Expr, EvalUnsupported> {
    let quasis: Vec<String> = tpl
        .quasis
        .iter()
        .map(|q| {
            q.value
                .cooked
                .as_ref()
                .map_or_else(|| q.value.raw.as_str().to_owned(), |c| c.as_str().to_owned())
        })
        .collect();
    let mut exprs = Vec::with_capacity(tpl.expressions.len());
    for inner in &tpl.expressions {
        exprs.push(lower_expr(inner, env, scope)?);
    }
    Ok(Expr::Template { quasis, exprs })
}

fn lower_unary_expr(
    u: &UnaryExpression<'_>,
    env: &ModuleLowerEnv<'_>,
    scope: &mut LocalScope,
) -> Result<Expr, EvalUnsupported> {
    let op = match u.operator {
        UnaryOperator::LogicalNot => UnaryOp::Not,
        UnaryOperator::UnaryNegation => UnaryOp::Neg,
        UnaryOperator::UnaryPlus => UnaryOp::Plus,
        UnaryOperator::Typeof => UnaryOp::TypeOf,
        UnaryOperator::BitwiseNot => UnaryOp::BitNot,
        _ => {
            return Err(env.unsupported(
                u.span,
                "unary operator",
                format!("operator {:?} is not supported", u.operator),
            ));
        }
    };
    Ok(Expr::Unary { op, arg: Box::new(lower_expr(&u.argument, env, scope)?) })
}

fn lower_binary_expr(
    b: &BinaryExpression<'_>,
    env: &ModuleLowerEnv<'_>,
    scope: &mut LocalScope,
) -> Result<Expr, EvalUnsupported> {
    let op = match b.operator {
        BinaryOperator::Addition => BinaryOp::Add,
        BinaryOperator::Subtraction => BinaryOp::Sub,
        BinaryOperator::Multiplication => BinaryOp::Mul,
        BinaryOperator::Division => BinaryOp::Div,
        BinaryOperator::Remainder => BinaryOp::Mod,
        BinaryOperator::StrictEquality => BinaryOp::Eq,
        BinaryOperator::StrictInequality => BinaryOp::Neq,
        BinaryOperator::Equality => BinaryOp::LooseEq,
        BinaryOperator::Inequality => BinaryOp::LooseNeq,
        BinaryOperator::LessThan => BinaryOp::Lt,
        BinaryOperator::LessEqualThan => BinaryOp::Lte,
        BinaryOperator::GreaterThan => BinaryOp::Gt,
        BinaryOperator::GreaterEqualThan => BinaryOp::Gte,
        BinaryOperator::BitwiseAnd => BinaryOp::BitAnd,
        BinaryOperator::BitwiseOR => BinaryOp::BitOr,
        BinaryOperator::BitwiseXOR => BinaryOp::BitXor,
        BinaryOperator::ShiftLeft => BinaryOp::Shl,
        BinaryOperator::ShiftRight => BinaryOp::Shr,
        _ => {
            return Err(env.unsupported(
                b.span,
                "binary operator",
                format!("operator {:?} is not supported", b.operator),
            ));
        }
    };
    Ok(Expr::Binary {
        op,
        left: Box::new(lower_expr(&b.left, env, scope)?),
        right: Box::new(lower_expr(&b.right, env, scope)?),
    })
}

fn lower_array_expr(
    arr: &ArrayExpression<'_>,
    env: &ModuleLowerEnv<'_>,
    scope: &mut LocalScope,
) -> Result<Expr, EvalUnsupported> {
    let mut items = Vec::with_capacity(arr.elements.len());
    for elem in &arr.elements {
        match elem {
            ArrayExpressionElement::SpreadElement(spread) => {
                items.push(ArrayItem::Spread(lower_expr(&spread.argument, env, scope)?));
            }
            ArrayExpressionElement::Elision(_) => {
                items.push(ArrayItem::Expr(Expr::Literal(undefined_value())));
            }
            other => {
                if let Some(inner) = other.as_expression() {
                    items.push(ArrayItem::Expr(lower_expr(inner, env, scope)?));
                }
            }
        }
    }
    Ok(Expr::Array(items))
}

fn lower_object_expr(
    obj: &ObjectExpression<'_>,
    env: &ModuleLowerEnv<'_>,
    scope: &mut LocalScope,
) -> Result<Expr, EvalUnsupported> {
    let mut props = Vec::with_capacity(obj.properties.len());
    for prop in &obj.properties {
        match prop {
            ObjectPropertyKind::ObjectProperty(kv) => {
                let key_sym = match &kv.key {
                    PropertyKey::StaticIdentifier(id) => intern(id.name.as_str()),
                    PropertyKey::StringLiteral(s) => intern(s.value.as_str()),
                    PropertyKey::NumericLiteral(n) => intern(&n.value.to_string()),
                    _ => {
                        return Err(env.unsupported(
                            kv.span,
                            "computed object key",
                            "computed property keys are not supported",
                        ));
                    }
                };
                let val_expr = lower_expr(&kv.value, env, scope)?;
                props.push(ObjectProp::KeyValue(key_sym, val_expr));
            }
            ObjectPropertyKind::SpreadProperty(spread) => {
                props.push(ObjectProp::Spread(lower_expr(&spread.argument, env, scope)?));
            }
        }
    }
    Ok(Expr::Object(props))
}

fn lower_static_member_expr(
    mem: &StaticMemberExpression<'_>,
    env: &ModuleLowerEnv<'_>,
    scope: &mut LocalScope,
) -> Result<Expr, EvalUnsupported> {
    if let Some(ns_exports) = resolve_namespace_expr(&mem.object, env, scope) {
        let prop = mem.property.name.as_str();
        if let Some(&slot) = ns_exports.state_vars.get(prop) {
            return Ok(Expr::StateVar(slot));
        }
        if let Some(&slot) = ns_exports.constants.get(prop) {
            return Ok(Expr::ConstRef(slot));
        }
        return Err(env.unsupported(
            mem.span,
            "namespace member",
            format!("exported member '{prop}' is not a readable constant or state variable"),
        ));
    }
    Ok(Expr::Member {
        object: Box::new(lower_expr(&mem.object, env, scope)?),
        property: intern(mem.property.name.as_str()),
    })
}

fn lower_assignment_expr(
    assign: &AssignmentExpression<'_>,
    env: &ModuleLowerEnv<'_>,
    scope: &mut LocalScope,
) -> Result<Expr, EvalUnsupported> {
    let op = match assign.operator {
        AssignmentOperator::Assign => AssignOp::Assign,
        AssignmentOperator::Addition => AssignOp::AddAssign,
        AssignmentOperator::Subtraction => AssignOp::SubAssign,
        AssignmentOperator::Multiplication => AssignOp::MulAssign,
        AssignmentOperator::Division => AssignOp::DivAssign,
        AssignmentOperator::Remainder => AssignOp::ModAssign,
        _ => {
            return Err(env.unsupported(
                assign.span,
                "assignment operator",
                format!("operator {:?} is not supported", assign.operator),
            ));
        }
    };
    let target = lower_assign_target(&assign.left, env, scope)?;
    let value = Box::new(lower_expr(&assign.right, env, scope)?);
    Ok(Expr::Assign { target, op, value })
}

fn lower_new_expr(
    new_expr: &NewExpression<'_>,
    env: &ModuleLowerEnv<'_>,
    scope: &mut LocalScope,
) -> Result<Expr, EvalUnsupported> {
    if let Expression::Identifier(ident) = unwrap_ts_expr(&new_expr.callee) {
        let kind = match ident.name.as_str() {
            "Map" => CollectionKind::Map,
            "Set" => CollectionKind::Set,
            "Error" | "TypeError" | "RangeError" => {
                let msg = match new_expr.arguments.first().and_then(Argument::as_expression) {
                    Some(arg_expr) => lower_expr(arg_expr, env, scope)?,
                    None => Expr::Literal(Value::str(ident.name.as_str())),
                };
                return Ok(msg);
            }
            other => {
                return Err(env.unsupported(
                    new_expr.span,
                    "constructor",
                    format!("'new {other}(...)' is not supported"),
                ));
            }
        };
        let args = lower_call_args(&new_expr.arguments, env, scope)?;
        return Ok(Expr::NewCollection { kind, args });
    }
    Err(env.unsupported(new_expr.span, "constructor", "dynamic 'new' expression is not supported"))
}

pub(crate) fn lower_expr(
    expr: &Expression<'_>,
    env: &ModuleLowerEnv<'_>,
    scope: &mut LocalScope,
) -> Result<Expr, EvalUnsupported> {
    match unwrap_ts_expr(expr) {
        Expression::BooleanLiteral(b) => Ok(Expr::Literal(Value::Bool(b.value))),
        Expression::NumericLiteral(n) => lower_numeric_literal(n, env),
        Expression::StringLiteral(s) => Ok(Expr::Literal(Value::str(s.value.as_str()))),
        Expression::NullLiteral(_) => Ok(Expr::Literal(null_value())),
        Expression::Identifier(ident) => lower_identifier_expr(ident, env, scope),
        Expression::TemplateLiteral(tpl) => lower_template_literal(tpl, env, scope),
        Expression::UnaryExpression(u) => lower_unary_expr(u, env, scope),
        Expression::BinaryExpression(b) => lower_binary_expr(b, env, scope),
        Expression::LogicalExpression(l) => {
            let op = match l.operator {
                LogicalOperator::And => LogicalOp::And,
                LogicalOperator::Or => LogicalOp::Or,
                LogicalOperator::Coalesce => LogicalOp::NullishCoalesce,
            };
            Ok(Expr::Logical {
                op,
                left: Box::new(lower_expr(&l.left, env, scope)?),
                right: Box::new(lower_expr(&l.right, env, scope)?),
            })
        }
        Expression::ConditionalExpression(c) => Ok(Expr::Conditional {
            test: Box::new(lower_expr(&c.test, env, scope)?),
            consequent: Box::new(lower_expr(&c.consequent, env, scope)?),
            alternate: Box::new(lower_expr(&c.alternate, env, scope)?),
        }),
        Expression::ArrayExpression(arr) => lower_array_expr(arr, env, scope),
        Expression::ObjectExpression(obj) => lower_object_expr(obj, env, scope),
        Expression::StaticMemberExpression(mem) => lower_static_member_expr(mem, env, scope),
        Expression::ComputedMemberExpression(mem) => Ok(Expr::Index {
            object: Box::new(lower_expr(&mem.object, env, scope)?),
            index: Box::new(lower_expr(&mem.expression, env, scope)?),
        }),
        Expression::AssignmentExpression(assign) => lower_assignment_expr(assign, env, scope),
        Expression::UpdateExpression(upd) => {
            let op = match upd.operator {
                UpdateOperator::Increment => UpdateOp::Inc,
                UpdateOperator::Decrement => UpdateOp::Dec,
            };
            let target = lower_simple_assign_target(&upd.argument, env, scope)?;
            Ok(Expr::Update { target, op, prefix: upd.prefix })
        }
        Expression::NewExpression(new_expr) => lower_new_expr(new_expr, env, scope),
        Expression::CallExpression(call) => lower_call_expr(call, env, scope),
        Expression::ArrowFunctionExpression(arrow) => Err(env.unsupported(
            arrow.span,
            "first-class function",
            "arrow functions are only supported as inline callbacks to filter, map, some, every, and Array.from",
        )),
        Expression::FunctionExpression(func) => Err(env.unsupported(
            func.span,
            "first-class function",
            "function expressions are only supported as inline callbacks to filter, map, some, every, and Array.from",
        )),
        Expression::AwaitExpression(a) => {
            Err(env.unsupported(a.span, "await", "async/await is not supported"))
        }
        other => Err(env.unsupported(
            expr_span(other),
            "expression",
            "expression kind is not supported by tla-eval",
        )),
    }
}

fn lower_callback_params(
    params: &FormalParameters<'_>,
    env: &ModuleLowerEnv<'_>,
    arrow_scope: &mut LocalScope,
) -> Result<Vec<usize>, EvalUnsupported> {
    let mut slots = Vec::with_capacity(params.items.len());
    for item in &params.items {
        let BindingPattern::BindingIdentifier(ident) = &item.pattern else {
            return Err(env.unsupported(
                item.span,
                "callback parameter",
                "destructured callback parameter is not supported",
            ));
        };
        slots.push(arrow_scope.declare(ident.name.as_str()));
    }
    Ok(slots)
}

fn lower_callback_expr(
    arg: &Argument<'_>,
    method_name: &str,
    call_span: Span,
    env: &ModuleLowerEnv<'_>,
    scope: &mut LocalScope,
) -> Result<Expr, EvalUnsupported> {
    let Some(expr) = arg.as_expression() else {
        return Err(env.unsupported(
            call_span,
            "callback argument",
            format!("'{method_name}' requires an inline arrow or function expression callback"),
        ));
    };
    let mut arrow_scope = LocalScope {
        bindings: scope.bindings.clone(),
        next_slot: scope.next_slot,
        wrote_state: false,
        called_helpers: Vec::new(),
    };
    let (param_slots, body) = match unwrap_ts_expr(expr) {
        Expression::ArrowFunctionExpression(arrow) => {
            if arrow.r#async {
                return Err(env.unsupported(
                    arrow.span,
                    "async callback",
                    "async callbacks are not supported",
                ));
            }
            let slots = lower_callback_params(&arrow.params, env, &mut arrow_scope)?;
            let lowered_body = match &arrow.body {
                ArrowFunctionBody::FunctionBody(fn_body) => {
                    ArrowBody::Block(lower_function_body(fn_body, env, &mut arrow_scope)?)
                }
                other => match other.as_expression() {
                    Some(body_expr) => {
                        ArrowBody::Expr(Box::new(lower_expr(body_expr, env, &mut arrow_scope)?))
                    }
                    None => ArrowBody::Block(Vec::new()),
                },
            };
            (slots, lowered_body)
        }
        Expression::FunctionExpression(func) => {
            if func.r#async || func.generator {
                return Err(env.unsupported(
                    func.span,
                    "callback function",
                    "async or generator callbacks are not supported",
                ));
            }
            let Some(fn_body) = &func.body else {
                return Err(env.unsupported(func.span, "callback function", "missing body"));
            };
            let slots = lower_callback_params(&func.params, env, &mut arrow_scope)?;
            let stmts = lower_function_body(fn_body, env, &mut arrow_scope)?;
            (slots, ArrowBody::Block(stmts))
        }
        other => {
            return Err(env.unsupported(
                expr_span(other),
                "callback argument",
                format!("'{method_name}' requires an inline arrow or function expression callback"),
            ));
        }
    };
    if arrow_scope.next_slot > scope.next_slot {
        scope.next_slot = arrow_scope.next_slot;
    }
    if arrow_scope.wrote_state {
        scope.wrote_state = true;
    }
    for helper_idx in arrow_scope.called_helpers {
        scope.record_helper_call(helper_idx);
    }
    Ok(Expr::Arrow(Box::new(ArrowFn { param_slots, local_count: arrow_scope.next_slot, body })))
}

fn lower_call_args(
    args: &[Argument<'_>],
    env: &ModuleLowerEnv<'_>,
    scope: &mut LocalScope,
) -> Result<Vec<Expr>, EvalUnsupported> {
    let mut out = Vec::with_capacity(args.len());
    for arg in args {
        let Some(expr) = arg.as_expression() else {
            return Err(env.unsupported(
                Span::default(),
                "spread argument",
                "spread call arguments are not supported",
            ));
        };
        out.push(lower_expr(expr, env, scope)?);
    }
    Ok(out)
}

pub(crate) fn is_process_exit_expr(expr: &Expression<'_>) -> bool {
    if let Expression::CallExpression(call) = unwrap_ts_expr(expr)
        && let Expression::StaticMemberExpression(mem) = unwrap_ts_expr(&call.callee)
        && let Expression::Identifier(obj) = unwrap_ts_expr(&mem.object)
    {
        return obj.name.as_str() == "process" && mem.property.name.as_str() == "exit";
    }
    false
}

fn lower_array_from_args(
    args: &[Argument<'_>],
    call_span: Span,
    env: &ModuleLowerEnv<'_>,
    scope: &mut LocalScope,
) -> Result<Vec<Expr>, EvalUnsupported> {
    if args.len() > 2 {
        return Err(env.unsupported(
            call_span,
            "Array.from",
            "Array.from with more than 2 arguments is not supported",
        ));
    }
    let mut out = Vec::with_capacity(args.len());
    if let Some(first) = args.first() {
        let Some(first_expr) = first.as_expression() else {
            return Err(env.unsupported(
                call_span,
                "spread argument",
                "spread call arguments are not supported",
            ));
        };
        out.push(lower_expr(first_expr, env, scope)?);
    }
    if let Some(second) = args.get(1) {
        out.push(lower_callback_expr(second, "Array.from", call_span, env, scope)?);
    }
    Ok(out)
}

fn lower_member_call_expr(
    mem: &StaticMemberExpression<'_>,
    call: &CallExpression<'_>,
    env: &ModuleLowerEnv<'_>,
    scope: &mut LocalScope,
) -> Result<Expr, EvalUnsupported> {
    let method_str = mem.property.name.as_str();
    let obj_expr = unwrap_ts_expr(&mem.object);

    if let Some(ns_exports) = resolve_namespace_expr(obj_expr, env, scope) {
        if let Some(&helper_idx) = ns_exports.helpers.get(method_str) {
            scope.record_helper_call(helper_idx);
            let args = lower_call_args(&call.arguments, env, scope)?;
            return Ok(Expr::Call { callee: Callee::Helper(helper_idx), args });
        }
        return Err(env.unsupported(
            call.span,
            "namespace call",
            format!("namespace member '{method_str}' does not refer to an exported function"),
        ));
    }

    if let Expression::Identifier(obj_ident) = obj_expr {
        match (obj_ident.name.as_str(), method_str) {
            ("process", "exit") => {
                return Ok(Expr::Call { callee: Callee::ProcessExit, args: Vec::new() });
            }
            ("Math", _) => {
                let args = lower_call_args(&call.arguments, env, scope)?;
                return Ok(Expr::Call { callee: Callee::MathMethod(intern(method_str)), args });
            }
            ("Array", "from") => {
                let args = lower_array_from_args(&call.arguments, call.span, env, scope)?;
                return Ok(Expr::Call { callee: Callee::ArrayFrom, args });
            }
            ("Object", "keys") => {
                let args = lower_call_args(&call.arguments, env, scope)?;
                return Ok(Expr::Call { callee: Callee::ObjectKeys, args });
            }
            _ => {}
        }
    }

    if method_str == "next"
        && let Expression::CallExpression(inner_call) = obj_expr
        && let Expression::StaticMemberExpression(inner_mem) = unwrap_ts_expr(&inner_call.callee)
    {
        let kind = match inner_mem.property.name.as_str() {
            "keys" => Some(IterKind::Keys),
            "values" => Some(IterKind::Values),
            _ => None,
        };
        if let Some(iter_kind) = kind {
            let target = Box::new(lower_expr(&inner_mem.object, env, scope)?);
            return Ok(Expr::Call {
                callee: Callee::IteratorNext { object: target, kind: iter_kind },
                args: Vec::new(),
            });
        }
    }

    let target = lower_mutating_method_target(obj_expr, method_str, call.span, env, scope)?;
    let lowered_obj = Box::new(lower_expr(&mem.object, env, scope)?);
    let args = if matches!(method_str, "filter" | "map" | "some" | "every") {
        let Some(first) = call.arguments.first() else {
            return Err(env.unsupported(
                call.span,
                "callback argument",
                format!("'.{method_str}(...)' requires an inline callback function"),
            ));
        };
        if call.arguments.len() > 1 {
            return Err(env.unsupported(
                call.span,
                "callback argument",
                format!("'.{method_str}(...)' with extra arguments is not supported"),
            ));
        }
        vec![lower_callback_expr(first, method_str, call.span, env, scope)?]
    } else {
        lower_call_args(&call.arguments, env, scope)?
    };
    Ok(Expr::Call {
        callee: Callee::Method {
            object: lowered_obj,
            target,
            method: crate::ir::MethodKind::from_name(method_str),
        },
        args,
    })
}

fn lower_call_expr(
    call: &CallExpression<'_>,
    env: &ModuleLowerEnv<'_>,
    scope: &mut LocalScope,
) -> Result<Expr, EvalUnsupported> {
    let callee_expr = unwrap_ts_expr(&call.callee);

    if let Expression::Identifier(ident) = callee_expr {
        let name = ident.name.as_str();
        if let Some(&helper_idx) = env.helper_slots.get(name) {
            scope.record_helper_call(helper_idx);
            let args = lower_call_args(&call.arguments, env, scope)?;
            return Ok(Expr::Call { callee: Callee::Helper(helper_idx), args });
        }
        return Err(env.unsupported(
            call.span,
            "function call",
            format!("unresolved function '{name}'"),
        ));
    }

    if let Expression::StaticMemberExpression(mem) = callee_expr {
        return lower_member_call_expr(mem, call, env, scope);
    }

    Err(env.unsupported(call.span, "call expression", "indirect call expression is not supported"))
}

fn lower_mutating_method_target(
    obj_expr: &Expression<'_>,
    method_str: &str,
    call_span: Span,
    env: &ModuleLowerEnv<'_>,
    scope: &mut LocalScope,
) -> Result<Option<AssignTarget>, EvalUnsupported> {
    if !matches!(
        method_str,
        "set" | "delete" | "clear" | "add" | "push" | "pop" | "shift" | "unshift"
    ) {
        return Ok(None);
    }
    let mut path = Vec::new();
    let Ok(base) = collect_member_chain(obj_expr, &mut path, env, scope) else {
        return Err(env.unsupported(
            call_span,
            "mutating method receiver",
            format!(
                "mutating method '.{method_str}(...)' requires a writable state or local receiver"
            ),
        ));
    };
    if matches!(base, VarRef::State(_)) {
        scope.wrote_state = true;
    }
    Ok(Some(if path.is_empty() {
        AssignTarget::Var(base)
    } else {
        AssignTarget::Member { base, path }
    }))
}

fn lower_assign_target(
    target: &AssignmentTarget<'_>,
    env: &ModuleLowerEnv<'_>,
    scope: &mut LocalScope,
) -> Result<AssignTarget, EvalUnsupported> {
    match target.as_simple_assignment_target() {
        Some(simple) => lower_simple_assign_target(simple, env, scope),
        None => Err(env.unsupported(
            Span::default(),
            "assignment target",
            "destructured assignment target is not supported",
        )),
    }
}

fn lower_simple_assign_target(
    target: &SimpleAssignmentTarget<'_>,
    env: &ModuleLowerEnv<'_>,
    scope: &mut LocalScope,
) -> Result<AssignTarget, EvalUnsupported> {
    match target {
        SimpleAssignmentTarget::AssignmentTargetIdentifier(ident) => {
            let name = ident.name.as_str();
            if let Some(slot) = scope.lookup(name) {
                return Ok(AssignTarget::Var(VarRef::Local(slot)));
            }
            if let Some(&slot) = env.state_slots.get(name) {
                scope.wrote_state = true;
                return Ok(AssignTarget::Var(VarRef::State(slot)));
            }
            Err(env.unsupported(
                ident.span,
                "assignment target",
                format!("cannot assign to '{name}'"),
            ))
        }
        SimpleAssignmentTarget::StaticMemberExpression(mem) => {
            if let Some(ns_exports) = resolve_namespace_expr(&mem.object, env, scope) {
                let prop = mem.property.name.as_str();
                if let Some(&slot) = ns_exports.state_vars.get(prop) {
                    scope.wrote_state = true;
                    return Ok(AssignTarget::Var(VarRef::State(slot)));
                }
                return Err(env.unsupported(
                    mem.span,
                    "assignment target",
                    format!("cannot assign to namespace member '{prop}'"),
                ));
            }
            let mut path = Vec::new();
            let base = collect_member_chain(&mem.object, &mut path, env, scope)?;
            path.push(PathStep::Property(intern(mem.property.name.as_str())));
            if matches!(base, VarRef::State(_)) {
                scope.wrote_state = true;
            }
            Ok(AssignTarget::Member { base, path })
        }
        SimpleAssignmentTarget::ComputedMemberExpression(mem) => {
            let mut path = Vec::new();
            let base = collect_member_chain(&mem.object, &mut path, env, scope)?;
            path.push(PathStep::Index(lower_expr(&mem.expression, env, scope)?));
            if matches!(base, VarRef::State(_)) {
                scope.wrote_state = true;
            }
            Ok(AssignTarget::Member { base, path })
        }
        _ => Err(env.unsupported(
            Span::default(),
            "assignment target",
            "unsupported assignment target",
        )),
    }
}

fn collect_member_chain(
    expr: &Expression<'_>,
    path: &mut Vec<PathStep>,
    env: &ModuleLowerEnv<'_>,
    scope: &mut LocalScope,
) -> Result<VarRef, EvalUnsupported> {
    match unwrap_ts_expr(expr) {
        Expression::Identifier(ident) => {
            let name = ident.name.as_str();
            if let Some(slot) = scope.lookup(name) {
                return Ok(VarRef::Local(slot));
            }
            if let Some(&slot) = env.state_slots.get(name) {
                return Ok(VarRef::State(slot));
            }
            Err(env.unsupported(
                ident.span,
                "member assignment base",
                format!("unresolved base '{name}'"),
            ))
        }
        Expression::StaticMemberExpression(mem) => {
            if let Some(ns_exports) = resolve_namespace_expr(&mem.object, env, scope) {
                let prop = mem.property.name.as_str();
                if let Some(&slot) = ns_exports.state_vars.get(prop) {
                    return Ok(VarRef::State(slot));
                }
                return Err(env.unsupported(
                    mem.span,
                    "member assignment base",
                    format!("namespace member '{prop}' is not a writable state variable"),
                ));
            }
            let base = collect_member_chain(&mem.object, path, env, scope)?;
            path.push(PathStep::Property(intern(mem.property.name.as_str())));
            Ok(base)
        }
        Expression::ComputedMemberExpression(mem) => {
            let base = collect_member_chain(&mem.object, path, env, scope)?;
            path.push(PathStep::Index(lower_expr(&mem.expression, env, scope)?));
            Ok(base)
        }
        other => Err(env.unsupported(
            expr_span(other),
            "member assignment base",
            "member assignment base must be a variable",
        )),
    }
}
