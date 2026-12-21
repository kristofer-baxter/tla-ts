use oxc::ast::ast::{
    ArrowFunctionBody, BindingPattern, ForOfStatement, ForStatement, ForStatementInit,
    ForStatementLeft, FunctionBody, Statement, SwitchStatement, TryStatement, VariableDeclaration,
};
use oxc::span::{GetSpan as _, Span};
use tla_core::Value;

use crate::error::EvalUnsupported;
use crate::ir::{
    ArrayItem, ArrowBody, AssignOp, AssignTarget, BinaryOp, Callee, Expr, LogicalOp, ObjectProp,
    PathStep, Stmt, SwitchCase, UnaryOp, VarRef,
};
use crate::lower::{FnLike, LocalScope, ModuleLowerEnv};
use crate::lower_expr::{is_process_exit_expr, lower_expr};

fn expr_is_shallow_fresh(expr: &Expr) -> bool {
    match expr {
        Expr::Literal(_)
        | Expr::Template { .. }
        | Expr::Unary { .. }
        | Expr::Binary { .. }
        | Expr::Update { .. }
        | Expr::Array(_)
        | Expr::Object(_)
        | Expr::NewCollection { .. } => true,
        Expr::Call { callee, .. } => match callee {
            Callee::ArrayFrom | Callee::ObjectKeys | Callee::MathMethod(_) => true,
            Callee::Method { method, .. } => {
                matches!(
                    method,
                    crate::ir::MethodKind::Slice
                        | crate::ir::MethodKind::Filter
                        | crate::ir::MethodKind::Map
                )
            }
            Callee::Helper(_) | Callee::IteratorNext { .. } | Callee::ProcessExit => false,
        },
        Expr::Conditional { consequent, alternate, .. } => {
            expr_is_shallow_fresh(consequent) && expr_is_shallow_fresh(alternate)
        }
        Expr::Logical { left, right, .. } => {
            expr_is_shallow_fresh(left) && expr_is_shallow_fresh(right)
        }
        Expr::StateVar(_)
        | Expr::LocalVar(_)
        | Expr::ConstRef(_)
        | Expr::Member { .. }
        | Expr::Index { .. }
        | Expr::Assign { .. }
        | Expr::Arrow(_) => false,
    }
}

fn mark_aliased(aliased: &mut [bool], slot: usize) {
    if let Some(flag) = aliased.get_mut(slot) {
        *flag = true;
    }
}

fn mark_path_aliases(path: &[PathStep], aliased: &mut [bool]) {
    for step in path {
        if let PathStep::Index(idx_expr) = step {
            mark_expr_aliases(idx_expr, false, aliased);
        }
    }
}

fn mark_stmts_aliases(stmts: &[Stmt], aliased: &mut [bool]) {
    for stmt in stmts {
        mark_stmt_aliases(stmt, aliased);
    }
}

fn mark_stmt_aliases(stmt: &Stmt, aliased: &mut [bool]) {
    match stmt {
        Stmt::VarDecl { slot, init } => {
            if let Some(rhs) = init {
                if !expr_is_shallow_fresh(rhs) {
                    mark_aliased(aliased, *slot);
                }
                mark_expr_aliases(rhs, true, aliased);
            }
        }
        Stmt::Expr(expr) => mark_expr_aliases(expr, false, aliased),
        Stmt::Block(stmts) => mark_stmts_aliases(stmts, aliased),
        Stmt::If { test, consequent, alternate } => {
            mark_expr_aliases(test, false, aliased);
            mark_stmt_aliases(consequent, aliased);
            if let Some(alt) = alternate {
                mark_stmt_aliases(alt, aliased);
            }
        }
        Stmt::While { test, body } => {
            mark_expr_aliases(test, false, aliased);
            mark_stmt_aliases(body, aliased);
        }
        Stmt::For { init, test, update, body } => {
            if let Some(init_stmt) = init {
                mark_stmt_aliases(init_stmt, aliased);
            }
            if let Some(test_expr) = test {
                mark_expr_aliases(test_expr, false, aliased);
            }
            if let Some(update_expr) = update {
                mark_expr_aliases(update_expr, false, aliased);
            }
            mark_stmt_aliases(body, aliased);
        }
        Stmt::ForOf { slot, iterable, body } => {
            mark_aliased(aliased, *slot);
            mark_expr_aliases(iterable, false, aliased);
            mark_stmt_aliases(body, aliased);
        }
        Stmt::Switch { discriminant, cases } => {
            mark_expr_aliases(discriminant, false, aliased);
            for case in cases {
                if let Some(test_expr) = &case.test {
                    mark_expr_aliases(test_expr, false, aliased);
                }
                mark_stmts_aliases(&case.consequent, aliased);
            }
        }
        Stmt::Return(arg) => {
            if let Some(expr) = arg {
                mark_expr_aliases(expr, true, aliased);
            }
        }
        Stmt::Throw(expr) => mark_expr_aliases(expr, true, aliased),
        Stmt::Try { block, catch_slot, catch_block, finally_block } => {
            mark_stmts_aliases(block, aliased);
            if let Some(slot) = catch_slot {
                mark_aliased(aliased, *slot);
            }
            if let Some(catch_stmts) = catch_block {
                mark_stmts_aliases(catch_stmts, aliased);
            }
            if let Some(finally_stmts) = finally_block {
                mark_stmts_aliases(finally_stmts, aliased);
            }
        }
        Stmt::Break | Stmt::Continue | Stmt::ProcessExit | Stmt::Empty => {}
    }
}

fn mark_call_aliases(callee: &Callee, args: &[Expr], is_escaping: bool, aliased: &mut [bool]) {
    match callee {
        Callee::Method { object, target, method } => {
            let receiver_escapes = is_escaping
                && matches!(method, crate::ir::MethodKind::Set | crate::ir::MethodKind::Add);
            mark_expr_aliases(object, receiver_escapes, aliased);
            if let Some(AssignTarget::Member { path, .. }) = target {
                mark_path_aliases(path, aliased);
            }
        }
        Callee::IteratorNext { object, .. } => {
            mark_expr_aliases(object, false, aliased);
        }
        Callee::Helper(_)
        | Callee::MathMethod(_)
        | Callee::ArrayFrom
        | Callee::ObjectKeys
        | Callee::ProcessExit => {}
    }
    for arg in args {
        mark_expr_aliases(arg, true, aliased);
    }
}

fn mark_expr_aliases(expr: &Expr, is_escaping: bool, aliased: &mut [bool]) {
    match expr {
        Expr::LocalVar(slot) => {
            if is_escaping {
                mark_aliased(aliased, *slot);
            }
        }
        Expr::Literal(_) | Expr::StateVar(_) | Expr::ConstRef(_) => {}
        Expr::Template { exprs, .. } => {
            for inner in exprs {
                mark_expr_aliases(inner, false, aliased);
            }
        }
        Expr::Unary { arg, .. } | Expr::Member { object: arg, .. } => {
            mark_expr_aliases(arg, false, aliased);
        }
        Expr::Binary { left, right, .. } | Expr::Index { object: left, index: right } => {
            mark_expr_aliases(left, false, aliased);
            mark_expr_aliases(right, false, aliased);
        }
        Expr::Logical { left, right, .. } => {
            mark_expr_aliases(left, is_escaping, aliased);
            mark_expr_aliases(right, is_escaping, aliased);
        }
        Expr::Conditional { test, consequent, alternate } => {
            mark_expr_aliases(test, false, aliased);
            mark_expr_aliases(consequent, is_escaping, aliased);
            mark_expr_aliases(alternate, is_escaping, aliased);
        }
        Expr::Array(items) => {
            for item in items {
                match item {
                    ArrayItem::Expr(inner) | ArrayItem::Spread(inner) => {
                        mark_expr_aliases(inner, true, aliased);
                    }
                }
            }
        }
        Expr::Object(props) => {
            for prop in props {
                match prop {
                    ObjectProp::KeyValue(_, inner) | ObjectProp::Spread(inner) => {
                        mark_expr_aliases(inner, true, aliased);
                    }
                }
            }
        }
        Expr::Assign { target, op, value } => {
            match target {
                AssignTarget::Var(VarRef::Local(slot)) => {
                    if is_escaping || (*op == AssignOp::Assign && !expr_is_shallow_fresh(value)) {
                        mark_aliased(aliased, *slot);
                    }
                }
                AssignTarget::Var(VarRef::State(_)) => {}
                AssignTarget::Member { path, .. } => mark_path_aliases(path, aliased),
            }
            mark_expr_aliases(value, true, aliased);
        }
        Expr::Update { target, .. } => {
            if let AssignTarget::Member { path, .. } = target {
                mark_path_aliases(path, aliased);
            }
        }
        Expr::Call { callee, args } => mark_call_aliases(callee, args, is_escaping, aliased),
        Expr::NewCollection { args, .. } => {
            for arg in args {
                mark_expr_aliases(arg, true, aliased);
            }
        }
        Expr::Arrow(arrow) => {
            for &slot in &arrow.param_slots {
                mark_aliased(aliased, slot);
            }
            match &arrow.body {
                ArrowBody::Expr(inner) => mark_expr_aliases(inner, true, aliased),
                ArrowBody::Block(stmts) => mark_stmts_aliases(stmts, aliased),
            }
        }
    }
}

fn validate_path_mutations(
    path: &[PathStep],
    aliased: &[bool],
    env: &ModuleLowerEnv<'_>,
    span: Span,
) -> Result<(), EvalUnsupported> {
    for step in path {
        if let PathStep::Index(idx_expr) = step {
            validate_expr_mutations(idx_expr, aliased, env, span)?;
        }
    }
    Ok(())
}

fn validate_stmts_mutations(
    stmts: &[Stmt],
    aliased: &[bool],
    env: &ModuleLowerEnv<'_>,
    span: Span,
) -> Result<(), EvalUnsupported> {
    for stmt in stmts {
        validate_stmt_mutations(stmt, aliased, env, span)?;
    }
    Ok(())
}

fn validate_stmt_mutations(
    stmt: &Stmt,
    aliased: &[bool],
    env: &ModuleLowerEnv<'_>,
    span: Span,
) -> Result<(), EvalUnsupported> {
    match stmt {
        Stmt::VarDecl { init, .. } => {
            if let Some(expr) = init {
                validate_expr_mutations(expr, aliased, env, span)?;
            }
        }
        Stmt::Expr(expr) | Stmt::Throw(expr) => {
            validate_expr_mutations(expr, aliased, env, span)?;
        }
        Stmt::Block(stmts) => validate_stmts_mutations(stmts, aliased, env, span)?,
        Stmt::If { test, consequent, alternate } => {
            validate_expr_mutations(test, aliased, env, span)?;
            validate_stmt_mutations(consequent, aliased, env, span)?;
            if let Some(alt) = alternate {
                validate_stmt_mutations(alt, aliased, env, span)?;
            }
        }
        Stmt::While { test, body } => {
            validate_expr_mutations(test, aliased, env, span)?;
            validate_stmt_mutations(body, aliased, env, span)?;
        }
        Stmt::For { init, test, update, body } => {
            if let Some(init_stmt) = init {
                validate_stmt_mutations(init_stmt, aliased, env, span)?;
            }
            if let Some(test_expr) = test {
                validate_expr_mutations(test_expr, aliased, env, span)?;
            }
            if let Some(update_expr) = update {
                validate_expr_mutations(update_expr, aliased, env, span)?;
            }
            validate_stmt_mutations(body, aliased, env, span)?;
        }
        Stmt::ForOf { iterable, body, .. } => {
            validate_expr_mutations(iterable, aliased, env, span)?;
            validate_stmt_mutations(body, aliased, env, span)?;
        }
        Stmt::Switch { discriminant, cases } => {
            validate_expr_mutations(discriminant, aliased, env, span)?;
            for case in cases {
                if let Some(test_expr) = &case.test {
                    validate_expr_mutations(test_expr, aliased, env, span)?;
                }
                validate_stmts_mutations(&case.consequent, aliased, env, span)?;
            }
        }
        Stmt::Return(arg) => {
            if let Some(expr) = arg {
                validate_expr_mutations(expr, aliased, env, span)?;
            }
        }
        Stmt::Try { block, catch_block, finally_block, .. } => {
            validate_stmts_mutations(block, aliased, env, span)?;
            if let Some(catch_stmts) = catch_block {
                validate_stmts_mutations(catch_stmts, aliased, env, span)?;
            }
            if let Some(finally_stmts) = finally_block {
                validate_stmts_mutations(finally_stmts, aliased, env, span)?;
            }
        }
        Stmt::Break | Stmt::Continue | Stmt::ProcessExit | Stmt::Empty => {}
    }
    Ok(())
}

fn validate_member_target(
    target: &AssignTarget,
    aliased: &[bool],
    env: &ModuleLowerEnv<'_>,
    span: Span,
    feature: &str,
) -> Result<(), EvalUnsupported> {
    if let AssignTarget::Member { base, path } = target {
        if let VarRef::Local(slot) = base {
            if aliased.get(*slot).copied().unwrap_or(true) {
                return Err(env.unsupported(
                    span,
                    feature,
                    "mutating a property or element on a potentially aliased or escaping local is not supported",
                ));
            }
            if path.len() > 1 {
                return Err(env.unsupported(
                    span,
                    feature,
                    "mutating a nested property or element on a local is not supported",
                ));
            }
        }
        validate_path_mutations(path, aliased, env, span)?;
    }
    Ok(())
}

fn validate_method_target(
    target: &AssignTarget,
    method: crate::ir::MethodKind,
    aliased: &[bool],
    env: &ModuleLowerEnv<'_>,
    span: Span,
) -> Result<(), EvalUnsupported> {
    match target {
        AssignTarget::Var(VarRef::Local(slot)) => {
            if aliased.get(*slot).copied().unwrap_or(true) {
                return Err(env.unsupported(
                    span,
                    "mutating method receiver",
                    format!(
                        "mutating method '.{}(...)' on a potentially aliased or escaping local is not supported",
                        method.as_str()
                    ),
                ));
            }
        }
        AssignTarget::Member { base: VarRef::Local(slot), path } => {
            if aliased.get(*slot).copied().unwrap_or(true) {
                return Err(env.unsupported(
                    span,
                    "mutating method receiver",
                    format!(
                        "mutating method '.{}(...)' on a potentially aliased or escaping local is not supported",
                        method.as_str()
                    ),
                ));
            }
            if !path.is_empty() {
                return Err(env.unsupported(
                    span,
                    "mutating method receiver",
                    format!(
                        "mutating method '.{}(...)' on a nested property or element of a local is not supported",
                        method.as_str()
                    ),
                ));
            }
        }
        AssignTarget::Var(VarRef::State(_)) => {}
        AssignTarget::Member { base: VarRef::State(_), path } => {
            validate_path_mutations(path, aliased, env, span)?;
        }
    }
    Ok(())
}

fn validate_expr_mutations(
    expr: &Expr,
    aliased: &[bool],
    env: &ModuleLowerEnv<'_>,
    span: Span,
) -> Result<(), EvalUnsupported> {
    match expr {
        Expr::Literal(_) | Expr::StateVar(_) | Expr::LocalVar(_) | Expr::ConstRef(_) => {}
        Expr::Template { exprs, .. } => {
            for inner in exprs {
                validate_expr_mutations(inner, aliased, env, span)?;
            }
        }
        Expr::Unary { arg, .. } | Expr::Member { object: arg, .. } => {
            validate_expr_mutations(arg, aliased, env, span)?;
        }
        Expr::Binary { left, right, .. }
        | Expr::Logical { left, right, .. }
        | Expr::Index { object: left, index: right } => {
            validate_expr_mutations(left, aliased, env, span)?;
            validate_expr_mutations(right, aliased, env, span)?;
        }
        Expr::Conditional { test, consequent, alternate } => {
            validate_expr_mutations(test, aliased, env, span)?;
            validate_expr_mutations(consequent, aliased, env, span)?;
            validate_expr_mutations(alternate, aliased, env, span)?;
        }
        Expr::Array(items) => {
            for item in items {
                match item {
                    ArrayItem::Expr(inner) | ArrayItem::Spread(inner) => {
                        validate_expr_mutations(inner, aliased, env, span)?;
                    }
                }
            }
        }
        Expr::Object(props) => {
            for prop in props {
                match prop {
                    ObjectProp::KeyValue(_, inner) | ObjectProp::Spread(inner) => {
                        validate_expr_mutations(inner, aliased, env, span)?;
                    }
                }
            }
        }
        Expr::Assign { target, value, .. } => {
            validate_member_target(target, aliased, env, span, "member assignment")?;
            validate_expr_mutations(value, aliased, env, span)?;
        }
        Expr::Update { target, .. } => {
            validate_member_target(target, aliased, env, span, "member update")?;
        }
        Expr::Call { callee, args } => {
            match callee {
                Callee::Method { object, target, method } => {
                    if let Some(assign_target) = target {
                        validate_method_target(assign_target, *method, aliased, env, span)?;
                    }
                    validate_expr_mutations(object, aliased, env, span)?;
                }
                Callee::IteratorNext { object, .. } => {
                    validate_expr_mutations(object, aliased, env, span)?;
                }
                Callee::Helper(_)
                | Callee::MathMethod(_)
                | Callee::ArrayFrom
                | Callee::ObjectKeys
                | Callee::ProcessExit => {}
            }
            for arg in args {
                validate_expr_mutations(arg, aliased, env, span)?;
            }
        }
        Expr::NewCollection { args, .. } => {
            for arg in args {
                validate_expr_mutations(arg, aliased, env, span)?;
            }
        }
        Expr::Arrow(arrow) => match &arrow.body {
            ArrowBody::Expr(inner) => validate_expr_mutations(inner, aliased, env, span)?,
            ArrowBody::Block(stmts) => validate_stmts_mutations(stmts, aliased, env, span)?,
        },
    }
    Ok(())
}

pub(crate) fn validate_local_mutations(
    body: &[Stmt],
    local_count: usize,
    param_count: usize,
    env: &ModuleLowerEnv<'_>,
    span: Span,
) -> Result<(), EvalUnsupported> {
    let mut aliased = vec![false; local_count];
    for flag in aliased.iter_mut().take(param_count.min(local_count)) {
        *flag = true;
    }
    mark_stmts_aliases(body, &mut aliased);
    validate_stmts_mutations(body, &aliased, env, span)
}

pub(crate) struct LoweredFnBody {
    pub(crate) param_slots: Vec<usize>,
    pub(crate) local_count: usize,
    pub(crate) body: Vec<Stmt>,
    pub(crate) wrote_state: bool,
    pub(crate) called_helpers: Vec<usize>,
    pub(crate) returns_bool_expr: bool,
}

pub(crate) fn lower_fn_body(
    _name: &str,
    fn_like: FnLike<'_>,
    env: &ModuleLowerEnv<'_>,
) -> Result<LoweredFnBody, EvalUnsupported> {
    let mut scope = LocalScope::new();
    let mut param_slots = Vec::new();
    for item in &fn_like.params().items {
        let BindingPattern::BindingIdentifier(ident) = &item.pattern else {
            return Err(env.unsupported(
                item.span,
                "parameter pattern",
                "destructured parameters are not supported",
            ));
        };
        let slot = scope.declare(ident.name.as_str());
        param_slots.push(slot);
    }

    let (body, returns_bool_expr) = match fn_like {
        FnLike::Function(func) => {
            let Some(fn_body) = &func.body else {
                return Err(env.unsupported(func.span, "function declaration", "missing body"));
            };
            let stmts = lower_function_body(fn_body, env, &mut scope)?;
            let is_bool = infer_stmts_return_bool(&stmts);
            (stmts, is_bool)
        }
        FnLike::Arrow(arrow) => match &arrow.body {
            ArrowFunctionBody::FunctionBody(fn_body) => {
                let stmts = lower_function_body(fn_body, env, &mut scope)?;
                let is_bool = infer_stmts_return_bool(&stmts);
                (stmts, is_bool)
            }
            other => {
                if let Some(expr) = other.as_expression() {
                    let lowered_expr = lower_expr(expr, env, &mut scope)?;
                    let is_bool = infer_expr_is_bool(&lowered_expr);
                    (vec![Stmt::Return(Some(lowered_expr))], is_bool)
                } else {
                    (Vec::new(), false)
                }
            }
        },
    };

    validate_local_mutations(&body, scope.next_slot, param_slots.len(), env, fn_like.span())?;

    Ok(LoweredFnBody {
        param_slots,
        local_count: scope.next_slot,
        body,
        wrote_state: scope.wrote_state,
        called_helpers: scope.called_helpers,
        returns_bool_expr,
    })
}

fn infer_stmts_return_bool(stmts: &[Stmt]) -> bool {
    let mut found_return = false;
    for stmt in stmts {
        if let Stmt::Return(Some(expr)) = stmt {
            if !infer_expr_is_bool(expr) {
                return false;
            }
            found_return = true;
        }
    }
    found_return
}

fn infer_expr_is_bool(expr: &Expr) -> bool {
    match expr {
        Expr::Literal(Value::Bool(_)) | Expr::Unary { op: UnaryOp::Not, .. } => true,
        Expr::Binary { op, .. } => matches!(
            op,
            BinaryOp::Eq
                | BinaryOp::Neq
                | BinaryOp::LooseEq
                | BinaryOp::LooseNeq
                | BinaryOp::Lt
                | BinaryOp::Lte
                | BinaryOp::Gt
                | BinaryOp::Gte
        ),
        Expr::Logical { op: LogicalOp::And | LogicalOp::Or, left, right } => {
            infer_expr_is_bool(left) && infer_expr_is_bool(right)
        }
        Expr::Conditional { consequent, alternate, .. } => {
            infer_expr_is_bool(consequent) && infer_expr_is_bool(alternate)
        }
        Expr::Call { callee: Callee::Method { method, .. }, .. } => {
            matches!(
                method,
                crate::ir::MethodKind::Has
                    | crate::ir::MethodKind::Includes
                    | crate::ir::MethodKind::Every
                    | crate::ir::MethodKind::Some
                    | crate::ir::MethodKind::StartsWith
                    | crate::ir::MethodKind::EndsWith
            )
        }
        _ => false,
    }
}

pub(crate) fn lower_function_body(
    body: &FunctionBody<'_>,
    env: &ModuleLowerEnv<'_>,
    scope: &mut LocalScope,
) -> Result<Vec<Stmt>, EvalUnsupported> {
    let mut stmts = Vec::with_capacity(body.statements.len());
    for stmt in &body.statements {
        stmts.push(lower_stmt(stmt, env, scope)?);
    }
    Ok(stmts)
}

fn lower_var_decl_stmt(
    decl: &VariableDeclaration<'_>,
    env: &ModuleLowerEnv<'_>,
    scope: &mut LocalScope,
    feature: &str,
    detail: &str,
) -> Result<Stmt, EvalUnsupported> {
    let mut stmts = Vec::with_capacity(decl.declarations.len());
    for declarator in &decl.declarations {
        let BindingPattern::BindingIdentifier(ident) = &declarator.id else {
            return Err(env.unsupported(declarator.span, feature, detail));
        };
        let init = match &declarator.init {
            Some(expr) => Some(lower_expr(expr, env, scope)?),
            None => None,
        };
        let slot = scope.declare(ident.name.as_str());
        stmts.push(Stmt::VarDecl { slot, init });
    }
    if stmts.len() == 1 { Ok(stmts.remove(0)) } else { Ok(Stmt::Block(stmts)) }
}

fn lower_for_stmt(
    for_stmt: &ForStatement<'_>,
    env: &ModuleLowerEnv<'_>,
    scope: &mut LocalScope,
) -> Result<Stmt, EvalUnsupported> {
    let saved_bindings = scope.bindings.clone();
    let init = match &for_stmt.init {
        Some(ForStatementInit::VariableDeclaration(decl)) => Some(Box::new(lower_var_decl_stmt(
            decl,
            env,
            scope,
            "for-init destructuring",
            "destructured for-loop variable is not supported",
        )?)),
        Some(init_other) => match init_other.as_expression() {
            Some(expr) => Some(Box::new(Stmt::Expr(lower_expr(expr, env, scope)?))),
            None => None,
        },
        None => None,
    };
    let test = match &for_stmt.test {
        Some(t) => Some(lower_expr(t, env, scope)?),
        None => None,
    };
    let update = match &for_stmt.update {
        Some(u) => Some(lower_expr(u, env, scope)?),
        None => None,
    };
    let body = Box::new(lower_stmt(&for_stmt.body, env, scope)?);
    scope.bindings = saved_bindings;
    Ok(Stmt::For { init, test, update, body })
}

fn lower_for_of_stmt(
    for_of: &ForOfStatement<'_>,
    env: &ModuleLowerEnv<'_>,
    scope: &mut LocalScope,
) -> Result<Stmt, EvalUnsupported> {
    let iterable = lower_expr(&for_of.right, env, scope)?;
    let saved_bindings = scope.bindings.clone();
    let slot = match &for_of.left {
        ForStatementLeft::VariableDeclaration(decl) => {
            if let Some(first) = decl.declarations.first()
                && let BindingPattern::BindingIdentifier(ident) = &first.id
            {
                scope.declare(ident.name.as_str())
            } else {
                return Err(env.unsupported(
                    for_of.span,
                    "for..of pattern",
                    "destructured for..of binding is not supported",
                ));
            }
        }
        _ => {
            return Err(env.unsupported(
                for_of.span,
                "for..of target",
                "non-declaration for..of target is not supported",
            ));
        }
    };
    let body = Box::new(lower_stmt(&for_of.body, env, scope)?);
    scope.bindings = saved_bindings;
    Ok(Stmt::ForOf { slot, iterable, body })
}

fn lower_switch_stmt(
    switch_stmt: &SwitchStatement<'_>,
    env: &ModuleLowerEnv<'_>,
    scope: &mut LocalScope,
) -> Result<Stmt, EvalUnsupported> {
    let discriminant = lower_expr(&switch_stmt.discriminant, env, scope)?;
    let saved_bindings = scope.bindings.clone();
    let mut cases = Vec::with_capacity(switch_stmt.cases.len());
    for case in &switch_stmt.cases {
        let test = match &case.test {
            Some(t) => Some(lower_expr(t, env, scope)?),
            None => None,
        };
        let mut consequent = Vec::with_capacity(case.consequent.len());
        for s in &case.consequent {
            consequent.push(lower_stmt(s, env, scope)?);
        }
        cases.push(SwitchCase { test, consequent });
    }
    scope.bindings = saved_bindings;
    Ok(Stmt::Switch { discriminant, cases })
}

fn lower_try_stmt(
    try_stmt: &TryStatement<'_>,
    env: &ModuleLowerEnv<'_>,
    scope: &mut LocalScope,
) -> Result<Stmt, EvalUnsupported> {
    let saved_try = scope.bindings.clone();
    let mut block = Vec::with_capacity(try_stmt.block.body.len());
    for s in &try_stmt.block.body {
        block.push(lower_stmt(s, env, scope)?);
    }
    scope.bindings = saved_try;
    let (catch_slot, catch_block) = match &try_stmt.handler {
        Some(handler) => {
            let saved_catch = scope.bindings.clone();
            let slot = handler.param.as_ref().and_then(|param| {
                if let BindingPattern::BindingIdentifier(ident) = &param.pattern {
                    Some(scope.declare(ident.name.as_str()))
                } else {
                    None
                }
            });
            let mut stmts = Vec::with_capacity(handler.body.body.len());
            for s in &handler.body.body {
                stmts.push(lower_stmt(s, env, scope)?);
            }
            scope.bindings = saved_catch;
            (slot, Some(stmts))
        }
        None => (None, None),
    };
    let finally_block = match &try_stmt.finalizer {
        Some(fin) => {
            let saved_finally = scope.bindings.clone();
            let mut stmts = Vec::with_capacity(fin.body.len());
            for s in &fin.body {
                stmts.push(lower_stmt(s, env, scope)?);
            }
            scope.bindings = saved_finally;
            Some(stmts)
        }
        None => None,
    };
    Ok(Stmt::Try { block, catch_slot, catch_block, finally_block })
}

pub(crate) fn lower_stmt(
    stmt: &Statement<'_>,
    env: &ModuleLowerEnv<'_>,
    scope: &mut LocalScope,
) -> Result<Stmt, EvalUnsupported> {
    match stmt {
        Statement::EmptyStatement(_) => Ok(Stmt::Empty),
        Statement::VariableDeclaration(decl) => lower_var_decl_stmt(
            decl,
            env,
            scope,
            "destructuring",
            "local destructuring pattern is not supported",
        ),
        Statement::ExpressionStatement(expr_stmt) => {
            if is_process_exit_expr(&expr_stmt.expression) {
                return Ok(Stmt::ProcessExit);
            }
            Ok(Stmt::Expr(lower_expr(&expr_stmt.expression, env, scope)?))
        }
        Statement::BlockStatement(block) => {
            let saved_bindings = scope.bindings.clone();
            let mut stmts = Vec::with_capacity(block.body.len());
            for inner in &block.body {
                stmts.push(lower_stmt(inner, env, scope)?);
            }
            scope.bindings = saved_bindings;
            Ok(Stmt::Block(stmts))
        }
        Statement::IfStatement(if_stmt) => {
            let test = lower_expr(&if_stmt.test, env, scope)?;
            let consequent = Box::new(lower_stmt(&if_stmt.consequent, env, scope)?);
            let alternate = match &if_stmt.alternate {
                Some(alt) => Some(Box::new(lower_stmt(alt, env, scope)?)),
                None => None,
            };
            Ok(Stmt::If { test, consequent, alternate })
        }
        Statement::WhileStatement(while_stmt) => {
            let test = lower_expr(&while_stmt.test, env, scope)?;
            let body = Box::new(lower_stmt(&while_stmt.body, env, scope)?);
            Ok(Stmt::While { test, body })
        }
        Statement::ForStatement(for_stmt) => lower_for_stmt(for_stmt, env, scope),
        Statement::ForOfStatement(for_of) => lower_for_of_stmt(for_of, env, scope),
        Statement::SwitchStatement(switch_stmt) => lower_switch_stmt(switch_stmt, env, scope),
        Statement::ReturnStatement(ret) => {
            let arg = match &ret.argument {
                Some(expr) => Some(lower_expr(expr, env, scope)?),
                None => None,
            };
            Ok(Stmt::Return(arg))
        }
        Statement::ThrowStatement(throw_stmt) => {
            Ok(Stmt::Throw(lower_expr(&throw_stmt.argument, env, scope)?))
        }
        Statement::TryStatement(try_stmt) => lower_try_stmt(try_stmt, env, scope),
        Statement::BreakStatement(_) => Ok(Stmt::Break),
        Statement::ContinueStatement(_) => Ok(Stmt::Continue),
        _ => Err(env.unsupported(
            stmt_span(stmt),
            "statement",
            "statement kind is not supported by tla-eval",
        )),
    }
}

pub(crate) fn stmt_span(stmt: &Statement<'_>) -> Span {
    stmt.span()
}
