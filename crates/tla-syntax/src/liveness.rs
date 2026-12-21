use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::HashMap;

use tla_core::Value;
use tla_liveness::{
    ActionPredId, Formula, LivenessEvaluator, LivenessOptions, LivenessOutcome, LivenessSpec,
    StatePredId, check_liveness,
};

use crate::ast::{
    BinaryOp, BoundVars, Expr, ExprKind, FairnessKind, OperatorDef, Quantifier, UnaryOp,
};
use crate::error::TlaSyntaxError;
use crate::eval::{BuiltinSetKind, CompiledExpr, Compiler, TlaSpecModel, TlaState};

const MAX_AST_DEPTH: usize = 64;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ActionPredKind {
    Plain,
    /// `<<A>>_v`: `A /\ (v' # v)`.
    Angle,
    /// `[A]_v`: `A \/ (v' = v)`.
    Box,
}

#[derive(Clone, Debug)]
pub(crate) struct CompiledStatePred {
    pub(crate) expr: CompiledExpr,
    pub(crate) bound_locals: Vec<Value>,
}

#[derive(Clone, Debug)]
pub(crate) struct CompiledActionPred {
    pub(crate) action: CompiledExpr,
    pub(crate) subscript: Option<CompiledExpr>,
    pub(crate) kind: ActionPredKind,
    pub(crate) bound_locals: Vec<Value>,
}

#[derive(Clone, Debug)]
pub(crate) struct TlaLivenessData {
    pub(crate) spec: LivenessSpec,
    pub(crate) state_preds: Vec<CompiledStatePred>,
    pub(crate) action_preds: Vec<CompiledActionPred>,
}

pub(crate) struct TlaLivenessEvaluator<'a> {
    model: &'a TlaSpecModel,
    data: &'a TlaLivenessData,
    eval_error: RefCell<Option<String>>,
}

impl<'a> TlaLivenessEvaluator<'a> {
    pub(crate) const fn new(model: &'a TlaSpecModel, data: &'a TlaLivenessData) -> Self {
        Self { model, data, eval_error: RefCell::new(None) }
    }

    fn record_error(&self, message: String) {
        let mut slot = self.eval_error.borrow_mut();
        if slot.is_none() {
            *slot = Some(message);
        }
    }

    fn take_error(&self) -> Option<String> {
        self.eval_error.borrow_mut().take()
    }
}

impl LivenessEvaluator<TlaState> for TlaLivenessEvaluator<'_> {
    fn eval_state_pred(&self, id: StatePredId, state: &TlaState) -> bool {
        let Some(pred) = self.data.state_preds.get(id) else {
            return false;
        };
        let vars: Cow<'_, [Value]> = self.model.decode_state_vars(state);
        let mut locals = pred.bound_locals.clone();
        match self.model.eval_bool_public(&pred.expr, &vars, &[], &mut locals) {
            Ok(val) => val,
            Err(err) => {
                self.record_error(err.to_string());
                false
            }
        }
    }

    fn eval_action_pred(
        &self,
        id: ActionPredId,
        from: &TlaState,
        to: &TlaState,
        _action: Option<&'static str>,
        _is_stuttering: bool,
    ) -> bool {
        let Some(pred) = self.data.action_preds.get(id) else {
            return false;
        };
        let from_vars: Cow<'_, [Value]> = self.model.decode_state_vars(from);
        let to_vars: Cow<'_, [Value]> = self.model.decode_state_vars(to);

        if let Some(sub) = &pred.subscript {
            let mut from_locals = pred.bound_locals.clone();
            let mut to_locals = pred.bound_locals.clone();
            let from_sub =
                match self.model.eval_value_public(sub, &from_vars, &[], &mut from_locals) {
                    Ok(val) => val,
                    Err(err) => {
                        self.record_error(err.to_string());
                        return false;
                    }
                };
            let to_sub = match self.model.eval_value_public(sub, &to_vars, &[], &mut to_locals) {
                Ok(val) => val,
                Err(err) => {
                    self.record_error(err.to_string());
                    return false;
                }
            };
            match pred.kind {
                ActionPredKind::Angle => {
                    if from_sub == to_sub {
                        return false;
                    }
                }
                ActionPredKind::Box => {
                    if from_sub == to_sub {
                        return true;
                    }
                }
                ActionPredKind::Plain => {}
            }
        }

        let next_opts: Vec<Option<Value>> = to_vars.iter().cloned().map(Some).collect();
        let mut locals = pred.bound_locals.clone();
        match self.model.eval_bool_public(&pred.action, &from_vars, &next_opts, &mut locals) {
            Ok(val) => val,
            Err(err) => {
                self.record_error(err.to_string());
                false
            }
        }
    }
}

pub(crate) fn run_tla_liveness(
    model: &TlaSpecModel,
    data: &TlaLivenessData,
    options: LivenessOptions,
) -> LivenessOutcome<TlaState> {
    let evaluator = TlaLivenessEvaluator::new(model, data);
    let outcome = check_liveness(model, &evaluator, &data.spec, options);
    if evaluator.take_error().is_some() {
        return LivenessOutcome::Incomplete(outcome.stats());
    }
    outcome
}

pub(crate) fn contains_temporal(
    expr: &Expr,
    ast_ops: &HashMap<String, &OperatorDef>,
    op_overrides: &HashMap<String, String>,
    depth: usize,
) -> bool {
    if depth > MAX_AST_DEPTH {
        return false;
    }
    match &expr.kind {
        ExprKind::Bool(_) | ExprKind::Int(_) | ExprKind::Str(_) | ExprKind::At => false,
        ExprKind::Ident(name) => {
            let resolved = op_overrides.get(name).map_or(name.as_str(), String::as_str);
            ast_ops.get(resolved).is_some_and(|op| {
                op.params.is_empty()
                    && contains_temporal(&op.body, ast_ops, op_overrides, depth + 1)
            })
        }
        ExprKind::Unary { op, expr: inner } => {
            matches!(op, UnaryOp::Box | UnaryOp::Diamond)
                || contains_temporal(inner, ast_ops, op_overrides, depth + 1)
        }
        ExprKind::Binary { op, left, right } => {
            *op == BinaryOp::LeadsTo
                || contains_temporal(left, ast_ops, op_overrides, depth + 1)
                || contains_temporal(right, ast_ops, op_overrides, depth + 1)
        }
        ExprKind::Fairness { .. } | ExprKind::StutterAction { .. } => true,
        ExprKind::Call { name, args } => {
            if args.iter().any(|arg| contains_temporal(arg, ast_ops, op_overrides, depth + 1)) {
                return true;
            }
            let resolved = op_overrides.get(name).map_or(name.as_str(), String::as_str);
            ast_ops
                .get(resolved)
                .is_some_and(|op| contains_temporal(&op.body, ast_ops, op_overrides, depth + 1))
        }
        ExprKind::Quantifier { bounds, body, .. } => {
            bounds.iter().any(|b| contains_temporal(&b.domain, ast_ops, op_overrides, depth + 1))
                || contains_temporal(body, ast_ops, op_overrides, depth + 1)
        }
        ExprKind::Let { defs, body } => {
            defs.iter().any(|d| contains_temporal(&d.body, ast_ops, op_overrides, depth + 1))
                || contains_temporal(body, ast_ops, op_overrides, depth + 1)
        }
        ExprKind::If { cond, then_branch, else_branch } => {
            contains_temporal(cond, ast_ops, op_overrides, depth + 1)
                || contains_temporal(then_branch, ast_ops, op_overrides, depth + 1)
                || contains_temporal(else_branch, ast_ops, op_overrides, depth + 1)
        }
        ExprKind::FuncApply { func, args } => {
            contains_temporal(func, ast_ops, op_overrides, depth + 1)
                || args.iter().any(|arg| contains_temporal(arg, ast_ops, op_overrides, depth + 1))
        }
        ExprKind::FieldAccess { record, .. } => {
            contains_temporal(record, ast_ops, op_overrides, depth + 1)
        }
        ExprKind::Tuple(items) | ExprKind::SetEnum(items) => {
            items.iter().any(|item| contains_temporal(item, ast_ops, op_overrides, depth + 1))
        }
        ExprKind::SetFilter { domain, predicate, .. } => {
            contains_temporal(domain, ast_ops, op_overrides, depth + 1)
                || contains_temporal(predicate, ast_ops, op_overrides, depth + 1)
        }
        ExprKind::SetMap { body, bounds } | ExprKind::FuncDef { body, bounds } => {
            bounds.iter().any(|b| contains_temporal(&b.domain, ast_ops, op_overrides, depth + 1))
                || contains_temporal(body, ast_ops, op_overrides, depth + 1)
        }
        ExprKind::Choose { domain, body, .. } => {
            domain.as_ref().is_some_and(|d| contains_temporal(d, ast_ops, op_overrides, depth + 1))
                || contains_temporal(body, ast_ops, op_overrides, depth + 1)
        }
        ExprKind::FuncSet { domain, codomain } => {
            contains_temporal(domain, ast_ops, op_overrides, depth + 1)
                || contains_temporal(codomain, ast_ops, op_overrides, depth + 1)
        }
        ExprKind::RecordLiteral(fields) | ExprKind::RecordSet(fields) => {
            fields.iter().any(|(_, val)| contains_temporal(val, ast_ops, op_overrides, depth + 1))
        }
        ExprKind::Except { base, updates } => {
            contains_temporal(base, ast_ops, op_overrides, depth + 1)
                || updates
                    .iter()
                    .any(|u| contains_temporal(&u.value, ast_ops, op_overrides, depth + 1))
        }
        ExprKind::Case { arms, other } => {
            arms.iter().any(|arm| {
                contains_temporal(&arm.guard, ast_ops, op_overrides, depth + 1)
                    || contains_temporal(&arm.body, ast_ops, op_overrides, depth + 1)
            }) || other
                .as_ref()
                .is_some_and(|o| contains_temporal(o, ast_ops, op_overrides, depth + 1))
        }
    }
}

fn contains_action_level(
    expr: &Expr,
    ast_ops: &HashMap<String, &OperatorDef>,
    op_overrides: &HashMap<String, String>,
    depth: usize,
) -> bool {
    if depth > MAX_AST_DEPTH {
        return false;
    }
    match &expr.kind {
        ExprKind::Bool(_) | ExprKind::Int(_) | ExprKind::Str(_) | ExprKind::At => false,
        ExprKind::Ident(name) => {
            let resolved = op_overrides.get(name).map_or(name.as_str(), String::as_str);
            ast_ops.get(resolved).is_some_and(|op| {
                op.params.is_empty()
                    && contains_action_level(&op.body, ast_ops, op_overrides, depth + 1)
            })
        }
        ExprKind::Unary { op, expr: inner } => match op {
            UnaryOp::Prime | UnaryOp::Unchanged => true,
            UnaryOp::Enabled => false,
            _ => contains_action_level(inner, ast_ops, op_overrides, depth + 1),
        },
        ExprKind::Binary { left, right, .. } => {
            contains_action_level(left, ast_ops, op_overrides, depth + 1)
                || contains_action_level(right, ast_ops, op_overrides, depth + 1)
        }
        ExprKind::StutterAction { .. } | ExprKind::Fairness { .. } => true,
        ExprKind::Call { name, args } => {
            if args.iter().any(|arg| contains_action_level(arg, ast_ops, op_overrides, depth + 1)) {
                return true;
            }
            let resolved = op_overrides.get(name).map_or(name.as_str(), String::as_str);
            ast_ops
                .get(resolved)
                .is_some_and(|op| contains_action_level(&op.body, ast_ops, op_overrides, depth + 1))
        }
        ExprKind::Quantifier { bounds, body, .. }
        | ExprKind::SetMap { bounds, body }
        | ExprKind::FuncDef { bounds, body } => {
            bounds
                .iter()
                .any(|b| contains_action_level(&b.domain, ast_ops, op_overrides, depth + 1))
                || contains_action_level(body, ast_ops, op_overrides, depth + 1)
        }
        ExprKind::Let { defs, body } => {
            defs.iter().any(|d| contains_action_level(&d.body, ast_ops, op_overrides, depth + 1))
                || contains_action_level(body, ast_ops, op_overrides, depth + 1)
        }
        ExprKind::If { cond, then_branch, else_branch } => {
            contains_action_level(cond, ast_ops, op_overrides, depth + 1)
                || contains_action_level(then_branch, ast_ops, op_overrides, depth + 1)
                || contains_action_level(else_branch, ast_ops, op_overrides, depth + 1)
        }
        ExprKind::FuncApply { func, args } => {
            contains_action_level(func, ast_ops, op_overrides, depth + 1)
                || args
                    .iter()
                    .any(|arg| contains_action_level(arg, ast_ops, op_overrides, depth + 1))
        }
        ExprKind::FieldAccess { record, .. } => {
            contains_action_level(record, ast_ops, op_overrides, depth + 1)
        }
        ExprKind::Tuple(items) | ExprKind::SetEnum(items) => {
            items.iter().any(|item| contains_action_level(item, ast_ops, op_overrides, depth + 1))
        }
        ExprKind::SetFilter { domain, predicate, .. } => {
            contains_action_level(domain, ast_ops, op_overrides, depth + 1)
                || contains_action_level(predicate, ast_ops, op_overrides, depth + 1)
        }
        ExprKind::Choose { domain, body, .. } => {
            domain
                .as_ref()
                .is_some_and(|d| contains_action_level(d, ast_ops, op_overrides, depth + 1))
                || contains_action_level(body, ast_ops, op_overrides, depth + 1)
        }
        ExprKind::FuncSet { domain, codomain } => {
            contains_action_level(domain, ast_ops, op_overrides, depth + 1)
                || contains_action_level(codomain, ast_ops, op_overrides, depth + 1)
        }
        ExprKind::RecordLiteral(fields) | ExprKind::RecordSet(fields) => fields
            .iter()
            .any(|(_, val)| contains_action_level(val, ast_ops, op_overrides, depth + 1)),
        ExprKind::Except { base, updates } => {
            contains_action_level(base, ast_ops, op_overrides, depth + 1)
                || updates
                    .iter()
                    .any(|u| contains_action_level(&u.value, ast_ops, op_overrides, depth + 1))
        }
        ExprKind::Case { arms, other } => {
            arms.iter().any(|arm| {
                contains_action_level(&arm.guard, ast_ops, op_overrides, depth + 1)
                    || contains_action_level(&arm.body, ast_ops, op_overrides, depth + 1)
            }) || other
                .as_ref()
                .is_some_and(|o| contains_action_level(o, ast_ops, op_overrides, depth + 1))
        }
    }
}

pub(crate) struct TemporalLowerer<'c, 'm> {
    compiler: &'c mut Compiler<'m>,
    model: &'c mut TlaSpecModel,
    state_preds: Vec<CompiledStatePred>,
    action_preds: Vec<CompiledActionPred>,
}

impl<'c, 'm> TemporalLowerer<'c, 'm> {
    pub(crate) const fn new(compiler: &'c mut Compiler<'m>, model: &'c mut TlaSpecModel) -> Self {
        Self { compiler, model, state_preds: Vec::new(), action_preds: Vec::new() }
    }

    pub(crate) fn lower_spec(
        mut self,
        fairness_asts: &[Expr],
        property_names: &[String],
    ) -> Result<TlaLivenessData, TlaSyntaxError> {
        let mut fairness = Vec::new();
        for fair_expr in fairness_asts {
            let lowered = self.lower_expr(fair_expr, &[], &[], 0)?;
            flatten_conjuncts(lowered, &mut fairness);
        }

        let mut prop_formulas = Vec::with_capacity(property_names.len());
        for prop_name in property_names {
            let op_def = self.compiler.lookup_ast_op(prop_name).ok_or_else(|| {
                TlaSyntaxError::model(format!("PROPERTY operator '{prop_name}' not found"))
            })?;
            if !op_def.params.is_empty() {
                return Err(TlaSyntaxError::unsupported(
                    op_def.span,
                    format!("parameterized PROPERTY operator '{prop_name}'"),
                ));
            }
            let body = op_def.body.clone();
            let formula = self.lower_expr(&body, &[], &[], 0)?;
            prop_formulas.push(formula);
        }

        let property = if prop_formulas.len() == 1 {
            prop_formulas.into_iter().next().unwrap_or(Formula::Bool(true))
        } else {
            Formula::and(prop_formulas)
        };

        Ok(TlaLivenessData {
            spec: LivenessSpec::with_fairness(property, fairness),
            state_preds: self.state_preds,
            action_preds: self.action_preds,
        })
    }

    fn compile_and_sync(
        &mut self,
        expr: &Expr,
        bound_names: &[String],
    ) -> Result<CompiledExpr, TlaSyntaxError> {
        let compiled = self.compiler.compile_expr_public(expr, bound_names)?;
        self.compiler.sync_compiled_ops_into(self.model);
        Ok(compiled)
    }

    fn eval_const_domain(
        &mut self,
        domain_expr: &Expr,
        bound_names: &[String],
        bound_values: &[Value],
    ) -> Result<Vec<Value>, TlaSyntaxError> {
        let compiled = self.compile_and_sync(domain_expr, bound_names)?;
        if matches!(compiled, CompiledExpr::BuiltinSet(BuiltinSetKind::Boolean)) {
            return Ok(vec![Value::Bool(false), Value::Bool(true)]);
        }
        let mut locals = bound_values.to_vec();
        let val =
            self.model.eval_value_public(&compiled, &[], &[], &mut locals).map_err(|err| {
                TlaSyntaxError::unsupported(
                    domain_expr.span,
                    format!("temporal quantifier domain is not a finite constant set: {err}"),
                )
            })?;
        match val {
            Value::Set(elems) => Ok(elems.iter().cloned().collect()),
            other => Err(TlaSyntaxError::unsupported(
                domain_expr.span,
                format!("temporal quantifier domain evaluated to non-set {other}"),
            )),
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "dispatch/lowering function kept unified to preserve control flow and parity"
    )]
    fn lower_expr(
        &mut self,
        expr: &Expr,
        bound_names: &[String],
        bound_values: &[Value],
        depth: usize,
    ) -> Result<Formula, TlaSyntaxError> {
        if depth > MAX_AST_DEPTH {
            return Err(TlaSyntaxError::unsupported(
                expr.span,
                "temporal formula recursion depth exceeded",
            ));
        }

        let is_temporal = self.compiler.expr_contains_temporal(expr);
        if !is_temporal {
            if self.compiler.expr_contains_action_level(expr) {
                let compiled = self.compile_and_sync(expr, bound_names)?;
                let id = self.action_preds.len();
                self.action_preds.push(CompiledActionPred {
                    action: compiled,
                    subscript: None,
                    kind: ActionPredKind::Plain,
                    bound_locals: bound_values.to_vec(),
                });
                return Ok(Formula::action(id));
            }
            let compiled = self.compile_and_sync(expr, bound_names)?;
            let id = self.state_preds.len();
            self.state_preds
                .push(CompiledStatePred { expr: compiled, bound_locals: bound_values.to_vec() });
            return Ok(Formula::state(id));
        }

        match &expr.kind {
            ExprKind::Ident(name) => {
                let Some(op_def) = self.compiler.lookup_ast_op(name) else {
                    return Err(TlaSyntaxError::unsupported(
                        expr.span,
                        format!("unknown temporal operator '{name}'"),
                    ));
                };
                if !op_def.params.is_empty() {
                    return Err(TlaSyntaxError::unsupported(
                        expr.span,
                        format!("temporal operator '{name}' requires arguments"),
                    ));
                }
                let body = op_def.body.clone();
                self.lower_expr(&body, &[], &[], depth + 1)
            }
            ExprKind::Call { name, args } => {
                let Some(op_def) = self.compiler.lookup_ast_op(name) else {
                    return Err(TlaSyntaxError::unsupported(
                        expr.span,
                        format!("unknown temporal operator '{name}'"),
                    ));
                };
                if op_def.params.len() != args.len() {
                    return Err(TlaSyntaxError::unsupported(
                        expr.span,
                        format!("arity mismatch in temporal operator '{name}'"),
                    ));
                }
                let params = op_def.params.clone();
                let body = op_def.body.clone();
                let mut arg_values = Vec::with_capacity(args.len());
                for arg in args {
                    let compiled_arg = self.compile_and_sync(arg, bound_names)?;
                    let mut locals = bound_values.to_vec();
                    let val = self
                        .model
                        .eval_value_public(&compiled_arg, &[], &[], &mut locals)
                        .map_err(|err| {
                            TlaSyntaxError::unsupported(
                                arg.span,
                                format!(
                                    "argument to temporal operator '{name}' is not constant: {err}"
                                ),
                            )
                        })?;
                    arg_values.push(val);
                }
                self.lower_expr(&body, &params, &arg_values, depth + 1)
            }
            ExprKind::Unary { op: UnaryOp::Box, expr: inner } => match &inner.kind {
                ExprKind::Unary { op: UnaryOp::Diamond, expr: inner2 } => {
                    let sub = self.lower_expr(inner2, bound_names, bound_values, depth + 1)?;
                    Ok(Formula::always_eventually(sub))
                }
                ExprKind::StutterAction { action, subscript } => {
                    let compiled_action = self.compile_and_sync(action, bound_names)?;
                    let compiled_sub = self.compile_and_sync(subscript, bound_names)?;
                    let id = self.action_preds.len();
                    self.action_preds.push(CompiledActionPred {
                        action: compiled_action,
                        subscript: Some(compiled_sub),
                        kind: ActionPredKind::Box,
                        bound_locals: bound_values.to_vec(),
                    });
                    Ok(Formula::always(Formula::action(id)))
                }
                _ => {
                    let sub = self.lower_expr(inner, bound_names, bound_values, depth + 1)?;
                    Ok(Formula::always(sub))
                }
            },
            ExprKind::Unary { op: UnaryOp::Diamond, expr: inner } => {
                if let ExprKind::Unary { op: UnaryOp::Box, expr: inner2 } = &inner.kind {
                    let sub = self.lower_expr(inner2, bound_names, bound_values, depth + 1)?;
                    Ok(Formula::eventually_always(sub))
                } else {
                    let sub = self.lower_expr(inner, bound_names, bound_values, depth + 1)?;
                    Ok(Formula::eventually(sub))
                }
            }
            ExprKind::Unary { op: UnaryOp::Not, expr: inner } => {
                let sub = self.lower_expr(inner, bound_names, bound_values, depth + 1)?;
                Ok(Formula::negate(sub))
            }
            ExprKind::Binary { op, left, right } => match op {
                BinaryOp::LeadsTo => {
                    let lhs = self.lower_expr(left, bound_names, bound_values, depth + 1)?;
                    let rhs = self.lower_expr(right, bound_names, bound_values, depth + 1)?;
                    Ok(Formula::leads_to(lhs, rhs))
                }
                BinaryOp::And => {
                    let lhs = self.lower_expr(left, bound_names, bound_values, depth + 1)?;
                    let rhs = self.lower_expr(right, bound_names, bound_values, depth + 1)?;
                    Ok(Formula::and2(lhs, rhs))
                }
                BinaryOp::Or => {
                    let lhs = self.lower_expr(left, bound_names, bound_values, depth + 1)?;
                    let rhs = self.lower_expr(right, bound_names, bound_values, depth + 1)?;
                    Ok(Formula::or2(lhs, rhs))
                }
                BinaryOp::Implies => {
                    let lhs = self.lower_expr(left, bound_names, bound_values, depth + 1)?;
                    let rhs = self.lower_expr(right, bound_names, bound_values, depth + 1)?;
                    Ok(Formula::implies(lhs, rhs))
                }
                BinaryOp::Iff => {
                    let lhs = self.lower_expr(left, bound_names, bound_values, depth + 1)?;
                    let rhs = self.lower_expr(right, bound_names, bound_values, depth + 1)?;
                    Ok(Formula::and2(
                        Formula::implies(lhs.clone(), rhs.clone()),
                        Formula::implies(rhs, lhs),
                    ))
                }
                _ => Err(TlaSyntaxError::unsupported(
                    expr.span,
                    format!("unsupported temporal binary operator {op:?}"),
                )),
            },
            ExprKind::Fairness { kind, subscript, action } => {
                let compiled_action = self.compile_and_sync(action, bound_names)?;
                let compiled_sub = self.compile_and_sync(subscript, bound_names)?;
                let id = self.action_preds.len();
                self.action_preds.push(CompiledActionPred {
                    action: compiled_action,
                    subscript: Some(compiled_sub),
                    kind: ActionPredKind::Angle,
                    bound_locals: bound_values.to_vec(),
                });
                Ok(match kind {
                    FairnessKind::Weak => Formula::weak_fairness(id),
                    FairnessKind::Strong => Formula::strong_fairness(id),
                })
            }
            ExprKind::StutterAction { action, subscript } => {
                let compiled_action = self.compile_and_sync(action, bound_names)?;
                let compiled_sub = self.compile_and_sync(subscript, bound_names)?;
                let id = self.action_preds.len();
                self.action_preds.push(CompiledActionPred {
                    action: compiled_action,
                    subscript: Some(compiled_sub),
                    kind: ActionPredKind::Box,
                    bound_locals: bound_values.to_vec(),
                });
                Ok(Formula::action(id))
            }
            ExprKind::Quantifier { kind, bounds, body } => {
                self.lower_quantified(*kind, bounds, body, bound_names, bound_values, depth + 1)
            }
            _ => Err(TlaSyntaxError::unsupported(
                expr.span,
                "unsupported temporal expression in PROPERTY or SPECIFICATION",
            )),
        }
    }

    fn lower_quantified(
        &mut self,
        kind: Quantifier,
        bounds: &[BoundVars],
        body: &Expr,
        bound_names: &[String],
        bound_values: &[Value],
        depth: usize,
    ) -> Result<Formula, TlaSyntaxError> {
        let mut items = Vec::new();
        let mut names_buf = bound_names.to_vec();
        let mut values_buf = bound_values.to_vec();
        self.unroll_bounds(bounds, 0, 0, body, &mut names_buf, &mut values_buf, &mut items, depth)?;
        Ok(match kind {
            Quantifier::Forall => Formula::and(items),
            Quantifier::Exists => Formula::or(items),
        })
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "hot-path evaluator/lowering passes explicit state slices to avoid wrapper overhead"
    )]
    fn unroll_bounds(
        &mut self,
        bounds: &[BoundVars],
        group_idx: usize,
        name_idx: usize,
        body: &Expr,
        names_buf: &mut Vec<String>,
        values_buf: &mut Vec<Value>,
        out: &mut Vec<Formula>,
        depth: usize,
    ) -> Result<(), TlaSyntaxError> {
        if group_idx >= bounds.len() {
            let lowered = self.lower_expr(body, names_buf, values_buf, depth)?;
            out.push(lowered);
            return Ok(());
        }
        let group = &bounds[group_idx];
        let elems = self.eval_const_domain(&group.domain, names_buf, values_buf)?;
        let var_name = group.names[name_idx].clone();
        let (next_group, next_name) = if name_idx + 1 < group.names.len() {
            (group_idx, name_idx + 1)
        } else {
            (group_idx + 1, 0)
        };
        for elem in elems {
            names_buf.push(var_name.clone());
            values_buf.push(elem);
            self.unroll_bounds(
                bounds, next_group, next_name, body, names_buf, values_buf, out, depth,
            )?;
            values_buf.pop();
            names_buf.pop();
        }
        Ok(())
    }
}

fn flatten_conjuncts(formula: Formula, out: &mut Vec<Formula>) {
    match formula {
        Formula::And(items) => {
            for item in items {
                flatten_conjuncts(item, out);
            }
        }
        other => out.push(other),
    }
}

pub(crate) fn expr_contains_action_level_helper(
    expr: &Expr,
    ast_ops: &HashMap<String, &OperatorDef>,
    op_overrides: &HashMap<String, String>,
) -> bool {
    contains_action_level(expr, ast_ops, op_overrides, 0)
}
