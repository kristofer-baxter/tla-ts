use std::fmt::Write as _;
use std::sync::Arc;

use tla_core::{Transition, TransitionSystem, Value};

use crate::ast::{BinaryOp, Quantifier};
use crate::error::TlaSyntaxError;
use crate::eval::{
    ActionCont, ActionEnv, CompiledBound, CompiledExpr, EvalCtx, StateRepr, TlaSpecModel, TlaState,
    intern_static_label,
};
use crate::eval_helpers::{
    fast_fingerprint_value, mix_var_fp, resolve_op, tla_values_equal, undo_assigned,
    value_same_fast,
};

struct TopLevelEmitCtx<'a> {
    current: &'a [Value],
    parent_var_fps: &'a [u64],
    next_buf: &'a mut [Option<Value>],
    locals: &'a mut Vec<Value>,
    out: &'a mut Vec<Transition<TlaState>>,
}

struct AssignedTracker {
    mask: u64,
    overflow: Vec<usize>,
}

impl AssignedTracker {
    const fn new() -> Self {
        Self { mask: 0, overflow: Vec::new() }
    }

    fn record(&mut self, var_idx: usize) {
        if var_idx < 64 {
            self.mask |= 1u64 << var_idx;
        } else {
            self.overflow.push(var_idx);
        }
    }

    fn undo(&self, next: &mut [Option<Value>]) {
        undo_assigned(next, self.mask, &self.overflow);
    }
}

impl TlaSpecModel {
    /// Backtracking action evaluator for `Init` (`is_init = true`) and `Next` (`is_init = false`).
    /// Mutates `env.next` in place and restores every assignment on backtrack.
    pub(crate) fn eval_action(
        &self,
        expr: &CompiledExpr,
        env: &mut ActionEnv<'_>,
        cont: ActionCont<'_>,
    ) -> Result<bool, TlaSyntaxError> {
        match expr {
            CompiledExpr::AndList(items) => self.eval_conjuncts(items, env, cont),
            CompiledExpr::Binary { op: BinaryOp::And, left, right } => {
                let base_len = env.locals.len();
                let current = env.current;
                let frame_base = env.frame_base;
                let let_ops = env.let_ops;
                let is_init = env.is_init;
                self.eval_action(left, env, &mut |next_after_left, locs| {
                    let tail = locs.split_off(base_len);
                    let mut right_env = ActionEnv {
                        current,
                        next: next_after_left,
                        locals: locs,
                        frame_base,
                        let_ops,
                        is_init,
                    };
                    let result = self.eval_action(right, &mut right_env, cont);
                    locs.extend(tail);
                    result
                })
            }
            CompiledExpr::OrList(items) => {
                for item in items {
                    if !self.eval_action(item, env, cont)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            CompiledExpr::Binary { op: BinaryOp::Or, left, right } => {
                if !self.eval_action(left, env, cont)? {
                    return Ok(false);
                }
                self.eval_action(right, env, cont)
            }
            CompiledExpr::Quantifier { kind: Quantifier::Exists, bounds, body } => {
                self.eval_action_exists(bounds, body, env, cont)
            }
            CompiledExpr::OpCall { op_id, args } => {
                self.eval_action_op_call(*op_id, args, env, cont)
            }
            CompiledExpr::If { cond, then_branch, else_branch } => {
                let (ctx, locals) = env.split_eval();
                if self.eval_bool(cond, ctx, locals)? {
                    self.eval_action(then_branch, env, cont)
                } else {
                    self.eval_action(else_branch, env, cont)
                }
            }
            CompiledExpr::Let { defs, body } => {
                let mut merged_lets = env.let_ops.to_vec();
                merged_lets.extend(defs.iter().cloned());
                let mut inner_env = ActionEnv {
                    current: env.current,
                    next: env.next,
                    locals: env.locals,
                    frame_base: env.frame_base,
                    let_ops: &merged_lets,
                    is_init: env.is_init,
                };
                self.eval_action(body, &mut inner_env, cont)
            }
            CompiledExpr::Case { arms, other } => {
                for arm in arms {
                    let (ctx, locals) = env.split_eval();
                    if self.eval_bool(&arm.guard, ctx, locals)? {
                        return self.eval_action(&arm.body, env, cont);
                    }
                }
                if let Some(default_expr) = other {
                    self.eval_action(default_expr, env, cont)
                } else {
                    Err(TlaSyntaxError::eval("no CASE arm matched and no OTHER branch"))
                }
            }
            CompiledExpr::Unchanged(vars) => Self::eval_action_unchanged(vars, env, cont),
            CompiledExpr::Binary { op: BinaryOp::Eq, left, right } => {
                self.eval_action_eq(expr, left, right, env, cont)
            }
            CompiledExpr::Binary { op: BinaryOp::In, left, right } => {
                self.eval_action_in(expr, left, right, env, cont)
            }
            _ => {
                let (ctx, locals) = env.split_eval();
                if self.eval_bool(expr, ctx, locals)? {
                    cont(env.next, env.locals)
                } else {
                    Ok(true)
                }
            }
        }
    }

    fn eval_action_op_call(
        &self,
        op_id: usize,
        args: &[CompiledExpr],
        env: &mut ActionEnv<'_>,
        cont: ActionCont<'_>,
    ) -> Result<bool, TlaSyntaxError> {
        let op = resolve_op(&self.ops, env.let_ops, op_id);
        let callee_let_ops = &env.let_ops[..op.let_scope_len];
        let new_base = env.locals.len();
        for arg in args {
            let (ctx, locals) = env.split_eval();
            let val = self.eval_value(arg, ctx, locals)?;
            locals.push(val);
        }
        let mut callee_env = ActionEnv {
            current: env.current,
            next: env.next,
            locals: env.locals,
            frame_base: new_base,
            let_ops: callee_let_ops,
            is_init: env.is_init,
        };
        let result = self.eval_action(&op.body, &mut callee_env, cont);
        env.locals.truncate(new_base);
        result
    }

    fn eval_action_unchanged(
        vars: &[usize],
        env: &mut ActionEnv<'_>,
        cont: ActionCont<'_>,
    ) -> Result<bool, TlaSyntaxError> {
        let mut tracker = AssignedTracker::new();
        let matched = apply_unchanged_vars(vars, env, &mut tracker)?;
        if !matched {
            tracker.undo(env.next);
            return Ok(true);
        }
        let result = cont(env.next, env.locals);
        tracker.undo(env.next);
        result
    }

    fn eval_action_eq(
        &self,
        expr: &CompiledExpr,
        left: &CompiledExpr,
        right: &CompiledExpr,
        env: &mut ActionEnv<'_>,
        cont: ActionCont<'_>,
    ) -> Result<bool, TlaSyntaxError> {
        if let Some(idx) = assign_target_var(env.is_init, left) {
            let (ctx, locals) = env.split_eval();
            let rhs_val = self.eval_value(right, ctx, locals)?;
            if let Some(existing) = &env.next[idx] {
                if tla_values_equal(existing, &rhs_val) {
                    return cont(env.next, env.locals);
                }
                return Ok(true);
            }
            env.next[idx] = Some(rhs_val);
            let result = cont(env.next, env.locals);
            env.next[idx] = None;
            return result;
        }
        let (ctx, locals) = env.split_eval();
        if self.eval_bool(expr, ctx, locals)? { cont(env.next, env.locals) } else { Ok(true) }
    }

    fn eval_action_in(
        &self,
        expr: &CompiledExpr,
        left: &CompiledExpr,
        right: &CompiledExpr,
        env: &mut ActionEnv<'_>,
        cont: ActionCont<'_>,
    ) -> Result<bool, TlaSyntaxError> {
        if let Some(idx) = assign_target_var(env.is_init, left) {
            if let Some(existing) = env.next[idx].clone() {
                let (ctx, locals) = env.split_eval();
                if self.eval_in(&existing, right, ctx, locals)? {
                    return cont(env.next, env.locals);
                }
                return Ok(true);
            }
            let (ctx, locals) = env.split_eval();
            let elems = self.eval_set_elements(right, ctx, locals)?;
            for elem in elems.iter() {
                env.next[idx] = Some(elem.clone());
                let keep_going = cont(env.next, env.locals);
                env.next[idx] = None;
                if !keep_going? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        let (ctx, locals) = env.split_eval();
        if self.eval_bool(expr, ctx, locals)? { cont(env.next, env.locals) } else { Ok(true) }
    }

    fn eval_conjuncts(
        &self,
        items: &[CompiledExpr],
        env: &mut ActionEnv<'_>,
        cont: ActionCont<'_>,
    ) -> Result<bool, TlaSyntaxError> {
        let mut tracker = AssignedTracker::new();
        for (idx, item) in items.iter().enumerate() {
            match item {
                CompiledExpr::Unchanged(vars) => {
                    match apply_unchanged_vars(vars, env, &mut tracker) {
                        Ok(true) => {}
                        Ok(false) => {
                            tracker.undo(env.next);
                            return Ok(true);
                        }
                        Err(err) => {
                            tracker.undo(env.next);
                            return Err(err);
                        }
                    }
                }
                CompiledExpr::Binary { op: BinaryOp::Eq, left, right } => {
                    match self.eval_conjunct_eq(item, left, right, env, &mut tracker) {
                        Ok(true) => {}
                        Ok(false) => {
                            tracker.undo(env.next);
                            return Ok(true);
                        }
                        Err(err) => {
                            tracker.undo(env.next);
                            return Err(err);
                        }
                    }
                }
                CompiledExpr::Binary { op: BinaryOp::In, left, .. }
                    if assign_target_var(env.is_init, left).is_none() =>
                {
                    if !self.eval_conjunct_guard(item, env, &tracker)? {
                        return Ok(true);
                    }
                }
                CompiledExpr::AndList(_)
                | CompiledExpr::OrList(_)
                | CompiledExpr::Binary {
                    op: BinaryOp::And | BinaryOp::Or | BinaryOp::In, ..
                }
                | CompiledExpr::Quantifier { kind: Quantifier::Exists, .. }
                | CompiledExpr::OpCall { .. }
                | CompiledExpr::If { .. }
                | CompiledExpr::Let { .. }
                | CompiledExpr::Case { .. } => {
                    let result = self.eval_conjunct_branching(item, &items[idx + 1..], env, cont);
                    tracker.undo(env.next);
                    return result;
                }
                _ => {
                    if !self.eval_conjunct_guard(item, env, &tracker)? {
                        return Ok(true);
                    }
                }
            }
        }

        let result = cont(env.next, env.locals);
        tracker.undo(env.next);
        result
    }

    fn eval_conjunct_eq(
        &self,
        item: &CompiledExpr,
        left: &CompiledExpr,
        right: &CompiledExpr,
        env: &mut ActionEnv<'_>,
        tracker: &mut AssignedTracker,
    ) -> Result<bool, TlaSyntaxError> {
        let Some(var_idx) = assign_target_var(env.is_init, left) else {
            let (ctx, locals) = env.split_eval();
            return self.eval_bool(item, ctx, locals);
        };
        let (ctx, locals) = env.split_eval();
        let rhs_val = self.eval_value(right, ctx, locals)?;
        if let Some(existing) = &env.next[var_idx] {
            return Ok(tla_values_equal(existing, &rhs_val));
        }
        env.next[var_idx] = Some(rhs_val);
        tracker.record(var_idx);
        Ok(true)
    }

    fn eval_conjunct_guard(
        &self,
        item: &CompiledExpr,
        env: &mut ActionEnv<'_>,
        tracker: &AssignedTracker,
    ) -> Result<bool, TlaSyntaxError> {
        let (ctx, locals) = env.split_eval();
        match self.eval_bool(item, ctx, locals) {
            Ok(true) => Ok(true),
            Ok(false) => {
                tracker.undo(env.next);
                Ok(false)
            }
            Err(err) => {
                tracker.undo(env.next);
                Err(err)
            }
        }
    }

    fn eval_conjunct_branching(
        &self,
        item: &CompiledExpr,
        rest: &[CompiledExpr],
        env: &mut ActionEnv<'_>,
        cont: ActionCont<'_>,
    ) -> Result<bool, TlaSyntaxError> {
        let base_len = env.locals.len();
        let current = env.current;
        let frame_base = env.frame_base;
        let let_ops = env.let_ops;
        let is_init = env.is_init;
        self.eval_action(item, env, &mut |updated_next, locs| {
            let mut rest_env = ActionEnv {
                current,
                next: updated_next,
                locals: locs,
                frame_base,
                let_ops,
                is_init,
            };
            if rest_env.locals.len() == base_len {
                self.eval_conjuncts(rest, &mut rest_env, cont)
            } else {
                let tail = rest_env.locals.split_off(base_len);
                let inner = self.eval_conjuncts(rest, &mut rest_env, cont);
                rest_env.locals.extend(tail);
                inner
            }
        })
    }

    fn eval_action_exists(
        &self,
        bounds: &[CompiledBound],
        body: &CompiledExpr,
        env: &mut ActionEnv<'_>,
        cont: ActionCont<'_>,
    ) -> Result<bool, TlaSyntaxError> {
        let Some((bound, rest)) = bounds.split_first() else {
            return self.eval_action(body, env, cont);
        };
        let (ctx, locals) = env.split_eval();
        let elems = self.eval_set_elements(&bound.domain, ctx, locals)?;
        self.eval_action_exists_vars(&elems, bound.var_count, rest, body, env, cont)
    }

    fn eval_action_exists_vars(
        &self,
        elems: &[Value],
        remaining: usize,
        rest_bounds: &[CompiledBound],
        body: &CompiledExpr,
        env: &mut ActionEnv<'_>,
        cont: ActionCont<'_>,
    ) -> Result<bool, TlaSyntaxError> {
        if remaining == 0 {
            return self.eval_action_exists(rest_bounds, body, env, cont);
        }
        for elem in elems {
            env.locals.push(elem.clone());
            let keep_going =
                self.eval_action_exists_vars(elems, remaining - 1, rest_bounds, body, env, cont);
            env.locals.pop();
            if !keep_going? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn emit_top_level_action(
        &self,
        expr: &CompiledExpr,
        action_label: Option<&'static str>,
        emit: &mut TopLevelEmitCtx<'_>,
    ) {
        match expr {
            CompiledExpr::OrList(branches) => {
                for branch in branches {
                    let label = self.infer_action_label(branch).or(action_label);
                    self.emit_top_level_action(branch, label, emit);
                }
            }
            CompiledExpr::Binary { op: BinaryOp::Or, left, right } => {
                let left_label = self.infer_action_label(left).or(action_label);
                self.emit_top_level_action(left, left_label, emit);
                let right_label = self.infer_action_label(right).or(action_label);
                self.emit_top_level_action(right, right_label, emit);
            }
            _ => {
                let label = self.infer_action_label(expr).or(action_label);
                emit.next_buf.fill(None);
                emit.locals.clear();
                let current = emit.current;
                let parent_var_fps = emit.parent_var_fps;
                let mut env = ActionEnv {
                    current,
                    next: emit.next_buf,
                    locals: emit.locals,
                    frame_base: 0,
                    let_ops: &[],
                    is_init: false,
                };
                let res = self.eval_action(expr, &mut env, &mut |candidate, _locs| {
                    let mut fp = self.fp_table.initial_fingerprint();
                    for (idx, slot) in candidate.iter().enumerate() {
                        let Some(val) = slot else {
                            return Err(TlaSyntaxError::eval(format!(
                                "variable '{}' not assigned by Next",
                                self.var_names[idx]
                            )));
                        };
                        let var_fp = if value_same_fast(val, &current[idx]) {
                            parent_var_fps[idx]
                        } else {
                            self.var_fingerprint(val)
                        };
                        fp = self.fp_table.extend_long(fp, mix_var_fp(var_fp).cast_signed());
                    }
                    let vars: Arc<[Value]> = candidate
                        .iter()
                        .map(|slot| slot.as_ref().expect("checked above").clone())
                        .collect();
                    emit.out.push(Transition::new(
                        label,
                        TlaState { repr: StateRepr::General(vars), runtime_violation: None, fp },
                    ));
                    Ok(true)
                });
                if let Err(err) = res {
                    let violation = intern_static_label(&err.to_string());
                    let vars: Arc<[Value]> = Arc::from(current);
                    let fp = self.compute_state_fingerprint(&vars, Some(violation));
                    emit.out.push(Transition::new(
                        label,
                        TlaState {
                            repr: StateRepr::General(vars),
                            runtime_violation: Some(violation),
                            fp,
                        },
                    ));
                }
            }
        }
    }

    #[inline]
    fn var_fingerprint(&self, value: &Value) -> u64 {
        fast_fingerprint_value(value, &self.fp_table, self.fp_table.initial_fingerprint())
    }

    pub(crate) fn compute_state_fingerprint(
        &self,
        vars: &[Value],
        runtime_violation: Option<&'static str>,
    ) -> u64 {
        let mut fp = self.fp_table.initial_fingerprint();
        for var in vars {
            let vfp = self.var_fingerprint(var);
            fp = self.fp_table.extend_long(fp, mix_var_fp(vfp).cast_signed());
        }
        if let Some(violation) = runtime_violation {
            fp = self.fp_table.extend_byte(fp, 0xff);
            let (next_fp, _) = self.fp_table.extend_string(fp, violation);
            fp = next_fp;
        }
        fp
    }

    pub(crate) fn eval_init_general(&self, out: &mut Vec<TlaState>) {
        let mut next_buf = vec![None; self.var_names.len()];
        let mut locals = Vec::new();
        let mut env = ActionEnv {
            current: &[],
            next: &mut next_buf,
            locals: &mut locals,
            frame_base: 0,
            let_ops: &[],
            is_init: true,
        };
        let res = self.eval_action(&self.init, &mut env, &mut |candidate, _locs| {
            let mut fp = self.fp_table.initial_fingerprint();
            for (idx, slot) in candidate.iter().enumerate() {
                let Some(val) = slot else {
                    return Err(TlaSyntaxError::eval(format!(
                        "variable '{}' not assigned by Init",
                        self.var_names[idx]
                    )));
                };
                let vfp = self.var_fingerprint(val);
                fp = self.fp_table.extend_long(fp, mix_var_fp(vfp).cast_signed());
            }
            let vars: Arc<[Value]> = candidate
                .iter()
                .map(|slot| slot.as_ref().expect("checked above").clone())
                .collect();
            out.push(TlaState { repr: StateRepr::General(vars), runtime_violation: None, fp });
            Ok(true)
        });
        if let Err(err) = res {
            let violation = intern_static_label(&err.to_string());
            let vars: Arc<[Value]> = Arc::from(vec![Value::Bool(false); self.var_names.len()]);
            let fp = self.compute_state_fingerprint(&vars, Some(violation));
            out.push(TlaState {
                repr: StateRepr::General(vars),
                runtime_violation: Some(violation),
                fp,
            });
        }
    }

    fn infer_action_label(&self, expr: &CompiledExpr) -> Option<&'static str> {
        match expr {
            CompiledExpr::OpCall { op_id, .. } => self.ops.get(*op_id).map(|op| op.name),
            _ => None,
        }
    }
}

#[inline]
const fn assign_target_var(is_init: bool, left: &CompiledExpr) -> Option<usize> {
    match (is_init, left) {
        (true, CompiledExpr::Var(idx)) | (false, CompiledExpr::PrimedVar(idx)) => Some(*idx),
        _ => None,
    }
}

fn apply_unchanged_vars(
    vars: &[usize],
    env: &mut ActionEnv<'_>,
    tracker: &mut AssignedTracker,
) -> Result<bool, TlaSyntaxError> {
    if env.is_init {
        return Err(TlaSyntaxError::eval("UNCHANGED cannot be used in Init"));
    }
    for &var_idx in vars {
        let Some(curr_val) = env.current.get(var_idx) else {
            return Err(TlaSyntaxError::eval("UNCHANGED evaluated outside action context"));
        };
        if let Some(existing) = &env.next[var_idx] {
            if existing != curr_val {
                return Ok(false);
            }
        } else {
            env.next[var_idx] = Some(curr_val.clone());
            tracker.record(var_idx);
        }
    }
    Ok(true)
}

impl TransitionSystem for TlaSpecModel {
    type State = TlaState;

    fn init_states(&self, out: &mut Vec<Self::State>) {
        if let Some(packed) = &self.packed {
            packed.init_states(&self.fp_table, out);
            return;
        }
        self.eval_init_general(out);
    }

    fn next_states(&self, state: &Self::State, out: &mut Vec<Transition<Self::State>>) {
        if state.runtime_violation.is_some() {
            return;
        }
        let start_len = out.len();
        if let Some(packed) = &self.packed
            && !matches!(state.repr, StateRepr::General(_))
        {
            let words = packed.unpack_repr(&state.repr);
            packed.next_states(self, &words, out);
            if self.check_deadlock && out.len() == start_len {
                let violation = Some("Deadlock reached");
                let fp = self.fp_table.extend_byte(state.fp, 0xff);
                out.push(Transition::new(
                    Some("Deadlock"),
                    TlaState { repr: state.repr.clone(), runtime_violation: violation, fp },
                ));
            }
            return;
        }
        let StateRepr::General(current_vars) = &state.repr else {
            return;
        };
        let var_count = self.var_names.len();
        let mut next_buf = vec![None; var_count];
        let mut locals = Vec::with_capacity(8);

        if var_count <= 16 {
            let mut parent_var_fps = [0u64; 16];
            for (idx, val) in current_vars.iter().enumerate() {
                parent_var_fps[idx] = self.var_fingerprint(val);
            }
            let mut emit = TopLevelEmitCtx {
                current: current_vars,
                parent_var_fps: &parent_var_fps[..var_count],
                next_buf: &mut next_buf,
                locals: &mut locals,
                out,
            };
            self.emit_top_level_action(&self.next, Some("Next"), &mut emit);
        } else {
            let parent_var_fps: Vec<u64> =
                current_vars.iter().map(|val| self.var_fingerprint(val)).collect();
            let mut emit = TopLevelEmitCtx {
                current: current_vars,
                parent_var_fps: &parent_var_fps,
                next_buf: &mut next_buf,
                locals: &mut locals,
                out,
            };
            self.emit_top_level_action(&self.next, Some("Next"), &mut emit);
        }

        if let Some(packed) = &self.packed {
            for transition in &mut out[start_len..] {
                if transition.state.runtime_violation.is_none()
                    && let StateRepr::General(vars) = &transition.state.repr
                    && let Some(repacked) = packed.try_pack_state(&self.fp_table, vars)
                {
                    transition.state = repacked;
                }
            }
        }

        if self.check_deadlock && out.len() == start_len {
            let violation = Some("Deadlock reached");
            let fp = self.compute_state_fingerprint(current_vars, violation);
            out.push(Transition::new(
                Some("Deadlock"),
                TlaState {
                    repr: StateRepr::General(Arc::clone(current_vars)),
                    runtime_violation: violation,
                    fp,
                },
            ));
        }
    }

    fn check_invariants(&self, state: &Self::State) -> Option<&'static str> {
        if let Some(violation) = state.runtime_violation {
            return Some(violation);
        }
        if let Some(packed) = &self.packed
            && !matches!(state.repr, StateRepr::General(_))
        {
            let words = packed.unpack_repr(&state.repr);
            return packed.check_invariants(&words);
        }
        let StateRepr::General(vars) = &state.repr else {
            return None;
        };
        let mut locals = Vec::new();
        let ctx = EvalCtx::new(vars, &[], false);
        for (name, expr) in &self.constraints {
            match self.eval_bool(expr, ctx, &mut locals) {
                Ok(true) => {}
                Ok(false) => break,
                Err(err) => return Some(intern_static_label(&format!("{name}: {err}"))),
            }
        }
        for (name, expr) in &self.invariants {
            match self.eval_bool(expr, ctx, &mut locals) {
                Ok(true) => {}
                Ok(false) => return Some(*name),
                Err(err) => return Some(intern_static_label(&format!("{name}: {err}"))),
            }
        }
        None
    }

    fn satisfies_constraint(&self, state: &Self::State) -> bool {
        if state.runtime_violation.is_some() || self.constraints.is_empty() {
            return true;
        }
        if let Some(packed) = &self.packed
            && !matches!(state.repr, StateRepr::General(_))
        {
            let words = packed.unpack_repr(&state.repr);
            return packed.satisfies_constraint(&words);
        }
        let StateRepr::General(vars) = &state.repr else {
            return true;
        };
        let mut locals = Vec::new();
        let ctx = EvalCtx::new(vars, &[], false);
        for (_, expr) in &self.constraints {
            match self.eval_bool(expr, ctx, &mut locals) {
                Ok(true) => {}
                Ok(false) => return false,
                Err(_) => return true,
            }
        }
        true
    }

    #[inline]
    fn fingerprint(&self, state: &Self::State) -> u64 {
        state.fp
    }

    fn format_state(&self, state: &Self::State) -> String {
        let mut out = String::new();
        if let Some(packed) = &self.packed
            && !matches!(state.repr, StateRepr::General(_))
        {
            let words = packed.unpack_repr(&state.repr);
            let decoded = packed.decode_vars(&words);
            for (name, val) in self.var_names.iter().zip(decoded.iter()) {
                writeln!(out, "/\\ {name} = {val}").expect("writing to a String cannot fail");
            }
        } else if let StateRepr::General(vars) = &state.repr {
            for (name, val) in self.var_names.iter().zip(vars.iter()) {
                writeln!(out, "/\\ {name} = {val}").expect("writing to a String cannot fail");
            }
        }
        if let Some(violation) = state.runtime_violation {
            writeln!(out, "/\\ <error> = {violation}").expect("writing to a String cannot fail");
        }
        out
    }
}
