use std::sync::{Arc, OnceLock};

use tla_core::{Symbol, Value, intern, lmap_keys_first, lmap_new, lset_new};

use crate::eval_ops::{
    apply_compound_assign, eval_binary, eval_index, eval_math_method, eval_member,
    eval_rounded_div, eval_unary, extract_iterable, update_nested, value_to_int,
    value_to_js_string, values_strict_eq,
};
use crate::ir::{
    ArrayItem, ArrowBody, ArrowFn, AssignOp, AssignTarget, BinaryOp, Callee, CollectionKind, Expr,
    HelperFn, IterKind, LogicalOp, ObjectProp, PathStep, Stmt, SwitchCase, UpdateOp, VarRef,
    is_nullish, undefined_value,
};

const MAX_LOOP_ITERATIONS: usize = 100_000;
const MAX_CALL_DEPTH: usize = 64;

#[inline]
fn done_sym() -> Symbol {
    static SYM: OnceLock<Symbol> = OnceLock::new();
    *SYM.get_or_init(|| intern("done"))
}

#[inline]
fn value_sym() -> Symbol {
    static SYM: OnceLock<Symbol> = OnceLock::new();
    *SYM.get_or_init(|| intern("value"))
}

#[inline]
fn length_sym() -> Symbol {
    static SYM: OnceLock<Symbol> = OnceLock::new();
    *SYM.get_or_init(|| intern("length"))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ResultUsage {
    Needed,
    Discarded,
}

#[derive(Clone, Copy)]
pub(crate) struct ModuleEnv<'a> {
    pub constants: &'a [Value],
    pub helpers: &'a [HelperFn],
}

#[derive(Clone, Copy)]
pub(crate) struct FnCall<'a> {
    pub body: &'a [Stmt],
    pub param_slots: &'a [usize],
    pub args: &'a [Value],
    pub local_count: usize,
}

#[derive(Debug, Clone)]
pub(crate) enum ControlFlow {
    Normal,
    Return(Value),
    Break,
    Continue,
    Throw(Value),
    Unsupported(String),
    ProcessExit,
}

/// Outcome of executing an action, invariant, or init guard.
#[derive(Debug, Clone)]
pub struct ExecResult {
    pub return_value: Value,
    pub did_mutate: bool,
    pub exited: bool,
    pub thrown: Option<Value>,
    pub engine_error: Option<String>,
}

/// Evaluates a top-level constant initializer expression with no state variables.
pub fn eval_const_expr(expr: &Expr, constants: &[Value]) -> Result<Value, String> {
    let mut write_state = Vec::new();
    let mut ctx = EvalCtx {
        constants,
        helpers: &[],
        base_state: &[],
        write_state: &mut write_state,
        direct_params: &[],
        param_written_mask: 0,
        locals_dirty: false,
        did_mutate: false,
        call_depth: 0,
    };
    let mut locals = Vec::new();
    match ctx.eval_expr(expr, &mut locals) {
        Ok(val) => Ok(val),
        Err(ControlFlow::Throw(val)) => Err(format!("constant initializer threw {val}")),
        Err(ControlFlow::Unsupported(msg)) => {
            Err(format!("unsupported constant initializer: {msg}"))
        }
        Err(ControlFlow::ProcessExit) => {
            Err("constant initializer called process.exit()".to_owned())
        }
        Err(_) => Err("unexpected control flow in constant initializer".to_owned()),
    }
}

/// Executes a function body (action, invariant, or init guard) against `state`.
pub fn exec_function(
    body: &[Stmt],
    param_slots: &[usize],
    args: &[Value],
    local_count: usize,
    constants: &[Value],
    helpers: &[HelperFn],
    state: &mut [Value],
) -> ExecResult {
    let mut locals = Vec::with_capacity(local_count);
    let mut write_state = Vec::new();
    let res = exec_function_cow(
        FnCall { body, param_slots, args, local_count },
        ModuleEnv { constants, helpers },
        state,
        &mut write_state,
        &mut locals,
    );
    if res.did_mutate {
        for (dst, src) in state.iter_mut().zip(write_state) {
            *dst = src;
        }
    }
    res
}

pub(crate) fn exec_function_cow(
    call: FnCall<'_>,
    env: ModuleEnv<'_>,
    base_state: &[Value],
    write_state: &mut Vec<Value>,
    locals: &mut Vec<Value>,
) -> ExecResult {
    let can_direct_params = call.param_slots.len() <= 64
        && call.param_slots.iter().enumerate().all(|(idx, &slot)| slot == idx);
    let direct_params: &[Value] = if can_direct_params {
        let count = call.param_slots.len().min(call.args.len());
        &call.args[..count]
    } else {
        &[]
    };
    if locals.len() < call.local_count {
        locals.resize(call.local_count, undefined_value());
    } else {
        locals.truncate(call.local_count);
    }
    let mut locals_dirty = false;
    if !can_direct_params {
        for (index, &slot) in call.param_slots.iter().enumerate() {
            if let Some(arg) = call.args.get(index)
                && slot < locals.len()
            {
                locals[slot] = arg.clone();
                locals_dirty = true;
            }
        }
    }
    let mut ctx = EvalCtx {
        constants: env.constants,
        helpers: env.helpers,
        base_state,
        write_state,
        direct_params,
        param_written_mask: 0,
        locals_dirty,
        did_mutate: false,
        call_depth: 0,
    };
    let flow = ctx.exec_stmts(call.body, locals);
    if ctx.locals_dirty {
        locals.clear();
    }
    match flow {
        ControlFlow::Return(val) => ExecResult {
            return_value: val,
            did_mutate: ctx.did_mutate,
            exited: false,
            thrown: None,
            engine_error: None,
        },
        ControlFlow::ProcessExit => ExecResult {
            return_value: undefined_value(),
            did_mutate: ctx.did_mutate,
            exited: true,
            thrown: None,
            engine_error: None,
        },
        ControlFlow::Throw(val) => ExecResult {
            return_value: undefined_value(),
            did_mutate: ctx.did_mutate,
            exited: false,
            thrown: Some(val),
            engine_error: None,
        },
        ControlFlow::Unsupported(msg) => ExecResult {
            return_value: undefined_value(),
            did_mutate: ctx.did_mutate,
            exited: false,
            thrown: None,
            engine_error: Some(msg),
        },
        ControlFlow::Normal | ControlFlow::Break | ControlFlow::Continue => ExecResult {
            return_value: undefined_value(),
            did_mutate: ctx.did_mutate,
            exited: false,
            thrown: None,
            engine_error: None,
        },
    }
}

pub(crate) struct EvalCtx<'a> {
    constants: &'a [Value],
    helpers: &'a [HelperFn],
    base_state: &'a [Value],
    write_state: &'a mut Vec<Value>,
    direct_params: &'a [Value],
    param_written_mask: u64,
    locals_dirty: bool,
    did_mutate: bool,
    call_depth: usize,
}

impl EvalCtx<'_> {
    #[inline]
    fn state_slice(&self) -> &[Value] {
        if self.did_mutate { self.write_state } else { self.base_state }
    }

    #[inline]
    fn read_local_ref<'a>(&'a self, slot: usize, locals: &'a [Value]) -> Option<&'a Value> {
        if slot < self.direct_params.len() && (self.param_written_mask & (1u64 << slot)) == 0 {
            Some(&self.direct_params[slot])
        } else {
            locals.get(slot)
        }
    }

    #[inline]
    fn write_local(&mut self, slot: usize, value: Value, locals: &mut [Value]) {
        if slot < locals.len() {
            if slot < self.direct_params.len() {
                self.param_written_mask |= 1u64 << slot;
            }
            locals[slot] = value;
            self.locals_dirty = true;
        }
    }
    fn exec_stmts(&mut self, stmts: &[Stmt], locals: &mut Vec<Value>) -> ControlFlow {
        for stmt in stmts {
            let flow = self.exec_stmt(stmt, locals);
            if !matches!(flow, ControlFlow::Normal) {
                return flow;
            }
        }
        ControlFlow::Normal
    }

    fn exec_stmt(&mut self, stmt: &Stmt, locals: &mut Vec<Value>) -> ControlFlow {
        match stmt {
            Stmt::Empty => ControlFlow::Normal,
            Stmt::ProcessExit => ControlFlow::ProcessExit,
            Stmt::Break => ControlFlow::Break,
            Stmt::Continue => ControlFlow::Continue,
            Stmt::VarDecl { slot, init } => {
                let value = match init {
                    Some(expr) => match self.eval_expr(expr, locals) {
                        Ok(val) => val,
                        Err(flow) => return flow,
                    },
                    None => undefined_value(),
                };
                self.write_local(*slot, value, locals);
                ControlFlow::Normal
            }
            Stmt::Expr(expr) => match expr {
                Expr::Call { callee: Callee::Method { object, target, method }, args } => {
                    match self.eval_method_call(
                        object,
                        target.as_ref(),
                        *method,
                        args,
                        ResultUsage::Discarded,
                        locals,
                    ) {
                        Ok(_) => ControlFlow::Normal,
                        Err(flow) => flow,
                    }
                }
                _ => match self.eval_expr(expr, locals) {
                    Ok(_) => ControlFlow::Normal,
                    Err(flow) => flow,
                },
            },
            Stmt::Block(stmts) => self.exec_stmts(stmts, locals),
            Stmt::If { test, consequent, alternate } => {
                let cond = if let Some(val) = self.eval_expr_ref(test, locals) {
                    is_truthy(val)
                } else {
                    match self.eval_expr(test, locals) {
                        Ok(val) => is_truthy(&val),
                        Err(flow) => return flow,
                    }
                };
                if cond {
                    self.exec_stmt(consequent, locals)
                } else if let Some(alt) = alternate {
                    self.exec_stmt(alt, locals)
                } else {
                    ControlFlow::Normal
                }
            }
            Stmt::While { test, body } => self.exec_while(test, body, locals),
            Stmt::For { init, test, update, body } => {
                self.exec_for(init.as_deref(), test.as_ref(), update.as_ref(), body, locals)
            }
            Stmt::ForOf { slot, iterable, body } => self.exec_for_of(*slot, iterable, body, locals),
            Stmt::Switch { discriminant, cases } => self.exec_switch(discriminant, cases, locals),
            Stmt::Return(expr) => {
                let val = match expr {
                    Some(inner) => match self.eval_expr(inner, locals) {
                        Ok(v) => v,
                        Err(flow) => return flow,
                    },
                    None => undefined_value(),
                };
                ControlFlow::Return(val)
            }
            Stmt::Throw(expr) => match self.eval_expr(expr, locals) {
                Ok(val) => ControlFlow::Throw(val),
                Err(flow) => flow,
            },
            Stmt::Try { block, catch_slot, catch_block, finally_block } => self.exec_try(
                block,
                *catch_slot,
                catch_block.as_deref(),
                finally_block.as_deref(),
                locals,
            ),
        }
    }

    fn exec_while(&mut self, test: &Expr, body: &Stmt, locals: &mut Vec<Value>) -> ControlFlow {
        for _ in 0..MAX_LOOP_ITERATIONS {
            let cond = match self.eval_expr(test, locals) {
                Ok(val) => is_truthy(&val),
                Err(flow) => return flow,
            };
            if !cond {
                return ControlFlow::Normal;
            }
            match self.exec_stmt(body, locals) {
                ControlFlow::Normal | ControlFlow::Continue => {}
                ControlFlow::Break => return ControlFlow::Normal,
                other => return other,
            }
        }
        ControlFlow::Unsupported("loop iteration limit exceeded".to_owned())
    }

    fn exec_for(
        &mut self,
        init: Option<&Stmt>,
        test: Option<&Expr>,
        update: Option<&Expr>,
        body: &Stmt,
        locals: &mut Vec<Value>,
    ) -> ControlFlow {
        if let Some(init_stmt) = init {
            let flow = self.exec_stmt(init_stmt, locals);
            if !matches!(flow, ControlFlow::Normal) {
                return flow;
            }
        }
        for _ in 0..MAX_LOOP_ITERATIONS {
            if let Some(test_expr) = test {
                let cond = match self.eval_expr(test_expr, locals) {
                    Ok(val) => is_truthy(&val),
                    Err(flow) => return flow,
                };
                if !cond {
                    return ControlFlow::Normal;
                }
            }
            match self.exec_stmt(body, locals) {
                ControlFlow::Normal | ControlFlow::Continue => {}
                ControlFlow::Break => return ControlFlow::Normal,
                other => return other,
            }
            if let Some(update_expr) = update
                && let Err(flow) = self.eval_expr(update_expr, locals)
            {
                return flow;
            }
        }
        ControlFlow::Unsupported("loop iteration limit exceeded".to_owned())
    }

    fn exec_for_of(
        &mut self,
        slot: usize,
        iterable: &Expr,
        body: &Stmt,
        locals: &mut Vec<Value>,
    ) -> ControlFlow {
        let iter_val = match self.eval_expr(iterable, locals) {
            Ok(val) => val,
            Err(flow) => return flow,
        };
        let items = match extract_iterable(&iter_val) {
            Ok(items) => items,
            Err(flow) => return flow,
        };
        for item in items {
            self.write_local(slot, item, locals);
            match self.exec_stmt(body, locals) {
                ControlFlow::Normal | ControlFlow::Continue => {}
                ControlFlow::Break => return ControlFlow::Normal,
                other => return other,
            }
        }
        ControlFlow::Normal
    }

    fn exec_switch(
        &mut self,
        discriminant: &Expr,
        cases: &[SwitchCase],
        locals: &mut Vec<Value>,
    ) -> ControlFlow {
        let disc_val = match self.eval_expr(discriminant, locals) {
            Ok(val) => val,
            Err(flow) => return flow,
        };
        let mut matched_idx = None;
        let mut default_idx = None;
        for (index, case) in cases.iter().enumerate() {
            if let Some(test_expr) = &case.test {
                let test_val = match self.eval_expr(test_expr, locals) {
                    Ok(val) => val,
                    Err(flow) => return flow,
                };
                if values_strict_eq(&disc_val, &test_val) {
                    matched_idx = Some(index);
                    break;
                }
            } else if default_idx.is_none() {
                default_idx = Some(index);
            }
        }
        let Some(start) = matched_idx.or(default_idx) else {
            return ControlFlow::Normal;
        };
        for case in &cases[start..] {
            match self.exec_stmts(&case.consequent, locals) {
                ControlFlow::Normal => {}
                ControlFlow::Break => return ControlFlow::Normal,
                other => return other,
            }
        }
        ControlFlow::Normal
    }

    fn exec_try(
        &mut self,
        block: &[Stmt],
        catch_slot: Option<usize>,
        catch_block: Option<&[Stmt]>,
        finally_block: Option<&[Stmt]>,
        locals: &mut Vec<Value>,
    ) -> ControlFlow {
        let mut outcome = self.exec_stmts(block, locals);
        if matches!(outcome, ControlFlow::Unsupported(_)) {
            return outcome;
        }
        if let ControlFlow::Throw(err_val) = &outcome
            && let Some(handler) = catch_block
        {
            if let Some(slot) = catch_slot {
                self.write_local(slot, err_val.clone(), locals);
            }
            outcome = self.exec_stmts(handler, locals);
        }
        if matches!(outcome, ControlFlow::Unsupported(_)) {
            return outcome;
        }
        if let Some(finally_stmts) = finally_block {
            let fin_outcome = self.exec_stmts(finally_stmts, locals);
            if !matches!(fin_outcome, ControlFlow::Normal) {
                return fin_outcome;
            }
        }
        outcome
    }

    #[inline]
    pub(crate) fn eval_expr_ref<'a>(
        &'a self,
        expr: &'a Expr,
        locals: &'a [Value],
    ) -> Option<&'a Value> {
        match expr {
            Expr::Literal(val) => Some(val),
            Expr::StateVar(slot) => Some(&self.state_slice()[*slot]),
            Expr::LocalVar(slot) => self.read_local_ref(*slot, locals),
            Expr::ConstRef(index) => Some(&self.constants[*index]),
            _ => None,
        }
    }

    pub(crate) fn eval_expr(
        &mut self,
        expr: &Expr,
        locals: &mut Vec<Value>,
    ) -> Result<Value, ControlFlow> {
        match expr {
            Expr::Literal(val) => Ok(val.clone()),
            Expr::StateVar(slot) => Ok(self.state_slice()[*slot].clone()),
            Expr::LocalVar(slot) => {
                Ok(self.read_local_ref(*slot, locals).cloned().unwrap_or_else(undefined_value))
            }
            Expr::ConstRef(index) => Ok(self.constants[*index].clone()),
            Expr::Template { quasis, exprs } => self.eval_template(quasis, exprs, locals),
            Expr::Unary { op, arg } => {
                if let Some(val) = self.eval_expr_ref(arg, locals) {
                    return eval_unary(*op, val);
                }
                let val = self.eval_expr(arg, locals)?;
                eval_unary(*op, &val)
            }
            Expr::Binary { op, left, right } => {
                if let Some(lhs) = self.eval_expr_ref(left, locals)
                    && let Some(rhs) = self.eval_expr_ref(right, locals)
                {
                    return eval_binary(*op, lhs, rhs);
                }
                let lhs = self.eval_expr(left, locals)?;
                if let Some(rhs) = self.eval_expr_ref(right, locals) {
                    return eval_binary(*op, &lhs, rhs);
                }
                let rhs = self.eval_expr(right, locals)?;
                eval_binary(*op, &lhs, &rhs)
            }
            Expr::Logical { op, left, right } => self.eval_logical(*op, left, right, locals),
            Expr::Conditional { test, consequent, alternate } => {
                let cond = if let Some(val) = self.eval_expr_ref(test, locals) {
                    is_truthy(val)
                } else {
                    is_truthy(&self.eval_expr(test, locals)?)
                };
                if cond {
                    self.eval_expr(consequent, locals)
                } else {
                    self.eval_expr(alternate, locals)
                }
            }
            Expr::Array(items) => self.eval_array_literal(items, locals),
            Expr::Object(props) => self.eval_object_literal(props, locals),
            Expr::Member { object, property } => {
                if let Some(obj) = self.eval_expr_ref(object, locals) {
                    return Ok(eval_member(obj, *property));
                }
                let obj = self.eval_expr(object, locals)?;
                Ok(eval_member(&obj, *property))
            }
            Expr::Index { object, index } => {
                if let Some(obj) = self.eval_expr_ref(object, locals)
                    && let Some(idx) = self.eval_expr_ref(index, locals)
                {
                    return Ok(eval_index(obj, idx));
                }
                let obj = self.eval_expr(object, locals)?;
                if let Some(idx) = self.eval_expr_ref(index, locals) {
                    return Ok(eval_index(&obj, idx));
                }
                let idx = self.eval_expr(index, locals)?;
                Ok(eval_index(&obj, &idx))
            }
            Expr::Assign { target, op, value } => self.eval_assign(target, *op, value, locals),
            Expr::Update { target, op, prefix } => self.eval_update(target, *op, *prefix, locals),
            Expr::Call { callee, args } => self.eval_call(callee, args, locals),
            Expr::NewCollection { kind, args } => self.eval_new_collection(*kind, args, locals),
            Expr::Arrow(_) => {
                Err(ControlFlow::Unsupported("unsupported first-class function value".to_owned()))
            }
        }
    }

    fn eval_template(
        &mut self,
        quasis: &[String],
        exprs: &[Expr],
        locals: &mut Vec<Value>,
    ) -> Result<Value, ControlFlow> {
        let mut out = String::new();
        for (index, quasi) in quasis.iter().enumerate() {
            out.push_str(quasi);
            if let Some(inner) = exprs.get(index) {
                let val = self.eval_expr(inner, locals)?;
                out.push_str(&value_to_js_string(&val));
            }
        }
        Ok(Value::str(&out))
    }

    fn eval_logical(
        &mut self,
        op: LogicalOp,
        left: &Expr,
        right: &Expr,
        locals: &mut Vec<Value>,
    ) -> Result<Value, ControlFlow> {
        let lhs = self.eval_expr(left, locals)?;
        match op {
            LogicalOp::And => {
                if is_truthy(&lhs) {
                    self.eval_expr(right, locals)
                } else {
                    Ok(lhs)
                }
            }
            LogicalOp::Or => {
                if is_truthy(&lhs) {
                    Ok(lhs)
                } else {
                    self.eval_expr(right, locals)
                }
            }
            LogicalOp::NullishCoalesce => {
                if is_nullish(&lhs) {
                    self.eval_expr(right, locals)
                } else {
                    Ok(lhs)
                }
            }
        }
    }

    fn eval_array_literal(
        &mut self,
        items: &[ArrayItem],
        locals: &mut Vec<Value>,
    ) -> Result<Value, ControlFlow> {
        let mut elems = Vec::with_capacity(items.len());
        for item in items {
            match item {
                ArrayItem::Expr(inner) => elems.push(self.eval_expr(inner, locals)?),
                ArrayItem::Spread(inner) => {
                    let val = self.eval_expr(inner, locals)?;
                    elems.extend(extract_iterable(&val)?);
                }
            }
        }
        Ok(Value::Tuple(Arc::from(elems)))
    }

    fn eval_object_literal(
        &mut self,
        props: &[ObjectProp],
        locals: &mut Vec<Value>,
    ) -> Result<Value, ControlFlow> {
        let mut fields: Vec<(Symbol, Value)> = Vec::with_capacity(props.len());
        for prop in props {
            match prop {
                ObjectProp::KeyValue(key, val_expr) => {
                    let val = self.eval_expr(val_expr, locals)?;
                    if let Some(existing) = fields.iter_mut().find(|(k, _)| k == key) {
                        existing.1 = val;
                    } else {
                        fields.push((*key, val));
                    }
                }
                ObjectProp::Spread(spread_expr) => {
                    let val = self.eval_expr(spread_expr, locals)?;
                    if let Value::Record(spread_fields) = val {
                        for (k, v) in spread_fields.iter() {
                            if let Some(existing) = fields.iter_mut().find(|(ek, _)| ek == k) {
                                existing.1 = v.clone();
                            } else {
                                fields.push((*k, v.clone()));
                            }
                        }
                    }
                }
            }
        }
        Ok(Value::record(fields))
    }

    #[inline]
    pub(crate) fn read_var_ref<'a>(
        &'a self,
        var: VarRef,
        locals: &'a [Value],
    ) -> Option<&'a Value> {
        match var {
            VarRef::State(slot) => Some(&self.state_slice()[slot]),
            VarRef::Local(slot) => self.read_local_ref(slot, locals),
        }
    }

    fn read_var(&self, var: VarRef, locals: &[Value]) -> Value {
        match var {
            VarRef::State(slot) => self.state_slice()[slot].clone(),
            VarRef::Local(slot) => {
                self.read_local_ref(slot, locals).cloned().unwrap_or_else(undefined_value)
            }
        }
    }

    pub(crate) fn write_var(&mut self, var: VarRef, value: Value, locals: &mut [Value]) {
        match var {
            VarRef::State(slot) => {
                if self.did_mutate {
                    self.write_state[slot] = value;
                } else {
                    self.write_state.clear();
                    self.write_state.extend_from_slice(&self.base_state[..slot]);
                    self.write_state.push(value);
                    self.write_state.extend_from_slice(&self.base_state[slot + 1..]);
                    self.did_mutate = true;
                }
            }
            VarRef::Local(slot) => {
                self.write_local(slot, value, locals);
            }
        }
    }

    fn resolve_target(
        &mut self,
        target: &AssignTarget,
        locals: &mut Vec<Value>,
    ) -> Result<ResolvedTarget, ControlFlow> {
        match target {
            AssignTarget::Var(var) => Ok(ResolvedTarget::Var(*var)),
            AssignTarget::Member { base, path } => {
                let mut steps = Vec::with_capacity(path.len());
                for step in path {
                    match step {
                        PathStep::Property(sym) => steps.push(ResolvedStep::Property(*sym)),
                        PathStep::Index(idx_expr) => {
                            let idx_val = self.eval_expr(idx_expr, locals)?;
                            steps.push(ResolvedStep::Index(idx_val));
                        }
                    }
                }
                Ok(ResolvedTarget::Member { base: *base, steps })
            }
        }
    }

    fn read_resolved_target(&self, target: &ResolvedTarget, locals: &[Value]) -> Value {
        match target {
            ResolvedTarget::Var(var) => self.read_var(*var, locals),
            ResolvedTarget::Member { base, steps } => {
                let mut current = self.read_var(*base, locals);
                for step in steps {
                    current = match step {
                        ResolvedStep::Property(sym) => eval_member(&current, *sym),
                        ResolvedStep::Index(idx) => eval_index(&current, idx),
                    };
                }
                current
            }
        }
    }

    fn write_resolved_target(
        &mut self,
        target: &ResolvedTarget,
        value: Value,
        locals: &mut [Value],
    ) -> Result<(), ControlFlow> {
        match target {
            ResolvedTarget::Var(var) => {
                self.write_var(*var, value, locals);
                Ok(())
            }
            ResolvedTarget::Member { base, steps } => {
                let root = self.read_var(*base, locals);
                let updated_root = update_nested(&root, steps, value)?;
                self.write_var(*base, updated_root, locals);
                Ok(())
            }
        }
    }

    fn eval_assign(
        &mut self,
        target: &AssignTarget,
        op: AssignOp,
        rhs_expr: &Expr,
        locals: &mut Vec<Value>,
    ) -> Result<Value, ControlFlow> {
        let resolved = self.resolve_target(target, locals)?;
        let next_val = if op == AssignOp::Assign {
            self.eval_expr(rhs_expr, locals)?
        } else {
            let old_val = self.read_resolved_target(&resolved, locals);
            let rhs = self.eval_expr(rhs_expr, locals)?;
            apply_compound_assign(op, &old_val, &rhs)?
        };
        self.write_resolved_target(&resolved, next_val.clone(), locals)?;
        Ok(next_val)
    }

    fn eval_update(
        &mut self,
        target: &AssignTarget,
        op: UpdateOp,
        prefix: bool,
        locals: &mut Vec<Value>,
    ) -> Result<Value, ControlFlow> {
        let delta = match op {
            UpdateOp::Inc => 1i64,
            UpdateOp::Dec => -1i64,
        };
        let resolved = self.resolve_target(target, locals)?;
        let old_val = self.read_resolved_target(&resolved, locals);
        let old_num = value_to_int(&old_val)?;
        let new_val = Value::Int(old_num.wrapping_add(delta));
        self.write_resolved_target(&resolved, new_val.clone(), locals)?;
        Ok(if prefix { new_val } else { Value::Int(old_num) })
    }

    fn eval_new_collection(
        &mut self,
        kind: CollectionKind,
        args: &[Expr],
        locals: &mut Vec<Value>,
    ) -> Result<Value, ControlFlow> {
        match kind {
            CollectionKind::Map => {
                if let Some(first) = args.first() {
                    let init_val = self.eval_expr(first, locals)?;
                    if is_nullish(&init_val) {
                        return Ok(lmap_new());
                    }
                    let items = extract_iterable(&init_val)?;
                    let mut entries = Vec::with_capacity(items.len());
                    for item in items {
                        if let Value::Tuple(pair) = item
                            && pair.len() == 2
                        {
                            entries.push((pair[0].clone(), pair[1].clone()));
                        } else {
                            return Err(ControlFlow::Throw(Value::str(
                                "TypeError: Iterator value is not an entry object",
                            )));
                        }
                    }
                    Ok(Value::map(entries))
                } else {
                    Ok(lmap_new())
                }
            }
            CollectionKind::Set => {
                if let Some(first) = args.first() {
                    let init_val = self.eval_expr(first, locals)?;
                    if is_nullish(&init_val) {
                        return Ok(lset_new());
                    }
                    let items = extract_iterable(&init_val)?;
                    Ok(Value::ordered_set(items))
                } else {
                    Ok(lset_new())
                }
            }
        }
    }

    fn eval_call(
        &mut self,
        callee: &Callee,
        args: &[Expr],
        locals: &mut Vec<Value>,
    ) -> Result<Value, ControlFlow> {
        match callee {
            Callee::ProcessExit => Err(ControlFlow::ProcessExit),
            Callee::Helper(helper_idx) => {
                if self.call_depth >= MAX_CALL_DEPTH {
                    return Err(ControlFlow::Unsupported("maximum call depth exceeded".to_owned()));
                }
                if let Some(reason) = &self.helpers[*helper_idx].unsupported {
                    return Err(ControlFlow::Unsupported(reason.clone()));
                }
                let mut eval_args = Vec::with_capacity(args.len());
                for arg in args {
                    eval_args.push(self.eval_expr(arg, locals)?);
                }
                let helper = &self.helpers[*helper_idx];
                let mut callee_locals = vec![undefined_value(); helper.local_count];
                for (index, &slot) in helper.param_slots.iter().enumerate() {
                    if let Some(arg) = eval_args.get(index)
                        && slot < callee_locals.len()
                    {
                        callee_locals[slot] = arg.clone();
                    }
                }
                let saved_params = self.direct_params;
                let saved_mask = self.param_written_mask;
                let saved_dirty = self.locals_dirty;
                self.direct_params = &[];
                self.param_written_mask = 0;
                self.locals_dirty = false;
                self.call_depth += 1;
                let flow = self.exec_stmts(&helper.body, &mut callee_locals);
                self.call_depth -= 1;
                self.direct_params = saved_params;
                self.param_written_mask = saved_mask;
                self.locals_dirty = saved_dirty;
                match flow {
                    ControlFlow::Normal => Ok(undefined_value()),
                    ControlFlow::Return(val) => Ok(val),
                    other => Err(other),
                }
            }
            Callee::MathMethod(method) => {
                let name = method.as_str();
                if matches!(name, "floor" | "trunc" | "ceil")
                    && args.len() == 1
                    && let Expr::Binary { op: BinaryOp::Div, left, right } = &args[0]
                {
                    let lhs = self.eval_expr(left, locals)?;
                    let rhs = self.eval_expr(right, locals)?;
                    return eval_rounded_div(name, &lhs, &rhs);
                }
                let mut eval_args = Vec::with_capacity(args.len());
                for arg in args {
                    eval_args.push(self.eval_expr(arg, locals)?);
                }
                eval_math_method(*method, &eval_args)
            }
            Callee::ArrayFrom => self.eval_array_from(args, locals),
            Callee::ObjectKeys => {
                let Some(first) = args.first() else {
                    return Ok(Value::Tuple(Arc::from([])));
                };
                let val = self.eval_expr(first, locals)?;
                match val {
                    Value::Record(fields) => {
                        if fields.len() >= 2 {
                            return Err(ControlFlow::Unsupported(
                                "Object.keys on multi-field object (insertion order not tracked)"
                                    .to_owned(),
                            ));
                        }
                        let keys: Vec<Value> = fields.iter().map(|(k, _)| Value::Str(*k)).collect();
                        Ok(Value::Tuple(Arc::from(keys)))
                    }
                    Value::Tuple(elems) => {
                        let keys: Vec<Value> =
                            (0..elems.len()).map(|idx| Value::str(&idx.to_string())).collect();
                        Ok(Value::Tuple(Arc::from(keys)))
                    }
                    _ => Ok(Value::Tuple(Arc::from([]))),
                }
            }
            Callee::IteratorNext { object, kind } => self.eval_iterator_next(object, *kind, locals),
            Callee::Method { object, target, method } => self.eval_method_call(
                object,
                target.as_ref(),
                *method,
                args,
                ResultUsage::Needed,
                locals,
            ),
        }
    }

    fn eval_iterator_next(
        &mut self,
        object: &Expr,
        kind: IterKind,
        locals: &mut Vec<Value>,
    ) -> Result<Value, ControlFlow> {
        if let Some(obj) = self.eval_expr_ref(object, locals) {
            return eval_iterator_next_value(obj, kind);
        }
        let obj = self.eval_expr(object, locals)?;
        eval_iterator_next_value(&obj, kind)
    }

    fn eval_array_from(
        &mut self,
        args: &[Expr],
        locals: &mut Vec<Value>,
    ) -> Result<Value, ControlFlow> {
        let Some(source_expr) = args.first() else {
            return Ok(Value::Tuple(Arc::from([])));
        };
        let source_val = self.eval_expr(source_expr, locals)?;
        let items: Vec<Value> = match &source_val {
            Value::Record(_) => {
                let len_val = eval_member(&source_val, length_sym());
                let len = usize::try_from(value_to_int(&len_val).unwrap_or(0).max(0)).unwrap_or(0);
                vec![undefined_value(); len]
            }
            _ => extract_iterable(&source_val)?,
        };
        match args.get(1) {
            Some(Expr::Arrow(arrow)) => {
                let mut mapped = Vec::with_capacity(items.len());
                for (index, item) in items.into_iter().enumerate() {
                    let idx_val = Value::Int(i64::try_from(index).unwrap_or(i64::MAX));
                    mapped.push(self.eval_arrow(arrow, &[item, idx_val], locals)?);
                }
                Ok(Value::Tuple(Arc::from(mapped)))
            }
            Some(_) => Err(ControlFlow::Unsupported(
                "unsupported non-inline callback in Array.from".to_owned(),
            )),
            None => Ok(Value::Tuple(Arc::from(items))),
        }
    }

    pub(crate) fn eval_arrow(
        &mut self,
        arrow: &ArrowFn,
        args: &[Value],
        locals: &mut Vec<Value>,
    ) -> Result<Value, ControlFlow> {
        let outer_len = locals.len();
        let needed = arrow.local_count.max(outer_len);
        if needed > outer_len {
            locals.resize(needed, undefined_value());
        }
        for (index, &slot) in arrow.param_slots.iter().enumerate() {
            if let Some(arg) = args.get(index) {
                self.write_local(slot, arg.clone(), locals);
            }
        }
        let result = match &arrow.body {
            ArrowBody::Expr(expr) => self.eval_expr(expr, locals),
            ArrowBody::Block(stmts) => match self.exec_stmts(stmts, locals) {
                ControlFlow::Normal => Ok(undefined_value()),
                ControlFlow::Return(val) => Ok(val),
                other => Err(other),
            },
        };
        locals.truncate(outer_len);
        result
    }

    pub(crate) fn read_method_target(
        &self,
        target: &AssignTarget,
        resolved_steps: Option<&[ResolvedStep]>,
        locals: &[Value],
    ) -> Value {
        match target {
            AssignTarget::Var(var) => self.read_var(*var, locals),
            AssignTarget::Member { base, .. } => {
                let mut current = self.read_var(*base, locals);
                for step in resolved_steps.unwrap_or(&[]) {
                    current = match step {
                        ResolvedStep::Property(sym) => eval_member(&current, *sym),
                        ResolvedStep::Index(idx) => eval_index(&current, idx),
                    };
                }
                current
            }
        }
    }

    pub(crate) fn write_method_target(
        &mut self,
        target: Option<&AssignTarget>,
        resolved_steps: Option<&[ResolvedStep]>,
        next: Value,
        locals: &mut [Value],
    ) -> Result<(), ControlFlow> {
        let Some(target) = target else {
            return Err(ControlFlow::Unsupported(
                "cannot write back mutating method to unresolvable receiver".to_owned(),
            ));
        };
        match target {
            AssignTarget::Var(var) => {
                self.write_var(*var, next, locals);
                Ok(())
            }
            AssignTarget::Member { base, .. } => {
                let steps = resolved_steps.unwrap_or(&[]);
                let root = self.read_var(*base, locals);
                let updated_root = update_nested(&root, steps, next)?;
                self.write_var(*base, updated_root, locals);
                Ok(())
            }
        }
    }
}

enum ResolvedTarget {
    Var(VarRef),
    Member { base: VarRef, steps: Vec<ResolvedStep> },
}

pub(crate) enum ResolvedStep {
    Property(Symbol),
    Index(Value),
}

#[inline]
fn eval_iterator_next_value(obj: &Value, kind: IterKind) -> Result<Value, ControlFlow> {
    let first = match (obj, kind) {
        (Value::Map(_), IterKind::Keys) => lmap_keys_first(obj).cloned(),
        (Value::Map(entries), IterKind::Values) => entries.first().map(|(_, val)| val.clone()),
        (Value::OrderedSet(elems) | Value::Set(elems), IterKind::Keys | IterKind::Values)
        | (Value::Tuple(elems), IterKind::Values) => elems.first().cloned(),
        (Value::Tuple(elems), IterKind::Keys) => (!elems.is_empty()).then_some(Value::Int(0)),
        _ => {
            return Err(ControlFlow::Unsupported(
                "iterator next on unsupported receiver".to_owned(),
            ));
        }
    };
    let (done, val) = match first {
        Some(v) => (false, v),
        None => (true, undefined_value()),
    };
    Ok(Value::Record(Arc::from([(done_sym(), Value::Bool(done)), (value_sym(), val)])))
}

#[inline]
pub fn is_truthy(value: &Value) -> bool {
    match value {
        Value::Bool(flag) => *flag,
        Value::Int(num) => *num != 0,
        Value::Str(sym) => sym.with_str(|text| !text.is_empty()),
        Value::ModelValue(_) => !is_nullish(value),
        _ => true,
    }
}
