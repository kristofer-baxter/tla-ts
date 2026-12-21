use std::sync::Arc;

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
    let mut state = Vec::new();
    let mut ctx =
        EvalCtx { constants, helpers: &[], state: &mut state, did_mutate: false, call_depth: 0 };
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
    let mut locals = vec![undefined_value(); local_count];
    for (index, &slot) in param_slots.iter().enumerate() {
        if let Some(arg) = args.get(index)
            && slot < locals.len()
        {
            locals[slot] = arg.clone();
        }
    }
    let mut ctx = EvalCtx { constants, helpers, state, did_mutate: false, call_depth: 0 };
    match ctx.exec_stmts(body, &mut locals) {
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
    state: &'a mut [Value],
    did_mutate: bool,
    call_depth: usize,
}

impl EvalCtx<'_> {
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
                if *slot < locals.len() {
                    locals[*slot] = value;
                }
                ControlFlow::Normal
            }
            Stmt::Expr(expr) => match self.eval_expr(expr, locals) {
                Ok(_) => ControlFlow::Normal,
                Err(flow) => flow,
            },
            Stmt::Block(stmts) => self.exec_stmts(stmts, locals),
            Stmt::If { test, consequent, alternate } => {
                let cond = match self.eval_expr(test, locals) {
                    Ok(val) => is_truthy(&val),
                    Err(flow) => return flow,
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
            if slot < locals.len() {
                locals[slot] = item;
            }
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
            if let Some(slot) = catch_slot
                && slot < locals.len()
            {
                locals[slot] = err_val.clone();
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

    pub(crate) fn eval_expr(
        &mut self,
        expr: &Expr,
        locals: &mut Vec<Value>,
    ) -> Result<Value, ControlFlow> {
        match expr {
            Expr::Literal(val) => Ok(val.clone()),
            Expr::StateVar(slot) => Ok(self.state[*slot].clone()),
            Expr::LocalVar(slot) => Ok(locals.get(*slot).cloned().unwrap_or_else(undefined_value)),
            Expr::ConstRef(index) => Ok(self.constants[*index].clone()),
            Expr::Template { quasis, exprs } => self.eval_template(quasis, exprs, locals),
            Expr::Unary { op, arg } => {
                let val = self.eval_expr(arg, locals)?;
                eval_unary(*op, &val)
            }
            Expr::Binary { op, left, right } => {
                let lhs = self.eval_expr(left, locals)?;
                let rhs = self.eval_expr(right, locals)?;
                eval_binary(*op, &lhs, &rhs)
            }
            Expr::Logical { op, left, right } => self.eval_logical(*op, left, right, locals),
            Expr::Conditional { test, consequent, alternate } => {
                let cond = self.eval_expr(test, locals)?;
                if is_truthy(&cond) {
                    self.eval_expr(consequent, locals)
                } else {
                    self.eval_expr(alternate, locals)
                }
            }
            Expr::Array(items) => self.eval_array_literal(items, locals),
            Expr::Object(props) => self.eval_object_literal(props, locals),
            Expr::Member { object, property } => {
                let obj = self.eval_expr(object, locals)?;
                Ok(eval_member(&obj, *property))
            }
            Expr::Index { object, index } => {
                let obj = self.eval_expr(object, locals)?;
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

    fn read_var(&self, var: VarRef, locals: &[Value]) -> Value {
        match var {
            VarRef::State(slot) => self.state[slot].clone(),
            VarRef::Local(slot) => locals.get(slot).cloned().unwrap_or_else(undefined_value),
        }
    }

    fn write_var(&mut self, var: VarRef, value: Value, locals: &mut [Value]) {
        match var {
            VarRef::State(slot) => {
                self.state[slot] = value;
                self.did_mutate = true;
            }
            VarRef::Local(slot) => {
                if slot < locals.len() {
                    locals[slot] = value;
                }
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
                self.call_depth += 1;
                let flow = self.exec_stmts(&helper.body, &mut callee_locals);
                self.call_depth -= 1;
                match flow {
                    ControlFlow::Normal => Ok(undefined_value()),
                    ControlFlow::Return(val) => Ok(val),
                    other => Err(other),
                }
            }
            Callee::MathMethod(method) => {
                let name = method.resolve();
                if matches!(name.as_ref(), "floor" | "trunc" | "ceil")
                    && args.len() == 1
                    && let Expr::Binary { op: BinaryOp::Div, left, right } = &args[0]
                {
                    let lhs = self.eval_expr(left, locals)?;
                    let rhs = self.eval_expr(right, locals)?;
                    return eval_rounded_div(name.as_ref(), &lhs, &rhs);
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
            Callee::Method { object, target, method } => {
                self.eval_method_call(object, target.as_ref(), *method, args, locals)
            }
        }
    }

    fn eval_iterator_next(
        &mut self,
        object: &Expr,
        kind: IterKind,
        locals: &mut Vec<Value>,
    ) -> Result<Value, ControlFlow> {
        let obj = self.eval_expr(object, locals)?;
        let first = match (&obj, kind) {
            (Value::Map(_), IterKind::Keys) => lmap_keys_first(&obj).cloned(),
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
        Ok(Value::record(vec![(intern("done"), Value::Bool(done)), (intern("value"), val)]))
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
                let len_val = eval_member(&source_val, intern("length"));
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
            if let Some(arg) = args.get(index)
                && slot < locals.len()
            {
                locals[slot] = arg.clone();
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
pub fn is_truthy(value: &Value) -> bool {
    match value {
        Value::Bool(flag) => *flag,
        Value::Int(num) => *num != 0,
        Value::Str(sym) => sym.with_str(|text| !text.is_empty()),
        Value::ModelValue(_) => !is_nullish(value),
        _ => true,
    }
}
