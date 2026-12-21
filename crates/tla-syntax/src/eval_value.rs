use std::sync::Arc;

use tla_core::{Symbol, Value};

use crate::ast::{BinaryOp, Quantifier, UnaryOp};
use crate::error::TlaSyntaxError;
use crate::eval::{
    ActionEnv, BuiltinOp, BuiltinSetKind, CompiledBound, CompiledExpr, EvalCtx, TlaSpecModel,
    ValueRef,
};
use crate::eval_helpers::{
    apply_function, apply_function_ref, build_func_set, build_record_set, make_function, make_set,
    map_find_index, resolve_op, set_contains, set_contains_record_fields_opt, set_difference,
    set_insert_one, set_intersection, set_union, tla_values_equal,
};

impl TlaSpecModel {
    pub(crate) fn eval_value(
        &self,
        expr: &CompiledExpr,
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<Value, TlaSyntaxError> {
        match expr {
            CompiledExpr::Literal(val) => Ok(val.clone()),
            CompiledExpr::Var(idx) => self.eval_var_value(*idx, ctx),
            CompiledExpr::PrimedVar(idx) => ctx
                .next
                .get(*idx)
                .and_then(Clone::clone)
                .ok_or_else(|| TlaSyntaxError::eval("primed variable read before assignment")),
            CompiledExpr::Local(idx) => Ok(locals[ctx.frame_base + *idx].clone()),
            CompiledExpr::At => ctx
                .except_old
                .cloned()
                .ok_or_else(|| TlaSyntaxError::eval("'@' used outside EXCEPT")),
            CompiledExpr::BuiltinSet(kind) => {
                Err(TlaSyntaxError::eval(format!("cannot enumerate infinite builtin set {kind:?}")))
            }
            CompiledExpr::BuiltinCall { op, args } => self.eval_builtin(*op, args, ctx, locals),
            CompiledExpr::OpCall { op_id, args } => {
                self.eval_op_call_value(*op_id, args, ctx, locals)
            }
            CompiledExpr::Unary { op, expr: inner } => self.eval_unary(*op, inner, ctx, locals),
            CompiledExpr::Binary { op, left, right } => {
                self.eval_binary(*op, left, right, ctx, locals)
            }
            CompiledExpr::AndList(items) => {
                for item in items {
                    if !self.eval_bool(item, ctx, locals)? {
                        return Ok(Value::Bool(false));
                    }
                }
                Ok(Value::Bool(true))
            }
            CompiledExpr::OrList(items) => {
                for item in items {
                    if self.eval_bool(item, ctx, locals)? {
                        return Ok(Value::Bool(true));
                    }
                }
                Ok(Value::Bool(false))
            }
            CompiledExpr::Unchanged(vars) => Self::eval_unchanged_value(vars, ctx),
            CompiledExpr::FuncApply { func, args } => self.eval_func_apply(func, args, ctx, locals),
            CompiledExpr::FieldAccess { record, field } => {
                self.eval_field_access(record, *field, ctx, locals)
            }
            CompiledExpr::Tuple(items) => self.eval_tuple_value(items, ctx, locals),
            CompiledExpr::SetEnum(items) => self.eval_set_enum(items, ctx, locals),
            CompiledExpr::SetFilter { domain, predicate } => {
                self.eval_set_filter(domain, predicate, ctx, locals)
            }
            CompiledExpr::SetMap { body, bounds } => self.eval_set_map(body, bounds, ctx, locals),
            CompiledExpr::Quantifier { kind, bounds, body } => {
                Ok(Value::Bool(self.eval_quantifier_bool(*kind, bounds, body, ctx, locals)?))
            }
            CompiledExpr::Choose { domain, body } => self.eval_choose(domain, body, ctx, locals),
            CompiledExpr::FuncDef { bounds, body } => self.eval_func_def(bounds, body, ctx, locals),
            CompiledExpr::FuncSet { domain, codomain } => {
                let dom = self.eval_set_elements(domain, ctx, locals)?;
                let cod = self.eval_set_elements(codomain, ctx, locals)?;
                let mut funcs = Vec::new();
                build_func_set(&dom, &cod, &mut funcs);
                Ok(make_set(funcs))
            }
            CompiledExpr::RecordLiteral(fields) => self.eval_record_literal(fields, ctx, locals),
            CompiledExpr::RecordSet(fields) => self.eval_record_set(fields, ctx, locals),
            CompiledExpr::Except { base, updates } => {
                let mut value = self.eval_value(base, ctx, locals)?;
                for update in updates {
                    value =
                        self.apply_except_update(&value, &update.path, &update.value, ctx, locals)?;
                }
                Ok(value)
            }
            CompiledExpr::If { cond, then_branch, else_branch } => {
                if self.eval_bool(cond, ctx, locals)? {
                    self.eval_value(then_branch, ctx, locals)
                } else {
                    self.eval_value(else_branch, ctx, locals)
                }
            }
            CompiledExpr::Let { defs, body } => {
                let mut merged_lets = ctx.let_ops.to_vec();
                merged_lets.extend(defs.iter().cloned());
                self.eval_value(body, ctx.with_let_ops(&merged_lets), locals)
            }
            CompiledExpr::Case { arms, other } => {
                self.eval_case_value(arms, other.as_deref(), ctx, locals)
            }
        }
    }

    fn eval_case_value(
        &self,
        arms: &[crate::eval::CompiledCaseArm],
        other: Option<&CompiledExpr>,
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<Value, TlaSyntaxError> {
        for arm in arms {
            if self.eval_bool(&arm.guard, ctx, locals)? {
                return self.eval_value(&arm.body, ctx, locals);
            }
        }
        if let Some(default_expr) = other {
            self.eval_value(default_expr, ctx, locals)
        } else {
            Err(TlaSyntaxError::eval("no CASE arm matched and no OTHER branch"))
        }
    }

    fn eval_var_value(&self, idx: usize, ctx: EvalCtx<'_>) -> Result<Value, TlaSyntaxError> {
        if ctx.is_init {
            ctx.next.get(idx).and_then(Clone::clone).ok_or_else(|| {
                TlaSyntaxError::eval(format!(
                    "variable '{}' read before assignment in Init",
                    self.var_names[idx]
                ))
            })
        } else {
            ctx.current.get(idx).cloned().ok_or_else(|| {
                TlaSyntaxError::eval(format!(
                    "variable '{}' cannot be read in a constant expression",
                    self.var_names[idx]
                ))
            })
        }
    }

    fn eval_op_call_value(
        &self,
        op_id: usize,
        args: &[CompiledExpr],
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<Value, TlaSyntaxError> {
        let op = resolve_op(&self.ops, ctx.let_ops, op_id);
        if args.is_empty() && op.is_const && op_id < self.const_cache.len() {
            if let Some(cached) = self.const_cache[op_id].get() {
                return Ok(cached.clone());
            }
            let mut tmp_locals = Vec::new();
            let val = self.eval_value(&op.body, EvalCtx::new(&[], &[], false), &mut tmp_locals)?;
            drop(self.const_cache[op_id].set(val.clone()));
            return Ok(val);
        }
        let callee_let_ops = &ctx.let_ops[..op.let_scope_len];
        let new_base = locals.len();
        for arg in args {
            let val = self.eval_value(arg, ctx, locals)?;
            locals.push(val);
        }
        let result = self.eval_value(&op.body, ctx.with_frame(new_base, callee_let_ops), locals);
        locals.truncate(new_base);
        result
    }

    fn eval_unchanged_value(vars: &[usize], ctx: EvalCtx<'_>) -> Result<Value, TlaSyntaxError> {
        if ctx.is_init {
            return Err(TlaSyntaxError::eval("UNCHANGED cannot be used in Init"));
        }
        for &idx in vars {
            let Some(next_val) = ctx.next.get(idx).and_then(Option::as_ref) else {
                return Err(TlaSyntaxError::eval("UNCHANGED evaluated outside action context"));
            };
            let Some(curr_val) = ctx.current.get(idx) else {
                return Err(TlaSyntaxError::eval("UNCHANGED evaluated outside action context"));
            };
            if next_val != curr_val {
                return Ok(Value::Bool(false));
            }
        }
        Ok(Value::Bool(true))
    }

    fn eval_func_apply(
        &self,
        func: &CompiledExpr,
        args: &[CompiledExpr],
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<Value, TlaSyntaxError> {
        let target = self.eval_value(func, ctx, locals)?;
        let key = if args.len() == 1 {
            self.eval_value(&args[0], ctx, locals)?
        } else {
            let mut elems = Vec::with_capacity(args.len());
            for arg in args {
                elems.push(self.eval_value(arg, ctx, locals)?);
            }
            Value::tuple(elems)
        };
        apply_function(&target, &key)
    }

    fn eval_field_access(
        &self,
        record: &CompiledExpr,
        field: Symbol,
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<Value, TlaSyntaxError> {
        let target = self.eval_value(record, ctx, locals)?;
        match &target {
            Value::Record(_) => target
                .record_get(field)
                .cloned()
                .ok_or_else(|| TlaSyntaxError::eval(format!("missing record field '{field}'"))),
            Value::Map(entries) => map_find_index(entries, &Value::Str(field))
                .map(|pos| entries[pos].1.clone())
                .ok_or_else(|| TlaSyntaxError::eval(format!("missing record field '{field}'"))),
            _ => Err(TlaSyntaxError::eval(format!("missing record field '{field}'"))),
        }
    }

    fn eval_tuple_value(
        &self,
        items: &[CompiledExpr],
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<Value, TlaSyntaxError> {
        let mut out = Vec::with_capacity(items.len());
        for item in items {
            out.push(self.eval_value(item, ctx, locals)?);
        }
        Ok(Value::tuple(out))
    }

    fn eval_set_enum(
        &self,
        items: &[CompiledExpr],
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<Value, TlaSyntaxError> {
        let mut out = Vec::with_capacity(items.len());
        for item in items {
            out.push(self.eval_value(item, ctx, locals)?);
        }
        Ok(make_set(out))
    }

    fn eval_set_filter(
        &self,
        domain: &CompiledExpr,
        predicate: &CompiledExpr,
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<Value, TlaSyntaxError> {
        let dom_elems = self.eval_set_elements(domain, ctx, locals)?;
        let mut out = Vec::new();
        for elem in dom_elems.iter() {
            locals.push(elem.clone());
            let keep = self.eval_bool(predicate, ctx, locals);
            locals.pop();
            if keep? {
                out.push(elem.clone());
            }
        }
        Ok(Value::Set(Arc::from(out)))
    }

    fn eval_set_map(
        &self,
        body: &CompiledExpr,
        bounds: &[CompiledBound],
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<Value, TlaSyntaxError> {
        let mut out = Vec::new();
        self.for_each_bound(bounds, ctx, locals, &mut |this, locs| {
            let val = this.eval_value(body, ctx, locs)?;
            out.push(val);
            Ok(true)
        })?;
        Ok(make_set(out))
    }

    fn eval_quantifier_bool(
        &self,
        kind: Quantifier,
        bounds: &[CompiledBound],
        body: &CompiledExpr,
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<bool, TlaSyntaxError> {
        let mut result = matches!(kind, Quantifier::Forall);
        self.for_each_bound(bounds, ctx, locals, &mut |this, locs| {
            let val = this.eval_bool(body, ctx, locs)?;
            match kind {
                Quantifier::Forall => {
                    if !val {
                        result = false;
                        return Ok(false);
                    }
                }
                Quantifier::Exists => {
                    if val {
                        result = true;
                        return Ok(false);
                    }
                }
            }
            Ok(true)
        })?;
        Ok(result)
    }

    fn eval_choose(
        &self,
        domain: &CompiledExpr,
        body: &CompiledExpr,
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<Value, TlaSyntaxError> {
        let dom_elems = self.eval_set_elements(domain, ctx, locals)?;
        for elem in dom_elems.iter() {
            locals.push(elem.clone());
            let matched = self.eval_bool(body, ctx, locals);
            locals.pop();
            if matched? {
                return Ok(elem.clone());
            }
        }
        Err(TlaSyntaxError::eval("CHOOSE found no satisfying element"))
    }

    fn eval_func_def(
        &self,
        bounds: &[CompiledBound],
        body: &CompiledExpr,
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<Value, TlaSyntaxError> {
        let total_vars: usize = bounds.iter().map(|bound| bound.var_count).sum();
        let mut entries = Vec::new();
        let start_len = locals.len();
        self.for_each_bound(bounds, ctx, locals, &mut |this, locs| {
            let key = if total_vars == 1 {
                locs[start_len].clone()
            } else {
                Value::tuple(locs[start_len..start_len + total_vars].to_vec())
            };
            let val = this.eval_value(body, ctx, locs)?;
            entries.push((key, val));
            Ok(true)
        })?;
        Ok(make_function(entries))
    }

    fn eval_record_literal(
        &self,
        fields: &[(Symbol, CompiledExpr)],
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<Value, TlaSyntaxError> {
        let mut out = Vec::with_capacity(fields.len());
        for (name, field_expr) in fields {
            let val = self.eval_value(field_expr, ctx, locals)?;
            out.push((*name, val));
        }
        Ok(Value::Record(Arc::from(out)))
    }

    fn eval_record_set(
        &self,
        fields: &[(Symbol, CompiledExpr)],
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<Value, TlaSyntaxError> {
        let mut field_domains = Vec::with_capacity(fields.len());
        for (name, dom_expr) in fields {
            let elems = self.eval_set_elements(dom_expr, ctx, locals)?;
            field_domains.push((*name, elems));
        }
        let mut records = Vec::new();
        let mut cur_fields = Vec::with_capacity(fields.len());
        build_record_set(&field_domains, 0, &mut cur_fields, &mut records);
        Ok(make_set(records))
    }

    fn eval_ref<'a>(
        &'a self,
        expr: &'a CompiledExpr,
        ctx: EvalCtx<'a>,
        locals: &mut Vec<Value>,
    ) -> Result<ValueRef<'a>, TlaSyntaxError> {
        match expr {
            CompiledExpr::Literal(val) => Ok(ValueRef::Borrowed(val)),
            CompiledExpr::Var(idx) => {
                if ctx.is_init {
                    ctx.next.get(*idx).and_then(Option::as_ref).map(ValueRef::Borrowed).ok_or_else(
                        || {
                            TlaSyntaxError::eval(format!(
                                "variable '{}' read before assignment in Init",
                                self.var_names[*idx]
                            ))
                        },
                    )
                } else {
                    ctx.current.get(*idx).map(ValueRef::Borrowed).ok_or_else(|| {
                        TlaSyntaxError::eval(format!(
                            "variable '{}' cannot be read in a constant expression",
                            self.var_names[*idx]
                        ))
                    })
                }
            }
            CompiledExpr::PrimedVar(idx) => ctx
                .next
                .get(*idx)
                .and_then(Option::as_ref)
                .map(ValueRef::Borrowed)
                .ok_or_else(|| TlaSyntaxError::eval("primed variable read before assignment")),
            CompiledExpr::Local(idx) => Ok(ValueRef::Owned(locals[ctx.frame_base + *idx].clone())),
            CompiledExpr::At => ctx
                .except_old
                .map(ValueRef::Borrowed)
                .ok_or_else(|| TlaSyntaxError::eval("'@' used outside EXCEPT")),
            CompiledExpr::FuncApply { func, args } if args.len() == 1 => {
                let target = self.eval_ref(func, ctx, locals)?;
                let key = self.eval_ref(&args[0], ctx, locals)?;
                match target {
                    ValueRef::Borrowed(borrowed) => {
                        Ok(ValueRef::Borrowed(apply_function_ref(borrowed, key.as_ref())?))
                    }
                    ValueRef::Owned(owned) => {
                        Ok(ValueRef::Owned(apply_function_ref(&owned, key.as_ref())?.clone()))
                    }
                }
            }
            CompiledExpr::FieldAccess { record, field } => {
                let target = self.eval_ref(record, ctx, locals)?;
                match target {
                    ValueRef::Borrowed(borrowed) => match borrowed {
                        Value::Record(_) => {
                            borrowed.record_get(*field).map(ValueRef::Borrowed).ok_or_else(|| {
                                TlaSyntaxError::eval(format!("missing record field '{field}'"))
                            })
                        }
                        Value::Map(entries) => map_find_index(entries, &Value::Str(*field))
                            .map(|pos| ValueRef::Borrowed(&entries[pos].1))
                            .ok_or_else(|| {
                                TlaSyntaxError::eval(format!("missing record field '{field}'"))
                            }),
                        _ => Err(TlaSyntaxError::eval(format!("missing record field '{field}'"))),
                    },
                    ValueRef::Owned(owned) => match &owned {
                        Value::Record(_) => {
                            owned.record_get(*field).cloned().map(ValueRef::Owned).ok_or_else(
                                || TlaSyntaxError::eval(format!("missing record field '{field}'")),
                            )
                        }
                        Value::Map(entries) => map_find_index(entries, &Value::Str(*field))
                            .map(|pos| ValueRef::Owned(entries[pos].1.clone()))
                            .ok_or_else(|| {
                                TlaSyntaxError::eval(format!("missing record field '{field}'"))
                            }),
                        _ => Err(TlaSyntaxError::eval(format!("missing record field '{field}'"))),
                    },
                }
            }
            _ => Ok(ValueRef::Owned(self.eval_value(expr, ctx, locals)?)),
        }
    }

    pub(crate) fn eval_bool(
        &self,
        expr: &CompiledExpr,
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<bool, TlaSyntaxError> {
        match expr {
            CompiledExpr::Literal(Value::Bool(flag)) => Ok(*flag),
            CompiledExpr::Unary { op: UnaryOp::Not, expr: inner } => {
                Ok(!self.eval_bool(inner, ctx, locals)?)
            }
            CompiledExpr::AndList(items) => {
                for item in items {
                    if !self.eval_bool(item, ctx, locals)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            CompiledExpr::OrList(items) => {
                for item in items {
                    if self.eval_bool(item, ctx, locals)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            CompiledExpr::Binary { op, left, right } => {
                self.eval_binary_bool(expr, *op, left, right, ctx, locals)
            }
            CompiledExpr::Quantifier { kind, bounds, body } => {
                self.eval_quantifier_bool(*kind, bounds, body, ctx, locals)
            }
            CompiledExpr::OpCall { op_id, args } => {
                let op = resolve_op(&self.ops, ctx.let_ops, *op_id);
                if args.is_empty()
                    && op.is_const
                    && *op_id < self.const_cache.len()
                    && let Some(Value::Bool(flag)) = self.const_cache[*op_id].get()
                {
                    return Ok(*flag);
                }
                let callee_let_ops = &ctx.let_ops[..op.let_scope_len];
                let new_base = locals.len();
                for arg in args {
                    let val = self.eval_value(arg, ctx, locals)?;
                    locals.push(val);
                }
                let result =
                    self.eval_bool(&op.body, ctx.with_frame(new_base, callee_let_ops), locals);
                locals.truncate(new_base);
                result
            }
            CompiledExpr::If { cond, then_branch, else_branch } => {
                if self.eval_bool(cond, ctx, locals)? {
                    self.eval_bool(then_branch, ctx, locals)
                } else {
                    self.eval_bool(else_branch, ctx, locals)
                }
            }
            _ => match self.eval_value(expr, ctx, locals)? {
                Value::Bool(flag) => Ok(flag),
                other => Err(TlaSyntaxError::eval(format!("expected boolean, got {other}"))),
            },
        }
    }

    fn eval_binary_bool(
        &self,
        expr: &CompiledExpr,
        op: BinaryOp,
        left: &CompiledExpr,
        right: &CompiledExpr,
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<bool, TlaSyntaxError> {
        match op {
            BinaryOp::And => {
                if !self.eval_bool(left, ctx, locals)? {
                    return Ok(false);
                }
                self.eval_bool(right, ctx, locals)
            }
            BinaryOp::Or => {
                if self.eval_bool(left, ctx, locals)? {
                    return Ok(true);
                }
                self.eval_bool(right, ctx, locals)
            }
            BinaryOp::Implies => {
                if !self.eval_bool(left, ctx, locals)? {
                    return Ok(true);
                }
                self.eval_bool(right, ctx, locals)
            }
            BinaryOp::Iff => {
                Ok(self.eval_bool(left, ctx, locals)? == self.eval_bool(right, ctx, locals)?)
            }
            BinaryOp::Eq => {
                let lhs = self.eval_ref(left, ctx, locals)?;
                let rhs = self.eval_ref(right, ctx, locals)?;
                Ok(tla_values_equal(lhs.as_ref(), rhs.as_ref()))
            }
            BinaryOp::Neq => {
                let lhs = self.eval_ref(left, ctx, locals)?;
                let rhs = self.eval_ref(right, ctx, locals)?;
                Ok(!tla_values_equal(lhs.as_ref(), rhs.as_ref()))
            }
            BinaryOp::In | BinaryOp::NotIn => {
                let is_in = self.eval_membership_bool(left, right, ctx, locals)?;
                Ok(if matches!(op, BinaryOp::In) { is_in } else { !is_in })
            }
            BinaryOp::SubsetEq => {
                let lhs_ref = self.eval_ref(left, ctx, locals)?;
                let Value::Set(lhs_elems) = lhs_ref.as_ref() else {
                    return Err(TlaSyntaxError::eval(format!(
                        "expected set, got {}",
                        lhs_ref.as_ref()
                    )));
                };
                for elem in lhs_elems.iter() {
                    if !self.eval_in(elem, right, ctx, locals)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
                let lhs = self.eval_int(left, ctx, locals)?;
                let rhs = self.eval_int(right, ctx, locals)?;
                Ok(match op {
                    BinaryOp::Lt => lhs < rhs,
                    BinaryOp::Le => lhs <= rhs,
                    BinaryOp::Gt => lhs > rhs,
                    BinaryOp::Ge => lhs >= rhs,
                    _ => unreachable!(),
                })
            }
            _ => match self.eval_value(expr, ctx, locals)? {
                Value::Bool(flag) => Ok(flag),
                other => Err(TlaSyntaxError::eval(format!("expected boolean, got {other}"))),
            },
        }
    }

    fn eval_membership_bool(
        &self,
        left: &CompiledExpr,
        right: &CompiledExpr,
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<bool, TlaSyntaxError> {
        if let CompiledExpr::RecordLiteral(fields) = left
            && fields.len() <= 8
            && matches!(right, CompiledExpr::Var(_) | CompiledExpr::Literal(Value::Set(_)))
        {
            let set_ref = self.eval_ref(right, ctx, locals)?;
            if let Value::Set(elems) = set_ref.as_ref() {
                let mut field_vals: [Option<(Symbol, Value)>; 8] = [const { None }; 8];
                for (idx, (sym, field_expr)) in fields.iter().enumerate() {
                    let val = self.eval_value(field_expr, ctx, locals)?;
                    field_vals[idx] = Some((*sym, val));
                }
                return Ok(set_contains_record_fields_opt(elems, &field_vals[..fields.len()]));
            }
        }
        let lhs = self.eval_ref(left, ctx, locals)?;
        self.eval_in(lhs.as_ref(), right, ctx, locals)
    }

    fn eval_int(
        &self,
        expr: &CompiledExpr,
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<i64, TlaSyntaxError> {
        match expr {
            CompiledExpr::Literal(Value::Int(num)) => Ok(*num),
            CompiledExpr::BuiltinCall { op: BuiltinOp::Len, args } if args.len() == 1 => {
                let target = self.eval_ref(&args[0], ctx, locals)?;
                match target.as_ref() {
                    Value::Tuple(elems) => Ok(i64::try_from(elems.len()).unwrap_or(i64::MAX)),
                    Value::Str(sym) => Ok(i64::try_from(sym.as_str().len()).unwrap_or(i64::MAX)),
                    other => {
                        Err(TlaSyntaxError::eval(format!("Len expects sequence, got {other}")))
                    }
                }
            }
            CompiledExpr::BuiltinCall { op: BuiltinOp::Cardinality, args } if args.len() == 1 => {
                let target = self.eval_ref(&args[0], ctx, locals)?;
                match target.as_ref() {
                    Value::Set(elems) => Ok(i64::try_from(elems.len()).unwrap_or(i64::MAX)),
                    other => Err(TlaSyntaxError::eval(format!("expected set, got {other}"))),
                }
            }
            _ => match self.eval_value(expr, ctx, locals)? {
                Value::Int(num) => Ok(num),
                other => Err(TlaSyntaxError::eval(format!("expected integer, got {other}"))),
            },
        }
    }

    pub(crate) fn eval_set_elements(
        &self,
        expr: &CompiledExpr,
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<Arc<[Value]>, TlaSyntaxError> {
        if let CompiledExpr::BuiltinSet(BuiltinSetKind::Boolean) = expr {
            return Ok(Arc::from([Value::Bool(false), Value::Bool(true)]));
        }
        match self.eval_value(expr, ctx, locals)? {
            Value::Set(elems) => Ok(elems),
            other => Err(TlaSyntaxError::eval(format!("expected set, got {other}"))),
        }
    }

    /// Lazy set membership test supporting infinite and large sets (`Seq(S)`, `[A -> B]`,
    /// `[k : S]`, `SUBSET S`, `Nat`, `Int`, `BOOLEAN`, `STRING`, set algebra) without enumeration.
    pub(crate) fn eval_in(
        &self,
        elem: &Value,
        set_expr: &CompiledExpr,
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<bool, TlaSyntaxError> {
        match set_expr {
            CompiledExpr::BuiltinSet(BuiltinSetKind::Nat) => {
                Ok(matches!(elem, Value::Int(num) if *num >= 0))
            }
            CompiledExpr::BuiltinSet(BuiltinSetKind::Int) => Ok(matches!(elem, Value::Int(_))),
            CompiledExpr::BuiltinSet(BuiltinSetKind::Boolean) => Ok(matches!(elem, Value::Bool(_))),
            CompiledExpr::BuiltinSet(BuiltinSetKind::String) => Ok(matches!(elem, Value::Str(_))),
            CompiledExpr::BuiltinCall { op: BuiltinOp::Seq, args } if args.len() == 1 => {
                let Value::Tuple(items) = elem else {
                    return Ok(false);
                };
                for item in items.iter() {
                    if !self.eval_in(item, &args[0], ctx, locals)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            CompiledExpr::Unary { op: UnaryOp::Subset, expr: base } => {
                let Value::Set(items) = elem else {
                    return Ok(false);
                };
                for item in items.iter() {
                    if !self.eval_in(item, base, ctx, locals)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            CompiledExpr::FuncSet { domain, codomain } => {
                self.eval_in_func_set(elem, domain, codomain, ctx, locals)
            }
            CompiledExpr::RecordSet(field_sets) => {
                self.eval_in_record_set(elem, field_sets, ctx, locals)
            }
            CompiledExpr::Binary { op: BinaryOp::Cup, left, right } => {
                if self.eval_in(elem, left, ctx, locals)? {
                    Ok(true)
                } else {
                    self.eval_in(elem, right, ctx, locals)
                }
            }
            CompiledExpr::Binary { op: BinaryOp::Cap, left, right } => {
                if self.eval_in(elem, left, ctx, locals)? {
                    self.eval_in(elem, right, ctx, locals)
                } else {
                    Ok(false)
                }
            }
            CompiledExpr::Binary { op: BinaryOp::SetMinus, left, right } => {
                if self.eval_in(elem, left, ctx, locals)? {
                    Ok(!self.eval_in(elem, right, ctx, locals)?)
                } else {
                    Ok(false)
                }
            }
            CompiledExpr::Binary { op: BinaryOp::Range, left, right } => {
                let lo = self.eval_int(left, ctx, locals)?;
                let hi = self.eval_int(right, ctx, locals)?;
                Ok(matches!(elem, Value::Int(num) if *num >= lo && *num <= hi))
            }
            CompiledExpr::OpCall { op_id, args } if args.is_empty() => {
                let op = resolve_op(&self.ops, ctx.let_ops, *op_id);
                let callee_let_ops = &ctx.let_ops[..op.let_scope_len];
                let new_base = locals.len();
                self.eval_in(elem, &op.body, ctx.with_frame(new_base, callee_let_ops), locals)
            }
            CompiledExpr::Literal(Value::Set(elems)) => Ok(set_contains(elems, elem)),
            _ => {
                let elems = self.eval_set_elements(set_expr, ctx, locals)?;
                Ok(set_contains(&elems, elem))
            }
        }
    }

    fn eval_in_func_set(
        &self,
        elem: &Value,
        domain: &CompiledExpr,
        codomain: &CompiledExpr,
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<bool, TlaSyntaxError> {
        let dom_elems = self.eval_set_elements(domain, ctx, locals)?;
        match elem {
            Value::Map(entries) => {
                if entries.len() != dom_elems.len() {
                    return Ok(false);
                }
                for ((key, val), expected_key) in entries.iter().zip(dom_elems.iter()) {
                    if key != expected_key || !self.eval_in(val, codomain, ctx, locals)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Value::Record(fields) => {
                if fields.len() != dom_elems.len() {
                    return Ok(false);
                }
                for ((key, val), expected_key) in fields.iter().zip(dom_elems.iter()) {
                    if Value::Str(*key) != *expected_key
                        || !self.eval_in(val, codomain, ctx, locals)?
                    {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Value::Tuple(items) => {
                if items.len() != dom_elems.len() {
                    return Ok(false);
                }
                for (index, (val, expected_key)) in items.iter().zip(dom_elems.iter()).enumerate() {
                    let expected_idx = i64::try_from(index + 1).unwrap_or(i64::MAX);
                    if *expected_key != Value::Int(expected_idx)
                        || !self.eval_in(val, codomain, ctx, locals)?
                    {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    fn eval_in_record_set(
        &self,
        elem: &Value,
        field_sets: &[(Symbol, CompiledExpr)],
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<bool, TlaSyntaxError> {
        let Value::Record(fields) = elem else {
            return Ok(false);
        };
        if fields.len() != field_sets.len() {
            return Ok(false);
        }
        for ((actual_key, actual_val), (expected_key, expected_set)) in
            fields.iter().zip(field_sets.iter())
        {
            if actual_key != expected_key || !self.eval_in(actual_val, expected_set, ctx, locals)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn eval_unary(
        &self,
        op: UnaryOp,
        inner: &CompiledExpr,
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<Value, TlaSyntaxError> {
        match op {
            UnaryOp::Not => Ok(Value::Bool(!self.eval_bool(inner, ctx, locals)?)),
            UnaryOp::Neg => Ok(Value::Int(-self.eval_int(inner, ctx, locals)?)),
            UnaryOp::Subset => {
                let base = self.eval_set_elements(inner, ctx, locals)?;
                if base.len() > 20 {
                    return Err(TlaSyntaxError::eval(format!(
                        "SUBSET of {}-element set is too large to enumerate",
                        base.len()
                    )));
                }
                let count = 1usize << base.len();
                let mut subsets = Vec::with_capacity(count);
                for mask in 0..count {
                    let mut subset = Vec::new();
                    for (bit, elem) in base.iter().enumerate() {
                        if (mask & (1usize << bit)) != 0 {
                            subset.push(elem.clone());
                        }
                    }
                    subsets.push(Value::Set(Arc::from(subset)));
                }
                Ok(make_set(subsets))
            }
            UnaryOp::Union => {
                let outer = self.eval_set_elements(inner, ctx, locals)?;
                let mut out = Vec::new();
                for elem in outer.iter() {
                    let Value::Set(inner_elems) = elem else {
                        return Err(TlaSyntaxError::eval(format!(
                            "UNION expects set of sets, found {elem}"
                        )));
                    };
                    out.extend(inner_elems.iter().cloned());
                }
                Ok(make_set(out))
            }
            UnaryOp::Domain => {
                let val = self.eval_value(inner, ctx, locals)?;
                match val {
                    Value::Map(entries) => {
                        let keys: Vec<Value> = entries.iter().map(|(k, _)| k.clone()).collect();
                        Ok(Value::Set(Arc::from(keys)))
                    }
                    Value::Record(fields) => {
                        let keys: Vec<Value> = fields.iter().map(|(k, _)| Value::Str(*k)).collect();
                        Ok(Value::Set(Arc::from(keys)))
                    }
                    Value::Tuple(elems) => {
                        let mut keys = Vec::with_capacity(elems.len());
                        for idx in 1..=elems.len() {
                            keys.push(Value::Int(i64::try_from(idx).unwrap_or(i64::MAX)));
                        }
                        Ok(Value::Set(Arc::from(keys)))
                    }
                    other => Err(TlaSyntaxError::eval(format!(
                        "DOMAIN expects function/record/tuple, got {other}"
                    ))),
                }
            }
            UnaryOp::Enabled => {
                let mut next_buf = vec![None; self.var_names.len()];
                let mut enabled = false;
                let mut action_locals = locals.clone();
                let mut env = ActionEnv {
                    current: ctx.current,
                    next: &mut next_buf,
                    locals: &mut action_locals,
                    frame_base: ctx.frame_base,
                    let_ops: ctx.let_ops,
                    is_init: false,
                };
                self.eval_action(inner, &mut env, &mut |candidate, _locs| {
                    if candidate.iter().all(Option::is_some) {
                        enabled = true;
                        Ok(false)
                    } else {
                        Ok(true)
                    }
                })?;
                Ok(Value::Bool(enabled))
            }
            UnaryOp::Prime | UnaryOp::Unchanged | UnaryOp::Box | UnaryOp::Diamond => Err(
                TlaSyntaxError::eval(format!("unexpected unary operator {op:?} in value context")),
            ),
        }
    }

    fn eval_binary(
        &self,
        op: BinaryOp,
        left: &CompiledExpr,
        right: &CompiledExpr,
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<Value, TlaSyntaxError> {
        match op {
            BinaryOp::And | BinaryOp::Or | BinaryOp::Implies | BinaryOp::Iff => {
                self.eval_binary_logic(op, left, right, ctx, locals)
            }
            BinaryOp::Eq | BinaryOp::Neq => {
                let lhs = self.eval_value(left, ctx, locals)?;
                let rhs = self.eval_value(right, ctx, locals)?;
                let eq = tla_values_equal(&lhs, &rhs);
                Ok(Value::Bool(if matches!(op, BinaryOp::Eq) { eq } else { !eq }))
            }
            BinaryOp::In | BinaryOp::NotIn => {
                let lhs = self.eval_value(left, ctx, locals)?;
                let is_in = self.eval_in(&lhs, right, ctx, locals)?;
                Ok(Value::Bool(if matches!(op, BinaryOp::In) { is_in } else { !is_in }))
            }
            BinaryOp::SubsetEq => {
                let lhs_elems = self.eval_set_elements(left, ctx, locals)?;
                for elem in lhs_elems.iter() {
                    if !self.eval_in(elem, right, ctx, locals)? {
                        return Ok(Value::Bool(false));
                    }
                }
                Ok(Value::Bool(true))
            }
            BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
                let lhs = self.eval_int(left, ctx, locals)?;
                let rhs = self.eval_int(right, ctx, locals)?;
                let flag = match op {
                    BinaryOp::Lt => lhs < rhs,
                    BinaryOp::Le => lhs <= rhs,
                    BinaryOp::Gt => lhs > rhs,
                    BinaryOp::Ge => lhs >= rhs,
                    _ => unreachable!(),
                };
                Ok(Value::Bool(flag))
            }
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Mod => {
                self.eval_binary_arith(op, left, right, ctx, locals)
            }
            BinaryOp::Range
            | BinaryOp::Cup
            | BinaryOp::Cap
            | BinaryOp::SetMinus
            | BinaryOp::Concat
            | BinaryOp::Cartesian => self.eval_binary_collection(op, left, right, ctx, locals),
            BinaryOp::LeadsTo => {
                Err(TlaSyntaxError::eval("temporal operator ~> cannot be evaluated"))
            }
        }
    }

    fn eval_binary_logic(
        &self,
        op: BinaryOp,
        left: &CompiledExpr,
        right: &CompiledExpr,
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<Value, TlaSyntaxError> {
        match op {
            BinaryOp::And => {
                if !self.eval_bool(left, ctx, locals)? {
                    return Ok(Value::Bool(false));
                }
                Ok(Value::Bool(self.eval_bool(right, ctx, locals)?))
            }
            BinaryOp::Or => {
                if self.eval_bool(left, ctx, locals)? {
                    return Ok(Value::Bool(true));
                }
                Ok(Value::Bool(self.eval_bool(right, ctx, locals)?))
            }
            BinaryOp::Implies => {
                if !self.eval_bool(left, ctx, locals)? {
                    return Ok(Value::Bool(true));
                }
                Ok(Value::Bool(self.eval_bool(right, ctx, locals)?))
            }
            BinaryOp::Iff => {
                let lhs = self.eval_bool(left, ctx, locals)?;
                let rhs = self.eval_bool(right, ctx, locals)?;
                Ok(Value::Bool(lhs == rhs))
            }
            _ => unreachable!(),
        }
    }

    fn eval_binary_arith(
        &self,
        op: BinaryOp,
        left: &CompiledExpr,
        right: &CompiledExpr,
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<Value, TlaSyntaxError> {
        let lhs = self.eval_int(left, ctx, locals)?;
        let rhs = self.eval_int(right, ctx, locals)?;
        let num = match op {
            BinaryOp::Add => lhs.wrapping_add(rhs),
            BinaryOp::Sub => lhs.wrapping_sub(rhs),
            BinaryOp::Mul => lhs.wrapping_mul(rhs),
            BinaryOp::Div => {
                if rhs <= 0 {
                    return Err(TlaSyntaxError::eval("\\div requires positive divisor"));
                }
                lhs.div_euclid(rhs)
            }
            BinaryOp::Mod => {
                if rhs <= 0 {
                    return Err(TlaSyntaxError::eval("% requires positive modulus"));
                }
                lhs.rem_euclid(rhs)
            }
            _ => unreachable!(),
        };
        Ok(Value::Int(num))
    }

    fn eval_binary_collection(
        &self,
        op: BinaryOp,
        left: &CompiledExpr,
        right: &CompiledExpr,
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<Value, TlaSyntaxError> {
        match op {
            BinaryOp::Range => {
                let lo = self.eval_int(left, ctx, locals)?;
                let hi = self.eval_int(right, ctx, locals)?;
                if lo > hi {
                    return Ok(Value::Set(Arc::from([])));
                }
                let len = usize::try_from(hi - lo + 1).unwrap_or(0);
                let mut out = Vec::with_capacity(len);
                for num in lo..=hi {
                    out.push(Value::Int(num));
                }
                Ok(Value::Set(Arc::from(out)))
            }
            BinaryOp::Cup => {
                if let CompiledExpr::SetEnum(items) = right
                    && items.len() == 1
                {
                    let lhs = self.eval_set_elements(left, ctx, locals)?;
                    let elem = self.eval_value(&items[0], ctx, locals)?;
                    return Ok(set_insert_one(&lhs, elem));
                }
                if let CompiledExpr::Literal(Value::Set(elems)) = right
                    && elems.len() == 1
                {
                    let lhs = self.eval_set_elements(left, ctx, locals)?;
                    return Ok(set_insert_one(&lhs, elems[0].clone()));
                }
                let lhs = self.eval_set_elements(left, ctx, locals)?;
                let rhs = self.eval_set_elements(right, ctx, locals)?;
                Ok(set_union(&lhs, &rhs))
            }
            BinaryOp::Cap => {
                let lhs = self.eval_set_elements(left, ctx, locals)?;
                let rhs = self.eval_set_elements(right, ctx, locals)?;
                Ok(set_intersection(&lhs, &rhs))
            }
            BinaryOp::SetMinus => {
                let lhs = self.eval_set_elements(left, ctx, locals)?;
                let rhs = self.eval_set_elements(right, ctx, locals)?;
                Ok(set_difference(&lhs, &rhs))
            }
            BinaryOp::Concat => {
                let lhs = self.eval_value(left, ctx, locals)?;
                let rhs = self.eval_value(right, ctx, locals)?;
                let (Value::Tuple(left_elems), Value::Tuple(right_elems)) = (lhs, rhs) else {
                    return Err(TlaSyntaxError::eval("\\o requires two sequences"));
                };
                let mut out = Vec::with_capacity(left_elems.len() + right_elems.len());
                out.extend(left_elems.iter().cloned());
                out.extend(right_elems.iter().cloned());
                Ok(Value::tuple(out))
            }
            BinaryOp::Cartesian => {
                let lhs = self.eval_set_elements(left, ctx, locals)?;
                let rhs = self.eval_set_elements(right, ctx, locals)?;
                let mut out = Vec::with_capacity(lhs.len() * rhs.len());
                for left_elem in lhs.iter() {
                    for right_elem in rhs.iter() {
                        out.push(Value::tuple(vec![left_elem.clone(), right_elem.clone()]));
                    }
                }
                Ok(make_set(out))
            }
            _ => unreachable!(),
        }
    }

    fn eval_builtin(
        &self,
        op: BuiltinOp,
        args: &[CompiledExpr],
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<Value, TlaSyntaxError> {
        match op {
            BuiltinOp::Cardinality => {
                if args.len() != 1 {
                    return Err(TlaSyntaxError::eval("Cardinality expects 1 argument"));
                }
                let elems = self.eval_set_elements(&args[0], ctx, locals)?;
                Ok(Value::Int(i64::try_from(elems.len()).unwrap_or(i64::MAX)))
            }
            BuiltinOp::Len => {
                if args.len() != 1 {
                    return Err(TlaSyntaxError::eval("Len expects 1 argument"));
                }
                match self.eval_value(&args[0], ctx, locals)? {
                    Value::Tuple(elems) => {
                        Ok(Value::Int(i64::try_from(elems.len()).unwrap_or(i64::MAX)))
                    }
                    Value::Str(sym) => {
                        let len = sym.with_str(str::len);
                        Ok(Value::Int(i64::try_from(len).unwrap_or(i64::MAX)))
                    }
                    other => {
                        Err(TlaSyntaxError::eval(format!("Len expects sequence, got {other}")))
                    }
                }
            }
            BuiltinOp::Head => {
                if args.len() != 1 {
                    return Err(TlaSyntaxError::eval("Head expects 1 argument"));
                }
                let Value::Tuple(elems) = self.eval_value(&args[0], ctx, locals)? else {
                    return Err(TlaSyntaxError::eval("Head expects sequence"));
                };
                elems.first().cloned().ok_or_else(|| TlaSyntaxError::eval("Head of empty sequence"))
            }
            BuiltinOp::Tail => {
                if args.len() != 1 {
                    return Err(TlaSyntaxError::eval("Tail expects 1 argument"));
                }
                let Value::Tuple(elems) = self.eval_value(&args[0], ctx, locals)? else {
                    return Err(TlaSyntaxError::eval("Tail expects sequence"));
                };
                if elems.is_empty() {
                    return Err(TlaSyntaxError::eval("Tail of empty sequence"));
                }
                Ok(Value::tuple(elems[1..].to_vec()))
            }
            BuiltinOp::Append => {
                if args.len() != 2 {
                    return Err(TlaSyntaxError::eval("Append expects 2 arguments"));
                }
                let Value::Tuple(elems) = self.eval_value(&args[0], ctx, locals)? else {
                    return Err(TlaSyntaxError::eval("Append expects sequence as 1st arg"));
                };
                let item = self.eval_value(&args[1], ctx, locals)?;
                let mut out = Vec::with_capacity(elems.len() + 1);
                out.extend(elems.iter().cloned());
                out.push(item);
                Ok(Value::tuple(out))
            }
            BuiltinOp::SubSeq => self.eval_subseq(args, ctx, locals),
            BuiltinOp::Seq => Err(TlaSyntaxError::eval("cannot enumerate infinite set Seq(S)")),
            BuiltinOp::SelectSeq => {
                Err(TlaSyntaxError::eval("SelectSeq higher-order operator is not supported"))
            }
        }
    }

    fn eval_subseq(
        &self,
        args: &[CompiledExpr],
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<Value, TlaSyntaxError> {
        if args.len() != 3 {
            return Err(TlaSyntaxError::eval("SubSeq expects 3 arguments"));
        }
        let Value::Tuple(elems) = self.eval_value(&args[0], ctx, locals)? else {
            return Err(TlaSyntaxError::eval("SubSeq expects sequence as 1st arg"));
        };
        let start = self.eval_int(&args[1], ctx, locals)?;
        let end = self.eval_int(&args[2], ctx, locals)?;
        if start > end {
            return Ok(Value::tuple(Vec::new()));
        }
        let len = i64::try_from(elems.len()).unwrap_or(i64::MAX);
        if start < 1 || end > len {
            return Err(TlaSyntaxError::eval(format!(
                "SubSeq({start}, {end}) out of bounds for length {len}"
            )));
        }
        let lo = usize::try_from(start - 1).unwrap_or(0);
        let hi = usize::try_from(end).unwrap_or(0);
        Ok(Value::tuple(elems[lo..hi].to_vec()))
    }

    fn for_each_bound<F>(
        &self,
        bounds: &[CompiledBound],
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
        callback: &mut F,
    ) -> Result<bool, TlaSyntaxError>
    where
        F: FnMut(&Self, &mut Vec<Value>) -> Result<bool, TlaSyntaxError>,
    {
        let Some((bound, rest)) = bounds.split_first() else {
            return callback(self, locals);
        };
        let elems = self.eval_set_elements(&bound.domain, ctx, locals)?;
        self.for_each_bound_vars(&elems, bound.var_count, rest, ctx, locals, callback)
    }

    fn for_each_bound_vars<F>(
        &self,
        elems: &[Value],
        remaining: usize,
        rest_bounds: &[CompiledBound],
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
        callback: &mut F,
    ) -> Result<bool, TlaSyntaxError>
    where
        F: FnMut(&Self, &mut Vec<Value>) -> Result<bool, TlaSyntaxError>,
    {
        if remaining == 0 {
            return self.for_each_bound(rest_bounds, ctx, locals, callback);
        }
        for elem in elems {
            locals.push(elem.clone());
            let keep_going =
                self.for_each_bound_vars(elems, remaining - 1, rest_bounds, ctx, locals, callback);
            locals.pop();
            if !keep_going? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}
