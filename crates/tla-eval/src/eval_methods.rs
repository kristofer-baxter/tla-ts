use std::sync::Arc;

use tla_core::{
    Symbol, Value, larray_pop, larray_push, larray_shift, lmap_clear, lmap_delete, lmap_get,
    lmap_has, lmap_set, lset_add, lset_clear, lset_delete, lset_has,
};

use crate::eval::{ControlFlow, EvalCtx, ResolvedStep, is_truthy};
use crate::eval_ops::{value_to_int, value_to_js_string, values_strict_eq};
use crate::ir::{AssignTarget, Expr, PathStep, is_undefined, undefined_value};

struct MethodCallArgs<'a> {
    target: Option<&'a AssignTarget>,
    resolved_steps: Option<&'a [ResolvedStep]>,
    eval_args: Option<&'a [Value]>,
    args: &'a [Expr],
}

impl EvalCtx<'_> {
    pub(crate) fn eval_method_call(
        &mut self,
        object: &Expr,
        target: Option<&AssignTarget>,
        method: Symbol,
        args: &[Expr],
        locals: &mut Vec<Value>,
    ) -> Result<Value, ControlFlow> {
        let method_name = method.resolve();
        let is_callback_method =
            matches!(method_name.as_ref(), "filter" | "map" | "some" | "every");
        let resolved_steps = self.resolve_method_steps(target, locals)?;
        let (obj, eval_args) = self.eval_method_receiver(
            object,
            target,
            resolved_steps.as_deref(),
            is_callback_method,
            args,
            locals,
        )?;

        let call = MethodCallArgs {
            target,
            resolved_steps: resolved_steps.as_deref(),
            eval_args: eval_args.as_deref(),
            args,
        };

        match &obj {
            Value::Map(entries) => {
                self.eval_map_method(&obj, entries, method_name.as_ref(), &call, locals)
            }
            Value::OrderedSet(elems) => {
                self.eval_set_method(&obj, elems, method_name.as_ref(), &call, locals)
            }
            Value::Tuple(elems) => {
                let elems = Arc::clone(elems);
                self.eval_array_method(obj, &elems, method_name.as_ref(), &call, locals)
            }
            Value::Str(sym) => self.eval_string_method(*sym, method_name.as_ref(), &call, locals),
            _ => Err(ControlFlow::Unsupported(format!(
                "unsupported method '{method_name}' on value"
            ))),
        }
    }

    fn resolve_method_steps(
        &mut self,
        target: Option<&AssignTarget>,
        locals: &mut Vec<Value>,
    ) -> Result<Option<Vec<ResolvedStep>>, ControlFlow> {
        let Some(AssignTarget::Member { path, .. }) = target else {
            return Ok(None);
        };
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
        Ok(Some(steps))
    }

    fn eval_method_receiver(
        &mut self,
        object: &Expr,
        target: Option<&AssignTarget>,
        resolved_steps: Option<&[ResolvedStep]>,
        is_callback_method: bool,
        args: &[Expr],
        locals: &mut Vec<Value>,
    ) -> Result<(Value, Option<Vec<Value>>), ControlFlow> {
        if let Some(target_ref) = target
            && !is_callback_method
        {
            let mut evaluated = Vec::with_capacity(args.len());
            for arg in args {
                evaluated.push(self.eval_expr(arg, locals)?);
            }
            let receiver = self.read_method_target(target_ref, resolved_steps, locals);
            return Ok((receiver, Some(evaluated)));
        }
        let receiver = match target {
            Some(target_ref) => self.read_method_target(target_ref, resolved_steps, locals),
            None => self.eval_expr(object, locals)?,
        };
        Ok((receiver, None))
    }

    fn eval_map_method(
        &mut self,
        obj: &Value,
        entries: &[(Value, Value)],
        method_name: &str,
        call: &MethodCallArgs<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<Value, ControlFlow> {
        match method_name {
            "get" => {
                let key = eval_method_arg_or_undef(self, call.eval_args, call.args, 0, locals)?;
                Ok(lmap_get(obj, &key).cloned().unwrap_or_else(undefined_value))
            }
            "has" => {
                let key = eval_method_arg_or_undef(self, call.eval_args, call.args, 0, locals)?;
                Ok(Value::Bool(lmap_has(obj, &key)))
            }
            "set" => {
                let key = eval_method_arg_or_undef(self, call.eval_args, call.args, 0, locals)?;
                let val = eval_method_arg_or_undef(self, call.eval_args, call.args, 1, locals)?;
                let next = lmap_set(obj, key, val);
                self.write_method_target(call.target, call.resolved_steps, next.clone(), locals)?;
                Ok(next)
            }
            "delete" => {
                let key = eval_method_arg_or_undef(self, call.eval_args, call.args, 0, locals)?;
                let (next, deleted) = lmap_delete(obj, &key);
                self.write_method_target(call.target, call.resolved_steps, next, locals)?;
                Ok(Value::Bool(deleted))
            }
            "clear" => {
                let next = lmap_clear();
                self.write_method_target(call.target, call.resolved_steps, next, locals)?;
                Ok(undefined_value())
            }
            "keys" => {
                let keys: Vec<Value> = entries.iter().map(|(key, _)| key.clone()).collect();
                Ok(Value::Tuple(Arc::from(keys)))
            }
            "values" => {
                let values: Vec<Value> = entries.iter().map(|(_, val)| val.clone()).collect();
                Ok(Value::Tuple(Arc::from(values)))
            }
            "entries" => {
                let pairs: Vec<Value> = entries
                    .iter()
                    .map(|(key, val)| Value::Tuple(Arc::from([key.clone(), val.clone()])))
                    .collect();
                Ok(Value::Tuple(Arc::from(pairs)))
            }
            _ => Err(ControlFlow::Unsupported(format!(
                "unsupported method '{method_name}' on value"
            ))),
        }
    }

    fn eval_set_method(
        &mut self,
        obj: &Value,
        elems: &Arc<[Value]>,
        method_name: &str,
        call: &MethodCallArgs<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<Value, ControlFlow> {
        match method_name {
            "has" => {
                let elem = eval_method_arg_or_undef(self, call.eval_args, call.args, 0, locals)?;
                Ok(Value::Bool(lset_has(obj, &elem)))
            }
            "add" => {
                let elem = eval_method_arg_or_undef(self, call.eval_args, call.args, 0, locals)?;
                let next = lset_add(obj, elem);
                self.write_method_target(call.target, call.resolved_steps, next.clone(), locals)?;
                Ok(next)
            }
            "delete" => {
                let elem = eval_method_arg_or_undef(self, call.eval_args, call.args, 0, locals)?;
                let (next, deleted) = lset_delete(obj, &elem);
                self.write_method_target(call.target, call.resolved_steps, next, locals)?;
                Ok(Value::Bool(deleted))
            }
            "clear" => {
                let next = lset_clear();
                self.write_method_target(call.target, call.resolved_steps, next, locals)?;
                Ok(undefined_value())
            }
            "keys" | "values" => Ok(Value::Tuple(Arc::clone(elems))),
            _ => Err(ControlFlow::Unsupported(format!(
                "unsupported method '{method_name}' on value"
            ))),
        }
    }

    fn eval_array_method(
        &mut self,
        obj: Value,
        elems: &[Value],
        method_name: &str,
        call: &MethodCallArgs<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<Value, ControlFlow> {
        match method_name {
            "push" => {
                let mut current = obj;
                if let Some(evaluated) = call.eval_args {
                    for val in evaluated {
                        current = larray_push(&current, val.clone());
                    }
                } else {
                    for arg in call.args {
                        let val = self.eval_expr(arg, locals)?;
                        current = larray_push(&current, val);
                    }
                }
                let new_len = if let Value::Tuple(ref next_elems) = current {
                    i64::try_from(next_elems.len()).unwrap_or(i64::MAX)
                } else {
                    0
                };
                self.write_method_target(call.target, call.resolved_steps, current, locals)?;
                Ok(Value::Int(new_len))
            }
            "pop" => {
                let (next, popped) = larray_pop(&obj);
                self.write_method_target(call.target, call.resolved_steps, next, locals)?;
                Ok(popped.unwrap_or_else(undefined_value))
            }
            "shift" => {
                let (next, shifted) = larray_shift(&obj);
                self.write_method_target(call.target, call.resolved_steps, next, locals)?;
                Ok(shifted.unwrap_or_else(undefined_value))
            }
            "includes" => {
                let needle = eval_method_arg_or_undef(self, call.eval_args, call.args, 0, locals)?;
                Ok(Value::Bool(elems.iter().any(|item| values_strict_eq(item, &needle))))
            }
            "indexOf" => {
                let needle = eval_method_arg_or_undef(self, call.eval_args, call.args, 0, locals)?;
                let pos = elems
                    .iter()
                    .position(|item| values_strict_eq(item, &needle))
                    .map_or(-1i64, |idx| i64::try_from(idx).unwrap_or(-1));
                Ok(Value::Int(pos))
            }
            "slice" => {
                let len = elems.len();
                let start = if call.args.is_empty() {
                    0
                } else {
                    let v = eval_method_arg_or_undef(self, call.eval_args, call.args, 0, locals)?;
                    resolve_slice_index(value_to_int(&v)?, len)
                };
                let end = if call.args.len() < 2 {
                    len
                } else {
                    let v = eval_method_arg_or_undef(self, call.eval_args, call.args, 1, locals)?;
                    if is_undefined(&v) { len } else { resolve_slice_index(value_to_int(&v)?, len) }
                };
                if start >= end {
                    Ok(Value::Tuple(Arc::from([])))
                } else {
                    Ok(Value::Tuple(Arc::from(&elems[start..end])))
                }
            }
            "filter" | "map" | "some" | "every" => {
                self.eval_array_callback_method(elems, method_name, call.args, locals)
            }
            _ => Err(ControlFlow::Unsupported(format!(
                "unsupported method '{method_name}' on value"
            ))),
        }
    }

    fn eval_array_callback_method(
        &mut self,
        elems: &[Value],
        method_name: &str,
        args: &[Expr],
        locals: &mut Vec<Value>,
    ) -> Result<Value, ControlFlow> {
        let Some(Expr::Arrow(arrow)) = args.first() else {
            return Err(ControlFlow::Unsupported(format!(
                "unsupported non-inline callback in {method_name}"
            )));
        };
        match method_name {
            "filter" => {
                let mut out = Vec::new();
                for (index, item) in elems.iter().enumerate() {
                    let idx_val = Value::Int(i64::try_from(index).unwrap_or(i64::MAX));
                    let keep = self.eval_arrow(arrow, &[item.clone(), idx_val], locals)?;
                    if is_truthy(&keep) {
                        out.push(item.clone());
                    }
                }
                Ok(Value::Tuple(Arc::from(out)))
            }
            "map" => {
                let mut out = Vec::with_capacity(elems.len());
                for (index, item) in elems.iter().enumerate() {
                    let idx_val = Value::Int(i64::try_from(index).unwrap_or(i64::MAX));
                    out.push(self.eval_arrow(arrow, &[item.clone(), idx_val], locals)?);
                }
                Ok(Value::Tuple(Arc::from(out)))
            }
            "some" => {
                for (index, item) in elems.iter().enumerate() {
                    let idx_val = Value::Int(i64::try_from(index).unwrap_or(i64::MAX));
                    let res = self.eval_arrow(arrow, &[item.clone(), idx_val], locals)?;
                    if is_truthy(&res) {
                        return Ok(Value::Bool(true));
                    }
                }
                Ok(Value::Bool(false))
            }
            "every" => {
                for (index, item) in elems.iter().enumerate() {
                    let idx_val = Value::Int(i64::try_from(index).unwrap_or(i64::MAX));
                    let res = self.eval_arrow(arrow, &[item.clone(), idx_val], locals)?;
                    if !is_truthy(&res) {
                        return Ok(Value::Bool(false));
                    }
                }
                Ok(Value::Bool(true))
            }
            _ => Err(ControlFlow::Unsupported(format!(
                "unsupported method '{method_name}' on value"
            ))),
        }
    }

    fn eval_string_method(
        &mut self,
        sym: Symbol,
        method_name: &str,
        call: &MethodCallArgs<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<Value, ControlFlow> {
        match method_name {
            "startsWith" => {
                let prefix = value_to_js_string(&eval_method_arg_or_undef(
                    self,
                    call.eval_args,
                    call.args,
                    0,
                    locals,
                )?);
                Ok(Value::Bool(sym.with_str(|text| text.starts_with(&prefix))))
            }
            "endsWith" => {
                let suffix = value_to_js_string(&eval_method_arg_or_undef(
                    self,
                    call.eval_args,
                    call.args,
                    0,
                    locals,
                )?);
                Ok(Value::Bool(sym.with_str(|text| text.ends_with(&suffix))))
            }
            "includes" => {
                let needle = value_to_js_string(&eval_method_arg_or_undef(
                    self,
                    call.eval_args,
                    call.args,
                    0,
                    locals,
                )?);
                Ok(Value::Bool(sym.with_str(|text| text.contains(&needle))))
            }
            "trim" => {
                let trimmed = sym.with_str(|text| text.trim().to_owned());
                Ok(Value::str(&trimmed))
            }
            "slice" => {
                let chars: Vec<char> = sym.with_str(|text| text.chars().collect());
                let len = chars.len();
                let start = if call.args.is_empty() {
                    0
                } else {
                    let v = eval_method_arg_or_undef(self, call.eval_args, call.args, 0, locals)?;
                    resolve_slice_index(value_to_int(&v)?, len)
                };
                let end = if call.args.len() < 2 {
                    len
                } else {
                    let v = eval_method_arg_or_undef(self, call.eval_args, call.args, 1, locals)?;
                    if is_undefined(&v) { len } else { resolve_slice_index(value_to_int(&v)?, len) }
                };
                if start >= end {
                    Ok(Value::str(""))
                } else {
                    let sliced: String = chars[start..end].iter().collect();
                    Ok(Value::str(&sliced))
                }
            }
            _ => Err(ControlFlow::Unsupported(format!(
                "unsupported method '{method_name}' on value"
            ))),
        }
    }
}

fn eval_method_arg_or_undef(
    ctx: &mut EvalCtx<'_>,
    pre_eval: Option<&[Value]>,
    args: &[Expr],
    index: usize,
    locals: &mut Vec<Value>,
) -> Result<Value, ControlFlow> {
    if let Some(evaluated) = pre_eval {
        return Ok(evaluated.get(index).cloned().unwrap_or_else(undefined_value));
    }
    match args.get(index) {
        Some(expr) => ctx.eval_expr(expr, locals),
        None => Ok(undefined_value()),
    }
}

fn resolve_slice_index(index: i64, len: usize) -> usize {
    let len_i64 = i64::try_from(len).unwrap_or(i64::MAX);
    let resolved = if index < 0 { (len_i64 + index).max(0) } else { index.min(len_i64) };
    usize::try_from(resolved).unwrap_or(0)
}
