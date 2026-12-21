use std::sync::{Arc, OnceLock};

use tla_core::{
    Symbol, Value, larray_pop, larray_push, larray_shift, lmap_delete, lmap_get, lmap_has,
    lmap_new, lmap_set, lset_add, lset_delete, lset_has, lset_new,
};

use crate::eval::{ControlFlow, EvalCtx, ResolvedStep, ResultUsage, is_truthy};
use crate::eval_ops::{value_to_int, value_to_js_string, values_strict_eq};
use crate::ir::{AssignTarget, Expr, MethodKind, PathStep, is_undefined, undefined_value};

#[inline]
fn empty_map() -> Value {
    static EMPTY: OnceLock<Value> = OnceLock::new();
    EMPTY.get_or_init(lmap_new).clone()
}

#[inline]
fn empty_set() -> Value {
    static EMPTY: OnceLock<Value> = OnceLock::new();
    EMPTY.get_or_init(lset_new).clone()
}

#[inline]
fn fast_map_set(map: &Value, key: Value, value: Value) -> Value {
    let Value::Map(entries) = map else {
        return Value::Map(Arc::from([(key, value)]));
    };
    if let Some(pos) = entries.iter().position(|(entry_key, _)| entry_key == &key) {
        if entries[pos].1 == value {
            return map.clone();
        }
        return match entries.as_ref() {
            [_] => Value::Map(Arc::from([(key, value)])),
            [a, b] => {
                if pos == 0 {
                    Value::Map(Arc::from([(key, value), b.clone()]))
                } else {
                    Value::Map(Arc::from([a.clone(), (key, value)]))
                }
            }
            [a, b, c] => match pos {
                0 => Value::Map(Arc::from([(key, value), b.clone(), c.clone()])),
                1 => Value::Map(Arc::from([a.clone(), (key, value), c.clone()])),
                _ => Value::Map(Arc::from([a.clone(), b.clone(), (key, value)])),
            },
            [a, b, c, d] => match pos {
                0 => Value::Map(Arc::from([(key, value), b.clone(), c.clone(), d.clone()])),
                1 => Value::Map(Arc::from([a.clone(), (key, value), c.clone(), d.clone()])),
                2 => Value::Map(Arc::from([a.clone(), b.clone(), (key, value), d.clone()])),
                _ => Value::Map(Arc::from([a.clone(), b.clone(), c.clone(), (key, value)])),
            },
            _ => lmap_set(map, key, value),
        };
    }
    match entries.as_ref() {
        [] => Value::Map(Arc::from([(key, value)])),
        [a] => Value::Map(Arc::from([a.clone(), (key, value)])),
        [a, b] => Value::Map(Arc::from([a.clone(), b.clone(), (key, value)])),
        [a, b, c] => Value::Map(Arc::from([a.clone(), b.clone(), c.clone(), (key, value)])),
        [a, b, c, d] => {
            Value::Map(Arc::from([a.clone(), b.clone(), c.clone(), d.clone(), (key, value)]))
        }
        _ => lmap_set(map, key, value),
    }
}

#[inline]
fn fast_map_delete(map: &Value, key: &Value) -> (Value, bool) {
    let Value::Map(entries) = map else {
        return (map.clone(), false);
    };
    let Some(pos) = entries.iter().position(|(entry_key, _)| entry_key == key) else {
        return (map.clone(), false);
    };
    let next = match entries.as_ref() {
        [_] => empty_map(),
        [a, b] => {
            if pos == 0 {
                Value::Map(Arc::from([b.clone()]))
            } else {
                Value::Map(Arc::from([a.clone()]))
            }
        }
        [a, b, c] => match pos {
            0 => Value::Map(Arc::from([b.clone(), c.clone()])),
            1 => Value::Map(Arc::from([a.clone(), c.clone()])),
            _ => Value::Map(Arc::from([a.clone(), b.clone()])),
        },
        [a, b, c, d] => match pos {
            0 => Value::Map(Arc::from([b.clone(), c.clone(), d.clone()])),
            1 => Value::Map(Arc::from([a.clone(), c.clone(), d.clone()])),
            2 => Value::Map(Arc::from([a.clone(), b.clone(), d.clone()])),
            _ => Value::Map(Arc::from([a.clone(), b.clone(), c.clone()])),
        },
        _ => return lmap_delete(map, key),
    };
    (next, true)
}

enum PreEvalArgs {
    Zero,
    One(Value),
    Two(Value, Value),
    Many(Vec<Value>),
}

impl PreEvalArgs {
    #[inline]
    fn len(&self) -> usize {
        match self {
            Self::Zero => 0,
            Self::One(_) => 1,
            Self::Two(_, _) => 2,
            Self::Many(vals) => vals.len(),
        }
    }

    #[inline]
    fn get(&self, index: usize) -> Option<&Value> {
        match (self, index) {
            (Self::One(first) | Self::Two(first, _), 0) => Some(first),
            (Self::Two(_, second), 1) => Some(second),
            (Self::Many(vals), idx) => vals.get(idx),
            _ => None,
        }
    }

    #[inline]
    fn into_first(self) -> Value {
        match self {
            Self::Zero => undefined_value(),
            Self::One(first) | Self::Two(first, _) => first,
            Self::Many(mut vals) => {
                if vals.is_empty() {
                    undefined_value()
                } else {
                    vals.swap_remove(0)
                }
            }
        }
    }

    #[inline]
    fn into_pair(self) -> (Value, Value) {
        match self {
            Self::Zero => (undefined_value(), undefined_value()),
            Self::One(first) => (first, undefined_value()),
            Self::Two(first, second) => (first, second),
            Self::Many(vals) => {
                let mut iter = vals.into_iter();
                let first = iter.next().unwrap_or_else(undefined_value);
                let second = iter.next().unwrap_or_else(undefined_value);
                (first, second)
            }
        }
    }
}

enum MethodOutcome {
    Value(Value),
    Mutate { next_receiver: Value, return_value: Value },
}

impl EvalCtx<'_> {
    pub(crate) fn eval_method_call(
        &mut self,
        object: &Expr,
        target: Option<&AssignTarget>,
        method: MethodKind,
        args: &[Expr],
        usage: ResultUsage,
        locals: &mut Vec<Value>,
    ) -> Result<Value, ControlFlow> {
        if matches!(
            method,
            MethodKind::Filter | MethodKind::Map | MethodKind::Some | MethodKind::Every
        ) {
            let resolved_steps = self.resolve_method_steps(target, locals)?;
            let receiver = match target {
                Some(target_ref) => {
                    self.read_method_target(target_ref, resolved_steps.as_deref(), locals)
                }
                None => self.eval_expr(object, locals)?,
            };
            return match &receiver {
                Value::Tuple(elems) => self.eval_array_callback_method(elems, method, args, locals),
                _ => Err(ControlFlow::Unsupported(format!(
                    "unsupported method '{}' on value",
                    method.as_str()
                ))),
            };
        }

        if let Some(AssignTarget::Var(var)) = target {
            if args.len() == 2
                && method == MethodKind::Set
                && let Some(key_ref) = self.eval_expr_ref(&args[0], locals)
                && let Some(val_ref) = self.eval_expr_ref(&args[1], locals)
                && let Some(receiver @ Value::Map(_)) = self.read_var_ref(*var, locals)
            {
                let next = fast_map_set(receiver, key_ref.clone(), val_ref.clone());
                let ret = match usage {
                    ResultUsage::Needed => next.clone(),
                    ResultUsage::Discarded => undefined_value(),
                };
                self.write_var(*var, next, locals);
                return Ok(ret);
            }
            if args.len() == 1
                && let Some(key_ref) = self.eval_expr_ref(&args[0], locals)
                && let Some(receiver) = self.read_var_ref(*var, locals)
            {
                match (receiver, method) {
                    (Value::Map(_), MethodKind::Get) => {
                        return Ok(lmap_get(receiver, key_ref)
                            .cloned()
                            .unwrap_or_else(undefined_value));
                    }
                    (Value::Map(_), MethodKind::Has) => {
                        return Ok(Value::Bool(lmap_has(receiver, key_ref)));
                    }
                    (Value::OrderedSet(_), MethodKind::Has) => {
                        return Ok(Value::Bool(lset_has(receiver, key_ref)));
                    }
                    (Value::Map(_), MethodKind::Delete) => {
                        let (next, deleted) = fast_map_delete(receiver, key_ref);
                        self.write_var(*var, next, locals);
                        return Ok(Value::Bool(deleted));
                    }
                    (Value::OrderedSet(_), MethodKind::Delete) => {
                        let (next, deleted) = lset_delete(receiver, key_ref);
                        self.write_var(*var, next, locals);
                        return Ok(Value::Bool(deleted));
                    }
                    _ => {}
                }
            }
            let pre_args = self.eval_method_args(args, locals)?;
            let fallback = undefined_value();
            let receiver = self.read_var_ref(*var, locals).unwrap_or(&fallback);
            return match eval_non_callback_method(receiver, method, pre_args, usage)? {
                MethodOutcome::Value(val) => Ok(val),
                MethodOutcome::Mutate { next_receiver, return_value } => {
                    self.write_var(*var, next_receiver, locals);
                    Ok(return_value)
                }
            };
        }

        let resolved_steps = self.resolve_method_steps(target, locals)?;
        let (receiver, pre_args) = if let Some(target_ref) = target {
            let pre_args = self.eval_method_args(args, locals)?;
            let receiver = self.read_method_target(target_ref, resolved_steps.as_deref(), locals);
            (receiver, pre_args)
        } else {
            let receiver = self.eval_expr(object, locals)?;
            let pre_args = self.eval_method_args(args, locals)?;
            (receiver, pre_args)
        };

        match eval_non_callback_method(&receiver, method, pre_args, usage)? {
            MethodOutcome::Value(val) => Ok(val),
            MethodOutcome::Mutate { next_receiver, return_value } => {
                self.write_method_target(target, resolved_steps.as_deref(), next_receiver, locals)?;
                Ok(return_value)
            }
        }
    }

    fn eval_method_args(
        &mut self,
        args: &[Expr],
        locals: &mut Vec<Value>,
    ) -> Result<PreEvalArgs, ControlFlow> {
        match args {
            [] => Ok(PreEvalArgs::Zero),
            [first] => Ok(PreEvalArgs::One(self.eval_expr(first, locals)?)),
            [first, second] => {
                let first_val = self.eval_expr(first, locals)?;
                let second_val = self.eval_expr(second, locals)?;
                Ok(PreEvalArgs::Two(first_val, second_val))
            }
            _ => {
                let mut evaluated = Vec::with_capacity(args.len());
                for arg in args {
                    evaluated.push(self.eval_expr(arg, locals)?);
                }
                Ok(PreEvalArgs::Many(evaluated))
            }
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

    fn eval_array_callback_method(
        &mut self,
        elems: &[Value],
        method: MethodKind,
        args: &[Expr],
        locals: &mut Vec<Value>,
    ) -> Result<Value, ControlFlow> {
        let Some(Expr::Arrow(arrow)) = args.first() else {
            return Err(ControlFlow::Unsupported(format!(
                "unsupported non-inline callback in {}",
                method.as_str()
            )));
        };
        match method {
            MethodKind::Filter => {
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
            MethodKind::Map => {
                let mut out = Vec::with_capacity(elems.len());
                for (index, item) in elems.iter().enumerate() {
                    let idx_val = Value::Int(i64::try_from(index).unwrap_or(i64::MAX));
                    out.push(self.eval_arrow(arrow, &[item.clone(), idx_val], locals)?);
                }
                Ok(Value::Tuple(Arc::from(out)))
            }
            MethodKind::Some => {
                for (index, item) in elems.iter().enumerate() {
                    let idx_val = Value::Int(i64::try_from(index).unwrap_or(i64::MAX));
                    let res = self.eval_arrow(arrow, &[item.clone(), idx_val], locals)?;
                    if is_truthy(&res) {
                        return Ok(Value::Bool(true));
                    }
                }
                Ok(Value::Bool(false))
            }
            MethodKind::Every => {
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
                "unsupported method '{}' on value",
                method.as_str()
            ))),
        }
    }
}

fn eval_non_callback_method(
    receiver: &Value,
    method: MethodKind,
    pre_args: PreEvalArgs,
    usage: ResultUsage,
) -> Result<MethodOutcome, ControlFlow> {
    match receiver {
        Value::Map(entries) => eval_map_method(receiver, entries, method, pre_args, usage),
        Value::OrderedSet(elems) => eval_set_method(receiver, elems, method, pre_args, usage),
        Value::Tuple(elems) => eval_array_method(receiver, elems, method, pre_args),
        Value::Str(sym) => eval_string_method(*sym, method, &pre_args),
        _ => Err(ControlFlow::Unsupported(format!(
            "unsupported method '{}' on value",
            method.as_str()
        ))),
    }
}

fn eval_map_method(
    obj: &Value,
    entries: &[(Value, Value)],
    method: MethodKind,
    pre_args: PreEvalArgs,
    usage: ResultUsage,
) -> Result<MethodOutcome, ControlFlow> {
    match method {
        MethodKind::Get => {
            let key = pre_args.get(0);
            let undef = undefined_value();
            let result =
                lmap_get(obj, key.unwrap_or(&undef)).cloned().unwrap_or_else(undefined_value);
            Ok(MethodOutcome::Value(result))
        }
        MethodKind::Has => {
            let key = pre_args.get(0);
            let undef = undefined_value();
            Ok(MethodOutcome::Value(Value::Bool(lmap_has(obj, key.unwrap_or(&undef)))))
        }
        MethodKind::Set => {
            let (key, val) = pre_args.into_pair();
            let next = fast_map_set(obj, key, val);
            let return_value = match usage {
                ResultUsage::Needed => next.clone(),
                ResultUsage::Discarded => undefined_value(),
            };
            Ok(MethodOutcome::Mutate { next_receiver: next, return_value })
        }
        MethodKind::Delete => {
            let key = pre_args.get(0);
            let undef = undefined_value();
            let (next, deleted) = fast_map_delete(obj, key.unwrap_or(&undef));
            Ok(MethodOutcome::Mutate { next_receiver: next, return_value: Value::Bool(deleted) })
        }
        MethodKind::Clear => Ok(MethodOutcome::Mutate {
            next_receiver: empty_map(),
            return_value: undefined_value(),
        }),
        MethodKind::Keys => {
            let keys: Vec<Value> = entries.iter().map(|(key, _)| key.clone()).collect();
            Ok(MethodOutcome::Value(Value::Tuple(Arc::from(keys))))
        }
        MethodKind::Values => {
            let values: Vec<Value> = entries.iter().map(|(_, val)| val.clone()).collect();
            Ok(MethodOutcome::Value(Value::Tuple(Arc::from(values))))
        }
        MethodKind::Entries => {
            let pairs: Vec<Value> = entries
                .iter()
                .map(|(key, val)| Value::Tuple(Arc::from([key.clone(), val.clone()])))
                .collect();
            Ok(MethodOutcome::Value(Value::Tuple(Arc::from(pairs))))
        }
        _ => Err(ControlFlow::Unsupported(format!(
            "unsupported method '{}' on value",
            method.as_str()
        ))),
    }
}

fn eval_set_method(
    obj: &Value,
    elems: &Arc<[Value]>,
    method: MethodKind,
    pre_args: PreEvalArgs,
    usage: ResultUsage,
) -> Result<MethodOutcome, ControlFlow> {
    match method {
        MethodKind::Has => {
            let elem = pre_args.get(0);
            let undef = undefined_value();
            Ok(MethodOutcome::Value(Value::Bool(lset_has(obj, elem.unwrap_or(&undef)))))
        }
        MethodKind::Add => {
            let elem = pre_args.into_first();
            let next = lset_add(obj, elem);
            let return_value = match usage {
                ResultUsage::Needed => next.clone(),
                ResultUsage::Discarded => undefined_value(),
            };
            Ok(MethodOutcome::Mutate { next_receiver: next, return_value })
        }
        MethodKind::Delete => {
            let elem = pre_args.get(0);
            let undef = undefined_value();
            let (next, deleted) = lset_delete(obj, elem.unwrap_or(&undef));
            Ok(MethodOutcome::Mutate { next_receiver: next, return_value: Value::Bool(deleted) })
        }
        MethodKind::Clear => Ok(MethodOutcome::Mutate {
            next_receiver: empty_set(),
            return_value: undefined_value(),
        }),
        MethodKind::Keys | MethodKind::Values => {
            Ok(MethodOutcome::Value(Value::Tuple(Arc::clone(elems))))
        }
        _ => Err(ControlFlow::Unsupported(format!(
            "unsupported method '{}' on value",
            method.as_str()
        ))),
    }
}

fn eval_array_method(
    obj: &Value,
    elems: &[Value],
    method: MethodKind,
    pre_args: PreEvalArgs,
) -> Result<MethodOutcome, ControlFlow> {
    match method {
        MethodKind::Push => {
            let current = match pre_args {
                PreEvalArgs::Zero => obj.clone(),
                PreEvalArgs::One(first) => larray_push(obj, first),
                PreEvalArgs::Two(first, second) => {
                    let mid = larray_push(obj, first);
                    larray_push(&mid, second)
                }
                PreEvalArgs::Many(vals) => {
                    let mut cur = obj.clone();
                    for val in vals {
                        cur = larray_push(&cur, val);
                    }
                    cur
                }
            };
            let new_len = if let Value::Tuple(ref next_elems) = current {
                i64::try_from(next_elems.len()).unwrap_or(i64::MAX)
            } else {
                0
            };
            Ok(MethodOutcome::Mutate { next_receiver: current, return_value: Value::Int(new_len) })
        }
        MethodKind::Pop => {
            let (next, popped) = larray_pop(obj);
            Ok(MethodOutcome::Mutate {
                next_receiver: next,
                return_value: popped.unwrap_or_else(undefined_value),
            })
        }
        MethodKind::Shift => {
            let (next, shifted) = larray_shift(obj);
            Ok(MethodOutcome::Mutate {
                next_receiver: next,
                return_value: shifted.unwrap_or_else(undefined_value),
            })
        }
        MethodKind::Includes => {
            let undef = undefined_value();
            let needle = pre_args.get(0).unwrap_or(&undef);
            Ok(MethodOutcome::Value(Value::Bool(
                elems.iter().any(|item| values_strict_eq(item, needle)),
            )))
        }
        MethodKind::IndexOf => {
            let undef = undefined_value();
            let needle = pre_args.get(0).unwrap_or(&undef);
            let pos = elems
                .iter()
                .position(|item| values_strict_eq(item, needle))
                .map_or(-1i64, |idx| i64::try_from(idx).unwrap_or(-1));
            Ok(MethodOutcome::Value(Value::Int(pos)))
        }
        MethodKind::Slice => {
            let len = elems.len();
            let start = match pre_args.get(0) {
                Some(val) => resolve_slice_index(value_to_int(val)?, len),
                None => 0,
            };
            let end = if pre_args.len() < 2 {
                len
            } else if let Some(val) = pre_args.get(1) {
                if is_undefined(val) { len } else { resolve_slice_index(value_to_int(val)?, len) }
            } else {
                len
            };
            if start >= end {
                Ok(MethodOutcome::Value(Value::Tuple(Arc::from([]))))
            } else {
                Ok(MethodOutcome::Value(Value::Tuple(Arc::from(&elems[start..end]))))
            }
        }
        _ => Err(ControlFlow::Unsupported(format!(
            "unsupported method '{}' on value",
            method.as_str()
        ))),
    }
}

fn eval_string_method(
    sym: Symbol,
    method: MethodKind,
    pre_args: &PreEvalArgs,
) -> Result<MethodOutcome, ControlFlow> {
    let undef = undefined_value();
    match method {
        MethodKind::StartsWith => {
            let prefix = value_to_js_string(pre_args.get(0).unwrap_or(&undef));
            Ok(MethodOutcome::Value(Value::Bool(sym.as_str().starts_with(&prefix))))
        }
        MethodKind::EndsWith => {
            let suffix = value_to_js_string(pre_args.get(0).unwrap_or(&undef));
            Ok(MethodOutcome::Value(Value::Bool(sym.as_str().ends_with(&suffix))))
        }
        MethodKind::Includes => {
            let needle = value_to_js_string(pre_args.get(0).unwrap_or(&undef));
            Ok(MethodOutcome::Value(Value::Bool(sym.as_str().contains(&needle))))
        }
        MethodKind::Trim => {
            let trimmed = sym.as_str().trim();
            Ok(MethodOutcome::Value(Value::str(trimmed)))
        }
        MethodKind::Slice => {
            let chars: Vec<char> = sym.as_str().chars().collect();
            let len = chars.len();
            let start = match pre_args.get(0) {
                Some(val) => resolve_slice_index(value_to_int(val)?, len),
                None => 0,
            };
            let end = if pre_args.len() < 2 {
                len
            } else if let Some(val) = pre_args.get(1) {
                if is_undefined(val) { len } else { resolve_slice_index(value_to_int(val)?, len) }
            } else {
                len
            };
            if start >= end {
                Ok(MethodOutcome::Value(Value::str("")))
            } else {
                let sliced: String = chars[start..end].iter().collect();
                Ok(MethodOutcome::Value(Value::str(&sliced)))
            }
        }
        _ => Err(ControlFlow::Unsupported(format!(
            "unsupported method '{}' on value",
            method.as_str()
        ))),
    }
}

fn resolve_slice_index(index: i64, len: usize) -> usize {
    let len_i64 = i64::try_from(len).unwrap_or(i64::MAX);
    let resolved = if index < 0 { (len_i64 + index).max(0) } else { index.min(len_i64) };
    usize::try_from(resolved).unwrap_or(0)
}
