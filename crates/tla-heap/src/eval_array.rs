use tla_core::intern;

use crate::eval::{Control, Evaluator};
use crate::heap::JsObject;
use crate::value::{JsVal, ObjId};

impl Evaluator<'_> {
    pub(crate) fn call_array_method(&mut self, id: ObjId, method: &str, args: &[JsVal]) -> Control {
        match method {
            "push" | "pop" | "shift" | "unshift" | "reverse" | "splice" | "sort" => {
                self.call_array_mutator(id, method, args)
            }
            "includes" | "indexOf" | "at" | "slice" | "concat" | "join" | "toArray" | "values" => {
                self.call_array_accessor(id, method, args)
            }
            "map" | "filter" | "every" | "some" | "find" | "findIndex" | "forEach" | "reduce" => {
                self.call_array_iteration(id, method, args)
            }
            _ => {
                Control::Throw(self.alloc_error(
                    "TypeError",
                    &format!("Array.prototype.{method} is not a function"),
                ))
            }
        }
    }

    fn call_array_mutator(&mut self, id: ObjId, method: &str, args: &[JsVal]) -> Control {
        match method {
            "push" => {
                if let JsObject::Array(items) = self.heap.get_obj_mut(id) {
                    items.extend_from_slice(args);
                    #[expect(
                        clippy::cast_precision_loss,
                        reason = "ECMAScript Number is IEEE-754 f64; integer-to-f64 conversion matches JS semantics"
                    )]
                    return Control::Normal(JsVal::Num(items.len() as f64));
                }
                Control::Normal(JsVal::Undefined)
            }
            "pop" => {
                if let JsObject::Array(items) = self.heap.get_obj_mut(id) {
                    return Control::Normal(items.pop().unwrap_or(JsVal::Undefined));
                }
                Control::Normal(JsVal::Undefined)
            }
            "shift" => {
                if let JsObject::Array(items) = self.heap.get_obj_mut(id) {
                    if items.is_empty() {
                        return Control::Normal(JsVal::Undefined);
                    }
                    return Control::Normal(items.remove(0));
                }
                Control::Normal(JsVal::Undefined)
            }
            "unshift" => {
                if let JsObject::Array(items) = self.heap.get_obj_mut(id) {
                    for (idx, &val) in args.iter().enumerate() {
                        items.insert(idx, val);
                    }
                    #[expect(
                        clippy::cast_precision_loss,
                        reason = "ECMAScript Number is IEEE-754 f64; integer-to-f64 conversion matches JS semantics"
                    )]
                    return Control::Normal(JsVal::Num(items.len() as f64));
                }
                Control::Normal(JsVal::Undefined)
            }
            "reverse" => {
                if let JsObject::Array(items) = self.heap.get_obj_mut(id) {
                    items.reverse();
                }
                Control::Normal(JsVal::Obj(id))
            }
            "splice" => self.call_array_splice(id, args),
            "sort" => self.call_array_sort(id, args),
            _ => Control::Normal(JsVal::Undefined),
        }
    }

    fn call_array_splice(&mut self, id: ObjId, args: &[JsVal]) -> Control {
        let removed = if let JsObject::Array(items) = self.heap.get_obj_mut(id) {
            let len = items.len();
            let start = normalize_index(args.first().copied(), len, 0);
            let delete_count = match args.get(1) {
                None => len.saturating_sub(start),
                Some(v) => {
                    let n = v.to_number();
                    if n <= 0.0 || n.is_nan() {
                        0
                    } else {
                        #[expect(
                            clippy::cast_possible_truncation,
                            reason = "value is range-checked or bit-masked before narrowing cast"
                        )]
                        #[expect(
                            clippy::cast_sign_loss,
                            reason = "value is checked non-negative before unsigned cast"
                        )]
                        (n as usize).min(len.saturating_sub(start))
                    }
                }
            };
            let insert_items = args.get(2..).unwrap_or(&[]);
            items.splice(start..start + delete_count, insert_items.iter().copied()).collect()
        } else {
            Vec::new()
        };
        Control::Normal(JsVal::Obj(self.heap.alloc_obj(JsObject::Array(removed))))
    }

    fn call_array_sort(&mut self, id: ObjId, args: &[JsVal]) -> Control {
        let mut items = match self.heap.get_obj(id) {
            JsObject::Array(v) => v.clone(),
            _ => Vec::new(),
        };
        if let Some(&cmp) = args.first()
            && !matches!(cmp, JsVal::Undefined)
        {
            for i in 1..items.len() {
                let mut j = i;
                while j > 0 {
                    let res =
                        match self.call_value(cmp, JsVal::Undefined, &[items[j - 1], items[j]]) {
                            Control::Normal(v) => v.to_number(),
                            other => return other,
                        };
                    if res > 0.0 {
                        items.swap(j - 1, j);
                        j -= 1;
                    } else {
                        break;
                    }
                }
            }
        } else {
            let mut keyed = Vec::with_capacity(items.len());
            for v in items {
                match self.val_to_js_string(v) {
                    Ok(s) => keyed.push((s, v)),
                    Err(ctrl) => return ctrl,
                }
            }
            keyed.sort_by(|(a, _), (b, _)| a.cmp(b));
            items = keyed.into_iter().map(|(_, v)| v).collect();
        }
        if let JsObject::Array(slot) = self.heap.get_obj_mut(id) {
            *slot = items;
        }
        Control::Normal(JsVal::Obj(id))
    }

    fn call_array_accessor(&mut self, id: ObjId, method: &str, args: &[JsVal]) -> Control {
        match method {
            "includes" => {
                let target = args.first().copied().unwrap_or(JsVal::Undefined);
                let found = match self.heap.get_obj(id) {
                    JsObject::Array(items) => items.iter().any(|v| v.same_value_zero(target)),
                    _ => false,
                };
                Control::Normal(JsVal::Bool(found))
            }
            "indexOf" => {
                let target = args.first().copied().unwrap_or(JsVal::Undefined);
                let pos = match self.heap.get_obj(id) {
                    JsObject::Array(items) => items.iter().position(|v| v.strict_eq(target)),
                    _ => None,
                };
                #[expect(
                    clippy::cast_precision_loss,
                    reason = "ECMAScript Number is IEEE-754 f64; integer-to-f64 conversion matches JS semantics"
                )]
                Control::Normal(JsVal::Num(pos.map_or(-1.0, |i| i as f64)))
            }
            "slice" => {
                let JsObject::Array(items) = self.heap.get_obj(id) else {
                    return Control::Normal(JsVal::Undefined);
                };
                let len = items.len();
                let start = normalize_index(args.first().copied(), len, 0);
                let end = normalize_index(args.get(1).copied(), len, len);
                let sliced = if start < end { items[start..end].to_vec() } else { Vec::new() };
                Control::Normal(JsVal::Obj(self.heap.alloc_obj(JsObject::Array(sliced))))
            }
            "concat" => {
                let mut combined = match self.heap.get_obj(id) {
                    JsObject::Array(items) => items.clone(),
                    _ => Vec::new(),
                };
                for &arg in args {
                    if let JsVal::Obj(other_id) = arg
                        && let JsObject::Array(other_items) = self.heap.get_obj(other_id)
                    {
                        combined.extend_from_slice(other_items);
                    } else {
                        combined.push(arg);
                    }
                }
                Control::Normal(JsVal::Obj(self.heap.alloc_obj(JsObject::Array(combined))))
            }
            "join" => self.call_array_join(id, args),
            "toArray" | "values" => {
                let items = match self.heap.get_obj(id) {
                    JsObject::Array(v) => v.clone(),
                    _ => Vec::new(),
                };
                Control::Normal(JsVal::Obj(self.heap.alloc_obj(JsObject::Array(items))))
            }
            "at" => {
                let JsObject::Array(items) = self.heap.get_obj(id) else {
                    return Control::Normal(JsVal::Undefined);
                };
                let raw = args.first().map_or(0.0, |v| v.to_number());
                #[expect(
                    clippy::cast_possible_truncation,
                    reason = "value is range-checked or bit-masked before narrowing cast"
                )]
                let idx = raw as isize;
                let resolved = if idx < 0 {
                    items.len().checked_add_signed(idx)
                } else {
                    usize::try_from(idx).ok()
                };
                Control::Normal(
                    resolved.and_then(|i| items.get(i).copied()).unwrap_or(JsVal::Undefined),
                )
            }
            _ => Control::Normal(JsVal::Undefined),
        }
    }

    fn call_array_join(&self, id: ObjId, args: &[JsVal]) -> Control {
        let sep = match args.first().filter(|v| !matches!(v, JsVal::Undefined)) {
            Some(&v) => match self.val_to_js_string(v) {
                Ok(s) => s,
                Err(ctrl) => return ctrl,
            },
            None => String::from(","),
        };
        let items = match self.heap.get_obj(id) {
            JsObject::Array(v) => v.clone(),
            _ => Vec::new(),
        };
        let mut parts = Vec::with_capacity(items.len());
        for v in items {
            if matches!(v, JsVal::Null | JsVal::Undefined) {
                parts.push(String::new());
            } else {
                match self.val_to_js_string(v) {
                    Ok(s) => parts.push(s),
                    Err(ctrl) => return ctrl,
                }
            }
        }
        Control::Normal(JsVal::Str(intern(&parts.join(&sep))))
    }

    fn call_array_iteration(&mut self, id: ObjId, method: &str, args: &[JsVal]) -> Control {
        let cb = args.first().copied().unwrap_or(JsVal::Undefined);
        let items = match self.heap.get_obj(id) {
            JsObject::Array(v) => v.clone(),
            _ => Vec::new(),
        };
        match method {
            "map" => {
                let mut out = Vec::with_capacity(items.len());
                for (idx, item) in items.into_iter().enumerate() {
                    #[expect(
                        clippy::cast_precision_loss,
                        reason = "ECMAScript Number is IEEE-754 f64; integer-to-f64 conversion matches JS semantics"
                    )]
                    let idx_val = JsVal::Num(idx as f64);
                    match self.call_value(cb, JsVal::Undefined, &[item, idx_val, JsVal::Obj(id)]) {
                        Control::Normal(v) => out.push(v),
                        other => return other,
                    }
                }
                Control::Normal(JsVal::Obj(self.heap.alloc_obj(JsObject::Array(out))))
            }
            "filter" => {
                let mut out = Vec::new();
                for (idx, item) in items.into_iter().enumerate() {
                    #[expect(
                        clippy::cast_precision_loss,
                        reason = "ECMAScript Number is IEEE-754 f64; integer-to-f64 conversion matches JS semantics"
                    )]
                    let idx_val = JsVal::Num(idx as f64);
                    match self.call_value(cb, JsVal::Undefined, &[item, idx_val, JsVal::Obj(id)]) {
                        Control::Normal(v) => {
                            if v.is_truthy() {
                                out.push(item);
                            }
                        }
                        other => return other,
                    }
                }
                Control::Normal(JsVal::Obj(self.heap.alloc_obj(JsObject::Array(out))))
            }
            "every" => self.call_array_predicate(id, cb, &items, false, JsVal::Bool(true)),
            "some" => self.call_array_predicate(id, cb, &items, true, JsVal::Bool(false)),
            "find" => self.call_array_find(id, cb, &items, false),
            "findIndex" => self.call_array_find(id, cb, &items, true),
            "forEach" => {
                for (idx, item) in items.into_iter().enumerate() {
                    #[expect(
                        clippy::cast_precision_loss,
                        reason = "ECMAScript Number is IEEE-754 f64; integer-to-f64 conversion matches JS semantics"
                    )]
                    let idx_val = JsVal::Num(idx as f64);
                    match self.call_value(cb, JsVal::Undefined, &[item, idx_val, JsVal::Obj(id)]) {
                        Control::Normal(_) => {}
                        other => return other,
                    }
                }
                Control::Normal(JsVal::Undefined)
            }
            "reduce" => self.call_array_reduce(id, cb, &items, args.get(1).copied()),
            _ => Control::Normal(JsVal::Undefined),
        }
    }

    fn call_array_predicate(
        &mut self,
        id: ObjId,
        cb: JsVal,
        items: &[JsVal],
        short_circuit_on: bool,
        fallback: JsVal,
    ) -> Control {
        for (idx, &item) in items.iter().enumerate() {
            #[expect(
                clippy::cast_precision_loss,
                reason = "ECMAScript Number is IEEE-754 f64; integer-to-f64 conversion matches JS semantics"
            )]
            let idx_val = JsVal::Num(idx as f64);
            match self.call_value(cb, JsVal::Undefined, &[item, idx_val, JsVal::Obj(id)]) {
                Control::Normal(v) => {
                    if v.is_truthy() == short_circuit_on {
                        return Control::Normal(JsVal::Bool(short_circuit_on));
                    }
                }
                other => return other,
            }
        }
        Control::Normal(fallback)
    }

    fn call_array_find(
        &mut self,
        id: ObjId,
        cb: JsVal,
        items: &[JsVal],
        return_index: bool,
    ) -> Control {
        for (idx, &item) in items.iter().enumerate() {
            #[expect(
                clippy::cast_precision_loss,
                reason = "ECMAScript Number is IEEE-754 f64; integer-to-f64 conversion matches JS semantics"
            )]
            let idx_val = JsVal::Num(idx as f64);
            match self.call_value(cb, JsVal::Undefined, &[item, idx_val, JsVal::Obj(id)]) {
                Control::Normal(v) => {
                    if v.is_truthy() {
                        return Control::Normal(if return_index { idx_val } else { item });
                    }
                }
                other => return other,
            }
        }
        Control::Normal(if return_index { JsVal::Num(-1.0) } else { JsVal::Undefined })
    }

    fn call_array_reduce(
        &mut self,
        id: ObjId,
        cb: JsVal,
        items: &[JsVal],
        initial: Option<JsVal>,
    ) -> Control {
        let (mut acc, start_idx) = if let Some(init) = initial {
            (init, 0usize)
        } else if let Some(&first) = items.first() {
            (first, 1usize)
        } else {
            return Control::Throw(
                self.alloc_error("TypeError", "Reduce of empty array with no initial value"),
            );
        };
        for (idx, &item) in items.iter().enumerate().skip(start_idx) {
            #[expect(
                clippy::cast_precision_loss,
                reason = "ECMAScript Number is IEEE-754 f64; integer-to-f64 conversion matches JS semantics"
            )]
            let idx_val = JsVal::Num(idx as f64);
            match self.call_value(cb, JsVal::Undefined, &[acc, item, idx_val, JsVal::Obj(id)]) {
                Control::Normal(v) => acc = v,
                other => return other,
            }
        }
        Control::Normal(acc)
    }
}

pub(crate) fn clamp_substring_index(arg: Option<JsVal>, len: usize, default: usize) -> usize {
    let Some(val) = arg else {
        return default;
    };
    if matches!(val, JsVal::Undefined) {
        return default;
    }
    let n = val.to_number();
    if n.is_nan() || n <= 0.0 {
        0
    } else if !n.is_finite() {
        len
    } else {
        #[expect(
            clippy::cast_possible_truncation,
            reason = "value is range-checked or bit-masked before narrowing cast"
        )]
        #[expect(
            clippy::cast_sign_loss,
            reason = "value is checked non-negative before unsigned cast"
        )]
        (n.trunc() as usize).min(len)
    }
}

pub(crate) fn normalize_index(arg: Option<JsVal>, len: usize, default: usize) -> usize {
    let Some(val) = arg else {
        return default;
    };
    if matches!(val, JsVal::Undefined) {
        return default;
    }
    let n = val.to_number();
    if n.is_nan() {
        return 0;
    }
    if n < 0.0 {
        #[expect(
            clippy::cast_possible_truncation,
            reason = "value is range-checked or bit-masked before narrowing cast"
        )]
        let offset = n as isize;
        len.saturating_add_signed(offset)
    } else {
        #[expect(
            clippy::cast_possible_truncation,
            reason = "value is range-checked or bit-masked before narrowing cast"
        )]
        #[expect(
            clippy::cast_sign_loss,
            reason = "value is checked non-negative before unsigned cast"
        )]
        (n as usize).min(len)
    }
}
