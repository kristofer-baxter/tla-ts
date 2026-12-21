use tla_core::{Symbol, intern};

use crate::eval::{Control, Evaluator};
use crate::eval_array::{clamp_substring_index, normalize_index};
use crate::eval_builtins::encode_buffer_bytes;
use crate::heap::{JsObject, to_uint8};
use crate::value::{JsVal, ObjId, format_js_number};

impl Evaluator<'_> {
    pub(crate) fn call_method(
        &mut self,
        receiver: JsVal,
        method: Symbol,
        args: &[JsVal],
    ) -> Control {
        if let JsVal::Str(sym) = receiver {
            return self.call_string_method(sym, method, args);
        }
        let JsVal::Obj(obj_id) = receiver else {
            return Control::Throw(self.alloc_error(
                "TypeError",
                &format!("cannot call method '{method}' on {receiver}"),
            ));
        };

        if matches!(self.heap.get_obj(obj_id), JsObject::Plain { .. }) {
            let prop = match self.read_property(receiver, method) {
                Ok(v) => v,
                Err(ctrl) => return ctrl,
            };
            if !matches!(prop, JsVal::Undefined) {
                return self.call_value(prop, receiver, args);
            }
            if method.with_str(|m| m == "hasOwnProperty") {
                return self.call_plain_has_own_property(obj_id, args);
            }
        }

        let method_name = method.resolve();
        match self.heap.get_obj(obj_id) {
            JsObject::Array(_) => self.call_array_method(obj_id, method_name.as_ref(), args),
            JsObject::Bytes(_) => self.call_bytes_method(obj_id, method_name.as_ref(), args),
            JsObject::Set(_) => self.call_set_method(obj_id, method_name.as_ref(), args),
            JsObject::Map(_) => self.call_map_method(obj_id, method_name.as_ref(), args),
            JsObject::WeakMap(_) => self.call_weakmap_method(obj_id, method_name.as_ref(), args),
            JsObject::WeakSet(_) => self.call_weakset_method(obj_id, method_name.as_ref(), args),
            JsObject::Promise { .. } => {
                self.call_promise_method(obj_id, method_name.as_ref(), args)
            }
            JsObject::Closure { .. } => {
                self.call_function_method(obj_id, method_name.as_ref(), args)
            }
            _ => {
                let prop = match self.read_property(receiver, method) {
                    Ok(v) => v,
                    Err(ctrl) => return ctrl,
                };
                if matches!(prop, JsVal::Undefined) {
                    Control::Throw(
                        self.alloc_error(
                            "TypeError",
                            &format!("method '{method}' is not a function"),
                        ),
                    )
                } else {
                    self.call_value(prop, receiver, args)
                }
            }
        }
    }

    fn call_plain_has_own_property(&self, obj_id: ObjId, args: &[JsVal]) -> Control {
        let key = match args.first() {
            Some(&v) => match self.val_to_js_string(v) {
                Ok(s) => intern(&s),
                Err(ctrl) => return ctrl,
            },
            None => intern(""),
        };
        let found = match self.heap.get_obj(obj_id) {
            JsObject::Plain { props, accessors, .. } => {
                props.iter().any(|(k, _)| *k == key) || accessors.iter().any(|(k, _)| *k == key)
            }
            _ => false,
        };
        Control::Normal(JsVal::Bool(found))
    }

    fn call_set_method(&mut self, id: ObjId, method: &str, args: &[JsVal]) -> Control {
        match method {
            "has" => {
                let val = args.first().copied().unwrap_or(JsVal::Undefined);
                let found = match self.heap.get_obj(id) {
                    JsObject::Set(items) => items.iter().any(|item| item.same_value_zero(val)),
                    _ => false,
                };
                Control::Normal(JsVal::Bool(found))
            }
            "add" => {
                let val = args.first().copied().unwrap_or(JsVal::Undefined);
                if let JsObject::Set(items) = self.heap.get_obj_mut(id)
                    && !items.iter().any(|item| item.same_value_zero(val))
                {
                    items.push(val);
                }
                Control::Normal(JsVal::Obj(id))
            }
            "delete" => {
                let val = args.first().copied().unwrap_or(JsVal::Undefined);
                let removed_pos = if let JsObject::Set(items) = self.heap.get_obj_mut(id) {
                    if let Some(pos) = items.iter().position(|item| item.same_value_zero(val)) {
                        items.remove(pos);
                        Some(pos)
                    } else {
                        None
                    }
                } else {
                    None
                };
                if let Some(pos) = removed_pos {
                    self.adjust_cursors_on_remove(id, pos);
                }
                Control::Normal(JsVal::Bool(removed_pos.is_some()))
            }
            "clear" => {
                if let JsObject::Set(items) = self.heap.get_obj_mut(id) {
                    items.clear();
                }
                self.reset_cursors_on_clear(id);
                Control::Normal(JsVal::Undefined)
            }
            "values" | "keys" => {
                let items = match self.heap.get_obj(id) {
                    JsObject::Set(v) => v.clone(),
                    _ => Vec::new(),
                };
                Control::Normal(JsVal::Obj(self.heap.alloc_obj(JsObject::Array(items))))
            }
            "forEach" => {
                let cb = args.first().copied().unwrap_or(JsVal::Undefined);
                let items = match self.heap.get_obj(id) {
                    JsObject::Set(v) => v.clone(),
                    _ => Vec::new(),
                };
                for item in items {
                    match self.call_value(cb, JsVal::Undefined, &[item, item, JsVal::Obj(id)]) {
                        Control::Normal(_) => {}
                        other => return other,
                    }
                }
                Control::Normal(JsVal::Undefined)
            }
            "union" | "intersection" | "difference" | "isSubsetOf" | "isSupersetOf"
            | "isDisjointFrom" => self.call_set_algebra_method(id, method, args),
            _ => Control::Throw(
                self.alloc_error("TypeError", &format!("Set.prototype.{method} is not a function")),
            ),
        }
    }

    fn call_set_algebra_method(&mut self, id: ObjId, method: &str, args: &[JsVal]) -> Control {
        let other = args.first().copied().unwrap_or(JsVal::Undefined);
        let other_items = match self.collect_iterable(other) {
            Ok(v) => v,
            Err(ctrl) => return ctrl,
        };
        match method {
            "union" => {
                let mut items = match self.heap.get_obj(id) {
                    JsObject::Set(v) => v.clone(),
                    _ => Vec::new(),
                };
                for item in other_items {
                    if !items.iter().any(|existing| existing.same_value_zero(item)) {
                        items.push(item);
                    }
                }
                Control::Normal(JsVal::Obj(self.heap.alloc_obj(JsObject::Set(items))))
            }
            "intersection" => {
                let items: Vec<JsVal> = match self.heap.get_obj(id) {
                    JsObject::Set(v) => v
                        .iter()
                        .copied()
                        .filter(|item| other_items.iter().any(|o| o.same_value_zero(*item)))
                        .collect(),
                    _ => Vec::new(),
                };
                Control::Normal(JsVal::Obj(self.heap.alloc_obj(JsObject::Set(items))))
            }
            "difference" => {
                let items: Vec<JsVal> = match self.heap.get_obj(id) {
                    JsObject::Set(v) => v
                        .iter()
                        .copied()
                        .filter(|item| !other_items.iter().any(|o| o.same_value_zero(*item)))
                        .collect(),
                    _ => Vec::new(),
                };
                Control::Normal(JsVal::Obj(self.heap.alloc_obj(JsObject::Set(items))))
            }
            "isSubsetOf" => {
                let res = match self.heap.get_obj(id) {
                    JsObject::Set(v) => {
                        v.iter().all(|item| other_items.iter().any(|o| o.same_value_zero(*item)))
                    }
                    _ => false,
                };
                Control::Normal(JsVal::Bool(res))
            }
            "isSupersetOf" => {
                let res = match self.heap.get_obj(id) {
                    JsObject::Set(v) => {
                        other_items.iter().all(|item| v.iter().any(|o| o.same_value_zero(*item)))
                    }
                    _ => false,
                };
                Control::Normal(JsVal::Bool(res))
            }
            "isDisjointFrom" => {
                let res = match self.heap.get_obj(id) {
                    JsObject::Set(v) => {
                        !v.iter().any(|item| other_items.iter().any(|o| o.same_value_zero(*item)))
                    }
                    _ => true,
                };
                Control::Normal(JsVal::Bool(res))
            }
            _ => Control::Normal(JsVal::Undefined),
        }
    }

    fn call_map_method(&mut self, id: ObjId, method: &str, args: &[JsVal]) -> Control {
        match method {
            "has" => {
                let key = args.first().copied().unwrap_or(JsVal::Undefined);
                let found = match self.heap.get_obj(id) {
                    JsObject::Map(entries) => entries.iter().any(|(k, _)| k.same_value_zero(key)),
                    _ => false,
                };
                Control::Normal(JsVal::Bool(found))
            }
            "get" => {
                let key = args.first().copied().unwrap_or(JsVal::Undefined);
                let val = match self.heap.get_obj(id) {
                    JsObject::Map(entries) => entries
                        .iter()
                        .find(|(k, _)| k.same_value_zero(key))
                        .map_or(JsVal::Undefined, |(_, v)| *v),
                    _ => JsVal::Undefined,
                };
                Control::Normal(val)
            }
            "set" => {
                let key = args.first().copied().unwrap_or(JsVal::Undefined);
                let val = args.get(1).copied().unwrap_or(JsVal::Undefined);
                if let JsObject::Map(entries) = self.heap.get_obj_mut(id) {
                    if let Some((_, slot)) =
                        entries.iter_mut().find(|(k, _)| k.same_value_zero(key))
                    {
                        *slot = val;
                    } else {
                        entries.push((key, val));
                    }
                }
                Control::Normal(JsVal::Obj(id))
            }
            "delete" => {
                let key = args.first().copied().unwrap_or(JsVal::Undefined);
                let removed_pos = if let JsObject::Map(entries) = self.heap.get_obj_mut(id) {
                    if let Some(pos) = entries.iter().position(|(k, _)| k.same_value_zero(key)) {
                        entries.remove(pos);
                        Some(pos)
                    } else {
                        None
                    }
                } else {
                    None
                };
                if let Some(pos) = removed_pos {
                    self.adjust_cursors_on_remove(id, pos);
                }
                Control::Normal(JsVal::Bool(removed_pos.is_some()))
            }
            "clear" => {
                if let JsObject::Map(entries) = self.heap.get_obj_mut(id) {
                    entries.clear();
                }
                self.reset_cursors_on_clear(id);
                Control::Normal(JsVal::Undefined)
            }
            "keys" | "values" | "entries" | "forEach" => {
                self.call_map_iteration_method(id, method, args)
            }
            _ => Control::Throw(
                self.alloc_error("TypeError", &format!("Map.prototype.{method} is not a function")),
            ),
        }
    }

    fn call_map_iteration_method(&mut self, id: ObjId, method: &str, args: &[JsVal]) -> Control {
        match method {
            "keys" => {
                let keys: Vec<JsVal> = match self.heap.get_obj(id) {
                    JsObject::Map(entries) => entries.iter().map(|(k, _)| *k).collect(),
                    _ => Vec::new(),
                };
                Control::Normal(JsVal::Obj(self.heap.alloc_obj(JsObject::Array(keys))))
            }
            "values" => {
                let vals: Vec<JsVal> = match self.heap.get_obj(id) {
                    JsObject::Map(entries) => entries.iter().map(|(_, v)| *v).collect(),
                    _ => Vec::new(),
                };
                Control::Normal(JsVal::Obj(self.heap.alloc_obj(JsObject::Array(vals))))
            }
            "entries" => {
                let raw = match self.heap.get_obj(id) {
                    JsObject::Map(entries) => entries.clone(),
                    _ => Vec::new(),
                };
                let mut pairs = Vec::with_capacity(raw.len());
                for (k, v) in raw {
                    let pair = self.heap.alloc_obj(JsObject::Array(vec![k, v]));
                    pairs.push(JsVal::Obj(pair));
                }
                Control::Normal(JsVal::Obj(self.heap.alloc_obj(JsObject::Array(pairs))))
            }
            "forEach" => {
                let cb = args.first().copied().unwrap_or(JsVal::Undefined);
                let entries = match self.heap.get_obj(id) {
                    JsObject::Map(v) => v.clone(),
                    _ => Vec::new(),
                };
                for (k, v) in entries {
                    match self.call_value(cb, JsVal::Undefined, &[v, k, JsVal::Obj(id)]) {
                        Control::Normal(_) => {}
                        other => return other,
                    }
                }
                Control::Normal(JsVal::Undefined)
            }
            _ => Control::Normal(JsVal::Undefined),
        }
    }

    fn call_weakmap_method(&mut self, id: ObjId, method: &str, args: &[JsVal]) -> Control {
        match method {
            "has" => {
                let found = if let Some(JsVal::Obj(key_id)) = args.first()
                    && let JsObject::WeakMap(entries) = self.heap.get_obj(id)
                {
                    entries.iter().any(|(k, _)| *k == *key_id)
                } else {
                    false
                };
                Control::Normal(JsVal::Bool(found))
            }
            "get" => {
                let val = if let Some(JsVal::Obj(key_id)) = args.first()
                    && let JsObject::WeakMap(entries) = self.heap.get_obj(id)
                {
                    entries
                        .iter()
                        .find(|(k, _)| *k == *key_id)
                        .map_or(JsVal::Undefined, |(_, v)| *v)
                } else {
                    JsVal::Undefined
                };
                Control::Normal(val)
            }
            "set" => {
                let Some(JsVal::Obj(key_id)) = args.first().copied() else {
                    return Control::Throw(
                        self.alloc_error("TypeError", "Invalid value used as weak map key"),
                    );
                };
                let val = args.get(1).copied().unwrap_or(JsVal::Undefined);
                if let JsObject::WeakMap(entries) = self.heap.get_obj_mut(id) {
                    if let Some((_, slot)) = entries.iter_mut().find(|(k, _)| *k == key_id) {
                        *slot = val;
                    } else {
                        entries.push((key_id, val));
                    }
                }
                Control::Normal(JsVal::Obj(id))
            }
            "delete" => {
                let removed = if let Some(JsVal::Obj(key_id)) = args.first().copied()
                    && let JsObject::WeakMap(entries) = self.heap.get_obj_mut(id)
                {
                    if let Some(pos) = entries.iter().position(|(k, _)| *k == key_id) {
                        entries.remove(pos);
                        true
                    } else {
                        false
                    }
                } else {
                    false
                };
                Control::Normal(JsVal::Bool(removed))
            }
            _ => Control::Throw(self.alloc_error(
                "TypeError",
                &format!("WeakMap.prototype.{method} is not a function"),
            )),
        }
    }

    fn call_weakset_method(&mut self, id: ObjId, method: &str, args: &[JsVal]) -> Control {
        match method {
            "has" => {
                let found = if let Some(JsVal::Obj(key_id)) = args.first()
                    && let JsObject::WeakSet(items) = self.heap.get_obj(id)
                {
                    items.contains(key_id)
                } else {
                    false
                };
                Control::Normal(JsVal::Bool(found))
            }
            "add" => {
                let Some(JsVal::Obj(key_id)) = args.first().copied() else {
                    return Control::Throw(
                        self.alloc_error("TypeError", "Invalid value used in weak set"),
                    );
                };
                if let JsObject::WeakSet(items) = self.heap.get_obj_mut(id)
                    && !items.contains(&key_id)
                {
                    items.push(key_id);
                }
                Control::Normal(JsVal::Obj(id))
            }
            "delete" => {
                let removed = if let Some(JsVal::Obj(key_id)) = args.first().copied()
                    && let JsObject::WeakSet(items) = self.heap.get_obj_mut(id)
                {
                    if let Some(pos) = items.iter().position(|k| *k == key_id) {
                        items.remove(pos);
                        true
                    } else {
                        false
                    }
                } else {
                    false
                };
                Control::Normal(JsVal::Bool(removed))
            }
            _ => Control::Throw(self.alloc_error(
                "TypeError",
                &format!("WeakSet.prototype.{method} is not a function"),
            )),
        }
    }

    fn call_function_method(&mut self, id: ObjId, method: &str, args: &[JsVal]) -> Control {
        match method {
            "call" => {
                let this_arg = args.first().copied().unwrap_or(JsVal::Undefined);
                let rest = args.get(1..).unwrap_or(&[]);
                self.call_value(JsVal::Obj(id), this_arg, rest)
            }
            "apply" => {
                let this_arg = args.first().copied().unwrap_or(JsVal::Undefined);
                let call_args = match args.get(1) {
                    None | Some(JsVal::Undefined | JsVal::Null) => Vec::new(),
                    Some(&v) => match self.collect_iterable(v) {
                        Ok(items) => items,
                        Err(ctrl) => return ctrl,
                    },
                };
                self.call_value(JsVal::Obj(id), this_arg, &call_args)
            }
            "bind" => {
                let bound_this = args.first().copied().unwrap_or(JsVal::Undefined);
                let extra_args = args.get(1..).unwrap_or(&[]);
                if let JsObject::Closure {
                    fn_id,
                    env,
                    bound_this: prev_this,
                    bound_args: prev_args,
                    ..
                } = self.heap.get_obj(id).clone()
                {
                    let mut new_args = prev_args;
                    new_args.extend_from_slice(extra_args);
                    let bound = self.heap.alloc_obj(JsObject::Closure {
                        fn_id,
                        env,
                        bound_this: Some(prev_this.unwrap_or(bound_this)),
                        bound_args: new_args,
                        props: Vec::new(),
                        accessors: Vec::new(),
                    });
                    return Control::Normal(JsVal::Obj(bound));
                }
                Control::Normal(JsVal::Undefined)
            }
            _ => {
                let prop = match self.read_property(JsVal::Obj(id), intern(method)) {
                    Ok(v) => v,
                    Err(ctrl) => return ctrl,
                };
                if matches!(prop, JsVal::Undefined) {
                    Control::Throw(self.alloc_error(
                        "TypeError",
                        &format!("Function.prototype.{method} is not a function"),
                    ))
                } else {
                    self.call_value(prop, JsVal::Obj(id), args)
                }
            }
        }
    }

    fn call_string_method(&mut self, sym: Symbol, method: Symbol, args: &[JsVal]) -> Control {
        let text = sym.resolve();
        let method_name = method.resolve();
        match method_name.as_ref() {
            "includes" | "startsWith" | "endsWith" | "indexOf" => {
                self.call_string_search(&text, method_name.as_ref(), args)
            }
            "slice" | "substring" | "charAt" => {
                call_string_slice(&text, method_name.as_ref(), args)
            }
            "split" => {
                let sep = match self.arg_to_string_or_empty(args, 0) {
                    Ok(s) => s,
                    Err(ctrl) => return ctrl,
                };
                let parts: Vec<JsVal> = if sep.is_empty() {
                    text.chars().map(|ch| JsVal::Str(intern(&ch.to_string()))).collect()
                } else {
                    text.split(&sep).map(|p| JsVal::Str(intern(p))).collect()
                };
                Control::Normal(JsVal::Obj(self.heap.alloc_obj(JsObject::Array(parts))))
            }
            "trim" => Control::Normal(JsVal::Str(intern(text.trim()))),
            "toLowerCase" => Control::Normal(JsVal::Str(intern(&text.to_lowercase()))),
            "toUpperCase" => Control::Normal(JsVal::Str(intern(&text.to_uppercase()))),
            "replace" | "replaceAll" => {
                let from = match self.arg_to_string_or_empty(args, 0) {
                    Ok(s) => s,
                    Err(ctrl) => return ctrl,
                };
                let to = match self.arg_to_string_or_empty(args, 1) {
                    Ok(s) => s,
                    Err(ctrl) => return ctrl,
                };
                let out = if method_name.as_ref() == "replace" {
                    text.replacen(&from, &to, 1)
                } else {
                    text.replace(&from, &to)
                };
                Control::Normal(JsVal::Str(intern(&out)))
            }
            "repeat" => {
                let count = args.first().map_or(0.0, |v| v.to_number());
                #[expect(
                    clippy::cast_possible_truncation,
                    reason = "value is range-checked or bit-masked before narrowing cast"
                )]
                #[expect(
                    clippy::cast_sign_loss,
                    reason = "value is checked non-negative before unsigned cast"
                )]
                let n = if count > 0.0 && count.is_finite() { count as usize } else { 0 };
                Control::Normal(JsVal::Str(intern(&text.repeat(n))))
            }
            _ => Control::Throw(self.alloc_error(
                "TypeError",
                &format!("String.prototype.{method_name} is not a function"),
            )),
        }
    }

    fn arg_to_string_or_empty(&self, args: &[JsVal], index: usize) -> Result<String, Control> {
        match args.get(index) {
            Some(&v) => self.val_to_js_string(v),
            None => Ok(String::new()),
        }
    }

    fn call_string_search(&self, text: &str, method: &str, args: &[JsVal]) -> Control {
        match method {
            "includes" => match self.arg_to_string_or_empty(args, 0) {
                Ok(needle) => Control::Normal(JsVal::Bool(text.contains(&needle))),
                Err(ctrl) => ctrl,
            },
            "startsWith" => match self.arg_to_string_or_empty(args, 0) {
                Ok(needle) => Control::Normal(JsVal::Bool(text.starts_with(&needle))),
                Err(ctrl) => ctrl,
            },
            "endsWith" => match self.arg_to_string_or_empty(args, 0) {
                Ok(needle) => Control::Normal(JsVal::Bool(text.ends_with(&needle))),
                Err(ctrl) => ctrl,
            },
            "indexOf" => {
                let needle = match args.first() {
                    Some(&v) => match self.val_to_js_string(v) {
                        Ok(s) => s,
                        Err(ctrl) => return ctrl,
                    },
                    None => String::from("undefined"),
                };
                let units: Vec<u16> = text.encode_utf16().collect();
                let needle_units: Vec<u16> = needle.encode_utf16().collect();
                let from_idx = clamp_substring_index(args.get(1).copied(), units.len(), 0);
                #[expect(
                    clippy::cast_precision_loss,
                    reason = "ECMAScript Number is IEEE-754 f64; integer-to-f64 conversion matches JS semantics"
                )]
                let pos = if needle_units.is_empty() {
                    from_idx as f64
                } else if needle_units.len() > units.len().saturating_sub(from_idx) {
                    -1.0
                } else {
                    units[from_idx..]
                        .windows(needle_units.len())
                        .position(|window| window == needle_units.as_slice())
                        .map_or(-1.0, |offset| (from_idx + offset) as f64)
                };
                Control::Normal(JsVal::Num(pos))
            }
            _ => Control::Normal(JsVal::Undefined),
        }
    }

    pub(crate) fn require_object_coercible(
        &mut self,
        val: JsVal,
        context: &str,
    ) -> Result<(), Control> {
        if matches!(val, JsVal::Null | JsVal::Undefined) {
            let label = if matches!(val, JsVal::Null) { "null" } else { "undefined" };
            return Err(Control::Throw(
                self.alloc_error("TypeError", &format!("Cannot {context} of {label}")),
            ));
        }
        Ok(())
    }

    pub(crate) fn val_to_js_string(&self, val: JsVal) -> Result<String, Control> {
        self.val_to_js_string_inner(val, 0)
    }

    fn val_to_js_string_inner(&self, val: JsVal, depth: usize) -> Result<String, Control> {
        match val {
            JsVal::Random(_) => Err(Control::EngineError(String::from(
                "cannot convert symbolic Math.random() value to string",
            ))),
            JsVal::Obj(id) => {
                if depth > 16 {
                    return Ok(String::from("[object Object]"));
                }
                match self.heap.get_obj(id) {
                    JsObject::Array(items) => {
                        let mut parts = Vec::with_capacity(items.len());
                        for &item in items {
                            if matches!(item, JsVal::Null | JsVal::Undefined) {
                                parts.push(String::new());
                            } else {
                                parts.push(self.val_to_js_string_inner(item, depth + 1)?);
                            }
                        }
                        Ok(parts.join(","))
                    }
                    JsObject::Bytes(bytes) => Ok(String::from_utf8_lossy(bytes).into_owned()),
                    JsObject::Error { name, message } => {
                        let msg = message.resolve();
                        if msg.is_empty() {
                            Ok(name.resolve().to_string())
                        } else {
                            Ok(format!("{}: {msg}", name.resolve()))
                        }
                    }
                    JsObject::Url { href, .. } => Ok(href.resolve().to_string()),
                    JsObject::Closure { .. } => Ok(String::from("function () { [native code] }")),
                    JsObject::Map(_) => Ok(String::from("[object Map]")),
                    JsObject::Set(_) => Ok(String::from("[object Set]")),
                    JsObject::WeakMap(_) => Ok(String::from("[object WeakMap]")),
                    JsObject::WeakSet(_) => Ok(String::from("[object WeakSet]")),
                    JsObject::Promise { .. } => Ok(String::from("[object Promise]")),
                    JsObject::Plain { .. } => Ok(String::from("[object Object]")),
                }
            }
            other => Ok(other.to_primitive_string()),
        }
    }

    fn adjust_cursors_on_remove(&mut self, id: ObjId, removed_pos: usize) {
        for (cursor_id, cursor_idx) in &mut self.active_cursors {
            if *cursor_id == id && removed_pos < *cursor_idx {
                *cursor_idx -= 1;
            }
        }
    }

    fn reset_cursors_on_clear(&mut self, id: ObjId) {
        for (cursor_id, cursor_idx) in &mut self.active_cursors {
            if *cursor_id == id {
                *cursor_idx = 0;
            }
        }
    }

    pub(crate) fn build_bytes_from_arg(&mut self, arg: Option<JsVal>) -> Result<Vec<u8>, Control> {
        let Some(val) = arg else {
            return Ok(Vec::new());
        };
        match val {
            JsVal::Undefined | JsVal::Null => Ok(Vec::new()),
            JsVal::Num(n) => {
                #[expect(
                    clippy::cast_possible_truncation,
                    reason = "value is range-checked or bit-masked before narrowing cast"
                )]
                #[expect(
                    clippy::cast_sign_loss,
                    reason = "value is checked non-negative before unsigned cast"
                )]
                let len = if n.is_finite() && n > 0.0 { n as usize } else { 0 };
                Ok(vec![0u8; len])
            }
            JsVal::Obj(id) => {
                if let JsObject::Bytes(src) = self.heap.get_obj(id) {
                    return Ok(src.clone());
                }
                let items = self.collect_iterable(val)?;
                Ok(items.into_iter().map(|item| to_uint8(item.to_number())).collect())
            }
            other => {
                let items = self.collect_iterable(other)?;
                Ok(items.into_iter().map(|item| to_uint8(item.to_number())).collect())
            }
        }
    }

    fn call_bytes_method(&mut self, id: ObjId, method: &str, args: &[JsVal]) -> Control {
        match method {
            "toString" => {
                let encoding = match args.first() {
                    Some(&enc_val) if !matches!(enc_val, JsVal::Undefined) => {
                        match self.val_to_js_string(enc_val) {
                            Ok(s) => s,
                            Err(ctrl) => return ctrl,
                        }
                    }
                    _ => String::from("utf8"),
                };
                let encoded = match self.heap.get_obj(id) {
                    JsObject::Bytes(bytes) => encode_buffer_bytes(bytes, &encoding),
                    _ => String::new(),
                };
                Control::Normal(JsVal::Str(intern(&encoded)))
            }
            "slice" | "subarray" => {
                let sliced = match self.heap.get_obj(id) {
                    JsObject::Bytes(bytes) => {
                        let len = bytes.len();
                        let start = normalize_index(args.first().copied(), len, 0);
                        let end = normalize_index(args.get(1).copied(), len, len);
                        if start < end { bytes[start..end].to_vec() } else { Vec::new() }
                    }
                    _ => Vec::new(),
                };
                Control::Normal(JsVal::Obj(self.heap.alloc_obj(JsObject::Bytes(sliced))))
            }
            "equals" => {
                let equal = match (self.heap.get_obj(id), args.first()) {
                    (JsObject::Bytes(lhs), Some(JsVal::Obj(other_id))) => {
                        matches!(self.heap.get_obj(*other_id), JsObject::Bytes(rhs) if lhs == rhs)
                    }
                    _ => false,
                };
                Control::Normal(JsVal::Bool(equal))
            }
            "fill" => {
                let fill_byte = to_uint8(args.first().map_or(0.0, |v| v.to_number()));
                if let JsObject::Bytes(bytes) = self.heap.get_obj_mut(id) {
                    bytes.fill(fill_byte);
                }
                Control::Normal(JsVal::Obj(id))
            }
            "set" => self.call_bytes_set(id, args),
            "at" => self.call_bytes_at(id, args),
            "indexOf" => {
                let target = to_uint8(args.first().map_or(0.0, |v| v.to_number()));
                let found = match self.heap.get_obj(id) {
                    JsObject::Bytes(bytes) => bytes.iter().position(|&b| b == target),
                    _ => None,
                };
                #[expect(
                    clippy::cast_precision_loss,
                    reason = "ECMAScript Number is IEEE-754 f64; integer-to-f64 conversion matches JS semantics"
                )]
                Control::Normal(JsVal::Num(found.map_or(-1.0, |pos| pos as f64)))
            }
            "includes" => {
                let target = to_uint8(args.first().map_or(0.0, |v| v.to_number()));
                let found = match self.heap.get_obj(id) {
                    JsObject::Bytes(bytes) => bytes.contains(&target),
                    _ => false,
                };
                Control::Normal(JsVal::Bool(found))
            }
            _ => Control::Throw(self.alloc_error(
                "TypeError",
                &format!("Uint8Array.prototype.{method} is not a function"),
            )),
        }
    }

    fn call_bytes_set(&mut self, id: ObjId, args: &[JsVal]) -> Control {
        let src = match self.build_bytes_from_arg(args.first().copied()) {
            Ok(v) => v,
            Err(ctrl) => return ctrl,
        };
        let offset_num = args.get(1).map_or(0.0, |v| v.to_number());
        #[expect(
            clippy::cast_possible_truncation,
            reason = "value is range-checked or bit-masked before narrowing cast"
        )]
        #[expect(
            clippy::cast_sign_loss,
            reason = "value is checked non-negative before unsigned cast"
        )]
        let offset =
            if offset_num.is_finite() && offset_num > 0.0 { offset_num as usize } else { 0 };
        if let JsObject::Bytes(bytes) = self.heap.get_obj_mut(id) {
            for (idx, byte) in src.into_iter().enumerate() {
                if let Some(slot) = bytes.get_mut(offset + idx) {
                    *slot = byte;
                } else {
                    break;
                }
            }
        }
        Control::Normal(JsVal::Undefined)
    }

    fn call_bytes_at(&self, id: ObjId, args: &[JsVal]) -> Control {
        let raw_idx = args.first().map_or(0.0, |v| v.to_number());
        let res = match self.heap.get_obj(id) {
            JsObject::Bytes(bytes) if raw_idx.is_finite() => {
                #[expect(
                    clippy::cast_possible_truncation,
                    reason = "value is range-checked or bit-masked before narrowing cast"
                )]
                let idx = raw_idx.trunc() as isize;
                #[expect(
                    clippy::cast_possible_wrap,
                    reason = "length/index fits within signed range for JS negative-index arithmetic"
                )]
                let len = bytes.len() as isize;
                let actual = if idx < 0 { len + idx } else { idx };
                if actual >= 0 && actual < len {
                    #[expect(
                        clippy::cast_sign_loss,
                        reason = "value is checked non-negative before unsigned cast"
                    )]
                    JsVal::Num(f64::from(bytes[actual as usize]))
                } else {
                    JsVal::Undefined
                }
            }
            _ => JsVal::Undefined,
        };
        Control::Normal(res)
    }

    pub(crate) fn collect_iterable(&mut self, val: JsVal) -> Result<Vec<JsVal>, Control> {
        match val {
            JsVal::Obj(id) => match self.heap.get_obj(id).clone() {
                JsObject::Array(items) | JsObject::Set(items) => Ok(items),
                JsObject::Bytes(bytes) => {
                    Ok(bytes.into_iter().map(|byte| JsVal::Num(f64::from(byte))).collect())
                }
                JsObject::Map(entries) => {
                    let mut pairs = Vec::with_capacity(entries.len());
                    for (k, v) in entries {
                        let pair = self.heap.alloc_obj(JsObject::Array(vec![k, v]));
                        pairs.push(JsVal::Obj(pair));
                    }
                    Ok(pairs)
                }
                _ => Err(Control::Throw(self.alloc_error("TypeError", "value is not iterable"))),
            },
            JsVal::Str(sym) => {
                Ok(sym.with_str(|s| {
                    s.chars().map(|ch| JsVal::Str(intern(&ch.to_string()))).collect()
                }))
            }
            _ => Err(Control::Throw(self.alloc_error("TypeError", "value is not iterable"))),
        }
    }

    pub(crate) fn collect_object_keys(&self, val: JsVal) -> Vec<Symbol> {
        match val {
            JsVal::Obj(id) => match self.heap.get_obj(id) {
                JsObject::Plain { props, accessors, .. }
                | JsObject::Closure { props, accessors, .. } => {
                    let mut keys: Vec<Symbol> = props.iter().map(|(k, _)| *k).collect();
                    for (k, _) in accessors {
                        if !keys.contains(k) {
                            keys.push(*k);
                        }
                    }
                    keys
                }
                JsObject::Array(items) => (0..items.len())
                    .map(|i| {
                        #[expect(
                            clippy::cast_precision_loss,
                            reason = "ECMAScript Number is IEEE-754 f64; integer-to-f64 conversion matches JS semantics"
                        )]
                        intern(&format_js_number(i as f64))
                    })
                    .collect(),
                JsObject::Bytes(bytes) => (0..bytes.len())
                    .map(|i| {
                        #[expect(
                            clippy::cast_precision_loss,
                            reason = "ECMAScript Number is IEEE-754 f64; integer-to-f64 conversion matches JS semantics"
                        )]
                        intern(&format_js_number(i as f64))
                    })
                    .collect(),
                _ => Vec::new(),
            },
            _ => Vec::new(),
        }
    }
}

fn call_string_slice(text: &str, method: &str, args: &[JsVal]) -> Control {
    let units: Vec<u16> = text.encode_utf16().collect();
    let len = units.len();
    let out = match method {
        "slice" => {
            let start = normalize_index(args.first().copied(), len, 0);
            let end = normalize_index(args.get(1).copied(), len, len);
            if start < end { String::from_utf16_lossy(&units[start..end]) } else { String::new() }
        }
        "substring" => {
            let a = clamp_substring_index(args.first().copied(), len, 0);
            let b = clamp_substring_index(args.get(1).copied(), len, len);
            let (start, end) = if a <= b { (a, b) } else { (b, a) };
            String::from_utf16_lossy(&units[start..end])
        }
        "charAt" => {
            let idx = args.first().map_or(0.0, |v| v.to_number());
            #[expect(
                clippy::cast_possible_truncation,
                reason = "value is range-checked or bit-masked before narrowing cast"
            )]
            #[expect(
                clippy::cast_sign_loss,
                reason = "value is checked non-negative before unsigned cast"
            )]
            if idx.is_nan() {
                units.first().map_or_else(String::new, |&u| String::from_utf16_lossy(&[u]))
            } else if idx >= 0.0 && idx.is_finite() {
                units
                    .get(idx.trunc() as usize)
                    .map_or_else(String::new, |&u| String::from_utf16_lossy(&[u]))
            } else {
                String::new()
            }
        }
        _ => String::new(),
    };
    Control::Normal(JsVal::Str(intern(&out)))
}
