use tla_core::{Symbol, intern};

use crate::eval::{
    Control, Evaluator, FN_PROMISE_ALL_FULFILL, FN_PROMISE_ALL_REJECT, FN_PROMISE_REJECT,
    FN_PROMISE_RESOLVE,
};
use crate::heap::{JsObject, Microtask, PromiseReaction, PromiseState, Timer, to_uint8};
use crate::value::{JsVal, ObjId};

impl Evaluator<'_> {
    pub(crate) fn construct_builtin(&mut self, name: Symbol, args: &[JsVal]) -> Option<Control> {
        let text = name.resolve();
        match text.as_ref() {
            "Set" => Some(self.construct_set(args)),
            "Map" => Some(self.construct_map(args)),
            "WeakMap" => Some(self.construct_weakmap(args)),
            "WeakSet" => Some(self.construct_weakset(args)),
            "Error" | "TypeError" | "RangeError" | "ReferenceError" => {
                let msg = match args.first() {
                    Some(&v) => match self.val_to_js_string(v) {
                        Ok(s) => s,
                        Err(ctrl) => return Some(ctrl),
                    },
                    None => String::new(),
                };
                Some(Control::Normal(self.alloc_error(text.as_ref(), &msg)))
            }
            "URL" => Some(self.construct_url(args)),
            "Uint8Array" => {
                let bytes = match self.build_bytes_from_arg(args.first().copied()) {
                    Ok(v) => v,
                    Err(ctrl) => return Some(ctrl),
                };
                Some(Control::Normal(JsVal::Obj(self.heap.alloc_obj(JsObject::Bytes(bytes)))))
            }
            "Promise" => Some(self.construct_promise(args)),
            "Array" => Some(self.construct_array(args)),
            _ => None,
        }
    }

    fn construct_set(&mut self, args: &[JsVal]) -> Control {
        let mut items = Vec::new();
        if let Some(&init) = args.first()
            && !matches!(init, JsVal::Undefined | JsVal::Null)
        {
            let iter_items = match self.collect_iterable(init) {
                Ok(v) => v,
                Err(ctrl) => return ctrl,
            };
            for item in iter_items {
                if !items.iter().any(|existing: &JsVal| existing.same_value_zero(item)) {
                    items.push(item);
                }
            }
        }
        Control::Normal(JsVal::Obj(self.heap.alloc_obj(JsObject::Set(items))))
    }

    fn construct_map(&mut self, args: &[JsVal]) -> Control {
        let mut entries: Vec<(JsVal, JsVal)> = Vec::new();
        if let Some(&init) = args.first()
            && !matches!(init, JsVal::Undefined | JsVal::Null)
        {
            let iter_pairs = match self.collect_iterable(init) {
                Ok(v) => v,
                Err(ctrl) => return ctrl,
            };
            for pair in iter_pairs {
                let pair_items = match self.collect_iterable(pair) {
                    Ok(v) => v,
                    Err(ctrl) => return ctrl,
                };
                let key = pair_items.first().copied().unwrap_or(JsVal::Undefined);
                let val = pair_items.get(1).copied().unwrap_or(JsVal::Undefined);
                if let Some((_, slot)) = entries.iter_mut().find(|(k, _)| k.same_value_zero(key)) {
                    *slot = val;
                } else {
                    entries.push((key, val));
                }
            }
        }
        Control::Normal(JsVal::Obj(self.heap.alloc_obj(JsObject::Map(entries))))
    }

    fn construct_weakmap(&mut self, args: &[JsVal]) -> Control {
        let mut entries: Vec<(ObjId, JsVal)> = Vec::new();
        if let Some(&init) = args.first()
            && !matches!(init, JsVal::Undefined | JsVal::Null)
        {
            let iter_pairs = match self.collect_iterable(init) {
                Ok(v) => v,
                Err(ctrl) => return ctrl,
            };
            for pair in iter_pairs {
                let pair_items = match self.collect_iterable(pair) {
                    Ok(v) => v,
                    Err(ctrl) => return ctrl,
                };
                if let Some(JsVal::Obj(key_id)) = pair_items.first().copied() {
                    let val = pair_items.get(1).copied().unwrap_or(JsVal::Undefined);
                    if let Some((_, slot)) = entries.iter_mut().find(|(k, _)| *k == key_id) {
                        *slot = val;
                    } else {
                        entries.push((key_id, val));
                    }
                }
            }
        }
        Control::Normal(JsVal::Obj(self.heap.alloc_obj(JsObject::WeakMap(entries))))
    }

    fn construct_weakset(&mut self, args: &[JsVal]) -> Control {
        let mut items: Vec<ObjId> = Vec::new();
        if let Some(&init) = args.first()
            && !matches!(init, JsVal::Undefined | JsVal::Null)
        {
            let iter_items = match self.collect_iterable(init) {
                Ok(v) => v,
                Err(ctrl) => return ctrl,
            };
            for item in iter_items {
                if let JsVal::Obj(key_id) = item
                    && !items.contains(&key_id)
                {
                    items.push(key_id);
                }
            }
        }
        Control::Normal(JsVal::Obj(self.heap.alloc_obj(JsObject::WeakSet(items))))
    }

    fn construct_url(&mut self, args: &[JsVal]) -> Control {
        let raw = match args.first() {
            Some(&v) => match self.val_to_js_string(v) {
                Ok(s) => s,
                Err(ctrl) => return ctrl,
            },
            None => String::new(),
        };
        let (protocol, rest) = raw.split_once("://").map_or(("", raw.as_str()), |(p, r)| (p, r));
        let protocol_full =
            if protocol.is_empty() { String::new() } else { format!("{protocol}:") };
        let (before_hash, hash) = rest.split_once('#').map_or((rest, ""), |(a, b)| (a, b));
        let (before_search, search) =
            before_hash.split_once('?').map_or((before_hash, ""), |(a, b)| (a, b));
        let (host, pathname) =
            before_search.split_once('/').map_or((before_search, "/"), |(h, p)| (h, p));
        let pathname_full =
            if pathname.starts_with('/') { pathname.to_owned() } else { format!("/{pathname}") };
        let search_full = if search.is_empty() { String::new() } else { format!("?{search}") };
        let hash_full = if hash.is_empty() { String::new() } else { format!("#{hash}") };
        let id = self.heap.alloc_obj(JsObject::Url {
            href: intern(&raw),
            protocol: intern(&protocol_full),
            host: intern(host),
            pathname: intern(&pathname_full),
            search: intern(&search_full),
            hash: intern(&hash_full),
        });
        Control::Normal(JsVal::Obj(id))
    }

    fn construct_promise(&mut self, args: &[JsVal]) -> Control {
        let promise_id = self.heap.alloc_obj(JsObject::Promise {
            state: PromiseState::Pending,
            reactions: Vec::new(),
            handled: false,
        });
        let res_env = self.heap.alloc_env(None);
        self.heap.define_binding(res_env, intern("__promise"), JsVal::Obj(promise_id));
        let resolve_fn = self.alloc_closure(FN_PROMISE_RESOLVE, res_env);
        let reject_fn = self.alloc_closure(FN_PROMISE_REJECT, res_env);
        if let Some(&executor) = args.first() {
            match self.call_value(
                executor,
                JsVal::Undefined,
                &[JsVal::Obj(resolve_fn), JsVal::Obj(reject_fn)],
            ) {
                Control::Normal(_) | Control::Return(_) => {}
                Control::Throw(err) => self.reject_promise(promise_id, err),
                other => return other,
            }
        }
        Control::Normal(JsVal::Obj(promise_id))
    }

    fn construct_array(&mut self, args: &[JsVal]) -> Control {
        let items = if args.len() == 1
            && let JsVal::Num(n) = args[0]
            && n >= 0.0
            && n.fract() == 0.0
        {
            #[expect(
                clippy::cast_possible_truncation,
                reason = "value is range-checked or bit-masked before narrowing cast"
            )]
            #[expect(
                clippy::cast_sign_loss,
                reason = "value is checked non-negative before unsigned cast"
            )]
            let len = n as usize;
            vec![JsVal::Undefined; len]
        } else {
            args.to_vec()
        };
        Control::Normal(JsVal::Obj(self.heap.alloc_obj(JsObject::Array(items))))
    }

    pub(crate) fn call_global_namespace_method(
        &mut self,
        ns: Symbol,
        method: Symbol,
        args: &[JsVal],
    ) -> Option<Control> {
        let ns_str = ns.resolve();
        let method_str = method.resolve();
        match ns_str.as_ref() {
            "process" if method_str.as_ref() == "exit" => Some(Control::Exit),
            "console"
                if matches!(method_str.as_ref(), "log" | "warn" | "error" | "info" | "debug") =>
            {
                Some(Control::Normal(JsVal::Undefined))
            }
            "Date" | "performance" if method_str.as_ref() == "now" =>
            {
                #[expect(
                    clippy::cast_precision_loss,
                    reason = "ECMAScript Number is IEEE-754 f64; integer-to-f64 conversion matches JS semantics"
                )]
                Some(Control::Normal(JsVal::Num(self.heap.clock as f64)))
            }
            "Math" => self.call_math_method(method_str.as_ref(), args),
            "Number" => call_number_method(method_str.as_ref(), args),
            "Array" => self.call_array_static_method(method_str.as_ref(), args),
            "Object" => self.call_object_method(method_str.as_ref(), args),
            "Buffer" => self.call_buffer_method(method_str.as_ref(), args),
            "Uint8Array" if method_str.as_ref() == "from" => {
                let bytes = match self.build_bytes_from_arg(args.first().copied()) {
                    Ok(v) => v,
                    Err(ctrl) => return Some(ctrl),
                };
                Some(Control::Normal(JsVal::Obj(self.heap.alloc_obj(JsObject::Bytes(bytes)))))
            }
            "Promise" => self.call_promise_static_method(method_str.as_ref(), args),
            _ => None,
        }
    }

    fn call_math_method(&mut self, method: &str, args: &[JsVal]) -> Option<Control> {
        match method {
            "random" => Some(Control::Normal(self.heap.alloc_random())),
            "min" => {
                let mut acc = f64::INFINITY;
                for arg in args {
                    let n = arg.to_number();
                    if n.is_nan() {
                        return Some(Control::Normal(JsVal::Num(f64::NAN)));
                    }
                    if n < acc {
                        acc = n;
                    }
                }
                Some(Control::Normal(JsVal::Num(acc)))
            }
            "max" => {
                let mut acc = f64::NEG_INFINITY;
                for arg in args {
                    let n = arg.to_number();
                    if n.is_nan() {
                        return Some(Control::Normal(JsVal::Num(f64::NAN)));
                    }
                    if n > acc {
                        acc = n;
                    }
                }
                Some(Control::Normal(JsVal::Num(acc)))
            }
            "floor" => Some(Control::Normal(JsVal::Num(
                args.first().map_or(f64::NAN, |v| v.to_number()).floor(),
            ))),
            "ceil" => Some(Control::Normal(JsVal::Num(
                args.first().map_or(f64::NAN, |v| v.to_number()).ceil(),
            ))),
            "round" => Some(Control::Normal(JsVal::Num(
                (args.first().map_or(f64::NAN, |v| v.to_number()) + 0.5).floor(),
            ))),
            "trunc" => Some(Control::Normal(JsVal::Num(
                args.first().map_or(f64::NAN, |v| v.to_number()).trunc(),
            ))),
            "abs" => Some(Control::Normal(JsVal::Num(
                args.first().map_or(f64::NAN, |v| v.to_number()).abs(),
            ))),
            "sqrt" => Some(Control::Normal(JsVal::Num(
                args.first().map_or(f64::NAN, |v| v.to_number()).sqrt(),
            ))),
            "pow" => {
                let a = args.first().map_or(f64::NAN, |v| v.to_number());
                let b = args.get(1).map_or(f64::NAN, |v| v.to_number());
                Some(Control::Normal(JsVal::Num(a.powf(b))))
            }
            "sign" => {
                let n = args.first().map_or(f64::NAN, |v| v.to_number());
                let s = if n.is_nan() || n == 0.0 {
                    n
                } else if n > 0.0 {
                    1.0
                } else {
                    -1.0
                };
                Some(Control::Normal(JsVal::Num(s)))
            }
            _ => None,
        }
    }

    fn call_array_static_method(&mut self, method: &str, args: &[JsVal]) -> Option<Control> {
        match method {
            "isArray" => {
                let res = matches!(
                    args.first(),
                    Some(JsVal::Obj(id)) if matches!(self.heap.get_obj(*id), JsObject::Array(_))
                );
                Some(Control::Normal(JsVal::Bool(res)))
            }
            "from" => {
                let first = args.first().copied().unwrap_or(JsVal::Undefined);
                let mut items = match self.collect_iterable(first) {
                    Ok(v) => v,
                    Err(ctrl) => return Some(ctrl),
                };
                if let Some(&mapper) = args.get(1) {
                    let mut mapped = Vec::with_capacity(items.len());
                    for (idx, item) in items.into_iter().enumerate() {
                        #[expect(
                            clippy::cast_precision_loss,
                            reason = "ECMAScript Number is IEEE-754 f64; integer-to-f64 conversion matches JS semantics"
                        )]
                        let idx_val = JsVal::Num(idx as f64);
                        match self.call_value(mapper, JsVal::Undefined, &[item, idx_val]) {
                            Control::Normal(v) => mapped.push(v),
                            other => return Some(other),
                        }
                    }
                    items = mapped;
                }
                let id = self.heap.alloc_obj(JsObject::Array(items));
                Some(Control::Normal(JsVal::Obj(id)))
            }
            _ => None,
        }
    }

    fn call_object_method(&mut self, method: &str, args: &[JsVal]) -> Option<Control> {
        match method {
            "keys" => {
                let keys: Vec<JsVal> = args
                    .first()
                    .map_or_else(Vec::new, |v| self.collect_object_keys(*v))
                    .into_iter()
                    .map(JsVal::Str)
                    .collect();
                Some(Control::Normal(JsVal::Obj(self.heap.alloc_obj(JsObject::Array(keys)))))
            }
            "values" => {
                let mut vals = Vec::new();
                if let Some(JsVal::Obj(id)) = args.first()
                    && let JsObject::Plain { props, .. } = self.heap.get_obj(*id).clone()
                {
                    vals = props.into_iter().map(|(_, v)| v).collect();
                }
                Some(Control::Normal(JsVal::Obj(self.heap.alloc_obj(JsObject::Array(vals)))))
            }
            "entries" => {
                let mut pairs = Vec::new();
                if let Some(JsVal::Obj(id)) = args.first()
                    && let JsObject::Plain { props, .. } = self.heap.get_obj(*id).clone()
                {
                    for (k, v) in props {
                        let pair_id = self.heap.alloc_obj(JsObject::Array(vec![JsVal::Str(k), v]));
                        pairs.push(JsVal::Obj(pair_id));
                    }
                }
                Some(Control::Normal(JsVal::Obj(self.heap.alloc_obj(JsObject::Array(pairs)))))
            }
            "fromEntries" => Some(self.call_object_from_entries(args)),
            "assign" => Some(self.call_object_assign(args)),
            "is" => {
                let a = args.first().copied().unwrap_or(JsVal::Undefined);
                let b = args.get(1).copied().unwrap_or(JsVal::Undefined);
                Some(Control::Normal(JsVal::Bool(a.same_value(b))))
            }
            "hasOwn" => Some(self.call_object_has_own(args)),
            "create" => {
                let proto = match args.first() {
                    Some(JsVal::Obj(id)) => Some(*id),
                    _ => None,
                };
                let id = self.heap.alloc_obj(JsObject::Plain {
                    proto,
                    props: Vec::new(),
                    accessors: Vec::new(),
                });
                Some(Control::Normal(JsVal::Obj(id)))
            }
            "freeze" => Some(Control::Normal(args.first().copied().unwrap_or(JsVal::Undefined))),
            _ => None,
        }
    }

    fn call_object_from_entries(&mut self, args: &[JsVal]) -> Control {
        let mut props: Vec<(Symbol, JsVal)> = Vec::new();
        let iter = args.first().copied().unwrap_or(JsVal::Undefined);
        let pairs = match self.collect_iterable(iter) {
            Ok(v) => v,
            Err(ctrl) => return ctrl,
        };
        for pair in pairs {
            let items = match self.collect_iterable(pair) {
                Ok(v) => v,
                Err(ctrl) => return ctrl,
            };
            let key_str =
                match self.val_to_js_string(items.first().copied().unwrap_or(JsVal::Undefined)) {
                    Ok(s) => s,
                    Err(ctrl) => return ctrl,
                };
            let key = intern(&key_str);
            let val = items.get(1).copied().unwrap_or(JsVal::Undefined);
            if let Some((_, slot)) = props.iter_mut().find(|(k, _)| *k == key) {
                *slot = val;
            } else {
                props.push((key, val));
            }
        }
        let id = self.heap.alloc_obj(JsObject::Plain { proto: None, props, accessors: Vec::new() });
        Control::Normal(JsVal::Obj(id))
    }

    fn call_object_assign(&mut self, args: &[JsVal]) -> Control {
        let Some(&JsVal::Obj(target_id)) = args.first() else {
            return Control::Normal(args.first().copied().unwrap_or(JsVal::Undefined));
        };
        for &src in args.iter().skip(1) {
            if let JsVal::Obj(src_id) = src
                && let JsObject::Plain { props, accessors, .. } = self.heap.get_obj(src_id).clone()
            {
                for (k, v) in props {
                    if let Err(ctrl) = self.write_property(target_id, k, v) {
                        return ctrl;
                    }
                }
                for (k, _) in accessors {
                    let v = match self.read_property(src, k) {
                        Ok(res) => res,
                        Err(ctrl) => return ctrl,
                    };
                    if let Err(ctrl) = self.write_property(target_id, k, v) {
                        return ctrl;
                    }
                }
            }
        }
        Control::Normal(JsVal::Obj(target_id))
    }

    fn call_object_has_own(&self, args: &[JsVal]) -> Control {
        let res = if let (Some(JsVal::Obj(id)), Some(&key_val)) = (args.first(), args.get(1)) {
            let key_str = match self.val_to_js_string(key_val) {
                Ok(s) => s,
                Err(ctrl) => return ctrl,
            };
            let key = intern(&key_str);
            match self.heap.get_obj(*id) {
                JsObject::Plain { props, accessors, .. }
                | JsObject::Closure { props, accessors, .. } => {
                    props.iter().any(|(k, _)| *k == key) || accessors.iter().any(|(k, _)| *k == key)
                }
                _ => false,
            }
        } else {
            false
        };
        Control::Normal(JsVal::Bool(res))
    }

    fn call_buffer_method(&mut self, method: &str, args: &[JsVal]) -> Option<Control> {
        match method {
            "from" => {
                let input = args.first().copied().unwrap_or(JsVal::Undefined);
                let encoding = match args.get(1) {
                    Some(&enc_val) if !matches!(enc_val, JsVal::Undefined) => {
                        match self.val_to_js_string(enc_val) {
                            Ok(s) => Some(s),
                            Err(ctrl) => return Some(ctrl),
                        }
                    }
                    _ => None,
                };
                let bytes = match input {
                    JsVal::Str(sym) => sym.with_str(|text| {
                        decode_buffer_string(text, encoding.as_deref().unwrap_or("utf8"))
                    }),
                    other => match self.build_bytes_from_arg(Some(other)) {
                        Ok(v) => v,
                        Err(ctrl) => return Some(ctrl),
                    },
                };
                Some(Control::Normal(JsVal::Obj(self.heap.alloc_obj(JsObject::Bytes(bytes)))))
            }
            "alloc" => {
                let size_num = args.first().map_or(0.0, |v| v.to_number());
                #[expect(
                    clippy::cast_possible_truncation,
                    reason = "value is range-checked or bit-masked before narrowing cast"
                )]
                #[expect(
                    clippy::cast_sign_loss,
                    reason = "value is checked non-negative before unsigned cast"
                )]
                let len =
                    if size_num.is_finite() && size_num > 0.0 { size_num as usize } else { 0 };
                let mut buf = vec![0u8; len];
                if let Some(&fill_val) = args.get(1)
                    && !matches!(fill_val, JsVal::Undefined)
                {
                    match fill_val {
                        JsVal::Str(sym) => {
                            let pattern = sym.with_str(|s| s.as_bytes().to_vec());
                            if !pattern.is_empty() {
                                for (idx, byte) in buf.iter_mut().enumerate() {
                                    *byte = pattern[idx % pattern.len()];
                                }
                            }
                        }
                        other => buf.fill(to_uint8(other.to_number())),
                    }
                }
                Some(Control::Normal(JsVal::Obj(self.heap.alloc_obj(JsObject::Bytes(buf)))))
            }
            "allocUnsafe" => {
                let size_num = args.first().map_or(0.0, |v| v.to_number());
                #[expect(
                    clippy::cast_possible_truncation,
                    reason = "value is range-checked or bit-masked before narrowing cast"
                )]
                #[expect(
                    clippy::cast_sign_loss,
                    reason = "value is checked non-negative before unsigned cast"
                )]
                let len =
                    if size_num.is_finite() && size_num > 0.0 { size_num as usize } else { 0 };
                Some(Control::Normal(JsVal::Obj(
                    self.heap.alloc_obj(JsObject::Bytes(vec![0u8; len])),
                )))
            }
            "isBuffer" => {
                let is_buf = matches!(
                    args.first(),
                    Some(JsVal::Obj(id)) if matches!(self.heap.get_obj(*id), JsObject::Bytes(_))
                );
                Some(Control::Normal(JsVal::Bool(is_buf)))
            }
            "concat" => {
                let list_val = args.first().copied().unwrap_or(JsVal::Undefined);
                let items = match self.collect_iterable(list_val) {
                    Ok(v) => v,
                    Err(ctrl) => return Some(ctrl),
                };
                let mut combined = Vec::new();
                for item in items {
                    if let JsVal::Obj(id) = item
                        && let JsObject::Bytes(bytes) = self.heap.get_obj(id)
                    {
                        combined.extend_from_slice(bytes);
                    }
                }
                Some(Control::Normal(JsVal::Obj(self.heap.alloc_obj(JsObject::Bytes(combined)))))
            }
            _ => None,
        }
    }

    fn call_promise_static_method(&mut self, method: &str, args: &[JsVal]) -> Option<Control> {
        match method {
            "resolve" => {
                let val = args.first().copied().unwrap_or(JsVal::Undefined);
                if let JsVal::Obj(id) = val
                    && matches!(self.heap.get_obj(id), JsObject::Promise { .. })
                {
                    return Some(Control::Normal(val));
                }
                let id = self.heap.alloc_obj(JsObject::Promise {
                    state: PromiseState::Fulfilled(val),
                    reactions: Vec::new(),
                    handled: false,
                });
                Some(Control::Normal(JsVal::Obj(id)))
            }
            "reject" => {
                let reason = args.first().copied().unwrap_or(JsVal::Undefined);
                let id = self.heap.alloc_obj(JsObject::Promise {
                    state: PromiseState::Rejected(reason),
                    reactions: Vec::new(),
                    handled: false,
                });
                Some(Control::Normal(JsVal::Obj(id)))
            }
            "all" => Some(self.call_promise_all(args)),
            _ => None,
        }
    }

    fn call_promise_all(&mut self, args: &[JsVal]) -> Control {
        let first = args.first().copied().unwrap_or(JsVal::Undefined);
        let items = match self.collect_iterable(first) {
            Ok(v) => v,
            Err(Control::Throw(err)) => {
                let rej = self.heap.alloc_obj(JsObject::Promise {
                    state: PromiseState::Rejected(err),
                    reactions: Vec::new(),
                    handled: false,
                });
                return Control::Normal(JsVal::Obj(rej));
            }
            Err(other) => return other,
        };
        if items.is_empty() {
            let arr = self.heap.alloc_obj(JsObject::Array(Vec::new()));
            let resolved = self.heap.alloc_obj(JsObject::Promise {
                state: PromiseState::Fulfilled(JsVal::Obj(arr)),
                reactions: Vec::new(),
                handled: false,
            });
            return Control::Normal(JsVal::Obj(resolved));
        }
        let derived = self.heap.alloc_obj(JsObject::Promise {
            state: PromiseState::Pending,
            reactions: Vec::new(),
            handled: false,
        });
        let total = items.len();
        let results_id = self.heap.alloc_obj(JsObject::Array(vec![JsVal::Undefined; total]));
        let state_env = self.heap.alloc_env(None);
        self.heap.define_binding(state_env, intern("__derived"), JsVal::Obj(derived));
        self.heap.define_binding(state_env, intern("__results"), JsVal::Obj(results_id));
        self.heap.define_binding(state_env, intern("__settled"), JsVal::Bool(false));

        let mut remaining = total;
        for (idx, item) in items.into_iter().enumerate() {
            if let Some(rejected) = self.register_promise_all_item(
                idx,
                item,
                derived,
                results_id,
                state_env,
                &mut remaining,
            ) {
                return rejected;
            }
        }
        #[expect(
            clippy::cast_precision_loss,
            reason = "ECMAScript Number is IEEE-754 f64; integer-to-f64 conversion matches JS semantics"
        )]
        self.heap.define_binding(state_env, intern("__remaining"), JsVal::Num(remaining as f64));
        if remaining == 0 {
            self.heap.define_binding(state_env, intern("__settled"), JsVal::Bool(true));
            self.resolve_promise(derived, JsVal::Obj(results_id));
        }
        Control::Normal(JsVal::Obj(derived))
    }

    fn register_promise_all_item(
        &mut self,
        idx: usize,
        item: JsVal,
        derived: ObjId,
        results_id: ObjId,
        state_env: crate::value::EnvId,
        remaining: &mut usize,
    ) -> Option<Control> {
        let JsVal::Obj(pid) = item else {
            if let JsObject::Array(slot) = self.heap.get_obj_mut(results_id) {
                slot[idx] = item;
            }
            *remaining -= 1;
            return None;
        };
        let JsObject::Promise { state, .. } = self.heap.get_obj(pid).clone() else {
            if let JsObject::Array(slot) = self.heap.get_obj_mut(results_id) {
                slot[idx] = item;
            }
            *remaining -= 1;
            return None;
        };
        if let JsObject::Promise { handled, .. } = self.heap.get_obj_mut(pid) {
            *handled = true;
        }
        match state {
            PromiseState::Fulfilled(v) => {
                if let JsObject::Array(slot) = self.heap.get_obj_mut(results_id) {
                    slot[idx] = v;
                }
                *remaining -= 1;
                None
            }
            PromiseState::Rejected(r) => {
                self.heap.define_binding(state_env, intern("__settled"), JsVal::Bool(true));
                self.reject_promise(derived, r);
                Some(Control::Normal(JsVal::Obj(derived)))
            }
            PromiseState::Pending => {
                let item_env = self.heap.alloc_env(Some(state_env));
                #[expect(
                    clippy::cast_precision_loss,
                    reason = "ECMAScript Number is IEEE-754 f64; integer-to-f64 conversion matches JS semantics"
                )]
                self.heap.define_binding(item_env, intern("__index"), JsVal::Num(idx as f64));
                let on_fulfill = self.alloc_closure(FN_PROMISE_ALL_FULFILL, item_env);
                let on_reject = self.alloc_closure(FN_PROMISE_ALL_REJECT, state_env);
                let reaction = PromiseReaction {
                    on_fulfilled: Some(JsVal::Obj(on_fulfill)),
                    on_rejected: Some(JsVal::Obj(on_reject)),
                    on_finally: None,
                    finally_outcome: None,
                    derived_promise: None,
                };
                if let JsObject::Promise { reactions, .. } = self.heap.get_obj_mut(pid) {
                    reactions.push(reaction);
                }
                None
            }
        }
    }

    pub(crate) fn call_global_function(&mut self, name: Symbol, args: &[JsVal]) -> Option<Control> {
        let text = name.resolve();
        match text.as_ref() {
            "Number" => {
                Some(Control::Normal(JsVal::Num(args.first().map_or(0.0, |v| v.to_number()))))
            }
            "Boolean" => {
                Some(Control::Normal(JsVal::Bool(args.first().is_some_and(|v| v.is_truthy()))))
            }
            "String" => {
                let s = match args.first() {
                    Some(&v) => match self.val_to_js_string(v) {
                        Ok(text) => text,
                        Err(ctrl) => return Some(ctrl),
                    },
                    None => String::new(),
                };
                Some(Control::Normal(JsVal::Str(intern(&s))))
            }
            "isNaN" => Some(Control::Normal(JsVal::Bool(
                args.first().map_or(f64::NAN, |v| v.to_number()).is_nan(),
            ))),
            "isFinite" => Some(Control::Normal(JsVal::Bool(
                args.first().map_or(f64::NAN, |v| v.to_number()).is_finite(),
            ))),
            "parseInt" => Some(self.call_parse_int(args)),
            "parseFloat" => {
                let raw = match args.first() {
                    Some(&v) => match self.val_to_js_string(v) {
                        Ok(text) => text,
                        Err(ctrl) => return Some(ctrl),
                    },
                    None => String::new(),
                };
                Some(Control::Normal(JsVal::Num(raw.trim().parse::<f64>().unwrap_or(f64::NAN))))
            }
            "queueMicrotask" => {
                if let Some(&cb) = args.first() {
                    self.heap
                        .enqueue_microtask(Microtask::Callback { callee: cb, args: Vec::new() });
                }
                Some(Control::Normal(JsVal::Undefined))
            }
            "setTimeout" => Some(self.call_set_timeout(args)),
            "clearTimeout" => Some(self.call_clear_timeout(args)),
            "advanceClock" => Some(self.call_advance_clock(args)),
            _ => None,
        }
    }

    fn call_parse_int(&self, args: &[JsVal]) -> Control {
        let raw = match args.first() {
            Some(&v) => match self.val_to_js_string(v) {
                Ok(text) => text,
                Err(ctrl) => return ctrl,
            },
            None => String::new(),
        };
        let radix = args.get(1).map_or(10u32, |v| {
            #[expect(
                clippy::cast_possible_truncation,
                reason = "value is range-checked or bit-masked before narrowing cast"
            )]
            #[expect(
                clippy::cast_sign_loss,
                reason = "value is checked non-negative before unsigned cast"
            )]
            let r = v.to_number() as u32;
            if (2..=36).contains(&r) { r } else { 10 }
        });
        let parsed = i64::from_str_radix(raw.trim(), radix).map_or(f64::NAN, |n| {
            #[expect(
                clippy::cast_precision_loss,
                reason = "ECMAScript Number is IEEE-754 f64; integer-to-f64 conversion matches JS semantics"
            )]
            {
                n as f64
            }
        });
        Control::Normal(JsVal::Num(parsed))
    }

    fn call_set_timeout(&mut self, args: &[JsVal]) -> Control {
        let callee = args.first().copied().unwrap_or(JsVal::Undefined);
        let delay_num = args.get(1).map_or(0.0, |v| v.to_number());
        #[expect(
            clippy::cast_possible_truncation,
            reason = "value is range-checked or bit-masked before narrowing cast"
        )]
        let delay_ms = if delay_num.is_finite() && delay_num > 0.0 { delay_num as i64 } else { 0 };
        let cb_args = if args.len() > 2 { args[2..].to_vec() } else { Vec::new() };
        let id = self.heap.next_timer_id;
        self.heap.next_timer_id = self.heap.next_timer_id.saturating_add(1);
        let fire_at = self.heap.clock.saturating_add(delay_ms);
        self.heap.timers.push(Timer { id, fire_at, callee, args: cb_args });
        Control::Normal(JsVal::Num(f64::from(id)))
    }

    fn call_clear_timeout(&mut self, args: &[JsVal]) -> Control {
        if let Some(&id_val) = args.first() {
            let num = id_val.to_number();
            if num.is_finite() && num >= 0.0 {
                #[expect(
                    clippy::cast_possible_truncation,
                    reason = "value is range-checked or bit-masked before narrowing cast"
                )]
                #[expect(
                    clippy::cast_sign_loss,
                    reason = "value is checked non-negative before unsigned cast"
                )]
                let target_id = num as u32;
                self.heap.timers.retain(|timer| timer.id != target_id);
            }
        }
        Control::Normal(JsVal::Undefined)
    }

    fn call_advance_clock(&mut self, args: &[JsVal]) -> Control {
        let delta = args.first().map_or(1.0, |v| v.to_number());
        #[expect(
            clippy::cast_possible_truncation,
            reason = "value is range-checked or bit-masked before narrowing cast"
        )]
        let delta_i64 = delta as i64;
        self.heap.clock = self.heap.clock.saturating_add(delta_i64);
        #[expect(
            clippy::cast_precision_loss,
            reason = "ECMAScript Number is IEEE-754 f64; integer-to-f64 conversion matches JS semantics"
        )]
        Control::Normal(JsVal::Num(self.heap.clock as f64))
    }
}

fn call_number_method(method: &str, args: &[JsVal]) -> Option<Control> {
    match method {
        "isNaN" => {
            let res = matches!(args.first(), Some(JsVal::Num(n)) if n.is_nan());
            Some(Control::Normal(JsVal::Bool(res)))
        }
        "isFinite" => {
            let res = matches!(args.first(), Some(JsVal::Num(n)) if n.is_finite());
            Some(Control::Normal(JsVal::Bool(res)))
        }
        "isInteger" => {
            let res =
                matches!(args.first(), Some(JsVal::Num(n)) if n.is_finite() && n.fract() == 0.0);
            Some(Control::Normal(JsVal::Bool(res)))
        }
        _ => None,
    }
}

fn decode_buffer_string(text: &str, encoding: &str) -> Vec<u8> {
    match encoding.to_ascii_lowercase().as_str() {
        "hex" => decode_hex(text),
        "base64" | "base64url" => decode_base64(text),
        "latin1" | "binary" | "ascii" => text.chars().map(|ch| (ch as u32 & 0xff) as u8).collect(),
        _ => text.as_bytes().to_vec(),
    }
}

pub(crate) fn encode_buffer_bytes(bytes: &[u8], encoding: &str) -> String {
    match encoding.to_ascii_lowercase().as_str() {
        "hex" => {
            const HEX: &[u8; 16] = b"0123456789abcdef";
            let mut out = String::with_capacity(bytes.len() * 2);
            for &byte in bytes {
                out.push(char::from(HEX[usize::from(byte >> 4)]));
                out.push(char::from(HEX[usize::from(byte & 0x0f)]));
            }
            out
        }
        "base64" => encode_base64(bytes),
        "latin1" | "binary" | "ascii" => bytes.iter().map(|&b| char::from(b)).collect(),
        _ => String::from_utf8_lossy(bytes).into_owned(),
    }
}

fn hex_nibble(byte: u8) -> Option<u8> {
    match byte {
        b'0'..=b'9' => Some(byte - b'0'),
        b'a'..=b'f' => Some(byte - b'a' + 10),
        b'A'..=b'F' => Some(byte - b'A' + 10),
        _ => None,
    }
}

fn decode_hex(text: &str) -> Vec<u8> {
    let raw = text.as_bytes();
    let mut out = Vec::with_capacity(raw.len() / 2);
    let mut idx = 0usize;
    while idx + 1 < raw.len() {
        let Some(hi) = hex_nibble(raw[idx]) else {
            break;
        };
        let Some(lo) = hex_nibble(raw[idx + 1]) else {
            break;
        };
        out.push((hi << 4) | lo);
        idx += 2;
    }
    out
}

fn encode_base64(bytes: &[u8]) -> String {
    const TABLE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::with_capacity(bytes.len().div_ceil(3) * 4);
    for chunk in bytes.chunks(3) {
        let b0 = u32::from(chunk[0]);
        let b1 = chunk.get(1).copied().map_or(0, u32::from);
        let b2 = chunk.get(2).copied().map_or(0, u32::from);
        let triple = (b0 << 16) | (b1 << 8) | b2;
        out.push(char::from(TABLE[((triple >> 18) & 0x3f) as usize]));
        out.push(char::from(TABLE[((triple >> 12) & 0x3f) as usize]));
        if chunk.len() > 1 {
            out.push(char::from(TABLE[((triple >> 6) & 0x3f) as usize]));
        } else {
            out.push('=');
        }
        if chunk.len() > 2 {
            out.push(char::from(TABLE[(triple & 0x3f) as usize]));
        } else {
            out.push('=');
        }
    }
    out
}

fn base64_val(byte: u8) -> Option<u32> {
    match byte {
        b'A'..=b'Z' => Some(u32::from(byte - b'A')),
        b'a'..=b'z' => Some(u32::from(byte - b'a' + 26)),
        b'0'..=b'9' => Some(u32::from(byte - b'0' + 52)),
        b'+' | b'-' => Some(62),
        b'/' | b'_' => Some(63),
        _ => None,
    }
}

fn decode_base64(text: &str) -> Vec<u8> {
    let mut vals: Vec<u32> = Vec::with_capacity(text.len());
    for byte in text.bytes() {
        if byte == b'=' {
            break;
        }
        if let Some(v) = base64_val(byte) {
            vals.push(v);
        }
    }
    let mut out = Vec::with_capacity((vals.len() * 3) / 4);
    let mut idx = 0usize;
    while idx + 1 < vals.len() {
        let v0 = vals[idx];
        let v1 = vals[idx + 1];
        #[expect(
            clippy::cast_possible_truncation,
            reason = "value is range-checked or bit-masked before narrowing cast"
        )]
        out.push(((v0 << 2) | (v1 >> 4)) as u8);
        if idx + 2 < vals.len() {
            let v2 = vals[idx + 2];
            #[expect(
                clippy::cast_possible_truncation,
                reason = "value is range-checked or bit-masked before narrowing cast"
            )]
            out.push((((v1 & 0x0f) << 4) | (v2 >> 2)) as u8);
            if idx + 3 < vals.len() {
                let v3 = vals[idx + 3];
                #[expect(
                    clippy::cast_possible_truncation,
                    reason = "value is range-checked or bit-masked before narrowing cast"
                )]
                out.push((((v2 & 0x03) << 6) | v3) as u8);
            }
        }
        idx += 4;
    }
    out
}
