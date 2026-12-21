use std::fmt::Write as _;
use std::sync::Arc;

use tla_core::Symbol;

use crate::value::{EnvId, FnId, JsVal, ObjId};

/// State of a JavaScript `Promise` object.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PromiseState {
    Pending,
    Fulfilled(JsVal),
    Rejected(JsVal),
}

/// A reaction registered via `promise.then(onFulfilled, onRejected)` or `promise.finally(onFinally)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PromiseReaction {
    pub on_fulfilled: Option<JsVal>,
    pub on_rejected: Option<JsVal>,
    pub on_finally: Option<JsVal>,
    pub finally_outcome: Option<(bool, JsVal)>,
    pub derived_promise: Option<ObjId>,
}

/// A pending job in the JavaScript microtask queue.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Microtask {
    PromiseReaction { reaction: PromiseReaction, is_rejection: bool, argument: JsVal },
    Callback { callee: JsVal, args: Vec<JsVal> },
}

/// Getter/setter descriptor for an accessor property on a `Plain` or `Closure` object.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Accessor {
    pub getter: Option<JsVal>,
    pub setter: Option<JsVal>,
}

/// A pending timer scheduled via `setTimeout(fn, delay, ...args)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Timer {
    pub id: u32,
    pub fire_at: i64,
    pub callee: JsVal,
    pub args: Vec<JsVal>,
}

/// Reference-semantics JavaScript heap object.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum JsObject {
    /// Ordinary JS object with insertion-ordered own properties and optional prototype.
    Plain { proto: Option<ObjId>, props: Vec<(Symbol, JsVal)>, accessors: Vec<(Symbol, Accessor)> },
    /// JS Array (`Array`).
    Array(Vec<JsVal>),
    /// Byte buffer (`Uint8Array` / Node `Buffer`).
    Bytes(Vec<u8>),
    /// Insertion-ordered JS `Map`.
    Map(Vec<(JsVal, JsVal)>),
    /// Insertion-ordered JS `Set`.
    Set(Vec<JsVal>),
    /// Ephemeron `WeakMap` keyed by `ObjId` (dead keys are pruned during canonicalization).
    WeakMap(Vec<(ObjId, JsVal)>),
    /// Ephemeron `WeakSet` keyed by `ObjId` (dead keys are pruned during canonicalization).
    WeakSet(Vec<ObjId>),
    /// Lexical closure capturing a function definition and its enclosing `EnvId`.
    Closure {
        fn_id: FnId,
        env: EnvId,
        bound_this: Option<JsVal>,
        bound_args: Vec<JsVal>,
        props: Vec<(Symbol, JsVal)>,
        accessors: Vec<(Symbol, Accessor)>,
    },
    /// JS `Error` instance.
    Error { name: Symbol, message: Symbol },
    /// Parsed `URL` instance.
    Url {
        href: Symbol,
        protocol: Symbol,
        host: Symbol,
        pathname: Symbol,
        search: Symbol,
        hash: Symbol,
    },
    /// JS `Promise` instance.
    Promise { state: PromiseState, reactions: Vec<PromiseReaction>, handled: bool },
}

/// Result of looking up a property along an object's prototype chain.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum PropLookup {
    Data(JsVal),
    Getter(JsVal),
    Missing,
}

/// Result of looking up a setter along an object's prototype chain.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum SetterLookup {
    Setter(JsVal),
    ReadOnlyGetter,
    None,
}

/// Lexical environment record forming the JS scope chain.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Environment {
    pub parent: Option<EnvId>,
    pub bindings: Vec<(Symbol, JsVal)>,
    pub live_imports: Vec<(Symbol, EnvId, Symbol)>,
}

/// Complete mutable snapshot of a JavaScript heap, lexical environment chain,
/// microtask queue, timer queue, symbolic clock, and random counter.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HeapState {
    pub objects: Vec<Arc<JsObject>>,
    pub envs: Vec<Arc<Environment>>,
    pub root_env: EnvId,
    pub microtasks: Vec<Microtask>,
    pub timers: Vec<Timer>,
    pub next_timer_id: u32,
    pub clock: i64,
    pub random_count: u32,
    pub runtime_violation: Option<&'static str>,
}

impl Default for HeapState {
    fn default() -> Self {
        Self::new()
    }
}

impl HeapState {
    /// Creates an empty heap with a single root lexical environment (`EnvId(0)`).
    pub fn new() -> Self {
        Self {
            objects: Vec::new(),
            envs: vec![Arc::new(Environment {
                parent: None,
                bindings: Vec::new(),
                live_imports: Vec::new(),
            })],
            root_env: EnvId(0),
            microtasks: Vec::new(),
            timers: Vec::new(),
            next_timer_id: 1,
            clock: 0,
            random_count: 0,
            runtime_violation: None,
        }
    }

    /// Allocates an object on the heap and returns its `ObjId`.
    pub fn alloc_obj(&mut self, obj: JsObject) -> ObjId {
        let id = u32::try_from(self.objects.len()).expect("heap object limit exceeded");
        self.objects.push(Arc::new(obj));
        ObjId(id)
    }

    /// Allocates a new lexical environment with `parent` and returns its `EnvId`.
    pub fn alloc_env(&mut self, parent: Option<EnvId>) -> EnvId {
        self.alloc_env_with_capacity(parent, 0)
    }

    /// Allocates a new lexical environment with pre-reserved binding capacity.
    pub(crate) fn alloc_env_with_capacity(
        &mut self,
        parent: Option<EnvId>,
        binding_cap: usize,
    ) -> EnvId {
        let id = u32::try_from(self.envs.len()).expect("heap environment limit exceeded");
        self.envs.push(Arc::new(Environment {
            parent,
            bindings: Vec::with_capacity(binding_cap),
            live_imports: Vec::new(),
        }));
        EnvId(id)
    }

    #[inline]
    pub fn get_obj(&self, id: ObjId) -> &JsObject {
        &self.objects[id.index()]
    }

    #[inline]
    pub fn get_obj_mut(&mut self, id: ObjId) -> &mut JsObject {
        Arc::make_mut(&mut self.objects[id.index()])
    }

    #[inline]
    pub fn get_env(&self, id: EnvId) -> &Environment {
        &self.envs[id.index()]
    }

    #[inline]
    pub fn get_env_mut(&mut self, id: EnvId) -> &mut Environment {
        Arc::make_mut(&mut self.envs[id.index()])
    }

    /// Defines or overwrites a binding directly in `env`.
    pub fn define_binding(&mut self, env: EnvId, name: Symbol, val: JsVal) {
        let idx = env.index();
        if let Some(pos) =
            self.envs[idx].bindings.iter().position(|(existing_name, _)| *existing_name == name)
        {
            if self.envs[idx].bindings[pos].1 != val {
                Arc::make_mut(&mut self.envs[idx]).bindings[pos].1 = val;
            }
            return;
        }
        Arc::make_mut(&mut self.envs[idx]).bindings.push((name, val));
    }

    /// Defines a live ES module import alias `local -> (target_env, target_name)` in `env`.
    pub fn define_live_import(
        &mut self,
        env: EnvId,
        local: Symbol,
        target_env: EnvId,
        target_name: Symbol,
    ) {
        let idx = env.index();
        if let Some(pos) = self.envs[idx]
            .live_imports
            .iter()
            .position(|(existing_local, _, _)| *existing_local == local)
        {
            let existing = self.envs[idx].live_imports[pos];
            if existing.1 != target_env || existing.2 != target_name {
                let slot = &mut Arc::make_mut(&mut self.envs[idx]).live_imports[pos];
                slot.1 = target_env;
                slot.2 = target_name;
            }
            return;
        }
        Arc::make_mut(&mut self.envs[idx]).live_imports.push((local, target_env, target_name));
    }

    /// Looks up `name` walking up the lexical `Environment` parent chain and following live ES imports.
    pub fn lookup_binding(&self, env: EnvId, name: Symbol) -> Option<JsVal> {
        self.lookup_binding_inner(env, name, 0)
    }

    fn lookup_binding_inner(&self, mut env: EnvId, name: Symbol, depth: usize) -> Option<JsVal> {
        if depth >= 32 {
            return None;
        }
        loop {
            let record = &self.envs[env.index()];
            for &(binding_name, binding_val) in &record.bindings {
                if binding_name == name {
                    return Some(binding_val);
                }
            }
            for &(local_name, target_env, target_name) in &record.live_imports {
                if local_name == name {
                    return self.lookup_binding_inner(target_env, target_name, depth + 1);
                }
            }
            let parent = record.parent?;
            env = parent;
        }
    }

    /// Assigns `val` to the nearest lexical binding for `name`. Returns `false` if undeclared.
    pub fn assign_binding(&mut self, mut env: EnvId, name: Symbol, val: JsVal) -> bool {
        loop {
            let idx = env.index();
            if let Some(pos) =
                self.envs[idx].bindings.iter().position(|(binding_name, _)| *binding_name == name)
            {
                if self.envs[idx].bindings[pos].1 != val {
                    Arc::make_mut(&mut self.envs[idx]).bindings[pos].1 = val;
                }
                return true;
            }
            let Some(parent) = self.envs[idx].parent else {
                return false;
            };
            env = parent;
        }
    }

    /// Looks up own or inherited property `key` from `obj`, distinguishing data properties
    /// from accessor getters so the evaluator can invoke getters with the original `this`.
    #[expect(
        clippy::too_many_lines,
        reason = "dispatch/lowering function kept unified to preserve control flow and parity"
    )]
    pub fn lookup_prop(&self, mut obj: ObjId, key: Symbol) -> PropLookup {
        let mut depth = 0usize;
        while depth < 64 {
            match self.objects[obj.index()].as_ref() {
                JsObject::Plain { proto, props, accessors } => {
                    for &(prop_key, prop_val) in props {
                        if prop_key == key {
                            return PropLookup::Data(prop_val);
                        }
                    }
                    for (acc_key, acc) in accessors {
                        if *acc_key == key {
                            return match acc.getter {
                                Some(getter_fn) => PropLookup::Getter(getter_fn),
                                None => PropLookup::Data(JsVal::Undefined),
                            };
                        }
                    }
                    let Some(next_proto) = proto else {
                        return PropLookup::Missing;
                    };
                    obj = *next_proto;
                }
                JsObject::Closure { props, accessors, .. } => {
                    for &(prop_key, prop_val) in props {
                        if prop_key == key {
                            return PropLookup::Data(prop_val);
                        }
                    }
                    for (acc_key, acc) in accessors {
                        if *acc_key == key {
                            return match acc.getter {
                                Some(getter_fn) => PropLookup::Getter(getter_fn),
                                None => PropLookup::Data(JsVal::Undefined),
                            };
                        }
                    }
                    return PropLookup::Missing;
                }
                JsObject::Error { name, message } => {
                    return key.with_str(|text| match text {
                        "name" => PropLookup::Data(JsVal::Str(*name)),
                        "message" => PropLookup::Data(JsVal::Str(*message)),
                        _ => PropLookup::Missing,
                    });
                }
                JsObject::Url { href, protocol, host, pathname, search, hash } => {
                    return key.with_str(|text| match text {
                        "href" => PropLookup::Data(JsVal::Str(*href)),
                        "protocol" => PropLookup::Data(JsVal::Str(*protocol)),
                        "host" => PropLookup::Data(JsVal::Str(*host)),
                        "pathname" => PropLookup::Data(JsVal::Str(*pathname)),
                        "search" => PropLookup::Data(JsVal::Str(*search)),
                        "hash" => PropLookup::Data(JsVal::Str(*hash)),
                        _ => PropLookup::Missing,
                    });
                }
                JsObject::Array(items) => {
                    return key.with_str(|text| {
                        if text == "length" {
                            #[expect(clippy::cast_precision_loss, reason = "ECMAScript Number is IEEE-754 f64; integer-to-f64 conversion matches JS semantics")]
                            PropLookup::Data(JsVal::Num(items.len() as f64))
                        } else if let Ok(index) = text.parse::<usize>() {
                            items
                                .get(index)
                                .copied()
                                .map_or(PropLookup::Missing, PropLookup::Data)
                        } else {
                            PropLookup::Missing
                        }
                    });
                }
                JsObject::Bytes(bytes) => {
                    return key.with_str(|text| {
                        if text == "length" || text == "byteLength" {
                            #[expect(clippy::cast_precision_loss, reason = "ECMAScript Number is IEEE-754 f64; integer-to-f64 conversion matches JS semantics")]
                            PropLookup::Data(JsVal::Num(bytes.len() as f64))
                        } else if text == "byteOffset" {
                            PropLookup::Data(JsVal::Num(0.0))
                        } else if let Ok(index) = text.parse::<usize>() {
                            bytes
                                .get(index)
                                .map_or(PropLookup::Missing, |&byte| {
                                    PropLookup::Data(JsVal::Num(f64::from(byte)))
                                })
                        } else {
                            PropLookup::Missing
                        }
                    });
                }
                JsObject::Map(entries) => {
                    return key.with_str(|text| {
                        if text == "size" {
                            #[expect(clippy::cast_precision_loss, reason = "ECMAScript Number is IEEE-754 f64; integer-to-f64 conversion matches JS semantics")]
                            PropLookup::Data(JsVal::Num(entries.len() as f64))
                        } else {
                            PropLookup::Missing
                        }
                    });
                }
                JsObject::Set(items) => {
                    return key.with_str(|text| {
                        if text == "size" {
                            #[expect(clippy::cast_precision_loss, reason = "ECMAScript Number is IEEE-754 f64; integer-to-f64 conversion matches JS semantics")]
                            PropLookup::Data(JsVal::Num(items.len() as f64))
                        } else {
                            PropLookup::Missing
                        }
                    });
                }
                JsObject::WeakMap(_) | JsObject::WeakSet(_) | JsObject::Promise { .. } => {
                    return PropLookup::Missing;
                }
            }
            depth += 1;
        }
        PropLookup::Missing
    }

    /// Reads own or inherited data property `key` from `obj`, walking `Plain.proto`.
    pub fn get_prop(&self, obj: ObjId, key: Symbol) -> JsVal {
        match self.lookup_prop(obj, key) {
            PropLookup::Data(val) => val,
            PropLookup::Getter(_) | PropLookup::Missing => JsVal::Undefined,
        }
    }

    /// Looks up a setter for `key` on `obj` or its prototype chain.
    /// Returns `SetterLookup::None` if an own data property exists on `obj` or no accessor is found.
    pub fn lookup_setter(&self, mut obj: ObjId, key: Symbol) -> SetterLookup {
        // If `obj` already has an own data property, assignment updates it directly.
        match self.objects[obj.index()].as_ref() {
            JsObject::Plain { props, .. } | JsObject::Closure { props, .. } => {
                if props.iter().any(|(prop_key, _)| *prop_key == key) {
                    return SetterLookup::None;
                }
            }
            _ => return SetterLookup::None,
        }
        let mut depth = 0usize;
        while depth < 64 {
            match self.objects[obj.index()].as_ref() {
                JsObject::Plain { proto, accessors, .. } => {
                    for (acc_key, acc) in accessors {
                        if *acc_key == key {
                            return match acc.setter {
                                Some(setter_fn) => SetterLookup::Setter(setter_fn),
                                None => SetterLookup::ReadOnlyGetter,
                            };
                        }
                    }
                    let Some(next_proto) = proto else {
                        return SetterLookup::None;
                    };
                    obj = *next_proto;
                }
                JsObject::Closure { accessors, .. } => {
                    for (acc_key, acc) in accessors {
                        if *acc_key == key {
                            return match acc.setter {
                                Some(setter_fn) => SetterLookup::Setter(setter_fn),
                                None => SetterLookup::ReadOnlyGetter,
                            };
                        }
                    }
                    return SetterLookup::None;
                }
                _ => return SetterLookup::None,
            }
            depth += 1;
        }
        SetterLookup::None
    }

    /// Sets own property `key` on `obj`.
    pub fn set_prop(&mut self, obj: ObjId, key: Symbol, val: JsVal) {
        let idx = obj.index();
        match self.objects[idx].as_ref() {
            JsObject::Plain { props, .. } | JsObject::Closure { props, .. } => {
                if let Some(pos) = props.iter().position(|(prop_key, _)| *prop_key == key) {
                    if props[pos].1 == val {
                        return;
                    }
                    match Arc::make_mut(&mut self.objects[idx]) {
                        JsObject::Plain { props, .. } | JsObject::Closure { props, .. } => {
                            props[pos].1 = val;
                        }
                        _ => unreachable!(),
                    }
                    return;
                }
                match Arc::make_mut(&mut self.objects[idx]) {
                    JsObject::Plain { props, .. } | JsObject::Closure { props, .. } => {
                        props.push((key, val));
                    }
                    _ => unreachable!(),
                }
            }
            JsObject::Array(items) => {
                enum ArrayEdit {
                    None,
                    Resize(usize),
                    Set(usize),
                }
                let edit = key.with_str(|text| {
                    if text == "length" {
                        let new_len = val.to_number();
                        if new_len >= 0.0 && new_len.is_finite() {
                            #[expect(clippy::cast_possible_truncation, reason = "value is range-checked or bit-masked before narrowing cast")]
                            #[expect(clippy::cast_sign_loss, reason = "value is checked non-negative before unsigned cast")]
                            let target = new_len as usize;
                            if target != items.len() {
                                return ArrayEdit::Resize(target);
                            }
                        }
                    } else if let Ok(index) = text.parse::<usize>()
                        && (index >= items.len() || items[index] != val)
                    {
                        return ArrayEdit::Set(index);
                    }
                    ArrayEdit::None
                });
                match edit {
                    ArrayEdit::None => {}
                    ArrayEdit::Resize(target) => {
                        if let JsObject::Array(items) = Arc::make_mut(&mut self.objects[idx]) {
                            items.resize(target, JsVal::Undefined);
                        }
                    }
                    ArrayEdit::Set(index) => {
                        if let JsObject::Array(items) = Arc::make_mut(&mut self.objects[idx]) {
                            if index >= items.len() {
                                items.resize(index + 1, JsVal::Undefined);
                            }
                            items[index] = val;
                        }
                    }
                }
            }
            JsObject::Bytes(bytes) => {
                let edit = key.with_str(|text| {
                    if let Ok(index) = text.parse::<usize>()
                        && index < bytes.len()
                    {
                        let byte = to_uint8(val.to_number());
                        if bytes[index] != byte {
                            return Some((index, byte));
                        }
                    }
                    None
                });
                if let Some((index, byte)) = edit
                    && let JsObject::Bytes(bytes) = Arc::make_mut(&mut self.objects[idx])
                {
                    bytes[index] = byte;
                }
            }
            _ => {}
        }
    }

    /// Deletes own property `key` from `obj`.
    pub fn delete_prop(&mut self, obj: ObjId, key: Symbol) -> bool {
        let idx = obj.index();
        match self.objects[idx].as_ref() {
            JsObject::Plain { props, accessors, .. }
            | JsObject::Closure { props, accessors, .. } => {
                let prop_pos = props.iter().position(|(prop_key, _)| *prop_key == key);
                let acc_pos = accessors.iter().position(|(acc_key, _)| *acc_key == key);
                if prop_pos.is_none() && acc_pos.is_none() {
                    return false;
                }
                if let JsObject::Plain { props, accessors, .. }
                | JsObject::Closure { props, accessors, .. } =
                    Arc::make_mut(&mut self.objects[idx])
                {
                    if let Some(pos) = prop_pos {
                        props.remove(pos);
                    }
                    if let Some(pos) = acc_pos {
                        accessors.remove(pos);
                    }
                }
                true
            }
            JsObject::Array(items) => {
                let target = key.with_str(|text| {
                    if let Ok(index) = text.parse::<usize>()
                        && index < items.len()
                    {
                        return Some((index, items[index] != JsVal::Undefined));
                    }
                    None
                });
                if let Some((index, needs_write)) = target {
                    if needs_write
                        && let JsObject::Array(items) = Arc::make_mut(&mut self.objects[idx])
                    {
                        items[index] = JsVal::Undefined;
                    }
                    return true;
                }
                false
            }
            _ => false,
        }
    }

    /// Checks whether `key` exists on `obj` or its prototype chain (`key in obj`).
    pub fn has_prop(&self, mut obj: ObjId, key: Symbol) -> bool {
        let mut depth = 0usize;
        while depth < 64 {
            match self.objects[obj.index()].as_ref() {
                JsObject::Plain { proto, props, accessors } => {
                    if props.iter().any(|(prop_key, _)| *prop_key == key)
                        || accessors.iter().any(|(acc_key, _)| *acc_key == key)
                    {
                        return true;
                    }
                    let Some(next_proto) = proto else {
                        return false;
                    };
                    obj = *next_proto;
                }
                JsObject::Closure { props, accessors, .. } => {
                    return props.iter().any(|(prop_key, _)| *prop_key == key)
                        || accessors.iter().any(|(acc_key, _)| *acc_key == key);
                }
                JsObject::Array(items) => {
                    return key.with_str(|text| {
                        text == "length"
                            || text.parse::<usize>().is_ok_and(|index| index < items.len())
                    });
                }
                JsObject::Bytes(bytes) => {
                    return key.with_str(|text| {
                        text == "length"
                            || text == "byteLength"
                            || text == "byteOffset"
                            || text.parse::<usize>().is_ok_and(|index| index < bytes.len())
                    });
                }
                _ => return false,
            }
            depth += 1;
        }
        false
    }

    /// Allocates a fresh symbolic `JsVal::Random(id)` and increments `random_count`.
    pub fn alloc_random(&mut self) -> JsVal {
        let id = self.random_count;
        self.random_count = self.random_count.saturating_add(1);
        JsVal::Random(id)
    }

    /// Enqueues a microtask onto the FIFO microtask queue.
    pub fn enqueue_microtask(&mut self, task: Microtask) {
        self.microtasks.push(task);
    }

    /// Formats a human-readable summary of the root environment bindings and heap objects.
    pub fn format_summary(&self) -> String {
        let mut out = String::new();
        let root = self.get_env(self.root_env);
        for &(name, val) in &root.bindings {
            writeln!(out, "{name} = {}", self.format_val(val, 0))
                .expect("writing to a String cannot fail");
        }
        if self.clock != 0 {
            writeln!(out, "__clock = {}", self.clock).expect("writing to a String cannot fail");
        }
        if let Some(violation) = self.runtime_violation {
            writeln!(out, "__runtime_violation = {violation}")
                .expect("writing to a String cannot fail");
        }
        out
    }

    fn format_val(&self, val: JsVal, depth: usize) -> String {
        if depth > 4 {
            return format!("{val}");
        }
        match val {
            JsVal::Obj(id) => match self.get_obj(id) {
                JsObject::Plain { props, .. } => {
                    let parts: Vec<String> = props
                        .iter()
                        .map(|&(key, prop_val)| {
                            format!("{key}: {}", self.format_val(prop_val, depth + 1))
                        })
                        .collect();
                    format!("{{ {} }}", parts.join(", "))
                }
                JsObject::Array(items) => {
                    let parts: Vec<String> =
                        items.iter().map(|&item| self.format_val(item, depth + 1)).collect();
                    format!("[{}]", parts.join(", "))
                }
                JsObject::Bytes(bytes) => {
                    let parts: Vec<String> = bytes.iter().map(ToString::to_string).collect();
                    format!("Uint8Array([{}])", parts.join(", "))
                }
                JsObject::Map(entries) => {
                    let parts: Vec<String> = entries
                        .iter()
                        .map(|&(key, entry_val)| {
                            format!(
                                "{} => {}",
                                self.format_val(key, depth + 1),
                                self.format_val(entry_val, depth + 1)
                            )
                        })
                        .collect();
                    format!("Map({{ {} }})", parts.join(", "))
                }
                JsObject::Set(items) => {
                    let parts: Vec<String> =
                        items.iter().map(|&item| self.format_val(item, depth + 1)).collect();
                    format!("Set({{ {} }})", parts.join(", "))
                }
                JsObject::WeakMap(entries) => format!("WeakMap(size={})", entries.len()),
                JsObject::WeakSet(items) => format!("WeakSet(size={})", items.len()),
                JsObject::Closure { fn_id, env, .. } => {
                    format!("[Function #{} @env{}]", fn_id.0, env.0)
                }
                JsObject::Error { name, message } => format!("{name}: {message}"),
                JsObject::Url { href, .. } => format!("URL({href})"),
                JsObject::Promise { state, .. } => match state {
                    PromiseState::Pending => String::from("Promise { <pending> }"),
                    PromiseState::Fulfilled(inner) => {
                        format!("Promise {{ {} }}", self.format_val(*inner, depth + 1))
                    }
                    PromiseState::Rejected(reason) => {
                        format!("Promise {{ <rejected> {} }}", self.format_val(*reason, depth + 1))
                    }
                },
            },
            other => format!("{other}"),
        }
    }
}

/// JavaScript `ToUint8` coercion for `Uint8Array` / `Buffer` element writes.
#[expect(
    clippy::cast_possible_truncation,
    reason = "value is range-checked or bit-masked before narrowing cast"
)]
#[expect(clippy::cast_sign_loss, reason = "value is checked non-negative before unsigned cast")]
pub fn to_uint8(value: f64) -> u8 {
    if !value.is_finite() || value == 0.0 {
        return 0;
    }
    let truncated = value.trunc().rem_euclid(256.0);
    truncated as u8
}
