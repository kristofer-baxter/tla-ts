use std::cell::RefCell;
use std::collections::{HashMap, VecDeque};
use std::sync::Arc;

use tla_core::{Fingerprint64, TlcFp64Hasher};
use tla_fp64::Fp64Table;

use crate::heap::{
    Accessor, Environment, HeapState, JsObject, Microtask, PromiseReaction, PromiseState, Timer,
};
use crate::value::{EnvId, JsVal, ObjId};

#[derive(Copy, Clone)]
enum NodeRef {
    Obj(ObjId),
    Env(EnvId),
}

struct WalkState {
    obj_map: Vec<Option<ObjId>>,
    env_map: Vec<Option<EnvId>>,
    obj_order: Vec<ObjId>,
    env_order: Vec<EnvId>,
    queue: VecDeque<NodeRef>,
    is_identity_order: bool,
    has_weak_collections: bool,
    has_random: bool,
}

thread_local! {
    static WALK_SCRATCH: RefCell<WalkState> = RefCell::new(WalkState::empty());
}

impl WalkState {
    fn empty() -> Self {
        Self {
            obj_map: Vec::new(),
            env_map: Vec::new(),
            obj_order: Vec::new(),
            env_order: Vec::new(),
            queue: VecDeque::new(),
            is_identity_order: true,
            has_weak_collections: false,
            has_random: false,
        }
    }

    fn reset(&mut self, obj_len: usize, env_len: usize) {
        self.obj_map.clear();
        self.obj_map.resize(obj_len, None);
        self.env_map.clear();
        self.env_map.resize(env_len, None);
        self.obj_order.clear();
        self.env_order.clear();
        self.queue.clear();
        self.is_identity_order = true;
        self.has_weak_collections = false;
        self.has_random = false;
    }

    fn mark_obj(&mut self, old_id: ObjId) -> bool {
        let idx = old_id.index();
        if self.obj_map[idx].is_some() {
            return false;
        }
        let new_id = ObjId(u32::try_from(self.obj_order.len()).expect("obj id overflow"));
        if old_id != new_id {
            self.is_identity_order = false;
        }
        self.obj_map[idx] = Some(new_id);
        self.obj_order.push(old_id);
        self.queue.push_back(NodeRef::Obj(old_id));
        true
    }

    fn mark_env(&mut self, old_id: EnvId) -> bool {
        let idx = old_id.index();
        if self.env_map[idx].is_some() {
            return false;
        }
        let new_id = EnvId(u32::try_from(self.env_order.len()).expect("env id overflow"));
        if old_id != new_id {
            self.is_identity_order = false;
        }
        self.env_map[idx] = Some(new_id);
        self.env_order.push(old_id);
        self.queue.push_back(NodeRef::Env(old_id));
        true
    }

    fn mark_val(&mut self, val: JsVal) -> bool {
        match val {
            JsVal::Obj(id) => self.mark_obj(id),
            JsVal::Random(_) => {
                self.has_random = true;
                false
            }
            _ => false,
        }
    }

    fn is_prefix_identity(&self) -> bool {
        self.is_identity_order && !self.has_weak_collections && !self.has_random
    }

    fn run(&mut self, state: &HeapState) {
        self.reset(state.objects.len(), state.envs.len());
        self.mark_env(state.root_env);
        for task in &state.microtasks {
            self.mark_microtask(task);
        }
        for timer in &state.timers {
            self.mark_timer(timer);
        }
        self.drain_bfs(state);

        if !self.has_weak_collections {
            return;
        }

        // Ephemeron fixpoint: a reachable WeakMap's entry value is reachable iff its key is reachable.
        loop {
            let mut discovered = false;
            let snapshot_len = self.obj_order.len();
            for pos in 0..snapshot_len {
                let old_obj = self.obj_order[pos];
                if let JsObject::WeakMap(entries) = state.get_obj(old_obj) {
                    let mut reached: Vec<(ObjId, JsVal)> = entries
                        .iter()
                        .filter_map(|&(key_obj, val)| {
                            self.obj_map[key_obj.index()].map(|new_key| (new_key, val))
                        })
                        .collect();
                    reached.sort_by_key(|&(new_key, _)| new_key);
                    for (_, val) in reached {
                        if self.mark_val(val) {
                            discovered = true;
                        }
                    }
                }
            }
            if !discovered {
                break;
            }
            self.drain_bfs(state);
        }
    }

    fn mark_reaction(&mut self, reaction: &PromiseReaction) {
        if let Some(val) = reaction.on_fulfilled {
            self.mark_val(val);
        }
        if let Some(val) = reaction.on_rejected {
            self.mark_val(val);
        }
        if let Some(val) = reaction.on_finally {
            self.mark_val(val);
        }
        if let Some((_, val)) = reaction.finally_outcome {
            self.mark_val(val);
        }
        if let Some(id) = reaction.derived_promise {
            self.mark_obj(id);
        }
    }

    fn mark_microtask(&mut self, task: &Microtask) {
        match task {
            Microtask::PromiseReaction { reaction, argument, .. } => {
                self.mark_reaction(reaction);
                self.mark_val(*argument);
            }
            Microtask::Callback { callee, args } => {
                self.mark_val(*callee);
                for &arg in args {
                    self.mark_val(arg);
                }
            }
        }
    }

    fn mark_timer(&mut self, timer: &Timer) {
        self.mark_val(timer.callee);
        for &arg in &timer.args {
            self.mark_val(arg);
        }
    }

    fn mark_accessor(&mut self, accessor: &Accessor) {
        if let Some(getter) = accessor.getter {
            self.mark_val(getter);
        }
        if let Some(setter) = accessor.setter {
            self.mark_val(setter);
        }
    }

    fn drain_bfs(&mut self, state: &HeapState) {
        while let Some(node) = self.queue.pop_front() {
            match node {
                NodeRef::Env(old_env) => {
                    let env = state.get_env(old_env);
                    if let Some(parent) = env.parent {
                        self.mark_env(parent);
                    }
                    for &(_, val) in &env.bindings {
                        self.mark_val(val);
                    }
                    for &(_, target_env, _) in &env.live_imports {
                        self.mark_env(target_env);
                    }
                }
                NodeRef::Obj(old_obj) => match state.get_obj(old_obj) {
                    JsObject::Plain { proto, props, accessors } => {
                        if let Some(proto_id) = *proto {
                            self.mark_obj(proto_id);
                        }
                        for &(_, val) in props {
                            self.mark_val(val);
                        }
                        for (_, accessor) in accessors {
                            self.mark_accessor(accessor);
                        }
                    }
                    JsObject::Array(items) | JsObject::Set(items) => {
                        for &item in items {
                            self.mark_val(item);
                        }
                    }
                    JsObject::Map(entries) => {
                        for &(key, val) in entries {
                            self.mark_val(key);
                            self.mark_val(val);
                        }
                    }
                    JsObject::WeakMap(_) | JsObject::WeakSet(_) => {
                        self.has_weak_collections = true;
                    }
                    JsObject::Bytes(_) | JsObject::Error { .. } | JsObject::Url { .. } => {}
                    JsObject::Closure { env, bound_this, bound_args, props, accessors, .. } => {
                        self.mark_env(*env);
                        if let Some(this_val) = *bound_this {
                            self.mark_val(this_val);
                        }
                        for &arg in bound_args {
                            self.mark_val(arg);
                        }
                        for &(_, val) in props {
                            self.mark_val(val);
                        }
                        for (_, accessor) in accessors {
                            self.mark_accessor(accessor);
                        }
                    }
                    JsObject::Promise { state: promise_state, reactions, .. } => {
                        match promise_state {
                            PromiseState::Pending => {}
                            PromiseState::Fulfilled(val) | PromiseState::Rejected(val) => {
                                self.mark_val(*val);
                            }
                        }
                        for reaction in reactions {
                            self.mark_reaction(reaction);
                        }
                    }
                },
            }
        }
    }
}

struct Remapper<'a> {
    obj_map: &'a [Option<ObjId>],
    env_map: &'a [Option<EnvId>],
    random_map: HashMap<u32, u32>,
    next_random: u32,
}

impl<'a> Remapper<'a> {
    fn new(obj_map: &'a [Option<ObjId>], env_map: &'a [Option<EnvId>]) -> Self {
        Self { obj_map, env_map, random_map: HashMap::new(), next_random: 0 }
    }

    #[inline]
    fn remap_obj(&self, old_id: ObjId) -> ObjId {
        self.obj_map[old_id.index()].expect("reachable object must be mapped")
    }

    #[inline]
    fn remap_env(&self, old_id: EnvId) -> EnvId {
        self.env_map[old_id.index()].expect("reachable env must be mapped")
    }

    #[inline]
    fn val_unchanged(&self, val: JsVal) -> bool {
        match val {
            JsVal::Obj(id) => self.remap_obj(id) == id,
            JsVal::Random(_) => false,
            _ => true,
        }
    }

    #[inline]
    fn accessor_unchanged(&self, accessor: &Accessor) -> bool {
        accessor.getter.is_none_or(|val| self.val_unchanged(val))
            && accessor.setter.is_none_or(|val| self.val_unchanged(val))
    }

    fn remap_val(&mut self, val: JsVal) -> JsVal {
        match val {
            JsVal::Obj(id) => JsVal::Obj(self.remap_obj(id)),
            JsVal::Random(old_rand) => {
                if let Some(&new_rand) = self.random_map.get(&old_rand) {
                    JsVal::Random(new_rand)
                } else {
                    let assigned = self.next_random;
                    self.next_random = self.next_random.saturating_add(1);
                    self.random_map.insert(old_rand, assigned);
                    JsVal::Random(assigned)
                }
            }
            other => other,
        }
    }

    fn remap_reaction(&mut self, reaction: &PromiseReaction) -> PromiseReaction {
        PromiseReaction {
            on_fulfilled: reaction.on_fulfilled.map(|val| self.remap_val(val)),
            on_rejected: reaction.on_rejected.map(|val| self.remap_val(val)),
            on_finally: reaction.on_finally.map(|val| self.remap_val(val)),
            finally_outcome: reaction
                .finally_outcome
                .map(|(is_rej, val)| (is_rej, self.remap_val(val))),
            derived_promise: reaction.derived_promise.map(|id| self.remap_obj(id)),
        }
    }
    fn remap_accessor(&mut self, accessor: &Accessor) -> Accessor {
        Accessor {
            getter: accessor.getter.map(|val| self.remap_val(val)),
            setter: accessor.setter.map(|val| self.remap_val(val)),
        }
    }
}

/// Canonicalizes `state` via deterministic BFS reachability from `root_env`, `microtasks`, and `timers`:
/// - Drops unreachable garbage objects and environments.
/// - Renumbers reachable `ObjId`s to `0..k` and `EnvId`s to `0..m` in canonical discovery order.
/// - Resolves `WeakMap` ephemeron reachability to a fixpoint and prunes dead `WeakMap`/`WeakSet` keys.
/// - Renumbers reachable `JsVal::Random(id)` values to `0..r` and clamps `random_count = r` (`TrimRandoms`).
pub fn canonicalize(state: &HeapState) -> HeapState {
    WALK_SCRATCH.with_borrow_mut(|walk| {
        walk.run(state);
        if walk.is_prefix_identity() {
            let objects = state.objects[..walk.obj_order.len()].iter().map(Arc::clone).collect();
            let envs = state.envs[..walk.env_order.len()].iter().map(Arc::clone).collect();
            return HeapState {
                objects,
                envs,
                root_env: EnvId(0),
                microtasks: state.microtasks.clone(),
                timers: state.timers.clone(),
                next_timer_id: state.next_timer_id,
                clock: state.clock,
                random_count: 0,
                runtime_violation: state.runtime_violation,
            };
        }
        rebuild_canonical(state, walk)
    })
}

/// Consumes `state` and returns its canonical form, reusing `state`'s `Vec<Arc<_>>` buffers
/// with zero allocations whenever reachable objects and environments are already in identity order.
pub(crate) fn canonicalize_owned(mut state: HeapState) -> HeapState {
    WALK_SCRATCH.with_borrow_mut(|walk| {
        walk.run(&state);
        if walk.is_prefix_identity() {
            state.objects.truncate(walk.obj_order.len());
            state.envs.truncate(walk.env_order.len());
            state.random_count = 0;
            return state;
        }
        rebuild_canonical(&state, walk)
    })
}

#[expect(
    clippy::too_many_lines,
    reason = "dispatch/lowering function kept unified to preserve control flow and parity"
)]
fn rebuild_canonical(state: &HeapState, walk: &WalkState) -> HeapState {
    let mut remapper = Remapper::new(&walk.obj_map, &walk.env_map);
    let can_reuse = !walk.has_random;

    let mut envs = Vec::with_capacity(walk.env_order.len());
    for &old_env in &walk.env_order {
        let env = state.get_env(old_env);
        if can_reuse
            && env.parent.is_none_or(|pid| remapper.remap_env(pid) == pid)
            && env.bindings.iter().all(|&(_, val)| remapper.val_unchanged(val))
            && env
                .live_imports
                .iter()
                .all(|&(_, target_env, _)| remapper.remap_env(target_env) == target_env)
        {
            envs.push(Arc::clone(&state.envs[old_env.index()]));
            continue;
        }
        let parent = env.parent.map(|pid| remapper.remap_env(pid));
        let bindings =
            env.bindings.iter().map(|&(name, val)| (name, remapper.remap_val(val))).collect();
        let live_imports = env
            .live_imports
            .iter()
            .map(|&(local, target_env, target_name)| {
                (local, remapper.remap_env(target_env), target_name)
            })
            .collect();
        envs.push(Arc::new(Environment { parent, bindings, live_imports }));
    }

    let mut objects = Vec::with_capacity(walk.obj_order.len());
    for &old_obj in &walk.obj_order {
        let rebuilt = match state.get_obj(old_obj) {
            JsObject::Bytes(_) | JsObject::Error { .. } | JsObject::Url { .. } => {
                objects.push(Arc::clone(&state.objects[old_obj.index()]));
                continue;
            }
            JsObject::Plain { proto, props, accessors } => {
                if can_reuse
                    && proto.is_none_or(|pid| remapper.remap_obj(pid) == pid)
                    && props.iter().all(|&(_, val)| remapper.val_unchanged(val))
                    && accessors.iter().all(|(_, acc)| remapper.accessor_unchanged(acc))
                {
                    objects.push(Arc::clone(&state.objects[old_obj.index()]));
                    continue;
                }
                JsObject::Plain {
                    proto: proto.map(|pid| remapper.remap_obj(pid)),
                    props: props.iter().map(|&(key, val)| (key, remapper.remap_val(val))).collect(),
                    accessors: accessors
                        .iter()
                        .map(|(key, acc)| (*key, remapper.remap_accessor(acc)))
                        .collect(),
                }
            }
            JsObject::Array(items) => {
                if can_reuse && items.iter().all(|&val| remapper.val_unchanged(val)) {
                    objects.push(Arc::clone(&state.objects[old_obj.index()]));
                    continue;
                }
                JsObject::Array(items.iter().map(|&val| remapper.remap_val(val)).collect())
            }
            JsObject::Map(entries) => {
                if can_reuse
                    && entries.iter().all(|&(key, val)| {
                        remapper.val_unchanged(key) && remapper.val_unchanged(val)
                    })
                {
                    objects.push(Arc::clone(&state.objects[old_obj.index()]));
                    continue;
                }
                JsObject::Map(
                    entries
                        .iter()
                        .map(|&(key, val)| (remapper.remap_val(key), remapper.remap_val(val)))
                        .collect(),
                )
            }
            JsObject::Set(items) => {
                if can_reuse && items.iter().all(|&val| remapper.val_unchanged(val)) {
                    objects.push(Arc::clone(&state.objects[old_obj.index()]));
                    continue;
                }
                JsObject::Set(items.iter().map(|&val| remapper.remap_val(val)).collect())
            }
            JsObject::WeakMap(entries) => {
                let mut kept: Vec<(ObjId, JsVal)> = entries
                    .iter()
                    .filter_map(|&(key_obj, val)| {
                        walk.obj_map[key_obj.index()].map(|new_key| (new_key, val))
                    })
                    .collect();
                kept.sort_by_key(|&(new_key, _)| new_key);
                let entries_out = kept
                    .into_iter()
                    .map(|(new_key, val)| (new_key, remapper.remap_val(val)))
                    .collect();
                JsObject::WeakMap(entries_out)
            }
            JsObject::WeakSet(items) => {
                let mut kept: Vec<ObjId> =
                    items.iter().filter_map(|&key_obj| walk.obj_map[key_obj.index()]).collect();
                kept.sort();
                kept.dedup();
                JsObject::WeakSet(kept)
            }
            JsObject::Closure { fn_id, env, bound_this, bound_args, props, accessors } => {
                if can_reuse
                    && remapper.remap_env(*env) == *env
                    && bound_this.is_none_or(|val| remapper.val_unchanged(val))
                    && bound_args.iter().all(|&val| remapper.val_unchanged(val))
                    && props.iter().all(|&(_, val)| remapper.val_unchanged(val))
                    && accessors.iter().all(|(_, acc)| remapper.accessor_unchanged(acc))
                {
                    objects.push(Arc::clone(&state.objects[old_obj.index()]));
                    continue;
                }
                JsObject::Closure {
                    fn_id: *fn_id,
                    env: remapper.remap_env(*env),
                    bound_this: bound_this.map(|val| remapper.remap_val(val)),
                    bound_args: bound_args.iter().map(|&val| remapper.remap_val(val)).collect(),
                    props: props.iter().map(|&(key, val)| (key, remapper.remap_val(val))).collect(),
                    accessors: accessors
                        .iter()
                        .map(|(key, acc)| (*key, remapper.remap_accessor(acc)))
                        .collect(),
                }
            }
            JsObject::Promise { state: promise_state, reactions, handled } => JsObject::Promise {
                state: match promise_state {
                    PromiseState::Pending => PromiseState::Pending,
                    PromiseState::Fulfilled(val) => {
                        PromiseState::Fulfilled(remapper.remap_val(*val))
                    }
                    PromiseState::Rejected(val) => PromiseState::Rejected(remapper.remap_val(*val)),
                },
                reactions: reactions
                    .iter()
                    .map(|reaction| remapper.remap_reaction(reaction))
                    .collect(),
                handled: *handled,
            },
        };
        objects.push(Arc::new(rebuilt));
    }

    let microtasks = state
        .microtasks
        .iter()
        .map(|task| match task {
            Microtask::PromiseReaction { reaction, is_rejection, argument } => {
                Microtask::PromiseReaction {
                    reaction: remapper.remap_reaction(reaction),
                    is_rejection: *is_rejection,
                    argument: remapper.remap_val(*argument),
                }
            }
            Microtask::Callback { callee, args } => Microtask::Callback {
                callee: remapper.remap_val(*callee),
                args: args.iter().map(|&val| remapper.remap_val(val)).collect(),
            },
        })
        .collect();

    let timers: Vec<Timer> = state
        .timers
        .iter()
        .map(|timer| Timer {
            id: timer.id,
            fire_at: timer.fire_at,
            callee: remapper.remap_val(timer.callee),
            args: timer.args.iter().map(|&val| remapper.remap_val(val)).collect(),
        })
        .collect();
    HeapState {
        objects,
        envs,
        root_env: EnvId(0),
        microtasks,
        timers,
        next_timer_id: state.next_timer_id,
        clock: state.clock,
        random_count: remapper.next_random,
        runtime_violation: state.runtime_violation,
    }
}

fn hash_reaction(reaction: &PromiseReaction, hasher: &mut impl Fingerprint64) {
    match reaction.on_fulfilled {
        Some(val) => {
            hasher.write_u8(1);
            val.fingerprint_with(hasher);
        }
        None => hasher.write_u8(0),
    }
    match reaction.on_rejected {
        Some(val) => {
            hasher.write_u8(1);
            val.fingerprint_with(hasher);
        }
        None => hasher.write_u8(0),
    }
    match reaction.on_finally {
        Some(val) => {
            hasher.write_u8(1);
            val.fingerprint_with(hasher);
        }
        None => hasher.write_u8(0),
    }
    match reaction.finally_outcome {
        Some((is_rej, val)) => {
            hasher.write_u8(1);
            hasher.write_bool(is_rej);
            val.fingerprint_with(hasher);
        }
        None => hasher.write_u8(0),
    }
    match reaction.derived_promise {
        Some(id) => {
            hasher.write_u8(1);
            hasher.write_u32(id.0);
        }
        None => hasher.write_u8(0),
    }
}

fn hash_accessors(accessors: &[(tla_core::Symbol, Accessor)], hasher: &mut impl Fingerprint64) {
    hasher.write_u64(accessors.len() as u64);
    for (key, acc) in accessors {
        key.with_str(|text| hasher.write_str(text));
        match acc.getter {
            Some(val) => {
                hasher.write_u8(1);
                val.fingerprint_with(hasher);
            }
            None => hasher.write_u8(0),
        }
        match acc.setter {
            Some(val) => {
                hasher.write_u8(1);
                val.fingerprint_with(hasher);
            }
            None => hasher.write_u8(0),
        }
    }
}

/// Computes a deterministic 64-bit `tla-fp64` structural fingerprint of a canonical `HeapState`.
#[expect(
    clippy::too_many_lines,
    reason = "dispatch/lowering function kept unified to preserve control flow and parity"
)]
pub fn fingerprint_heap(state: &HeapState, table: &Fp64Table) -> u64 {
    let mut hasher = TlcFp64Hasher::new(table);
    hasher.write_u32(state.root_env.0);
    hasher.write_i64(state.clock);
    hasher.write_u32(state.random_count);
    hasher.write_u32(state.next_timer_id);

    match state.runtime_violation {
        Some(msg) => {
            hasher.write_u8(1);
            hasher.write_str(msg);
        }
        None => hasher.write_u8(0),
    }

    hasher.write_u64(state.envs.len() as u64);
    for env in &state.envs {
        match env.parent {
            Some(pid) => {
                hasher.write_u8(1);
                hasher.write_u32(pid.0);
            }
            None => hasher.write_u8(0),
        }
        hasher.write_u64(env.bindings.len() as u64);
        for &(name, val) in &env.bindings {
            name.with_str(|text| hasher.write_str(text));
            val.fingerprint_with(&mut hasher);
        }
        hasher.write_u64(env.live_imports.len() as u64);
        for &(local, target_env, target_name) in &env.live_imports {
            local.with_str(|text| hasher.write_str(text));
            hasher.write_u32(target_env.0);
            target_name.with_str(|text| hasher.write_str(text));
        }
    }

    hasher.write_u64(state.objects.len() as u64);
    for obj in &state.objects {
        match obj.as_ref() {
            JsObject::Plain { proto, props, accessors } => {
                hasher.write_u8(10);
                match proto {
                    Some(pid) => {
                        hasher.write_u8(1);
                        hasher.write_u32(pid.0);
                    }
                    None => hasher.write_u8(0),
                }
                hasher.write_u64(props.len() as u64);
                for &(key, val) in props {
                    key.with_str(|text| hasher.write_str(text));
                    val.fingerprint_with(&mut hasher);
                }
                hash_accessors(accessors, &mut hasher);
            }
            JsObject::Array(items) => {
                hasher.write_u8(11);
                hasher.write_u64(items.len() as u64);
                for &item in items {
                    item.fingerprint_with(&mut hasher);
                }
            }
            JsObject::Bytes(bytes) => {
                hasher.write_u8(22);
                hasher.write_u64(bytes.len() as u64);
                for &byte in bytes {
                    hasher.write_u8(byte);
                }
            }
            JsObject::Map(entries) => {
                hasher.write_u8(12);
                hasher.write_u64(entries.len() as u64);
                for &(key, val) in entries {
                    key.fingerprint_with(&mut hasher);
                    val.fingerprint_with(&mut hasher);
                }
            }
            JsObject::Set(items) => {
                hasher.write_u8(13);
                hasher.write_u64(items.len() as u64);
                for &item in items {
                    item.fingerprint_with(&mut hasher);
                }
            }
            JsObject::WeakMap(entries) => {
                hasher.write_u8(14);
                hasher.write_u64(entries.len() as u64);
                for &(key, val) in entries {
                    hasher.write_u32(key.0);
                    val.fingerprint_with(&mut hasher);
                }
            }
            JsObject::WeakSet(items) => {
                hasher.write_u8(15);
                hasher.write_u64(items.len() as u64);
                for &key in items {
                    hasher.write_u32(key.0);
                }
            }
            JsObject::Closure { fn_id, env, bound_this, bound_args, props, accessors } => {
                hasher.write_u8(16);
                hasher.write_u32(fn_id.0);
                hasher.write_u32(env.0);
                match bound_this {
                    Some(val) => {
                        hasher.write_u8(1);
                        val.fingerprint_with(&mut hasher);
                    }
                    None => hasher.write_u8(0),
                }
                hasher.write_u64(bound_args.len() as u64);
                for &arg in bound_args {
                    arg.fingerprint_with(&mut hasher);
                }
                hasher.write_u64(props.len() as u64);
                for &(key, val) in props {
                    key.with_str(|text| hasher.write_str(text));
                    val.fingerprint_with(&mut hasher);
                }
                hash_accessors(accessors, &mut hasher);
            }
            JsObject::Error { name, message } => {
                hasher.write_u8(17);
                name.with_str(|text| hasher.write_str(text));
                message.with_str(|text| hasher.write_str(text));
            }
            JsObject::Url { href, protocol, host, pathname, search, hash } => {
                hasher.write_u8(18);
                href.with_str(|text| hasher.write_str(text));
                protocol.with_str(|text| hasher.write_str(text));
                host.with_str(|text| hasher.write_str(text));
                pathname.with_str(|text| hasher.write_str(text));
                search.with_str(|text| hasher.write_str(text));
                hash.with_str(|text| hasher.write_str(text));
            }
            JsObject::Promise { state: promise_state, reactions, handled } => {
                hasher.write_u8(19);
                hasher.write_bool(*handled);
                match promise_state {
                    PromiseState::Pending => hasher.write_u8(0),
                    PromiseState::Fulfilled(val) => {
                        hasher.write_u8(1);
                        val.fingerprint_with(&mut hasher);
                    }
                    PromiseState::Rejected(val) => {
                        hasher.write_u8(2);
                        val.fingerprint_with(&mut hasher);
                    }
                }
                hasher.write_u64(reactions.len() as u64);
                for reaction in reactions {
                    hash_reaction(reaction, &mut hasher);
                }
            }
        }
    }

    hasher.write_u64(state.microtasks.len() as u64);
    for task in &state.microtasks {
        match task {
            Microtask::PromiseReaction { reaction, is_rejection, argument } => {
                hasher.write_u8(20);
                hash_reaction(reaction, &mut hasher);
                hasher.write_bool(*is_rejection);
                argument.fingerprint_with(&mut hasher);
            }
            Microtask::Callback { callee, args } => {
                hasher.write_u8(21);
                callee.fingerprint_with(&mut hasher);
                hasher.write_u64(args.len() as u64);
                for &arg in args {
                    arg.fingerprint_with(&mut hasher);
                }
            }
        }
    }

    hasher.write_u64(state.timers.len() as u64);
    for timer in &state.timers {
        hasher.write_u8(23);
        hasher.write_u32(timer.id);
        hasher.write_i64(timer.fire_at);
        timer.callee.fingerprint_with(&mut hasher);
        hasher.write_u64(timer.args.len() as u64);
        for &arg in &timer.args {
            arg.fingerprint_with(&mut hasher);
        }
    }

    hasher.finish()
}
