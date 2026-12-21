use std::sync::Arc;

use tla_core::{Symbol, Transition, TransitionSystem, intern_label};
use tla_fp64::Fp64Table;
use tla_liveness::{
    LivenessOptions, LivenessOutcome, TsStatePred, TsTemporalKind, TsTemporalPropSpec,
    check_ts_liveness,
};

use crate::canonical::{canonicalize_owned, fingerprint_heap};
use crate::domains::cartesian_product;
use crate::error::HeapError;
use crate::eval::{ExecResult, call_root_function, init_heap_from_module};
use crate::heap::{Accessor, Environment, HeapState, JsObject, PromiseReaction, PromiseState};
use crate::ir::{HeapModule, HeapTemporalKind};
use crate::value::{EnvId, JsVal, ObjId};

/// A lowered TypeScript/JavaScript module executing over canonicalized `HeapState`
/// and implementing `tla_core::TransitionSystem`.
pub struct HeapModel {
    module: HeapModule,
    fp_table: Fp64Table,
    initial_states: Vec<HeapState>,
}

fn find_unhandled_rejection(heap: &HeapState) -> Option<JsVal> {
    for obj in &heap.objects {
        if let JsObject::Promise { state: PromiseState::Rejected(reason), handled: false, .. } =
            obj.as_ref()
        {
            return Some(*reason);
        }
    }
    None
}

/// Fast-path check: if `canonical` is already canonical and every `Arc` in `candidate`'s
/// live prefix is pointer-identical to `canonical` with unchanged roots/metadata, then
/// `canonicalize(&candidate)` is guaranteed to equal `*canonical` without running BFS.
fn heap_prefix_unchanged(candidate: &HeapState, canonical: &HeapState) -> bool {
    candidate.root_env == canonical.root_env
        && candidate.clock == canonical.clock
        && candidate.random_count == canonical.random_count
        && candidate.next_timer_id == canonical.next_timer_id
        && candidate.runtime_violation == canonical.runtime_violation
        && candidate.objects.len() >= canonical.objects.len()
        && candidate.envs.len() >= canonical.envs.len()
        && candidate.envs.iter().zip(&canonical.envs).all(|(lhs, rhs)| Arc::ptr_eq(lhs, rhs))
        && candidate.objects.iter().zip(&canonical.objects).all(|(lhs, rhs)| Arc::ptr_eq(lhs, rhs))
        && candidate.microtasks == canonical.microtasks
        && candidate.timers == canonical.timers
}

impl HeapModel {
    /// Builds a `HeapModel` by executing top-level module initialization and canonicalizing
    /// all initial states.
    pub fn new(module: HeapModule) -> Result<Self, HeapError> {
        let initial_states = if module.uninit_vars.is_empty() {
            let mut heap = HeapState::new();
            let res = init_heap_from_module(&mut heap, &module);
            if let Some(err) = res.engine_error {
                return Err(HeapError::Runtime { message: err });
            }
            if let Some(thrown) = res.thrown {
                return Err(HeapError::Runtime { message: format!("module init threw {thrown}") });
            }
            if let Some(reason) = find_unhandled_rejection(&heap) {
                heap.runtime_violation = Some(intern_label(&format!(
                    "UnhandledPromiseRejection: {}",
                    reason.to_primitive_string()
                )));
            }
            vec![canonicalize_owned(heap)]
        } else {
            let domains: Vec<Vec<_>> =
                module.uninit_vars.iter().map(|var| var.domain.clone()).collect();
            let mut states = Vec::new();
            for combo in cartesian_product(&domains) {
                let mut heap = HeapState::new();
                for (var, val_tpl) in module.uninit_vars.iter().zip(&combo) {
                    let val = val_tpl.materialize(&mut heap);
                    heap.define_binding(heap.root_env, var.name, val);
                }
                let res = init_heap_from_module(&mut heap, &module);
                if let Some(err) = res.engine_error {
                    return Err(HeapError::Runtime { message: err });
                }
                if res.exited {
                    continue;
                }
                if let Some(thrown) = res.thrown {
                    heap.runtime_violation =
                        Some(intern_label(&format!("Init threw {}", thrown.to_primitive_string())));
                } else if let Some(reason) = find_unhandled_rejection(&heap) {
                    heap.runtime_violation = Some(intern_label(&format!(
                        "UnhandledPromiseRejection: {}",
                        reason.to_primitive_string()
                    )));
                }
                states.push(canonicalize_owned(heap));
            }
            states
        };

        Ok(Self { module, fp_table: Fp64Table::new(0), initial_states })
    }

    pub fn module(&self) -> &HeapModule {
        &self.module
    }

    pub fn skipped(&self) -> &[String] {
        &self.module.skipped
    }

    pub fn has_liveness_properties(&self) -> bool {
        !self.module.temporal_properties.is_empty()
    }

    pub fn check_liveness(&self, options: LivenessOptions) -> LivenessOutcome<HeapState> {
        let properties: Vec<TsTemporalPropSpec<Symbol>> = self
            .module
            .temporal_properties
            .iter()
            .map(|prop| TsTemporalPropSpec {
                kind: match prop.kind {
                    HeapTemporalKind::Always => TsTemporalKind::Always,
                    HeapTemporalKind::AlwaysAction => TsTemporalKind::AlwaysAction,
                    HeapTemporalKind::Eventually => TsTemporalKind::Eventually,
                    HeapTemporalKind::AlwaysEventually => TsTemporalKind::AlwaysEventually,
                    HeapTemporalKind::EventuallyAlways => TsTemporalKind::EventuallyAlways,
                    HeapTemporalKind::LeadsTo { target } => TsTemporalKind::LeadsTo { target },
                },
                arg_count: prop.arg_tuples.len(),
            })
            .collect();

        check_ts_liveness(
            self,
            self.module
                .actions
                .iter()
                .map(|action| (action.fairness, action.arg_labels.as_slice())),
            &properties,
            options,
            |pred, state| {
                let (symbol, prop_idx, args_idx) = match pred {
                    TsStatePred::Prop { prop_idx, args_idx } => {
                        (self.module.temporal_properties[prop_idx].symbol, prop_idx, args_idx)
                    }
                    TsStatePred::LeadsToTarget { target, prop_idx, args_idx } => {
                        (target, prop_idx, args_idx)
                    }
                };
                let prop = &self.module.temporal_properties[prop_idx];
                let mut heap_copy = state.clone();
                let args: Vec<JsVal> = prop.arg_tuples[args_idx]
                    .iter()
                    .map(|tpl| tpl.materialize(&mut heap_copy))
                    .collect();
                let res = call_root_function(&mut heap_copy, &self.module, symbol, &args);
                if let Some(err) = res.engine_error {
                    return Err(format!("temporal predicate engine error: {err}"));
                }
                if let Some(thrown) = res.thrown {
                    return Err(format!(
                        "temporal predicate threw {}",
                        thrown.to_primitive_string()
                    ));
                }
                Ok(res.return_value.is_truthy())
            },
            |prop_idx, from, to| {
                let prop = &self.module.temporal_properties[prop_idx];
                let mut heap_copy = to.clone();
                let before_obj = import_before_snapshot(&mut heap_copy, from);
                let res = call_root_function(
                    &mut heap_copy,
                    &self.module,
                    prop.symbol,
                    &[JsVal::Obj(before_obj)],
                );
                if let Some(err) = res.engine_error {
                    return Err(format!("temporal predicate engine error: {err}"));
                }
                if let Some(thrown) = res.thrown {
                    return Err(format!(
                        "temporal predicate threw {}",
                        thrown.to_primitive_string()
                    ));
                }
                Ok(res.return_value.is_truthy())
            },
        )
    }
}

fn shift_val(val: JsVal, obj_off: u32) -> JsVal {
    match val {
        JsVal::Obj(id) => JsVal::Obj(ObjId(id.0 + obj_off)),
        other => other,
    }
}

fn shift_accessor(acc: &Accessor, obj_off: u32) -> Accessor {
    Accessor {
        getter: acc.getter.map(|v| shift_val(v, obj_off)),
        setter: acc.setter.map(|v| shift_val(v, obj_off)),
    }
}

fn import_before_snapshot(dest: &mut HeapState, from: &HeapState) -> ObjId {
    let obj_off = u32::try_from(dest.objects.len()).expect("heap object limit exceeded");
    let env_off = u32::try_from(dest.envs.len()).expect("heap env limit exceeded");

    for env in &from.envs {
        dest.envs.push(Arc::new(Environment {
            parent: env.parent.map(|e| EnvId(e.0 + env_off)),
            bindings: env.bindings.iter().map(|&(k, v)| (k, shift_val(v, obj_off))).collect(),
            live_imports: env
                .live_imports
                .iter()
                .map(|&(local, src_env, exp)| (local, EnvId(src_env.0 + env_off), exp))
                .collect(),
        }));
    }

    for obj in &from.objects {
        let shifted = match obj.as_ref() {
            JsObject::Plain { proto, props, accessors } => JsObject::Plain {
                proto: proto.map(|p| ObjId(p.0 + obj_off)),
                props: props.iter().map(|&(k, v)| (k, shift_val(v, obj_off))).collect(),
                accessors: accessors
                    .iter()
                    .map(|(k, a)| (*k, shift_accessor(a, obj_off)))
                    .collect(),
            },
            JsObject::Array(items) => {
                JsObject::Array(items.iter().map(|&v| shift_val(v, obj_off)).collect())
            }
            JsObject::Bytes(bytes) => JsObject::Bytes(bytes.clone()),
            JsObject::Map(entries) => JsObject::Map(
                entries
                    .iter()
                    .map(|&(k, v)| (shift_val(k, obj_off), shift_val(v, obj_off)))
                    .collect(),
            ),
            JsObject::Set(items) => {
                JsObject::Set(items.iter().map(|&v| shift_val(v, obj_off)).collect())
            }
            JsObject::WeakMap(entries) => JsObject::WeakMap(
                entries
                    .iter()
                    .map(|&(k, v)| (ObjId(k.0 + obj_off), shift_val(v, obj_off)))
                    .collect(),
            ),
            JsObject::WeakSet(items) => {
                JsObject::WeakSet(items.iter().map(|&id| ObjId(id.0 + obj_off)).collect())
            }
            JsObject::Closure { fn_id, env, bound_this, bound_args, props, accessors } => {
                JsObject::Closure {
                    fn_id: *fn_id,
                    env: EnvId(env.0 + env_off),
                    bound_this: bound_this.map(|v| shift_val(v, obj_off)),
                    bound_args: bound_args.iter().map(|&v| shift_val(v, obj_off)).collect(),
                    props: props.iter().map(|&(k, v)| (k, shift_val(v, obj_off))).collect(),
                    accessors: accessors
                        .iter()
                        .map(|(k, a)| (*k, shift_accessor(a, obj_off)))
                        .collect(),
                }
            }
            JsObject::Error { name, message } => JsObject::Error { name: *name, message: *message },
            JsObject::Url { href, protocol, host, pathname, search, hash } => JsObject::Url {
                href: *href,
                protocol: *protocol,
                host: *host,
                pathname: *pathname,
                search: *search,
                hash: *hash,
            },
            JsObject::Promise { state, reactions, handled } => JsObject::Promise {
                state: match *state {
                    PromiseState::Pending => PromiseState::Pending,
                    PromiseState::Fulfilled(v) => PromiseState::Fulfilled(shift_val(v, obj_off)),
                    PromiseState::Rejected(v) => PromiseState::Rejected(shift_val(v, obj_off)),
                },
                reactions: reactions
                    .iter()
                    .map(|r| PromiseReaction {
                        on_fulfilled: r.on_fulfilled.map(|v| shift_val(v, obj_off)),
                        on_rejected: r.on_rejected.map(|v| shift_val(v, obj_off)),
                        on_finally: r.on_finally.map(|v| shift_val(v, obj_off)),
                        finally_outcome: r
                            .finally_outcome
                            .map(|(is_rej, v)| (is_rej, shift_val(v, obj_off))),
                        derived_promise: r.derived_promise.map(|id| ObjId(id.0 + obj_off)),
                    })
                    .collect(),
                handled: *handled,
            },
        };
        dest.objects.push(Arc::new(shifted));
    }

    let props: Vec<(Symbol, JsVal)> = from.envs[from.root_env.index()]
        .bindings
        .iter()
        .map(|&(k, v)| (k, shift_val(v, obj_off)))
        .collect();
    dest.alloc_obj(JsObject::Plain { proto: None, props, accessors: Vec::new() })
}

impl TransitionSystem for HeapModel {
    type State = HeapState;

    fn init_states(&self, out: &mut Vec<Self::State>) {
        out.extend(self.initial_states.iter().cloned());
    }

    fn next_states(&self, state: &Self::State, out: &mut Vec<Transition<Self::State>>) {
        if state.runtime_violation.is_some() {
            return;
        }
        for action in &self.module.actions {
            for (arg_idx, arg_templates) in action.arg_tuples.iter().enumerate() {
                let mut next_heap = state.clone();
                let args: Vec<_> =
                    arg_templates.iter().map(|tpl| tpl.materialize(&mut next_heap)).collect();
                let res: ExecResult =
                    call_root_function(&mut next_heap, &self.module, action.symbol, &args);

                if let Some(err) = res.engine_error {
                    let label = action.arg_labels[arg_idx];
                    next_heap.runtime_violation =
                        Some(intern_label(&format!("{} engine error: {err}", action.name)));
                    out.push(Transition::new(Some(label), canonicalize_owned(next_heap)));
                    continue;
                }
                if res.exited {
                    continue;
                }
                if let Some(thrown) = res.thrown {
                    if action.expects_throw {
                        continue;
                    }
                    let label = action.arg_labels[arg_idx];
                    next_heap.runtime_violation = Some(intern_label(&format!(
                        "{} threw {}",
                        action.name,
                        thrown.to_primitive_string()
                    )));
                    out.push(Transition::new(Some(label), canonicalize_owned(next_heap)));
                    continue;
                }

                if let Some(reason) = find_unhandled_rejection(&next_heap) {
                    let label = action.arg_labels[arg_idx];
                    next_heap.runtime_violation = Some(intern_label(&format!(
                        "UnhandledPromiseRejection: {}",
                        reason.to_primitive_string()
                    )));
                    out.push(Transition::new(Some(label), canonicalize_owned(next_heap)));
                    continue;
                }

                if heap_prefix_unchanged(&next_heap, state) {
                    continue;
                }
                let canonical = canonicalize_owned(next_heap);
                if canonical == *state {
                    continue;
                }
                let label = action.arg_labels[arg_idx];
                out.push(Transition::new(Some(label), canonical));
            }
        }
    }

    fn check_invariants(&self, state: &Self::State) -> Option<&'static str> {
        if let Some(violation) = state.runtime_violation {
            return Some(violation);
        }
        for inv in &self.module.invariants {
            let mut heap_copy = state.clone();
            let res = call_root_function(&mut heap_copy, &self.module, inv.symbol, &[]);
            if let Some(err) = res.engine_error {
                return Some(intern_label(&format!("{} engine error: {err}", inv.name)));
            }
            if let Some(thrown) = res.thrown {
                return Some(intern_label(&format!(
                    "{} threw {}",
                    inv.name,
                    thrown.to_primitive_string()
                )));
            }
            let effective_val = match res.return_value {
                JsVal::Obj(id) => match heap_copy.get_obj(id) {
                    JsObject::Promise { state: PromiseState::Fulfilled(inner), .. } => *inner,
                    JsObject::Promise { state: PromiseState::Rejected(reason), .. } => {
                        return Some(intern_label(&format!(
                            "{} threw {}",
                            inv.name,
                            reason.to_primitive_string()
                        )));
                    }
                    JsObject::Promise { state: PromiseState::Pending, .. } => {
                        return Some(intern_label(&format!(
                            "{} engine error: async invariant returned a promise that never settles",
                            inv.name
                        )));
                    }
                    _ => res.return_value,
                },
                other => other,
            };
            if !heap_prefix_unchanged(&heap_copy, state) && canonicalize_owned(heap_copy) != *state
            {
                return Some(intern_label(&format!(
                    "{} engine error: invariant mutated heap state",
                    inv.name
                )));
            }
            if !effective_val.is_truthy() {
                return Some(inv.name);
            }
        }
        None
    }

    fn fingerprint(&self, state: &Self::State) -> u64 {
        fingerprint_heap(state, &self.fp_table)
    }

    fn format_state(&self, state: &Self::State) -> String {
        state.format_summary()
    }
}
