use crate::eval::{Control, Evaluator, MAX_MICROTASKS};
use crate::heap::{JsObject, Microtask, PromiseReaction, PromiseState};
use crate::value::{JsVal, ObjId};

impl Evaluator<'_> {
    pub(crate) fn drain_microtasks_inner(&mut self) -> Control {
        self.drain_microtasks_until(None)
    }

    pub(crate) fn drain_microtasks_until(&mut self, stop_when_settled: Option<ObjId>) -> Control {
        let mut count = 0usize;
        loop {
            while !self.heap.microtasks.is_empty() {
                count += 1;
                if count > MAX_MICROTASKS {
                    return Control::EngineError(String::from("microtask queue limit exceeded"));
                }
                let task = self.heap.microtasks.remove(0);
                match self.step_microtask(task) {
                    Control::Normal(_) => {}
                    other => return other,
                }
            }

            if self.is_promise_settled(stop_when_settled) || self.heap.timers.is_empty() {
                break;
            }
            count += 1;
            if count > MAX_MICROTASKS {
                return Control::EngineError(String::from("timer queue limit exceeded"));
            }
            match self.fire_next_timer() {
                Control::Normal(_) => {}
                other => return other,
            }
        }
        Control::Normal(JsVal::Undefined)
    }

    fn is_promise_settled(&self, target: Option<ObjId>) -> bool {
        let Some(target_pid) = target else {
            return false;
        };
        !matches!(
            self.heap.get_obj(target_pid),
            JsObject::Promise { state: PromiseState::Pending, .. }
        )
    }

    fn step_microtask(&mut self, task: Microtask) -> Control {
        match task {
            Microtask::Callback { callee, args } => {
                match self.call_value(callee, JsVal::Undefined, &args) {
                    Control::Normal(_) | Control::Return(_) => Control::Normal(JsVal::Undefined),
                    other => other,
                }
            }
            Microtask::PromiseReaction { reaction, is_rejection, argument } => {
                self.deliver_promise_reaction(&reaction, is_rejection, argument)
            }
        }
    }

    fn deliver_promise_reaction(
        &mut self,
        reaction: &PromiseReaction,
        is_rejection: bool,
        argument: JsVal,
    ) -> Control {
        if let Some((orig_is_rejection, orig_arg)) = reaction.finally_outcome {
            if let Some(derived) = reaction.derived_promise {
                if is_rejection {
                    self.reject_promise(derived, argument);
                } else {
                    self.propagate_settlement(derived, orig_is_rejection, orig_arg);
                }
            }
            return Control::Normal(JsVal::Undefined);
        }

        if let Some(finally_fn) = reaction.on_finally {
            return self.run_finally_reaction(
                finally_fn,
                reaction.derived_promise,
                is_rejection,
                argument,
            );
        }

        let handler = if is_rejection { reaction.on_rejected } else { reaction.on_fulfilled };
        let Some(handler_val) = handler else {
            if let Some(derived) = reaction.derived_promise {
                self.propagate_settlement(derived, is_rejection, argument);
            }
            return Control::Normal(JsVal::Undefined);
        };

        match self.call_value(handler_val, JsVal::Undefined, &[argument]) {
            Control::Normal(res) | Control::Return(res) => {
                if let Some(derived) = reaction.derived_promise {
                    self.resolve_promise(derived, res);
                }
                Control::Normal(JsVal::Undefined)
            }
            Control::Throw(err) => {
                if let Some(derived) = reaction.derived_promise {
                    self.reject_promise(derived, err);
                }
                Control::Normal(JsVal::Undefined)
            }
            other => other,
        }
    }

    fn run_finally_reaction(
        &mut self,
        finally_fn: JsVal,
        derived_promise: Option<ObjId>,
        is_rejection: bool,
        argument: JsVal,
    ) -> Control {
        match self.call_value(finally_fn, JsVal::Undefined, &[]) {
            Control::Normal(res) | Control::Return(res) => {
                if let Some(derived) = derived_promise {
                    self.settle_finally_result(derived, res, is_rejection, argument);
                }
                Control::Normal(JsVal::Undefined)
            }
            Control::Throw(err) => {
                if let Some(derived) = derived_promise {
                    self.reject_promise(derived, err);
                }
                Control::Normal(JsVal::Undefined)
            }
            other => other,
        }
    }

    fn settle_finally_result(
        &mut self,
        derived: ObjId,
        res: JsVal,
        is_rejection: bool,
        argument: JsVal,
    ) {
        let Some((res_id, state)) = self.take_promise_state(res) else {
            self.propagate_settlement(derived, is_rejection, argument);
            return;
        };
        if let JsObject::Promise { handled, .. } = self.heap.get_obj_mut(res_id) {
            *handled = true;
        }
        match state {
            PromiseState::Rejected(err) => self.reject_promise(derived, err),
            PromiseState::Fulfilled(_) => {
                self.propagate_settlement(derived, is_rejection, argument);
            }
            PromiseState::Pending => {
                let adopt = PromiseReaction {
                    on_fulfilled: None,
                    on_rejected: None,
                    on_finally: None,
                    finally_outcome: Some((is_rejection, argument)),
                    derived_promise: Some(derived),
                };
                if let JsObject::Promise { reactions, .. } = self.heap.get_obj_mut(res_id) {
                    reactions.push(adopt);
                }
            }
        }
    }

    fn take_promise_state(&self, val: JsVal) -> Option<(ObjId, PromiseState)> {
        let JsVal::Obj(res_id) = val else {
            return None;
        };
        match self.heap.get_obj(res_id) {
            JsObject::Promise { state, .. } => Some((res_id, state.clone())),
            _ => None,
        }
    }

    fn propagate_settlement(&mut self, derived: ObjId, is_rejection: bool, argument: JsVal) {
        if is_rejection {
            self.reject_promise(derived, argument);
        } else {
            self.resolve_promise(derived, argument);
        }
    }

    fn fire_next_timer(&mut self) -> Control {
        let mut best_idx = 0usize;
        for idx in 1..self.heap.timers.len() {
            if self.heap.timers[idx].fire_at < self.heap.timers[best_idx].fire_at {
                best_idx = idx;
            }
        }
        let timer = self.heap.timers.remove(best_idx);
        if timer.fire_at > self.heap.clock {
            self.heap.clock = timer.fire_at;
        }
        match self.call_value(timer.callee, JsVal::Undefined, &timer.args) {
            Control::Normal(_) | Control::Return(_) => Control::Normal(JsVal::Undefined),
            other => other,
        }
    }

    pub(crate) fn resolve_promise(&mut self, promise_id: ObjId, val: JsVal) {
        if let JsVal::Obj(inner_id) = val
            && inner_id != promise_id
            && let JsObject::Promise { state, .. } = self.heap.get_obj(inner_id).clone()
        {
            if let JsObject::Promise { handled, .. } = self.heap.get_obj_mut(inner_id) {
                *handled = true;
            }
            match state {
                PromiseState::Fulfilled(inner_val) => {
                    self.settle_promise(promise_id, false, inner_val);
                }
                PromiseState::Rejected(reason) => {
                    self.settle_promise(promise_id, true, reason);
                }
                PromiseState::Pending => {
                    let reaction = PromiseReaction {
                        on_fulfilled: None,
                        on_rejected: None,
                        on_finally: None,
                        finally_outcome: None,
                        derived_promise: Some(promise_id),
                    };
                    if let JsObject::Promise { reactions, .. } = self.heap.get_obj_mut(inner_id) {
                        reactions.push(reaction);
                    }
                }
            }
            return;
        }
        self.settle_promise(promise_id, false, val);
    }

    pub(crate) fn reject_promise(&mut self, promise_id: ObjId, reason: JsVal) {
        self.settle_promise(promise_id, true, reason);
    }

    pub(crate) fn settle_promise(&mut self, promise_id: ObjId, is_rejection: bool, val: JsVal) {
        let reactions = match self.heap.get_obj_mut(promise_id) {
            JsObject::Promise { state, reactions, .. } => {
                if !matches!(state, PromiseState::Pending) {
                    return;
                }
                *state = if is_rejection {
                    PromiseState::Rejected(val)
                } else {
                    PromiseState::Fulfilled(val)
                };
                std::mem::take(reactions)
            }
            _ => return,
        };
        for reaction in reactions {
            self.heap.enqueue_microtask(Microtask::PromiseReaction {
                reaction,
                is_rejection,
                argument: val,
            });
        }
    }

    pub(crate) fn call_promise_method(
        &mut self,
        id: ObjId,
        method: &str,
        args: &[JsVal],
    ) -> Control {
        let non_nullish = |index: usize| {
            args.get(index).copied().filter(|v| !matches!(v, JsVal::Undefined | JsVal::Null))
        };
        match method {
            "then" | "catch" => {
                let (on_fulfilled, on_rejected) = if method == "catch" {
                    (None, non_nullish(0))
                } else {
                    (non_nullish(0), non_nullish(1))
                };
                let derived = self.attach_promise_reaction(id, on_fulfilled, on_rejected, None);
                Control::Normal(JsVal::Obj(derived))
            }
            "finally" => {
                let derived = self.attach_promise_reaction(id, None, None, non_nullish(0));
                Control::Normal(JsVal::Obj(derived))
            }
            _ => Control::Throw(self.alloc_error(
                "TypeError",
                &format!("Promise.prototype.{method} is not a function"),
            )),
        }
    }

    fn attach_promise_reaction(
        &mut self,
        id: ObjId,
        on_fulfilled: Option<JsVal>,
        on_rejected: Option<JsVal>,
        on_finally: Option<JsVal>,
    ) -> ObjId {
        if let JsObject::Promise { handled, .. } = self.heap.get_obj_mut(id) {
            *handled = true;
        }
        let derived = self.heap.alloc_obj(JsObject::Promise {
            state: PromiseState::Pending,
            reactions: Vec::new(),
            handled: false,
        });
        let reaction = PromiseReaction {
            on_fulfilled,
            on_rejected,
            on_finally,
            finally_outcome: None,
            derived_promise: Some(derived),
        };
        let current_state = match self.heap.get_obj(id) {
            JsObject::Promise { state, .. } => state.clone(),
            _ => PromiseState::Pending,
        };
        match current_state {
            PromiseState::Pending => {
                if let JsObject::Promise { reactions, .. } = self.heap.get_obj_mut(id) {
                    reactions.push(reaction);
                }
            }
            PromiseState::Fulfilled(val) => {
                self.heap.enqueue_microtask(Microtask::PromiseReaction {
                    reaction,
                    is_rejection: false,
                    argument: val,
                });
            }
            PromiseState::Rejected(reason) => {
                self.heap.enqueue_microtask(Microtask::PromiseReaction {
                    reaction,
                    is_rejection: true,
                    argument: reason,
                });
            }
        }
        derived
    }
}
