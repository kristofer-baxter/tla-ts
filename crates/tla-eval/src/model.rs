use std::cell::RefCell;
use std::fmt::Write as _;

use tla_core::{Fingerprint64, SplitMixHasher, Transition, TransitionSystem, Value, intern_label};
use tla_liveness::{
    LivenessOptions, LivenessOutcome, TsStatePred, TsTemporalKind, TsTemporalPropSpec,
    check_ts_liveness,
};

use crate::domains::cartesian_product;
use crate::eval::{FnCall, ModuleEnv, exec_function_cow, is_truthy};
use crate::ir::{LoweredModule, TemporalPropKind};

struct EvalScratch {
    vars: Vec<Value>,
    locals: Vec<Value>,
}

thread_local! {
    static EVAL_SCRATCH: RefCell<EvalScratch> = const {
        RefCell::new(EvalScratch { vars: Vec::new(), locals: Vec::new() })
    };
}

/// Compact storage for state variable values: inline for 0–2 variables (zero heap allocation),
/// boxed slice for 3+ variables.
#[derive(Clone, Debug, PartialEq, Eq)]
enum StateVars {
    Empty,
    One(Value),
    Two([Value; 2]),
    Many(Box<[Value]>),
}

impl StateVars {
    #[inline]
    fn from_vec(mut vars: Vec<Value>) -> Self {
        match vars.len() {
            0 => Self::Empty,
            1 => Self::One(vars.pop().expect("len checked to be 1")),
            2 => {
                let second = vars.pop().expect("len checked to be 2");
                let first = vars.pop().expect("len checked to be 2");
                Self::Two([first, second])
            }
            _ => Self::Many(vars.into_boxed_slice()),
        }
    }

    #[inline]
    fn take_from_buf(buf: &mut [Value]) -> Self {
        let undef = crate::ir::undefined_value();
        match buf {
            [] => Self::Empty,
            [single] => Self::One(std::mem::replace(single, undef)),
            [first, second] => Self::Two([
                std::mem::replace(first, undef.clone()),
                std::mem::replace(second, undef),
            ]),
            many => {
                let mut out = Vec::with_capacity(many.len());
                for slot in many {
                    out.push(std::mem::replace(slot, undef.clone()));
                }
                Self::Many(out.into_boxed_slice())
            }
        }
    }

    #[inline]
    fn as_slice(&self) -> &[Value] {
        match self {
            Self::Empty => &[],
            Self::One(single) => std::slice::from_ref(single),
            Self::Two(pair) => pair.as_slice(),
            Self::Many(many) => many,
        }
    }
}

/// Runtime state of a lowered TypeScript model.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvalState {
    vars: StateVars,
    pub runtime_violation: Option<&'static str>,
}

impl EvalState {
    /// Returns the ordered slice of state variable values.
    #[inline]
    pub fn vars(&self) -> &[Value] {
        self.vars.as_slice()
    }
}

/// A lowered TypeScript module implementing `tla_core::TransitionSystem`.
pub struct TsModel {
    module: LoweredModule,
}

impl TsModel {
    pub fn new(module: LoweredModule) -> Self {
        Self { module }
    }

    pub fn module(&self) -> &LoweredModule {
        &self.module
    }

    pub fn has_liveness_properties(&self) -> bool {
        !self.module.temporal_properties.is_empty()
    }

    fn eval_temporal_call(&self, call: FnCall<'_>, state_vars: &[Value]) -> Result<bool, String> {
        let env = ModuleEnv { constants: &self.module.constants, helpers: &self.module.helpers };
        EVAL_SCRATCH.with(|cell| {
            let mut scratch = cell.borrow_mut();
            let EvalScratch { vars: vars_buf, locals: locals_buf } = &mut *scratch;
            let res = exec_function_cow(call, env, state_vars, vars_buf, locals_buf);
            vars_buf.clear();
            locals_buf.clear();
            if let Some(err) = res.engine_error {
                return Err(format!("temporal predicate engine error: {err}"));
            }
            if let Some(thrown) = res.thrown {
                return Err(format!("temporal predicate threw {thrown}"));
            }
            Ok(is_truthy(&res.return_value))
        })
    }

    pub fn check_liveness(&self, options: LivenessOptions) -> LivenessOutcome<EvalState> {
        let properties: Vec<TsTemporalPropSpec<usize>> = self
            .module
            .temporal_properties
            .iter()
            .map(|prop| TsTemporalPropSpec {
                kind: match prop.kind {
                    TemporalPropKind::Always => TsTemporalKind::Always,
                    TemporalPropKind::AlwaysAction => TsTemporalKind::AlwaysAction,
                    TemporalPropKind::Eventually => TsTemporalKind::Eventually,
                    TemporalPropKind::AlwaysEventually => TsTemporalKind::AlwaysEventually,
                    TemporalPropKind::EventuallyAlways => TsTemporalKind::EventuallyAlways,
                    TemporalPropKind::LeadsTo { target_helper } => {
                        TsTemporalKind::LeadsTo { target: target_helper }
                    }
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
                let call = match pred {
                    TsStatePred::Prop { prop_idx, args_idx } => {
                        let prop = &self.module.temporal_properties[prop_idx];
                        FnCall {
                            body: &prop.body,
                            param_slots: &prop.param_slots,
                            args: &prop.arg_tuples[args_idx],
                            local_count: prop.local_count,
                        }
                    }
                    TsStatePred::LeadsToTarget { target: helper_idx, prop_idx, args_idx } => {
                        let helper = &self.module.helpers[helper_idx];
                        let prop = &self.module.temporal_properties[prop_idx];
                        FnCall {
                            body: &helper.body,
                            param_slots: &helper.param_slots,
                            args: &prop.arg_tuples[args_idx],
                            local_count: helper.local_count,
                        }
                    }
                };
                self.eval_temporal_call(call, state.vars())
            },
            |prop_idx, from, to| {
                let prop = &self.module.temporal_properties[prop_idx];
                let fields: Vec<(tla_core::Symbol, Value)> = self
                    .module
                    .state_vars
                    .iter()
                    .zip(from.vars().iter())
                    .map(|(var, val)| (var.symbol, val.clone()))
                    .collect();
                let before_arg = [Value::record(fields)];
                self.eval_temporal_call(
                    FnCall {
                        body: &prop.body,
                        param_slots: &prop.param_slots,
                        args: &before_arg,
                        local_count: prop.local_count,
                    },
                    to.vars(),
                )
            },
        )
    }
}

impl TransitionSystem for TsModel {
    type State = EvalState;

    fn init_states(&self, out: &mut Vec<Self::State>) {
        let domains: Vec<Vec<Value>> =
            self.module.state_vars.iter().map(|var| var.initial_values.clone()).collect();
        let env = ModuleEnv { constants: &self.module.constants, helpers: &self.module.helpers };
        let mut locals_buf = Vec::new();
        let mut write_buf = Vec::new();

        for mut vars in cartesian_product(&domains) {
            if self.module.init_guards.is_empty() {
                out.push(EvalState { vars: StateVars::from_vec(vars), runtime_violation: None });
                continue;
            }
            let mut rejected = false;
            let mut violation = None;
            for (guard, local_count) in &self.module.init_guards {
                let res = exec_function_cow(
                    FnCall {
                        body: std::slice::from_ref(guard),
                        param_slots: &[],
                        args: &[],
                        local_count: *local_count,
                    },
                    env,
                    &vars,
                    &mut write_buf,
                    &mut locals_buf,
                );
                if res.did_mutate {
                    std::mem::swap(&mut vars, &mut write_buf);
                }
                if let Some(err) = res.engine_error {
                    violation = Some(intern_label(&format!("Init engine error: {err}")));
                    break;
                }
                if res.exited {
                    rejected = true;
                    break;
                }
                if let Some(thrown) = res.thrown {
                    violation = Some(intern_label(&format!("Init threw {thrown}")));
                    break;
                }
            }
            if !rejected {
                out.push(EvalState {
                    vars: StateVars::from_vec(vars),
                    runtime_violation: violation,
                });
            }
        }
    }

    fn next_states(&self, state: &Self::State, out: &mut Vec<Transition<Self::State>>) {
        if state.runtime_violation.is_some() || self.module.actions.is_empty() {
            return;
        }
        let state_vars = state.vars();
        let env = ModuleEnv { constants: &self.module.constants, helpers: &self.module.helpers };
        EVAL_SCRATCH.with(|cell| {
            let mut scratch = cell.borrow_mut();
            let EvalScratch { vars: vars_buf, locals: locals_buf } = &mut *scratch;

            for action in &self.module.actions {
                for (arg_idx, args) in action.arg_tuples.iter().enumerate() {
                    let res = exec_function_cow(
                        FnCall {
                            body: &action.body,
                            param_slots: &action.param_slots,
                            args,
                            local_count: action.local_count,
                        },
                        env,
                        state_vars,
                        vars_buf,
                        locals_buf,
                    );
                    if let Some(err) = res.engine_error {
                        let label = action.arg_labels[arg_idx];
                        let violation_label =
                            intern_label(&format!("{} engine error: {}", action.name, err));
                        let next_vars = if res.did_mutate {
                            StateVars::take_from_buf(vars_buf)
                        } else {
                            state.vars.clone()
                        };
                        out.push(Transition::new(
                            Some(label),
                            EvalState { vars: next_vars, runtime_violation: Some(violation_label) },
                        ));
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
                        let violation_label =
                            intern_label(&format!("{} threw {}", action.name, thrown));
                        let next_vars = if res.did_mutate {
                            StateVars::take_from_buf(vars_buf)
                        } else {
                            state.vars.clone()
                        };
                        out.push(Transition::new(
                            Some(label),
                            EvalState { vars: next_vars, runtime_violation: Some(violation_label) },
                        ));
                        continue;
                    }
                    if !res.did_mutate {
                        continue;
                    }
                    let label = action.arg_labels[arg_idx];
                    out.push(Transition::new(
                        Some(label),
                        EvalState {
                            vars: StateVars::take_from_buf(vars_buf),
                            runtime_violation: None,
                        },
                    ));
                }
            }

            vars_buf.clear();
            locals_buf.clear();
        });
    }

    fn check_invariants(&self, state: &Self::State) -> Option<&'static str> {
        if let Some(violation) = state.runtime_violation {
            return Some(violation);
        }
        if self.module.invariants.is_empty() {
            return None;
        }
        let state_vars = state.vars();
        let env = ModuleEnv { constants: &self.module.constants, helpers: &self.module.helpers };
        EVAL_SCRATCH.with(|cell| {
            let mut scratch = cell.borrow_mut();
            let EvalScratch { vars: vars_buf, locals: locals_buf } = &mut *scratch;
            let mut failed = None;

            for inv in &self.module.invariants {
                let res = exec_function_cow(
                    FnCall {
                        body: &inv.body,
                        param_slots: &[],
                        args: &[],
                        local_count: inv.local_count,
                    },
                    env,
                    state_vars,
                    vars_buf,
                    locals_buf,
                );
                if let Some(err) = res.engine_error {
                    failed = Some(intern_label(&format!("{} engine error: {}", inv.name, err)));
                    break;
                }
                if let Some(thrown) = res.thrown {
                    failed = Some(intern_label(&format!("{} threw {}", inv.name, thrown)));
                    break;
                }
                if !is_truthy(&res.return_value) {
                    failed = Some(inv.name);
                    break;
                }
            }

            vars_buf.clear();
            locals_buf.clear();
            failed
        })
    }

    fn fingerprint(&self, state: &Self::State) -> u64 {
        let mut hasher = SplitMixHasher::new();
        for var in state.vars() {
            hash_value_fast(var, &mut hasher);
        }
        if let Some(violation) = state.runtime_violation {
            hasher.write_u8(0xff);
            hasher.write_str(violation);
        }
        hasher.finish()
    }

    fn format_state(&self, state: &Self::State) -> String {
        let mut out = String::new();
        let vars = state.vars();
        for (index, var) in self.module.state_vars.iter().enumerate() {
            if index > 0 {
                out.push('\n');
            }
            write!(out, "/\\ {} = {}", var.name, vars[index])
                .expect("writing to a String cannot fail");
        }
        if let Some(violation) = state.runtime_violation {
            if !out.is_empty() {
                out.push('\n');
            }
            write!(out, "/\\ __exception__ = {violation}")
                .expect("writing to a String cannot fail");
        }
        out
    }
}

pub fn format_action_label(name: &'static str, args: &[Value]) -> &'static str {
    if args.is_empty() {
        return name;
    }
    let mut text = String::from(name);
    text.push('(');
    for (index, arg) in args.iter().enumerate() {
        if index > 0 {
            text.push_str(", ");
        }
        write!(text, "{arg}").expect("writing to a String cannot fail");
    }
    text.push(')');
    intern_label(&text)
}

#[inline]
fn hash_value_fast(val: &Value, hasher: &mut SplitMixHasher) {
    match val {
        Value::Bool(flag) => {
            hasher.write_u64(1 | (u64::from(*flag) << 8));
        }
        Value::Int(num) => {
            if (*num << 8) >> 8 == *num {
                hasher.write_u64(2 | (num.cast_unsigned() << 8));
            } else {
                hasher.write_u8(10);
                hasher.write_i64(*num);
            }
        }
        Value::Str(sym) => {
            hasher.write_u64(3 | (u64::from(sym.id()) << 8));
        }
        Value::ModelValue(sym) => {
            hasher.write_u64(4 | (u64::from(sym.id()) << 8));
        }
        Value::Tuple(elems) => {
            hasher.write_u64(5 | ((elems.len() as u64) << 8));
            for elem in elems.iter() {
                hash_value_fast(elem, hasher);
            }
        }
        Value::Set(elems) => {
            hasher.write_u64(6 | ((elems.len() as u64) << 8));
            for elem in elems.iter() {
                hash_value_fast(elem, hasher);
            }
        }
        Value::Record(fields) => {
            hasher.write_u64(7 | ((fields.len() as u64) << 8));
            for (key, field_val) in fields.iter() {
                hasher.write_u32(key.id());
                hash_value_fast(field_val, hasher);
            }
        }
        Value::Map(entries) => {
            hasher.write_u64(8 | ((entries.len() as u64) << 8));
            for (key, entry_val) in entries.iter() {
                hash_value_fast(key, hasher);
                hash_value_fast(entry_val, hasher);
            }
        }
        Value::OrderedSet(elems) => {
            hasher.write_u64(9 | ((elems.len() as u64) << 8));
            for elem in elems.iter() {
                hash_value_fast(elem, hasher);
            }
        }
    }
}
