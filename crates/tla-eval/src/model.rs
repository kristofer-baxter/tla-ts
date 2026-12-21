use std::fmt::Write as _;

use tla_core::{Fingerprint64, TlcFp64Hasher, Transition, TransitionSystem, Value, intern_label};
use tla_fp64::Fp64Table;
use tla_liveness::{
    LivenessOptions, LivenessOutcome, TsStatePred, TsTemporalKind, TsTemporalPropSpec,
    check_ts_liveness,
};

use crate::domains::cartesian_product;
use crate::eval::{exec_function, is_truthy};
use crate::ir::{LoweredModule, TemporalPropKind};

/// Runtime state of a lowered TypeScript model.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvalState {
    pub vars: Vec<Value>,
    pub runtime_violation: Option<&'static str>,
}

/// A lowered TypeScript module implementing `tla_core::TransitionSystem`.
pub struct TsModel {
    module: LoweredModule,
    fp_table: Fp64Table,
}

impl TsModel {
    pub fn new(module: LoweredModule) -> Self {
        Self { module, fp_table: Fp64Table::new(0) }
    }

    pub fn module(&self) -> &LoweredModule {
        &self.module
    }

    pub fn has_liveness_properties(&self) -> bool {
        !self.module.temporal_properties.is_empty()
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
                let mut vars_copy = state.vars.clone();
                let res = match pred {
                    TsStatePred::Prop { prop_idx, args_idx } => {
                        let prop = &self.module.temporal_properties[prop_idx];
                        exec_function(
                            &prop.body,
                            &prop.param_slots,
                            &prop.arg_tuples[args_idx],
                            prop.local_count,
                            &self.module.constants,
                            &self.module.helpers,
                            &mut vars_copy,
                        )
                    }
                    TsStatePred::LeadsToTarget { target: helper_idx, prop_idx, args_idx } => {
                        let helper = &self.module.helpers[helper_idx];
                        let prop = &self.module.temporal_properties[prop_idx];
                        exec_function(
                            &helper.body,
                            &helper.param_slots,
                            &prop.arg_tuples[args_idx],
                            helper.local_count,
                            &self.module.constants,
                            &self.module.helpers,
                            &mut vars_copy,
                        )
                    }
                };
                if let Some(err) = res.engine_error {
                    return Err(format!("temporal predicate engine error: {err}"));
                }
                if let Some(thrown) = res.thrown {
                    return Err(format!("temporal predicate threw {thrown}"));
                }
                Ok(is_truthy(&res.return_value))
            },
            |prop_idx, from, to| {
                let prop = &self.module.temporal_properties[prop_idx];
                let fields: Vec<(tla_core::Symbol, Value)> = self
                    .module
                    .state_vars
                    .iter()
                    .zip(from.vars.iter())
                    .map(|(var, val)| (var.symbol, val.clone()))
                    .collect();
                let before_arg = [Value::record(fields)];
                let mut vars_copy = to.vars.clone();
                let res = exec_function(
                    &prop.body,
                    &prop.param_slots,
                    &before_arg,
                    prop.local_count,
                    &self.module.constants,
                    &self.module.helpers,
                    &mut vars_copy,
                );
                if let Some(err) = res.engine_error {
                    return Err(format!("temporal predicate engine error: {err}"));
                }
                if let Some(thrown) = res.thrown {
                    return Err(format!("temporal predicate threw {thrown}"));
                }
                Ok(is_truthy(&res.return_value))
            },
        )
    }
}

impl TransitionSystem for TsModel {
    type State = EvalState;

    fn init_states(&self, out: &mut Vec<Self::State>) {
        let domains: Vec<Vec<Value>> =
            self.module.state_vars.iter().map(|var| var.initial_values.clone()).collect();

        for mut vars in cartesian_product(&domains) {
            if self.module.init_guards.is_empty() {
                out.push(EvalState { vars, runtime_violation: None });
                continue;
            }
            let mut rejected = false;
            let mut violation = None;
            for (guard, local_count) in &self.module.init_guards {
                let res = exec_function(
                    std::slice::from_ref(guard),
                    &[],
                    &[],
                    *local_count,
                    &self.module.constants,
                    &self.module.helpers,
                    &mut vars,
                );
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
                out.push(EvalState { vars, runtime_violation: violation });
            }
        }
    }

    fn next_states(&self, state: &Self::State, out: &mut Vec<Transition<Self::State>>) {
        if state.runtime_violation.is_some() {
            return;
        }
        for action in &self.module.actions {
            for (arg_idx, args) in action.arg_tuples.iter().enumerate() {
                let mut next_vars = state.vars.clone();
                let res = exec_function(
                    &action.body,
                    &action.param_slots,
                    args,
                    action.local_count,
                    &self.module.constants,
                    &self.module.helpers,
                    &mut next_vars,
                );
                if let Some(err) = res.engine_error {
                    let label = action.arg_labels[arg_idx];
                    let violation_label =
                        intern_label(&format!("{} engine error: {}", action.name, err));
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
                    EvalState { vars: next_vars, runtime_violation: None },
                ));
            }
        }
    }

    fn check_invariants(&self, state: &Self::State) -> Option<&'static str> {
        if let Some(violation) = state.runtime_violation {
            return Some(violation);
        }
        for inv in &self.module.invariants {
            let mut vars_copy = state.vars.clone();
            let res = exec_function(
                &inv.body,
                &[],
                &[],
                inv.local_count,
                &self.module.constants,
                &self.module.helpers,
                &mut vars_copy,
            );
            if let Some(err) = res.engine_error {
                return Some(intern_label(&format!("{} engine error: {}", inv.name, err)));
            }
            if let Some(thrown) = res.thrown {
                return Some(intern_label(&format!("{} threw {}", inv.name, thrown)));
            }
            if !is_truthy(&res.return_value) {
                return Some(inv.name);
            }
        }
        None
    }

    fn fingerprint(&self, state: &Self::State) -> u64 {
        let mut hasher = TlcFp64Hasher::new(&self.fp_table);
        for var in &state.vars {
            var.fingerprint_with(&mut hasher);
        }
        if let Some(violation) = state.runtime_violation {
            hasher.write_u8(0xff);
            hasher.write_str(violation);
        }
        hasher.finish()
    }

    fn format_state(&self, state: &Self::State) -> String {
        let mut out = String::new();
        for (index, var) in self.module.state_vars.iter().enumerate() {
            if index > 0 {
                out.push('\n');
            }
            write!(out, "/\\ {} = {}", var.name, state.vars[index])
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
