use std::cell::RefCell;

use tla_core::TransitionSystem;

use crate::checker::{
    LivenessEvaluator, LivenessOptions, LivenessOutcome, LivenessSpec, LivenessStats,
    check_liveness,
};
use crate::formula::{ActionPredId, Formula, StatePredId};

/// Fairness annotation attached to a TypeScript model action.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum ActionFairness {
    #[default]
    None,
    Weak,
    Strong,
}

/// Temporal property classification for a TypeScript model property.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TsTemporalKind<T> {
    Always,
    AlwaysAction,
    Eventually,
    AlwaysEventually,
    EventuallyAlways,
    LeadsTo { target: T },
}

/// Descriptor for one TypeScript temporal property compiled into a `LivenessSpec`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TsTemporalPropSpec<T> {
    pub kind: TsTemporalKind<T>,
    pub arg_count: usize,
}

/// State predicate compiled from a TypeScript temporal property.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TsStatePred<T> {
    Prop { prop_idx: usize, args_idx: usize },
    LeadsToTarget { target: T, prop_idx: usize, args_idx: usize },
}

/// Action predicate compiled from a TypeScript fairness or `@always(before)` property.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TsActionPred {
    Label(&'static str),
    AlwaysBefore(usize),
}

/// Compiled TypeScript liveness specification and predicate lookup tables.
pub struct CompiledTsLiveness<T> {
    pub spec: LivenessSpec,
    pub state_preds: Vec<TsStatePred<T>>,
    pub action_preds: Vec<TsActionPred>,
}

fn conjoin_formulas(formulas: Vec<Formula>) -> Formula {
    if formulas.len() == 1 {
        formulas.into_iter().next().unwrap_or(Formula::Bool(true))
    } else {
        Formula::and(formulas)
    }
}

/// Builds a `LivenessSpec` and its state/action predicate lookup tables from TypeScript
/// action fairness annotations and temporal property descriptors.
#[must_use]
pub fn build_ts_liveness_spec<'a, T: Copy>(
    actions: impl IntoIterator<Item = (ActionFairness, &'a [&'static str])>,
    properties: &[TsTemporalPropSpec<T>],
) -> CompiledTsLiveness<T> {
    let mut fairness = Vec::new();
    let mut action_preds = Vec::new();
    let mut state_preds = Vec::new();

    for (action_fairness, labels) in actions {
        match action_fairness {
            ActionFairness::Weak => {
                for &label in labels {
                    let id = action_preds.len();
                    action_preds.push(TsActionPred::Label(label));
                    fairness.push(Formula::weak_fairness(id));
                }
            }
            ActionFairness::Strong => {
                for &label in labels {
                    let id = action_preds.len();
                    action_preds.push(TsActionPred::Label(label));
                    fairness.push(Formula::strong_fairness(id));
                }
            }
            ActionFairness::None => {}
        }
    }

    let mut prop_formulas = Vec::with_capacity(properties.len());
    for (prop_idx, prop) in properties.iter().enumerate() {
        match prop.kind {
            TsTemporalKind::AlwaysAction => {
                let id = action_preds.len();
                action_preds.push(TsActionPred::AlwaysBefore(prop_idx));
                prop_formulas.push(Formula::always(Formula::action(id)));
            }
            TsTemporalKind::Always
            | TsTemporalKind::Eventually
            | TsTemporalKind::AlwaysEventually
            | TsTemporalKind::EventuallyAlways => {
                let mut instances = Vec::with_capacity(prop.arg_count);
                for args_idx in 0..prop.arg_count {
                    let id = state_preds.len();
                    state_preds.push(TsStatePred::Prop { prop_idx, args_idx });
                    let atom = Formula::state(id);
                    instances.push(match prop.kind {
                        TsTemporalKind::Always => Formula::always(atom),
                        TsTemporalKind::Eventually => Formula::eventually(atom),
                        TsTemporalKind::AlwaysEventually => Formula::always_eventually(atom),
                        _ => Formula::eventually_always(atom),
                    });
                }
                prop_formulas.push(conjoin_formulas(instances));
            }
            TsTemporalKind::LeadsTo { target } => {
                let mut instances = Vec::with_capacity(prop.arg_count);
                for args_idx in 0..prop.arg_count {
                    let lhs_id = state_preds.len();
                    state_preds.push(TsStatePred::Prop { prop_idx, args_idx });
                    let rhs_id = state_preds.len();
                    state_preds.push(TsStatePred::LeadsToTarget { target, prop_idx, args_idx });
                    instances
                        .push(Formula::leads_to(Formula::state(lhs_id), Formula::state(rhs_id)));
                }
                prop_formulas.push(conjoin_formulas(instances));
            }
        }
    }

    let spec = LivenessSpec::with_fairness(conjoin_formulas(prop_formulas), fairness);
    CompiledTsLiveness { spec, state_preds, action_preds }
}

struct TsLivenessEvaluator<T, EvalState, EvalBefore> {
    state_preds: Vec<TsStatePred<T>>,
    action_preds: Vec<TsActionPred>,
    eval_state: EvalState,
    eval_always_before: EvalBefore,
    eval_error: RefCell<Option<String>>,
}

impl<T, EvalState, EvalBefore> TsLivenessEvaluator<T, EvalState, EvalBefore> {
    fn record_error(&self, message: String) {
        let mut slot = self.eval_error.borrow_mut();
        if slot.is_none() {
            *slot = Some(message);
        }
    }

    fn take_error(&self) -> Option<String> {
        self.eval_error.borrow_mut().take()
    }
}

impl<S, T, EvalState, EvalBefore> LivenessEvaluator<S>
    for TsLivenessEvaluator<T, EvalState, EvalBefore>
where
    T: Copy,
    EvalState: Fn(TsStatePred<T>, &S) -> Result<bool, String>,
    EvalBefore: Fn(usize, &S, &S) -> Result<bool, String>,
{
    fn eval_state_pred(&self, id: StatePredId, state: &S) -> bool {
        let Some(&pred) = self.state_preds.get(id) else {
            return false;
        };
        match (self.eval_state)(pred, state) {
            Ok(value) => value,
            Err(message) => {
                self.record_error(message);
                false
            }
        }
    }

    fn eval_action_pred(
        &self,
        id: ActionPredId,
        from: &S,
        to: &S,
        action: Option<&'static str>,
        is_stuttering: bool,
    ) -> bool {
        let Some(&pred) = self.action_preds.get(id) else {
            return false;
        };
        match pred {
            TsActionPred::Label(expected) => action == Some(expected),
            TsActionPred::AlwaysBefore(prop_idx) => {
                if is_stuttering {
                    return true;
                }
                match (self.eval_always_before)(prop_idx, from, to) {
                    Ok(value) => value,
                    Err(message) => {
                        self.record_error(message);
                        false
                    }
                }
            }
        }
    }
}

/// Runs liveness checking for a TypeScript `TransitionSystem` using shared fairness,
/// temporal formula construction, and predicate error-slot handling.
pub fn check_ts_liveness<'a, S, M, T, EvalState, EvalBefore>(
    system: &M,
    actions: impl IntoIterator<Item = (ActionFairness, &'a [&'static str])>,
    properties: &[TsTemporalPropSpec<T>],
    options: LivenessOptions,
    eval_state: EvalState,
    eval_always_before: EvalBefore,
) -> LivenessOutcome<S>
where
    S: Clone,
    M: TransitionSystem<State = S>,
    T: Copy,
    EvalState: Fn(TsStatePred<T>, &S) -> Result<bool, String>,
    EvalBefore: Fn(usize, &S, &S) -> Result<bool, String>,
{
    if properties.is_empty() {
        return LivenessOutcome::Ok(LivenessStats {
            distinct_states: 0,
            state_transitions: 0,
            product_nodes: 0,
            product_edges: 0,
            sccs_checked: 0,
        });
    }

    let compiled = build_ts_liveness_spec(actions, properties);
    let evaluator = TsLivenessEvaluator {
        state_preds: compiled.state_preds,
        action_preds: compiled.action_preds,
        eval_state,
        eval_always_before,
        eval_error: RefCell::new(None),
    };
    let outcome = check_liveness(system, &evaluator, &compiled.spec, options);
    if evaluator.take_error().is_some() {
        return LivenessOutcome::Incomplete(outcome.stats());
    }
    outcome
}
