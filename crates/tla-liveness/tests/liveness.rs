use tla_core::{Fingerprint64, SplitMixHasher, Transition, TransitionSystem};
use tla_liveness::{
    ActionPredId, Formula, LiveExpr, LivenessEvaluator, LivenessOptions, LivenessOutcome,
    LivenessSpec, SimulateConfig, SimulateOutcome, StatePredId, check_liveness,
    format_lasso_counterexample, format_simulation_outcome, simulate, to_nnf,
};

fn fp_i64(value: i64) -> u64 {
    let mut hasher = SplitMixHasher::new();
    hasher.write_i64(value);
    hasher.finish()
}

fn fp_pair(first: i64, second: i64) -> u64 {
    let mut hasher = SplitMixHasher::new();
    hasher.write_i64(first);
    hasher.write_i64(second);
    hasher.finish()
}

/// Simple counter: `0 -> 1 -> 2 -> ... -> max` (stops at `max`).
struct BoundedCounter {
    max: i64,
}

impl TransitionSystem for BoundedCounter {
    type State = i64;

    fn init_states(&self, out: &mut Vec<Self::State>) {
        out.push(0);
    }

    fn next_states(&self, state: &Self::State, out: &mut Vec<Transition<Self::State>>) {
        if *state < self.max {
            out.push(Transition::new(Some("Inc"), state + 1));
        }
    }

    fn check_invariants(&self, _state: &Self::State) -> Option<&'static str> {
        None
    }

    fn fingerprint(&self, state: &Self::State) -> u64 {
        fp_i64(*state)
    }

    fn format_state(&self, state: &Self::State) -> String {
        format!("x = {state}")
    }
}

struct CounterEval {
    goal: i64,
}

impl LivenessEvaluator<i64> for CounterEval {
    fn eval_state_pred(&self, id: StatePredId, state: &i64) -> bool {
        match id {
            0 => *state == self.goal,
            1 => *state == 1,
            2 => *state >= self.goal,
            _ => false,
        }
    }

    fn eval_action_pred(
        &self,
        id: ActionPredId,
        _from: &i64,
        _to: &i64,
        action: Option<&'static str>,
        _is_stuttering: bool,
    ) -> bool {
        match id {
            0 => action == Some("Inc"),
            _ => false,
        }
    }
}

#[test]
fn eventually_passes_with_wf_and_fails_without_wf() {
    let model = BoundedCounter { max: 3 };
    let eval = CounterEval { goal: 3 };

    // Without WF: system can stutter forever at x = 0, violating <>(x = 3).
    let spec_unfair = LivenessSpec::new(Formula::eventually(Formula::state(0)));
    let outcome_unfair = check_liveness(&model, &eval, &spec_unfair, LivenessOptions::default());
    match outcome_unfair {
        LivenessOutcome::Violation(lasso) => {
            assert!(!lasso.cycle.is_empty());
            assert!(lasso.cycle.iter().all(|step| step.state != 3));
            let formatted = format_lasso_counterexample(&model, &lasso);
            assert!(formatted.contains("Error: Temporal properties were violated."));
            assert!(formatted.contains("Back to state"));
        }
        LivenessOutcome::Ok(_) | LivenessOutcome::Incomplete(_) => {
            panic!("expected <>(x = 3) to fail without WF")
        }
    }

    // With WF(Inc): system must eventually reach x = 3.
    let spec_fair = LivenessSpec::with_fairness(
        Formula::eventually(Formula::state(0)),
        vec![Formula::weak_fairness(0)],
    );
    let outcome_fair = check_liveness(&model, &eval, &spec_fair, LivenessOptions::default());
    assert!(outcome_fair.is_ok(), "expected <>(x = 3) to pass under WF(Inc)");
}

/// Request-Response model:
/// `state = (req, ack)` in `{0,1} x {0,1}`:
/// - `SendReq`: `(0, 0) -> (1, 0)`
/// - `SendAck`: `(1, 0) -> (1, 1)`
/// - `Reset`: `(1, 1) -> (0, 0)`
/// - Optional `DropReq` (when `can_stall` is true): `(1, 0) -> (1, 0)` or `(1, 0) -> (2, 0)` stuck state
struct RequestResponse {
    can_stall: bool,
}

impl TransitionSystem for RequestResponse {
    type State = (i64, i64);

    fn init_states(&self, out: &mut Vec<Self::State>) {
        out.push((0, 0));
    }

    fn next_states(&self, state: &Self::State, out: &mut Vec<Transition<Self::State>>) {
        match *state {
            (0, 0) => out.push(Transition::new(Some("SendReq"), (1, 0))),
            (1, 0) => {
                out.push(Transition::new(Some("SendAck"), (1, 1)));
                if self.can_stall {
                    out.push(Transition::new(Some("Stall"), (2, 0)));
                }
            }
            (1, 1) => out.push(Transition::new(Some("Reset"), (0, 0))),
            _ => {}
        }
    }

    fn check_invariants(&self, _state: &Self::State) -> Option<&'static str> {
        None
    }

    fn fingerprint(&self, state: &Self::State) -> u64 {
        fp_pair(state.0, state.1)
    }

    fn format_state(&self, state: &Self::State) -> String {
        format!("req = {}, ack = {}", state.0, state.1)
    }
}

struct ReqRespEval;

impl LivenessEvaluator<(i64, i64)> for ReqRespEval {
    fn eval_state_pred(&self, id: StatePredId, state: &(i64, i64)) -> bool {
        match id {
            0 => state.0 == 1 && state.1 == 0, // P: request pending
            1 => state.1 == 1,                 // Q: acknowledged
            _ => false,
        }
    }

    fn eval_action_pred(
        &self,
        id: ActionPredId,
        _from: &(i64, i64),
        _to: &(i64, i64),
        action: Option<&'static str>,
        _is_stuttering: bool,
    ) -> bool {
        match id {
            0 => action == Some("SendAck"),
            _ => false,
        }
    }
}

#[test]
fn leads_to_passes_and_fails_with_lasso() {
    let property = Formula::leads_to(Formula::state(0), Formula::state(1));

    // Clean model with WF(SendAck): P ~> Q holds.
    let good_model = RequestResponse { can_stall: false };
    let spec = LivenessSpec::with_fairness(property.clone(), vec![Formula::weak_fairness(0)]);
    let outcome = check_liveness(&good_model, &ReqRespEval, &spec, LivenessOptions::default());
    assert!(outcome.is_ok(), "expected P ~> Q to pass under WF(SendAck)");

    // Buggy model with Stall transition `(1,0) -> (2,0)`: P ~> Q fails even with WF(SendAck).
    let bad_model = RequestResponse { can_stall: true };
    let bad_outcome = check_liveness(&bad_model, &ReqRespEval, &spec, LivenessOptions::default());
    match bad_outcome {
        LivenessOutcome::Violation(lasso) => {
            // Prefix must visit (1, 0) where P holds, then cycle at (2, 0) where Q never holds.
            let all_states: Vec<(i64, i64)> =
                lasso.prefix.iter().chain(lasso.cycle.iter()).map(|step| step.state).collect();
            assert!(all_states.contains(&(1, 0)));
            assert!(lasso.cycle.iter().all(|step| step.state.1 == 0));
        }
        LivenessOutcome::Ok(_) | LivenessOutcome::Incomplete(_) => {
            panic!("expected P ~> Q to fail when Stall is possible")
        }
    }
}

/// Cyclic 3-state machine `0 -> 1 -> 2 -> 0` (optionally with an absorbing branch `1 -> 3`).
struct RingModel {
    has_trap: bool,
}

impl TransitionSystem for RingModel {
    type State = i64;

    fn init_states(&self, out: &mut Vec<Self::State>) {
        out.push(0);
    }

    fn next_states(&self, state: &Self::State, out: &mut Vec<Transition<Self::State>>) {
        match *state {
            0 => out.push(Transition::new(Some("Step"), 1)),
            1 => {
                out.push(Transition::new(Some("Step"), 2));
                if self.has_trap {
                    out.push(Transition::new(Some("Trap"), 3));
                }
            }
            2 => out.push(Transition::new(Some("Step"), 0)),
            _ => {}
        }
    }

    fn check_invariants(&self, _state: &Self::State) -> Option<&'static str> {
        None
    }

    fn fingerprint(&self, state: &Self::State) -> u64 {
        fp_i64(*state)
    }

    fn format_state(&self, state: &Self::State) -> String {
        format!("pos = {state}")
    }
}

struct RingEval;

impl LivenessEvaluator<i64> for RingEval {
    fn eval_state_pred(&self, id: StatePredId, state: &i64) -> bool {
        match id {
            0 => *state == 2, // visits 2
            _ => false,
        }
    }

    fn eval_action_pred(
        &self,
        id: ActionPredId,
        _from: &i64,
        _to: &i64,
        action: Option<&'static str>,
        _is_stuttering: bool,
    ) -> bool {
        match id {
            0 => action == Some("Step"),
            _ => false,
        }
    }
}

#[test]
fn recurrence_always_eventually_passes_and_fails() {
    let property = Formula::always_eventually(Formula::state(0));
    let spec = LivenessSpec::with_fairness(property, vec![Formula::weak_fairness(0)]);

    let ring = RingModel { has_trap: false };
    assert!(
        check_liveness(&ring, &RingEval, &spec, LivenessOptions::default()).is_ok(),
        "expected []<>(pos = 2) to pass on fair ring"
    );

    let trapped = RingModel { has_trap: true };
    match check_liveness(&trapped, &RingEval, &spec, LivenessOptions::default()) {
        LivenessOutcome::Violation(lasso) => {
            assert!(lasso.cycle.iter().all(|step| step.state != 2));
        }
        LivenessOutcome::Ok(_) | LivenessOutcome::Incomplete(_) => {
            panic!("expected []<>(pos = 2) to fail with trap state")
        }
    }
}

#[test]
fn stabilization_eventually_always_passes_and_fails() {
    // On BoundedCounter { max: 3 } with WF(Inc), <>[](x = 3) holds because x reaches 3 and stays at 3 forever.
    let counter = BoundedCounter { max: 3 };
    let eval = CounterEval { goal: 3 };
    let spec = LivenessSpec::with_fairness(
        Formula::eventually_always(Formula::state(0)),
        vec![Formula::weak_fairness(0)],
    );
    assert!(
        check_liveness(&counter, &eval, &spec, LivenessOptions::default()).is_ok(),
        "expected <>[](x = 3) to pass on fair bounded counter"
    );

    // On RingModel { has_trap: false } with WF(Step), <>[](pos = 2) fails because it keeps cycling 0->1->2->0.
    let ring = RingModel { has_trap: false };
    let ring_spec = LivenessSpec::with_fairness(
        Formula::eventually_always(Formula::state(0)),
        vec![Formula::weak_fairness(0)],
    );
    match check_liveness(&ring, &RingEval, &ring_spec, LivenessOptions::default()) {
        LivenessOutcome::Violation(lasso) => {
            assert!(lasso.cycle.iter().any(|step| step.state != 2));
        }
        LivenessOutcome::Ok(_) | LivenessOutcome::Incomplete(_) => {
            panic!("expected <>[](pos = 2) to fail on oscillating ring")
        }
    }
}

/// Classic WF vs SF spec:
/// - `x = 0` (init): `Toggle01` (`0 -> 1`)
/// - `x = 1`: `Toggle10` (`1 -> 0`) and `Finish` (`1 -> 2`)
/// - `x = 2`: done (only stuttering)
///
/// Property: `<>(x = 2)`
/// Under `WF(Toggle01) /\ WF(Finish)`: FAILS with lasso `0 -> 1 -> 0` (because `Finish` is disabled at `0`).
/// Under `WF(Toggle01) /\ SF(Finish)`: PASSES (because `Finish` is enabled infinitely often at `1`).
struct WfVsSfModel;

impl TransitionSystem for WfVsSfModel {
    type State = i64;

    fn init_states(&self, out: &mut Vec<Self::State>) {
        out.push(0);
    }

    fn next_states(&self, state: &Self::State, out: &mut Vec<Transition<Self::State>>) {
        match *state {
            0 => out.push(Transition::new(Some("Toggle01"), 1)),
            1 => {
                out.push(Transition::new(Some("Toggle10"), 0));
                out.push(Transition::new(Some("Finish"), 2));
            }
            _ => {}
        }
    }

    fn check_invariants(&self, _state: &Self::State) -> Option<&'static str> {
        None
    }

    fn fingerprint(&self, state: &Self::State) -> u64 {
        fp_i64(*state)
    }

    fn format_state(&self, state: &Self::State) -> String {
        format!("x = {state}")
    }
}

struct WfVsSfEval;

impl LivenessEvaluator<i64> for WfVsSfEval {
    fn eval_state_pred(&self, id: StatePredId, state: &i64) -> bool {
        id == 0 && *state == 2
    }

    fn eval_action_pred(
        &self,
        id: ActionPredId,
        _from: &i64,
        _to: &i64,
        action: Option<&'static str>,
        _is_stuttering: bool,
    ) -> bool {
        match id {
            0 => action == Some("Toggle01"),
            1 => action == Some("Finish"),
            _ => false,
        }
    }
}

#[test]
fn wf_fails_with_lasso_while_sf_passes_on_intermittently_enabled_action() {
    let property = Formula::eventually(Formula::state(0));

    // WF(Toggle01) /\ WF(Finish) => <>(x = 2) MUST FAIL with 0 <-> 1 cycle!
    let wf_spec = LivenessSpec::with_fairness(
        property.clone(),
        vec![Formula::weak_fairness(0), Formula::weak_fairness(1)],
    );
    match check_liveness(&WfVsSfModel, &WfVsSfEval, &wf_spec, LivenessOptions::default()) {
        LivenessOutcome::Violation(lasso) => {
            let cycle_states: Vec<i64> = lasso.cycle.iter().map(|step| step.state).collect();
            assert!(
                cycle_states.contains(&0) && cycle_states.contains(&1),
                "expected 0 <-> 1 cycle in lasso, got {cycle_states:?}"
            );
            assert!(!cycle_states.contains(&2));
        }
        LivenessOutcome::Ok(_) | LivenessOutcome::Incomplete(_) => {
            panic!("expected WF(Finish) to fail on intermittently enabled Finish")
        }
    }

    // WF(Toggle01) /\ SF(Finish) => <>(x = 2) MUST PASS!
    let sf_spec = LivenessSpec::with_fairness(
        property,
        vec![Formula::weak_fairness(0), Formula::strong_fairness(1)],
    );
    let sf_outcome =
        check_liveness(&WfVsSfModel, &WfVsSfEval, &sf_spec, LivenessOptions::default());
    assert!(sf_outcome.is_ok(), "expected SF(Finish) to pass on intermittently enabled Finish");
}

/// Action property `[][x' >= x]_x`: passes when monotonic, fails when a `Reset` step drops `x`.
struct MonotonicModel {
    allow_reset: bool,
}

impl TransitionSystem for MonotonicModel {
    type State = i64;

    fn init_states(&self, out: &mut Vec<Self::State>) {
        out.push(0);
    }

    fn next_states(&self, state: &Self::State, out: &mut Vec<Transition<Self::State>>) {
        if *state < 3 {
            out.push(Transition::new(Some("Inc"), state + 1));
        }
        if self.allow_reset && *state == 2 {
            out.push(Transition::new(Some("Reset"), 0));
        }
    }

    fn check_invariants(&self, _state: &Self::State) -> Option<&'static str> {
        None
    }

    fn fingerprint(&self, state: &Self::State) -> u64 {
        fp_i64(*state)
    }

    fn format_state(&self, state: &Self::State) -> String {
        format!("x = {state}")
    }
}

struct MonotonicEval;

impl LivenessEvaluator<i64> for MonotonicEval {
    fn eval_state_pred(&self, _id: StatePredId, _state: &i64) -> bool {
        false
    }

    fn eval_action_pred(
        &self,
        id: ActionPredId,
        from: &i64,
        to: &i64,
        _action: Option<&'static str>,
        is_stuttering: bool,
    ) -> bool {
        // [x' >= x]_x: holds on stuttering or when `to >= from`.
        id == 0 && (is_stuttering || *to >= *from)
    }
}

#[test]
fn action_predicate_always_monotonic_passes_and_detects_violation() {
    let property = Formula::always(Formula::action(0));
    let spec = LivenessSpec::new(property);

    let monotonic = MonotonicModel { allow_reset: false };
    assert!(
        check_liveness(&monotonic, &MonotonicEval, &spec, LivenessOptions::default()).is_ok(),
        "expected [][x' >= x]_x to pass when only Inc and stuttering occur"
    );

    let non_monotonic = MonotonicModel { allow_reset: true };
    match check_liveness(&non_monotonic, &MonotonicEval, &spec, LivenessOptions::default()) {
        LivenessOutcome::Violation(lasso) => {
            let trace_actions: Vec<Option<&'static str>> =
                lasso.prefix.iter().chain(lasso.cycle.iter()).map(|step| step.action).collect();
            assert!(
                trace_actions.contains(&Some("Reset")) || lasso.loop_action == Some("Reset"),
                "expected Reset action in counterexample trace, got {trace_actions:?}"
            );
        }
        LivenessOutcome::Ok(_) | LivenessOutcome::Incomplete(_) => {
            panic!("expected [][x' >= x]_x to fail when Reset is enabled")
        }
    }
}

#[test]
fn iterative_tarjan_handles_deep_state_graph_without_stack_overflow() {
    let deep = BoundedCounter { max: 2_500 };
    let eval = CounterEval { goal: 2_500 };
    let spec = LivenessSpec::with_fairness(
        Formula::eventually(Formula::state(0)),
        vec![Formula::weak_fairness(0)],
    );
    let outcome = check_liveness(&deep, &eval, &spec, LivenessOptions::default());
    assert!(outcome.is_ok());
    assert_eq!(outcome.stats().distinct_states, 2_501);
}

#[test]
fn nnf_pushes_negation_through_temporal_operators() {
    // ~(WF(0)) = ~([]<>(~ENABLED(0)) \/ []<>(<<0>>)) = <>[](ENABLED(0)) /\ <>[](~<<0>>)
    let formula = Formula::negate(Formula::always(Formula::eventually(Formula::state(0))));
    let nnf = to_nnf(&formula);
    assert_eq!(
        nnf,
        LiveExpr::Eventually(Box::new(LiveExpr::Always(Box::new(LiveExpr::Not(Box::new(
            LiveExpr::StatePred(0)
        ))))))
    );
}

/// `DieHard` water-jug puzzle (3-gallon and 5-gallon jugs; invariant `big != 4` is violated!).
struct DieHard;

impl TransitionSystem for DieHard {
    type State = (i64, i64);

    fn init_states(&self, out: &mut Vec<Self::State>) {
        out.push((0, 0));
    }

    fn next_states(&self, state: &Self::State, out: &mut Vec<Transition<Self::State>>) {
        let (small, big) = *state;
        out.push(Transition::new(Some("FillSmall"), (3, big)));
        out.push(Transition::new(Some("FillBig"), (small, 5)));
        out.push(Transition::new(Some("EmptySmall"), (0, big)));
        out.push(Transition::new(Some("EmptyBig"), (small, 0)));
        let pour_s_to_b = small.min(5 - big);
        out.push(Transition::new(Some("SmallToBig"), (small - pour_s_to_b, big + pour_s_to_b)));
        let pour_b_to_s = big.min(3 - small);
        out.push(Transition::new(Some("BigToSmall"), (small + pour_b_to_s, big - pour_b_to_s)));
    }

    fn check_invariants(&self, state: &Self::State) -> Option<&'static str> {
        if state.1 == 4 { Some("NotSolved") } else { None }
    }

    fn fingerprint(&self, state: &Self::State) -> u64 {
        fp_pair(state.0, state.1)
    }

    fn format_state(&self, state: &Self::State) -> String {
        format!("small = {}, big = {}", state.0, state.1)
    }
}

#[test]
fn deterministic_simulate_finds_invariant_violation_reproducibly() {
    let config = SimulateConfig { num_traces: 500, max_depth: 50, seed: 42, check_deadlock: true };

    let first = simulate(&DieHard, config);
    let second = simulate(&DieHard, config);

    match (&first, &second) {
        (
            SimulateOutcome::InvariantViolation { invariant: inv1, trace: trace1, stats: stats1 },
            SimulateOutcome::InvariantViolation { invariant: inv2, trace: trace2, stats: stats2 },
        ) => {
            assert_eq!(*inv1, "NotSolved");
            assert_eq!(*inv2, "NotSolved");
            assert_eq!(stats1, stats2);
            assert_eq!(trace1.len(), trace2.len());
            for (step1, step2) in trace1.iter().zip(trace2.iter()) {
                assert_eq!(step1.state, step2.state);
                assert_eq!(step1.action, step2.action);
            }
            assert_eq!(trace1.last().map(|step| step.state.1), Some(4));
            let formatted = format_simulation_outcome(&DieHard, &first);
            assert!(formatted.contains("Error: Invariant NotSolved is violated."));
        }
        _ => panic!("expected deterministic invariant violation on DieHard"),
    }
}

#[test]
fn simulate_detects_deadlock_when_enabled() {
    let model = BoundedCounter { max: 3 };

    let with_deadlock = simulate(
        &model,
        SimulateConfig { num_traces: 10, max_depth: 10, seed: 7, check_deadlock: true },
    );
    match with_deadlock {
        SimulateOutcome::Deadlock { trace, .. } => {
            assert_eq!(trace.last().map(|step| step.state), Some(3));
        }
        _ => panic!("expected deadlock at x = 3"),
    }

    let without_deadlock = simulate(
        &model,
        SimulateConfig { num_traces: 10, max_depth: 10, seed: 7, check_deadlock: false },
    );
    assert!(without_deadlock.is_ok());
    assert_eq!(without_deadlock.stats().traces_completed, 10);
}

#[test]
fn trivial_boolean_properties_and_tableau_structure() {
    let model = BoundedCounter { max: 2 };
    let eval = CounterEval { goal: 2 };

    // TRUE property always holds.
    let spec_true = LivenessSpec::new(Formula::bool_const(true));
    assert!(check_liveness(&model, &eval, &spec_true, LivenessOptions::default()).is_ok());

    // FALSE property always fails with a minimal 1-state stuttering cycle.
    let spec_false = LivenessSpec::new(Formula::bool_const(false));
    match check_liveness(&model, &eval, &spec_false, LivenessOptions::default()) {
        LivenessOutcome::Violation(lasso) => {
            assert_eq!(lasso.cycle.len(), 1);
            assert!(lasso.loop_is_stuttering);
        }
        LivenessOutcome::Ok(_) | LivenessOutcome::Incomplete(_) => {
            panic!("expected FALSE property to fail")
        }
    }

    // Direct tableau construction for <>P has at least 2 initial particles (P now vs Next(<>P)).
    let nnf = to_nnf(&Formula::eventually(Formula::state(0)));
    let tableau = tla_liveness::build_tableau(&nnf);
    assert!(tableau.initial_count >= 2);
    assert!(tableau.nodes.len() >= tableau.initial_count);
}

#[test]
fn liveness_returns_incomplete_when_max_states_truncates_graph() {
    let model = BoundedCounter { max: 3 };
    let eval = CounterEval { goal: 3 };
    let spec = LivenessSpec::new(Formula::always(!Formula::state(0)));

    let outcome = check_liveness(
        &model,
        &eval,
        &spec,
        LivenessOptions { max_states: Some(1), allow_stuttering: true },
    );
    assert!(!outcome.is_ok());
    match outcome {
        LivenessOutcome::Incomplete(stats) => {
            assert_eq!(stats.distinct_states, 1);
        }
        LivenessOutcome::Ok(_) | LivenessOutcome::Violation(_) => {
            panic!("expected LivenessOutcome::Incomplete when max_states truncates graph")
        }
    }
}

struct ConstraintBoundedCounter {
    init: i64,
    bound: i64,
    fail_invariant_above: Option<i64>,
}

impl TransitionSystem for ConstraintBoundedCounter {
    type State = i64;

    fn init_states(&self, out: &mut Vec<Self::State>) {
        out.push(self.init);
    }

    fn next_states(&self, state: &Self::State, out: &mut Vec<Transition<Self::State>>) {
        out.push(Transition::new(Some("Inc"), state + 1));
    }

    fn satisfies_constraint(&self, state: &Self::State) -> bool {
        *state <= self.bound
    }

    fn check_invariants(&self, state: &Self::State) -> Option<&'static str> {
        if let Some(limit) = self.fail_invariant_above
            && *state > limit
        {
            return Some("InBounds");
        }
        None
    }

    fn fingerprint(&self, state: &Self::State) -> u64 {
        fp_i64(*state)
    }

    fn format_state(&self, state: &Self::State) -> String {
        format!("x = {state}")
    }
}

#[test]
fn simulate_constraint_filtered_successors_are_not_deadlock() {
    let model = ConstraintBoundedCounter { init: 0, bound: 3, fail_invariant_above: None };

    let outcome = simulate(
        &model,
        SimulateConfig { num_traces: 10, max_depth: 10, seed: 7, check_deadlock: true },
    );
    assert!(outcome.is_ok());
    match outcome {
        SimulateOutcome::Ok(stats) => {
            assert_eq!(stats.traces_completed, 10);
            assert_eq!(stats.max_depth_reached, 4);
        }
        SimulateOutcome::Deadlock { .. } | SimulateOutcome::InvariantViolation { .. } => {
            panic!("expected SimulateOutcome::Ok when CONSTRAINT filters all successors")
        }
    }
}

#[test]
fn simulate_checks_invariants_outside_constraint() {
    let successor_model =
        ConstraintBoundedCounter { init: 0, bound: 2, fail_invariant_above: Some(2) };

    let successor_outcome = simulate(
        &successor_model,
        SimulateConfig { num_traces: 5, max_depth: 10, seed: 1, check_deadlock: true },
    );
    match successor_outcome {
        SimulateOutcome::InvariantViolation { invariant, trace, .. } => {
            assert_eq!(invariant, "InBounds");
            assert_eq!(trace.last().map(|step| step.state), Some(3));
            assert_eq!(trace.len(), 4);
        }
        SimulateOutcome::Ok(_) | SimulateOutcome::Deadlock { .. } => {
            panic!("expected SimulateOutcome::InvariantViolation on out-of-constraint successor")
        }
    }

    let init_model = ConstraintBoundedCounter { init: 5, bound: 2, fail_invariant_above: Some(2) };

    let init_outcome = simulate(
        &init_model,
        SimulateConfig { num_traces: 5, max_depth: 10, seed: 1, check_deadlock: true },
    );
    match init_outcome {
        SimulateOutcome::InvariantViolation { invariant, trace, .. } => {
            assert_eq!(invariant, "InBounds");
            assert_eq!(trace.len(), 1);
            assert_eq!(trace[0].state, 5);
        }
        SimulateOutcome::Ok(_) | SimulateOutcome::Deadlock { .. } => {
            panic!(
                "expected SimulateOutcome::InvariantViolation on out-of-constraint initial state"
            )
        }
    }
}
