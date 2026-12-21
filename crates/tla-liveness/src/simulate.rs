use std::fmt::Write as _;

use tla_core::{TraceStep, Transition, TransitionSystem};

/// Fast deterministic `SplitMix64` PRNG (also used to seed `Xoshiro256StarStar`).
#[derive(Clone, Copy, Debug)]
pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    #[inline]
    pub const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    #[inline]
    pub const fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        tla_core::splitmix64(self.state)
    }
}

/// Deterministic `Xoshiro256**` PRNG for reproducible random-trace simulation.
#[derive(Clone, Copy, Debug)]
pub struct Xoshiro256StarStar {
    state: [u64; 4],
}

impl Xoshiro256StarStar {
    /// Seeds the generator from a single 64-bit seed via `SplitMix64`.
    #[inline]
    pub const fn from_seed(seed: u64) -> Self {
        let mut sm = SplitMix64::new(seed);
        let s0 = sm.next_u64();
        let s1 = sm.next_u64();
        let s2 = sm.next_u64();
        let s3 = sm.next_u64();
        Self { state: [s0, s1, s2, s3] }
    }

    #[inline]
    pub const fn next_u64(&mut self) -> u64 {
        let result = self.state[1].wrapping_mul(5).rotate_left(7).wrapping_mul(9);
        let t = self.state[1] << 17;

        self.state[2] ^= self.state[0];
        self.state[3] ^= self.state[1];
        self.state[1] ^= self.state[2];
        self.state[0] ^= self.state[3];

        self.state[2] ^= t;
        self.state[3] = self.state[3].rotate_left(45);

        result
    }

    /// Returns a uniformly distributed value in `0..bound` using rejection sampling.
    #[inline]
    pub fn gen_range(&mut self, bound: usize) -> usize {
        debug_assert!(bound > 0);
        if bound <= 1 {
            return 0;
        }
        let bound_u64 = bound as u64;
        let threshold = bound_u64.wrapping_neg() % bound_u64;
        loop {
            let value = self.next_u64();
            if value >= threshold {
                return usize::try_from(value % bound_u64)
                    .expect("remainder mod usize bound fits in usize");
            }
        }
    }
}

/// Configuration for random-trace simulation (`-simulate`).
#[derive(Clone, Copy, Debug)]
pub struct SimulateConfig {
    /// Maximum number of random traces to execute.
    pub num_traces: usize,
    /// Maximum number of states per trace (level 1 is the initial state).
    pub max_depth: usize,
    /// Deterministic PRNG seed.
    pub seed: u64,
    /// Whether encountering a state with no outgoing transitions reports a deadlock.
    pub check_deadlock: bool,
}

impl Default for SimulateConfig {
    fn default() -> Self {
        Self { num_traces: 1000, max_depth: 100, seed: 1, check_deadlock: true }
    }
}

/// Statistics collected during random-trace simulation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SimulateStats {
    pub traces_completed: usize,
    pub generated_states: u64,
    pub max_depth_reached: usize,
    pub seed: u64,
}

/// Result of running `simulate`.
#[derive(Clone, Debug)]
pub enum SimulateOutcome<S> {
    Ok(SimulateStats),
    InvariantViolation { invariant: &'static str, trace: Vec<TraceStep<S>>, stats: SimulateStats },
    Deadlock { trace: Vec<TraceStep<S>>, stats: SimulateStats },
}

impl<S> SimulateOutcome<S> {
    pub const fn is_ok(&self) -> bool {
        matches!(self, Self::Ok(_))
    }

    pub const fn stats(&self) -> SimulateStats {
        match self {
            Self::Ok(stats)
            | Self::InvariantViolation { stats, .. }
            | Self::Deadlock { stats, .. } => *stats,
        }
    }
}

/// Runs deterministic random-trace simulation checking invariants and optional deadlock.
pub fn simulate<M: TransitionSystem>(
    model: &M,
    config: SimulateConfig,
) -> SimulateOutcome<M::State> {
    let mut rng = Xoshiro256StarStar::from_seed(config.seed);
    let mut stats = SimulateStats {
        traces_completed: 0,
        generated_states: 0,
        max_depth_reached: 0,
        seed: config.seed,
    };

    if config.num_traces == 0 || config.max_depth == 0 {
        return SimulateOutcome::Ok(stats);
    }

    let mut init_raw = Vec::new();
    model.init_states(&mut init_raw);
    let mut init_states = Vec::with_capacity(init_raw.len());
    for state in init_raw {
        if let Some(invariant) = model.check_invariants(&state) {
            stats.generated_states += 1;
            stats.max_depth_reached = stats.max_depth_reached.max(1);
            return SimulateOutcome::InvariantViolation {
                invariant,
                trace: vec![TraceStep { state_number: 1, action: None, state }],
                stats,
            };
        }
        if model.satisfies_constraint(&state) {
            init_states.push(state);
        }
    }

    if init_states.is_empty() {
        return SimulateOutcome::Ok(stats);
    }

    let mut next_buf: Vec<Transition<M::State>> = Vec::new();
    let mut valid_next: Vec<Transition<M::State>> = Vec::new();

    for _trace_idx in 0..config.num_traces {
        let init_choice = rng.gen_range(init_states.len());
        let mut current = init_states[init_choice].clone();
        stats.generated_states += 1;
        stats.max_depth_reached = stats.max_depth_reached.max(1);

        let mut trace = Vec::with_capacity(config.max_depth.min(256));
        trace.push(TraceStep { state_number: 1, action: None, state: current.clone() });

        for depth in 2..=config.max_depth {
            next_buf.clear();
            valid_next.clear();
            model.next_states(&current, &mut next_buf);
            let had_raw_successors = !next_buf.is_empty();

            for transition in next_buf.drain(..) {
                if let Some(invariant) = model.check_invariants(&transition.state) {
                    stats.generated_states += 1;
                    stats.max_depth_reached = stats.max_depth_reached.max(depth);
                    trace.push(TraceStep {
                        state_number: depth,
                        action: transition.action,
                        state: transition.state,
                    });
                    return SimulateOutcome::InvariantViolation { invariant, trace, stats };
                }
                if model.satisfies_constraint(&transition.state) {
                    valid_next.push(transition);
                }
            }

            if valid_next.is_empty() {
                if config.check_deadlock && !had_raw_successors {
                    return SimulateOutcome::Deadlock { trace, stats };
                }
                break;
            }

            let choice = rng.gen_range(valid_next.len());
            let chosen = valid_next.swap_remove(choice);
            stats.generated_states += 1;
            stats.max_depth_reached = stats.max_depth_reached.max(depth);

            trace.push(TraceStep {
                state_number: depth,
                action: chosen.action,
                state: chosen.state.clone(),
            });

            current = chosen.state;
        }

        stats.traces_completed += 1;
    }

    SimulateOutcome::Ok(stats)
}

/// Formats a simulation outcome into a clean, readable report.
pub fn format_simulation_outcome<M: TransitionSystem>(
    model: &M,
    outcome: &SimulateOutcome<M::State>,
) -> String {
    let mut out = String::new();
    match outcome {
        SimulateOutcome::Ok(stats) => {
            writeln!(
                out,
                "Simulation completed: {} traces, {} states generated (max depth {}, seed {}).",
                stats.traces_completed, stats.generated_states, stats.max_depth_reached, stats.seed
            )
            .expect("writing to a String cannot fail");
        }
        SimulateOutcome::InvariantViolation { invariant, trace, .. } => {
            writeln!(out, "Error: Invariant {invariant} is violated.")
                .expect("writing to a String cannot fail");
            write_trace(&mut out, model, trace);
        }
        SimulateOutcome::Deadlock { trace, .. } => {
            writeln!(out, "Error: Deadlock reached.").expect("writing to a String cannot fail");
            write_trace(&mut out, model, trace);
        }
    }
    out
}

fn write_trace<M: TransitionSystem>(out: &mut String, model: &M, trace: &[TraceStep<M::State>]) {
    writeln!(out, "The behavior up to this point is:").expect("writing to a String cannot fail");
    for step in trace {
        let label = match (step.state_number, step.action) {
            (1, _) => "Initial predicate",
            (_, Some(name)) => name,
            (_, None) => "Action",
        };
        writeln!(out, "State {}: <{label}>", step.state_number)
            .expect("writing to a String cannot fail");
        for line in model.format_state(&step.state).lines() {
            writeln!(out, "  {line}").expect("writing to a String cannot fail");
        }
    }
}
