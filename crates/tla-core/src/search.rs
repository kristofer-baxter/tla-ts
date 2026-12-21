use std::fmt::Write as _;
use std::sync::atomic::{AtomicBool, Ordering};

use rayon::prelude::*;

use crate::fp::{FpSet, FpStatusMap, InsertOutcome, ShardedAtomicFpSet};

/// A single successor transition produced by `TransitionSystem::next_states`.
#[derive(Clone, Debug)]
pub struct Transition<S> {
    pub action: Option<&'static str>,
    pub state: S,
}

impl<S> Transition<S> {
    #[inline]
    pub const fn new(action: Option<&'static str>, state: S) -> Self {
        Self { action, state }
    }
}

/// Generic explicit-state transition system for BFS and DFID model checking.
pub trait TransitionSystem: Sync {
    type State: Clone + Send + Sync;

    /// Populates `out` with all initial states.
    fn init_states(&self, out: &mut Vec<Self::State>);

    /// Populates `out` with all successor transitions from `state`.
    fn next_states(&self, state: &Self::State, out: &mut Vec<Transition<Self::State>>);

    /// Streams all successor transitions from `state` into `emit`.
    ///
    /// Models can override this to emit transitions directly without buffering
    /// duplicates in `scratch`.
    #[inline]
    fn for_each_next_state(
        &self,
        state: &Self::State,
        scratch: &mut Vec<Transition<Self::State>>,
        mut emit: impl FnMut(Transition<Self::State>),
    ) {
        scratch.clear();
        self.next_states(state, scratch);
        for transition in scratch.drain(..) {
            emit(transition);
        }
    }

    /// Returns `Some(invariant_name)` if `state` violates an invariant, else `None`.
    fn check_invariants(&self, state: &Self::State) -> Option<&'static str>;

    /// Optional state constraint (`CONSTRAINT` in TLC). Default accepts all states.
    #[inline]
    fn satisfies_constraint(&self, _state: &Self::State) -> bool {
        true
    }

    /// Computes a 64-bit structural fingerprint of `state`.
    fn fingerprint(&self, state: &Self::State) -> u64;

    /// Formats `state` for human-readable counterexample trace output.
    fn format_state(&self, state: &Self::State) -> String;
}

/// Statistics collected during a BFS or DFID run.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CheckStats {
    pub generated_states: u64,
    pub distinct_states: u64,
    pub max_depth: usize,
}

/// One step in a counterexample trace.
#[derive(Clone, Debug)]
pub struct TraceStep<S> {
    pub state_number: usize,
    pub action: Option<&'static str>,
    pub state: S,
}

/// Minimal-length counterexample trace for an invariant violation.
#[derive(Clone, Debug)]
pub struct ViolationTrace<S> {
    pub invariant: &'static str,
    pub steps: Vec<TraceStep<S>>,
    pub stats: CheckStats,
}

/// Outcome of running `check_bfs` or `check_dfid`.
#[derive(Clone, Debug)]
pub enum CheckOutcome<S> {
    Ok(CheckStats),
    InvariantViolation(ViolationTrace<S>),
}

impl<S> CheckOutcome<S> {
    pub fn stats(&self) -> CheckStats {
        match self {
            Self::Ok(stats) => *stats,
            Self::InvariantViolation(violation) => violation.stats,
        }
    }

    pub fn is_ok(&self) -> bool {
        matches!(self, Self::Ok(_))
    }
}

/// Options for breadth-first search (`check_bfs`).
#[derive(Clone, Copy, Debug)]
pub struct BfsOptions {
    /// Number of worker threads (`1` uses the single-threaded fast path).
    pub workers: usize,
    /// Initial capacity hint for the fingerprint set.
    pub initial_capacity: usize,
    /// Whether to retain parent pointers for exact counterexample trace reconstruction.
    pub record_trace: bool,
}

impl Default for BfsOptions {
    fn default() -> Self {
        Self { workers: 1, initial_capacity: 1 << 16, record_trace: true }
    }
}

/// Options for depth-first iterative deepening (`check_dfid`).
#[derive(Clone, Copy, Debug)]
pub struct DfidOptions {
    /// Maximum depth to search (matches TLC `-dfid N`: level 1 is initial states).
    pub max_depth: usize,
    /// Initial capacity hint for the DFID status map.
    pub initial_capacity: usize,
}

impl Default for DfidOptions {
    fn default() -> Self {
        Self { max_depth: 10, initial_capacity: 1 << 16 }
    }
}

/// Formats an invariant violation into a clean, readable action-by-action trace.
pub fn format_counterexample_trace<M: TransitionSystem>(
    model: &M,
    violation: &ViolationTrace<M::State>,
) -> String {
    let mut out = String::new();
    writeln!(out, "Error: Invariant {} is violated.", violation.invariant)
        .expect("writing to a String cannot fail");
    writeln!(out, "The behavior up to this point is:").expect("writing to a String cannot fail");
    for step in &violation.steps {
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
    out
}

const NO_PARENT: u32 = u32::MAX;

#[derive(Clone, Copy)]
struct TraceNode {
    parent: u32,
    succ_index: u32,
}

fn reconstruct_bfs_trace<M: TransitionSystem>(
    model: &M,
    arena: &[TraceNode],
    parent_idx: u32,
    last_action: Option<&'static str>,
    last_state: M::State,
) -> Vec<TraceStep<M::State>> {
    let mut indices: Vec<u32> = Vec::new();
    let mut cursor = parent_idx;
    while cursor != NO_PARENT {
        let node = arena[cursor as usize];
        indices.push(node.succ_index);
        cursor = node.parent;
    }
    indices.reverse();

    let mut steps: Vec<TraceStep<M::State>> = Vec::with_capacity(indices.len() + 1);
    if let Some((&init_idx, rest)) = indices.split_first() {
        let mut init = Vec::new();
        model.init_states(&mut init);
        let mut current = init.swap_remove(init_idx as usize);
        steps.push(TraceStep { state_number: 1, action: None, state: current.clone() });

        let mut succs: Vec<Transition<M::State>> = Vec::new();
        for (step_offset, &succ_idx) in rest.iter().enumerate() {
            succs.clear();
            model.next_states(&current, &mut succs);
            let Transition { action, state } = succs.swap_remove(succ_idx as usize);
            current = state.clone();
            steps.push(TraceStep { state_number: step_offset + 2, action, state });
        }
    }

    steps.push(TraceStep { state_number: steps.len() + 1, action: last_action, state: last_state });
    steps
}

/// Runs explicit-state breadth-first search (single-worker or Rayon multi-worker).
pub fn check_bfs<M: TransitionSystem>(model: &M, options: BfsOptions) -> CheckOutcome<M::State> {
    if options.workers <= 1 {
        check_bfs_single(model, options)
    } else {
        check_bfs_parallel(model, options)
    }
}

fn seed_bfs_initial<M: TransitionSystem, F>(
    model: &M,
    record_trace: bool,
    mut insert_fp: F,
    trace_arena: &mut Vec<TraceNode>,
    frontier: &mut Vec<(u32, M::State)>,
) -> Result<u64, ViolationTrace<M::State>>
where
    F: FnMut(u64) -> (bool, usize),
{
    let mut init = Vec::new();
    model.init_states(&mut init);
    let generated_states = init.len() as u64;
    let mut distinct_states: u64 = 0;

    for (init_idx, state) in init.into_iter().enumerate() {
        let is_in_model = model.satisfies_constraint(&state);
        if is_in_model {
            let fp = model.fingerprint(&state);
            let (is_new, distinct_len) = insert_fp(fp);
            distinct_states = distinct_len as u64;
            if !is_new {
                continue;
            }
        }
        if let Some(invariant) = model.check_invariants(&state) {
            return Err(ViolationTrace {
                invariant,
                steps: vec![TraceStep { state_number: 1, action: None, state }],
                stats: CheckStats { generated_states, distinct_states, max_depth: 1 },
            });
        }
        if !is_in_model {
            continue;
        }
        let node_idx = if record_trace {
            let idx = u32::try_from(trace_arena.len()).expect("trace arena overflow");
            let succ_index = u32::try_from(init_idx).expect("init index overflow");
            trace_arena.push(TraceNode { parent: NO_PARENT, succ_index });
            idx
        } else {
            NO_PARENT
        };
        frontier.push((node_idx, state));
    }
    Ok(generated_states)
}

fn check_bfs_single<M: TransitionSystem>(model: &M, options: BfsOptions) -> CheckOutcome<M::State> {
    let mut fp_set = FpSet::with_capacity(options.initial_capacity);
    let mut trace_arena: Vec<TraceNode> = Vec::new();
    let mut frontier: Vec<(u32, M::State)> = Vec::new();
    let mut next_frontier: Vec<(u32, M::State)> = Vec::new();

    let mut generated_states = match seed_bfs_initial(
        model,
        options.record_trace,
        |fp| (fp_set.insert(fp), fp_set.len()),
        &mut trace_arena,
        &mut frontier,
    ) {
        Ok(count) => count,
        Err(violation) => return CheckOutcome::InvariantViolation(violation),
    };

    if frontier.is_empty() {
        return CheckOutcome::Ok(CheckStats {
            generated_states,
            distinct_states: fp_set.len() as u64,
            max_depth: 0,
        });
    }

    let mut depth: usize = 1;
    let mut successors: Vec<Transition<M::State>> = Vec::with_capacity(64);

    while !frontier.is_empty() {
        next_frontier.clear();
        for (parent_idx, state) in &frontier {
            let mut succ_ord = 0usize;
            let mut violation: Option<(&'static str, Option<&'static str>, M::State)> = None;
            model.for_each_next_state(
                state,
                &mut successors,
                |Transition { action, state: next_state }| {
                    generated_states += 1;
                    if violation.is_some() {
                        return;
                    }
                    let current_ord = succ_ord;
                    succ_ord += 1;
                    let is_in_model = model.satisfies_constraint(&next_state);
                    if is_in_model {
                        let fp = model.fingerprint(&next_state);
                        if !fp_set.insert(fp) {
                            return;
                        }
                    }
                    if let Some(invariant) = model.check_invariants(&next_state) {
                        violation = Some((invariant, action, next_state));
                        return;
                    }
                    if !is_in_model {
                        return;
                    }
                    let child_idx = if options.record_trace {
                        let idx = u32::try_from(trace_arena.len()).expect("trace arena overflow");
                        let succ_index =
                            u32::try_from(current_ord).expect("successor index overflow");
                        trace_arena.push(TraceNode { parent: *parent_idx, succ_index });
                        idx
                    } else {
                        NO_PARENT
                    };
                    next_frontier.push((child_idx, next_state));
                },
            );

            if let Some((invariant, action, next_state)) = violation {
                let steps = if options.record_trace {
                    reconstruct_bfs_trace(model, &trace_arena, *parent_idx, action, next_state)
                } else {
                    vec![TraceStep { state_number: depth + 1, action, state: next_state }]
                };
                return CheckOutcome::InvariantViolation(ViolationTrace {
                    invariant,
                    steps,
                    stats: CheckStats {
                        generated_states,
                        distinct_states: fp_set.len() as u64,
                        max_depth: depth + 1,
                    },
                });
            }
        }
        if !next_frontier.is_empty() {
            depth += 1;
        }
        std::mem::swap(&mut frontier, &mut next_frontier);
    }

    CheckOutcome::Ok(CheckStats {
        generated_states,
        distinct_states: fp_set.len() as u64,
        max_depth: depth,
    })
}

struct ParallelViolation<S> {
    parent_order: usize,
    succ_ordinal: usize,
    parent_idx: u32,
    action: Option<&'static str>,
    state: S,
    invariant: &'static str,
    was_inserted: bool,
}

struct OverflowEntry<S> {
    parent_order: usize,
    succ_ordinal: usize,
    parent_idx: u32,
    action: Option<&'static str>,
    fp: u64,
    state: S,
}

type FrontierVec<S> = Vec<(u32, S)>;

struct ChunkOutput<S> {
    generated: u64,
    discovered: Vec<(u32, u32, S)>,
    overflow: Vec<OverflowEntry<S>>,
    violation: Option<ParallelViolation<S>>,
}

fn expand_parallel_chunk<M: TransitionSystem>(
    model: &M,
    fp_set: &ShardedAtomicFpSet,
    found_violation: &AtomicBool,
    base_order: usize,
    chunk: &[(u32, M::State)],
) -> ChunkOutput<M::State> {
    let mut successors: Vec<Transition<M::State>> = Vec::with_capacity(64);
    let mut discovered: Vec<(u32, u32, M::State)> = Vec::with_capacity(chunk.len() * 2);
    let mut overflow: Vec<OverflowEntry<M::State>> = Vec::new();
    let mut generated: u64 = 0;
    let mut violation: Option<ParallelViolation<M::State>> = None;

    for (offset, (parent_idx, state)) in chunk.iter().enumerate() {
        if found_violation.load(Ordering::Relaxed) {
            break;
        }
        let mut succ_ord = 0usize;
        model.for_each_next_state(
            state,
            &mut successors,
            |Transition { action, state: next_state }| {
                generated += 1;
                if violation.is_some() {
                    return;
                }
                let current_ord = succ_ord;
                succ_ord += 1;
                if !model.satisfies_constraint(&next_state) {
                    if let Some(invariant) = model.check_invariants(&next_state) {
                        found_violation.store(true, Ordering::Relaxed);
                        violation = Some(ParallelViolation {
                            parent_order: base_order + offset,
                            succ_ordinal: current_ord,
                            parent_idx: *parent_idx,
                            action,
                            state: next_state,
                            invariant,
                            was_inserted: false,
                        });
                    }
                    return;
                }
                let fp = model.fingerprint(&next_state);
                match fp_set.try_insert(fp) {
                    InsertOutcome::Existing => {}
                    InsertOutcome::Inserted => {
                        if let Some(invariant) = model.check_invariants(&next_state) {
                            found_violation.store(true, Ordering::Relaxed);
                            violation = Some(ParallelViolation {
                                parent_order: base_order + offset,
                                succ_ordinal: current_ord,
                                parent_idx: *parent_idx,
                                action,
                                state: next_state,
                                invariant,
                                was_inserted: true,
                            });
                            return;
                        }
                        let succ_index =
                            u32::try_from(current_ord).expect("successor index overflow");
                        discovered.push((*parent_idx, succ_index, next_state));
                    }
                    InsertOutcome::TableFull => {
                        overflow.push(OverflowEntry {
                            parent_order: base_order + offset,
                            succ_ordinal: current_ord,
                            parent_idx: *parent_idx,
                            action,
                            fp,
                            state: next_state,
                        });
                    }
                }
            },
        );
    }

    ChunkOutput { generated, discovered, overflow, violation }
}

fn commit_parallel_level<M: TransitionSystem>(
    model: &M,
    fp_set: &mut ShardedAtomicFpSet,
    outputs: Vec<ChunkOutput<M::State>>,
    record_trace: bool,
    trace_arena: &mut Vec<TraceNode>,
    generated_states: &mut u64,
) -> Result<FrontierVec<M::State>, ParallelViolation<M::State>> {
    let mut earliest_violation: Option<ParallelViolation<M::State>> = None;
    let mut next_frontier_len = 0usize;
    let mut parallel_inserted = 0usize;
    for output in &outputs {
        *generated_states += output.generated;
        next_frontier_len += output.discovered.len() + output.overflow.len();
        let inserted_violation =
            usize::from(output.violation.as_ref().is_some_and(|violation| violation.was_inserted));
        parallel_inserted += output.discovered.len() + inserted_violation;
    }
    fp_set.add_len(parallel_inserted);

    let mut next_frontier: FrontierVec<M::State> = Vec::with_capacity(next_frontier_len);
    for output in outputs {
        if let Some(candidate) = output.violation {
            let is_earlier = match &earliest_violation {
                None => true,
                Some(current) => {
                    (candidate.parent_order, candidate.succ_ordinal)
                        < (current.parent_order, current.succ_ordinal)
                }
            };
            if is_earlier {
                earliest_violation = Some(candidate);
            }
        }
        if earliest_violation.is_none() {
            for (parent_idx, succ_index, state) in output.discovered {
                let child_idx = if record_trace {
                    let idx = u32::try_from(trace_arena.len()).expect("trace arena overflow");
                    trace_arena.push(TraceNode { parent: parent_idx, succ_index });
                    idx
                } else {
                    NO_PARENT
                };
                next_frontier.push((child_idx, state));
            }
            for entry in output.overflow {
                if !fp_set.insert(entry.fp) {
                    continue;
                }
                if let Some(invariant) = model.check_invariants(&entry.state) {
                    let candidate = ParallelViolation {
                        parent_order: entry.parent_order,
                        succ_ordinal: entry.succ_ordinal,
                        parent_idx: entry.parent_idx,
                        action: entry.action,
                        state: entry.state,
                        invariant,
                        was_inserted: true,
                    };
                    let is_earlier = match &earliest_violation {
                        None => true,
                        Some(current) => {
                            (candidate.parent_order, candidate.succ_ordinal)
                                < (current.parent_order, current.succ_ordinal)
                        }
                    };
                    if is_earlier {
                        earliest_violation = Some(candidate);
                    }
                    continue;
                }
                let child_idx = if record_trace {
                    let idx = u32::try_from(trace_arena.len()).expect("trace arena overflow");
                    let succ_index =
                        u32::try_from(entry.succ_ordinal).expect("successor index overflow");
                    trace_arena.push(TraceNode { parent: entry.parent_idx, succ_index });
                    idx
                } else {
                    NO_PARENT
                };
                next_frontier.push((child_idx, entry.state));
            }
        }
    }

    if let Some(violation) = earliest_violation { Err(violation) } else { Ok(next_frontier) }
}

fn check_bfs_parallel<M: TransitionSystem>(
    model: &M,
    options: BfsOptions,
) -> CheckOutcome<M::State> {
    let mut fp_set = ShardedAtomicFpSet::with_capacity(options.initial_capacity);
    let mut trace_arena: Vec<TraceNode> = Vec::new();
    let mut frontier: Vec<(u32, M::State)> = Vec::new();

    let mut generated_states = match seed_bfs_initial(
        model,
        options.record_trace,
        |fp| (fp_set.insert(fp), fp_set.len()),
        &mut trace_arena,
        &mut frontier,
    ) {
        Ok(count) => count,
        Err(violation) => return CheckOutcome::InvariantViolation(violation),
    };

    if frontier.is_empty() {
        return CheckOutcome::Ok(CheckStats {
            generated_states,
            distinct_states: fp_set.len() as u64,
            max_depth: 0,
        });
    }

    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(options.workers)
        .build()
        .expect("failed to build rayon thread pool");

    let mut depth: usize = 1;
    let found_violation = AtomicBool::new(false);

    pool.install(|| {
        while !frontier.is_empty() {
            fp_set.grow_if_needed(frontier.len());
            let chunk_size = (frontier.len() / (options.workers * 4)).clamp(16, 1024);
            let outputs: Vec<ChunkOutput<M::State>> = frontier
                .par_chunks(chunk_size)
                .enumerate()
                .map(|(chunk_idx, chunk)| {
                    expand_parallel_chunk(
                        model,
                        &fp_set,
                        &found_violation,
                        chunk_idx * chunk_size,
                        chunk,
                    )
                })
                .collect();

            match commit_parallel_level(
                model,
                &mut fp_set,
                outputs,
                options.record_trace,
                &mut trace_arena,
                &mut generated_states,
            ) {
                Ok(next_frontier) => {
                    if !next_frontier.is_empty() {
                        depth += 1;
                    }
                    frontier = next_frontier;
                }
                Err(violation) => {
                    let steps = if options.record_trace {
                        reconstruct_bfs_trace(
                            model,
                            &trace_arena,
                            violation.parent_idx,
                            violation.action,
                            violation.state,
                        )
                    } else {
                        vec![TraceStep {
                            state_number: depth + 1,
                            action: violation.action,
                            state: violation.state,
                        }]
                    };
                    return CheckOutcome::InvariantViolation(ViolationTrace {
                        invariant: violation.invariant,
                        steps,
                        stats: CheckStats {
                            generated_states,
                            distinct_states: fp_set.len() as u64,
                            max_depth: depth + 1,
                        },
                    });
                }
            }
        }

        CheckOutcome::Ok(CheckStats {
            generated_states,
            distinct_states: fp_set.len() as u64,
            max_depth: depth,
        })
    })
}

const DFID_DONE: u32 = 1;
const DFID_LEVELED: u32 = 2;

#[derive(Clone)]
struct DfidEntry<S> {
    state: S,
    action: Option<&'static str>,
    fp: u64,
}

struct DfidContext<S> {
    statuses: FpStatusMap,
    fp_level: u32,
    fp_leveled: u32,
    generated_states: u64,
    stack: Vec<DfidEntry<S>>,
    successor_stack: Vec<Vec<DfidEntry<S>>>,
    scratch: Vec<Transition<S>>,
}

impl<S: Clone> DfidContext<S> {
    fn new(initial_capacity: usize, max_depth: usize) -> Self {
        let stack_cap = max_depth.max(2) + 1;
        let mut successor_stack = Vec::with_capacity(stack_cap);
        for _ in 0..stack_cap {
            successor_stack.push(Vec::new());
        }
        Self {
            statuses: FpStatusMap::with_capacity(initial_capacity),
            fp_level: 1,
            fp_leveled: 0,
            generated_states: 0,
            stack: Vec::with_capacity(stack_cap),
            successor_stack,
            scratch: Vec::with_capacity(64),
        }
    }

    #[inline]
    fn set_status(&mut self, fp: u64, bits: u32) -> u32 {
        let initial = (self.fp_level << 2) | self.fp_leveled | bits;
        self.statuses.or_or_insert(fp, bits, initial)
    }

    #[inline]
    fn is_completed(&self, status: u32) -> bool {
        (status & DFID_LEVELED) == self.fp_leveled || (status & DFID_DONE) == DFID_DONE
    }

    #[inline]
    fn is_leaf_status(&self, status: u32) -> bool {
        status == 0 || (status >> 2) == self.fp_level
    }

    fn build_trace(
        &self,
        depth: usize,
        last_action: Option<&'static str>,
        last_state: S,
    ) -> Vec<TraceStep<S>> {
        let mut steps = Vec::with_capacity(depth + 2);
        for (index, entry) in self.stack[..=depth].iter().enumerate() {
            steps.push(TraceStep {
                state_number: index + 1,
                action: entry.action,
                state: entry.state.clone(),
            });
        }
        steps.push(TraceStep { state_number: depth + 2, action: last_action, state: last_state });
        steps
    }

    fn expand_state<M: TransitionSystem<State = S>>(
        &mut self,
        model: &M,
        depth: usize,
        is_leaf: bool,
    ) -> Result<bool, ViolationTrace<S>> {
        let entry_fp = self.stack[depth].fp;
        self.scratch.clear();
        model.next_states(&self.stack[depth].state, &mut self.scratch);
        self.generated_states += self.scratch.len() as u64;

        let mut is_all_done = true;
        let mut is_no_leaf = true;

        let mut transitions = std::mem::take(&mut self.scratch);
        let result = (|| -> Result<bool, ViolationTrace<S>> {
            for Transition { action, state: successor } in transitions.drain(..) {
                let is_in_model = model.satisfies_constraint(&successor);
                let (fp, status) = if is_in_model {
                    let fp = model.fingerprint(&successor);
                    let status = self.set_status(fp, 0);
                    (fp, status)
                } else {
                    (0, 0)
                };

                if status == 0
                    && let Some(invariant) = model.check_invariants(&successor)
                {
                    let summary = CheckStats {
                        generated_states: self.generated_states,
                        distinct_states: self.statuses.len() as u64,
                        max_depth: depth + 2,
                    };
                    let steps = self.build_trace(depth, action, successor);
                    return Err(ViolationTrace { invariant, steps, stats: summary });
                }

                if is_in_model {
                    is_all_done &= (status & DFID_DONE) == DFID_DONE;
                    is_no_leaf &= !self.is_leaf_status(status);
                    if !self.is_completed(status) {
                        self.successor_stack[depth].push(DfidEntry {
                            state: successor,
                            action,
                            fp,
                        });
                    }
                }
            }

            if is_all_done || (is_leaf && is_no_leaf) {
                self.set_status(entry_fp, DFID_DONE);
            }
            Ok(is_no_leaf)
        })();
        self.scratch = transitions;
        result
    }

    fn take_next(&mut self, stack_level: usize) -> Option<DfidEntry<S>> {
        let fp_leveled = self.fp_leveled;
        let statuses = &self.statuses;
        let succs = &mut self.successor_stack[stack_level - 1];
        while !succs.is_empty() {
            let status = statuses.get(succs[0].fp);
            let is_completed =
                (status & DFID_LEVELED) == fp_leveled || (status & DFID_DONE) == DFID_DONE;
            if !is_completed && (stack_level as u64) < u64::from(status >> 2) {
                return Some(succs.swap_remove(0));
            }
            succs.swap_remove(0);
        }
        None
    }

    fn search_level<M: TransitionSystem<State = S>>(
        &mut self,
        model: &M,
        initial_entries: &[DfidEntry<S>],
        to_level: usize,
    ) -> Result<bool, ViolationTrace<S>> {
        let mut initials = initial_entries.to_vec();
        let mut is_more_level = false;

        loop {
            while !initials.is_empty() && self.is_completed(self.statuses.get(initials[0].fp)) {
                initials.swap_remove(0);
            }
            if initials.is_empty() {
                return Ok(is_more_level);
            }

            self.stack.clear();
            self.stack.push(initials[0].clone());
            self.successor_stack[0].clear();

            let is_initial_leaf = to_level < 2;
            let is_initial_no_leaf = self.expand_state(model, 0, is_initial_leaf)?;
            is_more_level |= !is_initial_no_leaf;

            if is_initial_leaf {
                continue;
            }

            let mut stack_level: usize = 1;
            loop {
                let Some(next_entry) = self.take_next(stack_level) else {
                    let entry_fp = self.stack[stack_level - 1].fp;
                    let updated = (self.statuses.get(entry_fp) & !DFID_LEVELED) | self.fp_leveled;
                    self.statuses.set(entry_fp, updated);
                    if stack_level == 1 {
                        break;
                    }
                    stack_level -= 1;
                    continue;
                };

                if self.stack.len() == stack_level {
                    self.stack.push(next_entry);
                } else {
                    self.stack[stack_level] = next_entry;
                }
                self.successor_stack[stack_level].clear();

                let is_leaf = stack_level >= to_level - 1;
                let is_no_leaf = self.expand_state(model, stack_level, is_leaf)?;
                is_more_level |= !is_no_leaf;
                stack_level += 1;
                if is_leaf {
                    break;
                }
            }
        }
    }
}

/// Runs Depth-First Iterative Deepening (DFID) matching TLC / `tla-ts` `-dfid N`
/// semantics, with exact generated/distinct counts and minimal-length trace
/// reconstruction on invariant violations.
pub fn check_dfid<M: TransitionSystem>(model: &M, options: DfidOptions) -> CheckOutcome<M::State> {
    let mut ctx = DfidContext::new(options.initial_capacity, options.max_depth);

    let mut init = Vec::new();
    model.init_states(&mut init);
    ctx.generated_states = init.len() as u64;

    let mut initial_entries: Vec<DfidEntry<M::State>> = Vec::with_capacity(init.len());
    for state in init {
        let is_in_model = model.satisfies_constraint(&state);
        let fp = if is_in_model { model.fingerprint(&state) } else { 0 };
        let prev_status = if is_in_model { ctx.set_status(fp, 0) } else { 0 };
        if prev_status != 0 {
            continue;
        }
        if let Some(invariant) = model.check_invariants(&state) {
            return CheckOutcome::InvariantViolation(ViolationTrace {
                invariant,
                steps: vec![TraceStep { state_number: 1, action: None, state }],
                stats: CheckStats {
                    generated_states: ctx.generated_states,
                    distinct_states: ctx.statuses.len() as u64,
                    max_depth: 1,
                },
            });
        }
        if is_in_model {
            initial_entries.push(DfidEntry { state, action: None, fp });
        }
    }

    if initial_entries.is_empty() || options.max_depth < 2 {
        return CheckOutcome::Ok(CheckStats {
            generated_states: ctx.generated_states,
            distinct_states: ctx.statuses.len() as u64,
            max_depth: usize::from(!initial_entries.is_empty()),
        });
    }

    let mut max_depth_reached = 1usize;

    for to_level in 2..=options.max_depth {
        ctx.fp_level += 1;
        ctx.fp_leveled = DFID_LEVELED - ctx.fp_leveled;
        max_depth_reached = to_level;

        let is_more_level = match ctx.search_level(model, &initial_entries, to_level) {
            Ok(more) => more,
            Err(violation) => return CheckOutcome::InvariantViolation(violation),
        };

        if !is_more_level {
            break;
        }
    }

    CheckOutcome::Ok(CheckStats {
        generated_states: ctx.generated_states,
        distinct_states: ctx.statuses.len() as u64,
        max_depth: max_depth_reached,
    })
}
