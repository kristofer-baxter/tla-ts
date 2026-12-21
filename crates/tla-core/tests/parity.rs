use tla_core::models::{BoundedQueue, CoffeeCan, CurrencyOffsetCache, TwoPhaseCommit};
use tla_core::{
    BfsOptions, CheckOutcome, DfidOptions, Fingerprint64, SplitMixHasher, Transition,
    TransitionSystem, Value, check_bfs, check_dfid, format_counterexample_trace, intern,
    larray_pop, larray_push, larray_shift, lmap_clear, lmap_delete, lmap_get, lmap_has,
    lmap_keys_first, lmap_new, lmap_set, lmap_size, lset_add, lset_clear, lset_delete, lset_has,
    lset_new, lset_size,
};

#[test]
fn parity_two_phase_commit_bfs_single_and_parallel() {
    let model = TwoPhaseCommit;

    let single =
        check_bfs(&model, BfsOptions { workers: 1, initial_capacity: 512_000, record_trace: true });
    let CheckOutcome::Ok(single_stats) = single else {
        panic!("TwoPhaseCommit should satisfy TypeOK and Consistent");
    };
    assert_eq!(single_stats.generated_states, 2_304_538);
    assert_eq!(single_stats.distinct_states, 282_251);

    let parallel =
        check_bfs(&model, BfsOptions { workers: 4, initial_capacity: 512_000, record_trace: true });
    let CheckOutcome::Ok(parallel_stats) = parallel else {
        panic!("TwoPhaseCommit parallel BFS should satisfy TypeOK and Consistent");
    };
    assert_eq!(parallel_stats.generated_states, 2_304_538);
    assert_eq!(parallel_stats.distinct_states, 282_251);
    assert_eq!(parallel_stats.max_depth, single_stats.max_depth);
}

#[test]
fn parity_bounded_queue_bfs_single_and_parallel() {
    let model = BoundedQueue;

    let single =
        check_bfs(&model, BfsOptions { workers: 1, initial_capacity: 65_536, record_trace: true });
    let CheckOutcome::Ok(single_stats) = single else {
        panic!("BoundedQueue should satisfy TypeOK");
    };
    assert_eq!(single_stats.generated_states, 87_361);
    assert_eq!(single_stats.distinct_states, 44_044);

    let parallel =
        check_bfs(&model, BfsOptions { workers: 4, initial_capacity: 65_536, record_trace: true });
    let CheckOutcome::Ok(parallel_stats) = parallel else {
        panic!("BoundedQueue parallel BFS should satisfy TypeOK");
    };
    assert_eq!(parallel_stats.generated_states, 87_361);
    assert_eq!(parallel_stats.distinct_states, 44_044);
    assert_eq!(parallel_stats.max_depth, single_stats.max_depth);
}

#[test]
fn parity_coffee_can_bfs_single_and_parallel() {
    let model = CoffeeCan;

    let single =
        check_bfs(&model, BfsOptions { workers: 1, initial_capacity: 16_384, record_trace: true });
    let CheckOutcome::Ok(single_stats) = single else {
        panic!("CoffeeCan should satisfy typeInvariant");
    };
    assert_eq!(single_stats.generated_states, 20_002);
    assert_eq!(single_stats.distinct_states, 5_150);

    let parallel =
        check_bfs(&model, BfsOptions { workers: 4, initial_capacity: 16_384, record_trace: true });
    let CheckOutcome::Ok(parallel_stats) = parallel else {
        panic!("CoffeeCan parallel BFS should satisfy typeInvariant");
    };
    assert_eq!(parallel_stats.generated_states, 20_002);
    assert_eq!(parallel_stats.distinct_states, 5_150);
}

#[test]
fn parity_currency_offset_cache_dfid_depth_3() {
    let model = CurrencyOffsetCache::new();
    let outcome = check_dfid(&model, DfidOptions { max_depth: 3, initial_capacity: 262_144 });
    let CheckOutcome::Ok(stats) = outcome else {
        panic!("CurrencyOffsetCache should satisfy cacheSizeBounded");
    };
    assert_eq!(stats.generated_states, 148_995);
    assert_eq!(stats.distinct_states, 98_689);
    assert_eq!(stats.max_depth, 3);
}

struct XorHasher(u64);

impl Fingerprint64 for XorHasher {
    fn write_u8(&mut self, value: u8) {
        self.0 = self.0.rotate_left(7) ^ u64::from(value);
    }
    fn write_u32(&mut self, value: u32) {
        self.0 = self.0.rotate_left(13) ^ u64::from(value);
    }
    fn write_u64(&mut self, value: u64) {
        self.0 = self.0.rotate_left(17) ^ value;
    }
    fn write_i64(&mut self, value: i64) {
        self.0 = self.0.rotate_left(19) ^ value.cast_unsigned();
    }
    fn write_bool(&mut self, value: bool) {
        self.0 = self.0.rotate_left(3) ^ u64::from(value);
    }
    fn write_bytes(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.write_u8(byte);
        }
    }
    fn finish(&self) -> u64 {
        self.0
    }
}

#[test]
fn value_structural_equality_ordering_and_custom_fingerprint_hook() {
    let set_a = Value::set(vec![Value::Int(3), Value::Int(1), Value::Int(2), Value::Int(1)]);
    let set_b = Value::set(vec![Value::Int(2), Value::Int(3), Value::Int(1)]);
    assert_eq!(set_a, set_b);
    assert_eq!(set_a.fingerprint(), set_b.fingerprint());

    let rec_a =
        Value::record(vec![(intern("b"), Value::Bool(true)), (intern("a"), Value::str("hello"))]);
    let rec_b =
        Value::record(vec![(intern("a"), Value::str("hello")), (intern("b"), Value::Bool(true))]);
    assert_eq!(rec_a, rec_b);
    assert_eq!(rec_a.fingerprint(), rec_b.fingerprint());
    assert_eq!(rec_a.record_get(intern("a")), Some(&Value::str("hello")));

    let mut h1 = XorHasher(0);
    let mut h2 = XorHasher(0);
    rec_a.fingerprint_with(&mut h1);
    rec_b.fingerprint_with(&mut h2);
    assert_eq!(h1.finish(), h2.finish());
}

#[test]
fn lowered_ts_collections_preserve_js_insertion_order() {
    let k1 = Value::str("first");
    let k2 = Value::str("second");
    let k3 = Value::str("third");

    let map = lmap_new();
    let map = lmap_set(&map, k1.clone(), Value::Int(1));
    let map = lmap_set(&map, k2.clone(), Value::Int(2));
    let map = lmap_set(&map, k3.clone(), Value::Int(3));
    assert_eq!(lmap_size(&map), 3);
    assert!(lmap_has(&map, &k2));
    assert_eq!(lmap_get(&map, &k2), Some(&Value::Int(2)));
    assert_eq!(lmap_keys_first(&map), Some(&k1));

    // Updating an existing key preserves its original insertion position.
    let map_updated = lmap_set(&map, k1.clone(), Value::Int(10));
    assert_eq!(lmap_keys_first(&map_updated), Some(&k1));
    assert_eq!(lmap_get(&map_updated, &k1), Some(&Value::Int(10)));

    // Deleting and re-inserting moves key to the end (JS Map LRU semantics).
    let (after_del, deleted) = lmap_delete(&map_updated, &k1);
    assert!(deleted);
    let lru_refreshed = lmap_set(&after_del, k1.clone(), Value::Int(10));
    assert_eq!(lmap_keys_first(&lru_refreshed), Some(&k2));
    assert_ne!(map_updated, lru_refreshed);
    assert_eq!(lmap_size(&lmap_clear()), 0);

    // Insertion-ordered Set
    let set = lset_new();
    let set = lset_add(&set, Value::Int(30));
    let set = lset_add(&set, Value::Int(10));
    let set = lset_add(&set, Value::Int(30));
    assert_eq!(lset_size(&set), 2);
    assert!(lset_has(&set, &Value::Int(10)));
    let (set, was_deleted) = lset_delete(&set, &Value::Int(30));
    assert!(was_deleted);
    assert_eq!(lset_size(&set), 1);
    assert_eq!(lset_size(&lset_clear()), 0);

    // Array push/pop/shift
    let arr = Value::tuple(Vec::new());
    let arr = larray_push(&arr, Value::Int(1));
    let arr = larray_push(&arr, Value::Int(2));
    let arr = larray_push(&arr, Value::Int(3));
    let (arr, shifted) = larray_shift(&arr);
    assert_eq!(shifted, Some(Value::Int(1)));
    let (arr, popped) = larray_pop(&arr);
    assert_eq!(popped, Some(Value::Int(3)));
    assert_eq!(arr, Value::tuple(vec![Value::Int(2)]));
}

#[test]
fn counterexample_trace_minimal_length_bfs_and_dfid() {
    struct CounterBug;

    impl TransitionSystem for CounterBug {
        type State = i64;

        fn init_states(&self, out: &mut Vec<Self::State>) {
            out.push(0);
        }

        fn next_states(&self, state: &Self::State, out: &mut Vec<Transition<Self::State>>) {
            if *state < 10 {
                out.push(Transition::new(Some("IncOne"), state + 1));
                out.push(Transition::new(Some("IncTwo"), state + 2));
            }
        }

        fn check_invariants(&self, state: &Self::State) -> Option<&'static str> {
            if *state <= 3 { None } else { Some("CounterLeq3") }
        }

        fn fingerprint(&self, state: &Self::State) -> u64 {
            let mut hasher = SplitMixHasher::new();
            hasher.write_i64(*state);
            hasher.finish()
        }

        fn format_state(&self, state: &Self::State) -> String {
            format!("/\\ count = {state}")
        }
    }

    let model = CounterBug;

    for workers in [1, 4] {
        let outcome =
            check_bfs(&model, BfsOptions { workers, initial_capacity: 64, record_trace: true });
        let CheckOutcome::InvariantViolation(violation) = outcome else {
            panic!("CounterBug should violate CounterLeq3");
        };
        assert_eq!(violation.invariant, "CounterLeq3");
        // Shortest path: 0 -> 2 -> 4 (3 states)
        assert_eq!(violation.steps.len(), 3);
        assert_eq!(violation.steps[0].state, 0);
        assert_eq!(violation.steps[1].state, 2);
        assert_eq!(violation.steps[2].state, 4);
        let rendered = format_counterexample_trace(&model, &violation);
        assert!(rendered.contains("Invariant CounterLeq3 is violated."));
        assert!(rendered.contains("State 1: <Initial predicate>"));
        assert!(rendered.contains("State 3: <IncTwo>"));
    }

    let dfid_outcome = check_dfid(&model, DfidOptions { max_depth: 5, initial_capacity: 64 });
    let CheckOutcome::InvariantViolation(dfid_violation) = dfid_outcome else {
        panic!("DFID should find CounterLeq3 violation");
    };
    assert_eq!(dfid_violation.invariant, "CounterLeq3");
    assert_eq!(dfid_violation.steps.len(), 3);
    assert_eq!(dfid_violation.steps[0].state, 0);
    assert_eq!(dfid_violation.steps[1].state, 2);
    assert_eq!(dfid_violation.steps[2].state, 4);
}

struct ConstrainedModel {
    init: Vec<i64>,
    max_allowed: i64,
    inv_limit: i64,
}

impl TransitionSystem for ConstrainedModel {
    type State = i64;

    fn init_states(&self, out: &mut Vec<Self::State>) {
        out.extend_from_slice(&self.init);
    }

    fn next_states(&self, state: &Self::State, out: &mut Vec<Transition<Self::State>>) {
        if *state <= self.max_allowed {
            out.push(Transition::new(Some("Step"), state + 1));
        }
    }

    fn satisfies_constraint(&self, state: &Self::State) -> bool {
        *state <= self.max_allowed
    }

    fn check_invariants(&self, state: &Self::State) -> Option<&'static str> {
        if *state <= self.inv_limit { None } else { Some("WithinLimit") }
    }

    fn fingerprint(&self, state: &Self::State) -> u64 {
        let mut hasher = SplitMixHasher::new();
        hasher.write_i64(*state);
        hasher.finish()
    }

    fn format_state(&self, state: &Self::State) -> String {
        format!("/\\ x = {state}")
    }
}

fn assert_constrained_violation(model: &ConstrainedModel, expected_states: &[i64], distinct: u64) {
    for workers in [1, 4] {
        let outcome =
            check_bfs(model, BfsOptions { workers, initial_capacity: 64, record_trace: true });
        let CheckOutcome::InvariantViolation(violation) = outcome else {
            panic!("BFS (workers={workers}) must report invariant violation outside CONSTRAINT");
        };
        assert_eq!(violation.invariant, "WithinLimit");
        let trace_states: Vec<i64> = violation.steps.iter().map(|step| step.state).collect();
        assert_eq!(trace_states, expected_states);
        assert_eq!(violation.stats.distinct_states, distinct);
    }

    let dfid_outcome = check_dfid(model, DfidOptions { max_depth: 5, initial_capacity: 64 });
    let CheckOutcome::InvariantViolation(dfid_violation) = dfid_outcome else {
        panic!("DFID must report invariant violation outside CONSTRAINT");
    };
    assert_eq!(dfid_violation.invariant, "WithinLimit");
    let dfid_states: Vec<i64> = dfid_violation.steps.iter().map(|step| step.state).collect();
    assert_eq!(dfid_states, expected_states);
    assert_eq!(dfid_violation.stats.distinct_states, distinct);
}

#[test]
fn constraint_still_checks_invariants_outside_constraint_bfs_and_dfid() {
    let succ_model = ConstrainedModel { init: vec![0], max_allowed: 2, inv_limit: 2 };
    assert_constrained_violation(&succ_model, &[0, 1, 2, 3], 3);

    let init_model = ConstrainedModel { init: vec![0, 5], max_allowed: 2, inv_limit: 2 };
    assert_constrained_violation(&init_model, &[5], 1);
}

#[test]
fn custom_for_each_next_state_streams_transitions_in_bfs() {
    use std::sync::atomic::{AtomicUsize, Ordering};

    struct StreamingModel {
        stream_calls: AtomicUsize,
        buffer_calls: AtomicUsize,
    }

    impl TransitionSystem for StreamingModel {
        type State = i64;

        fn init_states(&self, out: &mut Vec<Self::State>) {
            out.push(0);
        }

        fn next_states(&self, state: &Self::State, out: &mut Vec<Transition<Self::State>>) {
            self.buffer_calls.fetch_add(1, Ordering::Relaxed);
            if *state < 4 {
                out.push(Transition::new(Some("IncOne"), state + 1));
                out.push(Transition::new(Some("IncTwo"), state + 2));
            }
        }

        fn for_each_next_state(
            &self,
            state: &Self::State,
            _scratch: &mut Vec<Transition<Self::State>>,
            mut emit: impl FnMut(Transition<Self::State>),
        ) {
            self.stream_calls.fetch_add(1, Ordering::Relaxed);
            if *state < 4 {
                emit(Transition::new(Some("IncOne"), state + 1));
                emit(Transition::new(Some("IncTwo"), state + 2));
            }
        }

        fn check_invariants(&self, state: &Self::State) -> Option<&'static str> {
            if *state <= 3 { None } else { Some("Leq3") }
        }

        fn fingerprint(&self, state: &Self::State) -> u64 {
            let mut hasher = SplitMixHasher::new();
            hasher.write_i64(*state);
            hasher.finish()
        }

        fn format_state(&self, state: &Self::State) -> String {
            format!("/\\ x = {state}")
        }
    }

    for workers in [1, 4] {
        let model =
            StreamingModel { stream_calls: AtomicUsize::new(0), buffer_calls: AtomicUsize::new(0) };
        let outcome =
            check_bfs(&model, BfsOptions { workers, initial_capacity: 32, record_trace: true });
        let CheckOutcome::InvariantViolation(violation) = outcome else {
            panic!("StreamingModel (workers={workers}) should violate Leq3");
        };
        assert_eq!(violation.invariant, "Leq3");
        let trace_states: Vec<i64> = violation.steps.iter().map(|step| step.state).collect();
        assert_eq!(trace_states, vec![0, 2, 4]);
        assert!(
            model.stream_calls.load(Ordering::Relaxed) >= 2,
            "BFS (workers={workers}) should expand states via for_each_next_state"
        );
        assert_eq!(
            model.buffer_calls.load(Ordering::Relaxed),
            1,
            "next_states should only be called during trace replay"
        );
    }
}
