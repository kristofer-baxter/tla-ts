use std::path::{Path, PathBuf};

use tla_core::{CheckOutcome, format_counterexample_trace, intern};
use tla_fp64::Fp64Table;
use tla_heap::{
    CheckOptions, HeapError, HeapState, JsObject, JsVal, LowerOptions, PromiseState, SearchMode,
    call_root_function, canonicalize, check_typescript_file, check_typescript_source,
    fingerprint_heap, init_heap_from_module, lower_typescript_file, lower_typescript_source,
};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root")
        .to_path_buf()
}

#[test]
fn aliased_object_mutation_reference_semantics() {
    let source = r"
const a = { x: 1 };
const b = a;

export const mutate = (val: 2 | 3): void => {
  b.x = val;
};

/** @invariant */
export const aliasMatches = (): boolean => a.x === b.x && (a.x === 1 || a.x === 2 || a.x === 3);
";

    let module = lower_typescript_source(Path::new("alias.ts"), source, LowerOptions::default())
        .expect("alias.ts should lower");
    let mut heap = HeapState::new();
    let init_res = init_heap_from_module(&mut heap, &module);
    assert!(init_res.engine_error.is_none());
    assert!(init_res.thrown.is_none());

    let res = call_root_function(&mut heap, &module, intern("mutate"), &[JsVal::Num(2.0)]);
    assert!(res.engine_error.is_none());
    assert!(res.thrown.is_none());

    let a_val = heap.lookup_binding(heap.root_env, intern("a")).expect("a defined");
    let JsVal::Obj(a_id) = a_val else {
        panic!("a must be an object");
    };
    assert_eq!(heap.get_prop(a_id, intern("x")), JsVal::Num(2.0));

    let report = check_typescript_source(
        Path::new("alias.ts"),
        source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { explicit_invariants: true, ..LowerOptions::default() },
        },
    )
    .expect("alias model should check");
    assert!(report.outcome.is_ok());
    assert_eq!(report.outcome.stats().distinct_states, 3);
}

#[test]
fn ieee754_exact_bit_equality_and_fingerprinting() {
    let table = Fp64Table::new(0);
    let mut h_pos = HeapState::new();
    h_pos.define_binding(h_pos.root_env, intern("n"), JsVal::Num(0.0));

    let mut h_neg = HeapState::new();
    h_neg.define_binding(h_neg.root_env, intern("n"), JsVal::Num(-0.0));

    assert_ne!(JsVal::Num(0.0), JsVal::Num(-0.0));
    assert!(JsVal::Num(0.0).strict_eq(JsVal::Num(-0.0)));
    assert!(JsVal::Num(0.0).same_value_zero(JsVal::Num(-0.0)));
    assert!(!JsVal::Num(0.0).same_value(JsVal::Num(-0.0)));
    assert_ne!(
        fingerprint_heap(&canonicalize(&h_pos), &table),
        fingerprint_heap(&canonicalize(&h_neg), &table)
    );

    assert_eq!(JsVal::Num(f64::NAN), JsVal::Num(f64::NAN));
    assert!(!JsVal::Num(f64::NAN).strict_eq(JsVal::Num(f64::NAN)));
    assert!(JsVal::Num(f64::NAN).same_value_zero(JsVal::Num(f64::NAN)));
    assert_ne!(JsVal::Num(f64::INFINITY), JsVal::Num(f64::NEG_INFINITY));
}

#[test]
fn factory_closure_reentrant_callback_slot_leak_bug() {
    // Reproduces an intelligentUiPrepareScheduler-style re-entrant notify() slot-leak bug:
    // notify() invokes subscriber callbacks BEFORE decrementing activeSlots, and a subscriber
    // re-entrantly schedules a new task that sees stale activeSlots / leaks a slot on reset.
    let buggy_source = r"
function createScheduler(maxSlots: number) {
  let activeSlots = 0;
  let completed = 0;
  const listeners = new Set<() => void>();

  const schedule = (): boolean => {
    if (activeSlots >= maxSlots) return false;
    activeSlots += 1;
    return true;
  };

  const subscribe = (cb: () => void): void => {
    listeners.add(cb);
  };

  const completeOne = (): void => {
    if (activeSlots === 0) return;
    // Bug: notifies listeners BEFORE decrementing activeSlots; re-entrant listener
    // clears/schedules while activeSlots is stale, then activeSlots -= 1 underflows or leaks!
    for (const listener of listeners) {
      listener();
    }
    activeSlots -= 1;
    completed += 1;
  };

  const reset = (): void => {
    activeSlots = 0;
  };

  return {
    schedule,
    subscribe,
    completeOne,
    reset,
    getActiveSlots: () => activeSlots,
    getCompleted: () => completed,
  };
}

const scheduler = createScheduler(2);
let reentrantArmed = false;

scheduler.subscribe(() => {
  if (reentrantArmed) {
    reentrantArmed = false;
    scheduler.reset();
  }
});

export const enqueue = (): void => {
  scheduler.schedule();
};

export const armReentrantReset = (): void => {
  if (scheduler.getActiveSlots() > 0 && !reentrantArmed) {
    reentrantArmed = true;
  }
};

export const finish = (): void => {
  scheduler.completeOne();
};

/** @invariant */
export const slotsNonNegative = (): boolean => scheduler.getActiveSlots() >= 0;
";

    let report = check_typescript_source(
        Path::new("reentrant-scheduler.ts"),
        buggy_source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { explicit_invariants: true, ..LowerOptions::default() },
        },
    )
    .expect("reentrant-scheduler should lower and check");

    let CheckOutcome::InvariantViolation(violation) = &report.outcome else {
        panic!("expected re-entrant slot-leak invariant violation, got Ok");
    };
    assert_eq!(violation.invariant, "slotsNonNegative");
    let trace = format_counterexample_trace(&report.model, violation);
    assert!(trace.contains("slotsNonNegative"));
    assert!(violation.steps.len() >= 3);
}

#[test]
fn closures_in_set_and_canonical_garbage_collection() {
    // Reproduces conversationEvictionRegistry-style closures stored in a Set,
    // while allocating temporary garbage objects & closures on every step.
    let source = r#"
const registry = new Set<() => void>();
const handles = new Map<string, () => void>();
let evictedCount = 0;

export const register = (id: "c1" | "c2"): void => {
  // Allocate temporary garbage objects & closures that must be collected by canonicalize().
  const scratch = { tempId: id, nested: [1, 2, 3] };
  const deadClosure = () => scratch.tempId;
  void deadClosure();

  if (handles.has(id)) return;
  const onEvict = () => {
    evictedCount = Math.min(evictedCount + 1, 2);
  };
  handles.set(id, onEvict);
  registry.add(onEvict);
};

export const unregister = (id: "c1" | "c2"): void => {
  const cb = handles.get(id);
  if (!cb) return;
  registry.delete(cb);
  handles.delete(id);
};

export const evictAll = (): void => {
  if (registry.size === 0) return;
  for (const cb of registry) {
    cb();
  }
  registry.clear();
  handles.clear();
};

/** @invariant */
export const registryConsistent = (): boolean => registry.size === handles.size && registry.size <= 2;
"#;

    let report = check_typescript_source(
        Path::new("eviction-registry.ts"),
        source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { explicit_invariants: true, ..LowerOptions::default() },
        },
    )
    .expect("eviction-registry should check cleanly");

    assert!(report.outcome.is_ok(), "expected registryConsistent to hold");
    let stats = report.outcome.stats();
    // Without canonical GC + ID renumbering, repeated register/unregister cycles would explode infinitely!
    assert!(
        stats.distinct_states <= 30,
        "canonical GC should keep state space compact, got {}",
        stats.distinct_states
    );
}

#[test]
fn weakmap_dead_key_pruning_ephemeron_fixpoint_and_trim_randoms() {
    let table = Fp64Table::new(0);

    // State A: allocates dead objects, dead WeakMap/WeakSet keys, and dead Random(0..2),
    // keeping only live_key -> live_val (holding Random(3)).
    let mut state_a = HeapState::new();
    let dead_key = state_a.alloc_obj(JsObject::Plain {
        proto: None,
        props: vec![(intern("dead"), JsVal::Bool(true))],
        accessors: Vec::new(),
    });
    let dead_val = state_a.alloc_obj(JsObject::Plain {
        proto: None,
        props: vec![(intern("garbage"), JsVal::Num(999.0))],
        accessors: Vec::new(),
    });
    let _ = state_a.alloc_random();
    let _ = state_a.alloc_random();
    let _ = state_a.alloc_random();
    let live_rand_a = state_a.alloc_random(); // Random(3)
    let live_key_a = state_a.alloc_obj(JsObject::Plain {
        proto: None,
        props: vec![(intern("tag"), JsVal::Str(intern("live")))],
        accessors: Vec::new(),
    });
    let live_val_a = state_a.alloc_obj(JsObject::Plain {
        proto: None,
        props: vec![(intern("r"), live_rand_a)],
        accessors: Vec::new(),
    });
    let weak_map_a = state_a.alloc_obj(JsObject::WeakMap(vec![
        (dead_key, JsVal::Obj(dead_val)),
        (live_key_a, JsVal::Obj(live_val_a)),
    ]));
    let weak_set_a = state_a.alloc_obj(JsObject::WeakSet(vec![dead_key, live_key_a]));
    state_a.define_binding(state_a.root_env, intern("k"), JsVal::Obj(live_key_a));
    state_a.define_binding(state_a.root_env, intern("wm"), JsVal::Obj(weak_map_a));
    state_a.define_binding(state_a.root_env, intern("ws"), JsVal::Obj(weak_set_a));

    // State B: clean allocation with NO dead objects and only Random(0).
    let mut state_b = HeapState::new();
    let live_rand_b = state_b.alloc_random(); // Random(0)
    let live_key_b = state_b.alloc_obj(JsObject::Plain {
        proto: None,
        props: vec![(intern("tag"), JsVal::Str(intern("live")))],
        accessors: Vec::new(),
    });
    let live_val_b = state_b.alloc_obj(JsObject::Plain {
        proto: None,
        props: vec![(intern("r"), live_rand_b)],
        accessors: Vec::new(),
    });
    let weak_map_b =
        state_b.alloc_obj(JsObject::WeakMap(vec![(live_key_b, JsVal::Obj(live_val_b))]));
    let weak_set_b = state_b.alloc_obj(JsObject::WeakSet(vec![live_key_b]));
    state_b.define_binding(state_b.root_env, intern("k"), JsVal::Obj(live_key_b));
    state_b.define_binding(state_b.root_env, intern("wm"), JsVal::Obj(weak_map_b));
    state_b.define_binding(state_b.root_env, intern("ws"), JsVal::Obj(weak_set_b));

    let canon_a = canonicalize(&state_a);
    let canon_b = canonicalize(&state_b);

    assert_eq!(canon_a.random_count, 1, "TrimRandoms should clamp to 1");
    assert_eq!(canon_a, canon_b, "isomorphic heaps must canonicalize identically");
    assert_eq!(
        fingerprint_heap(&canon_a, &table),
        fingerprint_heap(&canon_b, &table),
        "canonical fingerprints must match bit-for-bit"
    );
}

#[test]
fn promise_async_microtasks_and_class_inheritance() {
    let source = r#"
class Counter {
  value = 0;
  inc(delta: number) {
    this.value += delta;
    return this.value;
  }
}

class BoundedCounter extends Counter {
  max: number;
  constructor(max: number) {
    super();
    this.max = max;
  }
  addSafe(delta: number) {
    if (this.value + delta <= this.max) {
      return this.inc(delta);
    }
    return this.value;
  }
}

const counter = new BoundedCounter(3);
let lastAsyncResult = 0;
let caughtErrors = 0;

export const stepAsync = async (delta: 1 | 2): Promise<void> => {
  const next = await Promise.resolve(delta).then((d) => counter.addSafe(d));
  lastAsyncResult = next;
};

export const triggerRejected = (): void => {
  Promise.reject(new Error("boom")).catch(() => {
    if (caughtErrors < 1) {
      caughtErrors += 1;
    }
  });
};

/** @invariant */
export const boundedAndValid = (): boolean =>
  counter instanceof Counter &&
  counter.value <= 3 &&
  lastAsyncResult <= 3 &&
  caughtErrors <= 1;
"#;

    let report = check_typescript_source(
        Path::new("async-class.ts"),
        source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { explicit_invariants: true, ..LowerOptions::default() },
        },
    )
    .expect("async-class.ts should lower and check");

    assert!(report.outcome.is_ok());
    assert!(report.outcome.stats().distinct_states >= 4);
}

#[test]
fn single_lane_bridge_exact_state_count_parity() {
    let path = repo_root()
        .join("packages/tla-ts/tests/fixtures/typescript/examples/single-lane-bridge/single-lane-bridge.ts");

    for workers in [1, 4] {
        let report = check_typescript_file(
            &path,
            CheckOptions { search: SearchMode::Bfs { workers }, lower: LowerOptions::default() },
        )
        .expect("single-lane-bridge.ts should check in tla-heap");

        assert!(report.outcome.is_ok(), "single-lane-bridge invariants must pass");
        let stats = report.outcome.stats();
        assert_eq!(stats.generated_states, 624);
        assert_eq!(stats.distinct_states, 188);
    }
}

#[test]
fn dining_philosophers_exact_state_count_parity() {
    let path = repo_root().join(
        "packages/tla-ts/tests/fixtures/typescript/examples/dining-philosophers/dining-philosophers.ts",
    );

    for workers in [1, 4] {
        let report = check_typescript_file(
            &path,
            CheckOptions { search: SearchMode::Bfs { workers }, lower: LowerOptions::default() },
        )
        .expect("dining-philosophers.ts should check in tla-heap");

        assert!(report.outcome.is_ok(), "dining-philosophers invariants must pass");
        let stats = report.outcome.stats();
        assert_eq!(stats.generated_states, 174);
        assert_eq!(stats.distinct_states, 58);
    }
}

#[test]
fn try_catch_finally_url_symbolic_clock_and_dfid() {
    let source = r#"
let log: string[] = [];
let lastHost = "";
let now = 0;

export const parseAndTick = (fail: boolean): void => {
  if (log.length >= 2) return;
  try {
    const parsed = new URL("https://example.com/api/v1?q=1#top");
    lastHost = parsed.host;
    if (fail) {
      throw new Error("bad");
    }
    log.push("ok");
  } catch (err) {
    log.push(err.message);
  } finally {
    now = advanceClock(10);
  }
};

/** @invariant */
export const validTrace = (): boolean =>
  log.length <= 2 &&
  (lastHost === "" || lastHost === "example.com") &&
  Date.now() === now &&
  now <= 20;
"#;

    let report = check_typescript_source(
        Path::new("clock-try.ts"),
        source,
        CheckOptions {
            search: SearchMode::Dfid { max_depth: 5 },
            lower: LowerOptions { explicit_invariants: true, ..LowerOptions::default() },
        },
    )
    .expect("clock-try.ts should check under DFID");

    assert!(report.outcome.is_ok());
    assert!(report.outcome.stats().distinct_states >= 5);
}

#[test]
fn conservative_call_mutation_analysis_lowers_helper_calling_export_as_action() {
    let source = r"
let count = 0;
let ticked = 0;

function bump(): void {
  if (count < 2) {
    count += 1;
  }
}

function isBelowLimit(): boolean {
  return Math.max(count, 0) <= 2 && ticked <= 1;
}

export function step(): void {
  bump();
}

export function tick(): void {
  if (ticked === 0) {
    advanceClock(1);
    ticked = 1;
  }
}

export function schedule(): void {
  queueMicrotask(() => {});
}

export function inRange(): boolean {
  return isBelowLimit();
}
";

    let module =
        lower_typescript_source(Path::new("mut-helper.ts"), source, LowerOptions::default())
            .expect("mut-helper.ts should lower");

    let action_names: Vec<&str> = module.actions.iter().map(|a| a.name).collect();
    let inv_names: Vec<&str> = module.invariants.iter().map(|i| i.name).collect();
    assert!(action_names.contains(&"step"), "step must be an action: {action_names:?}");
    assert!(action_names.contains(&"tick"), "tick must be an action: {action_names:?}");
    assert!(action_names.contains(&"schedule"), "schedule must be an action: {action_names:?}");
    assert_eq!(inv_names, vec!["inRange"]);

    let report = check_typescript_source(
        Path::new("mut-helper.ts"),
        source,
        CheckOptions { search: SearchMode::Bfs { workers: 1 }, lower: LowerOptions::default() },
    )
    .expect("mut-helper.ts should check");
    assert!(report.outcome.is_ok());
    assert_eq!(report.outcome.stats().distinct_states, 6);
}

#[test]
fn derived_class_default_and_explicit_constructors_run_super_before_fields() {
    let source = r"
class Base {
  baseField = 10;
  fromCtor = 0;
  constructor(init: number) {
    this.fromCtor = init;
  }
  bump(): void {
    if (this.fromCtor < 9) {
      this.fromCtor += 1;
    }
  }
}

class DerivedNoCtor extends Base {
  derivedField = this.baseField + 5;
}

class DerivedWithCtor extends Base {
  computed = this.fromCtor + this.baseField;
  constructor(init: number) {
    super(init);
  }
}

const d1 = new DerivedNoCtor(7);
const d2 = new DerivedWithCtor(4);

export function step(): void {
  d1.bump();
}

/** @invariant */
export function derivedStateValid(): boolean {
  return (
    d1 instanceof Base &&
    d1 instanceof DerivedNoCtor &&
    d1.baseField === 10 &&
    d1.fromCtor >= 7 &&
    d1.fromCtor <= 9 &&
    d1.derivedField === 15 &&
    d2.baseField === 10 &&
    d2.fromCtor === 4 &&
    d2.computed === 14
  );
}
";

    let report = check_typescript_source(
        Path::new("derived-ctor.ts"),
        source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { explicit_invariants: true, ..LowerOptions::default() },
        },
    )
    .expect("derived-ctor.ts should check");
    assert!(report.outcome.is_ok());
    assert_eq!(report.outcome.stats().distinct_states, 3);
}

#[test]
fn promise_finally_preserves_rejection_and_fulfillment() {
    let rejected_source = r#"
let finallyRan = false;

export const runRejected = async (): Promise<void> => {
  await Promise.reject(new Error("boom")).finally(() => {
    finallyRan = true;
  });
};

/** @invariant */
export const ok = (): boolean => !finallyRan || finallyRan;
"#;

    let report = check_typescript_source(
        Path::new("promise-finally-reject.ts"),
        rejected_source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { explicit_invariants: true, ..LowerOptions::default() },
        },
    )
    .expect("promise-finally-reject.ts should check");

    let CheckOutcome::InvariantViolation(violation) = &report.outcome else {
        panic!("expected throw violation from rejected promise after .finally(), got Ok");
    };
    assert!(
        violation.invariant.contains("threw"),
        "expected throw violation from rejected promise after .finally(), got: {}",
        violation.invariant
    );

    let passthrough_source = r#"
let result = 0;
let argCount = -1;
let caught = "";

export const runFulfilledAndThrow = async (): Promise<void> => {
  result = await Promise.resolve(42).finally((...args: unknown[]) => {
    argCount = args.length;
    return 999;
  });
  try {
    await Promise.resolve(1).finally(() => {
      throw new Error("finally-err");
    });
  } catch (err) {
    caught = err.message;
  }
};

/** @invariant */
export const passthroughValid = (): boolean =>
  (result === 0 && argCount === -1 && caught === "") ||
  (result === 42 && argCount === 0 && caught === "finally-err");
"#;

    let passthrough_report = check_typescript_source(
        Path::new("promise-finally-ok.ts"),
        passthrough_source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { explicit_invariants: true, ..LowerOptions::default() },
        },
    )
    .expect("promise-finally-ok.ts should check");
    assert!(passthrough_report.outcome.is_ok());
    assert_eq!(passthrough_report.outcome.stats().distinct_states, 2);
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "dispatch/lowering function kept unified to preserve control flow and parity"
)]
fn mutation_analysis_classifies_user_methods_new_defaults_shadowing_and_callbacks_as_actions() {
    let source = r#"
let counter = 0;
let running = false;
const registry: unknown[] = [];

class Lru {
  m = new Map<string, number>([["a", 1]]);
  get(k: string): number | undefined {
    const v = this.m.get(k);
    this.m.delete(k);
    if (v !== undefined) this.m.set(k, v);
    return v;
  }
}
const cache = new Lru();

class CustomFilter {
  items: number[] = [];
  filter(f: (x: number) => boolean): boolean {
    this.items.push(1);
    return f(1);
  }
}
const customQ = new CustomFilter();

class Tracker {
  constructor() {
    registry.push(this);
    counter += 1;
  }
}

function bump(): number {
  counter += 1;
  return counter;
}

function withDefault(n: number = bump()): number {
  return n;
}

function parseInt(_s: string): number {
  counter += 1;
  return 0;
}

function pureHelper(): number {
  return 1;
}

export function peekLru(): number | undefined {
  return cache.get("a");
}

export function runCustomFilter(): boolean {
  return customQ.filter((x) => x > 0);
}

export function spawnTracker(): boolean {
  new Tracker();
  return true;
}

export function startPromise(): Promise<void> {
  return new Promise((r) => {
    running = true;
    r();
  });
}

export function callDefaultParam(): boolean {
  return withDefault() >= 0;
}

export function destructureDefault(): boolean {
  const { a = bump() } = {} as { a?: number };
  return a > 0;
}

export function arrayFromCallback(): boolean {
  return Array.from([1], bump).length > 0;
}

export function shadowedBuiltin(): boolean {
  return parseInt("1") >= 0;
}

export function shadowedLocal(): boolean {
  const pureHelper = () => {
    counter += 1;
    return 1;
  };
  return pureHelper() > 0;
}

export function pureInvariant(): boolean {
  return counter >= 0 && !running || running;
}
"#;

    let module =
        lower_typescript_source(Path::new("mutation-analysis.ts"), source, LowerOptions::default())
            .expect("should lower mutation-analysis.ts");

    let action_names: Vec<&str> = module.actions.iter().map(|a| a.name).collect();
    let inv_names: Vec<&str> = module.invariants.iter().map(|i| i.name).collect();

    for expected_action in [
        "peekLru",
        "runCustomFilter",
        "spawnTracker",
        "startPromise",
        "callDefaultParam",
        "destructureDefault",
        "arrayFromCallback",
        "shadowedBuiltin",
        "shadowedLocal",
    ] {
        assert!(
            action_names.contains(&expected_action),
            "expected `{expected_action}` to be lowered as an action, got actions={action_names:?} invariants={inv_names:?}"
        );
    }
    assert!(
        inv_names.contains(&"pureInvariant"),
        "expected `pureInvariant` to be lowered as an implicit invariant"
    );
}

#[test]
fn unsupported_static_blocks_and_param_properties_are_rejected() {
    let cases = [
        ("static-block.ts", "let x = 0; class C { static { x = 1; } }"),
        ("param-prop.ts", "class Acc { constructor(private balance: number) {} }"),
    ];

    for (file, src) in cases {
        let err = lower_typescript_source(Path::new(file), src, LowerOptions::default())
            .expect_err(&format!("{file} should be rejected as unsupported"));
        assert!(
            err.to_string().contains("unsupported"),
            "expected unsupported error for {file}, got: {err}"
        );
    }
}

#[test]
fn promise_finally_adopts_pending_promise_rejection_and_ordering() {
    let source = r#"
export const runPendingFinallyReject = async (): Promise<void> => {
  await Promise.resolve(1).finally(() =>
    Promise.resolve().then(() => {
      throw new Error("delayed-finally-err");
    })
  );
};

/** @invariant */
export const ok = (): boolean => true;
"#;

    let report = check_typescript_source(
        Path::new("promise-finally-pending.ts"),
        source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { explicit_invariants: true, ..LowerOptions::default() },
        },
    )
    .expect("promise-finally-pending.ts should check");

    let CheckOutcome::InvariantViolation(violation) = &report.outcome else {
        panic!("expected throw violation from pending promise returned by .finally(), got Ok");
    };
    assert!(
        violation.invariant.contains("threw"),
        "expected throw violation, got: {}",
        violation.invariant
    );
}

#[test]
fn promise_all_settles_pending_inputs_and_await_never_settling_errors() {
    let all_source = r"
let sum = 0;

export const runAll = async (): Promise<void> => {
  if (sum > 0) return;
  const p1 = Promise.resolve().then(() => 10);
  const p2 = Promise.resolve().then(() => 20);
  const res = await Promise.all([p1, 5, p2]);
  sum = res[0] + res[1] + res[2];
};

/** @invariant */
export const sumValid = (): boolean => sum === 0 || sum === 35;
";

    let all_report = check_typescript_source(
        Path::new("promise-all-pending.ts"),
        all_source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { explicit_invariants: true, ..LowerOptions::default() },
        },
    )
    .expect("promise-all-pending.ts should check");
    assert!(all_report.outcome.is_ok());
    assert_eq!(all_report.outcome.stats().distinct_states, 2);

    let hang_source = r"
let reached = false;

export const hang = async (): Promise<void> => {
  await new Promise(() => {});
  reached = true;
};

/** @invariant */
export const neverReached = (): boolean => !reached;
";

    let hang_report = check_typescript_source(
        Path::new("await-hang.ts"),
        hang_source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { explicit_invariants: true, ..LowerOptions::default() },
        },
    )
    .expect("await-hang.ts should check");
    let CheckOutcome::InvariantViolation(violation) = &hang_report.outcome else {
        panic!("expected engine error violation for await on never-settling promise");
    };
    assert!(
        violation.invariant.contains("never settles"),
        "expected never-settling await error, got: {}",
        violation.invariant
    );
}

#[test]
fn arrow_lexical_this_nullish_member_access_and_non_iterable_typeerrors() {
    let arrow_source = r"
class Adder {
  items = [1, 2, 3];
  total = 0;
  sum(): void {
    if (this.total > 0) return;
    const add = (x: number) => {
      this.total += x;
    };
    this.items.forEach(add);
    add.call({ total: 999 }, 4);
  }
}
const adder = new Adder();

export function run(): void {
  adder.sum();
}

/** @invariant */
export function totalCorrect(): boolean {
  return adder.total === 0 || adder.total === 10;
}
";

    let arrow_report = check_typescript_source(
        Path::new("arrow-this.ts"),
        arrow_source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { explicit_invariants: true, ..LowerOptions::default() },
        },
    )
    .expect("arrow-this.ts should check");
    assert!(arrow_report.outcome.is_ok());
    assert_eq!(arrow_report.outcome.stats().distinct_states, 2);

    let nullish_source = r"
let user: { count: number } | null = null;

export function inc(): void {
  (user as unknown as { count: number }).count += 1;
}

/** @invariant */
export function ok(): boolean {
  return true;
}
";

    let nullish_report = check_typescript_source(
        Path::new("nullish-deref.ts"),
        nullish_source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { explicit_invariants: true, ..LowerOptions::default() },
        },
    )
    .expect("nullish-deref.ts should check");
    let CheckOutcome::InvariantViolation(v) = &nullish_report.outcome else {
        panic!("expected TypeError violation on nullish member access");
    };
    assert!(v.invariant.contains("threw"), "got: {}", v.invariant);

    let iter_source = r"
let items: number[] | undefined = undefined;
let count = 0;

export function loop(): void {
  for (const x of items as unknown as number[]) {
    count += x;
  }
}

/** @invariant */
export function ok(): boolean {
  return count === 0;
}
";

    let iter_report = check_typescript_source(
        Path::new("non-iterable.ts"),
        iter_source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { explicit_invariants: true, ..LowerOptions::default() },
        },
    )
    .expect("non-iterable.ts should check");
    let CheckOutcome::InvariantViolation(v) = &iter_report.outcome else {
        panic!("expected TypeError violation on non-iterable for..of");
    };
    assert!(v.invariant.contains("threw"), "got: {}", v.invariant);
}

#[test]
fn js_bitwise_toint32_loose_eq_string_utf16_and_canonical_random_string() {
    let semantics_source = r#"
let checked = false;

export function verify(): void {
  if (checked) return;
  const bitOk =
    (-1 >>> 0) === 4294967295 &&
    ((2 ** 31) | 0) === -2147483648 &&
    (1 << -1) === -2147483648;
  const eqOk =
    !(false == null) &&
    !(false == undefined) &&
    (null == undefined) &&
    (false == ("0" as unknown as boolean));
  const strOk =
    "abcdef".substring(4, 1) === "bcd" &&
    "abcdef".substring(-2) === "abcdef" &&
    "héllo".indexOf("l") === 2 &&
    "héllo".slice("héllo".indexOf("l")) === "llo";
  if (!bitOk || !eqOk || !strOk) {
    throw new Error("js semantics mismatch");
  }
  checked = true;
}

/** @invariant */
export function ok(): boolean {
  return true;
}
"#;

    let sem_report = check_typescript_source(
        Path::new("js-semantics.ts"),
        semantics_source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { explicit_invariants: true, ..LowerOptions::default() },
        },
    )
    .expect("js-semantics.ts should check");
    assert!(sem_report.outcome.is_ok());
    assert_eq!(sem_report.outcome.stats().distinct_states, 2);

    let random_str_source = r#"
let saved = 0;
let s = "";

export function draw(): void {
  const _r0 = Math.random();
  saved = Math.random();
  s = `${saved}`;
}

/** @invariant */
export function ok(): boolean {
  return s === "" || saved !== Math.random();
}
"#;

    let rand_report = check_typescript_source(
        Path::new("random-string.ts"),
        random_str_source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { explicit_invariants: true, ..LowerOptions::default() },
        },
    )
    .expect("random-string.ts should check");
    let CheckOutcome::InvariantViolation(v) = &rand_report.outcome else {
        panic!("expected engine error when converting symbolic Math.random() to string");
    };
    assert!(
        v.invariant.contains("engine error"),
        "expected engine error on Random->string, got: {}",
        v.invariant
    );
}

#[test]
fn async_invariant_unwraps_fulfilled_promise_and_detects_false() {
    let source = r"
let balance = 1;

export function withdraw(): void {
  balance -= 2;
}

/** @invariant */
export async function safe(): Promise<boolean> {
  return balance >= 0;
}
";

    let report = check_typescript_source(
        Path::new("async-inv.ts"),
        source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { explicit_invariants: true, ..LowerOptions::default() },
        },
    )
    .expect("async-inv.ts should check");

    let CheckOutcome::InvariantViolation(v) = &report.outcome else {
        panic!("expected async invariant returning Promise<false> to report violation");
    };
    assert_eq!(v.invariant, "safe");
}

#[test]
fn optional_chain_short_circuit_semantics() {
    let chain_source = r"
let u: { p: { n?: number; m: (x: number) => number } } | null = null;
let nonNull: { p: { n?: number } } = { p: { n: 42 } };
let sideEffects = 0;
let seen = false;
let callRes: number | undefined = 1;
let delNull = false;
let delReal = false;
let nestedOk = false;

function bump(): number {
  sideEffects += 1;
  return sideEffects;
}

const holder: { recv: (v: number | undefined) => boolean } | null = {
  recv: (v: number | undefined) => v === undefined,
};

export function run(): void {
  if (seen) return;
  seen = u?.p.n === undefined;
  callRes = u?.p.m(bump());
  delNull = delete u?.p.n;
  delReal = delete nonNull?.p.n;
  nestedOk = holder?.recv(u?.p.n) === true;
}

/** @invariant */
export function chainsOk(): boolean {
  if (!seen) return true;
  return (
    callRes === undefined &&
    sideEffects === 0 &&
    delNull &&
    delReal &&
    nonNull.p.n === undefined &&
    nestedOk
  );
}
";

    let chain_report = check_typescript_source(
        Path::new("optional-chain.ts"),
        chain_source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { explicit_invariants: true, ..LowerOptions::default() },
        },
    )
    .expect("optional-chain.ts should check");
    assert!(
        chain_report.outcome.is_ok(),
        "expected optional chains to short-circuit cleanly, got: {:?}",
        chain_report.outcome
    );
    assert_eq!(chain_report.outcome.stats().distinct_states, 2);

    let non_chain_source = r"
let u: { p: number } | null = null;
let seen = 0;

export function deref(): void {
  seen = (u as unknown as { p: number }).p;
}

/** @invariant */
export function ok(): boolean {
  return seen === 0;
}
";

    let non_chain_report = check_typescript_source(
        Path::new("non-chain-null.ts"),
        non_chain_source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { explicit_invariants: true, ..LowerOptions::default() },
        },
    )
    .expect("non-chain-null.ts should check");
    let CheckOutcome::InvariantViolation(v) = &non_chain_report.outcome else {
        panic!("expected TypeError violation on non-optional u.p when u is null");
    };
    assert!(v.invariant.contains("threw"), "got: {}", v.invariant);
}

struct TempWorkspaceDir {
    path: PathBuf,
}

impl TempWorkspaceDir {
    fn new(name: &str) -> Self {
        let dir =
            repo_root().join("target").join(format!("tla-heap-test-{name}-{}", std::process::id()));
        drop(std::fs::remove_dir_all(&dir));
        std::fs::create_dir_all(&dir).expect("create test workspace dir");
        Self { path: dir }
    }

    fn write(&self, rel: &str, content: &str) -> PathBuf {
        let full = self.path.join(rel);
        if let Some(parent) = full.parent() {
            std::fs::create_dir_all(parent).expect("create parent dirs");
        }
        std::fs::write(&full, content).expect("write test file");
        full
    }
}

impl Drop for TempWorkspaceDir {
    fn drop(&mut self) {
        drop(std::fs::remove_dir_all(&self.path));
    }
}

#[test]
fn multi_file_workspace_imports_isolated_envs() {
    let ws = TempWorkspaceDir::new("imports-ok");
    ws.write(
        "types.ts",
        r#"
export type StepMode = "up" | "down";
"#,
    );
    ws.write(
        "default-dep.ts",
        r"
export default function scale(n: number): number {
  return n * 2;
}
",
    );
    ws.write(
        "dep.ts",
        r"
let secret = 10;
export const BASE = 1;
export function bump(delta: number): number {
  secret += delta;
  return secret;
}
export function readSecret(): number {
  return secret;
}
",
    );
    let main_path = ws.write(
        "main.ts",
        r#"
import type { StepMode } from "./types";
import { BASE, bump as bumpDep } from "./dep";
import * as depNs from "./dep";
import scale from "./default-dep";

let secret = 0;
let lastDep = depNs.readSecret();

export function step(mode: StepMode): void {
  if (mode === "up" && secret < 2) {
    secret += BASE;
    lastDep = bumpDep(scale(1));
  } else if (mode === "down" && secret > 0) {
    secret -= BASE;
    lastDep = bumpDep(-scale(1));
  }
}

/** @invariant */
export function isolatedAndConsistent(): boolean {
  return secret >= 0 && secret <= 2 && lastDep === depNs.readSecret() && lastDep >= 10;
}
"#,
    );

    let report = check_typescript_file(
        &main_path,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions {
                explicit_invariants: true,
                fail_on_skip: true,
                ..LowerOptions::default()
            },
        },
    )
    .expect("multi-file import module should lower and check with 0 skips");
    assert!(
        report.model.skipped().is_empty(),
        "expected 0 skips, got: {:?}",
        report.model.skipped()
    );
    assert!(
        report.outcome.is_ok(),
        "expected multi-file invariant to hold, got: {:?}",
        report.outcome
    );
    assert_eq!(report.outcome.stats().distinct_states, 3);
}

#[test]
fn multi_file_workspace_imports_fail_closed_on_unresolved_and_cycle() {
    let ws = TempWorkspaceDir::new("imports-fail");
    let unresolved_path = ws.write(
        "unresolved.ts",
        r#"
import { missing } from "./does-not-exist";
export function run(): void {
  void missing;
}
"#,
    );
    let err = lower_typescript_file(
        &unresolved_path,
        LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
    )
    .expect_err("unresolved value import must fail under fail_on_skip");
    assert!(
        matches!(err, HeapError::SkippedWithFailOnSkip(_)),
        "expected SkippedWithFailOnSkip, got: {err}"
    );

    ws.write(
        "cyc_b.ts",
        r#"
import { aVal } from "./cyc_a";
export const bVal = aVal + 1;
"#,
    );
    let cyc_a = ws.write(
        "cyc_a.ts",
        r#"
import { bVal } from "./cyc_b";
export const aVal = bVal + 1;
export function ping(): void {}
"#,
    );
    let cyc_err = lower_typescript_file(
        &cyc_a,
        LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
    )
    .expect_err("circular value import must fail under fail_on_skip");
    assert!(
        matches!(cyc_err, HeapError::SkippedWithFailOnSkip(_)),
        "expected SkippedWithFailOnSkip for cycle, got: {cyc_err}"
    );
}

#[test]
fn object_and_class_getters_setters_with_this_binding() {
    let source = r"
class BasePool {
  _free = 1;
  static _total = 0;

  get free(): number {
    return this._free;
  }

  set free(v: number) {
    this._free = v < 0 ? 0 : v;
  }

  static get total(): number {
    return this._total;
  }

  static set total(v: number) {
    this._total = v;
  }
}

class SubPool extends BasePool {
  get healthy(): boolean {
    return this.free > 0;
  }
}

const pool = new SubPool();
const box = {
  _n: 2,
  get doubled(): number {
    return this._n * 2;
  },
  set doubled(v: number) {
    this._n = v / 2;
  },
};

let snapshot = 0;

export function mutate(): void {
  if (pool.free < 3) {
    pool.free += 1;
    BasePool.total = pool.free;
    box.doubled = 10;
    const { doubled } = box;
    const copy = { ...box };
    snapshot = doubled + copy.doubled;
  }
}

/** @invariant */
export function accessorsWork(): boolean {
  return pool.healthy && pool.free <= 3 && (snapshot === 0 || (snapshot === 20 && BasePool.total === pool.free));
}
";

    let report = check_typescript_source(
        Path::new("getters-setters.ts"),
        source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { explicit_invariants: true, ..LowerOptions::default() },
        },
    )
    .expect("getters-setters.ts should lower and check");
    assert!(
        report.outcome.is_ok(),
        "expected getter/setter invariant to hold, got: {:?}",
        report.outcome
    );
    assert_eq!(report.outcome.stats().distinct_states, 3);
}

#[test]
fn unhandled_promise_rejection_detection_and_fingerprinting() {
    let unhandled_source = r#"
let done = false;

export function fireAndForget(): void {
  if (!done) {
    done = true;
    Promise.reject(new Error("boom")).then((x) => x);
  }
}

/** @invariant */
export function ok(): boolean {
  return true;
}
"#;

    let report = check_typescript_source(
        Path::new("unhandled-rejection.ts"),
        unhandled_source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { explicit_invariants: true, ..LowerOptions::default() },
        },
    )
    .expect("unhandled-rejection.ts should check");
    let CheckOutcome::InvariantViolation(v) = &report.outcome else {
        panic!("expected UnhandledPromiseRejection violation");
    };
    assert!(
        v.invariant.contains("UnhandledPromiseRejection"),
        "expected UnhandledPromiseRejection in violation, got: {}",
        v.invariant
    );

    let handled_source = r#"
let caught = 0;

export async function safeReject(): Promise<void> {
  if (caught < 2) {
    Promise.reject("err1").catch(() => {
      caught += 1;
    });
    try {
      await Promise.reject("err2");
    } catch {
      caught += 1;
    }
  }
}

/** @invariant */
export function ok(): boolean {
  return caught <= 2;
}
"#;

    let handled_report = check_typescript_source(
        Path::new("handled-rejection.ts"),
        handled_source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { explicit_invariants: true, ..LowerOptions::default() },
        },
    )
    .expect("handled-rejection.ts should check");
    assert!(
        handled_report.outcome.is_ok(),
        "handled rejections should not fail, got: {:?}",
        handled_report.outcome
    );

    // Fingerprint must distinguish handled vs unhandled rejected promise.
    let table = Fp64Table::new(0);
    let mut state_unhandled = HeapState::new();
    let p_unhandled = state_unhandled.alloc_obj(JsObject::Promise {
        state: PromiseState::Rejected(JsVal::Str(intern("x"))),
        reactions: Vec::new(),
        handled: false,
    });
    state_unhandled.define_binding(state_unhandled.root_env, intern("p"), JsVal::Obj(p_unhandled));

    let mut state_handled = HeapState::new();
    let p_handled = state_handled.alloc_obj(JsObject::Promise {
        state: PromiseState::Rejected(JsVal::Str(intern("x"))),
        reactions: Vec::new(),
        handled: true,
    });
    state_handled.define_binding(state_handled.root_env, intern("p"), JsVal::Obj(p_handled));

    assert_ne!(
        fingerprint_heap(&canonicalize(&state_unhandled), &table),
        fingerprint_heap(&canonicalize(&state_handled), &table)
    );
}

#[test]
fn heap_liveness_examples_and_pass_violation() {
    for rel in [
        "packages/tla-ts/tests/fixtures/typescript/examples/single-lane-bridge/single-lane-bridge.ts",
        "packages/tla-ts/tests/fixtures/typescript/examples/dining-philosophers/dining-philosophers.ts",
    ] {
        let path = repo_root().join(rel);
        let report = check_typescript_file(
            &path,
            CheckOptions {
                search: SearchMode::Bfs { workers: 1 },
                lower: LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
            },
        )
        .unwrap_or_else(|err| panic!("{rel} should lower with zero skipped: {err}"));
        assert!(report.outcome.is_ok(), "{rel}: safety should pass");
        assert!(report.model.skipped().is_empty(), "{rel}: expected 0 skipped temporal properties");
        assert!(report.model.has_liveness_properties(), "{rel}: expected liveness properties");
        let live = report.model.check_liveness(tla_liveness::LivenessOptions::default());
        assert!(live.is_ok(), "{rel}: liveness should pass, got {live:?}");
    }

    let passing = r"
let x = 0;
/** @fair */
export function inc(): void { if (x < 2) x += 1; }
/** @always */
export function bounded(): boolean { return x <= 2; }
/** @eventually */
export function reachesTwo(): boolean { return x === 2; }
";
    let pass_report = check_typescript_source(
        Path::new("heap-live-pass.ts"),
        passing,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
        },
    )
    .expect("passing heap liveness spec should lower");
    assert!(pass_report.outcome.is_ok());
    assert!(pass_report.model.check_liveness(tla_liveness::LivenessOptions::default()).is_ok());

    let failing = r"
let x = 0;
export function inc(): void { if (x < 2) x += 1; }
/** @eventually */
export function reachesTwo(): boolean { return x === 2; }
";
    let fail_report = check_typescript_source(
        Path::new("heap-live-fail.ts"),
        failing,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
        },
    )
    .expect("failing heap liveness spec should lower");
    assert!(fail_report.outcome.is_ok());
    match fail_report.liveness {
        Some(tla_liveness::LivenessOutcome::Violation(lasso)) => {
            assert!(!lasso.cycle.is_empty());
        }
        other => panic!("expected lasso violation in report.liveness without @fair, got {other:?}"),
    }

    // Throwing @leadsTo premise must fail closed as Incomplete, never vacuously Ok.
    let throwing = r#"
let x = 0;
export function inc(): void { if (x < 1) x += 1; }
function isDone(): boolean { return x === 1; }
/** @leadsTo isDone */
export function badPremise(): boolean { throw new Error("boom"); }
"#;
    let throw_report = check_typescript_source(
        Path::new("heap-live-throw.ts"),
        throwing,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
        },
    )
    .expect("throwing heap liveness spec should lower");
    assert!(
        matches!(throw_report.liveness, Some(tla_liveness::LivenessOutcome::Incomplete(_))),
        "expected Incomplete for throwing @leadsTo premise, got {:?}",
        throw_report.liveness
    );

    // DFID with fail_on_skip must reject specs with temporal properties.
    let dfid_err = check_typescript_source(
        Path::new("heap-live-dfid.ts"),
        passing,
        CheckOptions {
            search: SearchMode::Dfid { max_depth: 3 },
            lower: LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
        },
    )
    .err()
    .expect("DFID + fail_on_skip should reject temporal properties");
    assert!(matches!(dfid_err, HeapError::SkippedWithFailOnSkip(_)));
}

#[test]
fn live_map_and_set_for_of_iteration_mutation_semantics() {
    let source = r#"
let mapLog = "";
let setLog = "";
let ran = false;

export function run(): void {
  if (ran) return;
  ran = true;

  const m = new Map<string, number>([["a", 1], ["b", 2], ["c", 3]]);
  let readdedA = false;
  for (const [k, v] of m) {
    mapLog += `${k}:${v},`;
    if (k === "a" && !readdedA) {
      readdedA = true;
      m.delete("b");
      m.delete("a");
      m.set("d", 4);
      m.set("a", 9);
    }
  }

  const s = new Set<string>(["x", "y", "z"]);
  let readdedX = false;
  for (const item of s) {
    setLog += `${item},`;
    if (item === "x" && !readdedX) {
      readdedX = true;
      s.delete("y");
      s.delete("x");
      s.add("w");
      s.add("x");
    }
  }
}

/** @invariant */
export function liveOrderMatchesEsSpec(): boolean {
  if (!ran) return true;
  return mapLog === "a:1,c:3,d:4,a:9," && setLog === "x,z,w,x,";
}
"#;

    let report = check_typescript_source(
        Path::new("live-iter.ts"),
        source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { explicit_invariants: true, ..LowerOptions::default() },
        },
    )
    .expect("live-iter.ts should check");
    assert!(
        report.outcome.is_ok(),
        "expected ES live Map/Set for..of order, got: {:?}",
        report.outcome
    );
    assert_eq!(report.outcome.stats().distinct_states, 2);
}

#[test]
fn exported_class_instance_checking() {
    let class_source = r"
export class BoundedCounter {
  count = 0;

  private bump(n: number): void {
    this.count += n;
  }

  inc(delta: 1 | 2): void {
    if (this.count + delta <= 4) {
      this.bump(delta);
    }
  }

  reset(): void {
    this.count = 0;
  }

  /** @invariant */
  withinBounds(): boolean {
    return this.count >= 0 && this.count <= 4;
  }
}
";

    let class_report = check_typescript_source(
        Path::new("exported-class.ts"),
        class_source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { explicit_invariants: true, ..LowerOptions::default() },
        },
    )
    .expect("exported-class.ts should lower and check");
    assert!(
        class_report.outcome.is_ok(),
        "exported class invariant should hold, got: {:?}",
        class_report.outcome
    );
    assert_eq!(class_report.outcome.stats().distinct_states, 5);
}

#[test]
fn timers_and_uint8array_buffer_basics() {
    let timer_and_buffer_source = r#"
let order = "";
let bufOk = true;
let done = false;

export async function run(): Promise<void> {
  if (done) return;
  done = true;

  const cancelled = setTimeout(() => {
    order += "CANCELLED,";
  }, 5);
  clearTimeout(cancelled);

  setTimeout(() => {
    order += "t20,";
  }, 20);

  setTimeout(() => {
    order += "t10,";
    queueMicrotask(() => {
      order += "micro,";
    });
  }, 10);

  const awaited = await new Promise<number>((resolve) => {
    setTimeout(() => resolve(42), 15);
  });
  order += `await:${awaited},`;

  const u8 = new Uint8Array([0x68, 0x69]);
  const bUtf8 = Buffer.from("hi");
  const bHex = Buffer.from("6869", "hex");
  const b64 = Buffer.from("aGk=", "base64");
  const alloc = Buffer.alloc(3, 0x41);
  alloc[1] = 0x42;

  bufOk =
    u8.length === 2 &&
    u8[0] === 0x68 &&
    bUtf8.toString("hex") === "6869" &&
    bHex.toString("utf8") === "hi" &&
    b64.toString("base64") === "aGk=" &&
    b64.toString("utf8") === "hi" &&
    alloc.toString("utf8") === "ABA" &&
    Buffer.isBuffer(bUtf8) &&
    bUtf8.equals(bHex);
}

/** @invariant */
export function timersAndBuffersCorrect(): boolean {
  if (!done) return true;
  return order === "t10,micro,await:42,t20," && bufOk;
}
"#;

    let tb_report = check_typescript_source(
        Path::new("timers-buffers.ts"),
        timer_and_buffer_source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { explicit_invariants: true, ..LowerOptions::default() },
        },
    )
    .expect("timers-buffers.ts should check");
    assert!(
        tb_report.outcome.is_ok(),
        "expected timers and Buffer/Uint8Array invariant to hold, got: {:?}",
        tb_report.outcome
    );
    assert_eq!(tb_report.outcome.stats().distinct_states, 2);
}

#[test]
fn es_module_live_bindings_propagate_to_importers_namespaces_and_reexports() {
    let ws = TempWorkspaceDir::new("live-bindings");
    ws.write(
        "dep.ts",
        r"
export let count = 0;
export function inc(): void {
  if (count < 3) {
    count += 1;
  }
}
",
    );
    ws.write(
        "reexport.ts",
        r#"
export { count as reCount } from "./dep";
export * from "./dep";
"#,
    );
    let main_path = ws.write(
        "main.ts",
        r#"
import { count, inc } from "./dep";
import * as depNs from "./dep";
import { reCount } from "./reexport";

export function step(): void {
  inc();
}

/** @invariant */
export function liveCountStaysBelowTwo(): boolean {
  return count === depNs.count && count === reCount && count < 2;
}
"#,
    );

    let report = check_typescript_file(
        &main_path,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions {
                explicit_invariants: true,
                fail_on_skip: true,
                ..LowerOptions::default()
            },
        },
    )
    .expect("live-bindings test should lower and check");
    let CheckOutcome::InvariantViolation(v) = &report.outcome else {
        panic!("expected liveCountStaysBelowTwo to fail once dep.ts mutates count to 2");
    };
    assert_eq!(v.invariant, "liveCountStaysBelowTwo");
    assert_eq!(v.steps.len(), 3);
}

#[test]
fn timer_ids_remain_monotonic_across_actions_and_never_collide() {
    let source = r"
let pending = 0;
let fired = 0;

export function poke(): void {
  if (fired < 2) {
    const next = setTimeout(() => {
      fired += 1;
    }, 10);
    clearTimeout(pending);
    pending = next;
  }
}

/** @invariant */
export function firedReachesTwo(): boolean {
  return fired < 2;
}
";

    let report = check_typescript_source(
        Path::new("timer-monotonic.ts"),
        source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { explicit_invariants: true, ..LowerOptions::default() },
        },
    )
    .expect("timer-monotonic.ts should check");
    let CheckOutcome::InvariantViolation(v) = &report.outcome else {
        panic!("expected second poke() timer to fire and reach fired === 2");
    };
    assert_eq!(v.invariant, "firedReachesTwo");
    assert_eq!(v.steps.len(), 3);
}

#[test]
fn dep_module_uninitialized_let_is_bound_in_dep_env() {
    let ws = TempWorkspaceDir::new("dep-uninit-let");
    ws.write(
        "dep.ts",
        r#"
let mode: "a" | "b";
let unresolvableAnnotation: unknown;

export function setMode(next: "a" | "b"): void {
  mode = next;
  unresolvableAnnotation = next;
}

export function getMode(): string | undefined {
  return mode;
}

export function getRaw(): unknown {
  return unresolvableAnnotation;
}
"#,
    );
    let main_path = ws.write(
        "main.ts",
        r#"
import { setMode, getMode, getRaw } from "./dep";

let seen: string = "init";

export function choose(m: "a" | "b"): void {
  setMode(m);
  seen = getMode() ?? "missing";
}

/** @invariant */
export function depVarBoundAndIsolated(): boolean {
  if (seen === "init") {
    return getMode() === undefined;
  }
  return seen === getMode() && getRaw() === seen;
}
"#,
    );

    let report = check_typescript_file(
        &main_path,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions {
                explicit_invariants: true,
                fail_on_skip: true,
                ..LowerOptions::default()
            },
        },
    )
    .expect("dep with uninitialized let should lower and check");
    assert!(
        report.outcome.is_ok(),
        "expected depVarBoundAndIsolated to hold, got: {:?}",
        report.outcome
    );
    assert_eq!(report.outcome.stats().distinct_states, 3);
}

#[test]
fn cross_module_type_alias_collision_respects_explicit_imports_and_renames() {
    let ws = TempWorkspaceDir::new("type-alias-collision");
    ws.write(
        "a.ts",
        r"
export type Mode = 1 | 2;
",
    );
    ws.write(
        "b.ts",
        r#"
export type Mode = "x" | "y" | "z";
export const TAG = 10;
"#,
    );
    let main_path = ws.write(
        "main.ts",
        r#"
import type { Mode as EntryMode } from "./a";
import { TAG } from "./b";

let last = 0;

export function step(m: EntryMode): void {
  last = m + TAG;
}

/** @invariant */
export function onlyNumericModeExplored(): boolean {
  return last === 0 || last === 11 || last === 12;
}
"#,
    );

    let report = check_typescript_file(
        &main_path,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions {
                explicit_invariants: true,
                fail_on_skip: true,
                ..LowerOptions::default()
            },
        },
    )
    .expect("type alias collision test should lower and check");
    assert!(
        report.outcome.is_ok(),
        "expected only numeric Mode (1 | 2) to be explored, got: {:?}",
        report.outcome
    );
    assert_eq!(report.outcome.stats().distinct_states, 3);
}

#[test]
fn exported_class_unresolvable_method_records_skip_with_fail_on_skip() {
    let source = r"
let x = 0;

export function standalone(): void {
  if (x < 1) x += 1;
}

export class Helper {
  apply(untypedParam): void {
    void untypedParam;
  }
}
";

    let err = lower_typescript_source(
        Path::new("class-skip.ts"),
        source,
        LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
    )
    .expect_err("unresolvable public class method must fail under fail_on_skip");
    let HeapError::SkippedWithFailOnSkip(skipped) = err else {
        panic!("expected SkippedWithFailOnSkip, got: {err}");
    };
    assert!(
        skipped.iter().any(|msg| msg.contains("Helper.apply")),
        "expected skip message mentioning Helper.apply, got: {skipped:?}"
    );
}

#[test]
fn imported_type_alias_nested_ref_and_type_only_reexport_not_captured_by_entry() {
    let ws = TempWorkspaceDir::new("type-alias-nested-ref");
    ws.write(
        "modes.ts",
        r"
type Base = 1 | 2;
export type Mode = Base;
",
    );
    ws.write(
        "reexport.ts",
        r#"
import type { Mode } from "./modes";
export type { Mode as ReMode };
export type { Mode } from "./modes";
export const ONE = 1;
"#,
    );
    let main_path = ws.write(
        "main.ts",
        r#"
import type { Mode, ReMode } from "./reexport";
import { ONE } from "./reexport";

type Base = "x";
let seen: number | Base = 0;

export function step(m: Mode): void {
  seen = m + ONE;
}

export function stepRe(m: ReMode): void {
  seen = m;
}

/** @invariant */
export function neverExploresStringBase(): boolean {
  return typeof seen === "number" && seen >= 0 && seen <= 3;
}
"#,
    );

    let report = check_typescript_file(
        &main_path,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions {
                explicit_invariants: true,
                fail_on_skip: true,
                ..LowerOptions::default()
            },
        },
    )
    .expect("nested type alias and type-only re-export should lower and check");
    assert!(
        report.outcome.is_ok(),
        "expected numeric Mode (1 | 2) without entry Base capture, got: {:?}",
        report.outcome
    );
    assert_eq!(report.outcome.stats().distinct_states, 4);
}

#[test]
fn dep_module_unsupported_exported_enum_fails_under_fail_on_skip() {
    let ws = TempWorkspaceDir::new("dep-enum-skip");
    ws.write(
        "dep.ts",
        r"
export enum Mode {
  A,
  B,
}
export function set(m: number): void {
  void m;
}
",
    );
    let main_path = ws.write(
        "main.ts",
        r#"
import { Mode, set } from "./dep";

export function run(): void {
  set(Mode.A);
}
"#,
    );

    let err = lower_typescript_file(
        &main_path,
        LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
    )
    .expect_err("exported enum in dependency must fail under fail_on_skip");
    assert!(
        matches!(err, HeapError::SkippedWithFailOnSkip(_)),
        "expected SkippedWithFailOnSkip, got: {err}"
    );
}

#[test]
fn mutually_importing_type_modules_resolve_per_alias_without_entry_capture() {
    let ws = TempWorkspaceDir::new("mutual-type-modules");
    ws.write(
        "a.ts",
        r#"
import type { Base } from "./b";
export type Other = 1 | 2;
export type Mode = Base;
"#,
    );
    ws.write(
        "b.ts",
        r#"
import type { Other } from "./a";
export type Base = Other | 3;
"#,
    );
    let main_path = ws.write(
        "main.ts",
        r#"
import type { Mode } from "./a";
import type { Base } from "./b";

type Other = "x";
let seen: number | Other = 0;

export function step(m: Base): void {
  seen = m;
}

export function stepMode(m: Mode): void {
  seen = m;
}

/** @invariant */
export function exploresOnlyNumericSet(): boolean {
  return typeof seen === "number" && seen >= 0 && seen <= 3;
}
"#,
    );

    let report = check_typescript_file(
        &main_path,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions {
                explicit_invariants: true,
                fail_on_skip: true,
                ..LowerOptions::default()
            },
        },
    )
    .expect("mutually importing type modules should lower and check");
    assert!(
        report.outcome.is_ok(),
        "expected Base and Mode to explore only 1 | 2 | 3, got: {:?}",
        report.outcome
    );
    assert_eq!(report.outcome.stats().distinct_states, 4);
}
