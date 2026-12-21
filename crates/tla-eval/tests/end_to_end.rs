use std::path::{Path, PathBuf};

use tla_core::{CheckOutcome, format_counterexample_trace};
use tla_eval::{
    CheckOptions, DomainOptions, EvalError, LowerOptions, SearchMode, check_typescript_file,
    check_typescript_source,
};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root")
        .to_path_buf()
}

#[test]
fn coffee_can_exact_state_count_parity() {
    let path = repo_root()
        .join("packages/tla-ts/tests/fixtures/typescript/examples/coffee-can/coffee-can.ts");

    for workers in [1, 4] {
        let report = check_typescript_file(
            &path,
            CheckOptions {
                search: SearchMode::Bfs { workers },
                lower: LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
            },
        )
        .expect("coffee-can should lower and check cleanly with zero skipped");

        assert!(report.outcome.is_ok(), "expected no invariant violation");
        assert_eq!(report.model.module().skipped.len(), 0);
        assert!(report.model.has_liveness_properties());
        assert_eq!(report.model.module().temporal_properties.len(), 4);
        assert!(
            report.model.module().invariants.iter().any(|inv| inv.name == "typeInvariant"),
            "typeInvariant after temporal export must still be checked"
        );
        let stats = report.outcome.stats();
        assert_eq!(stats.generated_states, 20_002);
        assert_eq!(stats.distinct_states, 5_150);
        if workers == 1 {
            let live = report.model.check_liveness(tla_liveness::LivenessOptions::default());
            assert!(live.is_ok(), "coffee-can liveness should pass: {live:?}");
        }
    }
}

#[test]
fn token_ring_exact_state_count_parity() {
    let path = repo_root()
        .join("packages/tla-ts/tests/fixtures/typescript/examples/token-ring/token-ring.ts");

    for workers in [1, 4] {
        let report = check_typescript_file(
            &path,
            CheckOptions {
                search: SearchMode::Bfs { workers },
                lower: LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
            },
        )
        .expect("token-ring should lower and check cleanly with zero skipped");

        assert!(report.outcome.is_ok(), "expected no invariant violation");
        assert_eq!(report.model.module().skipped.len(), 0);
        assert!(report.model.has_liveness_properties());
        assert_eq!(report.model.module().temporal_properties.len(), 1);
        let stats = report.outcome.stats();
        assert_eq!(stats.generated_states, 13_750);
        assert_eq!(stats.distinct_states, 3_125);
        if workers == 1 {
            let live = report.model.check_liveness(tla_liveness::LivenessOptions::default());
            assert!(live.is_ok(), "token-ring liveness should pass: {live:?}");
        }
    }
}

#[test]
fn detects_invariant_violation_and_formats_readable_action_trace() {
    let source = r#"
const LIMIT = 2;
const cache = new Map<string, number>();

export const put = (key: "a" | "b" | "c", value: 1 | 2): void => {
  // Bug: forgets to evict oldest key when cache grows past LIMIT.
  cache.set(key, value);
};

/** @invariant */
export const boundedSize = (): boolean => cache.size <= LIMIT;
"#;

    let report = check_typescript_source(
        Path::new("buggy-cache.ts"),
        source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions {
                explicit_invariants: true,
                fail_on_skip: true,
                ..LowerOptions::default()
            },
        },
    )
    .expect("buggy-cache should lower cleanly");

    let CheckOutcome::InvariantViolation(violation) = &report.outcome else {
        panic!("expected invariant violation, got Ok");
    };
    assert_eq!(violation.invariant, "boundedSize");
    assert_eq!(violation.steps.len(), 4);

    let formatted = format_counterexample_trace(&report.model, violation);
    assert!(formatted.contains("Error: Invariant boundedSize is violated."));
    assert!(formatted.contains("State 1: <Initial predicate>"));
    assert!(formatted.contains("put("));
    assert!(formatted.contains("State 4:"));
}

#[test]
fn catches_uncaught_throw_and_respects_throws_tag() {
    let buggy = r#"
let balance = 1;

export const withdraw = (amount: 1 | 2): void => {
  if (amount > balance) {
    throw new Error("insufficient funds");
  }
  balance -= amount;
};
"#;

    let report = check_typescript_source(Path::new("bank.ts"), buggy, CheckOptions::default())
        .expect("bank should lower");
    assert!(
        matches!(report.outcome, CheckOutcome::InvariantViolation(_)),
        "expected uncaught throw to trigger violation"
    );

    let expected = r#"
let balance = 1;

/** @throws */
export const withdraw = (amount: 1 | 2): void => {
  if (amount > balance) {
    throw new Error("insufficient funds");
  }
  balance -= amount;
};
"#;

    let ok_report =
        check_typescript_source(Path::new("bank-expected.ts"), expected, CheckOptions::default())
            .expect("bank-expected should lower");
    assert!(ok_report.outcome.is_ok());
}

#[test]
fn respects_explicit_invariants_flag() {
    let source = r"
let count = 0;

export const inc = (): void => {
  if (count >= 2) return;
  count += 1;
};

export const unannotatedCheck = (): boolean => count < 2;
";

    let implicit = check_typescript_source(
        Path::new("implicit.ts"),
        source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { explicit_invariants: false, ..LowerOptions::default() },
        },
    )
    .expect("implicit check");
    assert!(
        matches!(implicit.outcome, CheckOutcome::InvariantViolation(_)),
        "implicit mode should check unannotatedCheck and catch count === 2"
    );

    let explicit = check_typescript_source(
        Path::new("explicit.ts"),
        source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { explicit_invariants: true, ..LowerOptions::default() },
        },
    )
    .expect("explicit check");
    assert!(
        explicit.outcome.is_ok(),
        "explicitInvariants mode should not treat unannotatedCheck as an invariant"
    );
}

#[test]
fn shrinks_parameter_rungs_and_reports_unsupported_with_fail_on_skip() {
    // 5 number params at rung 0 = 7^5 = 16,807 > 10,000 -> automatically shrinks to rung 1 (3^5 = 243).
    let shrink_source = r"
let sum = 0;
export const addFive = (a: number, b: number, c: number, d: number, e: number): void => {
  const next = a + b + c + d + e;
  if (next === sum) return;
  sum = Math.max(-2, Math.min(2, next));
};
";
    let report = check_typescript_source(
        Path::new("shrink.ts"),
        shrink_source,
        CheckOptions {
            search: SearchMode::Dfid { max_depth: 2 },
            lower: LowerOptions {
                domains: DomainOptions::default(),
                explicit_invariants: true,
                fail_on_skip: true,
            },
        },
    )
    .expect("should shrink to rung 1 instead of failing");
    assert!(report.outcome.is_ok());
    assert_eq!(report.model.module().actions[0].arg_tuples.len(), 243);

    // Async export must produce EvalUnsupported and fail under -failOnSkip.
    let async_source = r"
let count = 0;
export const fetchCount = async (): Promise<void> => {
  count += 1;
};
";
    let err = check_typescript_source(
        Path::new("async-mod.ts"),
        async_source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
        },
    )
    .err()
    .expect("failOnSkip must error on async export");
    assert!(matches!(err, EvalError::SkippedWithFailOnSkip { .. }));
}

#[test]
fn supports_control_flow_sets_arrays_strings_and_try_catch() {
    let source = r#"
const tags = new Set<string>();
let log: string[] = [];

const normalize = (raw: string): string => raw.trim();

export const addTag = (raw: string): void => {
  const clean = normalize(raw);
  if (clean.length === 0 || tags.has(clean)) return;
  try {
    if (clean.startsWith("z")) throw new Error("bad");
    tags.add(clean);
    const items = [...tags];
    for (const item of items) {
      if (!log.includes(item)) {
        log.push(item);
      }
    }
  } catch {
    return;
  }
};

export const clearAll = (): void => {
  if (tags.size === 0 && log.length === 0) return;
  tags.clear();
  log = [];
};

/** @invariant */
export const logMatchesTags = (): boolean => log.length === tags.size;
"#;

    let report = check_typescript_source(
        Path::new("tags.ts"),
        source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions {
                explicit_invariants: true,
                fail_on_skip: true,
                ..LowerOptions::default()
            },
        },
    )
    .expect("tags should lower and check");
    assert!(report.outcome.is_ok());
    assert!(report.outcome.stats().distinct_states > 1);
}

#[test]
fn arrow_closure_reads_and_mutates_enclosing_locals() {
    let source = r"
let result = 0;
let filteredLen = 0;

export const run = (threshold: 1 | 2): void => {
  const offset = threshold * 10;
  let sum = 0;
  const items = [1, 2, 3];
  const kept = items.filter((value) => {
    sum += value + offset;
    return value >= threshold;
  });
  const mapped = kept.map((value) => value + offset);
  let mappedSum = 0;
  for (const item of mapped) {
    mappedSum += item;
  }
  result = sum + mappedSum;
  filteredLen = kept.length;
};

/** @invariant */
export const matchesExpected = (): boolean =>
  (result === 0 && filteredLen === 0)
  || (result === 72 && filteredLen === 3)
  || (result === 111 && filteredLen === 2);
";

    let report = check_typescript_source(
        Path::new("arrow-closure.ts"),
        source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions {
                explicit_invariants: true,
                fail_on_skip: true,
                ..LowerOptions::default()
            },
        },
    )
    .expect("arrow closure model should lower and check");
    assert!(report.outcome.is_ok(), "closure reads/mutations should match expected values");
    assert_eq!(report.outcome.stats().distinct_states, 3);
}

#[test]
fn mutating_nested_collection_writes_back_and_rejects_unresolvable_receiver() {
    let nested_source = r#"
let state = {
  map: new Map<string, number>(),
  set: new Set<string>(),
  arr: [] as number[],
};

export const mutate = (key: "a" | "b"): void => {
  if (state.map.has(key)) return;
  state.map.set(key, 1);
  state.set.add(key);
  state.arr.push(1);
};

/** @invariant */
export const collectionsStayInSync = (): boolean =>
  state.map.size === state.set.size && state.set.size === state.arr.length;
"#;

    let report = check_typescript_source(
        Path::new("nested-collections.ts"),
        nested_source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions {
                explicit_invariants: true,
                fail_on_skip: true,
                ..LowerOptions::default()
            },
        },
    )
    .expect("nested collection mutations should lower and check");
    assert!(report.outcome.is_ok());
    assert_eq!(report.outcome.stats().distinct_states, 5);

    // Temporary receiver expression must be rejected rather than silently mutating a copy.
    let temp_receiver = r#"
let count = 0;
const getMap = (): Map<string, number> => new Map<string, number>();
export const step = (): void => {
  getMap().set("a", 1);
  count += 1;
};
"#;
    let temp_err = check_typescript_source(
        Path::new("temp-receiver.ts"),
        temp_receiver,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
        },
    )
    .err()
    .expect("temporary mutating receiver must fail under failOnSkip");
    assert!(matches!(temp_err, EvalError::SkippedWithFailOnSkip { .. }));

    // Mutating a helper parameter must also be rejected.
    let helper_param_receiver = r#"
const shared = new Map<string, number>();
const insertInto = (target: Map<string, number>, key: string): void => {
  target.set(key, 1);
};
export const step = (key: "a" | "b"): void => {
  insertInto(shared, key);
};
"#;
    let param_err = check_typescript_source(
        Path::new("helper-param-receiver.ts"),
        helper_param_receiver,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
        },
    )
    .err()
    .expect("export calling helper that mutates its parameter must fail under failOnSkip");
    assert!(matches!(param_err, EvalError::SkippedWithFailOnSkip { .. }));

    let param_report = check_typescript_source(
        Path::new("helper-param-receiver.ts"),
        helper_param_receiver,
        CheckOptions::default(),
    )
    .expect("without failOnSkip, export calling failed helper is skipped");
    assert!(
        param_report.model.module().actions.is_empty(),
        "export calling helper that mutates its parameter must not be registered as checked"
    );
    assert!(
        param_report
            .model
            .module()
            .skipped
            .iter()
            .any(|s| s.detail.contains("'step' calls unsupported helper 'insertInto'")),
        "expected skipped entry for 'step' calling 'insertInto'"
    );
}

#[test]
fn fail_on_skip_reports_unhandled_top_level_exports_and_temporal_properties() {
    let cases = [
        (
            "top-level-stmt.ts",
            r"
let x = 0;
class Unused {}
export const inc = (): void => { x += 1; };
",
        ),
        (
            "unsupported-temporal.ts",
            r"
let x = 0;
export const inc = (): void => { if (x < 1) x += 1; };
/** @leadsTo missingTarget */
export const reachesOne = (): boolean => x === 1;
",
        ),
        (
            "exported-destructuring.ts",
            r"
let x = 0;
export const { a } = { a: 1 };
export const inc = (): void => { x += 1; };
",
        ),
        (
            "unsupported-default.ts",
            r"
let x = 0;
export default 42;
export const inc = (): void => { x += 1; };
",
        ),
        (
            "unsupported-named.ts",
            r"
let x = 0;
const VALUE = 1;
export { VALUE };
export const inc = (): void => { x += 1; };
",
        ),
    ];

    for (name, source) in cases {
        let err = check_typescript_source(
            Path::new(name),
            source,
            CheckOptions {
                search: SearchMode::Bfs { workers: 1 },
                lower: LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
            },
        )
        .err()
        .unwrap_or_else(|| panic!("{name} should fail with -failOnSkip"));
        assert!(
            matches!(err, EvalError::SkippedWithFailOnSkip { .. }),
            "{name}: expected SkippedWithFailOnSkip, got {err}"
        );
    }

    // Named and default exports referring to local helper functions should succeed.
    let resolved_exports = r"
let x = 0;
function bump(): void {
  if (x < 2) x += 1;
}
export { bump as step };
export default bump;
";
    let ok_report = check_typescript_source(
        Path::new("resolved-exports.ts"),
        resolved_exports,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
        },
    )
    .expect("named and default exports referencing helpers should lower cleanly");
    assert!(ok_report.outcome.is_ok());
    assert_eq!(ok_report.outcome.stats().distinct_states, 3);
}

#[test]
fn ts_liveness_eventually_and_always_pass_and_violate() {
    let passing = r"
let x = 0;

/** @fair */
export const inc = (): void => {
  if (x < 2) x += 1;
};

/** @always */
export const bounded = (): boolean => x <= 2;

/** @eventually */
export const reachesTwo = (): boolean => x === 2;
";
    let pass_report = check_typescript_source(
        Path::new("live-pass.ts"),
        passing,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
        },
    )
    .expect("passing liveness spec should lower");
    assert!(pass_report.outcome.is_ok());
    assert!(pass_report.model.has_liveness_properties());
    assert!(pass_report.model.check_liveness(tla_liveness::LivenessOptions::default()).is_ok());

    let failing = r"
let x = 0;

export const inc = (): void => {
  if (x < 2) x += 1;
};

/** @eventually */
export const reachesTwo = (): boolean => x === 2;
";
    let fail_report = check_typescript_source(
        Path::new("live-fail.ts"),
        failing,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
        },
    )
    .expect("failing liveness spec should lower");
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
export const inc = (): void => { if (x < 1) x += 1; };
const isDone = (): boolean => x === 1;
/** @leadsTo isDone */
export const badPremise = (): boolean => { throw new Error("boom"); };
"#;
    let throw_report = check_typescript_source(
        Path::new("live-throw.ts"),
        throwing,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
        },
    )
    .expect("throwing liveness spec should lower");
    assert!(
        matches!(throw_report.liveness, Some(tla_liveness::LivenessOutcome::Incomplete(_))),
        "expected Incomplete for throwing @leadsTo premise, got {:?}",
        throw_report.liveness
    );

    // DFID with fail_on_skip must reject specs with temporal properties.
    let dfid_err = check_typescript_source(
        Path::new("live-dfid.ts"),
        passing,
        CheckOptions {
            search: SearchMode::Dfid { max_depth: 3 },
            lower: LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
        },
    )
    .err()
    .expect("DFID + fail_on_skip should reject temporal properties");
    assert!(matches!(dfid_err, EvalError::SkippedWithFailOnSkip { .. }));
}

#[test]
fn init_guard_with_many_local_variables_does_not_panic() {
    let source = r"
let x!: 0 | 1 | 2 | 3;

if (x >= 0) {
  const v0 = x;
  const v1 = v0 + 1;
  const v2 = v1 + 1;
  const v3 = v2 + 1;
  const v4 = v3 + 1;
  const v5 = v4 + 1;
  const v6 = v5 + 1;
  const v7 = v6 + 1;
  const v8 = v7 + 1;
  const v9 = v8 + 1;
  if (v9 > 11) {
    process.exit();
  }
}

export const noop = (): void => {
  if (x < 2) x += 1;
};

/** @invariant */
export const bounded = (): boolean => x <= 2;
";

    let report = check_typescript_source(
        Path::new("init-guard-locals.ts"),
        source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions {
                explicit_invariants: true,
                fail_on_skip: true,
                ..LowerOptions::default()
            },
        },
    )
    .expect("init guard with >8 locals should lower and check");
    assert!(report.outcome.is_ok());
    assert_eq!(report.outcome.stats().distinct_states, 3);
}

#[test]
fn loose_equality_and_non_integer_division_semantics() {
    let loose_eq_source = r#"
let ok = true;

export const checkLoose = (): void => {
  const n: null | undefined = null;
  const u: null | undefined = undefined;
  const zero = 0;
  const one = 1;
  const next =
    (n == u)
    && !(n != u)
    && !(n == zero)
    && (n != zero)
    && (true == one)
    && ("" == zero)
    && (Math.floor(5 / 2) === 2)
    && (Math.floor(-5 / 2) === -3)
    && (Math.trunc(-5 / 2) === -2)
    && (6 / 2 === 3);
  if (next === ok) return;
  ok = next;
};

/** @invariant */
export const alwaysOk = (): boolean => ok;
"#;

    let report = check_typescript_source(
        Path::new("loose-eq.ts"),
        loose_eq_source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions {
                explicit_invariants: true,
                fail_on_skip: true,
                ..LowerOptions::default()
            },
        },
    )
    .expect("loose equality and rounded division should lower cleanly");
    assert!(report.outcome.is_ok());

    let non_int_div = r"
let x = 0;
export const badDiv = (): void => {
  x = 5 / 2;
};
";
    let div_report = check_typescript_source(
        Path::new("non-int-div.ts"),
        non_int_div,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
        },
    )
    .expect("non-int-div lowers and reports runtime violation on 5 / 2");
    let CheckOutcome::InvariantViolation(violation) = &div_report.outcome else {
        panic!("expected non-integer division 5 / 2 to produce a runtime violation");
    };
    assert!(
        violation.invariant.contains("non-integer division"),
        "unexpected violation label: {}",
        violation.invariant
    );
}

#[test]
fn rejects_aliased_local_mutations() {
    let cases = [
        (
            "alias-prop.ts",
            r"
let stateObj = { x: 0 };
export const step = (): void => {
  const alias = stateObj;
  alias.x = 1;
};
",
        ),
        (
            "alias-index.ts",
            r"
let stateArr = [0, 1];
export const step = (): void => {
  const alias = stateArr;
  alias[0] = 2;
};
",
        ),
        (
            "alias-map.ts",
            r#"
const stateMap = new Map<string, number>();
export const step = (): void => {
  const m = stateMap;
  m.set("a", 1);
};
"#,
        ),
        (
            "reassigned-alias.ts",
            r"
let stateObj = { x: 0 };
export const step = (): void => {
  let tmp = { x: 0 };
  tmp = stateObj;
  tmp.x = 1;
};
",
        ),
    ];

    for (name, source) in cases {
        let err = check_typescript_source(
            Path::new(name),
            source,
            CheckOptions {
                search: SearchMode::Bfs { workers: 1 },
                lower: LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
            },
        )
        .err()
        .unwrap_or_else(|| panic!("{name} should reject aliased local mutation"));
        assert!(
            matches!(err, EvalError::SkippedWithFailOnSkip { .. }),
            "{name}: expected SkippedWithFailOnSkip, got {err}"
        );
    }

    // Freshly constructed locals remain writable.
    let fresh_ok = r#"
let total = 0;
export const step = (): void => {
  if (total >= 2) return;
  const obj = { x: 0 };
  obj.x = 1;
  const localMap = new Map<string, number>();
  localMap.set("a", obj.x);
  total += localMap.get("a") ?? 0;
};
"#;
    let report = check_typescript_source(
        Path::new("fresh-local-ok.ts"),
        fresh_ok,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
        },
    )
    .expect("mutations on freshly constructed locals should succeed");
    assert!(report.outcome.is_ok());
    assert_eq!(report.outcome.stats().distinct_states, 3);
}

#[test]
fn transitive_helper_wrote_state_classifies_export_as_action() {
    let source = r"
let x = 0;

function bumpInner(): void {
  if (x < 3) x += 1;
}

function bumpOuter(): void {
  bumpInner();
}

export function step(): boolean {
  bumpOuter();
  return x <= 3;
}

export function alwaysBounded(): boolean {
  return x <= 3;
}
";

    let report = check_typescript_source(
        Path::new("transitive-helper-write.ts"),
        source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions {
                explicit_invariants: false,
                fail_on_skip: true,
                ..LowerOptions::default()
            },
        },
    )
    .expect("transitive helper state mutation should lower cleanly");

    assert!(report.outcome.is_ok());
    assert!(
        report.model.module().actions.iter().any(|a| a.name == "step"),
        "export mutating state through nested helpers must be classified as an action"
    );
    assert!(
        !report.model.module().invariants.iter().any(|inv| inv.name == "step"),
        "export mutating state through nested helpers must not be classified as an invariant"
    );
    assert!(
        report.model.module().invariants.iter().any(|inv| inv.name == "alwaysBounded"),
        "pure boolean export must remain an implicit invariant"
    );
    assert_eq!(report.outcome.stats().distinct_states, 4);
}

#[test]
fn rejects_non_inline_callbacks_and_first_class_arrows() {
    let cases = [
        (
            "non-inline-filter.ts",
            r"
let items = [1, 2, 3];
const pred = (n: number): boolean => n > 1;
export const step = (): void => {
  items = items.filter(pred);
};
",
        ),
        (
            "non-inline-array-from.ts",
            r"
let items = [1, 2];
const mapper = (n: number): number => n + 1;
export const step = (): void => {
  items = Array.from(items, mapper);
};
",
        ),
        (
            "first-class-arrow.ts",
            r"
let x = 0;
export const step = (): void => {
  const f = (n: number): number => n + 1;
  if (f !== undefined) x = 1;
};
",
        ),
    ];

    for (name, source) in cases {
        let err = check_typescript_source(
            Path::new(name),
            source,
            CheckOptions {
                search: SearchMode::Bfs { workers: 1 },
                lower: LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
            },
        )
        .err()
        .unwrap_or_else(|| panic!("{name} should be rejected under failOnSkip"));
        assert!(
            matches!(err, EvalError::SkippedWithFailOnSkip { .. }),
            "{name}: expected SkippedWithFailOnSkip, got {err}"
        );
    }
}

#[test]
fn block_scoped_local_shadowing_preserves_outer_binding() {
    let source = r"
let result = 0;

function compute(): number {
  let x = 1;
  {
    let x = 2;
    if (x !== 2) return -1;
  }
  for (let x = 10; x < 11; x++) {
    if (x !== 10) return -2;
  }
  for (const x of [20]) {
    if (x !== 20) return -3;
  }
  return x;
}

export const step = (): void => {
  const next = compute();
  if (next === result) return;
  result = next;
};

/** @invariant */
export const outerPreserved = (): boolean => result === 0 || result === 1;
";

    let report = check_typescript_source(
        Path::new("block-scoping.ts"),
        source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions {
                explicit_invariants: true,
                fail_on_skip: true,
                ..LowerOptions::default()
            },
        },
    )
    .expect("block-scoped shadowing should lower and check cleanly");

    assert!(report.outcome.is_ok());
    assert_eq!(report.outcome.stats().distinct_states, 2);
}

#[test]
fn rejects_escaping_local_mutation() {
    let source = r#"
const state = new Map<string, Map<string, number>>();
export const step = (): void => {
  const m = new Map<string, number>();
  state.set("k", m);
  m.set("a", 1);
};
"#;

    let err = check_typescript_source(
        Path::new("escaping-local.ts"),
        source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
        },
    )
    .err()
    .expect("mutating a local after it escapes into state must be rejected");
    assert!(
        matches!(err, EvalError::SkippedWithFailOnSkip { .. }),
        "expected SkippedWithFailOnSkip, got {err}"
    );
}

#[test]
fn rejects_loop_back_edge_reassigned_local_mutation() {
    let source = r"
let stateArr = [0];
export const step = (): void => {
  let a = [1];
  for (let i = 0; i < 2; i++) {
    a.push(2);
    a = stateArr;
  }
};
";

    let err = check_typescript_source(
        Path::new("loop-back-edge-alias.ts"),
        source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
        },
    )
    .err()
    .expect("mutating a local reassigned to state on a loop back-edge must be rejected");
    assert!(
        matches!(err, EvalError::SkippedWithFailOnSkip { .. }),
        "expected SkippedWithFailOnSkip, got {err}"
    );
}

#[test]
fn rejects_shallow_fresh_deep_local_mutation() {
    let cases = [
        (
            "shallow-fresh-deep-prop.ts",
            r"
let stateArr = [{ x: 0 }];
export const step = (): void => {
  const xs = [...stateArr];
  xs[0].x = 1;
};
",
        ),
        (
            "shallow-fresh-deep-method.ts",
            r"
let stateArr = [[0]];
export const step = (): void => {
  const xs = [...stateArr];
  xs[0].push(1);
};
",
        ),
    ];

    for (name, source) in cases {
        let err = check_typescript_source(
            Path::new(name),
            source,
            CheckOptions {
                search: SearchMode::Bfs { workers: 1 },
                lower: LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
            },
        )
        .err()
        .unwrap_or_else(|| panic!("{name} should reject deep write on shallow-fresh local"));
        assert!(
            matches!(err, EvalError::SkippedWithFailOnSkip { .. }),
            "{name}: expected SkippedWithFailOnSkip, got {err}"
        );
    }
}

#[test]
fn rejects_chained_assign_aliased_local_mutation() {
    let source = r"
let s = new Set<number>();
export const step = (): void => {
  let b = new Set<number>();
  s = b = new Set<number>();
  b.add(1);
};
";

    let err = check_typescript_source(
        Path::new("chained-assign-alias.ts"),
        source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
        },
    )
    .err()
    .expect("chained assignment aliasing local must be rejected");
    assert!(
        matches!(err, EvalError::SkippedWithFailOnSkip { .. }),
        "expected SkippedWithFailOnSkip, got {err}"
    );
}

#[test]
fn skips_export_calling_failed_helper_transitively() {
    let source = r"
let x = 0;

function brokenHelper(): number {
  const f = (n: number): number => n + 1;
  return f !== undefined ? 1 : 0;
}

function middleHelper(): number {
  return brokenHelper();
}

export const step = (): void => {
  x = middleHelper();
};
";

    let err = check_typescript_source(
        Path::new("failed-helper-export.ts"),
        source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
        },
    )
    .err()
    .expect("export calling failed helper must fail under failOnSkip");
    assert!(
        matches!(err, EvalError::SkippedWithFailOnSkip { .. }),
        "expected SkippedWithFailOnSkip, got {err}"
    );

    let report = check_typescript_source(
        Path::new("failed-helper-export.ts"),
        source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { fail_on_skip: false, ..LowerOptions::default() },
        },
    )
    .expect("without failOnSkip, lowering succeeds with skipped export");
    assert!(
        report.model.module().actions.is_empty(),
        "export calling failed helper must not be registered as a checked action"
    );
    assert!(
        report
            .model
            .module()
            .skipped
            .iter()
            .any(|s| s.detail.contains("'step' calls unsupported helper 'brokenHelper'")),
        "expected skipped entry for export calling failed helper, got: {:?}",
        report.model.module().skipped
    );
}

struct TempTestDir {
    path: PathBuf,
}

impl TempTestDir {
    fn new(name: &str) -> Self {
        use std::sync::atomic::{AtomicU64, Ordering};
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let path =
            std::env::temp_dir().join(format!("tla-eval-{name}-{}-{id}", std::process::id()));
        drop(std::fs::remove_dir_all(&path));
        std::fs::create_dir_all(&path).expect("create temp test dir");
        Self { path }
    }

    fn write(&self, rel: &str, contents: &str) -> PathBuf {
        let full = self.path.join(rel);
        if let Some(parent) = full.parent() {
            std::fs::create_dir_all(parent).expect("create parent dirs");
        }
        std::fs::write(&full, contents).expect("write temp test file");
        full
    }
}

impl Drop for TempTestDir {
    fn drop(&mut self) {
        drop(std::fs::remove_dir_all(&self.path));
    }
}

#[test]
fn multifile_stateful_cache_verifies_exact_states_and_catches_bug() {
    let dir = TempTestDir::new("multifile-cache");
    dir.write(
        "cache.ts",
        r#"
export type CacheKey = "a" | "b" | "c";
export const LIMIT = 2;
const entries = new Map<string, number>();

export function setEntry(key: CacheKey, value: number): void {
  if (!entries.has(key) && entries.size >= LIMIT) {
    const oldest = entries.keys().next().value;
    if (oldest !== undefined) {
      entries.delete(oldest);
    }
  }
  entries.set(key, value);
}

export function getEntry(key: CacheKey): number | undefined {
  return entries.get(key);
}

export function size(): number {
  return entries.size;
}
"#,
    );
    let entry = dir.write(
        "harness.ts",
        r#"
import { LIMIT, getEntry, setEntry, size, type CacheKey } from "./cache.js";

export const put = (key: CacheKey, value: 1 | 2): void => {
  setEntry(key, value);
};

export const boundedSize = (): boolean => size() <= LIMIT;

export const consistentGet = (): boolean => {
  const val = getEntry("a");
  return val === undefined || val === 1 || val === 2;
};
"#,
    );

    let ok_report = check_typescript_file(
        &entry,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions {
                explicit_invariants: false,
                fail_on_skip: true,
                ..LowerOptions::default()
            },
        },
    )
    .expect("valid multi-file cache should lower and check cleanly");

    assert!(ok_report.outcome.is_ok(), "expected no invariant violation");
    assert_eq!(ok_report.model.module().actions.len(), 1);
    assert_eq!(ok_report.model.module().invariants.len(), 2);
    // 1 empty + 3*2 single-entry + 3*2*2*2 ordered two-entry maps = 1 + 6 + 24 = 31 distinct states.
    assert_eq!(ok_report.outcome.stats().distinct_states, 31);

    // Introduce an intentional bug in the imported module (forgets eviction).
    dir.write(
        "cache.ts",
        r#"
export type CacheKey = "a" | "b" | "c";
export const LIMIT = 2;
const entries = new Map<string, number>();

export function setEntry(key: CacheKey, value: number): void {
  entries.set(key, value);
}

export function getEntry(key: CacheKey): number | undefined {
  return entries.get(key);
}

export function size(): number {
  return entries.size;
}
"#,
    );

    let buggy_report = check_typescript_file(
        &entry,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions {
                explicit_invariants: false,
                fail_on_skip: true,
                ..LowerOptions::default()
            },
        },
    )
    .expect("buggy multi-file cache should lower cleanly");

    let CheckOutcome::InvariantViolation(violation) = &buggy_report.outcome else {
        panic!("expected invariant violation for buggy imported cache");
    };
    assert_eq!(violation.invariant, "boundedSize");
    assert_eq!(violation.steps.len(), 4);

    let trace = format_counterexample_trace(&buggy_report.model, violation);
    assert!(trace.contains("Error: Invariant boundedSize is violated."));
    assert!(trace.contains("cache.entries ="));
    assert!(trace.contains("put("));
}

#[test]
fn multifile_namespace_import_and_isolated_module_state() {
    let dir = TempTestDir::new("multifile-isolated-state");
    dir.write(
        "modA.ts",
        r"
let x = 0;
export function setA(next: number): void {
  x = next;
}
export function getA(): number {
  return x;
}
",
    );
    dir.write(
        "modB.ts",
        r"
let x = 0;
export function setB(next: number): void {
  x = next;
}
export function getB(): number {
  return x;
}
",
    );
    let entry = dir.write(
        "entry.ts",
        r"
import { getA as readA, setA as writeA } from './modA';
import * as modB from './modB';

let x = 0;

export const toggleA = (): void => {
  writeA(readA() === 0 ? 1 : 0);
};

export const toggleB = (): void => {
  modB.setB(modB.getB() === 0 ? 1 : 0);
};

export const toggleLocal = (): void => {
  x = x === 0 ? 1 : 0;
};

/** @invariant */
export const sumBounded = (): boolean => readA() + modB.getB() + x <= 3;
",
    );

    let report = check_typescript_file(
        &entry,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions {
                explicit_invariants: true,
                fail_on_skip: true,
                ..LowerOptions::default()
            },
        },
    )
    .expect("two imported modules + entry each declaring let x = 0 must not collide");

    assert!(report.outcome.is_ok());
    assert_eq!(report.model.module().state_vars.len(), 3);
    // 3 independent binary variables -> 2^3 = 8 distinct states.
    assert_eq!(report.outcome.stats().distinct_states, 8);
}

#[test]
fn multifile_unresolved_import_fails_closed_under_fail_on_skip() {
    let dir = TempTestDir::new("multifile-unresolved");
    let entry = dir.write(
        "entry.ts",
        r"
import { missingFn } from './does-not-exist';

let count = 0;
export const step = (): void => {
  count = missingFn();
};
",
    );

    let err = check_typescript_file(
        &entry,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
        },
    )
    .err()
    .expect("unresolved import must fail closed under failOnSkip");

    let EvalError::SkippedWithFailOnSkip { skipped, .. } = err else {
        panic!("expected SkippedWithFailOnSkip, got {err}");
    };
    assert!(
        skipped.iter().any(|item| item.feature == "unresolved import"),
        "expected unresolved import diagnostic, got: {skipped:?}"
    );
}

#[test]
fn multifile_import_cycle_rejected_with_eval_unsupported() {
    let dir = TempTestDir::new("multifile-cycle");
    let a_path = dir.write(
        "a.ts",
        r"
import { fromB } from './b';
export function fromA(): number {
  return fromB() + 1;
}
",
    );
    dir.write(
        "b.ts",
        r"
import { fromA } from './a';
export function fromB(): number {
  return fromA() + 1;
}
",
    );

    let err = check_typescript_file(
        &a_path,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { fail_on_skip: false, ..LowerOptions::default() },
        },
    )
    .err()
    .expect("import cycle must be rejected cleanly");

    let EvalError::Unsupported(diag) = err else {
        panic!("expected EvalError::Unsupported for import cycle, got {err}");
    };
    assert_eq!(diag.feature, "import cycle");
    assert!(
        diag.detail.contains("a.ts") && diag.detail.contains("b.ts"),
        "cycle detail should name participating modules: {}",
        diag.detail
    );
}

#[test]
fn multifile_transitive_failed_helper_fails_closed() {
    let dir = TempTestDir::new("multifile-transitive-fail");
    dir.write(
        "leaf.ts",
        r"
export function brokenLeaf(): number {
  const f = (n: number): number => n + 1;
  return f !== undefined ? 1 : 0;
}
",
    );
    dir.write(
        "mid.ts",
        r"
import { brokenLeaf } from './leaf';
export function callLeaf(): number {
  return brokenLeaf();
}
",
    );
    let entry = dir.write(
        "entry.ts",
        r"
import { callLeaf } from './mid';
let v = 0;
export const step = (): void => {
  v = callLeaf();
};
",
    );

    let err = check_typescript_file(
        &entry,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
        },
    )
    .err()
    .expect("transitive failed helper across modules must fail under failOnSkip");
    assert!(
        matches!(err, EvalError::SkippedWithFailOnSkip { .. }),
        "expected SkippedWithFailOnSkip, got {err}"
    );

    let report = check_typescript_file(
        &entry,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { fail_on_skip: false, ..LowerOptions::default() },
        },
    )
    .expect("fail_on_skip: false should return a report skipping the action");
    assert!(
        !report.model.module().actions.iter().any(|a| a.name == "step"),
        "step action calling a transitively broken helper must not be lowered"
    );
    assert!(
        report
            .model
            .module()
            .skipped
            .iter()
            .any(|item| item.feature == "unsupported helper call"
                && item.detail.contains("brokenLeaf")),
        "expected 'unsupported helper call' skipped entry naming brokenLeaf, got: {:?}",
        report.model.module().skipped
    );
}

#[test]
fn multifile_type_only_import_does_not_add_runtime_state_or_init_guards() {
    let dir = TempTestDir::new("multifile-type-only-ghost");
    dir.write(
        "types.ts",
        r"
export type Phase = 0 | 1;
export let ghost: 0 | 1 | 2;
if (ghost === 99) {
  throw new Error('impossible');
}
",
    );
    let entry = dir.write(
        "entry.ts",
        r"
import type { Phase } from './types';

let phase: Phase = 0;

export const toggle = (): void => {
  phase = phase === 0 ? 1 : 0;
};

/** @invariant */
export const validPhase = (): boolean => phase === 0 || phase === 1;
",
    );

    let report = check_typescript_file(
        &entry,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions {
                explicit_invariants: true,
                fail_on_skip: true,
                ..LowerOptions::default()
            },
        },
    )
    .expect("import type module must only contribute types, never runtime state or init guards");

    assert!(report.outcome.is_ok());
    assert_eq!(report.model.module().state_vars.len(), 1);
    assert_eq!(report.outcome.stats().distinct_states, 2);
}

#[test]
fn multifile_type_only_import_upgrades_when_later_value_imported() {
    let dir = TempTestDir::new("multifile-type-then-value");
    dir.write(
        "shared.ts",
        r"
export type Phase = 0 | 1;
let count = 0;
export function inc(): void {
  if (count < 2) {
    count += 1;
  }
}
export function read(): number {
  return count;
}
",
    );
    dir.write(
        "bridge.ts",
        r"
import { inc, read } from './shared';
export function bump(): void {
  inc();
}
export function current(): number {
  return read();
}
",
    );
    let entry = dir.write(
        "entry.ts",
        r"
import type { Phase } from './shared';
import { bump, current } from './bridge';

let phase: Phase = 0;

export const step = (): void => {
  phase = phase === 0 ? 1 : 0;
  bump();
};

/** @invariant */
export const bounded = (): boolean => (phase === 0 || phase === 1) && current() <= 2;
",
    );

    let report = check_typescript_file(
        &entry,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions {
                explicit_invariants: true,
                fail_on_skip: true,
                ..LowerOptions::default()
            },
        },
    )
    .expect("module first reached via import type must upgrade when later value-imported");

    assert!(report.outcome.is_ok());
    assert_eq!(report.model.module().state_vars.len(), 2);
    // (0,0) -> (1,1) -> (0,2) -> (1,2) -> (0,2) = 4 distinct states
    assert_eq!(report.outcome.stats().distinct_states, 4);
}

#[test]
fn multifile_tsconfig_paths_resolution() {
    let dir = TempTestDir::new("multifile-tsconfig-paths");
    dir.write(
        "tsconfig.json",
        r#"{
  "compilerOptions": {
    "baseUrl": ".",
    "paths": {
      "@lib/*": ["src/lib/*"]
    }
  }
}"#,
    );
    dir.write(
        "src/lib/counter.ts",
        r"
let n = 0;
export function inc(): void {
  if (n < 2) {
    n += 1;
  }
}
export function read(): number {
  return n;
}
",
    );
    let entry = dir.write(
        "src/entry.ts",
        r"
import { inc, read } from '@lib/counter';

export const step = (): void => {
  inc();
};

export const inRange = (): boolean => read() >= 0 && read() <= 2;
",
    );

    let report = check_typescript_file(
        &entry,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions {
                explicit_invariants: false,
                fail_on_skip: true,
                ..LowerOptions::default()
            },
        },
    )
    .expect("tsconfig paths import should resolve and check cleanly");

    assert!(report.outcome.is_ok());
    assert_eq!(report.outcome.stats().distinct_states, 3);
}

#[test]
fn engine_errors_are_not_caught_by_try_or_throws_tag() {
    let try_div_source = r"
let x = 0;
export const step = (): void => {
  try {
    const v = 5 / 2;
    x = v;
  } catch (e) {
    x = 1;
  }
};
";
    let report = check_typescript_source(
        Path::new("try-non-int-div.ts"),
        try_div_source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
        },
    )
    .expect("try-non-int-div lowers and reports engine error");
    let CheckOutcome::InvariantViolation(violation) = &report.outcome else {
        panic!("expected engine error violation even inside try/catch");
    };
    assert!(
        violation.invariant.contains("engine error")
            && violation.invariant.contains("non-integer division"),
        "unexpected violation label: {}",
        violation.invariant
    );

    let throws_unary_source = r#"
let x = 0;
/** @throws */
export const badUnary = (): void => {
  const s: unknown = "abc";
  x = -(s as number);
};
"#;
    let unary_report = check_typescript_source(
        Path::new("throws-non-numeric-unary.ts"),
        throws_unary_source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
        },
    )
    .expect("throws-non-numeric-unary lowers and reports engine error");
    let CheckOutcome::InvariantViolation(unary_violation) = &unary_report.outcome else {
        panic!("expected engine error violation even with @throws");
    };
    assert!(
        unary_violation.invariant.contains("engine error"),
        "unexpected violation label: {}",
        unary_violation.invariant
    );
}

#[test]
fn non_iterable_and_bad_map_entries_throw_catchable_type_error() {
    let source = r#"
let caughtForOf = false;
let caughtBadMap = false;
let emptyCollectionsOk = false;

export const step = (): void => {
  if (caughtForOf && caughtBadMap && emptyCollectionsOk) return;
  try {
    const n: unknown = 42;
    for (const item of n as number[]) {
      if (item === 0) return;
    }
  } catch (err) {
    if (typeof err === "string" && err.includes("TypeError")) {
      caughtForOf = true;
    }
  }
  try {
    const badEntries: unknown = [42];
    const m = new Map(badEntries as [number, number][]);
    if (m.size > 0) return;
  } catch (err) {
    if (typeof err === "string" && err.includes("TypeError")) {
      caughtBadMap = true;
    }
  }
  const mEmpty = new Map(undefined);
  const sEmpty = new Set(null);
  emptyCollectionsOk = mEmpty.size === 0 && sEmpty.size === 0;
};

/** @invariant */
export const allCaughtOrInit = (): boolean =>
  (!caughtForOf && !caughtBadMap && !emptyCollectionsOk)
  || (caughtForOf && caughtBadMap && emptyCollectionsOk);
"#;

    let report = check_typescript_source(
        Path::new("non-iterable-type-error.ts"),
        source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions {
                explicit_invariants: true,
                fail_on_skip: true,
                ..LowerOptions::default()
            },
        },
    )
    .expect("catchable TypeError on non-iterables should lower and check");
    assert!(report.outcome.is_ok());
    assert_eq!(report.outcome.stats().distinct_states, 2);
}

#[test]
fn mutating_method_evaluates_args_before_reading_receiver() {
    let source = r"
let arr: number[] = [];

function mutateArr(): number {
  arr.push(1);
  return 2;
}

export const step = (): void => {
  if (arr.length > 0) return;
  arr.push(mutateArr());
};

/** @invariant */
export const preservesBothMutations = (): boolean =>
  arr.length === 0 || (arr.length === 2 && arr[0] === 1 && arr[1] === 2);
";

    let report = check_typescript_source(
        Path::new("mutating-method-eval-order.ts"),
        source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions {
                explicit_invariants: true,
                fail_on_skip: true,
                ..LowerOptions::default()
            },
        },
    )
    .expect("mutating method evaluation order test should lower and check");
    assert!(report.outcome.is_ok());
    assert_eq!(report.outcome.stats().distinct_states, 2);
}

#[test]
fn assign_update_single_eval_bitwise_int32_object_keys_and_tuple_iter_next() {
    let source = r#"
let ok = true;

export const step = (): void => {
  const a = [10, 20];
  let i = 0;
  const prev = a[i++]++;
  const updateOk = prev === 10 && i === 1 && a[0] === 11 && a[1] === 20;

  let x = 2;
  x += (x = 10) - 9;
  const compoundOk = x === 3;

  const bitwiseOk =
    (~0 === -1)
    && ((1 << 31) === -2147483648)
    && (((1 << 31) >> 1) === -1073741824)
    && ((4294967296 | 0) === 0);

  const valsNext = [10, 20].values().next();
  const keysNext = [10, 20].keys().next();
  const emptyNext = ([] as number[]).values().next();
  const iterOk =
    !valsNext.done
    && valsNext.value === 10
    && !keysNext.done
    && keysNext.value === 0
    && emptyNext.done;

  const singleKeys = Object.keys({ only: 1 });
  const emptyKeys = Object.keys({});
  const objectKeysOk =
    singleKeys.length === 1
    && singleKeys[0] === "only"
    && emptyKeys.length === 0;

  const next = updateOk && compoundOk && bitwiseOk && iterOk && objectKeysOk;
  if (next === ok) return;
  ok = next;
};

/** @invariant */
export const alwaysOk = (): boolean => ok;
"#;

    let report = check_typescript_source(
        Path::new("bosun-r5-semantics.ts"),
        source,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions {
                explicit_invariants: true,
                fail_on_skip: true,
                ..LowerOptions::default()
            },
        },
    )
    .expect("bosun-r5 semantics spec should lower cleanly");
    assert!(report.outcome.is_ok());

    let multi_keys = r"
let x = 0;
export const step = (): void => {
  const keys = Object.keys({ b: 1, a: 2 });
  x = keys.length;
};
";
    let multi_report = check_typescript_source(
        Path::new("multi-object-keys.ts"),
        multi_keys,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions { fail_on_skip: true, ..LowerOptions::default() },
        },
    )
    .expect("multi-field Object.keys lowers and reports runtime violation");
    let CheckOutcome::InvariantViolation(violation) = &multi_report.outcome else {
        panic!("expected multi-field Object.keys to produce a runtime violation");
    };
    assert!(
        violation.invariant.contains("Object.keys on multi-field object"),
        "unexpected violation label: {}",
        violation.invariant
    );
}

#[test]
fn multifile_upgraded_type_only_module_sorts_after_its_value_dependencies() {
    let dir = TempTestDir::new("multifile-upgrade-post-order");
    dir.write(
        "b.ts",
        r"
let calls = 0;
export function helper(): number {
  if (calls < 2) {
    calls += 1;
  }
  return calls;
}
",
    );
    dir.write(
        "a.ts",
        r#"
import { helper } from "./b";
export type T = 0 | 1 | 2;
export function fromA(): number {
  return helper();
}
"#,
    );
    let entry = dir.write(
        "entry.ts",
        r#"
import type { T } from "./a";
import { fromA } from "./a";

let current: T = 0;

export const step = (): void => {
  const next = fromA();
  if (next === 1 || next === 2) {
    current = next;
  }
};

/** @invariant */
export const valid = (): boolean => current === 0 || current === 1 || current === 2;
"#,
    );

    let report = check_typescript_file(
        &entry,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions {
                explicit_invariants: true,
                fail_on_skip: true,
                ..LowerOptions::default()
            },
        },
    )
    .expect("upgraded module's value dependencies must be lowered before it");

    assert!(report.outcome.is_ok());
    assert_eq!(report.model.module().state_vars.len(), 2);
    // (calls=0, current=0) -> (1, 1) -> (2, 2) = 3 distinct states.
    assert_eq!(report.outcome.stats().distinct_states, 3);
}

#[test]
fn multifile_type_only_cycle_lowers_without_skips() {
    let dir = TempTestDir::new("multifile-type-only-cycle");
    dir.write(
        "b.ts",
        r#"
import type { Mode } from "./a";
export type { Mode as ReexportedMode } from "./a";

let active: Mode;

export function applyMode(next: Mode): void {
  active = next;
}

export function getMode(): Mode {
  return active;
}
"#,
    );
    let a_path = dir.write(
        "a.ts",
        r#"
import { applyMode, getMode, type ReexportedMode } from "./b";

export type Mode = "fast" | "slow";

let steps = 0;

export const switchMode = (next: ReexportedMode): void => {
  if (steps < 1) {
    applyMode(next);
    steps += 1;
  }
};

/** @invariant */
export const validMode = (): boolean =>
  (getMode() === "fast" || getMode() === "slow") && steps <= 1;
"#,
    );

    let report = check_typescript_file(
        &a_path,
        CheckOptions {
            search: SearchMode::Bfs { workers: 1 },
            lower: LowerOptions {
                explicit_invariants: true,
                fail_on_skip: true,
                ..LowerOptions::default()
            },
        },
    )
    .expect("valid type-only cycle must lower and check with fail_on_skip: true");

    assert!(report.outcome.is_ok());
    assert_eq!(report.model.module().skipped.len(), 0);
    assert_eq!(report.model.module().state_vars.len(), 2);
    // Initial states: ("fast", 0), ("slow", 0); after switchMode: ("fast", 1), ("slow", 1).
    assert_eq!(report.outcome.stats().distinct_states, 4);
}
