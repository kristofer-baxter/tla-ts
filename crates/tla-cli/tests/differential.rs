use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

use tla_core::{BfsOptions, CheckOutcome, check_bfs};
use tla_eval::{
    CheckOptions as EvalCheckOptions, LowerOptions as EvalLowerOptions,
    SearchMode as EvalSearchMode, check_typescript_file as check_ts_eval,
};
use tla_heap::{
    CheckOptions as HeapCheckOptions, LowerOptions as HeapLowerOptions,
    SearchMode as HeapSearchMode, check_typescript_file as check_ts_heap,
};
use tla_syntax::{TlaSpecModel, TlaSyntaxError};

static DIR_COUNTER: AtomicUsize = AtomicUsize::new(0);

struct TestDir {
    path: PathBuf,
}

impl TestDir {
    fn new(label: &str) -> Self {
        let id = DIR_COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = repo_root().join("target/tla-cli-diff-tmp").join(format!("{label}-{pid}-{id}"));
        fs::create_dir_all(&path).expect("create differential test directory");
        Self { path }
    }

    fn write(&self, name: &str, contents: &str) -> PathBuf {
        let file_path = self.path.join(name);
        fs::write(&file_path, contents).expect("write differential fixture");
        file_path
    }
}

impl Drop for TestDir {
    fn drop(&mut self) {
        drop(fs::remove_dir_all(&self.path));
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("crates/tla-cli sits two levels below repo root")
        .to_path_buf()
}

fn run_cli(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_tla-rs")).args(args).output().expect("execute tla-rs binary")
}

fn path_arg(path: &Path) -> &str {
    path.to_str().expect("utf-8 path")
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum OutcomeKind {
    Ok,
    Violation(&'static str),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct OutcomeSummary {
    kind: OutcomeKind,
    distinct_states: u64,
    generated_states: u64,
    max_depth: usize,
}

fn summarize<S>(outcome: &CheckOutcome<S>) -> OutcomeSummary {
    match outcome {
        CheckOutcome::Ok(stats) => OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: stats.distinct_states,
            generated_states: stats.generated_states,
            max_depth: stats.max_depth,
        },
        CheckOutcome::InvariantViolation(violation) => OutcomeSummary {
            kind: OutcomeKind::Violation(violation.invariant),
            distinct_states: violation.stats.distinct_states,
            generated_states: violation.stats.generated_states,
            max_depth: violation.stats.max_depth,
        },
    }
}

#[derive(Debug, Clone, Copy, Default)]
struct EvalHeapOptions {
    explicit_invariants: bool,
    fail_on_skip: bool,
    dfid_depth: Option<usize>,
}

fn assert_eval_heap_parity(label: &str, path: &Path, options: EvalHeapOptions) -> OutcomeSummary {
    let eval_opts = EvalCheckOptions {
        search: match options.dfid_depth {
            Some(max_depth) => EvalSearchMode::Dfid { max_depth },
            None => EvalSearchMode::Bfs { workers: 1 },
        },
        lower: EvalLowerOptions {
            explicit_invariants: options.explicit_invariants,
            fail_on_skip: options.fail_on_skip,
            ..EvalLowerOptions::default()
        },
    };
    let heap_opts = HeapCheckOptions {
        search: match options.dfid_depth {
            Some(max_depth) => HeapSearchMode::Dfid { max_depth },
            None => HeapSearchMode::Bfs { workers: 1 },
        },
        lower: HeapLowerOptions {
            explicit_invariants: options.explicit_invariants,
            fail_on_skip: options.fail_on_skip,
            ..HeapLowerOptions::default()
        },
    };

    let eval_report = check_ts_eval(path, eval_opts)
        .unwrap_or_else(|err| panic!("[{label}] tla-eval failed: {err}"));
    let heap_report = check_ts_heap(path, heap_opts)
        .unwrap_or_else(|err| panic!("[{label}] tla-heap failed: {err}"));

    let eval_summary = summarize(&eval_report.outcome);
    let heap_summary = summarize(&heap_report.outcome);

    assert_eq!(
        eval_summary, heap_summary,
        "[{label}] tla-eval vs tla-heap mismatch:\n  eval: {eval_summary:?}\n  heap: {heap_summary:?}"
    );
    eval_summary
}

struct TsFixtureCase {
    rel_path: &'static str,
    expected: OutcomeSummary,
}

const TS_REAL_FIXTURES: &[TsFixtureCase] = &[
    TsFixtureCase {
        rel_path: "packages/tla-ts/tests/fixtures/typescript/examples/channel/channel.ts",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 8,
            generated_states: 16,
            max_depth: 2,
        },
    },
    TsFixtureCase {
        rel_path: "packages/tla-ts/tests/fixtures/typescript/examples/hour-clock/hour-clock.ts",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 12,
            generated_states: 24,
            max_depth: 1,
        },
    },
    TsFixtureCase {
        rel_path: "packages/tla-ts/tests/fixtures/typescript/examples/hour-clock2/hour-clock2.ts",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 12,
            generated_states: 24,
            max_depth: 1,
        },
    },
    TsFixtureCase {
        rel_path: "packages/tla-ts/tests/fixtures/typescript/examples/majority/majority.ts",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 2733,
            generated_states: 3459,
            max_depth: 6,
        },
    },
    TsFixtureCase {
        rel_path: "packages/tla-ts/tests/fixtures/typescript/examples/token-ring/token-ring.ts",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 3125,
            generated_states: 13_750,
            max_depth: 1,
        },
    },
    TsFixtureCase {
        rel_path: "packages/website/src/examples/effect-semaphore.ts",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 8,
            generated_states: 21,
            max_depth: 3,
        },
    },
    TsFixtureCase {
        rel_path: "packages/website/src/examples/likes.ts",
        expected: OutcomeSummary {
            kind: OutcomeKind::Violation("neverNegative"),
            distinct_states: 3,
            generated_states: 3,
            max_depth: 2,
        },
    },
    TsFixtureCase {
        rel_path: "packages/website/src/examples/typescript-queue.ts",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 42,
            generated_states: 77,
            max_depth: 8,
        },
    },
    TsFixtureCase {
        rel_path: "packages/tla-ts/tests/fixtures/typescript/cli/passing/counter.ts",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 4,
            generated_states: 5,
            max_depth: 4,
        },
    },
];

#[test]
fn ts_eval_vs_heap_real_examples_parity() {
    let root = repo_root();
    for case in TS_REAL_FIXTURES {
        let full_path = root.join(case.rel_path);
        let summary =
            assert_eval_heap_parity(case.rel_path, &full_path, EvalHeapOptions::default());
        assert_eq!(
            summary, case.expected,
            "[{}] unexpected stats compared to pinned expectation",
            case.rel_path
        );
    }
}

struct SyntheticTsCase {
    name: &'static str,
    source: &'static str,
    explicit_invariants: bool,
    expected_kind: OutcomeKind,
}

const TS_SYNTHETIC_CASES: &[SyntheticTsCase] = &[
    SyntheticTsCase {
        name: "map_insertion_order",
        source: r#"
const table = new Map<string, number>();

export function putA() {
    if (!table.has("a")) {
        table.set("a", 1);
    }
}

export function putB() {
    if (!table.has("b")) {
        table.set("b", 2);
    }
}

export function deleteA() {
    if (table.has("a")) {
        table.delete("a");
    }
}

export function reinsertA() {
    if (table.get("a") === 1 && table.has("b")) {
        table.delete("a");
        table.set("a", 3);
    }
}

export function mapBounded() {
    return table.size >= 0 && table.size <= 2;
}
"#,
        explicit_invariants: false,
        expected_kind: OutcomeKind::Ok,
    },
    SyntheticTsCase {
        name: "set_insertion_order",
        source: r#"
const items = new Set<string>();
let moved = false;

export function addX() {
    if (!items.has("x")) {
        items.add("x");
    }
}

export function addY() {
    if (!items.has("y")) {
        items.add("y");
    }
}

export function removeX() {
    if (items.has("x")) {
        items.delete("x");
        moved = false;
    }
}

export function moveXToEnd() {
    if (!moved && items.has("x") && items.has("y")) {
        items.delete("x");
        items.add("x");
        moved = true;
    }
}

export function setBounded() {
    return items.size <= 2;
}
"#,
        explicit_invariants: false,
        expected_kind: OutcomeKind::Ok,
    },
    SyntheticTsCase {
        name: "arrays_push_pop_shift",
        source: r"
let queue: number[] = [];

export function enqueueOne() {
    if (queue.length < 3) {
        queue.push(1);
    }
}

export function enqueueTwo() {
    if (queue.length < 3) {
        queue.push(2);
    }
}

export function dequeue() {
    if (queue.length > 0) {
        queue.shift();
    }
}

export function popBack() {
    if (queue.length > 0) {
        queue.pop();
    }
}

export function queueValid() {
    return queue.length <= 3 && queue.every((item) => item === 1 || item === 2);
}
",
        explicit_invariants: false,
        expected_kind: OutcomeKind::Ok,
    },
    SyntheticTsCase {
        name: "objects_and_records",
        source: r#"
let state = { mode: "idle", count: 0, nested: { ready: false } };

export function arm() {
    if (state.mode === "idle") {
        state = { mode: "armed", count: state.count + 1, nested: { ready: true } };
    }
}

export function disarm() {
    if (state.mode === "armed" && state.count < 3) {
        state = { mode: "idle", count: state.count, nested: { ready: false } };
    }
}

export function recordConsistent() {
    return (state.mode === "armed") === state.nested.ready && state.count <= 3;
}
"#,
        explicit_invariants: false,
        expected_kind: OutcomeKind::Ok,
    },
    SyntheticTsCase {
        name: "try_catch_control_flow",
        source: r#"
let attempts = 0;
let recovered = 0;

export function riskyStep() {
    if (attempts < 3) {
        attempts += 1;
        try {
            if (attempts === 2) {
                throw "transient";
            }
        } catch (_err) {
            recovered += 1;
        }
    }
}

export function recoveryBounded() {
    return attempts <= 3 && recovered <= 1 && (attempts >= 2 ? recovered === 1 : recovered === 0);
}
"#,
        explicit_invariants: false,
        expected_kind: OutcomeKind::Ok,
    },
    SyntheticTsCase {
        name: "throws_annotation",
        source: r#"
let level = 0;

/** @throws */
export function guardedRaise() {
    if (level >= 2) {
        throw "limit";
    }
    level += 1;
}

export function reset() {
    if (level > 0) {
        level = 0;
    }
}

export function levelBounded() {
    return level >= 0 && level <= 2;
}
"#,
        explicit_invariants: false,
        expected_kind: OutcomeKind::Ok,
    },
    SyntheticTsCase {
        name: "explicit_invariants_mode",
        source: r"
let counter = 0;

export function step() {
    if (counter < 3) {
        counter += 1;
    }
}

export function untaggedBoolAction() {
    if (counter === 3) {
        counter = 0;
        return false;
    }
    return true;
}

/** @invariant */
export function explicitlyChecked() {
    return counter >= 0 && counter <= 3;
}
",
        explicit_invariants: true,
        expected_kind: OutcomeKind::Ok,
    },
    SyntheticTsCase {
        name: "invariant_violation_exact_name",
        source: r"
let balance = 2;

export function withdraw() {
    if (balance >= 0) {
        balance -= 2;
    }
}

export function nonNegativeBalance() {
    return balance >= 0;
}
",
        explicit_invariants: false,
        expected_kind: OutcomeKind::Violation("nonNegativeBalance"),
    },
    SyntheticTsCase {
        name: "bitwise_to_int32",
        source: r"
let mask = 0;

export function setLow() {
    const next = (mask | 1) & 7;
    if (next !== mask) {
        mask = next;
    }
}

export function toggleMid() {
    const next = (mask ^ 2) & 7;
    if (next !== mask) {
        mask = next;
    }
}

export function shiftAndInvert() {
    const shifted = ((mask << 1) | ((mask >> 1) & 3)) & 7;
    const inverted = (~shifted) & 7;
    const next = (shifted ^ inverted) & 7;
    if (next !== mask) {
        mask = next;
    }
}

export function signedWrap() {
    const neg = (-8 >> 1) & 7;
    const signBit = ((1 << 31) >> 31) & 1;
    const next = (mask | neg | signBit) & 7;
    if (next !== mask) {
        mask = next;
    }
}

export function maskInRange() {
    return mask >= 0 && mask <= 7;
}
",
        explicit_invariants: false,
        expected_kind: OutcomeKind::Ok,
    },
    SyntheticTsCase {
        name: "loose_equality",
        source: r#"
let phase = 0;
let ok = true;

export function checkNullUndefined() {
    if (phase === 0) {
        const a: number | null = null;
        const b: number | undefined = undefined;
        ok = ok && (a == b) && !(a != b) && !(a == 0);
        phase = 1;
    }
}

export function checkBoolNumber() {
    if (phase === 1) {
        const zero = 0;
        const one = 1;
        ok = ok && (zero == false) && (one == true) && ("" == 0);
        phase = 2;
    }
}

export function looseEqHolds() {
    return ok && phase <= 2;
}
"#,
        explicit_invariants: false,
        expected_kind: OutcomeKind::Ok,
    },
];

#[test]
fn ts_eval_vs_heap_synthetic_edge_cases_parity() {
    let dir = TestDir::new("ts-synth");
    for case in TS_SYNTHETIC_CASES {
        let file_path = dir.write(&format!("{}.ts", case.name), case.source);
        let summary = assert_eval_heap_parity(
            case.name,
            &file_path,
            EvalHeapOptions {
                explicit_invariants: case.explicit_invariants,
                fail_on_skip: true,
                dfid_depth: None,
            },
        );
        assert_eq!(summary.kind, case.expected_kind, "[{}] unexpected outcome kind", case.name);
        assert!(
            summary.distinct_states > 0,
            "[{}] expected at least one distinct state",
            case.name
        );
    }
}

#[test]
fn ts_eval_vs_heap_dfid_vs_bfs_parity() {
    let dir = TestDir::new("ts-dfid");

    let safe_spec = dir.write(
        "dfid_safe.ts",
        r"
let x = 0;
let y = 0;

export function incX() {
    if (x < 3) {
        x += 1;
    }
}

export function incY() {
    if (y < 2) {
        y += 1;
    }
}

export function sumBounded() {
    return x + y <= 5;
}
",
    );

    let bfs_safe = assert_eval_heap_parity(
        "dfid_safe/bfs",
        &safe_spec,
        EvalHeapOptions { explicit_invariants: false, fail_on_skip: true, dfid_depth: None },
    );
    let dfid_safe = assert_eval_heap_parity(
        "dfid_safe/dfid",
        &safe_spec,
        EvalHeapOptions { explicit_invariants: false, fail_on_skip: true, dfid_depth: Some(10) },
    );
    assert_eq!(bfs_safe.kind, OutcomeKind::Ok);
    assert_eq!(dfid_safe.kind, OutcomeKind::Ok);
    assert_eq!(bfs_safe.distinct_states, 12);
    assert_eq!(dfid_safe.distinct_states, bfs_safe.distinct_states);

    let violating_spec = dir.write(
        "dfid_violation.ts",
        r"
let stepCount = 0;

export function advance() {
    if (stepCount < 5) {
        stepCount += 1;
    }
}

export function underLimit() {
    return stepCount <= 3;
}
",
    );

    let bfs_viol = assert_eval_heap_parity(
        "dfid_violation/bfs",
        &violating_spec,
        EvalHeapOptions { explicit_invariants: false, fail_on_skip: true, dfid_depth: None },
    );
    let dfid_viol = assert_eval_heap_parity(
        "dfid_violation/dfid",
        &violating_spec,
        EvalHeapOptions { explicit_invariants: false, fail_on_skip: true, dfid_depth: Some(10) },
    );
    assert_eq!(bfs_viol.kind, OutcomeKind::Violation("underLimit"));
    assert_eq!(dfid_viol.kind, OutcomeKind::Violation("underLimit"));
}

struct TlaFixtureCase {
    tla_rel: &'static str,
    cfg_rel: &'static str,
    expected: OutcomeSummary,
}

const TLA_CORPUS_CASES: &[TlaFixtureCase] = &[
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/counter/Counter.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/counter/Counter.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Violation("Deadlock reached"),
            distinct_states: 5,
            generated_states: 5,
            max_depth: 5,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/commit/Commit.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/commit/Commit.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 251,
            generated_states: 890,
            max_depth: 11,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/queue/Queue.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/queue/Queue.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 105,
            generated_states: 181,
            max_depth: 9,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/water-jugs/WaterJugs.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/water-jugs/WaterJugs.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Violation("GoalNotReached"),
            distinct_states: 14,
            generated_states: 73,
            max_depth: 7,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/action-graph/UnnamedActions.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/action-graph/UnnamedActions.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 6,
            generated_states: 19,
            max_depth: 3,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/behavior-file/Learning.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/behavior-file/Learning.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 6,
            generated_states: 8,
            max_depth: 5,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/cli-output/Coverage.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/cli-output/Coverage.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 4,
            generated_states: 8,
            max_depth: 3,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/cli-output/Success.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/cli-output/Success.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 6,
            generated_states: 10,
            max_depth: 3,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/codegen/EqualStoredNested.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/codegen/EqualStoredNested.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 1,
            generated_states: 2,
            max_depth: 1,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/codegen/EqualStoredRecord.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/codegen/EqualStoredRecord.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 1,
            generated_states: 2,
            max_depth: 1,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/codegen/EqualStoredSet.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/codegen/EqualStoredSet.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 1,
            generated_states: 2,
            max_depth: 1,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/runtime-invariants/InvParameterizedTest.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/runtime-invariants/InvParameterizedTest.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 16,
            generated_states: 97,
            max_depth: 8,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/state-graph/Doubled.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/state-graph/Doubled.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 4,
            generated_states: 5,
            max_depth: 3,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/statechart/CounterStop/spec/CounterStop.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/statechart/CounterStop/spec/CounterStop.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 3,
            generated_states: 4,
            max_depth: 3,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/statechart/LoginGuarded/spec/LoginGuarded.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/statechart/LoginGuarded/spec/LoginGuarded.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 8,
            generated_states: 17,
            max_depth: 7,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/statechart/MediaPlayerFixed/spec/MediaPlayerFixed.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/statechart/MediaPlayerFixed/spec/MediaPlayerFixed.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 11,
            generated_states: 64,
            max_depth: 5,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/strings/StringSets.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/strings/StringSets.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 31,
            generated_states: 76,
            max_depth: 5,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/strings/UnicodeStringFingerprint.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/strings/UnicodeStringFingerprint.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 2,
            generated_states: 4,
            max_depth: 1,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/tlc-174/Empty.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/tlc-174/Empty.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 0,
            generated_states: 0,
            max_depth: 0,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/tlc-174/Climb.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/tlc-174/Climb.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Violation("Low"),
            distinct_states: 4,
            generated_states: 5,
            max_depth: 3,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/trace-spec/Continue.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/trace-spec/Continue.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Violation("Inv"),
            distinct_states: 3,
            generated_states: 4,
            max_depth: 2,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/trace-spec/Records.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/trace-spec/Records.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Violation("Inv"),
            distinct_states: 2,
            generated_states: 3,
            max_depth: 3,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/trace-spec/Safety.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/trace-spec/Safety.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Violation("Inv"),
            distinct_states: 3,
            generated_states: 3,
            max_depth: 3,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/typescript/examples/asynch-interface/AsynchInterface.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/typescript/examples/asynch-interface/AsynchInterface.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 12,
            generated_states: 30,
            max_depth: 2,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/typescript/examples/hour-clock/HourClock.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/typescript/examples/hour-clock/HourClock.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 12,
            generated_states: 24,
            max_depth: 1,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/typed-tier/Arithmetic.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/typed-tier/Arithmetic.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 46,
            generated_states: 269,
            max_depth: 6,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/typed-tier/BoundedQueues.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/typed-tier/BoundedQueues.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 25,
            generated_states: 55,
            max_depth: 6,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/typed-tier/CaseArms.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/typed-tier/CaseArms.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 8,
            generated_states: 13,
            max_depth: 6,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/typed-tier/ConstantTables.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/typed-tier/ConstantTables.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 30,
            generated_states: 151,
            max_depth: 4,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/typed-tier/DomainFunctions.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/typed-tier/DomainFunctions.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 8,
            generated_states: 41,
            max_depth: 2,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/typed-tier/FilteredMembership.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/typed-tier/FilteredMembership.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 96,
            generated_states: 280,
            max_depth: 8,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/typed-tier/HeterogeneousTuples.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/typed-tier/HeterogeneousTuples.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 35,
            generated_states: 52,
            max_depth: 7,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/typed-tier/InfiniteSubsets.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/typed-tier/InfiniteSubsets.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 64,
            generated_states: 385,
            max_depth: 7,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/typed-tier/IntervalSequences.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/typed-tier/IntervalSequences.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 78,
            generated_states: 110,
            max_depth: 4,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/typed-tier/LetInit.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/typed-tier/LetInit.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 58,
            generated_states: 88,
            max_depth: 7,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/typed-tier/ScalarMemberships.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/typed-tier/ScalarMemberships.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 19,
            generated_states: 96,
            max_depth: 5,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/typed-tier/StringFields.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/typed-tier/StringFields.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 52,
            generated_states: 97,
            max_depth: 9,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/typed-tier/SubSeqPrefixes.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/typed-tier/SubSeqPrefixes.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 485,
            generated_states: 1149,
            max_depth: 9,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/typed-tier/SubsetBounds.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/typed-tier/SubsetBounds.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 128,
            generated_states: 881,
            max_depth: 4,
        },
    },
    TlaFixtureCase {
        tla_rel: "packages/tla-ts/tests/fixtures/typed-tier/UnionSets.tla",
        cfg_rel: "packages/tla-ts/tests/fixtures/typed-tier/UnionSets.cfg",
        expected: OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 432,
            generated_states: 1417,
            max_depth: 8,
        },
    },
];

#[test]
fn tla_corpus_packed_vs_general_and_pinned_parity() {
    let root = repo_root();
    let bfs_opts = BfsOptions { workers: 1, initial_capacity: 1024, record_trace: true };

    let mut packed_verified = 0usize;

    for case in TLA_CORPUS_CASES {
        let tla_src = fs::read_to_string(root.join(case.tla_rel))
            .unwrap_or_else(|err| panic!("read {}: {err}", case.tla_rel));
        let cfg_src = fs::read_to_string(root.join(case.cfg_rel))
            .unwrap_or_else(|err| panic!("read {}: {err}", case.cfg_rel));

        let mut model = TlaSpecModel::from_sources(&tla_src, &cfg_src)
            .unwrap_or_else(|err| panic!("compile {}: {err}", case.tla_rel));
        let primary = summarize(&check_bfs(&model, bfs_opts));

        assert_eq!(primary, case.expected, "[{}] pinned expectation mismatch", case.tla_rel);

        if model.is_packed() {
            packed_verified += 1;
            model.disable_packed();
            let general = summarize(&check_bfs(&model, bfs_opts));
            assert_eq!(
                primary, general,
                "[{}] packed vs general mismatch:\n  packed:  {primary:?}\n  general: {general:?}",
                case.tla_rel
            );
        }
    }

    assert!(
        packed_verified > 0,
        "expected at least one corpus fixture to exercise packed vs general differential parity"
    );
}

#[test]
fn tla_assume_differential_passing_and_failing() {
    let ok_tla = r"
---- MODULE AssumeOk ----
EXTENDS Naturals
CONSTANT N
ASSUME N \in Nat /\ N > 0
VARIABLE x
Init == x = 0
Next == x < N /\ x' = x + 1
Inv == x <= N
====
";
    let ok_cfg = "INIT Init\nNEXT Next\nCONSTANT N = 3\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let mut model = TlaSpecModel::from_sources(ok_tla, ok_cfg).expect("valid ASSUME compiles");
    let packed = summarize(&check_bfs(&model, BfsOptions::default()));
    assert_eq!(
        packed,
        OutcomeSummary {
            kind: OutcomeKind::Ok,
            distinct_states: 4,
            generated_states: 4,
            max_depth: 4,
        }
    );
    if model.is_packed() {
        model.disable_packed();
        let general = summarize(&check_bfs(&model, BfsOptions::default()));
        assert_eq!(packed, general);
    }

    let bad_cfg = "INIT Init\nNEXT Next\nCONSTANT N = 0\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let err = TlaSpecModel::from_sources(ok_tla, bad_cfg)
        .err()
        .expect("violated ASSUME must fail closed");
    assert!(
        matches!(err, TlaSyntaxError::Model { .. }),
        "expected Model error for violated ASSUME, got {err:?}"
    );
}

const UNSUPPORTED_FIXTURE_CASES: &[(&str, &str)] = &[
    (
        "packages/tla-ts/tests/fixtures/symmetry/Symmetry.tla",
        "packages/tla-ts/tests/fixtures/symmetry/Symmetry.cfg",
    ),
    (
        "packages/tla-ts/tests/fixtures/symmetry/SymmetricMessages.tla",
        "packages/tla-ts/tests/fixtures/symmetry/SymmetricMessages.cfg",
    ),
    (
        "packages/tla-ts/tests/fixtures/typed-tier/BoundOrder.tla",
        "packages/tla-ts/tests/fixtures/typed-tier/BoundOrder.cfg",
    ),
    (
        "packages/tla-ts/tests/fixtures/typed-tier/ProjectedViews.tla",
        "packages/tla-ts/tests/fixtures/typed-tier/ProjectedViews.cfg",
    ),
    (
        "packages/tla-ts/tests/fixtures/tlc-174/Aliased.tla",
        "packages/tla-ts/tests/fixtures/tlc-174/Aliased.cfg",
    ),
    (
        "packages/tla-ts/tests/fixtures/tlc-ext/PickAsk.tla",
        "packages/tla-ts/tests/fixtures/tlc-ext/PickAsk.cfg",
    ),
    (
        "packages/tla-ts/tests/fixtures/tlc-spec/Unnamed.tla",
        "packages/tla-ts/tests/fixtures/tlc-spec/Unnamed.cfg",
    ),
];

const UNSUPPORTED_INLINE_CASES: &[(&str, &str, &str)] = &[
    (
        "instance_with",
        r"
---- MODULE InstanceWith ----
VARIABLE x
INSTANCE Other WITH y <- x
Init == x = 0
Next == x' = x
====
",
        "INIT Init\nNEXT Next\n",
    ),
    (
        "local_instance",
        r"
---- MODULE LocalInstance ----
VARIABLE x
LOCAL INSTANCE Other
Init == x = 0
Next == x' = x
====
",
        "INIT Init\nNEXT Next\n",
    ),
    (
        "temporal_leads_to",
        r"
---- MODULE TemporalLeadsTo ----
VARIABLE x
Init == x = 0
Next == x' = x
Prop == (x = 0) ~> (x = 0)
====
",
        "INIT Init\nNEXT Next\nINVARIANT Prop\n",
    ),
];

#[test]
fn tla_fail_closed_unsupported_sweep() {
    let root = repo_root();

    for &(tla_rel, cfg_rel) in UNSUPPORTED_FIXTURE_CASES {
        let tla_path = root.join(tla_rel);
        let cfg_path = root.join(cfg_rel);
        let tla_src =
            fs::read_to_string(&tla_path).unwrap_or_else(|err| panic!("read {tla_rel}: {err}"));
        let cfg_src =
            fs::read_to_string(&cfg_path).unwrap_or_else(|err| panic!("read {cfg_rel}: {err}"));

        let err = TlaSpecModel::from_sources(&tla_src, &cfg_src)
            .err()
            .unwrap_or_else(|| panic!("[{tla_rel}] expected Unsupported error, got Ok"));
        assert!(
            matches!(err, TlaSyntaxError::Unsupported { .. }),
            "[{tla_rel}] expected TlaSyntaxError::Unsupported, got {err:?}"
        );

        let output = run_cli(&["-config", path_arg(&cfg_path), path_arg(&tla_path)]);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success(), "[{tla_rel}] expected non-zero CLI exit code");
        assert!(
            stderr.contains("unsupported TLA+ construct"),
            "[{tla_rel}] expected clean unsupported diagnostic on stderr, got: {stderr}"
        );
    }

    let dir = TestDir::new("tla-unsupported");
    for &(label, tla_src, cfg_src) in UNSUPPORTED_INLINE_CASES {
        let err = TlaSpecModel::from_sources(tla_src, cfg_src)
            .err()
            .unwrap_or_else(|| panic!("[{label}] expected Unsupported error, got Ok"));
        assert!(
            matches!(err, TlaSyntaxError::Unsupported { .. }),
            "[{label}] expected TlaSyntaxError::Unsupported, got {err:?}"
        );

        let tla_path = dir.write(&format!("{label}.tla"), tla_src);
        let cfg_path = dir.write(&format!("{label}.cfg"), cfg_src);
        let output = run_cli(&["-config", path_arg(&cfg_path), path_arg(&tla_path)]);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success(), "[{label}] expected non-zero CLI exit code");
        assert!(
            stderr.contains("unsupported TLA+ construct"),
            "[{label}] expected clean unsupported diagnostic on stderr, got: {stderr}"
        );
    }

    // Mutex.tla uses PROPERTY TurnStaysValid ([][turn' \in Processes]_vars) + WF_vars(Next),
    // which is now natively supported and passes safety + liveness.
    let mutex_tla = root.join("packages/tla-ts/tests/fixtures/mutex/Mutex.tla");
    let mutex_cfg = root.join("packages/tla-ts/tests/fixtures/mutex/Mutex.cfg");
    let mutex_out = run_cli(&["-config", path_arg(&mutex_cfg), path_arg(&mutex_tla)]);
    let mutex_stdout = String::from_utf8_lossy(&mutex_out.stdout);
    let mutex_stderr = String::from_utf8_lossy(&mutex_out.stderr);
    assert!(
        mutex_out.status.success(),
        "Mutex.tla with PROPERTY TurnStaysValid should pass, stderr: {mutex_stderr}"
    );
    assert!(
        mutex_stdout.contains("liveness verified"),
        "Mutex.tla should verify liveness, stdout: {mutex_stdout}"
    );
}
