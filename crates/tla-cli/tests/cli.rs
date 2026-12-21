use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

static DIR_COUNTER: AtomicUsize = AtomicUsize::new(0);

struct TestDir {
    path: PathBuf,
}

impl TestDir {
    fn new(label: &str) -> Self {
        let id = DIR_COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../target/tla-cli-test-tmp")
            .join(format!("{label}-{pid}-{id}"));
        fs::create_dir_all(&path).expect("create test directory");
        Self { path }
    }

    fn write(&self, name: &str, contents: &str) -> PathBuf {
        let file_path = self.path.join(name);
        fs::write(&file_path, contents).expect("write fixture file");
        file_path
    }
}

impl Drop for TestDir {
    fn drop(&mut self) {
        drop(fs::remove_dir_all(&self.path));
    }
}

fn run_cli(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_tla-rs")).args(args).output().expect("execute tla-rs binary")
}

fn path_arg(path: &Path) -> &str {
    path.to_str().expect("utf-8 fixture path")
}

#[test]
fn ts_lowered_passing_and_violation() {
    let dir = TestDir::new("ts-lowered");

    let passing = dir.write(
        "counter_ok.ts",
        r"
let count = 0;

export function increment() {
    if (count < 3) {
        count += 1;
    }
}

export function reset() {
    count = 0;
}

export function bounded() {
    return count >= 0 && count <= 3;
}
",
    );

    let out = run_cli(&[path_arg(&passing)]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "expected pass, stderr: {stderr}");
    assert!(stdout.contains("No error has been found"), "stdout: {stdout}");
    assert!(!stdout.contains("(heap)"), "expected lowered tla-eval, stdout: {stdout}");

    let violating = dir.write(
        "counter_bad.ts",
        r"
let count = 0;

export function increment() {
    if (count < 5) {
        count += 1;
    }
}

export function bounded() {
    return count <= 2;
}
",
    );

    let out_bad = run_cli(&[path_arg(&violating)]);
    let stderr_bad = String::from_utf8_lossy(&out_bad.stderr);
    assert!(!out_bad.status.success(), "expected invariant violation");
    assert!(stderr_bad.contains("Invariant bounded is violated"), "stderr: {stderr_bad}");
    assert!(stderr_bad.contains("State 1:"), "expected trace, stderr: {stderr_bad}");
}

#[test]
fn ts_automatic_heap_fallback_class_closure_async() {
    let dir = TestDir::new("ts-heap-fallback");

    let spec = dir.write(
        "heap_spec.ts",
        r"
class BoxedCounter {
    value: number;
    constructor(initial: number) {
        this.value = initial;
    }
    bump(step: number) {
        if (this.value + step <= 3) {
            this.value += step;
        }
    }
}

const box = new BoxedCounter(0);
const makeStep = (delta: number) => () => box.bump(delta);
const stepOne = makeStep(1);

export async function tick() {
    await Promise.resolve();
    stepOne();
}

export function reset() {
    box.value = 0;
}

export function bounded() {
    return box.value >= 0 && box.value <= 3;
}
",
    );

    let out = run_cli(&[path_arg(&spec)]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "expected heap fallback pass, stderr: {stderr}");
    assert!(stdout.contains("(heap)"), "expected heap fallback, stdout: {stdout}");
    assert!(stdout.contains("No error has been found"), "stdout: {stdout}");

    let out_fail_on_skip = run_cli(&["-failOnSkip", path_arg(&spec)]);
    let stdout_fos = String::from_utf8_lossy(&out_fail_on_skip.stdout);
    let stderr_fos = String::from_utf8_lossy(&out_fail_on_skip.stderr);
    assert!(
        out_fail_on_skip.status.success(),
        "-failOnSkip should succeed via heap fallback when heap lowers 100% with 0 skips, stderr: {stderr_fos}"
    );
    assert!(stdout_fos.contains("(heap)"), "stdout: {stdout_fos}");
    assert!(
        !stderr_fos.contains("Warning: skipped"),
        "expected 0 skipped warnings, stderr: {stderr_fos}"
    );

    let clock_spec = dir.write(
        "clock_spec.ts",
        r"
let lastTick = 0;

export function step() {
    if (Date.now() < 20) {
        advanceClock(10);
        lastTick = Date.now();
    }
}

export function monotonic() {
    return lastTick <= Date.now() && Date.now() <= 20;
}
",
    );

    let out_clock = run_cli(&["-symbolicClock", path_arg(&clock_spec)]);
    let stdout_clock = String::from_utf8_lossy(&out_clock.stdout);
    let stderr_clock = String::from_utf8_lossy(&out_clock.stderr);
    assert!(out_clock.status.success(), "expected symbolicClock pass, stderr: {stderr_clock}");
    assert!(stdout_clock.contains("(heap)"), "stdout: {stdout_clock}");
}

#[test]
fn ts_temporal_skip_warns_and_fails_on_skip() {
    let dir = TestDir::new("ts-temporal-skip");

    let spec = dir.write(
        "temporal_spec.ts",
        r"
let count = 0;

/** @fair */
export function inc() {
    if (count < 2) {
        count += 1;
    }
}

/** @always */
export function alwaysBounded() {
    return count <= 2;
}

/** @eventually */
export function reachesTwo() {
    return count === 2;
}
",
    );

    let out_pass = run_cli(&["-failOnSkip", path_arg(&spec)]);
    let stdout_pass = String::from_utf8_lossy(&out_pass.stdout);
    let stderr_pass = String::from_utf8_lossy(&out_pass.stderr);
    assert!(
        out_pass.status.success(),
        "expected @always + @eventually to pass with -failOnSkip, stderr: {stderr_pass}"
    );
    assert!(
        stdout_pass.contains("liveness verified"),
        "expected liveness verified in stdout: {stdout_pass}"
    );

    let out_heap_pass = run_cli(&["-heap", "-failOnSkip", path_arg(&spec)]);
    let stdout_heap = String::from_utf8_lossy(&out_heap_pass.stdout);
    let stderr_heap = String::from_utf8_lossy(&out_heap_pass.stderr);
    assert!(
        out_heap_pass.status.success(),
        "expected -heap @always + @eventually to pass with -failOnSkip, stderr: {stderr_heap}"
    );
    assert!(
        stdout_heap.contains("liveness verified"),
        "expected liveness verified in heap stdout: {stdout_heap}"
    );

    // Unsupported temporal property (@leadsTo with missing target) still fails closed on -failOnSkip.
    let bad_spec = dir.write(
        "bad_temporal.ts",
        r"
let count = 0;
export function inc() { if (count < 2) count += 1; }
/** @leadsTo */
export function brokenLeadsTo() { return count === 0; }
",
    );
    let out_fail = run_cli(&["-failOnSkip", path_arg(&bad_spec)]);
    assert!(
        !out_fail.status.success(),
        "expected -failOnSkip to exit non-zero for malformed @leadsTo"
    );
}

#[test]
fn liveness_end_to_end_tla_and_ts_pass_and_violation() {
    let dir = TestDir::new("liveness-e2e");

    // 1. DiningPhilosophers.tla with PROPERTY NoLivelock NoStarvation passes via tla-rs!
    let dp_tla = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root")
        .join(
            "packages/tla-ts/tests/fixtures/typescript/examples/dining-philosophers/DiningPhilosophers.tla",
        );
    let out_dp = run_cli(&[path_arg(&dp_tla)]);
    let stdout_dp = String::from_utf8_lossy(&out_dp.stdout);
    let stderr_dp = String::from_utf8_lossy(&out_dp.stderr);
    assert!(out_dp.status.success(), "DiningPhilosophers.tla should pass, stderr: {stderr_dp}");
    assert!(
        stdout_dp.contains("liveness verified"),
        "DiningPhilosophers.tla should verify liveness, stdout: {stdout_dp}"
    );

    // 2. Violated .tla PROPERTY (missing WF_vars(Next)) exits non-zero with lasso trace!
    let unfair_tla = dir.write(
        "Unfair.tla",
        r"
---- MODULE Unfair ----
EXTENDS Naturals
VARIABLE x
vars == <<x>>
Init == x = 0
Next == IF x < 2 THEN x' = x + 1 ELSE x' = x
Spec == Init /\ [][Next]_vars
ReachesTwo == <>(x = 2)
====
",
    );
    dir.write("Unfair.cfg", "SPECIFICATION Spec\nPROPERTY ReachesTwo\n");
    let out_unfair = run_cli(&[path_arg(&unfair_tla)]);
    let stderr_unfair = String::from_utf8_lossy(&out_unfair.stderr);
    assert!(!out_unfair.status.success(), "unfair .tla spec must fail liveness");
    assert!(
        stderr_unfair.contains("Error: Temporal properties were violated.")
            && stderr_unfair.contains("Back to state"),
        "expected lasso counterexample on stderr: {stderr_unfair}"
    );

    // 3. -dfid and -simulate fail closed (non-zero exit) when liveness properties exist.
    let out_dfid = run_cli(&["-dfid", "5", path_arg(&unfair_tla)]);
    let stdout_dfid = String::from_utf8_lossy(&out_dfid.stdout);
    let stderr_dfid = String::from_utf8_lossy(&out_dfid.stderr);
    assert!(!out_dfid.status.success(), "expected -dfid on spec with liveness to exit non-zero");
    assert!(
        !stdout_dfid.contains("No error has been found"),
        "must not report success when liveness is unchecked: {stdout_dfid}"
    );
    assert!(
        stderr_dfid.contains("require BFS"),
        "expected -dfid liveness error on stderr: {stderr_dfid}"
    );

    let out_sim = run_cli(&["-simulate", "-num", "5", "-depth", "5", path_arg(&unfair_tla)]);
    let stderr_sim = String::from_utf8_lossy(&out_sim.stderr);
    assert!(!out_sim.status.success(), "expected -simulate on spec with liveness to exit non-zero");
    assert!(
        stderr_sim.contains("require BFS"),
        "expected -simulate liveness error on stderr: {stderr_sim}"
    );

    // 4. Violated .ts @eventually (no @fair -> stuttering lasso) exits non-zero on both eval and heap!
    let unfair_ts = dir.write(
        "unfair.ts",
        r"
let count = 0;
export function inc() { if (count < 2) count += 1; }
/** @eventually */
export function reachesTwo() { return count === 2; }
",
    );
    for args in [vec![path_arg(&unfair_ts)], vec!["-heap", path_arg(&unfair_ts)]] {
        let out = run_cli(&args);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "unfair .ts spec must fail liveness for {args:?}");
        assert!(
            stderr.contains("Error: Temporal properties were violated.")
                && stderr.contains("Back to state"),
            "expected lasso counterexample for {args:?}, stderr: {stderr}"
        );
    }
}

#[test]
fn tla_spec_passing_and_violation() {
    let dir = TestDir::new("tla-spec");

    let tla_ok = dir.write(
        "Counter.tla",
        r"
---- MODULE Counter ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == IF x < 3 THEN x' = x + 1 ELSE x' = 0
Inv == x \in 0..3
====
",
    );
    dir.write(
        "Counter.cfg",
        r"
INIT Init
NEXT Next
INVARIANT Inv
",
    );

    let out = run_cli(&[path_arg(&tla_ok)]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "expected .tla pass, stderr: {stderr}");
    assert!(stdout.contains("No error has been found"), "stdout: {stdout}");
    assert!(stdout.contains("4 distinct states"), "stdout: {stdout}");

    let alt_cfg = dir.write(
        "Custom.cfg",
        r"
INIT Init
NEXT Next
INVARIANT Inv
",
    );
    let out_dfid = run_cli(&["-dfid", "5", "-config", path_arg(&alt_cfg), path_arg(&tla_ok)]);
    assert!(
        out_dfid.status.success(),
        "expected .tla dfid pass, stderr: {}",
        String::from_utf8_lossy(&out_dfid.stderr)
    );

    let bad_cfg = dir.write(
        "Bad.cfg",
        r"
INIT Init
NEXT Next
INVARIANT BadInv
",
    );
    let tla_bad = dir.write(
        "BadCounter.tla",
        r"
---- MODULE BadCounter ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == IF x < 4 THEN x' = x + 1 ELSE x' = 0
BadInv == x <= 2
====
",
    );

    let out_bad = run_cli(&["-config", path_arg(&bad_cfg), path_arg(&tla_bad)]);
    let stderr_bad = String::from_utf8_lossy(&out_bad.stderr);
    assert!(!out_bad.status.success(), "expected .tla invariant violation");
    assert!(stderr_bad.contains("Invariant BadInv is violated"), "stderr: {stderr_bad}");
}

#[test]
fn simulate_mode_on_ts_and_tla() {
    let dir = TestDir::new("simulate");

    let ts_spec = dir.write(
        "sim_counter.ts",
        r"
let count = 0;

export function inc() {
    if (count < 4) {
        count += 1;
    }
}

export function dec() {
    if (count > 0) {
        count -= 1;
    }
}

export function bounded() {
    return count >= 0 && count <= 4;
}
",
    );

    let out_ts =
        run_cli(&["-simulate", "-seed", "42", "-num", "20", "-depth", "10", path_arg(&ts_spec)]);
    let stdout_ts = String::from_utf8_lossy(&out_ts.stdout);
    let stderr_ts = String::from_utf8_lossy(&out_ts.stderr);
    assert!(out_ts.status.success(), "expected ts simulate pass, stderr: {stderr_ts}");
    assert!(stdout_ts.contains("Simulation completed: 20 traces"), "stdout: {stdout_ts}");
    assert!(stdout_ts.contains("seed 42"), "stdout: {stdout_ts}");

    let tla_spec = dir.write(
        "SimCounter.tla",
        r"
---- MODULE SimCounter ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == (x < 4 /\ x' = x + 1) \/ (x > 0 /\ x' = x - 1)
Inv == x \in 0..4
====
",
    );
    dir.write(
        "SimCounter.cfg",
        r"
INIT Init
NEXT Next
INVARIANT Inv
",
    );

    let out_tla =
        run_cli(&["-simulate", "-seed", "42", "-num", "20", "-depth", "10", path_arg(&tla_spec)]);
    let stdout_tla = String::from_utf8_lossy(&out_tla.stdout);
    let stderr_tla = String::from_utf8_lossy(&out_tla.stderr);
    assert!(out_tla.status.success(), "expected tla simulate pass, stderr: {stderr_tla}");
    assert!(stdout_tla.contains("Simulation completed: 20 traces"), "stdout: {stdout_tla}");
}

#[test]
fn prove_mode_valid_counterexample_and_missing_backend() {
    let dir = TestDir::new("prove");

    let valid = dir.write(
        "valid.json",
        r#"{
  "name": "modus_ponens",
  "assumptions": [
    { "kind": "atom", "name": "P" },
    {
      "kind": "implies",
      "lhs": { "kind": "atom", "name": "P" },
      "rhs": { "kind": "atom", "name": "Q" }
    }
  ],
  "goal": { "kind": "atom", "name": "Q" }
}"#,
    );

    let out_valid = run_cli(&["-prove", path_arg(&valid)]);
    let stdout_valid = String::from_utf8_lossy(&out_valid.stdout);
    let stderr_valid = String::from_utf8_lossy(&out_valid.stderr);
    assert!(out_valid.status.success(), "expected valid obligation PROVED, stderr: {stderr_valid}");
    assert!(stdout_valid.contains("PROVED: modus_ponens"), "stdout: {stdout_valid}");

    let invalid = dir.write(
        "invalid.json",
        r#"{
  "name": "non_sequitur",
  "assumptions": [{ "kind": "atom", "name": "P" }],
  "goal": { "kind": "atom", "name": "Q" }
}"#,
    );

    let out_invalid = run_cli(&["-prove", path_arg(&invalid)]);
    let stderr_invalid = String::from_utf8_lossy(&out_invalid.stderr);
    assert!(!out_invalid.status.success(), "expected counterexample exit 1");
    assert!(stderr_invalid.contains("COUNTEREXAMPLE: non_sequitur"), "stderr: {stderr_invalid}");

    let out_missing = run_cli(&["-prove", "-backends", "isabelle", path_arg(&valid)]);
    let stderr_missing = String::from_utf8_lossy(&out_missing.stderr);
    assert!(!out_missing.status.success(), "expected missing backend exit 1");
    assert!(stderr_missing.contains("tla-ts has no isabelle backend"), "stderr: {stderr_missing}");
}

#[test]
fn prove_mode_tla_theorems_valid_invalid_and_empty() {
    let dir = TestDir::new("prove-tla");

    let valid_tla = dir.write(
        "ValidTheorems.tla",
        r"
---- MODULE ValidTheorems ----
CONSTANTS x, y, S, f
ASSUME A1 == x <= y
ASSUME A2 == y <= x
ASSUME A3 == x \in S
THEOREM Congruence == f(x) = f(y)
THEOREM SetMem == y \in S
THEOREM ConstArith == f(1 + 1) = f(2)
THEOREM QuantBound == \A z \in S : z >= 1 => z >= 0
====
",
    );

    let out_valid = run_cli(&["-prove", path_arg(&valid_tla)]);
    let stdout_valid = String::from_utf8_lossy(&out_valid.stdout);
    let stderr_valid = String::from_utf8_lossy(&out_valid.stderr);
    assert!(
        out_valid.status.success(),
        "expected valid .tla theorems PROVED, stderr: {stderr_valid}"
    );
    assert!(stdout_valid.contains("PROVED: Congruence"), "stdout: {stdout_valid}");
    assert!(stdout_valid.contains("PROVED: SetMem"), "stdout: {stdout_valid}");
    assert!(stdout_valid.contains("PROVED: ConstArith"), "stdout: {stdout_valid}");
    assert!(stdout_valid.contains("PROVED: QuantBound"), "stdout: {stdout_valid}");

    let invalid_tla = dir.write(
        "InvalidTheorem.tla",
        r"
---- MODULE InvalidTheorem ----
CONSTANTS x, y, f
ASSUME x <= y
THEOREM BadCong == f(x) = f(y)
====
",
    );

    let out_invalid = run_cli(&["-prove", path_arg(&invalid_tla)]);
    let stderr_invalid = String::from_utf8_lossy(&out_invalid.stderr);
    assert!(!out_invalid.status.success(), "expected invalid .tla theorem exit non-zero");
    assert!(
        stderr_invalid.contains("COUNTEREXAMPLE: BadCong")
            || stderr_invalid.contains("UNKNOWN: BadCong"),
        "stderr: {stderr_invalid}"
    );

    let no_theorems_tla = dir.write(
        "NoTheorems.tla",
        r"
---- MODULE NoTheorems ----
CONSTANTS x
ASSUME x >= 0
====
",
    );

    let out_empty = run_cli(&["-prove", path_arg(&no_theorems_tla)]);
    let stderr_empty = String::from_utf8_lossy(&out_empty.stderr);
    assert!(!out_empty.status.success(), "expected .tla file with no THEOREMs to fail closed");
    assert!(stderr_empty.contains("no THEOREM declarations found"), "stderr: {stderr_empty}");

    let bound_bool_tla = dir.write(
        "BoundBoolNonTheorem.tla",
        r"
---- MODULE BoundBoolNonTheorem ----
CONSTANTS S, U
THEOREM T == (\E z \in S : z) => (\A z \in U : z)
====
",
    );

    let out_bound_bool = run_cli(&["-prove", path_arg(&bound_bool_tla)]);
    let stdout_bound_bool = String::from_utf8_lossy(&out_bound_bool.stdout);
    let stderr_bound_bool = String::from_utf8_lossy(&out_bound_bool.stderr);
    assert!(
        !out_bound_bool.status.success(),
        "bound boolean quantifier non-theorem must not be PROVED, stdout: {stdout_bound_bool}, stderr: {stderr_bound_bool}"
    );
    assert!(!stdout_bound_bool.contains("PROVED: T"), "stdout: {stdout_bound_bool}");
}
