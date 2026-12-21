mod prove;

use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

use clap::Parser;
use tla_core::{
    BfsOptions, CheckOutcome, DfidOptions, TransitionSystem, check_bfs, check_dfid,
    format_counterexample_trace,
};
use tla_eval::{
    DEFAULT_INT_MAX, DEFAULT_INT_MIN, DEFAULT_MAX_ARRAY_LENGTH, DomainOptions, EvalError,
    LowerOptions as EvalLowerOptions, SearchMode, TsModel,
    lower_typescript_file as lower_eval_file,
};
use tla_heap::{
    HeapModel, HeapModule, LowerOptions as HeapLowerOptions,
    lower_typescript_file as lower_heap_file,
};
use tla_liveness::{
    LivenessOptions, LivenessOutcome, SimulateConfig, SimulateOutcome, format_lasso_counterexample,
    format_simulation_outcome, simulate,
};
use tla_prover::DEFAULT_BACKENDS;
use tla_syntax::TlaSpecModel;

const DEFAULT_SIM_TRACES: usize = 100;
const DEFAULT_SIM_DEPTH: usize = 100;
const DEFAULT_SIM_SEED: u64 = 1;

#[derive(clap::Args, Debug)]
struct TsArgs {
    /// Fail with a non-zero exit code if any export or construct is skipped as unsupported.
    #[arg(long = "failOnSkip")]
    fail_on_skip: bool,

    /// Only treat exports annotated with @invariant as invariants.
    #[arg(long = "explicitInvariants")]
    explicit_invariants: bool,

    /// Force the reference-semantics JavaScript heap model checker (`tla-heap`).
    #[arg(long = "heap")]
    heap: bool,

    /// Integer domain range for `number` parameters in `min..max` format (default: -3..3).
    #[arg(long = "intRange", value_name = "min..max", allow_hyphen_values = true)]
    int_range: Option<String>,

    /// Maximum generated array length for array parameters (default: 3).
    #[arg(long = "maxArrayLength", value_name = "N", default_value_t = DEFAULT_MAX_ARRAY_LENGTH)]
    max_array_length: usize,
}

#[derive(clap::Args, Debug)]
struct SimulateArgs {
    /// Run random-trace simulation (`tla-liveness::simulate`) instead of exhaustive search.
    #[arg(long = "simulate")]
    simulate: bool,

    /// Number of random traces to execute in `-simulate` mode (default: 100).
    #[arg(long = "num", value_name = "TRACES", default_value_t = DEFAULT_SIM_TRACES)]
    num: usize,

    /// Maximum trace depth in `-simulate` mode (default: 100).
    #[arg(long = "depth", value_name = "DEPTH", default_value_t = DEFAULT_SIM_DEPTH)]
    depth: usize,

    /// Deterministic PRNG seed in `-simulate` mode (default: 1).
    #[arg(long = "seed", value_name = "SEED", default_value_t = DEFAULT_SIM_SEED)]
    seed: u64,

    /// Disable deadlock checking during simulation (matches TLC -deadlock).
    #[arg(long = "deadlock")]
    no_deadlock: bool,
}

#[derive(clap::Args, Debug)]
struct ProveArgs {
    /// Check proof obligation JSON files using `tla-prover`.
    #[arg(long = "prove")]
    prove: bool,

    /// Comma-separated prover backend order for `-prove` (default: tableau,smt,ptl).
    #[arg(long = "backends", value_name = "LIST")]
    backends: Option<String>,
}

#[derive(Parser, Debug)]
#[command(
    name = "tla-rs",
    about = "Unified 100%-Rust TLA+ & TypeScript model checker, simulator, and prover"
)]
struct Cli {
    /// Run depth-first iterative deepening up to depth N (matches TLC -dfid N).
    #[arg(long = "dfid", value_name = "N")]
    dfid: Option<usize>,

    /// Number of BFS worker threads (default: 1).
    #[arg(long = "workers", value_name = "N", default_value_t = 1)]
    workers: usize,

    /// Enable symbolic clock semantics (`Date.now()` / `advanceClock()`) via `tla-heap`.
    #[arg(long = "symbolicClock")]
    symbolic_clock: bool,

    /// Explicit `.cfg` file path for `.tla` specifications (defaults to `<stem>.cfg`).
    #[arg(long = "config", value_name = "FILE")]
    config: Option<PathBuf>,

    #[command(flatten)]
    ts: TsArgs,

    #[command(flatten)]
    simulate: SimulateArgs,

    #[command(flatten)]
    prove: ProveArgs,

    /// Specification files (`.ts`, `.tsx`, `.js`, `.tla`, or obligation `.json` with `-prove`).
    #[arg(required = true)]
    files: Vec<PathBuf>,
}

fn normalize_tlc_flags(args: impl IntoIterator<Item = String>) -> Vec<String> {
    const LONG_FLAGS: &[&str] = &[
        "-dfid",
        "-workers",
        "-failOnSkip",
        "-explicitInvariants",
        "-intRange",
        "-maxArrayLength",
        "-heap",
        "-symbolicClock",
        "-config",
        "-simulate",
        "-num",
        "-depth",
        "-seed",
        "-deadlock",
        "-prove",
        "-backends",
    ];
    args.into_iter()
        .map(|arg| {
            let flag = arg.split_once('=').map_or(arg.as_str(), |(name, _)| name);
            if LONG_FLAGS.contains(&flag) { format!("-{arg}") } else { arg }
        })
        .collect()
}

fn parse_int_range(spec: &str) -> Result<(i64, i64), String> {
    let Some((min_str, max_str)) = spec.split_once("..") else {
        return Err(format!("invalid -intRange '{spec}': expected min..max"));
    };
    let min = min_str
        .trim()
        .parse::<i64>()
        .map_err(|err| format!("invalid -intRange min '{min_str}': {err}"))?;
    let max = max_str
        .trim()
        .parse::<i64>()
        .map_err(|err| format!("invalid -intRange max '{max_str}': {err}"))?;
    if min > max {
        return Err(format!("invalid -intRange '{spec}': min > max"));
    }
    Ok((min, max))
}

fn is_tla_file(path: &Path) -> bool {
    path.extension().and_then(|ext| ext.to_str()).is_some_and(|ext| ext.eq_ignore_ascii_case("tla"))
}

struct RunConfig {
    search: SearchMode,
    eval_lower: EvalLowerOptions,
    heap_lower: HeapLowerOptions,
    force_heap: bool,
    config_path: Option<PathBuf>,
    simulate_config: Option<SimulateConfig>,
}

trait LivenessCapable: TransitionSystem {
    fn has_liveness_properties(&self) -> bool;
    fn check_liveness(&self, options: LivenessOptions) -> LivenessOutcome<Self::State>;
}

impl LivenessCapable for TlaSpecModel {
    fn has_liveness_properties(&self) -> bool {
        Self::has_liveness_properties(self)
    }

    fn check_liveness(&self, options: LivenessOptions) -> LivenessOutcome<Self::State> {
        Self::check_liveness(self, options)
    }
}

impl LivenessCapable for TsModel {
    fn has_liveness_properties(&self) -> bool {
        Self::has_liveness_properties(self)
    }

    fn check_liveness(&self, options: LivenessOptions) -> LivenessOutcome<Self::State> {
        Self::check_liveness(self, options)
    }
}

impl LivenessCapable for HeapModel {
    fn has_liveness_properties(&self) -> bool {
        Self::has_liveness_properties(self)
    }

    fn check_liveness(&self, options: LivenessOptions) -> LivenessOutcome<Self::State> {
        Self::check_liveness(self, options)
    }
}

fn run_liveness_phase<M: LivenessCapable>(
    model: &M,
    safety_stats: tla_core::CheckStats,
    start: Instant,
) -> bool {
    match model.check_liveness(LivenessOptions::default()) {
        LivenessOutcome::Ok(live_stats) => {
            let elapsed_ms = start.elapsed().as_secs_f64() * 1_000.0;
            println!(
                "Model checking completed. No error has been found.\n  {} states generated, {} distinct states found, depth {}, liveness verified ({} SCCs checked), {elapsed_ms:.2} ms",
                safety_stats.generated_states,
                safety_stats.distinct_states,
                safety_stats.max_depth,
                live_stats.sccs_checked
            );
            true
        }
        LivenessOutcome::Violation(lasso) => {
            let elapsed_ms = start.elapsed().as_secs_f64() * 1_000.0;
            eprint!("{}", format_lasso_counterexample(model, &lasso));
            println!(
                "  {} states generated, {} distinct states found, depth {}, {elapsed_ms:.2} ms",
                safety_stats.generated_states, safety_stats.distinct_states, safety_stats.max_depth
            );
            false
        }
        LivenessOutcome::Incomplete(live_stats) => {
            let elapsed_ms = start.elapsed().as_secs_f64() * 1_000.0;
            eprintln!(
                "Error: liveness checking was incomplete (state graph truncated or predicate evaluation failed; {} states explored).",
                live_stats.distinct_states
            );
            println!(
                "  {} states generated, {} distinct states found, depth {}, {elapsed_ms:.2} ms",
                safety_stats.generated_states, safety_stats.distinct_states, safety_stats.max_depth
            );
            false
        }
    }
}

fn run_model<M: LivenessCapable>(model: &M, config: &RunConfig, start: Instant) -> bool {
    if let Some(sim_cfg) = config.simulate_config {
        let outcome = simulate(model, sim_cfg);
        let elapsed_ms = start.elapsed().as_secs_f64() * 1_000.0;
        let report = format_simulation_outcome(model, &outcome);
        match outcome {
            SimulateOutcome::Ok(_) => {
                print!("{report}");
                println!("  {elapsed_ms:.2} ms");
                if model.has_liveness_properties() {
                    eprintln!(
                        "Error: temporal/liveness properties require BFS and cannot be verified in -simulate mode."
                    );
                    return false;
                }
                true
            }
            SimulateOutcome::InvariantViolation { stats, .. }
            | SimulateOutcome::Deadlock { stats, .. } => {
                eprint!("{report}");
                println!(
                    "  {} traces, {} states generated, max depth {}, seed {}, {elapsed_ms:.2} ms",
                    stats.traces_completed,
                    stats.generated_states,
                    stats.max_depth_reached,
                    stats.seed
                );
                false
            }
        }
    } else {
        let outcome = match config.search {
            SearchMode::Bfs { workers } => {
                check_bfs(model, BfsOptions { workers, ..BfsOptions::default() })
            }
            SearchMode::Dfid { max_depth } => {
                check_dfid(model, DfidOptions { max_depth, ..DfidOptions::default() })
            }
        };
        let stats = outcome.stats();
        match &outcome {
            CheckOutcome::Ok(_) => {
                if model.has_liveness_properties() {
                    if matches!(config.search, SearchMode::Dfid { .. }) {
                        eprintln!(
                            "Error: temporal/liveness properties require BFS and were not checked in -dfid mode."
                        );
                        return false;
                    }
                    return run_liveness_phase(model, stats, start);
                }
                let elapsed_ms = start.elapsed().as_secs_f64() * 1_000.0;
                println!(
                    "Model checking completed. No error has been found.\n  {} states generated, {} distinct states found, depth {}, {elapsed_ms:.2} ms",
                    stats.generated_states, stats.distinct_states, stats.max_depth
                );
                true
            }
            CheckOutcome::InvariantViolation(violation) => {
                let elapsed_ms = start.elapsed().as_secs_f64() * 1_000.0;
                eprint!("{}", format_counterexample_trace(model, violation));
                println!(
                    "  {} states generated, {} distinct states found, depth {}, {elapsed_ms:.2} ms",
                    stats.generated_states, stats.distinct_states, stats.max_depth
                );
                false
            }
        }
    }
}

fn check_tla_file(path: &Path, config: &RunConfig) -> bool {
    let start = Instant::now();
    let cfg_path = config.config_path.clone().unwrap_or_else(|| path.with_extension("cfg"));

    let tla_src = match std::fs::read_to_string(path) {
        Ok(src) => src,
        Err(err) => {
            eprintln!("Error: failed to read {}: {err}", path.display());
            return false;
        }
    };
    let cfg_src = match std::fs::read_to_string(&cfg_path) {
        Ok(src) => src,
        Err(err) => {
            eprintln!("Error: failed to read {}: {err}", cfg_path.display());
            return false;
        }
    };

    let model = match TlaSpecModel::from_sources(&tla_src, &cfg_src) {
        Ok(model) => model,
        Err(err) => {
            eprintln!("Error: {err}");
            return false;
        }
    };

    println!("File: {}", path.display());
    run_model(&model, config, start)
}

fn run_heap_module(
    path: &Path,
    module: HeapModule,
    config: &RunConfig,
    start: Instant,
) -> Result<bool, String> {
    let model = HeapModel::new(module).map_err(|err| err.to_string())?;
    println!("File: {} (heap)", path.display());
    for skipped in model.skipped() {
        eprintln!("Warning: skipped {skipped}");
    }
    Ok(run_model(&model, config, start))
}

fn run_heap_file(path: &Path, config: &RunConfig, start: Instant) -> Result<bool, String> {
    let module = lower_heap_file(path, config.heap_lower).map_err(|err| err.to_string())?;
    run_heap_module(path, module, config, start)
}

fn check_ts_file(path: &Path, config: &RunConfig) -> bool {
    let start = Instant::now();

    if config.force_heap {
        return match run_heap_file(path, config, start) {
            Ok(passed) => passed,
            Err(err) => {
                eprintln!("Error: {err}");
                false
            }
        };
    }

    match lower_eval_file(path, config.eval_lower) {
        Ok(module) => {
            if !module.skipped.is_empty()
                && let Ok(heap_module) = lower_heap_file(path, config.heap_lower)
                && heap_module.skipped.len() < module.skipped.len()
                && let Ok(passed) = run_heap_module(path, heap_module, config, start)
            {
                return passed;
            }
            println!("File: {}", path.display());
            for skipped in &module.skipped {
                eprintln!("Warning: skipped {skipped}");
            }
            let model = TsModel::new(module);
            run_model(&model, config, start)
        }
        Err(EvalError::Unsupported(_) | EvalError::SkippedWithFailOnSkip { .. }) => {
            match run_heap_file(path, config, start) {
                Ok(passed) => passed,
                Err(heap_err) => {
                    eprintln!("Error: {heap_err}");
                    false
                }
            }
        }
        Err(err) => {
            eprintln!("Error: {err}");
            false
        }
    }
}

fn main() -> ExitCode {
    let cli = Cli::parse_from(normalize_tlc_flags(std::env::args()));

    if cli.prove.prove {
        let owned_backends: Vec<String> = cli.prove.backends.as_deref().map_or_default(|list| {
            list.split(',')
                .map(str::trim)
                .filter(|item| !item.is_empty())
                .map(str::to_owned)
                .collect()
        });
        let backend_refs: Vec<&str> = if owned_backends.is_empty() {
            DEFAULT_BACKENDS.to_vec()
        } else {
            owned_backends.iter().map(String::as_str).collect()
        };

        let mut had_failure = false;
        for path in &cli.files {
            if !prove::run_prove_file(path, &backend_refs) {
                had_failure = true;
            }
        }
        return if had_failure { ExitCode::from(1) } else { ExitCode::SUCCESS };
    }

    let (int_min, int_max) = match &cli.ts.int_range {
        Some(spec) => match parse_int_range(spec) {
            Ok(range) => range,
            Err(err) => {
                eprintln!("Error: {err}");
                return ExitCode::from(2);
            }
        },
        None => (DEFAULT_INT_MIN, DEFAULT_INT_MAX),
    };

    let search = match cli.dfid {
        Some(max_depth) => SearchMode::Dfid { max_depth },
        None => SearchMode::Bfs { workers: cli.workers.max(1) },
    };

    let domains = DomainOptions {
        int_min,
        int_max,
        max_array_length: cli.ts.max_array_length,
        ..DomainOptions::default()
    };

    let config = RunConfig {
        search,
        eval_lower: EvalLowerOptions {
            domains,
            explicit_invariants: cli.ts.explicit_invariants,
            fail_on_skip: cli.ts.fail_on_skip,
        },
        heap_lower: HeapLowerOptions {
            domains,
            explicit_invariants: cli.ts.explicit_invariants,
            fail_on_skip: cli.ts.fail_on_skip,
        },
        force_heap: cli.ts.heap || cli.symbolic_clock,
        config_path: cli.config,
        simulate_config: cli.simulate.simulate.then_some(SimulateConfig {
            num_traces: cli.simulate.num,
            max_depth: cli.simulate.depth,
            seed: cli.simulate.seed,
            check_deadlock: !cli.simulate.no_deadlock,
        }),
    };

    let mut had_failure = false;
    for path in &cli.files {
        let passed = if is_tla_file(path) {
            check_tla_file(path, &config)
        } else {
            check_ts_file(path, &config)
        };
        if !passed {
            had_failure = true;
        }
    }

    if had_failure { ExitCode::from(1) } else { ExitCode::SUCCESS }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_negative_int_range_flags() {
        let separated = Cli::try_parse_from(normalize_tlc_flags(
            ["tla-rs", "-intRange", "-3..3", "spec.ts"].into_iter().map(str::to_owned),
        ))
        .expect("-intRange -3..3 should parse");
        assert_eq!(separated.ts.int_range.as_deref(), Some("-3..3"));

        let equals = Cli::try_parse_from(normalize_tlc_flags(
            ["tla-rs", "-intRange=-3..3", "spec.ts"].into_iter().map(str::to_owned),
        ))
        .expect("-intRange=-3..3 should parse");
        assert_eq!(equals.ts.int_range.as_deref(), Some("-3..3"));

        assert_eq!(parse_int_range("-3..3"), Ok((-3, 3)));
    }

    #[test]
    fn parses_unified_cli_flags() {
        let sim = Cli::try_parse_from(normalize_tlc_flags(
            [
                "tla-rs",
                "-simulate",
                "-seed",
                "42",
                "-num",
                "20",
                "-depth",
                "10",
                "-config",
                "Model.cfg",
                "Model.tla",
            ]
            .into_iter()
            .map(str::to_owned),
        ))
        .expect("simulate flags should parse");
        assert!(sim.simulate.simulate);
        assert_eq!(sim.simulate.seed, 42);
        assert_eq!(sim.simulate.num, 20);
        assert_eq!(sim.simulate.depth, 10);
        assert_eq!(sim.config, Some(PathBuf::from("Model.cfg")));

        let prove = Cli::try_parse_from(normalize_tlc_flags(
            ["tla-rs", "-prove", "-backends", "smt,tableau", "obligation.json"]
                .into_iter()
                .map(str::to_owned),
        ))
        .expect("prove flags should parse");
        assert!(prove.prove.prove);
        assert_eq!(prove.prove.backends.as_deref(), Some("smt,tableau"));
    }
}
