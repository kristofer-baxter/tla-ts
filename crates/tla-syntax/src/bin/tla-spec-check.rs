use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

use tla_core::{
    BfsOptions, CheckOutcome, DfidOptions, check_bfs, check_dfid, format_counterexample_trace,
};
use tla_liveness::{LivenessOptions, LivenessOutcome, format_lasso_counterexample};
use tla_syntax::TlaSpecModel;

struct CliArgs {
    tla_path: PathBuf,
    cfg_path: PathBuf,
    workers: usize,
    dfid_depth: Option<usize>,
}

fn parse_cli_args() -> Result<CliArgs, String> {
    let mut args = std::env::args().skip(1);
    let mut positional: Vec<String> = Vec::new();
    let mut workers = 1usize;
    let mut dfid_depth: Option<usize> = None;

    while let Some(arg) = args.next() {
        match arg.as_str() {
            "-workers" | "--workers" => {
                let raw = args.next().ok_or_else(|| "missing value after -workers".to_owned())?;
                workers = raw
                    .parse::<usize>()
                    .map_err(|err| format!("invalid -workers value '{raw}': {err}"))?;
                if workers == 0 {
                    return Err("-workers must be >= 1".to_owned());
                }
            }
            "-dfid" | "--dfid" => {
                let raw = args.next().ok_or_else(|| "missing value after -dfid".to_owned())?;
                let depth = raw
                    .parse::<usize>()
                    .map_err(|err| format!("invalid -dfid value '{raw}': {err}"))?;
                dfid_depth = Some(depth);
            }
            "-h" | "--help" => {
                return Err(
                    "Usage: tla-spec-check <Spec.tla> [Spec.cfg] [-workers N] [-dfid N]".to_owned()
                );
            }
            other if other.starts_with('-') => {
                return Err(format!("unknown flag '{other}'"));
            }
            _ => positional.push(arg),
        }
    }

    if positional.is_empty() || positional.len() > 2 {
        return Err("Usage: tla-spec-check <Spec.tla> [Spec.cfg] [-workers N] [-dfid N]".to_owned());
    }

    let tla_path = PathBuf::from(&positional[0]);
    let cfg_path = if positional.len() == 2 {
        PathBuf::from(&positional[1])
    } else {
        default_cfg_path(&tla_path)
    };

    Ok(CliArgs { tla_path, cfg_path, workers, dfid_depth })
}

fn default_cfg_path(tla_path: &Path) -> PathBuf {
    tla_path.with_extension("cfg")
}

fn run() -> Result<ExitCode, String> {
    let cli = parse_cli_args()?;
    let tla_src = std::fs::read_to_string(&cli.tla_path)
        .map_err(|err| format!("failed to read {}: {err}", cli.tla_path.display()))?;
    let cfg_src = std::fs::read_to_string(&cli.cfg_path)
        .map_err(|err| format!("failed to read {}: {err}", cli.cfg_path.display()))?;

    let start = Instant::now();
    let model = TlaSpecModel::from_sources(&tla_src, &cfg_src).map_err(|err| err.to_string())?;

    let outcome = if let Some(max_depth) = cli.dfid_depth {
        check_dfid(&model, DfidOptions { max_depth, ..DfidOptions::default() })
    } else {
        check_bfs(&model, BfsOptions { workers: cli.workers, ..BfsOptions::default() })
    };
    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;

    match outcome {
        CheckOutcome::Ok(stats) => {
            if model.has_liveness_properties() {
                if cli.dfid_depth.is_some() {
                    eprintln!(
                        "Error: temporal/liveness properties require BFS and were not checked in -dfid mode."
                    );
                    return Ok(ExitCode::from(1));
                }
                return match model.check_liveness(LivenessOptions::default()) {
                    LivenessOutcome::Ok(live_stats) => {
                        let total_ms = start.elapsed().as_secs_f64() * 1000.0;
                        println!(
                            "Model checking completed. No error has been found.\n{} states generated, {} distinct states found (max depth {}, liveness verified: {} SCCs checked, {:.2}ms).",
                            stats.generated_states,
                            stats.distinct_states,
                            stats.max_depth,
                            live_stats.sccs_checked,
                            total_ms
                        );
                        Ok(ExitCode::SUCCESS)
                    }
                    LivenessOutcome::Violation(lasso) => {
                        eprint!("{}", format_lasso_counterexample(&model, &lasso));
                        Ok(ExitCode::from(1))
                    }
                    LivenessOutcome::Incomplete(live_stats) => {
                        eprintln!(
                            "Error: liveness checking was incomplete (state graph truncated or predicate evaluation failed; {} states explored).",
                            live_stats.distinct_states
                        );
                        Ok(ExitCode::from(1))
                    }
                };
            }
            println!(
                "Model checking completed. No error has been found.\n{} states generated, {} distinct states found (max depth {}, {:.2}ms).",
                stats.generated_states, stats.distinct_states, stats.max_depth, elapsed_ms
            );
            Ok(ExitCode::SUCCESS)
        }
        CheckOutcome::InvariantViolation(violation) => {
            print!("{}", format_counterexample_trace(&model, &violation));
            println!(
                "{} states generated, {} distinct states found ({:.2}ms).",
                violation.stats.generated_states, violation.stats.distinct_states, elapsed_ms
            );
            Ok(ExitCode::from(1))
        }
    }
}

fn main() -> ExitCode {
    match run() {
        Ok(code) => code,
        Err(msg) => {
            eprintln!("error: {msg}");
            ExitCode::from(2)
        }
    }
}
