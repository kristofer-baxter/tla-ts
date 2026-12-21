pub mod domains;
pub mod error;
pub mod eval;
mod eval_methods;
mod eval_ops;
pub mod ir;
pub mod lower;
mod lower_deps;
mod lower_expr;
mod lower_stmt;
mod lower_types;
pub mod model;

use std::path::Path;
use std::time::{Duration, Instant};

use tla_core::{BfsOptions, CheckOutcome, DfidOptions, check_bfs, check_dfid};
use tla_liveness::{LivenessOptions, LivenessOutcome};

pub use domains::{
    DEFAULT_INT_MAX, DEFAULT_INT_MIN, DEFAULT_MAX_ARG_TUPLES, DEFAULT_MAX_ARRAY_LENGTH,
    DomainOptions,
};
pub use error::{EvalError, EvalUnsupported};
pub use ir::LoweredModule;
pub use lower::{LowerOptions, lower_typescript_file, lower_typescript_source};
pub use model::{EvalState, TsModel};

/// Search strategy for checking a TypeScript model.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SearchMode {
    Bfs { workers: usize },
    Dfid { max_depth: usize },
}

/// Full configuration for checking a TypeScript file end-to-end.
#[derive(Debug, Clone, Copy)]
pub struct CheckOptions {
    pub search: SearchMode,
    pub lower: LowerOptions,
}

impl Default for CheckOptions {
    fn default() -> Self {
        Self { search: SearchMode::Bfs { workers: 1 }, lower: LowerOptions::default() }
    }
}

/// End-to-end result of checking a TypeScript file.
pub struct EvalReport {
    pub model: TsModel,
    pub outcome: CheckOutcome<EvalState>,
    pub liveness: Option<LivenessOutcome<EvalState>>,
    pub elapsed: Duration,
}

/// Reads, lowers (including transitive local/workspace imports), and checks a TypeScript file from disk.
pub fn check_typescript_file(path: &Path, options: CheckOptions) -> Result<EvalReport, EvalError> {
    let start = Instant::now();
    let module = lower_typescript_file(path, options.lower)?;
    check_lowered_module(module, options, start)
}

/// Lowers and checks an in-memory TypeScript source string.
pub fn check_typescript_source(
    path: &Path,
    source: &str,
    options: CheckOptions,
) -> Result<EvalReport, EvalError> {
    let start = Instant::now();
    let module = lower_typescript_source(path, source, options.lower)?;
    check_lowered_module(module, options, start)
}

fn check_lowered_module(
    module: LoweredModule,
    options: CheckOptions,
    start: Instant,
) -> Result<EvalReport, EvalError> {
    let path = module.path.clone();
    let model = TsModel::new(module);
    if matches!(options.search, SearchMode::Dfid { .. })
        && options.lower.fail_on_skip
        && model.has_liveness_properties()
    {
        return Err(EvalError::SkippedWithFailOnSkip {
            path: path.clone(),
            skipped: vec![EvalUnsupported {
                path,
                feature: "temporal property".to_owned(),
                detail:
                    "temporal/liveness properties require BFS and cannot be checked in DFID mode"
                        .to_owned(),
                line: 1,
                column: 1,
            }],
        });
    }
    let outcome = match options.search {
        SearchMode::Bfs { workers } => {
            check_bfs(&model, BfsOptions { workers, ..BfsOptions::default() })
        }
        SearchMode::Dfid { max_depth } => {
            check_dfid(&model, DfidOptions { max_depth, ..DfidOptions::default() })
        }
    };
    let liveness = if matches!(options.search, SearchMode::Bfs { .. })
        && outcome.is_ok()
        && model.has_liveness_properties()
    {
        Some(model.check_liveness(LivenessOptions::default()))
    } else {
        None
    };
    Ok(EvalReport { model, outcome, liveness, elapsed: start.elapsed() })
}
