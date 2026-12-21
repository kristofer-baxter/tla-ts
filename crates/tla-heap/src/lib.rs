pub mod canonical;
pub mod domains;
pub mod error;
pub mod eval;
mod eval_array;
mod eval_builtins;
mod eval_expr;
mod eval_methods;
mod eval_promise;
mod eval_stmt;
pub mod heap;
pub mod ir;
pub mod lower;
mod lower_class;
mod lower_expr;
mod lower_mutation;
mod lower_stmt;
mod lower_types;
pub mod model;
pub mod value;

use std::path::Path;
use std::time::{Duration, Instant};

use tla_core::{BfsOptions, CheckOutcome, DfidOptions, check_bfs, check_dfid};
use tla_liveness::{LivenessOptions, LivenessOutcome};

pub use canonical::{canonicalize, fingerprint_heap};
pub use domains::{
    ArgTemplate, DEFAULT_INT_MAX, DEFAULT_INT_MIN, DEFAULT_MAX_ARG_TUPLES,
    DEFAULT_MAX_ARRAY_LENGTH, DomainOptions,
};
pub use error::HeapError;
pub use eval::{ExecResult, call_root_function, drain_microtasks, init_heap_from_module};
pub use heap::{
    Accessor, Environment, HeapState, JsObject, Microtask, PromiseReaction, PromiseState, Timer,
};
pub use ir::HeapModule;
pub use lower::{LowerOptions, lower_typescript_file, lower_typescript_source};
pub use model::HeapModel;
pub use value::{EnvId, FnId, JsVal, ObjId};

/// Search strategy for checking a `HeapModel`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SearchMode {
    Bfs { workers: usize },
    Dfid { max_depth: usize },
}

/// Configuration for end-to-end heap model checking.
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

/// End-to-end result of checking a TypeScript/JavaScript module with `tla-heap`.
pub struct HeapCheckReport {
    pub model: HeapModel,
    pub outcome: CheckOutcome<HeapState>,
    pub liveness: Option<LivenessOutcome<HeapState>>,
    pub elapsed: Duration,
}

/// Reads, lowers, and model-checks a TypeScript/JavaScript file using `HeapModel`.
pub fn check_typescript_file(
    path: &Path,
    options: CheckOptions,
) -> Result<HeapCheckReport, HeapError> {
    let start = Instant::now();
    let module = lower_typescript_file(path, options.lower)?;
    check_heap_module(module, options, start)
}

/// Lowers and model-checks an in-memory TypeScript/JavaScript source string using `HeapModel`.
pub fn check_typescript_source(
    path: &Path,
    source: &str,
    options: CheckOptions,
) -> Result<HeapCheckReport, HeapError> {
    let start = Instant::now();
    let module = lower_typescript_source(path, source, options.lower)?;
    check_heap_module(module, options, start)
}

fn check_heap_module(
    module: HeapModule,
    options: CheckOptions,
    start: Instant,
) -> Result<HeapCheckReport, HeapError> {
    let model = HeapModel::new(module)?;
    if matches!(options.search, SearchMode::Dfid { .. })
        && options.lower.fail_on_skip
        && model.has_liveness_properties()
    {
        return Err(HeapError::SkippedWithFailOnSkip(vec![
            "temporal/liveness properties require BFS and cannot be checked in DFID mode"
                .to_owned(),
        ]));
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
    Ok(HeapCheckReport { model, outcome, liveness, elapsed: start.elapsed() })
}
