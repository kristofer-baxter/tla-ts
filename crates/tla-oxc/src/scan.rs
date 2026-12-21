use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

use ignore::WalkBuilder;
use rayon::prelude::*;
use serde::{Deserialize, Serialize};

use crate::extract::{FramePlan, FrontendDiagnostic, extract_module_plan};

#[derive(Debug, Clone, Default)]
pub struct ScanOptions {
    pub include_dts: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ScanSummary {
    pub files_scanned: usize,
    pub total_state_variables: usize,
    pub total_exported_functions: usize,
    pub total_imports: usize,
    pub total_exports: usize,
    pub total_diagnostics: usize,
    pub elapsed_ms: f64,
    pub files_per_sec: f64,
    pub plans: Vec<FramePlan>,
}

/// Discovers TypeScript/TSX files under `paths` and extracts `FramePlan`s in parallel with Rayon.
pub fn scan_paths(paths: &[PathBuf], options: &ScanOptions) -> ScanSummary {
    let start = Instant::now();
    let files = collect_files(paths, options.include_dts);

    let mut plans: Vec<FramePlan> = files
        .par_iter()
        .map(|file_path| match fs::read_to_string(file_path) {
            Ok(source) => extract_module_plan(file_path, &source),
            Err(err) => FramePlan {
                path: file_path.to_string_lossy().into_owned(),
                state_variables: Vec::new(),
                exported_functions: Vec::new(),
                imports: Vec::new(),
                exports: Vec::new(),
                diagnostics: vec![FrontendDiagnostic {
                    phase: "io".to_owned(),
                    message: err.to_string(),
                    line: 0,
                    column: 0,
                }],
            },
        })
        .collect();

    plans.sort_by(|left, right| left.path.cmp(&right.path));

    let elapsed_secs = start.elapsed().as_secs_f64();
    let elapsed_ms = elapsed_secs * 1000.0;
    let files_scanned = plans.len();
    #[expect(clippy::cast_precision_loss, reason = "file count fits cleanly in f64")]
    let files_per_sec =
        if elapsed_secs > 0.0 { (files_scanned as f64) / elapsed_secs } else { 0.0 };

    let mut total_state_variables = 0usize;
    let mut total_exported_functions = 0usize;
    let mut total_imports = 0usize;
    let mut total_exports = 0usize;
    let mut total_diagnostics = 0usize;

    for plan in &plans {
        total_state_variables += plan.state_variables.len();
        total_exported_functions += plan.exported_functions.len();
        total_imports += plan.imports.len();
        total_exports += plan.exports.len();
        total_diagnostics += plan.diagnostics.len();
    }

    ScanSummary {
        files_scanned,
        total_state_variables,
        total_exported_functions,
        total_imports,
        total_exports,
        total_diagnostics,
        elapsed_ms,
        files_per_sec,
        plans,
    }
}

fn collect_files(paths: &[PathBuf], include_dts: bool) -> Vec<PathBuf> {
    let mut files = Vec::new();
    for root in paths {
        if root.is_file() {
            if is_eligible_ts_file(root, include_dts) {
                files.push(root.clone());
            }
            continue;
        }
        let walker = WalkBuilder::new(root)
            .standard_filters(true)
            .filter_entry(|entry| {
                let name = entry.file_name().to_str().unwrap_or("");
                !matches!(name, "node_modules" | ".git" | "target" | "dist")
            })
            .build();
        for entry in walker.flatten() {
            let path = entry.path();
            if path.is_file() && is_eligible_ts_file(path, include_dts) {
                files.push(path.to_path_buf());
            }
        }
    }
    files
}

fn is_eligible_ts_file(path: &Path, include_dts: bool) -> bool {
    let Some(file_name) = path.file_name().and_then(|s| s.to_str()) else {
        return false;
    };
    if !include_dts
        && (file_name.ends_with(".d.ts")
            || file_name.ends_with(".d.mts")
            || file_name.ends_with(".d.cts"))
    {
        return false;
    }
    matches!(path.extension().and_then(|ext| ext.to_str()), Some("ts" | "tsx" | "mts" | "cts"))
}
