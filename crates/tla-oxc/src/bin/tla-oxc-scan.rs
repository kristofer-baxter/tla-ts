use std::path::PathBuf;

use clap::Parser;
use tla_oxc::{ScanOptions, scan_paths};

#[derive(Debug, Parser)]
#[command(
    name = "tla-oxc-scan",
    about = "Parallel OXC TypeScript/TSX FramePlan scanner for tla-ts"
)]
struct Cli {
    /// Print full extracted `FramePlan` JSON to stdout.
    #[arg(long)]
    json: bool,

    /// Include `.d.ts` declaration files in the scan.
    #[arg(long)]
    include_dts: bool,

    /// Files or directories to scan.
    #[arg(required = true)]
    paths: Vec<PathBuf>,
}

fn main() {
    let cli = Cli::parse();
    let summary = scan_paths(&cli.paths, &ScanOptions { include_dts: cli.include_dts });

    if cli.json {
        let json = serde_json::to_string_pretty(&summary).expect("serialize scan summary");
        println!("{json}");
    } else {
        println!(
            "scanned {} files in {:.2} ms ({:.0} files/sec)",
            summary.files_scanned, summary.elapsed_ms, summary.files_per_sec
        );
        println!(
            "  state_variables={} exported_functions={} imports={} exports={} diagnostics={}",
            summary.total_state_variables,
            summary.total_exported_functions,
            summary.total_imports,
            summary.total_exports,
            summary.total_diagnostics
        );
    }
}
