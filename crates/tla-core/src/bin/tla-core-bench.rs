use std::time::Instant;

use tla_core::models::{BoundedQueue, CoffeeCan, CurrencyOffsetCache, TwoPhaseCommit};
use tla_core::{BfsOptions, CheckOutcome, DfidOptions, TransitionSystem, check_bfs, check_dfid};

struct BenchSpec {
    name: &'static str,
    initial_capacity: usize,
    expected_gen: u64,
    expected_dist: u64,
    node_ms: f64,
    runs: usize,
}

struct BenchRow {
    name: &'static str,
    mode: &'static str,
    workers: usize,
    generated: u64,
    distinct: u64,
    wall_ms: f64,
    node_ms: f64,
}

fn bench_bfs<M: TransitionSystem>(model: &M, spec: &BenchSpec, workers: usize) -> BenchRow {
    let mut times_ms = Vec::with_capacity(spec.runs);
    let mut last_gen = 0u64;
    let mut last_dist = 0u64;

    for _ in 0..spec.runs {
        let start = Instant::now();
        let outcome = check_bfs(
            model,
            BfsOptions { workers, initial_capacity: spec.initial_capacity, record_trace: true },
        );
        let elapsed_ms = start.elapsed().as_secs_f64() * 1_000.0;
        let CheckOutcome::Ok(stats) = outcome else {
            panic!("unexpected invariant violation in benchmark {}", spec.name);
        };
        assert_eq!(stats.generated_states, spec.expected_gen, "{} generated mismatch", spec.name);
        assert_eq!(stats.distinct_states, spec.expected_dist, "{} distinct mismatch", spec.name);
        last_gen = stats.generated_states;
        last_dist = stats.distinct_states;
        times_ms.push(elapsed_ms);
    }

    times_ms.sort_by(f64::total_cmp);
    BenchRow {
        name: spec.name,
        mode: "BFS",
        workers,
        generated: last_gen,
        distinct: last_dist,
        wall_ms: times_ms[times_ms.len() / 2],
        node_ms: spec.node_ms,
    }
}

fn bench_dfid<M: TransitionSystem>(model: &M, spec: &BenchSpec, max_depth: usize) -> BenchRow {
    let mut times_ms = Vec::with_capacity(spec.runs);
    let mut last_gen = 0u64;
    let mut last_dist = 0u64;

    for _ in 0..spec.runs {
        let start = Instant::now();
        let outcome =
            check_dfid(model, DfidOptions { max_depth, initial_capacity: spec.initial_capacity });
        let elapsed_ms = start.elapsed().as_secs_f64() * 1_000.0;
        let CheckOutcome::Ok(stats) = outcome else {
            panic!("unexpected invariant violation in benchmark {}", spec.name);
        };
        assert_eq!(stats.generated_states, spec.expected_gen, "{} generated mismatch", spec.name);
        assert_eq!(stats.distinct_states, spec.expected_dist, "{} distinct mismatch", spec.name);
        last_gen = stats.generated_states;
        last_dist = stats.distinct_states;
        times_ms.push(elapsed_ms);
    }

    times_ms.sort_by(f64::total_cmp);
    BenchRow {
        name: spec.name,
        mode: "DFID-3",
        workers: 1,
        generated: last_gen,
        distinct: last_dist,
        wall_ms: times_ms[times_ms.len() / 2],
        node_ms: spec.node_ms,
    }
}

fn print_table(rows: &[BenchRow], runs: usize, max_workers: usize) {
    println!("tla-core release benchmarks (median of {runs} runs, {max_workers} logical CPUs):");
    println!(
        "{:<20} {:<7} {:>7} {:>11} {:>10} {:>10} {:>13} {:>10} {:>9}",
        "Model",
        "Mode",
        "Workers",
        "Generated",
        "Distinct",
        "Rust (ms)",
        "States/sec",
        "Node (ms)",
        "Speedup"
    );
    println!("{}", "-".repeat(105));
    for row in rows {
        let states_per_sec =
            f64::from(u32::try_from(row.generated).unwrap_or(u32::MAX)) / (row.wall_ms / 1_000.0);
        let speedup = row.node_ms / row.wall_ms;
        println!(
            "{:<20} {:<7} {:>7} {:>11} {:>10} {:>10.2} {:>13.0} {:>10.1} {:>8.1}x",
            row.name,
            row.mode,
            row.workers,
            row.generated,
            row.distinct,
            row.wall_ms,
            states_per_sec,
            row.node_ms,
            speedup
        );
    }
}

fn main() {
    let runs = 5;
    let max_workers = std::thread::available_parallelism().map_or(4, std::num::NonZeroUsize::get);
    let multi_workers = max_workers.min(8);

    let commit_spec = BenchSpec {
        name: "TwoPhaseCommit",
        initial_capacity: 512_000,
        expected_gen: 2_304_538,
        expected_dist: 282_251,
        node_ms: 168.0,
        runs,
    };
    let queue_spec = BenchSpec {
        name: "BoundedQueue",
        initial_capacity: 65_536,
        expected_gen: 87_361,
        expected_dist: 44_044,
        node_ms: 97.0,
        runs,
    };
    let coffee_spec = BenchSpec {
        name: "CoffeeCan",
        initial_capacity: 16_384,
        expected_gen: 20_002,
        expected_dist: 5_150,
        node_ms: 623.0,
        runs,
    };
    let currency_spec = BenchSpec {
        name: "CurrencyOffsetCache",
        initial_capacity: 262_144,
        expected_gen: 148_995,
        expected_dist: 98_689,
        node_ms: 1_006.0,
        runs,
    };

    let currency = CurrencyOffsetCache::new();
    let rows = vec![
        bench_bfs(&TwoPhaseCommit, &commit_spec, 1),
        bench_bfs(&TwoPhaseCommit, &commit_spec, multi_workers),
        bench_bfs(&BoundedQueue, &queue_spec, 1),
        bench_bfs(&BoundedQueue, &queue_spec, multi_workers),
        bench_bfs(&CoffeeCan, &coffee_spec, 1),
        bench_bfs(&CoffeeCan, &coffee_spec, multi_workers),
        bench_dfid(&currency, &currency_spec, 3),
    ];

    print_table(&rows, runs, max_workers);
}
