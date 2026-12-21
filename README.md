<h1>
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="packages/website/public/logo-dark.svg">
    <img src="packages/website/public/logo-light.svg" width="36" alt="" valign="middle" />
  </picture>
  TLA-ts (Rust Fork)
</h1>

> **Fork notice:** This repository is a Rust-oriented fork of [`aidenybai/tla-ts`](https://github.com/aidenybai/tla-ts). It tracks upstream `main` and adds a 9-crate Rust workspace (`crates/*`), the standalone `tla-rs` binary, and an opt-in `-rust` fast path in the `tla` CLI with automatic fallback to the upstream TypeScript engine.

Formally verify TypeScript and TLA+ code with [TLA+](https://github.com/tlaplus/tlaplus) — powered by a native Rust model checker, liveness checker, simulator, and proof obligation prover alongside the upstream TypeScript implementation.

## Why this fork is Rust-oriented

Upstream TLA-ts proves that TypeScript can be transpiled to TLA+ and model-checked without a JVM. This fork pushes the execution stack into native Rust (`edition = "2024"`, thin LTO) for the workloads where state-space search and parsing dominate wall time:

- **Zero runtime startup overhead:** `tla-rs` compiles to a single native binary with no JVM or Node/V8 cold start.
- **Native TypeScript frontend via OXC:** Parses, resolves modules, and lowers TypeScript/JavaScript directly in Rust using `oxc` and `oxc_resolver` instead of booting the JavaScript TypeScript compiler.
- **Shared-memory parallel state search:** Multi-threaded BFS (`-workers N`) runs directly on `rayon` with TLC-compatible 64-bit fingerprints (`tla-fp64`) and compact trace storage, avoiding V8 worker-thread serialization overhead.
- **Two TypeScript execution tiers:** A fast-path IR evaluator (`tla-eval`) for value-oriented models and a reference-semantics JavaScript heap + canonicalizer (`tla-heap`) for aliasing, mutation, classes, promises, and symbolic clocks.
- **Full TLA+ stack in one workspace:** Native `.tla`/`.cfg` parsing and packed finite-domain evaluation (`tla-syntax`), LTL tableau liveness checking and random-trace simulation (`tla-liveness`), and multi-backend proof obligation checking (`tla-prover`: tableau, SMT with CDCL/EUF/LIA, and PTL).
- **Safe and deterministic by default:** `#![forbid(unsafe_code)]` across every crate, deterministic iteration (`clippy::iter_over_hash_type`), `clippy::pedantic`, and strict `unwrap`-free error handling enforced by workspace lints and `lint_policy` tests.
- **Gradual adoption with zero risk:** Pass `-rust` to the existing `tla` CLI to use `tla-rs` as a fast path for compatible TypeScript checks; if the binary is absent or hits an unsupported construct, `tla` falls back transparently to the upstream JS engine.

## Rust workspace architecture

All Rust code lives in `crates/` as a single Cargo workspace (`Cargo.toml`):

| Crate | Role |
| --- | --- |
| `crates/tla-fp64` | TLC-compatible 64-bit state fingerprinting |
| `crates/tla-oxc` | OXC-based TypeScript/JavaScript parser, module resolver, and dependency scanner |
| `crates/tla-core` | BFS and DFID state-space search (`rayon`), value representation, and counterexample trace formatting |
| `crates/tla-eval` | Fast-path TypeScript/JavaScript IR lowerer and evaluator |
| `crates/tla-heap` | Reference-semantics JS heap, canonicalizer, and symbolic clock checker |
| `crates/tla-syntax` | `.tla` / `.cfg` lexer, parser, packed finite-domain tier, and TLA+ spec model checker |
| `crates/tla-liveness` | LTL/temporal tableau liveness checker and seeded random-trace simulator |
| `crates/tla-prover` | Proof obligation prover with `tableau`, `smt` (CDCL + EUF/LIA), and `ptl` backends |
| `crates/tla-cli` | Unified `tla-rs` CLI binary tying all crates together |

## Performance

End-to-end wall time (including process startup) and peak RSS for `tla-rs` (`cargo build --release --locked -p tla-cli`, median of 5 runs on an Apple M5 Max, 18 cores). All runs match TLC and upstream TLA-ts on exact distinct state counts.

| Spec | Distinct states | States generated | `tla-rs` (1w) | `tla-rs` (4w) | `tla-rs` (8w) | Peak RSS (1w) | Upstream TLC / TLA-ts JS (1w)\* |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [Two-phase commit](packages/tla-ts/benchmarks/commit) | 282,251 | 2,304,538 | **117.9 ms** | **44.0 ms** | **32.9 ms** | 23.1 MiB | 4.32 s / 2.01 s |
| [Dining philosophers](packages/tla-ts/benchmarks/philosophers) | 128,889 | 524,551 | **573.0 ms** | **484.1 ms** | **138.3 ms** | 17.3 MiB | 1.06 s / 0.71 s |
| [Bounded queue](packages/tla-ts/benchmarks/queue) | 44,044 | 87,361 | **14.8 ms** | **16.2 ms** | **18.4 ms** | 8.5 MiB | 0.37 s / 0.17 s |

\* Upstream TLC and TLA-ts JS baselines are from `aidenybai/tla-ts`'s published 1-worker benchmark table (Apple M4 Pro, including JVM/Node startup) and are shown for reference rather than same-machine comparison.

Highlights behind the numbers:

- **Low memory footprint:** Compact 8-byte `TraceNode` BFS parent pointers with deterministic forward replay on violation keep peak RSS at **8.5–23.1 MiB** across the three models.
- **Sub-15 ms cold runs:** Native binary startup plus the bit-packed finite-domain evaluator (`tla-syntax/src/packed.rs`) checks `Queue.tla` (44,044 distinct states) in **14.8 ms** end-to-end on 1 worker (adding workers on very small models only adds thread-pool setup time).
- **Multi-core scaling:** On larger state spaces, `--workers 8` drops `Commit.tla` from **117.9 ms → 32.9 ms** (3.6×) and `Philosophers.tla` from **573.0 ms → 138.3 ms** (4.1×).

## How it works

1. Run `tla-rs [file].ts` (or `npx tla -rust [file].ts`).
2. `tla-oxc` parses and resolves the TypeScript module and lowers it into the Rust model checker (`tla-eval` or `tla-heap`).
3. `tla-core` explores the state space (BFS, DFID, or random simulation) and reports invariant, deadlock, or liveness counterexamples.

For example, checking a counter:

```ts
// counter.ts
let count = 0;

export const increment = () => {
  count += 1;
};

export const small = () => count < 3;
```

Conceptually corresponds to:

```tla
---- MODULE Counter ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES count
vars == <<count>>
Init == count = 0
increment == count' = count + 1
Next == increment
Spec == /\ Init
        /\ [][Next]_vars
small == count < 3 \* violated after three calls to increment
====
```

## Quick start (Rust)

Build the unified `tla-rs` release binary:

```shell
cargo build --release --locked -p tla-cli
```

Run `tla-rs` directly on TypeScript, TLA+, simulation, or proof obligations:

```shell
# Model-check a TypeScript file (fast path)
./target/release/tla-rs counter.ts

# Multi-threaded BFS or depth-first iterative deepening
./target/release/tla-rs --workers 8 counter.ts
./target/release/tla-rs --dfid 10 counter.ts

# Force reference-semantics JS heap or symbolic clock
./target/release/tla-rs --heap --symbolicClock model.ts

# Check a TLA+ spec (reads Counter.cfg automatically, or pass --config)
./target/release/tla-rs Counter.tla

# Seeded random-trace simulation
./target/release/tla-rs --simulate --num 200 --depth 100 --seed 1 counter.ts

# Check proof obligation JSON files
./target/release/tla-rs --prove --backends tableau,smt,ptl obligations.json
```

### Using `-rust` through the `tla` CLI

Once `target/release/tla-rs` is built (or pointed to with `TLA_TS_RUST_BIN`), pass `-rust` to `tla`:

```shell
# Uses tla-rs for compatible TypeScript checks, falling back to JS otherwise
npx tla -rust counter.ts

# Override the binary path explicitly
TLA_TS_RUST_BIN=/path/to/tla-rs npx tla -rust -workers 4 counter.ts
```

For upstream JavaScript CLI usage (without `-rust`), see the [upstream TLA-ts docs](https://tla-ts.com/docs):

- [Check your first file](https://tla-ts.com/docs/quickstart)
- [State and actions](https://tla-ts.com/docs/state-and-actions)
- [Invariants and checks](https://tla-ts.com/docs/invariants)
- [Types and bounds](https://tla-ts.com/docs/types-and-bounds)
- [Temporal properties](https://tla-ts.com/docs/temporal-properties)
- [CLI reference](https://tla-ts.com/docs/cli)

## Development

### Rust workspace

Verify every Rust change with:

```shell
cargo fmt --all -- --check
cargo clippy --workspace --all-targets --locked -- -D warnings
cargo test --workspace --release --locked
cargo build --release --locked -p tla-cli
```

Rust style and lint standards are configured in `Cargo.toml` (`[workspace.lints]`), `clippy.toml`, `rustfmt.toml`, and `AGENTS.md`.

### TypeScript packages & upstream conformance

The TypeScript toolchain uses Node 26 (`.node-version`) and `pnpm`:

```shell
pnpm install
pnpm test
pnpm build
```

Run upstream conformance suites against TLC and TLAPM:

```shell
pnpm --filter @tla-ts/conformance fetch-tlc
pnpm --filter @tla-ts/conformance fetch-tlapm
pnpm --filter @tla-ts/conformance conformance
```

## Upstream & License

MIT — forked from [aidenybai/tla-ts](https://github.com/aidenybai/tla-ts).

Thanks to [Aiden Bai](https://github.com/aidenybai) for creating TLA-ts and [Tierney Cyren](https://bnb.im/) for donating the `tla` package name.
