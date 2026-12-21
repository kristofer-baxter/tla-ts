//! Lint policy governance: required workspace lint levels and pinned `#[expect]` counts.
//!
//! Strict lints apply across all workspace crates via `[workspace.lints]` in the root
//! `Cargo.toml`. These tests prevent lint levels from being weakened, forbid `#[allow(...)]` in
//! crate sources, and pin the exact per-lint counts of intentional `#[expect(...)]` attributes so
//! every new exception is explicit and reviewed.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

/// `(table, lint, required level)` entries that must stay in the root `Cargo.toml`.
const REQUIRED_LINTS: &[(&str, &str, &str)] = &[
    ("workspace.lints.rust", "unsafe_code", "forbid"),
    ("workspace.lints.rust", "unsafe_op_in_unsafe_fn", "warn"),
    ("workspace.lints.rust", "rust_2018_idioms", "warn"),
    ("workspace.lints.rust", "unused_qualifications", "warn"),
    ("workspace.lints.rust", "unreachable_pub", "warn"),
    ("workspace.lints.rust", "trivial_casts", "warn"),
    ("workspace.lints.rust", "trivial_numeric_casts", "warn"),
    ("workspace.lints.rust", "unused_import_braces", "warn"),
    ("workspace.lints.rust", "unused_lifetimes", "warn"),
    ("workspace.lints.clippy", "all", "warn"),
    ("workspace.lints.clippy", "pedantic", "warn"),
    ("workspace.lints.clippy", "allow_attributes", "warn"),
    ("workspace.lints.clippy", "allow_attributes_without_reason", "warn"),
    ("workspace.lints.clippy", "unwrap_used", "warn"),
    ("workspace.lints.clippy", "panic_in_result_fn", "warn"),
    ("workspace.lints.clippy", "map_err_ignore", "warn"),
    ("workspace.lints.clippy", "let_underscore_must_use", "warn"),
    ("workspace.lints.clippy", "exit", "warn"),
    ("workspace.lints.clippy", "todo", "warn"),
    ("workspace.lints.clippy", "unimplemented", "warn"),
    ("workspace.lints.clippy", "dbg_macro", "warn"),
    ("workspace.lints.clippy", "iter_over_hash_type", "warn"),
    ("workspace.lints.clippy", "string_slice", "warn"),
    ("workspace.lints.clippy", "undocumented_unsafe_blocks", "warn"),
    ("workspace.lints.clippy", "multiple_unsafe_ops_per_block", "warn"),
    ("workspace.lints.clippy", "clone_on_ref_ptr", "warn"),
    ("workspace.lints.clippy", "rc_buffer", "warn"),
    ("workspace.lints.clippy", "string_add", "warn"),
    ("workspace.lints.clippy", "self_named_module_files", "warn"),
];

/// Lints that may be set to `allow` in the root `Cargo.toml`, each with a written reason there.
const ALLOWED_OPT_OUTS: &[&str] =
    &["must_use_candidate", "missing_errors_doc", "missing_panics_doc", "module_name_repetitions"];

/// Pinned counts of reviewed, intentional `#[expect(...)]` attributes across `crates/*/src/**/*.rs`.
/// Adding or removing an exception requires updating its count here so reviewers see the delta.
const LINT_EXCEPTIONS: &[(&str, usize)] = &[
    ("clippy::cast_possible_truncation", 31),
    ("clippy::cast_possible_wrap", 2),
    ("clippy::cast_precision_loss", 26),
    ("clippy::cast_sign_loss", 17),
    ("clippy::float_cmp", 1),
    ("clippy::iter_over_hash_type", 1),
    ("clippy::too_many_arguments", 2),
    ("clippy::too_many_lines", 6),
];

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("crates/tla-cli sits two levels below repo root")
        .to_path_buf()
}

fn parse_quoted_value(raw: &str) -> Option<&str> {
    let trimmed = raw.trim();
    if let Some(rest) = trimmed.strip_prefix('"') {
        let end = rest.find('"')?;
        return rest.get(..end);
    }
    let idx = trimmed.find("level")?;
    let after_key = trimmed.get(idx + "level".len()..)?.trim_start();
    let after_eq = after_key.strip_prefix('=')?.trim_start();
    let rest = after_eq.strip_prefix('"')?;
    let end = rest.find('"')?;
    rest.get(..end)
}

fn parse_workspace_lint_tables(manifest: &str) -> BTreeMap<(String, String), String> {
    let mut table = String::new();
    let mut out = BTreeMap::new();
    for raw in manifest.lines() {
        let line = raw.split('#').next().unwrap_or_default().trim();
        if line.starts_with('[') && line.ends_with(']') {
            line.trim_matches(['[', ']']).trim().clone_into(&mut table);
            continue;
        }
        if !table.starts_with("workspace.lints.") {
            continue;
        }
        let Some((key, value)) = line.split_once('=') else {
            continue;
        };
        let level = parse_quoted_value(value)
            .unwrap_or_else(|| panic!("cannot parse lint level in Cargo.toml line: {raw}"));
        out.insert((table.clone(), key.trim().to_owned()), level.to_owned());
    }
    out
}

fn collect_rust_files(dir: &Path, out: &mut Vec<PathBuf>) {
    if !dir.is_dir() {
        return;
    }
    for entry in fs::read_dir(dir).expect("read directory for rust source files") {
        let path = entry.expect("read directory entry").path();
        if path.is_dir() {
            collect_rust_files(&path, out);
        } else if path.extension().is_some_and(|ext| ext == "rs") {
            out.push(path);
        }
    }
}

fn workspace_src_files() -> Vec<(String, String)> {
    let root = repo_root();
    let workspace_crates = root.join("crates");
    let mut files = Vec::new();
    for entry in fs::read_dir(&workspace_crates).expect("read crates directory") {
        let member_dir = entry.expect("read crates entry").path();
        if member_dir.is_dir() {
            collect_rust_files(&member_dir.join("src"), &mut files);
        }
    }
    files.sort();
    files
        .into_iter()
        .map(|path| {
            let label = path
                .strip_prefix(&root)
                .expect("source path is under repo root")
                .components()
                .map(|part| part.as_os_str().to_string_lossy())
                .collect::<Vec<_>>()
                .join("/");
            let contents = fs::read_to_string(&path).expect("read rust source file");
            (label, contents)
        })
        .collect()
}

/// Extracts all top-level `#[...]` and `#![...]` attribute bodies from Rust source text,
/// skipping string literals and `//` line comments.
fn extract_attributes(src: &str) -> Vec<(usize, String)> {
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut out = Vec::new();
    let mut idx = 0usize;
    let mut line = 1usize;

    while idx < len {
        match bytes[idx] {
            b'\n' => {
                line += 1;
                idx += 1;
            }
            b'/' if idx + 1 < len && bytes[idx + 1] == b'/' => {
                idx += 2;
                while idx < len && bytes[idx] != b'\n' {
                    idx += 1;
                }
            }
            b'"' => {
                idx += 1;
                while idx < len {
                    if bytes[idx] == b'\\' {
                        idx = (idx + 2).min(len);
                    } else if bytes[idx] == b'"' {
                        idx += 1;
                        break;
                    } else {
                        if bytes[idx] == b'\n' {
                            line += 1;
                        }
                        idx += 1;
                    }
                }
            }
            b'#' => {
                let start_line = line;
                let bracket_idx = if idx + 1 < len && bytes[idx + 1] == b'[' {
                    Some(idx + 1)
                } else if idx + 2 < len && bytes[idx + 1] == b'!' && bytes[idx + 2] == b'[' {
                    Some(idx + 2)
                } else {
                    None
                };
                if let Some(open) = bracket_idx {
                    let body_start = open + 1;
                    let mut depth = 1usize;
                    let mut cur = body_start;
                    let mut in_str = false;
                    while cur < len && depth > 0 {
                        let byte = bytes[cur];
                        if in_str {
                            if byte == b'\\' {
                                cur = (cur + 2).min(len);
                                continue;
                            }
                            if byte == b'"' {
                                in_str = false;
                            } else if byte == b'\n' {
                                line += 1;
                            }
                            cur += 1;
                            continue;
                        }
                        match byte {
                            b'"' => in_str = true,
                            b'[' => depth += 1,
                            b']' => depth -= 1,
                            b'\n' => line += 1,
                            _ => {}
                        }
                        cur += 1;
                    }
                    let body_end = cur.saturating_sub(1);
                    if let Some(body) = src.get(body_start..body_end) {
                        out.push((start_line, body.to_owned()));
                    }
                    idx = cur;
                } else {
                    idx += 1;
                }
            }
            _ => idx += 1,
        }
    }
    out
}

#[test]
fn cargo_toml_keeps_required_workspace_lint_levels() {
    let root = repo_root();
    let manifest = fs::read_to_string(root.join("Cargo.toml")).expect("read root Cargo.toml");
    let levels = parse_workspace_lint_tables(&manifest);

    for &(table, lint, required) in REQUIRED_LINTS {
        let actual = levels.get(&(table.to_owned(), lint.to_owned()));
        assert_eq!(
            actual.map(String::as_str),
            Some(required),
            "Cargo.toml [{table}] must set `{lint} = \"{required}\"` (see AGENTS.md ## Rust)"
        );
    }
    for ((table, lint), level) in &levels {
        if level == "allow" {
            assert!(
                ALLOWED_OPT_OUTS.contains(&lint.as_str()),
                "Cargo.toml [{table}] sets `{lint} = \"allow\"`; opt-outs need a written reason \
                 in Cargo.toml and an entry in ALLOWED_OPT_OUTS in crates/tla-cli/tests/lint_policy.rs"
            );
        }
    }
}

#[test]
fn all_workspace_crates_inherit_workspace_lints() {
    let workspace_crates = repo_root().join("crates");
    for entry in fs::read_dir(&workspace_crates).expect("read crates directory") {
        let member_dir = entry.expect("read crates entry").path();
        if !member_dir.is_dir() {
            continue;
        }
        let manifest_path = member_dir.join("Cargo.toml");
        if !manifest_path.is_file() {
            continue;
        }
        let manifest = fs::read_to_string(&manifest_path).expect("read crate Cargo.toml");
        let mut in_lints = false;
        let mut inherits = false;
        for raw in manifest.lines() {
            let line = raw.split('#').next().unwrap_or_default().trim();
            if line.starts_with('[') && line.ends_with(']') {
                in_lints = line == "[lints]";
                continue;
            }
            if in_lints
                && let Some((key, val)) = line.split_once('=')
                && key.trim() == "workspace"
                && val.trim() == "true"
            {
                inherits = true;
            }
        }
        assert!(inherits, "{} must inherit `[lints] workspace = true`", manifest_path.display());
    }
}

#[test]
fn crate_sources_use_expect_not_allow() {
    for (label, src) in workspace_src_files() {
        for (line, body) in extract_attributes(&src) {
            let trimmed = body.trim();
            assert!(
                !trimmed.starts_with("allow(") && !trimmed.starts_with("allow ("),
                "{label}:{line}: use `#[expect(lint, reason = \"...\")]` instead of `#[allow]` \
                 (lint policy, see AGENTS.md ## Rust)"
            );
            if trimmed.starts_with("cfg_attr(") || trimmed.starts_with("cfg_attr (") {
                assert!(
                    !trimmed.contains("allow(") && !trimmed.contains("expect("),
                    "{label}:{line}: write `#[expect(...)]` directly, not inside `cfg_attr`, so \
                     crates/tla-cli/tests/lint_policy.rs can count it"
                );
            }
        }
    }
}

#[test]
fn crate_source_lint_exceptions_are_pinned() {
    let mut actual: BTreeMap<String, usize> = BTreeMap::new();
    for (label, src) in workspace_src_files() {
        for (line, body) in extract_attributes(&src) {
            let trimmed = body.trim();
            let Some(rest) = trimmed
                .strip_prefix("expect")
                .map(str::trim_start)
                .and_then(|s| s.strip_prefix('('))
                .and_then(|s| s.strip_suffix(')'))
            else {
                continue;
            };
            let Some(reason_pos) = rest.find("reason") else {
                panic!("{label}:{line}: `#[expect({rest})]` must include `reason = \"...\"`");
            };
            let reason_tail = rest.get(reason_pos..).unwrap_or_default();
            let reason_text = parse_quoted_value(
                reason_tail
                    .strip_prefix("reason")
                    .and_then(|s| s.trim_start().strip_prefix('='))
                    .unwrap_or_default(),
            );
            assert!(
                reason_text.is_some_and(|text| !text.trim().is_empty()),
                "{label}:{line}: `#[expect({rest})]` needs a non-empty `reason = \"...\"`"
            );
            let lint_part = rest.get(..reason_pos).unwrap_or_default();
            let lints: Vec<&str> =
                lint_part.split(',').map(str::trim).filter(|item| !item.is_empty()).collect();
            let [lint] = lints.as_slice() else {
                panic!("{label}:{line}: `#[expect({rest})]` must name exactly one lint");
            };
            *actual.entry((*lint).to_owned()).or_default() += 1;
        }
    }

    let pinned: BTreeMap<String, usize> = LINT_EXCEPTIONS
        .iter()
        .filter(|&&(_, count)| count > 0)
        .map(|&(lint, count)| (lint.to_owned(), count))
        .collect();

    assert_eq!(
        actual, pinned,
        "#[expect] exceptions across crates/*/src/**/*.rs changed; update LINT_EXCEPTIONS in \
         crates/tla-cli/tests/lint_policy.rs so the change is reviewed"
    );
}
