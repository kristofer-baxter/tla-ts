use std::fs;
use std::path::{Path, PathBuf};

use oxc_resolver::{ResolveError, ResolveOptions, Resolver, TsconfigDiscovery};
use serde_json::Value;

const SOURCE_EXTENSIONS: &[&str] = &[".ts", ".tsx", ".mts", ".cts"];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResolutionKind {
    /// Resolved directly by `oxc_resolver` (including `tsconfig.json` `paths` and `extends`).
    Direct,
    /// Remapped from an unbuilt or built `outDir` path back to its `rootDir` TypeScript source.
    OutDirToRootDir,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedModule {
    pub path: PathBuf,
    pub kind: ResolutionKind,
}

/// Monorepo/workspace TypeScript module resolver backed by `oxc_resolver`
/// with `fusion`-style `outDir -> rootDir` project reference source remapping.
pub struct WorkspaceResolver {
    resolver: Resolver,
}

impl Default for WorkspaceResolver {
    fn default() -> Self {
        Self::new()
    }
}

impl WorkspaceResolver {
    pub fn new() -> Self {
        let options = ResolveOptions {
            extensions: vec![
                ".ts".into(),
                ".tsx".into(),
                ".mts".into(),
                ".cts".into(),
                ".js".into(),
                ".jsx".into(),
                ".mjs".into(),
                ".cjs".into(),
                ".json".into(),
            ],
            extension_alias: vec![
                (".js".into(), vec![".ts".into(), ".tsx".into(), ".js".into()]),
                (".mjs".into(), vec![".mts".into(), ".mjs".into()]),
                (".cjs".into(), vec![".cts".into(), ".cjs".into()]),
            ],
            condition_names: vec![
                "types".into(),
                "import".into(),
                "require".into(),
                "node".into(),
                "default".into(),
            ],
            tsconfig: Some(TsconfigDiscovery::Auto),
            ..ResolveOptions::default()
        };
        Self { resolver: Resolver::new(options) }
    }

    /// Resolves `specifier` imported from `importer_path` (either a file or its containing directory).
    pub fn resolve(
        &self,
        importer_path: &Path,
        specifier: &str,
    ) -> Result<ResolvedModule, ResolveError> {
        let (importer_dir, importer_file) = if importer_path.is_dir() {
            (importer_path, importer_path.join("__tla_oxc_importer__.ts"))
        } else {
            (importer_path.parent().unwrap_or(importer_path), importer_path.to_path_buf())
        };

        match self.resolver.resolve_file(&importer_file, specifier) {
            Ok(resolution) => {
                let resolved_path = resolution.path().to_path_buf();
                if is_built_artifact(&resolved_path)
                    && let Some(remapped) = remap_built_path_to_source(&resolved_path)
                {
                    return Ok(ResolvedModule {
                        path: remapped,
                        kind: ResolutionKind::OutDirToRootDir,
                    });
                }
                Ok(ResolvedModule { path: resolved_path, kind: ResolutionKind::Direct })
            }
            Err(err) => {
                if let Some(remapped) = resolve_unbuilt_outdir_specifier(importer_dir, specifier) {
                    return Ok(ResolvedModule {
                        path: remapped,
                        kind: ResolutionKind::OutDirToRootDir,
                    });
                }
                Err(err)
            }
        }
    }
}

fn is_built_artifact(path: &Path) -> bool {
    let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
    if name.ends_with(".d.ts") || name.ends_with(".d.mts") || name.ends_with(".d.cts") {
        return true;
    }
    matches!(path.extension().and_then(|e| e.to_str()), Some("js" | "mjs" | "cjs"))
}

fn remap_built_path_to_source(built_path: &Path) -> Option<PathBuf> {
    let pkg_dir = find_nearest_tsconfig_dir(built_path.parent()?)?;
    let dirs = read_tsconfig_dirs(&pkg_dir.join("tsconfig.json"))?;
    let out_dir = pkg_dir.join(&dirs.out_dir);
    let rel = built_path.strip_prefix(&out_dir).ok()?;
    let stripped = strip_known_js_or_dts_ext(rel);
    let candidate_base = pkg_dir.join(&dirs.root_dir).join(stripped);
    probe_source_file(&candidate_base)
}

fn resolve_unbuilt_outdir_specifier(importer_dir: &Path, specifier: &str) -> Option<PathBuf> {
    // 1. Relative specifier like `./lib/value` or `../proto/lib/value`.
    if specifier.starts_with('.') {
        let joined = importer_dir.join(specifier);
        if let Some(pkg_dir) = find_nearest_tsconfig_dir_for_virtual_path(&joined)
            && let Some(dirs) = read_tsconfig_dirs(&pkg_dir.join("tsconfig.json"))
        {
            let out_dir = pkg_dir.join(&dirs.out_dir);
            if let Ok(rel) = joined.strip_prefix(&out_dir) {
                let candidate_base =
                    pkg_dir.join(&dirs.root_dir).join(strip_known_js_or_dts_ext(rel));
                if let Some(found) = probe_source_file(&candidate_base) {
                    return Some(found);
                }
            }
        }
        return None;
    }

    // 2. Bare package specifier like `@ws/proto/lib/value` or `@ws/proto`.
    let (pkg_name, subpath) = split_package_specifier(specifier)?;
    let pkg_dir = find_workspace_package_dir(importer_dir, pkg_name)?;
    let dirs = read_tsconfig_dirs(&pkg_dir.join("tsconfig.json"))?;

    if let Some(sub) = subpath {
        let sub_path = Path::new(sub);
        let out_prefix = Path::new(&dirs.out_dir);
        if let Ok(rel) = sub_path.strip_prefix(out_prefix) {
            let candidate_base = pkg_dir.join(&dirs.root_dir).join(strip_known_js_or_dts_ext(rel));
            if let Some(found) = probe_source_file(&candidate_base) {
                return Some(found);
            }
        }
    } else if let Some(main_rel) = read_package_main(&pkg_dir) {
        let main_path = Path::new(&main_rel);
        let out_prefix = Path::new(&dirs.out_dir);
        if let Ok(rel) = main_path.strip_prefix(out_prefix) {
            let candidate_base = pkg_dir.join(&dirs.root_dir).join(strip_known_js_or_dts_ext(rel));
            if let Some(found) = probe_source_file(&candidate_base) {
                return Some(found);
            }
        }
    }

    None
}

fn split_package_specifier(specifier: &str) -> Option<(&str, Option<&str>)> {
    if let Some(rest) = specifier.strip_prefix('@') {
        let mut parts = rest.splitn(3, '/');
        let scope = parts.next()?;
        let name = parts.next()?;
        let pkg_len = 1 + scope.len() + 1 + name.len();
        let pkg = specifier.get(..pkg_len)?;
        let subpath = parts.next().filter(|s| !s.is_empty());
        Some((pkg, subpath))
    } else {
        let mut parts = specifier.splitn(2, '/');
        let pkg = parts.next()?;
        let subpath = parts.next().filter(|s| !s.is_empty());
        Some((pkg, subpath))
    }
}

fn find_workspace_package_dir(importer_dir: &Path, pkg_name: &str) -> Option<PathBuf> {
    // Search `node_modules/<pkg_name>` walking up.
    for ancestor in importer_dir.ancestors() {
        let nm_candidate = ancestor.join("node_modules").join(pkg_name);
        if nm_candidate.join("package.json").is_file() {
            return Some(nm_candidate.canonicalize().unwrap_or(nm_candidate));
        }

        // Also inspect `tsconfig.json` `references` in this directory.
        let tsconfig = ancestor.join("tsconfig.json");
        if tsconfig.is_file()
            && let Some(found) = find_package_in_tsconfig_references(&tsconfig, pkg_name)
        {
            return Some(found);
        }
    }
    None
}

fn find_package_in_tsconfig_references(tsconfig_path: &Path, pkg_name: &str) -> Option<PathBuf> {
    let text = fs::read_to_string(tsconfig_path).ok()?;
    let json = parse_jsonc(&text)?;
    let refs = json.get("references")?.as_array()?;
    let base_dir = tsconfig_path.parent()?;
    for entry in refs {
        let Some(ref_path) = entry.get("path").and_then(Value::as_str) else {
            continue;
        };
        let resolved_ref = base_dir.join(ref_path);
        let ref_dir = if resolved_ref.is_file() {
            resolved_ref.parent()?.to_path_buf()
        } else {
            resolved_ref
        };
        if read_package_name(&ref_dir).as_deref() == Some(pkg_name) {
            return Some(ref_dir.canonicalize().unwrap_or(ref_dir));
        }
    }
    None
}

fn read_package_name(pkg_dir: &Path) -> Option<String> {
    let text = fs::read_to_string(pkg_dir.join("package.json")).ok()?;
    let json: Value = serde_json::from_str(&text).ok()?;
    json.get("name").and_then(Value::as_str).map(str::to_owned)
}

fn read_package_main(pkg_dir: &Path) -> Option<String> {
    let text = fs::read_to_string(pkg_dir.join("package.json")).ok()?;
    let json: Value = serde_json::from_str(&text).ok()?;
    json.get("main").and_then(Value::as_str).map(|s| s.trim_start_matches("./").to_owned())
}

#[derive(Debug, Clone)]
struct TsconfigDirs {
    root_dir: String,
    out_dir: String,
}

fn read_tsconfig_dirs(tsconfig_path: &Path) -> Option<TsconfigDirs> {
    let (root_dir, out_dir) = read_tsconfig_dirs_recursive(tsconfig_path, 0)?;
    Some(TsconfigDirs {
        root_dir: normalize_rel_dir(&root_dir?),
        out_dir: normalize_rel_dir(&out_dir?),
    })
}

fn read_tsconfig_dirs_recursive(
    tsconfig_path: &Path,
    depth: usize,
) -> Option<(Option<String>, Option<String>)> {
    if depth > 8 || !tsconfig_path.is_file() {
        return None;
    }
    let text = fs::read_to_string(tsconfig_path).ok()?;
    let json = parse_jsonc(&text)?;
    let compiler_options = json.get("compilerOptions");

    let mut root_dir = compiler_options
        .and_then(|co| co.get("rootDir"))
        .and_then(Value::as_str)
        .map(str::to_owned);
    let mut out_dir =
        compiler_options.and_then(|co| co.get("outDir")).and_then(Value::as_str).map(str::to_owned);

    if (root_dir.is_none() || out_dir.is_none())
        && let Some(extends) = json.get("extends").and_then(Value::as_str)
        && let Some(base_dir) = tsconfig_path.parent()
    {
        let mut parent_path = base_dir.join(extends);
        if !parent_path.is_file() && parent_path.extension().is_none() {
            parent_path.set_extension("json");
        }
        if let Some((parent_root, parent_out)) =
            read_tsconfig_dirs_recursive(&parent_path, depth + 1)
        {
            if root_dir.is_none() {
                root_dir = parent_root;
            }
            if out_dir.is_none() {
                out_dir = parent_out;
            }
        }
    }

    Some((root_dir, out_dir))
}

fn normalize_rel_dir(dir: &str) -> String {
    dir.trim_start_matches("./").trim_end_matches('/').to_owned()
}

fn find_nearest_tsconfig_dir(start: &Path) -> Option<PathBuf> {
    for ancestor in start.ancestors() {
        if ancestor.join("tsconfig.json").is_file() {
            return Some(ancestor.to_path_buf());
        }
    }
    None
}

fn find_nearest_tsconfig_dir_for_virtual_path(virtual_path: &Path) -> Option<PathBuf> {
    let mut current = virtual_path;
    while let Some(parent) = current.parent() {
        if parent.join("tsconfig.json").is_file() {
            return Some(parent.to_path_buf());
        }
        current = parent;
    }
    None
}

fn strip_known_js_or_dts_ext(path: &Path) -> PathBuf {
    let path_str = path.to_string_lossy();
    for suffix in [".d.ts", ".d.mts", ".d.cts", ".js", ".mjs", ".cjs"] {
        if let Some(stripped) = path_str.strip_suffix(suffix) {
            return PathBuf::from(stripped);
        }
    }
    path.to_path_buf()
}

fn probe_source_file(base: &Path) -> Option<PathBuf> {
    if base.is_file() {
        return Some(base.to_path_buf());
    }
    let base_str = base.to_string_lossy();
    for ext in SOURCE_EXTENSIONS {
        let candidate = PathBuf::from(format!("{base_str}{ext}"));
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    for index_name in ["index.ts", "index.tsx", "index.mts", "index.cts"] {
        let candidate = base.join(index_name);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    None
}

/// Minimal JSONC parser (strips `//` and `/* */` comments and trailing commas) for `tsconfig.json`.
fn parse_jsonc(input: &str) -> Option<Value> {
    let mut stripped = Vec::with_capacity(input.len());
    let bytes = input.as_bytes();
    let mut idx = 0usize;
    let mut in_string = false;
    let mut escaped = false;

    while idx < bytes.len() {
        let byte = bytes[idx];
        if in_string {
            stripped.push(byte);
            if escaped {
                escaped = false;
            } else if byte == b'\\' {
                escaped = true;
            } else if byte == b'"' {
                in_string = false;
            }
            idx += 1;
            continue;
        }
        if byte == b'"' {
            in_string = true;
            stripped.push(b'"');
            idx += 1;
            continue;
        }
        if byte == b'/' && idx + 1 < bytes.len() && bytes[idx + 1] == b'/' {
            idx += 2;
            while idx < bytes.len() && bytes[idx] != b'\n' {
                idx += 1;
            }
            continue;
        }
        if byte == b'/' && idx + 1 < bytes.len() && bytes[idx + 1] == b'*' {
            idx += 2;
            while idx + 1 < bytes.len() && !(bytes[idx] == b'*' && bytes[idx + 1] == b'/') {
                idx += 1;
            }
            idx = (idx + 2).min(bytes.len());
            continue;
        }
        stripped.push(byte);
        idx += 1;
    }

    let stripped = String::from_utf8(stripped).ok()?;
    // Remove trailing commas before `}` or `]`.
    let cleaned = remove_trailing_commas(&stripped);
    serde_json::from_str(&cleaned).ok()
}

fn remove_trailing_commas(input: &str) -> String {
    let mut out = String::with_capacity(input.len());
    let chars: Vec<char> = input.chars().collect();
    let mut idx = 0usize;
    let mut in_string = false;
    let mut escaped = false;

    while idx < chars.len() {
        let ch = chars[idx];
        if in_string {
            out.push(ch);
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_string = false;
            }
            idx += 1;
            continue;
        }
        if ch == '"' {
            in_string = true;
            out.push(ch);
            idx += 1;
            continue;
        }
        if ch == ',' {
            let mut lookahead = idx + 1;
            while lookahead < chars.len() && chars[lookahead].is_whitespace() {
                lookahead += 1;
            }
            if lookahead < chars.len() && matches!(chars[lookahead], '}' | ']') {
                idx += 1;
                continue;
            }
        }
        out.push(ch);
        idx += 1;
    }
    out
}
