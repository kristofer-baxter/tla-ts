use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

use oxc::allocator::Allocator;
use oxc::ast::ast::{ImportDeclaration, ImportDeclarationSpecifier, Statement};
use oxc::parser::Parser;
use oxc::span::{SourceType, Span};

use crate::extract::LineIndex;
use crate::resolve::WorkspaceResolver;

/// Controls how `discover_module_graph` handles circular value imports.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CyclePolicy {
    /// Abort discovery immediately with `GraphError::ImportCycle`.
    Error,
    /// Record the cycle as an `UnresolvedImport` and continue discovering remaining edges.
    Record,
}

/// One syntax diagnostic produced while parsing a module during graph discovery.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseDiagnostic {
    pub line: u32,
    pub column: u32,
    pub message: String,
}

/// Classification of an import edge that could not be lowered as a source module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UnresolvedImportKind {
    NonSource { target: PathBuf },
    Cycle { cycle: String },
    ResolveFailed { message: String },
}

/// An import edge recorded during module-graph discovery when it cannot be lowered.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnresolvedImport {
    pub path: String,
    pub specifier: String,
    pub kind: UnresolvedImportKind,
    pub line: u32,
    pub column: u32,
}

/// Fatal error encountered while discovering a TypeScript/JavaScript module graph.
#[derive(Debug)]
pub enum GraphError {
    Io { path: PathBuf, display_path: String, source: std::io::Error },
    Parse { path: PathBuf, display_path: String, diagnostics: Vec<ParseDiagnostic> },
    ImportCycle(UnresolvedImport),
}

/// A single source module discovered from an entry file.
#[derive(Debug, Clone)]
pub struct DiscoveredModule {
    pub path: PathBuf,
    pub display_path: String,
    pub source: String,
    pub resolved_specifiers: HashMap<String, PathBuf>,
    pub value_targets: HashSet<PathBuf>,
    pub is_value_reached: bool,
}

/// Discovered dependency graph sorted in topological post-order (dependencies before entry).
#[derive(Debug, Clone)]
pub struct ModuleGraph {
    pub modules: Vec<DiscoveredModule>,
    pub entry_path: PathBuf,
    pub unresolved: Vec<UnresolvedImport>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum VisitState {
    Visiting,
    VisitedTypeOnly,
    VisitedValue,
}

struct GraphDiscovery<'a> {
    resolver: &'a WorkspaceResolver,
    cycle_policy: CyclePolicy,
    visit_state: HashMap<PathBuf, VisitState>,
    visit_stack: Vec<PathBuf>,
    modules: Vec<DiscoveredModule>,
    unresolved: Vec<UnresolvedImport>,
}

/// Returns `true` when `path` is a TypeScript declaration file (`.d.ts`, `.d.mts`, `.d.cts`).
#[must_use]
pub fn is_declaration_file(path: &Path) -> bool {
    let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
    name.ends_with(".d.ts") || name.ends_with(".d.mts") || name.ends_with(".d.cts")
}

/// Returns `true` when `path` is a TypeScript or JavaScript source file eligible for lowering.
#[must_use]
pub fn is_lowerable_source_file(path: &Path) -> bool {
    if is_declaration_file(path) {
        return false;
    }
    matches!(
        path.extension().and_then(|ext| ext.to_str()),
        Some("ts" | "tsx" | "mts" | "cts" | "js" | "jsx" | "mjs" | "cjs")
    )
}

/// Returns `true` when an `import` declaration carries only type-level bindings.
#[must_use]
pub fn is_type_only_import(import_decl: &ImportDeclaration<'_>) -> bool {
    import_decl.import_kind.is_type()
        || import_decl.specifiers.as_ref().is_some_and(|specs| {
            !specs.is_empty()
                && specs.iter().all(|spec| match spec {
                    ImportDeclarationSpecifier::ImportSpecifier(named) => {
                        named.import_kind.is_type()
                    }
                    _ => false,
                })
        })
}

/// Formats an import cycle from `stack` ending back at `target` using file names.
#[must_use]
pub fn format_cycle(stack: &[PathBuf], target: &Path) -> String {
    let start = stack.iter().position(|p| p == target).unwrap_or(0);
    let mut parts: Vec<String> = stack[start..]
        .iter()
        .map(|p| {
            p.file_name()
                .and_then(|n| n.to_str())
                .map_or_else(|| p.to_string_lossy().into_owned(), str::to_owned)
        })
        .collect();
    parts.push(
        target
            .file_name()
            .and_then(|n| n.to_str())
            .map_or_else(|| target.to_string_lossy().into_owned(), str::to_owned),
    );
    parts.join(" -> ")
}

fn canonicalize_or_keep(path: &Path) -> PathBuf {
    std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}

/// Recursively discovers all local and workspace modules reachable from `entry_path`
/// and returns them sorted in topological post-order.
pub fn discover_module_graph(
    entry_path: &Path,
    cycle_policy: CyclePolicy,
) -> Result<ModuleGraph, GraphError> {
    let canonical_entry = canonicalize_or_keep(entry_path);
    let display_entry = entry_path.to_string_lossy().into_owned();
    let resolver = WorkspaceResolver::new();
    let mut discovery = GraphDiscovery {
        resolver: &resolver,
        cycle_policy,
        visit_state: HashMap::new(),
        visit_stack: Vec::new(),
        modules: Vec::new(),
        unresolved: Vec::new(),
    };

    visit_module(&canonical_entry, &display_entry, true, &mut discovery)?;

    Ok(ModuleGraph {
        modules: sort_modules_post_order(discovery.modules, &canonical_entry),
        entry_path: canonical_entry,
        unresolved: discovery.unresolved,
    })
}

fn post_order_visit(
    path: &Path,
    by_path: &HashMap<PathBuf, (usize, DiscoveredModule)>,
    visited: &mut HashSet<PathBuf>,
    order: &mut Vec<PathBuf>,
) {
    if !visited.insert(path.to_path_buf()) {
        return;
    }
    if let Some((_, module)) = by_path.get(path) {
        let mut deps: Vec<(usize, PathBuf)> = module
            .value_targets
            .iter()
            .filter_map(|target| {
                let (idx, _) = by_path.get(target)?;
                Some((*idx, target.clone()))
            })
            .collect();
        deps.sort_by_key(|(idx, _)| *idx);
        deps.dedup_by(|a, b| a.1 == b.1);
        for (_, dep_path) in deps {
            post_order_visit(&dep_path, by_path, visited, order);
        }
    }
    order.push(path.to_path_buf());
}

/// Sorts `modules` in post-order so value dependencies appear before dependents,
/// with `entry_path` placed last.
#[must_use]
pub fn sort_modules_post_order(
    modules: Vec<DiscoveredModule>,
    entry_path: &Path,
) -> Vec<DiscoveredModule> {
    let mut by_path: HashMap<PathBuf, (usize, DiscoveredModule)> = modules
        .into_iter()
        .enumerate()
        .map(|(idx, module)| (module.path.clone(), (idx, module)))
        .collect();
    let mut visited = HashSet::with_capacity(by_path.len());
    let mut order = Vec::with_capacity(by_path.len());

    if by_path.contains_key(entry_path) {
        post_order_visit(entry_path, &by_path, &mut visited, &mut order);
    }

    let mut remaining: Vec<(usize, PathBuf)> = by_path
        .iter()
        .filter(|(path, _)| !visited.contains(*path))
        .map(|(path, (idx, _))| (*idx, path.clone()))
        .collect();
    remaining.sort_by_key(|(idx, _)| *idx);
    if !remaining.is_empty() {
        let entry = order.pop();
        for (_, path) in remaining {
            post_order_visit(&path, &by_path, &mut visited, &mut order);
        }
        if let Some(entry_p) = entry {
            order.push(entry_p);
        }
    }

    order.into_iter().filter_map(|path| by_path.remove(&path).map(|(_, module)| module)).collect()
}

fn collect_import_edges(program_body: &[Statement<'_>]) -> Vec<(String, Span, bool)> {
    let mut edges = Vec::new();
    for stmt in program_body {
        match stmt {
            Statement::ImportDeclaration(import_decl) => {
                edges.push((
                    import_decl.source.value.as_str().to_owned(),
                    import_decl.span,
                    is_type_only_import(import_decl),
                ));
            }
            Statement::ExportFromDeclaration(export_from) => {
                let is_type_only = export_from.export_kind.is_type()
                    || (!export_from.specifiers.is_empty()
                        && export_from.specifiers.iter().all(|spec| spec.export_kind.is_type()));
                edges.push((
                    export_from.source.value.as_str().to_owned(),
                    export_from.span,
                    is_type_only,
                ));
            }
            Statement::ExportAllDeclaration(export_all) => {
                edges.push((
                    export_all.source.value.as_str().to_owned(),
                    export_all.span,
                    export_all.export_kind.is_type(),
                ));
            }
            _ => {}
        }
    }
    edges
}

fn visit_module(
    path: &Path,
    display_path: &str,
    is_value_reached: bool,
    discovery: &mut GraphDiscovery<'_>,
) -> Result<(), GraphError> {
    let previous_state = discovery.visit_state.get(path).copied();
    match previous_state {
        Some(VisitState::VisitedValue) => return Ok(()),
        Some(VisitState::VisitedTypeOnly) if !is_value_reached => return Ok(()),
        _ => {}
    }

    let source = std::fs::read_to_string(path).map_err(|source| GraphError::Io {
        path: path.to_path_buf(),
        display_path: display_path.to_owned(),
        source,
    })?;

    let source_type = SourceType::from_path(path).unwrap_or_else(|_| SourceType::tsx());
    let allocator = Allocator::default();
    let parser_ret = Parser::new(&allocator, &source, source_type).parse();
    let line_index = LineIndex::new(&source);
    if !parser_ret.diagnostics.is_empty() {
        let diagnostics = parser_ret
            .diagnostics
            .iter()
            .map(|err| {
                let offset = err.labels.first().map_or(0, oxc::diagnostics::LabeledSpan::offset);
                let (line, column) = line_index.line_col(offset as usize);
                ParseDiagnostic { line, column, message: err.to_string() }
            })
            .collect();
        return Err(GraphError::Parse {
            path: path.to_path_buf(),
            display_path: display_path.to_owned(),
            diagnostics,
        });
    }

    discovery.visit_state.insert(path.to_path_buf(), VisitState::Visiting);
    discovery.visit_stack.push(path.to_path_buf());

    let result = visit_module_edges(
        path,
        display_path,
        is_value_reached,
        &parser_ret.program.body,
        &line_index,
        discovery,
    );

    discovery.visit_stack.pop();
    let (resolved_specifiers, value_targets) = match result {
        Ok(resolved) => resolved,
        Err(err) => {
            if let Some(prev) = previous_state {
                discovery.visit_state.insert(path.to_path_buf(), prev);
            } else {
                discovery.visit_state.remove(path);
            }
            return Err(err);
        }
    };

    let new_state =
        if is_value_reached { VisitState::VisitedValue } else { VisitState::VisitedTypeOnly };
    discovery.visit_state.insert(path.to_path_buf(), new_state);

    if previous_state == Some(VisitState::VisitedTypeOnly) {
        if let Some(existing) = discovery.modules.iter_mut().find(|m| m.path == path) {
            existing.is_value_reached = true;
            existing.resolved_specifiers.extend(resolved_specifiers);
            existing.value_targets.extend(value_targets);
        }
    } else {
        discovery.modules.push(DiscoveredModule {
            path: path.to_path_buf(),
            display_path: display_path.to_owned(),
            source,
            resolved_specifiers,
            value_targets,
            is_value_reached,
        });
    }
    Ok(())
}

fn visit_module_edges(
    path: &Path,
    display_path: &str,
    is_value_reached: bool,
    program_body: &[Statement<'_>],
    line_index: &LineIndex,
    discovery: &mut GraphDiscovery<'_>,
) -> Result<(HashMap<String, PathBuf>, HashSet<PathBuf>), GraphError> {
    let edges = collect_import_edges(program_body);
    let mut resolved_specifiers = HashMap::new();
    let mut value_targets = HashSet::new();

    for (specifier, span, is_type_only) in edges {
        let edge_is_value = is_value_reached && !is_type_only;
        let (line, column) = line_index.line_col(span.start as usize);
        match discovery.resolver.resolve(path, &specifier) {
            Ok(resolution) => {
                let target = canonicalize_or_keep(&resolution.path);
                if !is_lowerable_source_file(&target) {
                    if edge_is_value {
                        discovery.unresolved.push(UnresolvedImport {
                            path: display_path.to_owned(),
                            specifier,
                            kind: UnresolvedImportKind::NonSource { target },
                            line,
                            column,
                        });
                    }
                    continue;
                }
                if discovery.visit_state.get(&target) == Some(&VisitState::Visiting) {
                    if !edge_is_value {
                        resolved_specifiers.insert(specifier, target);
                        continue;
                    }
                    let issue = UnresolvedImport {
                        path: display_path.to_owned(),
                        specifier,
                        kind: UnresolvedImportKind::Cycle {
                            cycle: format_cycle(&discovery.visit_stack, &target),
                        },
                        line,
                        column,
                    };
                    match discovery.cycle_policy {
                        CyclePolicy::Error => return Err(GraphError::ImportCycle(issue)),
                        CyclePolicy::Record => {
                            discovery.unresolved.push(issue);
                            continue;
                        }
                    }
                }
                let target_display = target.to_string_lossy().into_owned();
                if edge_is_value {
                    visit_module(&target, &target_display, true, discovery)?;
                    value_targets.insert(target.clone());
                    resolved_specifiers.insert(specifier, target);
                } else if visit_module(&target, &target_display, false, discovery).is_ok() {
                    resolved_specifiers.insert(specifier, target);
                }
            }
            Err(err) => {
                if edge_is_value {
                    discovery.unresolved.push(UnresolvedImport {
                        path: display_path.to_owned(),
                        specifier,
                        kind: UnresolvedImportKind::ResolveFailed { message: err.to_string() },
                        line,
                        column,
                    });
                }
            }
        }
    }

    Ok((resolved_specifiers, value_targets))
}
