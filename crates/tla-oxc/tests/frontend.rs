use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use tla_oxc::{
    DomainDescriptor, JsDocTagKind, JsxMode, ObjectFieldDescriptor, ResolutionKind, ScanOptions,
    TranspileOptions, WorkspaceResolver, extract_module_plan, scan_paths, transpile_source,
};

struct TempDirGuard {
    path: PathBuf,
}

impl TempDirGuard {
    fn new(prefix: &str) -> Self {
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let seq = COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("tla-oxc-test-{prefix}-{pid}-{seq}"));
        drop(fs::remove_dir_all(&path));
        fs::create_dir_all(&path).expect("create temp test dir");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        drop(fs::remove_dir_all(&self.path));
    }
}

const SAMPLE_MODEL_SOURCE: &str = r#"
import { helper } from "./helper";
import type { Config } from "./types";

let count: 0 | 1 | 2 = 0;
let active: boolean = false;
let tags: ReadonlyArray<string> = [];
let seen: Set<number> = new Set();
let index: Map<string, { id: number; ok?: boolean }> = new Map();

/**
 * @invariant count stays bounded
 * @always
 */
export function isBounded(): boolean {
    return count >= 0 && count <= 2;
}

/**
 * @fair
 * @throws RangeError
 */
export async function step(delta: 1 | 2, list: Array<number>): Promise<boolean> {
    return helper(delta, list);
}

/**
 * @eventually
 */
export const settled = (flag: boolean): boolean => flag || active;

function localCheck(val: string): boolean {
    return val.length > 0;
}

export { localCheck as checkName };
export { foo } from "./reexport";
export * from "./star";
"#;

#[test]
fn extracts_state_vars_domains_jsdoc_tags_and_module_edges() {
    let plan = extract_module_plan(Path::new("model.ts"), SAMPLE_MODEL_SOURCE);
    assert!(plan.diagnostics.is_empty(), "unexpected diagnostics: {:?}", plan.diagnostics);

    // State variables
    assert_eq!(plan.state_variables.len(), 5);
    assert_eq!(plan.state_variables[0].name, "count");
    assert_eq!(
        plan.state_variables[0].domain,
        Some(DomainDescriptor::Union {
            members: vec![
                DomainDescriptor::NumberLiteral { value: 0.0 },
                DomainDescriptor::NumberLiteral { value: 1.0 },
                DomainDescriptor::NumberLiteral { value: 2.0 },
            ],
        })
    );
    assert_eq!(plan.state_variables[1].name, "active");
    assert_eq!(plan.state_variables[1].domain, Some(DomainDescriptor::Boolean));
    assert_eq!(plan.state_variables[2].name, "tags");
    assert_eq!(
        plan.state_variables[2].domain,
        Some(DomainDescriptor::Array {
            element: Box::new(DomainDescriptor::String),
            readonly: true,
        })
    );
    assert_eq!(plan.state_variables[3].name, "seen");
    assert_eq!(
        plan.state_variables[3].domain,
        Some(DomainDescriptor::Set {
            element: Box::new(DomainDescriptor::Number),
            readonly: false,
        })
    );
    assert_eq!(plan.state_variables[4].name, "index");
    assert_eq!(
        plan.state_variables[4].domain,
        Some(DomainDescriptor::Map {
            key: Box::new(DomainDescriptor::String),
            value: Box::new(DomainDescriptor::Object {
                fields: vec![
                    ObjectFieldDescriptor {
                        name: "id".to_owned(),
                        domain: DomainDescriptor::Number,
                        optional: false,
                        readonly: false,
                    },
                    ObjectFieldDescriptor {
                        name: "ok".to_owned(),
                        domain: DomainDescriptor::Boolean,
                        optional: true,
                        readonly: false,
                    },
                ],
            }),
            readonly: false,
        })
    );

    // Exported functions & JSDoc tags
    assert_eq!(plan.exported_functions.len(), 4);

    let bounded = &plan.exported_functions[0];
    assert_eq!(bounded.name, "isBounded");
    assert!(!bounded.is_async);
    assert_eq!(bounded.tags.len(), 2);
    assert_eq!(bounded.tags[0].kind, JsDocTagKind::Invariant);
    assert_eq!(bounded.tags[0].detail.as_deref(), Some("count stays bounded"));
    assert_eq!(bounded.tags[1].kind, JsDocTagKind::Always);

    let step = &plan.exported_functions[1];
    assert_eq!(step.name, "step");
    assert!(step.is_async);
    assert_eq!(step.params.len(), 2);
    assert_eq!(step.params[0].name, "delta");
    assert_eq!(
        step.params[1].domain,
        Some(DomainDescriptor::Array {
            element: Box::new(DomainDescriptor::Number),
            readonly: false,
        })
    );
    assert_eq!(step.tags[0].kind, JsDocTagKind::Fair);
    assert_eq!(step.tags[1].kind, JsDocTagKind::Throws);
    assert_eq!(step.tags[1].detail.as_deref(), Some("RangeError"));

    let settled = &plan.exported_functions[2];
    assert_eq!(settled.name, "settled");
    assert_eq!(settled.tags.len(), 1);
    assert_eq!(settled.tags[0].kind, JsDocTagKind::Eventually);

    let check_name = &plan.exported_functions[3];
    assert_eq!(check_name.name, "checkName");
    assert_eq!(check_name.params.len(), 1);

    // Imports & exports
    assert_eq!(plan.imports.len(), 2);
    assert!(!plan.imports[0].is_type_only);
    assert_eq!(plan.imports[0].source, "./helper");
    assert!(plan.imports[1].is_type_only);
    assert_eq!(plan.imports[1].source, "./types");

    assert!(
        plan.exports
            .iter()
            .any(|edge| edge.name == "foo" && edge.source.as_deref() == Some("./reexport"))
    );
    assert!(
        plan.exports.iter().any(|edge| edge.is_star && edge.source.as_deref() == Some("./star"))
    );
}

#[test]
fn transpiles_types_enums_parameter_properties_and_jsx() {
    let worker_source = r"
export enum Status {
    Idle = 0,
    Busy = 1,
}

export class Worker {
    constructor(public readonly id: number, private label: string) {}
    getLabel(): string {
        return `${this.id}:${this.label}`;
    }
}
";

    let out = transpile_source(Path::new("worker.ts"), worker_source, &TranspileOptions::default());
    assert!(out.diagnostics.is_empty(), "unexpected transpile diagnostics: {:?}", out.diagnostics);
    assert!(!out.code.contains(": number"), "types should be stripped: {}", out.code);
    assert!(!out.code.contains(": string"), "types should be stripped: {}", out.code);
    assert!(
        out.code.contains("Status[Status[\"Idle\"] = 0] = \"Idle\""),
        "enum should be lowered: {}",
        out.code
    );
    assert!(out.code.contains("this.id = id"), "param property should be lowered: {}", out.code);
    assert!(
        out.code.contains("this.label = label"),
        "param property should be lowered: {}",
        out.code
    );

    let badge_source = r#"
export function Badge(props: { label: string }) {
    return <><span className="badge">{props.label}</span></>;
}
"#;

    let classic = transpile_source(
        Path::new("Badge.tsx"),
        badge_source,
        &TranspileOptions {
            jsx: JsxMode::ReactClassic {
                pragma: Some("$tlaTsJsx".to_owned()),
                pragma_frag: Some("$tlaTsJsxFragment".to_owned()),
            },
            only_remove_type_imports: false,
        },
    );
    assert_eq!(classic.diagnostics, []);
    assert!(
        classic.code.contains("$tlaTsJsx"),
        "expected custom JSX pragma in output: {}",
        classic.code
    );
    assert!(
        classic.code.contains("$tlaTsJsxFragment"),
        "expected custom JSX fragment pragma in output: {}",
        classic.code
    );

    let preserved = transpile_source(
        Path::new("Badge.tsx"),
        badge_source,
        &TranspileOptions { jsx: JsxMode::Preserve, only_remove_type_imports: false },
    );
    assert_eq!(preserved.diagnostics, []);
    assert!(
        preserved.code.contains("<span"),
        "expected preserved JSX in output: {}",
        preserved.code
    );
}

#[test]
fn resolves_tsconfig_paths_extends_and_fusion_outdir_to_rootdir() {
    let tmp = TempDirGuard::new("resolver");
    let root = tmp.path();

    // Base tsconfig with shared options.
    fs::write(
        root.join("tsconfig.base.json"),
        r#"{
  "compilerOptions": {
    "rootDir": "src",
    "outDir": "lib",
    "baseUrl": ".",
    "paths": {
      "@shared/*": ["packages/shared/src/*"]
    }
  }
}"#,
    )
    .expect("write base tsconfig");

    // Shared package for `paths` + `extends` test.
    let shared_src = root.join("packages/shared/src");
    fs::create_dir_all(&shared_src).expect("create shared src");
    let shared_math = shared_src.join("math.ts");
    fs::write(&shared_math, "export const add = (a: number, b: number) => a + b;\n")
        .expect("write math.ts");

    // Referenced `@ws/proto` package: `rootDir: "src"`, `outDir: "lib"`, NO built `lib/` directory!
    let proto_dir = root.join("packages/proto");
    fs::create_dir_all(proto_dir.join("src")).expect("create proto src");
    fs::write(
        proto_dir.join("package.json"),
        r#"{ "name": "@ws/proto", "version": "1.0.0", "main": "lib/index.js" }"#,
    )
    .expect("write proto package.json");
    fs::write(proto_dir.join("tsconfig.json"), r#"{ "extends": "../../tsconfig.base.json" }"#)
        .expect("write proto tsconfig.json");
    let proto_value = proto_dir.join("src/value.ts");
    fs::write(&proto_value, "export function doubleValue(x: 1 | 2): number { return x * 2; }\n")
        .expect("write proto src/value.ts");

    // Entry app package referencing `../proto` and extending `tsconfig.base.json`.
    let app_dir = root.join("packages/app");
    fs::create_dir_all(app_dir.join("src")).expect("create app src");
    fs::write(
        app_dir.join("tsconfig.json"),
        r#"{
  "extends": "../../tsconfig.base.json",
  "compilerOptions": {
    "baseUrl": "../..",
    "paths": {
      "@shared/*": ["packages/shared/src/*"]
    }
  },
  "references": [{ "path": "../proto" }]
}"#,
    )
    .expect("write app tsconfig.json");

    let resolver = WorkspaceResolver::new();

    // 1. `tsconfig.json` `paths` + `extends` resolution.
    let shared_res = resolver
        .resolve(&app_dir.join("src"), "@shared/math")
        .expect("resolve @shared/math via tsconfig paths");
    assert_eq!(shared_res.kind, ResolutionKind::Direct);
    assert_eq!(
        shared_res.path.canonicalize().expect("canon"),
        shared_math.canonicalize().expect("canon")
    );

    // 2. Fusion-style unbuilt `@ws/proto/lib/value` -> `packages/proto/src/value.ts`.
    let proto_res = resolver
        .resolve(&app_dir.join("src"), "@ws/proto/lib/value")
        .expect("resolve unbuilt @ws/proto/lib/value via outDir -> rootDir");
    assert_eq!(proto_res.kind, ResolutionKind::OutDirToRootDir);
    assert_eq!(
        proto_res.path.canonicalize().expect("canon"),
        proto_value.canonicalize().expect("canon")
    );
}

#[test]
fn scans_directory_in_parallel_and_skips_dts_by_default() {
    let tmp = TempDirGuard::new("scan");
    let root = tmp.path();

    fs::write(root.join("a.ts"), "let x: number = 0;\nexport function inc(): void { x += 1; }\n")
        .expect("write a.ts");
    fs::write(root.join("b.tsx"), "export const App = () => <div />;\n").expect("write b.tsx");
    fs::write(root.join("types.d.ts"), "export declare const Z: number;\n")
        .expect("write types.d.ts");

    let summary = scan_paths(&[root.to_path_buf()], &ScanOptions { include_dts: false });
    assert_eq!(summary.files_scanned, 2);
    assert_eq!(summary.total_state_variables, 1);
    assert_eq!(summary.total_exported_functions, 2);
    assert_eq!(summary.total_diagnostics, 0);

    let with_dts = scan_paths(&[root.to_path_buf()], &ScanOptions { include_dts: true });
    assert_eq!(with_dts.files_scanned, 3);
}

#[test]
fn extracts_hoisted_local_functions_exported_before_declaration() {
    let source = r"
export { localCheck as checkName };
export default localCheck;

/**
 * @invariant hoisted check
 */
function localCheck(val: string): boolean {
    return val.length > 0;
}
";

    let plan = extract_module_plan(Path::new("hoisted.ts"), source);
    assert!(plan.diagnostics.is_empty(), "unexpected diagnostics: {:?}", plan.diagnostics);
    assert_eq!(plan.exported_functions.len(), 2);

    let named = &plan.exported_functions[0];
    assert_eq!(named.name, "checkName");
    assert!(!named.is_default);
    assert_eq!(named.params.len(), 1);
    assert_eq!(named.params[0].name, "val");
    assert_eq!(named.tags.len(), 1);
    assert_eq!(named.tags[0].kind, JsDocTagKind::Invariant);

    let default_export = &plan.exported_functions[1];
    assert_eq!(default_export.name, "localCheck");
    assert!(default_export.is_default);
    assert_eq!(default_export.params.len(), 1);
    assert_eq!(default_export.params[0].name, "val");
    assert_eq!(default_export.tags.len(), 1);
    assert_eq!(default_export.tags[0].kind, JsDocTagKind::Invariant);
}

#[test]
fn resolves_non_ascii_utf8_tsconfig_paths_and_references() {
    let tmp = TempDirGuard::new("resolver-utf8");
    let root = tmp.path();

    let shared_src = root.join("packages/café/src");
    fs::create_dir_all(&shared_src).expect("create utf8 shared src");
    let shared_mod = shared_src.join("módulo.ts");
    fs::write(&shared_mod, "export const ok = true;\n").expect("write módulo.ts");

    let proto_dir = root.join("packages/日本語-proto");
    fs::create_dir_all(proto_dir.join("src")).expect("create utf8 proto src");
    fs::write(
        proto_dir.join("package.json"),
        r#"{ "name": "@ws/日本語-proto", "version": "1.0.0", "main": "lib/index.js" }"#,
    )
    .expect("write utf8 proto package.json");
    fs::write(
        proto_dir.join("tsconfig.json"),
        r#"{
  // UTF-8 comment: 日本語
  "compilerOptions": {
    "rootDir": "src",
    "outDir": "lib",
  },
}"#,
    )
    .expect("write utf8 proto tsconfig.json");
    let proto_value = proto_dir.join("src/値.ts");
    fs::write(&proto_value, "export const val = 42;\n").expect("write 値.ts");

    let app_dir = root.join("packages/app");
    fs::create_dir_all(app_dir.join("src")).expect("create app src");
    fs::write(
        app_dir.join("tsconfig.json"),
        r#"{
  /* café block comment */
  "compilerOptions": {
    "baseUrl": "../..",
    "paths": {
      "@café/*": ["packages/café/src/*"],
    },
  },
  "references": [{ "path": "../日本語-proto" }],
}"#,
    )
    .expect("write utf8 app tsconfig.json");

    let resolver = WorkspaceResolver::new();

    let shared_res = resolver
        .resolve(&app_dir.join("src"), "@café/módulo")
        .expect("resolve @café/módulo via UTF-8 tsconfig paths");
    assert_eq!(shared_res.kind, ResolutionKind::Direct);
    assert_eq!(
        shared_res.path.canonicalize().expect("canon"),
        shared_mod.canonicalize().expect("canon")
    );

    let proto_res = resolver
        .resolve(&app_dir.join("src"), "@ws/日本語-proto/lib/値")
        .expect("resolve @ws/日本語-proto/lib/値 via UTF-8 tsconfig references");
    assert_eq!(proto_res.kind, ResolutionKind::OutDirToRootDir);
    assert_eq!(
        proto_res.path.canonicalize().expect("canon"),
        proto_value.canonicalize().expect("canon")
    );
}

#[test]
fn extracts_reexported_and_default_exported_declarations() {
    let source = r"
export function f(a: number): number {
    return a + 1;
}
export { f as g };
export const h = (): number => 1;
export default h;
";
    let plan = extract_module_plan(Path::new("reexport.ts"), source);
    assert!(plan.diagnostics.is_empty(), "diagnostics: {:?}", plan.diagnostics);

    let names: Vec<(&str, bool)> = plan
        .exported_functions
        .iter()
        .map(|fn_plan| (fn_plan.name.as_str(), fn_plan.is_default))
        .collect();
    assert_eq!(names, vec![("f", false), ("g", false), ("h", false), ("h", true)]);
}
