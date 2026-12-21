use std::path::Path;

use oxc::allocator::Allocator;
use oxc::codegen::Codegen;
use oxc::parser::Parser;
use oxc::semantic::SemanticBuilder;
use oxc::span::SourceType;
use oxc::transformer::{JsxOptions, JsxRuntime, TransformOptions, Transformer, TypeScriptOptions};

use crate::extract::FrontendDiagnostic;

/// JSX lowering mode for `-transpile`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JsxMode {
    /// Leave JSX syntax intact (for non-JSX or downstream custom JSX handlers).
    Preserve,
    /// Lower JSX using classic factory calls (e.g. `React.createElement` or `$tlaTsJsx`).
    ReactClassic { pragma: Option<String>, pragma_frag: Option<String> },
    /// Lower JSX using the automatic `jsx-runtime` transform.
    ReactAutomatic { import_source: Option<String> },
}

#[derive(Debug, Clone)]
pub struct TranspileOptions {
    pub jsx: JsxMode,
    pub only_remove_type_imports: bool,
}

impl Default for TranspileOptions {
    fn default() -> Self {
        Self {
            jsx: JsxMode::ReactClassic { pragma: None, pragma_frag: None },
            only_remove_type_imports: false,
        }
    }
}

#[derive(Debug, Clone)]
pub struct TranspileOutput {
    pub code: String,
    pub diagnostics: Vec<FrontendDiagnostic>,
}

/// Lowers TypeScript/TSX to JavaScript via `oxc_transformer` + `oxc_codegen`:
/// strips types, lowers `enum`, constructor parameter properties, and JSX.
pub fn transpile_source(path: &Path, source: &str, options: &TranspileOptions) -> TranspileOutput {
    let source_type = SourceType::from_path(path).unwrap_or_else(|_| SourceType::tsx());
    let allocator = Allocator::default();
    let parser_ret = Parser::new(&allocator, source, source_type).parse();

    let mut diagnostics = Vec::new();
    for err in &parser_ret.diagnostics {
        diagnostics.push(FrontendDiagnostic {
            phase: "parse".to_owned(),
            message: err.to_string(),
            line: 0,
            column: 0,
        });
    }

    let mut program = parser_ret.program;
    let semantic_ret = SemanticBuilder::new().with_enum_eval(true).build(&program);
    let scoping = semantic_ret.semantic.into_scoping();

    let transform_options = TransformOptions {
        typescript: TypeScriptOptions {
            only_remove_type_imports: options.only_remove_type_imports,
            ..TypeScriptOptions::default()
        },
        jsx: match &options.jsx {
            JsxMode::Preserve => JsxOptions::disable(),
            JsxMode::ReactClassic { pragma, pragma_frag } => {
                let mut jsx = JsxOptions::enable();
                jsx.runtime = JsxRuntime::Classic;
                jsx.pragma.clone_from(pragma);
                jsx.pragma_frag.clone_from(pragma_frag);
                jsx
            }
            JsxMode::ReactAutomatic { import_source } => {
                let mut jsx = JsxOptions::enable();
                jsx.runtime = JsxRuntime::Automatic;
                jsx.import_source.clone_from(import_source);
                jsx
            }
        },
        ..TransformOptions::default()
    };

    let transform_ret = Transformer::new(&allocator, path, &transform_options)
        .build_with_scoping(scoping, &mut program);

    for err in &transform_ret.diagnostics {
        diagnostics.push(FrontendDiagnostic {
            phase: "transform".to_owned(),
            message: err.to_string(),
            line: 0,
            column: 0,
        });
    }

    let codegen = Codegen::new().build(&program);
    TranspileOutput { code: codegen.code, diagnostics }
}
