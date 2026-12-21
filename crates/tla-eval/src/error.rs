use std::fmt;

/// Typed diagnostic returned when a TypeScript file or export uses a feature
/// that `tla-eval` cannot lower or execute soundly.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EvalUnsupported {
    pub path: String,
    pub feature: String,
    pub detail: String,
    pub line: u32,
    pub column: u32,
}

impl fmt::Display for EvalUnsupported {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.line > 0 {
            write!(
                formatter,
                "{}:{}:{}: unsupported {}: {}",
                self.path, self.line, self.column, self.feature, self.detail
            )
        } else {
            write!(formatter, "{}: unsupported {}: {}", self.path, self.feature, self.detail)
        }
    }
}

impl std::error::Error for EvalUnsupported {}

/// Errors produced when parsing, lowering, or initializing a TypeScript model.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EvalError {
    Io { path: String, message: String },
    Parse { path: String, diagnostics: Vec<String> },
    Unsupported(EvalUnsupported),
    SkippedWithFailOnSkip { path: String, skipped: Vec<EvalUnsupported> },
    Runtime { message: String },
}

impl fmt::Display for EvalError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io { path, message } => write!(formatter, "failed to read {path}: {message}"),
            Self::Parse { path, diagnostics } => {
                write!(formatter, "parse error in {path}: {}", diagnostics.join("; "))
            }
            Self::Unsupported(diag) => write!(formatter, "{diag}"),
            Self::SkippedWithFailOnSkip { path, skipped } => {
                writeln!(
                    formatter,
                    "{path}: skipped {} unsupported item(s) with -failOnSkip:",
                    skipped.len()
                )?;
                for item in skipped {
                    writeln!(formatter, "  - {item}")?;
                }
                Ok(())
            }
            Self::Runtime { message } => write!(formatter, "evaluation error: {message}"),
        }
    }
}

impl std::error::Error for EvalError {}
