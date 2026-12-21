use std::fmt;
use std::path::PathBuf;

/// Errors produced when lowering or evaluating a TypeScript module in `tla-heap`.
#[derive(Debug)]
pub enum HeapError {
    Io { path: PathBuf, source: std::io::Error },
    Parse { path: PathBuf, message: String },
    Unsupported { feature: String, detail: String },
    SkippedWithFailOnSkip(Vec<String>),
    Domain { name: String, reason: String },
    Runtime { message: String },
}

impl fmt::Display for HeapError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io { path, source } => {
                write!(formatter, "failed to read {}: {source}", path.display())
            }
            Self::Parse { path, message } => {
                write!(formatter, "failed to parse {}: {message}", path.display())
            }
            Self::Unsupported { feature, detail } => {
                write!(formatter, "unsupported {feature}: {detail}")
            }
            Self::SkippedWithFailOnSkip(skipped) => {
                writeln!(
                    formatter,
                    "skipped {} unsupported item(s) with -failOnSkip:",
                    skipped.len()
                )?;
                for item in skipped {
                    writeln!(formatter, "  - {item}")?;
                }
                Ok(())
            }
            Self::Domain { name, reason } => {
                write!(formatter, "cannot resolve domain for {name}: {reason}")
            }
            Self::Runtime { message } => write!(formatter, "runtime error: {message}"),
        }
    }
}

impl std::error::Error for HeapError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Io { source, .. } => Some(source),
            _ => None,
        }
    }
}
