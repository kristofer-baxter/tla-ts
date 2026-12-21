use std::fmt;

/// 1-based source location in a `.tla` or `.cfg` file.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Default)]
pub struct Span {
    pub line: usize,
    pub col: usize,
}

impl Span {
    #[inline]
    pub const fn new(line: usize, col: usize) -> Self {
        Self { line, col }
    }
}

impl fmt::Display for Span {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "{}:{}", self.line, self.col)
    }
}

/// Typed error returned by the TLA+ lexer, parser, `.cfg` parser, compiler, and evaluator.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TlaSyntaxError {
    Lex { span: Span, message: String },
    Parse { span: Span, message: String },
    Cfg { span: Span, message: String },
    Unsupported { span: Span, construct: String },
    Eval { message: String },
    Model { message: String },
}

impl TlaSyntaxError {
    pub fn lex(span: Span, message: impl Into<String>) -> Self {
        Self::Lex { span, message: message.into() }
    }

    pub fn parse(span: Span, message: impl Into<String>) -> Self {
        Self::Parse { span, message: message.into() }
    }

    pub fn cfg(span: Span, message: impl Into<String>) -> Self {
        Self::Cfg { span, message: message.into() }
    }

    pub fn unsupported(span: Span, construct: impl Into<String>) -> Self {
        Self::Unsupported { span, construct: construct.into() }
    }

    pub fn eval(message: impl Into<String>) -> Self {
        Self::Eval { message: message.into() }
    }

    pub fn model(message: impl Into<String>) -> Self {
        Self::Model { message: message.into() }
    }
}

impl fmt::Display for TlaSyntaxError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Lex { span, message } => write!(formatter, "lex error at {span}: {message}"),
            Self::Parse { span, message } => write!(formatter, "parse error at {span}: {message}"),
            Self::Cfg { span, message } => write!(formatter, "cfg error at {span}: {message}"),
            Self::Unsupported { span, construct } => {
                write!(formatter, "unsupported TLA+ construct at {span}: {construct}")
            }
            Self::Eval { message } => write!(formatter, "evaluation error: {message}"),
            Self::Model { message } => write!(formatter, "model error: {message}"),
        }
    }
}

impl std::error::Error for TlaSyntaxError {}
