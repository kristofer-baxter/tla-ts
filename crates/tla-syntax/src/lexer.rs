use crate::error::{Span, TlaSyntaxError};

/// Token kinds produced by the TLA+ lexer.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TokenKind {
    // Module delimiters
    DashRule,
    EqRule,

    // Keywords
    Module,
    Extends,
    Constant,
    Constants,
    Variable,
    Variables,
    Assume,
    Theorem,
    Local,
    Instance,
    With,
    Let,
    InKw,
    If,
    Then,
    Else,
    Case,
    Other,
    Choose,
    Subset,
    Union,
    Domain,
    Except,
    Unchanged,
    Enabled,
    True,
    False,

    // Literals & identifiers
    Ident(String),
    Int(i64),
    Str(String),

    // Operators
    DefEq,     // ==
    And,       // /\
    Or,        // \/
    Not,       // ~
    Implies,   // =>
    Iff,       // <=>
    LeadsTo,   // ~>
    Eq,        // =
    Neq,       // # or /=
    Lt,        // <
    Le,        // <=
    Gt,        // >
    Ge,        // >=
    Plus,      // +
    Minus,     // -
    Star,      // *
    Div,       // \div
    Percent,   // %
    DotDot,    // ..
    Forall,    // \A
    Exists,    // \E
    InOp,      // \in
    NotIn,     // \notin
    SubsetEq,  // \subseteq
    Cup,       // \cup
    Cap,       // \cap
    SetMinus,  // \
    Concat,    // \o
    Cartesian, // \X
    MapsTo,    // |->
    Arrow,     // ->
    BoxOp,     // []
    Diamond,   // <>

    // Punctuation
    LParen,
    RParen,
    LBracket,
    RBracket,
    LBrace,
    RBrace,
    LAngle, // <<
    RAngle, // >>
    Comma,
    Colon,
    Semicolon,
    Dot,
    Bang,
    Prime,      // '
    Underscore, // _
    At,         // @

    Eof,
}

/// A token with its 1-based source location.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

struct Lexer<'a> {
    bytes: &'a [u8],
    pos: usize,
    line: usize,
    col: usize,
}

impl<'a> Lexer<'a> {
    const fn new(src: &'a str) -> Self {
        Self { bytes: src.as_bytes(), pos: 0, line: 1, col: 1 }
    }

    #[inline]
    fn span(&self) -> Span {
        Span::new(self.line, self.col)
    }

    #[inline]
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    #[inline]
    fn peek_at(&self, offset: usize) -> Option<u8> {
        self.bytes.get(self.pos + offset).copied()
    }

    #[inline]
    fn advance(&mut self) -> Option<u8> {
        let byte = self.bytes.get(self.pos).copied()?;
        self.pos += 1;
        if byte == b'\n' {
            self.line += 1;
            self.col = 1;
        } else {
            self.col += 1;
        }
        Some(byte)
    }

    fn skip_whitespace_and_comments(&mut self) -> Result<(), TlaSyntaxError> {
        loop {
            while let Some(byte) = self.peek() {
                if byte.is_ascii_whitespace() {
                    self.advance();
                } else {
                    break;
                }
            }
            if self.peek() == Some(b'\\') && self.peek_at(1) == Some(b'*') {
                self.advance();
                self.advance();
                while let Some(byte) = self.peek() {
                    if byte == b'\n' {
                        break;
                    }
                    self.advance();
                }
                continue;
            }
            if self.peek() == Some(b'(') && self.peek_at(1) == Some(b'*') {
                let start = self.span();
                self.advance();
                self.advance();
                let mut depth = 1usize;
                while depth > 0 {
                    match (self.peek(), self.peek_at(1)) {
                        (Some(b'('), Some(b'*')) => {
                            self.advance();
                            self.advance();
                            depth += 1;
                        }
                        (Some(b'*'), Some(b')')) => {
                            self.advance();
                            self.advance();
                            depth -= 1;
                        }
                        (Some(_), _) => {
                            self.advance();
                        }
                        (None, _) => {
                            return Err(TlaSyntaxError::lex(
                                start,
                                "unterminated (* ... *) block comment",
                            ));
                        }
                    }
                }
                continue;
            }
            return Ok(());
        }
    }

    fn read_string(&mut self, start: Span) -> Result<Token, TlaSyntaxError> {
        self.advance(); // opening '"'
        let mut out = String::new();
        while let Some(byte) = self.advance() {
            match byte {
                b'"' => {
                    return Ok(Token { kind: TokenKind::Str(out), span: start });
                }
                b'\\' => {
                    let Some(escaped) = self.advance() else {
                        return Err(TlaSyntaxError::lex(start, "unterminated string escape"));
                    };
                    match escaped {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'n' => out.push('\n'),
                        b't' => out.push('\t'),
                        b'r' => out.push('\r'),
                        b'f' => out.push('\u{000C}'),
                        other => {
                            out.push('\\');
                            out.push(char::from(other));
                        }
                    }
                }
                b'\n' => {
                    return Err(TlaSyntaxError::lex(
                        start,
                        "unterminated string literal before newline",
                    ));
                }
                other => out.push(char::from(other)),
            }
        }
        Err(TlaSyntaxError::lex(start, "unterminated string literal"))
    }

    fn read_number(&mut self, start: Span) -> Result<Token, TlaSyntaxError> {
        let begin = self.pos;
        while let Some(byte) = self.peek() {
            if byte.is_ascii_digit() {
                self.advance();
            } else {
                break;
            }
        }
        let slice = std::str::from_utf8(&self.bytes[begin..self.pos]).map_err(|err| {
            TlaSyntaxError::lex(start, format!("invalid UTF-8 in integer literal: {err}"))
        })?;
        let value = slice.parse::<i64>().map_err(|err| {
            TlaSyntaxError::lex(start, format!("integer literal overflow: {slice} ({err})"))
        })?;
        Ok(Token { kind: TokenKind::Int(value), span: start })
    }

    fn read_ident_or_keyword(&mut self, start: Span) -> Token {
        let begin = self.pos;
        while let Some(byte) = self.peek() {
            if byte.is_ascii_alphanumeric() || byte == b'_' {
                self.advance();
            } else {
                break;
            }
        }
        let text = std::str::from_utf8(&self.bytes[begin..self.pos]).unwrap_or("");
        let kind = match text {
            "MODULE" => TokenKind::Module,
            "EXTENDS" => TokenKind::Extends,
            "CONSTANT" => TokenKind::Constant,
            "CONSTANTS" => TokenKind::Constants,
            "VARIABLE" => TokenKind::Variable,
            "VARIABLES" => TokenKind::Variables,
            "ASSUME" | "ASSUMPTION" | "AXIOM" => TokenKind::Assume,
            "THEOREM" => TokenKind::Theorem,
            "LOCAL" => TokenKind::Local,
            "INSTANCE" => TokenKind::Instance,
            "WITH" => TokenKind::With,
            "LET" => TokenKind::Let,
            "IN" => TokenKind::InKw,
            "IF" => TokenKind::If,
            "THEN" => TokenKind::Then,
            "ELSE" => TokenKind::Else,
            "CASE" => TokenKind::Case,
            "OTHER" => TokenKind::Other,
            "CHOOSE" => TokenKind::Choose,
            "SUBSET" => TokenKind::Subset,
            "UNION" => TokenKind::Union,
            "DOMAIN" => TokenKind::Domain,
            "EXCEPT" => TokenKind::Except,
            "UNCHANGED" => TokenKind::Unchanged,
            "ENABLED" => TokenKind::Enabled,
            "TRUE" => TokenKind::True,
            "FALSE" => TokenKind::False,
            "_" => TokenKind::Underscore,
            _ => TokenKind::Ident(text.to_owned()),
        };
        Token { kind, span: start }
    }

    fn read_backslash_op(&mut self, start: Span) -> Result<Token, TlaSyntaxError> {
        self.advance(); // consume '\'
        if self.peek() == Some(b'/') {
            self.advance();
            return Ok(Token { kind: TokenKind::Or, span: start });
        }
        if !self.peek().is_some_and(|byte| byte.is_ascii_alphabetic()) {
            return Ok(Token { kind: TokenKind::SetMinus, span: start });
        }
        let begin = self.pos;
        while let Some(byte) = self.peek() {
            if byte.is_ascii_alphabetic() {
                self.advance();
            } else {
                break;
            }
        }
        let name = std::str::from_utf8(&self.bytes[begin..self.pos]).unwrap_or("");
        let kind = match name {
            "A" | "forall" => TokenKind::Forall,
            "E" | "exists" => TokenKind::Exists,
            "in" => TokenKind::InOp,
            "notin" => TokenKind::NotIn,
            "subseteq" => TokenKind::SubsetEq,
            "cup" | "union" => TokenKind::Cup,
            "cap" | "intersect" => TokenKind::Cap,
            "div" => TokenKind::Div,
            "o" | "circ" => TokenKind::Concat,
            "X" | "times" => TokenKind::Cartesian,
            "land" => TokenKind::And,
            "lor" => TokenKind::Or,
            "lnot" | "neg" => TokenKind::Not,
            other => {
                return Err(TlaSyntaxError::lex(start, format!("unknown operator '\\{other}'")));
            }
        };
        Ok(Token { kind, span: start })
    }

    fn read_dash_token(&mut self, start: Span) -> Token {
        let mut count = 0usize;
        while self.peek_at(count) == Some(b'-') {
            count += 1;
        }
        if count >= 4 {
            for _ in 0..count {
                self.advance();
            }
            return Token { kind: TokenKind::DashRule, span: start };
        }
        self.advance();
        if self.peek() == Some(b'>') {
            self.advance();
            return Token { kind: TokenKind::Arrow, span: start };
        }
        Token { kind: TokenKind::Minus, span: start }
    }

    fn read_eq_token(&mut self, start: Span) -> Token {
        let mut count = 0usize;
        while self.peek_at(count) == Some(b'=') {
            count += 1;
        }
        if count >= 4 {
            for _ in 0..count {
                self.advance();
            }
            return Token { kind: TokenKind::EqRule, span: start };
        }
        if count == 2 {
            self.advance();
            self.advance();
            return Token { kind: TokenKind::DefEq, span: start };
        }
        self.advance();
        if self.peek() == Some(b'>') {
            self.advance();
            return Token { kind: TokenKind::Implies, span: start };
        }
        if self.peek() == Some(b'<') {
            self.advance();
            return Token { kind: TokenKind::Le, span: start };
        }
        Token { kind: TokenKind::Eq, span: start }
    }

    fn read_compound_op(&mut self, byte: u8, start: Span) -> Result<Option<Token>, TlaSyntaxError> {
        let kind = match byte {
            b'/' => {
                self.advance();
                match self.peek() {
                    Some(b'\\') => {
                        self.advance();
                        TokenKind::And
                    }
                    Some(b'=') => {
                        self.advance();
                        TokenKind::Neq
                    }
                    _ => return Err(TlaSyntaxError::lex(start, "unexpected '/'")),
                }
            }
            b'<' => {
                self.advance();
                match self.peek() {
                    Some(b'=') => {
                        self.advance();
                        if self.peek() == Some(b'>') {
                            self.advance();
                            TokenKind::Iff
                        } else {
                            TokenKind::Le
                        }
                    }
                    Some(b'<') => {
                        self.advance();
                        TokenKind::LAngle
                    }
                    Some(b'>') => {
                        self.advance();
                        TokenKind::Diamond
                    }
                    _ => TokenKind::Lt,
                }
            }
            b'>' => {
                self.advance();
                match self.peek() {
                    Some(b'=') => {
                        self.advance();
                        TokenKind::Ge
                    }
                    Some(b'>') => {
                        self.advance();
                        TokenKind::RAngle
                    }
                    _ => TokenKind::Gt,
                }
            }
            b'|' => {
                if self.peek_at(1) == Some(b'-') && self.peek_at(2) == Some(b'>') {
                    self.advance();
                    self.advance();
                    self.advance();
                    TokenKind::MapsTo
                } else {
                    return Err(TlaSyntaxError::lex(start, "unexpected '|'"));
                }
            }
            b'[' => {
                self.advance();
                if self.peek() == Some(b']') {
                    self.advance();
                    TokenKind::BoxOp
                } else {
                    TokenKind::LBracket
                }
            }
            b'~' => {
                self.advance();
                if self.peek() == Some(b'>') {
                    self.advance();
                    TokenKind::LeadsTo
                } else {
                    TokenKind::Not
                }
            }
            b'.' => {
                self.advance();
                if self.peek() == Some(b'.') {
                    self.advance();
                    TokenKind::DotDot
                } else {
                    TokenKind::Dot
                }
            }
            _ => return Ok(None),
        };
        Ok(Some(Token { kind, span: start }))
    }

    fn next_token(&mut self) -> Result<Token, TlaSyntaxError> {
        self.skip_whitespace_and_comments()?;
        let start = self.span();
        let Some(byte) = self.peek() else {
            return Ok(Token { kind: TokenKind::Eof, span: start });
        };

        if byte == b'"' {
            return self.read_string(start);
        }
        if byte.is_ascii_digit() {
            return self.read_number(start);
        }
        if byte.is_ascii_alphabetic() || byte == b'_' {
            return Ok(self.read_ident_or_keyword(start));
        }
        if byte == b'\\' {
            return self.read_backslash_op(start);
        }
        if byte == b'-' {
            return Ok(self.read_dash_token(start));
        }
        if byte == b'=' {
            return Ok(self.read_eq_token(start));
        }
        if let Some(tok) = self.read_compound_op(byte, start)? {
            return Ok(tok);
        }

        let single = match byte {
            b'#' => TokenKind::Neq,
            b'+' => TokenKind::Plus,
            b'*' => TokenKind::Star,
            b'%' => TokenKind::Percent,
            b'(' => TokenKind::LParen,
            b')' => TokenKind::RParen,
            b']' => TokenKind::RBracket,
            b'{' => TokenKind::LBrace,
            b'}' => TokenKind::RBrace,
            b',' => TokenKind::Comma,
            b':' => TokenKind::Colon,
            b';' => TokenKind::Semicolon,
            b'!' => TokenKind::Bang,
            b'\'' => TokenKind::Prime,
            b'@' => TokenKind::At,
            other => {
                return Err(TlaSyntaxError::lex(
                    start,
                    format!("unexpected character '{}'", char::from(other)),
                ));
            }
        };
        self.advance();
        Ok(Token { kind: single, span: start })
    }
}

/// Tokenizes a TLA+ source file into a stream of tokens ending with `TokenKind::Eof`.
pub fn tokenize(src: &str) -> Result<Vec<Token>, TlaSyntaxError> {
    let mut lexer = Lexer::new(src);
    let mut tokens = Vec::new();
    loop {
        let token = lexer.next_token()?;
        let is_eof = token.kind == TokenKind::Eof;
        tokens.push(token);
        if is_eof {
            break;
        }
    }
    Ok(tokens)
}
