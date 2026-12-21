use tla_core::Value;

use crate::error::{Span, TlaSyntaxError};
use crate::lexer::{Token, TokenKind, tokenize};

/// A constant value parsed from a `.cfg` file.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CfgValue {
    Bool(bool),
    Int(i64),
    Str(String),
    ModelValue(String),
    Set(Vec<CfgValue>),
    Tuple(Vec<CfgValue>),
}

impl CfgValue {
    /// Converts this `.cfg` value into a runtime `tla_core::Value`.
    pub fn to_value(&self) -> Value {
        match self {
            Self::Bool(flag) => Value::Bool(*flag),
            Self::Int(num) => Value::Int(*num),
            Self::Str(text) => Value::str(text),
            Self::ModelValue(name) => Value::model_value(name),
            Self::Set(elems) => Value::set(elems.iter().map(Self::to_value).collect()),
            Self::Tuple(elems) => {
                Value::tuple(elems.iter().map(Self::to_value).collect::<Vec<_>>())
            }
        }
    }
}

/// A constant assignment or operator override in a `.cfg` file.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ConstantAssignment {
    Value { name: String, value: CfgValue },
    Override { name: String, target: String },
}

/// Parsed TLC `.cfg` configuration file.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct CfgConfig {
    pub specification: Option<String>,
    pub init: Option<String>,
    pub next: Option<String>,
    pub invariants: Vec<String>,
    pub constraints: Vec<String>,
    pub action_constraints: Vec<String>,
    pub properties: Vec<String>,
    pub constants: Vec<ConstantAssignment>,
    pub check_deadlock: bool,
    pub symmetry: Option<String>,
    pub view: Option<String>,
    pub alias: Option<String>,
}

/// Parses a TLC `.cfg` configuration file.
pub fn parse_cfg(src: &str) -> Result<CfgConfig, TlaSyntaxError> {
    let tokens = tokenize(src)?;
    let mut parser = CfgParser::new(tokens);
    parser.parse()
}

struct CfgParser {
    tokens: Vec<Token>,
    pos: usize,
}

impl CfgParser {
    const fn new(tokens: Vec<Token>) -> Self {
        Self { tokens, pos: 0 }
    }

    #[inline]
    fn peek(&self) -> &Token {
        self.tokens.get(self.pos).unwrap_or(&self.tokens[self.tokens.len() - 1])
    }

    #[inline]
    fn peek_at(&self, offset: usize) -> &Token {
        self.tokens.get(self.pos + offset).unwrap_or(&self.tokens[self.tokens.len() - 1])
    }

    #[inline]
    fn peek_kind(&self) -> &TokenKind {
        &self.peek().kind
    }

    #[inline]
    fn peek_span(&self) -> Span {
        self.peek().span
    }

    #[inline]
    fn advance(&mut self) -> Token {
        let token = self.peek().clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        token
    }

    fn is_directive(&self) -> bool {
        match self.peek_kind() {
            TokenKind::Constant | TokenKind::Constants => true,
            TokenKind::Ident(name) => is_cfg_keyword(name),
            _ => false,
        }
    }

    fn expect_name(&mut self) -> Result<(String, Span), TlaSyntaxError> {
        let span = self.peek_span();
        match self.peek_kind().clone() {
            TokenKind::Ident(name) => {
                self.advance();
                Ok((name, span))
            }
            other => Err(TlaSyntaxError::cfg(
                span,
                format!("expected identifier in .cfg, found {other:?}"),
            )),
        }
    }

    fn parse(&mut self) -> Result<CfgConfig, TlaSyntaxError> {
        let mut config = CfgConfig { check_deadlock: true, ..CfgConfig::default() };

        while self.peek_kind() != &TokenKind::Eof {
            let span = self.peek_span();
            match self.peek_kind().clone() {
                TokenKind::Constant | TokenKind::Constants => {
                    self.advance();
                    self.parse_constants(&mut config.constants)?;
                }
                TokenKind::Ident(keyword) => match keyword.as_str() {
                    "SPECIFICATION" => {
                        self.advance();
                        let (name, _) = self.expect_name()?;
                        config.specification = Some(name);
                    }
                    "INIT" => {
                        self.advance();
                        let (name, _) = self.expect_name()?;
                        config.init = Some(name);
                    }
                    "NEXT" => {
                        self.advance();
                        let (name, _) = self.expect_name()?;
                        config.next = Some(name);
                    }
                    "INVARIANT" | "INVARIANTS" => {
                        self.advance();
                        self.parse_name_list(&mut config.invariants)?;
                    }
                    "CONSTRAINT" | "CONSTRAINTS" => {
                        self.advance();
                        self.parse_name_list(&mut config.constraints)?;
                    }
                    "ACTION_CONSTRAINT" | "ACTION_CONSTRAINTS" => {
                        self.advance();
                        self.parse_name_list(&mut config.action_constraints)?;
                    }
                    "PROPERTY" | "PROPERTIES" => {
                        self.advance();
                        self.parse_name_list(&mut config.properties)?;
                    }
                    "CHECK_DEADLOCK" => {
                        self.advance();
                        match self.peek_kind() {
                            TokenKind::True => {
                                self.advance();
                                config.check_deadlock = true;
                            }
                            TokenKind::False => {
                                self.advance();
                                config.check_deadlock = false;
                            }
                            other => {
                                return Err(TlaSyntaxError::cfg(
                                    self.peek_span(),
                                    format!(
                                        "expected TRUE or FALSE after CHECK_DEADLOCK, found {other:?}"
                                    ),
                                ));
                            }
                        }
                    }
                    "SYMMETRY" => {
                        self.advance();
                        let (name, _) = self.expect_name()?;
                        config.symmetry = Some(name);
                    }
                    "VIEW" => {
                        self.advance();
                        let (name, _) = self.expect_name()?;
                        config.view = Some(name);
                    }
                    "ALIAS" => {
                        self.advance();
                        let (name, _) = self.expect_name()?;
                        config.alias = Some(name);
                    }
                    other => {
                        return Err(TlaSyntaxError::cfg(
                            span,
                            format!("unknown .cfg directive '{other}'"),
                        ));
                    }
                },
                other => {
                    return Err(TlaSyntaxError::cfg(
                        span,
                        format!("unexpected token in .cfg: {other:?}"),
                    ));
                }
            }
        }

        Ok(config)
    }

    fn parse_name_list(&mut self, out: &mut Vec<String>) -> Result<(), TlaSyntaxError> {
        let mut count = 0usize;
        while self.peek_kind() != &TokenKind::Eof && !self.is_directive() {
            let (name, _) = self.expect_name()?;
            out.push(name);
            count += 1;
        }
        if count == 0 {
            return Err(TlaSyntaxError::cfg(self.peek_span(), "expected at least one identifier"));
        }
        Ok(())
    }

    fn parse_constants(&mut self, out: &mut Vec<ConstantAssignment>) -> Result<(), TlaSyntaxError> {
        while self.peek_kind() != &TokenKind::Eof && !self.is_directive() {
            let (name, _) = self.expect_name()?;
            if self.peek_kind() == &TokenKind::Eq {
                self.advance();
                let value = self.parse_cfg_value()?;
                out.push(ConstantAssignment::Value { name, value });
            } else if self.peek_kind() == &TokenKind::Lt && self.peek_at(1).kind == TokenKind::Minus
            {
                self.advance();
                self.advance();
                let (target, _) = self.expect_name()?;
                out.push(ConstantAssignment::Override { name, target });
            } else {
                // Bare model value declaration: `CONSTANT m1` means `m1 = m1`
                let value = CfgValue::ModelValue(name.clone());
                out.push(ConstantAssignment::Value { name, value });
            }
        }
        Ok(())
    }

    fn parse_cfg_value(&mut self) -> Result<CfgValue, TlaSyntaxError> {
        let span = self.peek_span();
        match self.peek_kind().clone() {
            TokenKind::True => {
                self.advance();
                Ok(CfgValue::Bool(true))
            }
            TokenKind::False => {
                self.advance();
                Ok(CfgValue::Bool(false))
            }
            TokenKind::Int(num) => {
                self.advance();
                Ok(CfgValue::Int(num))
            }
            TokenKind::Minus => {
                self.advance();
                if let TokenKind::Int(num) = self.peek_kind().clone() {
                    self.advance();
                    Ok(CfgValue::Int(-num))
                } else {
                    Err(TlaSyntaxError::cfg(self.peek_span(), "expected integer after '-'"))
                }
            }
            TokenKind::Str(text) => {
                self.advance();
                Ok(CfgValue::Str(text))
            }
            TokenKind::Ident(name) => {
                self.advance();
                Ok(CfgValue::ModelValue(name))
            }
            TokenKind::LBrace => {
                self.advance();
                let mut elems = Vec::new();
                if self.peek_kind() != &TokenKind::RBrace {
                    loop {
                        elems.push(self.parse_cfg_value()?);
                        if self.peek_kind() == &TokenKind::Comma {
                            self.advance();
                        } else {
                            break;
                        }
                    }
                }
                if self.peek_kind() != &TokenKind::RBrace {
                    return Err(TlaSyntaxError::cfg(
                        self.peek_span(),
                        "expected '}' to close set in .cfg",
                    ));
                }
                self.advance();
                Ok(CfgValue::Set(elems))
            }
            TokenKind::LAngle => {
                self.advance();
                let mut elems = Vec::new();
                if self.peek_kind() != &TokenKind::RAngle {
                    loop {
                        elems.push(self.parse_cfg_value()?);
                        if self.peek_kind() == &TokenKind::Comma {
                            self.advance();
                        } else {
                            break;
                        }
                    }
                }
                if self.peek_kind() != &TokenKind::RAngle {
                    return Err(TlaSyntaxError::cfg(
                        self.peek_span(),
                        "expected '>>' to close sequence in .cfg",
                    ));
                }
                self.advance();
                Ok(CfgValue::Tuple(elems))
            }
            other => {
                Err(TlaSyntaxError::cfg(span, format!("unexpected token in .cfg value: {other:?}")))
            }
        }
    }
}

fn is_cfg_keyword(name: &str) -> bool {
    matches!(
        name,
        "SPECIFICATION"
            | "INIT"
            | "NEXT"
            | "INVARIANT"
            | "INVARIANTS"
            | "CONSTRAINT"
            | "CONSTRAINTS"
            | "ACTION_CONSTRAINT"
            | "ACTION_CONSTRAINTS"
            | "PROPERTY"
            | "PROPERTIES"
            | "CHECK_DEADLOCK"
            | "SYMMETRY"
            | "VIEW"
            | "ALIAS"
    )
}
