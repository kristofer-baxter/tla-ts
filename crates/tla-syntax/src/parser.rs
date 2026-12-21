use crate::ast::{
    AssumeDef, BinaryOp, BoundVars, CaseArm, ExceptPathPart, ExceptUpdate, Expr, ExprKind,
    FairnessKind, Module, OperatorDef, Quantifier, TheoremDef, UnaryOp,
};
use crate::error::{Span, TlaSyntaxError};
use crate::lexer::{Token, TokenKind, tokenize};

/// Parses a `.tla` source string into a `Module` AST.
pub fn parse_module(src: &str) -> Result<Module, TlaSyntaxError> {
    let tokens = tokenize(src)?;
    let mut parser = Parser::new(tokens);
    parser.parse_module()
}

/// Parses a single standalone TLA+ expression (useful for tests and `.cfg` extensions).
pub fn parse_expr(src: &str) -> Result<Expr, TlaSyntaxError> {
    let tokens = tokenize(src)?;
    let mut parser = Parser::new(tokens);
    let expr = parser.parse_expr(0)?;
    if parser.peek_kind() != &TokenKind::Eof {
        return Err(TlaSyntaxError::parse(
            parser.peek_span(),
            format!("unexpected trailing token {:?}", parser.peek_kind()),
        ));
    }
    Ok(expr)
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
}

impl Parser {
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

    fn expect(&mut self, expected: &TokenKind) -> Result<Token, TlaSyntaxError> {
        if self.peek_kind() == expected {
            Ok(self.advance())
        } else {
            Err(TlaSyntaxError::parse(
                self.peek_span(),
                format!("expected {expected:?}, found {:?}", self.peek_kind()),
            ))
        }
    }

    fn expect_ident(&mut self) -> Result<(String, Span), TlaSyntaxError> {
        let span = self.peek_span();
        if let TokenKind::Ident(name) = self.peek_kind().clone() {
            self.advance();
            Ok((name, span))
        } else {
            Err(TlaSyntaxError::parse(
                span,
                format!("expected identifier, found {:?}", self.peek_kind()),
            ))
        }
    }

    fn parse_module(&mut self) -> Result<Module, TlaSyntaxError> {
        // Skip any preamble tokens before `---- MODULE`
        while self.peek_kind() != &TokenKind::Eof {
            if self.peek_kind() == &TokenKind::DashRule && self.peek_at(1).kind == TokenKind::Module
            {
                break;
            }
            self.advance();
        }
        self.expect(&TokenKind::DashRule)?;
        self.expect(&TokenKind::Module)?;
        let (name, _) = self.expect_ident()?;
        self.expect(&TokenKind::DashRule)?;

        let mut extends = Vec::new();
        let mut constants = Vec::new();
        let mut variables = Vec::new();
        let mut operators = Vec::new();
        let mut assumptions = Vec::new();
        let mut theorems = Vec::new();

        while !matches!(self.peek_kind(), TokenKind::EqRule | TokenKind::Eof) {
            match self.peek_kind() {
                TokenKind::DashRule => {
                    self.advance();
                }
                TokenKind::Extends => {
                    self.advance();
                    extends.extend(self.parse_ident_list()?);
                }
                TokenKind::Constant | TokenKind::Constants => {
                    self.advance();
                    constants.extend(self.parse_constant_list()?);
                }
                TokenKind::Variable | TokenKind::Variables => {
                    self.advance();
                    variables.extend(self.parse_ident_list()?);
                }
                TokenKind::Assume => {
                    assumptions.push(self.parse_assume()?);
                }
                TokenKind::Theorem => {
                    theorems.push(self.parse_theorem()?);
                }
                TokenKind::Local => {
                    let span = self.peek_span();
                    self.advance();
                    if self.peek_kind() == &TokenKind::Instance {
                        return Err(TlaSyntaxError::unsupported(span, "LOCAL INSTANCE"));
                    }
                    operators.push(self.parse_operator_def(true)?);
                }
                TokenKind::Instance => {
                    let span = self.peek_span();
                    return Err(TlaSyntaxError::unsupported(span, "INSTANCE"));
                }
                TokenKind::Ident(_) => {
                    operators.push(self.parse_operator_def(false)?);
                }
                other => {
                    return Err(TlaSyntaxError::parse(
                        self.peek_span(),
                        format!("unexpected token in module body: {other:?}"),
                    ));
                }
            }
        }

        if self.peek_kind() != &TokenKind::EqRule {
            return Err(TlaSyntaxError::parse(self.peek_span(), "expected module footer '===='"));
        }
        self.advance();

        Ok(Module { name, extends, constants, variables, operators, assumptions, theorems })
    }

    fn parse_ident_list(&mut self) -> Result<Vec<String>, TlaSyntaxError> {
        let mut names = Vec::new();
        let (first, _) = self.expect_ident()?;
        names.push(first);
        while self.peek_kind() == &TokenKind::Comma {
            self.advance();
            let (next, _) = self.expect_ident()?;
            names.push(next);
        }
        Ok(names)
    }

    fn parse_constant_list(&mut self) -> Result<Vec<String>, TlaSyntaxError> {
        let mut names = Vec::new();
        loop {
            let (name, _) = self.expect_ident()?;
            // Optional higher-order constant signature `Op(_, _)`
            if self.peek_kind() == &TokenKind::LParen {
                self.advance();
                while !matches!(self.peek_kind(), TokenKind::RParen | TokenKind::Eof) {
                    self.advance();
                }
                self.expect(&TokenKind::RParen)?;
            }
            names.push(name);
            if self.peek_kind() == &TokenKind::Comma {
                self.advance();
            } else {
                break;
            }
        }
        Ok(names)
    }

    fn parse_assume(&mut self) -> Result<AssumeDef, TlaSyntaxError> {
        let span = self.peek_span();
        self.advance(); // ASSUME
        let name = if matches!(self.peek_kind(), TokenKind::Ident(_))
            && self.peek_at(1).kind == TokenKind::DefEq
        {
            let (ident, _) = self.expect_ident()?;
            self.expect(&TokenKind::DefEq)?;
            Some(ident)
        } else {
            None
        };
        let body = self.parse_expr(0)?;
        Ok(AssumeDef { name, body, span })
    }

    fn parse_theorem(&mut self) -> Result<TheoremDef, TlaSyntaxError> {
        let span = self.peek_span();
        self.advance(); // THEOREM
        let name = if matches!(self.peek_kind(), TokenKind::Ident(_))
            && self.peek_at(1).kind == TokenKind::DefEq
        {
            let (ident, _) = self.expect_ident()?;
            self.expect(&TokenKind::DefEq)?;
            Some(ident)
        } else {
            None
        };
        let body = self.parse_expr(0)?;
        Ok(TheoremDef { name, body, span })
    }

    fn parse_operator_def(&mut self, is_local: bool) -> Result<OperatorDef, TlaSyntaxError> {
        let (name, span) = self.expect_ident()?;
        let mut params = Vec::new();
        if self.peek_kind() == &TokenKind::LParen {
            self.advance();
            if self.peek_kind() != &TokenKind::RParen {
                params = self.parse_ident_list()?;
            }
            self.expect(&TokenKind::RParen)?;
        }
        self.expect(&TokenKind::DefEq)?;
        let body = self.parse_expr(0)?;
        Ok(OperatorDef { name, params, body, is_local, span })
    }

    fn parse_expr(&mut self, min_col: usize) -> Result<Expr, TlaSyntaxError> {
        // Layout-sensitive bulleted conjunction or disjunction list
        if matches!(self.peek_kind(), TokenKind::And | TokenKind::Or)
            && self.peek_span().col >= min_col
        {
            return self.parse_bulleted_list();
        }
        self.parse_binary(1, min_col)
    }

    fn parse_bulleted_list(&mut self) -> Result<Expr, TlaSyntaxError> {
        let first_tok = self.advance();
        let bullet_kind = first_tok.kind;
        let bullet_col = first_tok.span.col;
        let op = if bullet_kind == TokenKind::And { BinaryOp::And } else { BinaryOp::Or };

        let mut acc = self.parse_expr(bullet_col + 1)?;
        while self.peek_kind() == &bullet_kind && self.peek_span().col == bullet_col {
            let span = self.peek_span();
            self.advance();
            let rhs = self.parse_expr(bullet_col + 1)?;
            acc =
                Expr::new(ExprKind::Binary { op, left: Box::new(acc), right: Box::new(rhs) }, span);
        }
        Ok(acc)
    }

    fn parse_binary(&mut self, min_prec: u8, min_col: usize) -> Result<Expr, TlaSyntaxError> {
        let mut left = self.parse_prefix(min_col)?;

        loop {
            let tok_span = self.peek_span();
            if tok_span.col < min_col {
                break;
            }
            let Some((op, prec, right_assoc)) = infix_op(self.peek_kind()) else {
                break;
            };
            if prec < min_prec {
                break;
            }
            self.advance();
            let next_min_prec = if right_assoc { prec } else { prec + 1 };
            let right = if matches!(self.peek_kind(), TokenKind::And | TokenKind::Or)
                && self.peek_span().col >= min_col
            {
                self.parse_bulleted_list()?
            } else {
                self.parse_binary(next_min_prec, min_col)?
            };
            left = Expr::new(
                ExprKind::Binary { op, left: Box::new(left), right: Box::new(right) },
                tok_span,
            );
        }

        Ok(left)
    }

    fn parse_prefix(&mut self, min_col: usize) -> Result<Expr, TlaSyntaxError> {
        let span = self.peek_span();
        match self.peek_kind() {
            TokenKind::Forall => self.parse_quantifier(Quantifier::Forall, span, min_col),
            TokenKind::Exists => self.parse_quantifier(Quantifier::Exists, span, min_col),
            TokenKind::Choose => self.parse_choose(span, min_col),
            TokenKind::If => self.parse_if(min_col),
            TokenKind::Let => self.parse_let(min_col),
            TokenKind::Case => self.parse_case(min_col),
            _ => {
                if let Some((op, prec)) = prefix_unary_op(self.peek_kind()) {
                    self.advance();
                    let expr = self.parse_binary(prec, min_col)?;
                    return Ok(Expr::new(ExprKind::Unary { op, expr: Box::new(expr) }, span));
                }
                self.parse_postfix(min_col)
            }
        }
    }

    fn parse_quantifier(
        &mut self,
        kind: Quantifier,
        span: Span,
        min_col: usize,
    ) -> Result<Expr, TlaSyntaxError> {
        self.advance();
        let bounds = self.parse_bound_vars_list()?;
        self.expect(&TokenKind::Colon)?;
        let body = self.parse_expr(min_col)?;
        Ok(Expr::new(ExprKind::Quantifier { kind, bounds, body: Box::new(body) }, span))
    }

    fn parse_choose(&mut self, span: Span, min_col: usize) -> Result<Expr, TlaSyntaxError> {
        self.advance();
        let (var, _) = self.expect_ident()?;
        let domain = if self.peek_kind() == &TokenKind::InOp {
            self.advance();
            Some(Box::new(self.parse_expr(0)?))
        } else {
            None
        };
        self.expect(&TokenKind::Colon)?;
        let body = self.parse_expr(min_col)?;
        Ok(Expr::new(ExprKind::Choose { var, domain, body: Box::new(body) }, span))
    }

    fn parse_postfix(&mut self, min_col: usize) -> Result<Expr, TlaSyntaxError> {
        let mut expr = self.parse_primary()?;

        loop {
            let span = self.peek_span();
            if span.col < min_col {
                break;
            }
            match self.peek_kind() {
                TokenKind::Prime => {
                    self.advance();
                    expr = Expr::new(
                        ExprKind::Unary { op: UnaryOp::Prime, expr: Box::new(expr) },
                        span,
                    );
                }
                TokenKind::LBracket => {
                    self.advance();
                    let args = self.parse_expr_list(&TokenKind::RBracket)?;
                    self.expect(&TokenKind::RBracket)?;
                    expr = Expr::new(ExprKind::FuncApply { func: Box::new(expr), args }, span);
                }
                TokenKind::Dot => {
                    self.advance();
                    let (field, _) = self.expect_ident()?;
                    expr = Expr::new(ExprKind::FieldAccess { record: Box::new(expr), field }, span);
                }
                _ => break,
            }
        }

        Ok(expr)
    }

    fn parse_primary(&mut self) -> Result<Expr, TlaSyntaxError> {
        let span = self.peek_span();
        match self.peek_kind().clone() {
            TokenKind::True => {
                self.advance();
                Ok(Expr::new(ExprKind::Bool(true), span))
            }
            TokenKind::False => {
                self.advance();
                Ok(Expr::new(ExprKind::Bool(false), span))
            }
            TokenKind::Int(val) => {
                self.advance();
                Ok(Expr::new(ExprKind::Int(val), span))
            }
            TokenKind::Str(text) => {
                self.advance();
                Ok(Expr::new(ExprKind::Str(text), span))
            }
            TokenKind::At => {
                self.advance();
                Ok(Expr::new(ExprKind::At, span))
            }
            TokenKind::Ident(name) => self.parse_ident_or_call(name, span),
            TokenKind::LParen => {
                self.advance();
                let inner = self.parse_expr(0)?;
                self.expect(&TokenKind::RParen)?;
                Ok(inner)
            }
            TokenKind::LAngle => {
                self.advance();
                let elems = if self.peek_kind() == &TokenKind::RAngle {
                    Vec::new()
                } else {
                    self.parse_expr_list(&TokenKind::RAngle)?
                };
                self.expect(&TokenKind::RAngle)?;
                Ok(Expr::new(ExprKind::Tuple(elems), span))
            }
            TokenKind::LBrace => self.parse_brace(span),
            TokenKind::LBracket => self.parse_bracket(span),
            other => {
                Err(TlaSyntaxError::parse(span, format!("expected expression, found {other:?}")))
            }
        }
    }

    fn parse_ident_or_call(&mut self, name: String, span: Span) -> Result<Expr, TlaSyntaxError> {
        self.advance();
        // Fairness forms: `SF_vars(A)` / `WF_vars(A)` or `SF_<<x, y>>(A)`
        if let Some((kind, rest)) = split_fairness_prefix(&name) {
            let subscript = if rest.is_empty() {
                self.parse_primary()?
            } else {
                Expr::new(ExprKind::Ident(rest.to_owned()), span)
            };
            self.expect(&TokenKind::LParen)?;
            let action = self.parse_expr(0)?;
            self.expect(&TokenKind::RParen)?;
            return Ok(Expr::new(
                ExprKind::Fairness {
                    kind,
                    subscript: Box::new(subscript),
                    action: Box::new(action),
                },
                span,
            ));
        }

        if self.peek_kind() == &TokenKind::LParen {
            self.advance();
            let args = if self.peek_kind() == &TokenKind::RParen {
                Vec::new()
            } else {
                self.parse_expr_list(&TokenKind::RParen)?
            };
            self.expect(&TokenKind::RParen)?;
            return Ok(Expr::new(ExprKind::Call { name, args }, span));
        }

        Ok(Expr::new(ExprKind::Ident(name), span))
    }

    fn parse_if(&mut self, min_col: usize) -> Result<Expr, TlaSyntaxError> {
        let span = self.peek_span();
        self.advance(); // IF
        let cond = self.parse_expr(0)?;
        self.expect(&TokenKind::Then)?;
        let then_branch = self.parse_expr(0)?;
        self.expect(&TokenKind::Else)?;
        let else_branch = self.parse_expr(min_col)?;
        Ok(Expr::new(
            ExprKind::If {
                cond: Box::new(cond),
                then_branch: Box::new(then_branch),
                else_branch: Box::new(else_branch),
            },
            span,
        ))
    }

    fn parse_let(&mut self, min_col: usize) -> Result<Expr, TlaSyntaxError> {
        let span = self.peek_span();
        self.advance(); // LET
        let mut defs = Vec::new();
        while !matches!(self.peek_kind(), TokenKind::InKw | TokenKind::Eof) {
            defs.push(self.parse_operator_def(true)?);
        }
        self.expect(&TokenKind::InKw)?;
        let body = self.parse_expr(min_col)?;
        Ok(Expr::new(ExprKind::Let { defs, body: Box::new(body) }, span))
    }

    fn parse_case(&mut self, min_col: usize) -> Result<Expr, TlaSyntaxError> {
        let span = self.peek_span();
        self.advance(); // CASE
        let mut arms = Vec::new();
        let mut other = None;

        loop {
            if self.peek_kind() == &TokenKind::Other {
                self.advance();
                self.expect(&TokenKind::Arrow)?;
                other = Some(Box::new(self.parse_expr(min_col)?));
                break;
            }
            let guard = self.parse_expr(0)?;
            self.expect(&TokenKind::Arrow)?;
            let body = self.parse_expr(min_col)?;
            arms.push(CaseArm { guard, body });
            if self.peek_kind() == &TokenKind::BoxOp {
                self.advance();
            } else {
                break;
            }
        }

        Ok(Expr::new(ExprKind::Case { arms, other }, span))
    }

    fn parse_brace(&mut self, span: Span) -> Result<Expr, TlaSyntaxError> {
        self.advance(); // '{'
        if self.peek_kind() == &TokenKind::RBrace {
            self.advance();
            return Ok(Expr::new(ExprKind::SetEnum(Vec::new()), span));
        }

        // Check for set filter `{x \in S : P}`
        if matches!(self.peek_kind(), TokenKind::Ident(_))
            && self.peek_at(1).kind == TokenKind::InOp
        {
            let (var, _) = self.expect_ident()?;
            self.advance(); // \in
            let domain = self.parse_expr(0)?;
            self.expect(&TokenKind::Colon)?;
            let predicate = self.parse_expr(0)?;
            self.expect(&TokenKind::RBrace)?;
            return Ok(Expr::new(
                ExprKind::SetFilter {
                    var,
                    domain: Box::new(domain),
                    predicate: Box::new(predicate),
                },
                span,
            ));
        }

        let first = self.parse_expr(0)?;
        if self.peek_kind() == &TokenKind::Colon {
            self.advance();
            let bounds = self.parse_bound_vars_list()?;
            self.expect(&TokenKind::RBrace)?;
            return Ok(Expr::new(ExprKind::SetMap { body: Box::new(first), bounds }, span));
        }

        let mut elems = vec![first];
        while self.peek_kind() == &TokenKind::Comma {
            self.advance();
            elems.push(self.parse_expr(0)?);
        }
        self.expect(&TokenKind::RBrace)?;
        Ok(Expr::new(ExprKind::SetEnum(elems), span))
    }

    fn parse_bracket(&mut self, span: Span) -> Result<Expr, TlaSyntaxError> {
        self.advance(); // '['

        // 1. Record literal: `[a |-> e1, b |-> e2]`
        if matches!(self.peek_kind(), TokenKind::Ident(_))
            && self.peek_at(1).kind == TokenKind::MapsTo
        {
            let mut fields = Vec::new();
            loop {
                let (field, _) = self.expect_ident()?;
                self.expect(&TokenKind::MapsTo)?;
                let value = self.parse_expr(0)?;
                fields.push((field, value));
                if self.peek_kind() == &TokenKind::Comma {
                    self.advance();
                } else {
                    break;
                }
            }
            self.expect(&TokenKind::RBracket)?;
            return Ok(Expr::new(ExprKind::RecordLiteral(fields), span));
        }

        // 2. Record set: `[a : S1, b : S2]`
        if matches!(self.peek_kind(), TokenKind::Ident(_))
            && self.peek_at(1).kind == TokenKind::Colon
        {
            let mut fields = Vec::new();
            loop {
                let (field, _) = self.expect_ident()?;
                self.expect(&TokenKind::Colon)?;
                let domain = self.parse_expr(0)?;
                fields.push((field, domain));
                if self.peek_kind() == &TokenKind::Comma {
                    self.advance();
                } else {
                    break;
                }
            }
            self.expect(&TokenKind::RBracket)?;
            return Ok(Expr::new(ExprKind::RecordSet(fields), span));
        }

        // 3. Function literal: `[x \in S |-> e]` or `[x, y \in S |-> e]`
        if self.looks_like_bound_vars() {
            let bounds = self.parse_bound_vars_list()?;
            self.expect(&TokenKind::MapsTo)?;
            let body = self.parse_expr(0)?;
            self.expect(&TokenKind::RBracket)?;
            return Ok(Expr::new(ExprKind::FuncDef { bounds, body: Box::new(body) }, span));
        }

        let first = self.parse_expr(0)?;

        // 4. Function update: `[f EXCEPT ![k] = v, !.a = v]`
        if self.peek_kind() == &TokenKind::Except {
            self.advance();
            let updates = self.parse_except_updates()?;
            self.expect(&TokenKind::RBracket)?;
            return Ok(Expr::new(ExprKind::Except { base: Box::new(first), updates }, span));
        }

        // 5. Function set: `[S -> T]`
        if self.peek_kind() == &TokenKind::Arrow {
            self.advance();
            let codomain = self.parse_expr(0)?;
            self.expect(&TokenKind::RBracket)?;
            return Ok(Expr::new(
                ExprKind::FuncSet { domain: Box::new(first), codomain: Box::new(codomain) },
                span,
            ));
        }

        // 6. Stuttering action: `[A]_v`
        self.expect(&TokenKind::RBracket)?;
        let subscript = self.parse_action_subscript(span)?;
        Ok(Expr::new(
            ExprKind::StutterAction { action: Box::new(first), subscript: Box::new(subscript) },
            span,
        ))
    }

    fn parse_action_subscript(&mut self, bracket_span: Span) -> Result<Expr, TlaSyntaxError> {
        let sub_span = self.peek_span();
        match self.peek_kind().clone() {
            TokenKind::Underscore => {
                self.advance();
                self.parse_primary()
            }
            TokenKind::Ident(ident)
                if ident.strip_prefix('_').is_some_and(|stripped| !stripped.is_empty()) =>
            {
                self.advance();
                let stripped = ident.strip_prefix('_').expect("guard checked leading underscore");
                Ok(Expr::new(ExprKind::Ident(stripped.to_owned()), sub_span))
            }
            other => Err(TlaSyntaxError::parse(
                bracket_span,
                format!("expected action subscript '_vars' after ']', found {other:?}"),
            )),
        }
    }

    fn parse_except_updates(&mut self) -> Result<Vec<ExceptUpdate>, TlaSyntaxError> {
        let mut updates = Vec::new();
        loop {
            self.expect(&TokenKind::Bang)?;
            let mut path = Vec::new();
            loop {
                match self.peek_kind() {
                    TokenKind::LBracket => {
                        self.advance();
                        let indices = self.parse_expr_list(&TokenKind::RBracket)?;
                        self.expect(&TokenKind::RBracket)?;
                        path.push(ExceptPathPart::Index(indices));
                    }
                    TokenKind::Dot => {
                        self.advance();
                        let (field, _) = self.expect_ident()?;
                        path.push(ExceptPathPart::Field(field));
                    }
                    _ => break,
                }
            }
            if path.is_empty() {
                return Err(TlaSyntaxError::parse(
                    self.peek_span(),
                    "expected '[index]' or '.field' after '!' in EXCEPT",
                ));
            }
            self.expect(&TokenKind::Eq)?;
            let value = self.parse_expr(0)?;
            updates.push(ExceptUpdate { path, value });
            if self.peek_kind() == &TokenKind::Comma {
                self.advance();
            } else {
                break;
            }
        }
        Ok(updates)
    }

    fn looks_like_bound_vars(&self) -> bool {
        let mut offset = 0usize;
        if !matches!(self.peek_at(offset).kind, TokenKind::Ident(_)) {
            return false;
        }
        offset += 1;
        while self.peek_at(offset).kind == TokenKind::Comma {
            offset += 1;
            if !matches!(self.peek_at(offset).kind, TokenKind::Ident(_)) {
                return false;
            }
            offset += 1;
        }
        self.peek_at(offset).kind == TokenKind::InOp
    }

    fn parse_bound_vars_list(&mut self) -> Result<Vec<BoundVars>, TlaSyntaxError> {
        let mut bounds = Vec::new();
        loop {
            let names = self.parse_ident_list()?;
            self.expect(&TokenKind::InOp)?;
            let domain = self.parse_expr(0)?;
            bounds.push(BoundVars { names, domain });
            if self.peek_kind() == &TokenKind::Comma {
                self.advance();
            } else {
                break;
            }
        }
        Ok(bounds)
    }

    fn parse_expr_list(&mut self, terminator: &TokenKind) -> Result<Vec<Expr>, TlaSyntaxError> {
        let mut exprs = Vec::new();
        if self.peek_kind() == terminator {
            return Ok(exprs);
        }
        exprs.push(self.parse_expr(0)?);
        while self.peek_kind() == &TokenKind::Comma {
            self.advance();
            exprs.push(self.parse_expr(0)?);
        }
        Ok(exprs)
    }
}

fn split_fairness_prefix(name: &str) -> Option<(FairnessKind, &str)> {
    if let Some(rest) = name.strip_prefix("SF_") {
        Some((FairnessKind::Strong, rest))
    } else if let Some(rest) = name.strip_prefix("WF_") {
        Some((FairnessKind::Weak, rest))
    } else {
        None
    }
}

const fn prefix_unary_op(kind: &TokenKind) -> Option<(UnaryOp, u8)> {
    match kind {
        TokenKind::Not => Some((UnaryOp::Not, 6)),
        TokenKind::BoxOp => Some((UnaryOp::Box, 6)),
        TokenKind::Diamond => Some((UnaryOp::Diamond, 6)),
        TokenKind::Enabled => Some((UnaryOp::Enabled, 6)),
        TokenKind::Unchanged => Some((UnaryOp::Unchanged, 6)),
        TokenKind::Minus => Some((UnaryOp::Neg, 13)),
        TokenKind::Subset => Some((UnaryOp::Subset, 13)),
        TokenKind::Union => Some((UnaryOp::Union, 13)),
        TokenKind::Domain => Some((UnaryOp::Domain, 13)),
        _ => None,
    }
}

const fn infix_op(kind: &TokenKind) -> Option<(BinaryOp, u8, bool)> {
    match kind {
        TokenKind::Iff => Some((BinaryOp::Iff, 2, false)),
        TokenKind::Implies => Some((BinaryOp::Implies, 3, true)),
        TokenKind::LeadsTo => Some((BinaryOp::LeadsTo, 3, false)),
        TokenKind::Or => Some((BinaryOp::Or, 4, false)),
        TokenKind::And => Some((BinaryOp::And, 5, false)),
        TokenKind::Eq => Some((BinaryOp::Eq, 7, false)),
        TokenKind::Neq => Some((BinaryOp::Neq, 7, false)),
        TokenKind::Lt => Some((BinaryOp::Lt, 7, false)),
        TokenKind::Le => Some((BinaryOp::Le, 7, false)),
        TokenKind::Gt => Some((BinaryOp::Gt, 7, false)),
        TokenKind::Ge => Some((BinaryOp::Ge, 7, false)),
        TokenKind::InOp => Some((BinaryOp::In, 7, false)),
        TokenKind::NotIn => Some((BinaryOp::NotIn, 7, false)),
        TokenKind::SubsetEq => Some((BinaryOp::SubsetEq, 7, false)),
        TokenKind::DotDot => Some((BinaryOp::Range, 8, false)),
        TokenKind::Cup => Some((BinaryOp::Cup, 9, false)),
        TokenKind::Cap => Some((BinaryOp::Cap, 9, false)),
        TokenKind::SetMinus => Some((BinaryOp::SetMinus, 9, false)),
        TokenKind::Concat => Some((BinaryOp::Concat, 10, false)),
        TokenKind::Plus => Some((BinaryOp::Add, 11, false)),
        TokenKind::Minus => Some((BinaryOp::Sub, 11, false)),
        TokenKind::Star => Some((BinaryOp::Mul, 12, false)),
        TokenKind::Div => Some((BinaryOp::Div, 12, false)),
        TokenKind::Percent => Some((BinaryOp::Mod, 12, false)),
        TokenKind::Cartesian => Some((BinaryOp::Cartesian, 12, false)),
        _ => None,
    }
}
