use crate::error::Span;

/// A parsed TLA+ module (`---- MODULE Name ---- ... ====`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Module {
    pub name: String,
    pub extends: Vec<String>,
    pub constants: Vec<String>,
    pub variables: Vec<String>,
    pub operators: Vec<OperatorDef>,
    pub assumptions: Vec<AssumeDef>,
    pub theorems: Vec<TheoremDef>,
}

/// An operator definition (`Op == expr` or `Op(a, b) == expr`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OperatorDef {
    pub name: String,
    pub params: Vec<String>,
    pub body: Expr,
    pub is_local: bool,
    pub span: Span,
}

/// An `ASSUME` / `ASSUMPTION` / `AXIOM` declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AssumeDef {
    pub name: Option<String>,
    pub body: Expr,
    pub span: Span,
}

/// A `THEOREM` declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TheoremDef {
    pub name: Option<String>,
    pub body: Expr,
    pub span: Span,
}

/// Quantifier or builder domain binding: `x, y \in S`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BoundVars {
    pub names: Vec<String>,
    pub domain: Expr,
}

/// One path segment inside `[f EXCEPT ![k] = v, !.a = v]`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExceptPathPart {
    Index(Vec<Expr>),
    Field(String),
}

/// One update clause inside `EXCEPT`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExceptUpdate {
    pub path: Vec<ExceptPathPart>,
    pub value: Expr,
}

/// One arm of a `CASE c -> e` expression.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CaseArm {
    pub guard: Expr,
    pub body: Expr,
}

/// Unary prefix/postfix operators.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnaryOp {
    Not,
    Neg,
    Prime,
    Subset,
    Union,
    Domain,
    Enabled,
    Unchanged,
    Box,
    Diamond,
}

/// Binary infix operators.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BinaryOp {
    And,
    Or,
    Implies,
    Iff,
    LeadsTo,
    Eq,
    Neq,
    Lt,
    Le,
    Gt,
    Ge,
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Range,
    In,
    NotIn,
    SubsetEq,
    Cup,
    Cap,
    SetMinus,
    Concat,
    Cartesian,
}

/// Quantifier kind.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Quantifier {
    Forall,
    Exists,
}

/// Fairness operator kind (`WF_v(A)` / `SF_v(A)`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FairnessKind {
    Weak,
    Strong,
}

/// A TLA+ expression or action AST node.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

impl Expr {
    #[inline]
    pub const fn new(kind: ExprKind, span: Span) -> Self {
        Self { kind, span }
    }
}

/// Expression variants.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExprKind {
    Bool(bool),
    Int(i64),
    Str(String),
    Ident(String),
    At,
    Unary { op: UnaryOp, expr: Box<Expr> },
    Binary { op: BinaryOp, left: Box<Expr>, right: Box<Expr> },
    Call { name: String, args: Vec<Expr> },
    FuncApply { func: Box<Expr>, args: Vec<Expr> },
    FieldAccess { record: Box<Expr>, field: String },
    Tuple(Vec<Expr>),
    SetEnum(Vec<Expr>),
    SetFilter { var: String, domain: Box<Expr>, predicate: Box<Expr> },
    SetMap { body: Box<Expr>, bounds: Vec<BoundVars> },
    Quantifier { kind: Quantifier, bounds: Vec<BoundVars>, body: Box<Expr> },
    Choose { var: String, domain: Option<Box<Expr>>, body: Box<Expr> },
    FuncDef { bounds: Vec<BoundVars>, body: Box<Expr> },
    FuncSet { domain: Box<Expr>, codomain: Box<Expr> },
    RecordLiteral(Vec<(String, Expr)>),
    RecordSet(Vec<(String, Expr)>),
    Except { base: Box<Expr>, updates: Vec<ExceptUpdate> },
    If { cond: Box<Expr>, then_branch: Box<Expr>, else_branch: Box<Expr> },
    Let { defs: Vec<OperatorDef>, body: Box<Expr> },
    Case { arms: Vec<CaseArm>, other: Option<Box<Expr>> },
    StutterAction { action: Box<Expr>, subscript: Box<Expr> },
    Fairness { kind: FairnessKind, subscript: Box<Expr>, action: Box<Expr> },
}
