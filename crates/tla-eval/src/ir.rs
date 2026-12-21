use std::sync::OnceLock;

use tla_core::{Symbol, Value, intern};
pub use tla_liveness::ActionFairness;

/// Returns the canonical `Value` representing JavaScript `undefined`.
#[inline]
pub fn undefined_value() -> Value {
    static SYM: OnceLock<Symbol> = OnceLock::new();
    Value::ModelValue(*SYM.get_or_init(|| intern("undefined")))
}

/// Returns the canonical `Value` representing JavaScript `null`.
#[inline]
pub fn null_value() -> Value {
    static SYM: OnceLock<Symbol> = OnceLock::new();
    Value::ModelValue(*SYM.get_or_init(|| intern("null")))
}

#[inline]
pub fn is_undefined(value: &Value) -> bool {
    *value == undefined_value()
}

#[inline]
pub fn is_null(value: &Value) -> bool {
    *value == null_value()
}

#[inline]
pub fn is_nullish(value: &Value) -> bool {
    is_undefined(value) || is_null(value)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnaryOp {
    Not,
    Neg,
    Plus,
    TypeOf,
    BitNot,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinaryOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Eq,
    Neq,
    LooseEq,
    LooseNeq,
    Lt,
    Lte,
    Gt,
    Gte,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LogicalOp {
    And,
    Or,
    NullishCoalesce,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AssignOp {
    Assign,
    AddAssign,
    SubAssign,
    MulAssign,
    DivAssign,
    ModAssign,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UpdateOp {
    Inc,
    Dec,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CollectionKind {
    Map,
    Set,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IterKind {
    Keys,
    Values,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VarRef {
    State(usize),
    Local(usize),
}

#[derive(Debug, Clone)]
pub enum AssignTarget {
    Var(VarRef),
    Member { base: VarRef, path: Vec<PathStep> },
}

#[derive(Debug, Clone)]
pub enum PathStep {
    Property(Symbol),
    Index(Expr),
}

#[derive(Debug, Clone)]
pub enum ArrayItem {
    Expr(Expr),
    Spread(Expr),
}

#[derive(Debug, Clone)]
pub enum ObjectProp {
    KeyValue(Symbol, Expr),
    Spread(Expr),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MethodKind {
    Get,
    Has,
    Set,
    Delete,
    Clear,
    Add,
    Keys,
    Values,
    Entries,
    Push,
    Pop,
    Shift,
    Includes,
    IndexOf,
    Slice,
    Filter,
    Map,
    Some,
    Every,
    StartsWith,
    EndsWith,
    Trim,
    Other(Symbol),
}

impl MethodKind {
    pub fn from_name(name: &str) -> Self {
        match name {
            "get" => Self::Get,
            "has" => Self::Has,
            "set" => Self::Set,
            "delete" => Self::Delete,
            "clear" => Self::Clear,
            "add" => Self::Add,
            "keys" => Self::Keys,
            "values" => Self::Values,
            "entries" => Self::Entries,
            "push" => Self::Push,
            "pop" => Self::Pop,
            "shift" => Self::Shift,
            "includes" => Self::Includes,
            "indexOf" => Self::IndexOf,
            "slice" => Self::Slice,
            "filter" => Self::Filter,
            "map" => Self::Map,
            "some" => Self::Some,
            "every" => Self::Every,
            "startsWith" => Self::StartsWith,
            "endsWith" => Self::EndsWith,
            "trim" => Self::Trim,
            other => Self::Other(intern(other)),
        }
    }

    #[inline]
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Get => "get",
            Self::Has => "has",
            Self::Set => "set",
            Self::Delete => "delete",
            Self::Clear => "clear",
            Self::Add => "add",
            Self::Keys => "keys",
            Self::Values => "values",
            Self::Entries => "entries",
            Self::Push => "push",
            Self::Pop => "pop",
            Self::Shift => "shift",
            Self::Includes => "includes",
            Self::IndexOf => "indexOf",
            Self::Slice => "slice",
            Self::Filter => "filter",
            Self::Map => "map",
            Self::Some => "some",
            Self::Every => "every",
            Self::StartsWith => "startsWith",
            Self::EndsWith => "endsWith",
            Self::Trim => "trim",
            Self::Other(sym) => sym.as_str(),
        }
    }
}

#[derive(Debug, Clone)]
pub enum Callee {
    Helper(usize),
    Method { object: Box<Expr>, target: Option<AssignTarget>, method: MethodKind },
    IteratorNext { object: Box<Expr>, kind: IterKind },
    MathMethod(Symbol),
    ArrayFrom,
    ObjectKeys,
    ProcessExit,
}

#[derive(Debug, Clone)]
pub enum ArrowBody {
    Expr(Box<Expr>),
    Block(Vec<Stmt>),
}

#[derive(Debug, Clone)]
pub struct ArrowFn {
    pub param_slots: Vec<usize>,
    pub local_count: usize,
    pub body: ArrowBody,
}

#[derive(Debug, Clone)]
pub enum Expr {
    Literal(Value),
    StateVar(usize),
    LocalVar(usize),
    ConstRef(usize),
    Template { quasis: Vec<String>, exprs: Vec<Expr> },
    Unary { op: UnaryOp, arg: Box<Expr> },
    Binary { op: BinaryOp, left: Box<Expr>, right: Box<Expr> },
    Logical { op: LogicalOp, left: Box<Expr>, right: Box<Expr> },
    Conditional { test: Box<Expr>, consequent: Box<Expr>, alternate: Box<Expr> },
    Array(Vec<ArrayItem>),
    Object(Vec<ObjectProp>),
    Member { object: Box<Expr>, property: Symbol },
    Index { object: Box<Expr>, index: Box<Expr> },
    Assign { target: AssignTarget, op: AssignOp, value: Box<Expr> },
    Update { target: AssignTarget, op: UpdateOp, prefix: bool },
    Call { callee: Callee, args: Vec<Expr> },
    NewCollection { kind: CollectionKind, args: Vec<Expr> },
    Arrow(Box<ArrowFn>),
}

#[derive(Debug, Clone)]
pub struct SwitchCase {
    pub test: Option<Expr>,
    pub consequent: Vec<Stmt>,
}

#[derive(Debug, Clone)]
pub enum Stmt {
    VarDecl {
        slot: usize,
        init: Option<Expr>,
    },
    Expr(Expr),
    Block(Vec<Stmt>),
    If {
        test: Expr,
        consequent: Box<Stmt>,
        alternate: Option<Box<Stmt>>,
    },
    While {
        test: Expr,
        body: Box<Stmt>,
    },
    For {
        init: Option<Box<Stmt>>,
        test: Option<Expr>,
        update: Option<Expr>,
        body: Box<Stmt>,
    },
    ForOf {
        slot: usize,
        iterable: Expr,
        body: Box<Stmt>,
    },
    Switch {
        discriminant: Expr,
        cases: Vec<SwitchCase>,
    },
    Return(Option<Expr>),
    Throw(Expr),
    Try {
        block: Vec<Stmt>,
        catch_slot: Option<usize>,
        catch_block: Option<Vec<Stmt>>,
        finally_block: Option<Vec<Stmt>>,
    },
    Break,
    Continue,
    ProcessExit,
    Empty,
}

#[derive(Debug, Clone)]
pub struct HelperFn {
    pub name: String,
    pub param_slots: Vec<usize>,
    pub local_count: usize,
    pub body: Vec<Stmt>,
    pub unsupported: Option<String>,
}

#[derive(Debug, Clone)]
pub struct ActionDef {
    pub name: &'static str,
    pub param_names: Vec<String>,
    pub param_slots: Vec<usize>,
    pub local_count: usize,
    pub body: Vec<Stmt>,
    pub arg_tuples: Vec<Vec<Value>>,
    pub arg_labels: Vec<&'static str>,
    pub expects_throw: bool,
    pub fairness: ActionFairness,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TemporalPropKind {
    Always,
    AlwaysAction,
    Eventually,
    AlwaysEventually,
    EventuallyAlways,
    LeadsTo { target_helper: usize },
}

#[derive(Debug, Clone)]
pub struct TemporalPropDef {
    pub name: &'static str,
    pub kind: TemporalPropKind,
    pub param_slots: Vec<usize>,
    pub local_count: usize,
    pub body: Vec<Stmt>,
    pub arg_tuples: Vec<Vec<Value>>,
}

#[derive(Debug, Clone)]
pub struct InvariantDef {
    pub name: &'static str,
    pub local_count: usize,
    pub body: Vec<Stmt>,
}

#[derive(Debug, Clone)]
pub struct StateVarDef {
    pub name: String,
    pub symbol: Symbol,
    pub initial_values: Vec<Value>,
}

#[derive(Debug, Clone)]
pub struct LoweredModule {
    pub path: String,
    pub state_vars: Vec<StateVarDef>,
    pub constants: Vec<Value>,
    pub helpers: Vec<HelperFn>,
    pub init_guards: Vec<(Stmt, usize)>,
    pub actions: Vec<ActionDef>,
    pub invariants: Vec<InvariantDef>,
    pub temporal_properties: Vec<TemporalPropDef>,
    pub skipped: Vec<crate::error::EvalUnsupported>,
}
