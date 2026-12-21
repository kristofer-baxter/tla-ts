use tla_core::Symbol;
pub use tla_liveness::ActionFairness;

use crate::domains::ArgTemplate;
use crate::value::FnId;

/// Binding pattern used in variable declarations, parameters, and `for..of` loops.
#[derive(Clone, Debug)]
pub enum Pattern {
    Ident(Symbol),
    Array { elements: Vec<Option<Pattern>>, rest: Option<Box<Pattern>> },
    Object { props: Vec<(Symbol, Pattern, Option<Expr>)>, rest: Option<Symbol> },
    Assign { left: Box<Pattern>, default: Box<Expr> },
}

/// Function parameter definition.
#[derive(Clone, Debug)]
pub struct ParamDef {
    pub pattern: Pattern,
    pub default: Option<Expr>,
    pub is_rest: bool,
}

/// Lowered function body (for function declarations, expressions, arrows, and methods).
#[derive(Clone, Debug)]
pub struct FnDef {
    pub name: Option<Symbol>,
    pub params: Vec<ParamDef>,
    pub body: Vec<Stmt>,
    pub is_async: bool,
    pub is_arrow: bool,
}

/// Lowered class definition.
#[derive(Clone, Debug)]
pub struct ClassDef {
    pub name: Symbol,
    pub super_expr: Option<Expr>,
    pub ctor: Option<FnId>,
    pub field_init_fn: Option<FnId>,
    pub instance_fields: Vec<(Symbol, Option<Expr>)>,
    pub methods: Vec<(Symbol, FnId)>,
    pub getters: Vec<(Symbol, FnId)>,
    pub setters: Vec<(Symbol, FnId)>,
    pub static_methods: Vec<(Symbol, FnId)>,
    pub static_getters: Vec<(Symbol, FnId)>,
    pub static_setters: Vec<(Symbol, FnId)>,
    pub static_fields: Vec<(Symbol, Option<Expr>)>,
}

/// Unary operators.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum UnaryOp {
    Not,
    Neg,
    Plus,
    BitNot,
    Typeof,
    Void,
}

/// Update operators (`++` / `--`).
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum UpdateOp {
    Inc,
    Dec,
}

/// Binary operators.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum BinaryOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Pow,
    StrictEq,
    StrictNe,
    LooseEq,
    LooseNe,
    Lt,
    Le,
    Gt,
    Ge,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    UShr,
    In,
    Instanceof,
}

/// Short-circuiting logical operators.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum LogicalOp {
    And,
    Or,
    Nullish,
}

/// Assignment operators.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum AssignOp {
    Assign,
    AddAssign,
    SubAssign,
    MulAssign,
    DivAssign,
    RemAssign,
    AndAssign,
    OrAssign,
    NullishAssign,
}

/// Assignment target.
#[derive(Clone, Debug)]
pub enum AssignTarget {
    Ident(Symbol),
    Member { object: Box<Expr>, property: MemberKey },
}

/// Property key in member access or object literals.
#[derive(Clone, Debug)]
pub enum MemberKey {
    Static(Symbol),
    Computed(Box<Expr>),
}

/// An element inside an array literal or argument list.
#[derive(Clone, Debug)]
pub enum CallArg {
    Expr(Expr),
    Spread(Expr),
}

/// Property entry inside an object literal.
#[derive(Clone, Debug)]
pub enum ObjectProp {
    KeyValue { key: MemberKey, value: Expr },
    Getter { key: MemberKey, fn_id: FnId },
    Setter { key: MemberKey, fn_id: FnId },
    Spread(Expr),
}

/// Lowered JavaScript / TypeScript expression.
#[derive(Clone, Debug)]
pub enum Expr {
    Undefined,
    Null,
    Bool(bool),
    Num(f64),
    Str(Symbol),
    This,
    Super,
    Ident(Symbol),
    Array(Vec<CallArg>),
    Object(Vec<ObjectProp>),
    Function(FnId),
    Template { quasis: Vec<Symbol>, exprs: Vec<Expr> },
    Unary { op: UnaryOp, arg: Box<Expr> },
    Delete { object: Box<Expr>, property: MemberKey, optional: bool },
    Update { op: UpdateOp, prefix: bool, target: AssignTarget },
    Binary { op: BinaryOp, left: Box<Expr>, right: Box<Expr> },
    Logical { op: LogicalOp, left: Box<Expr>, right: Box<Expr> },
    Conditional { test: Box<Expr>, consequent: Box<Expr>, alternate: Box<Expr> },
    Assign { op: AssignOp, target: AssignTarget, value: Box<Expr> },
    Member { object: Box<Expr>, property: MemberKey, optional: bool },
    Chain(Box<Expr>),
    Call { callee: Box<Expr>, args: Vec<CallArg>, optional: bool },
    New { callee: Box<Expr>, args: Vec<CallArg> },
    Await(Box<Expr>),
    Sequence(Vec<Expr>),
}

/// Variable declarator inside `let`/`const`/`var`.
#[derive(Clone, Debug)]
pub struct VarDeclarator {
    pub pattern: Pattern,
    pub init: Option<Expr>,
}

/// `switch` case clause.
#[derive(Clone, Debug)]
pub struct SwitchCase {
    pub test: Option<Expr>,
    pub consequent: Vec<Stmt>,
}

/// Lowered JavaScript / TypeScript statement.
#[derive(Clone, Debug)]
pub enum Stmt {
    Empty,
    Expr(Expr),
    Block(Vec<Stmt>),
    VarDecl {
        decls: Vec<VarDeclarator>,
        is_var: bool,
    },
    FnDecl {
        name: Symbol,
        fn_id: FnId,
    },
    ClassDecl(ClassDef),
    If {
        test: Expr,
        consequent: Box<Stmt>,
        alternate: Option<Box<Stmt>>,
    },
    While {
        test: Expr,
        body: Box<Stmt>,
    },
    DoWhile {
        body: Box<Stmt>,
        test: Expr,
    },
    For {
        init: Option<Box<Stmt>>,
        test: Option<Expr>,
        update: Option<Expr>,
        body: Box<Stmt>,
    },
    ForOf {
        binding: Pattern,
        iterable: Expr,
        body: Box<Stmt>,
    },
    ForIn {
        binding: Pattern,
        object: Expr,
        body: Box<Stmt>,
    },
    Switch {
        discriminant: Expr,
        cases: Vec<SwitchCase>,
    },
    Try {
        block: Vec<Stmt>,
        catch_param: Option<Pattern>,
        catch_body: Option<Vec<Stmt>>,
        finally_body: Option<Vec<Stmt>>,
    },
    Return(Option<Expr>),
    Throw(Expr),
    Break,
    Continue,
}

/// Exported action metadata for `HeapModel`.
#[derive(Clone, Debug)]
pub struct HeapAction {
    pub name: &'static str,
    pub symbol: Symbol,
    pub arg_tuples: Vec<Vec<ArgTemplate>>,
    pub arg_labels: Vec<&'static str>,
    pub expects_throw: bool,
    pub fairness: ActionFairness,
}

/// Exported invariant metadata for `HeapModel`.
#[derive(Clone, Debug)]
pub struct HeapInvariant {
    pub name: &'static str,
    pub symbol: Symbol,
}

/// Temporal property kind for `HeapModel`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HeapTemporalKind {
    Always,
    AlwaysAction,
    Eventually,
    AlwaysEventually,
    EventuallyAlways,
    LeadsTo { target: Symbol },
}

/// Exported temporal property metadata for `HeapModel`.
#[derive(Clone, Debug)]
pub struct HeapTemporalProp {
    pub name: &'static str,
    pub symbol: Symbol,
    pub kind: HeapTemporalKind,
    pub arg_tuples: Vec<Vec<ArgTemplate>>,
}

/// Uninitialized top-level state variable with its finite initial domain.
#[derive(Clone, Debug)]
pub struct UninitStateVar {
    pub name: Symbol,
    pub domain: Vec<ArgTemplate>,
}

/// An import binding resolved to a dependency module index in `HeapModule::dep_modules`.
#[derive(Clone, Debug)]
pub enum ImportBinding {
    Named { local: Symbol, source_mod: usize, exported: Symbol },
    Default { local: Symbol, source_mod: usize },
    Namespace { local: Symbol, source_mod: usize },
}

/// An export entry produced by a dependency module.
#[derive(Clone, Debug)]
pub enum ExportBinding {
    Local { exported: Symbol, local: Symbol },
    ReExport { exported: Symbol, source_mod: usize, source_exported: Symbol },
    ReExportAll { source_mod: usize },
}

/// A lowered dependency module executed in its own isolated lexical environment.
#[derive(Clone, Debug)]
pub struct DepModule {
    pub imports: Vec<ImportBinding>,
    pub stmts: Vec<Stmt>,
    pub exports: Vec<ExportBinding>,
}

/// Complete lowered TypeScript/JS module ready for `HeapModel` execution.
#[derive(Clone, Debug)]
pub struct HeapModule {
    pub functions: Vec<FnDef>,
    pub dep_modules: Vec<DepModule>,
    pub entry_imports: Vec<ImportBinding>,
    pub top_level: Vec<Stmt>,
    pub uninit_vars: Vec<UninitStateVar>,
    pub actions: Vec<HeapAction>,
    pub invariants: Vec<HeapInvariant>,
    pub temporal_properties: Vec<HeapTemporalProp>,
    pub skipped: Vec<String>,
}
