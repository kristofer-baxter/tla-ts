use std::borrow::Cow;
use std::collections::HashMap;
use std::sync::{Arc, OnceLock, RwLock};

use tla_core::{Symbol, Value};
use tla_fp64::Fp64Table;
use tla_liveness::{LivenessOptions, LivenessOutcome, LivenessStats};

use crate::ast::{BinaryOp, Module, Quantifier, UnaryOp};
use crate::cfg::{CfgConfig, parse_cfg};
use crate::error::TlaSyntaxError;
pub(crate) use crate::eval_compile::Compiler;
pub(crate) use crate::eval_helpers::{make_function, make_set, mix_var_fp, value_cmp_fast};
use crate::liveness::{TlaLivenessData, run_tla_liveness};
use crate::packed::{MAX_PACKED_VARS, PackedModel};
use crate::parser::parse_module;

/// Interns a dynamic label string to `&'static str` for `tla_core` action/invariant names.
pub(crate) fn intern_static_label(text: &str) -> &'static str {
    static LABELS: OnceLock<RwLock<HashMap<String, &'static str>>> = OnceLock::new();
    let table = LABELS.get_or_init(|| RwLock::new(HashMap::new()));
    if let Ok(reader) = table.read()
        && let Some(&existing) = reader.get(text)
    {
        return existing;
    }
    let mut writer = table.write().expect("label table lock poisoned");
    if let Some(&existing) = writer.get(text) {
        return existing;
    }
    let leaked: &'static str = Box::leak(text.to_owned().into_boxed_str());
    writer.insert(text.to_owned(), leaked);
    leaked
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum StateRepr {
    Packed1(u64),
    PackedN(Box<[u64; MAX_PACKED_VARS]>),
    General(Arc<[Value]>),
}

impl StateRepr {
    #[inline]
    pub(crate) fn from_packed1(packed: u64) -> Self {
        Self::Packed1(packed)
    }

    #[inline]
    pub(crate) fn from_packed_words(words: [u64; MAX_PACKED_VARS]) -> Self {
        Self::PackedN(Box::new(words))
    }
}

/// Runtime state of a TLA+ specification checked by `tla_core`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TlaState {
    pub(crate) repr: StateRepr,
    pub runtime_violation: Option<&'static str>,
    pub(crate) fp: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum BuiltinSetKind {
    Nat,
    Int,
    Boolean,
    String,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum BuiltinOp {
    Cardinality,
    Len,
    Head,
    Tail,
    Append,
    SubSeq,
    Seq,
    SelectSeq,
}

#[derive(Clone, Debug)]
pub(crate) struct CompiledBound {
    pub(crate) var_count: usize,
    pub(crate) domain: CompiledExpr,
}

#[derive(Clone, Debug)]
pub(crate) enum CompiledExceptPath {
    Index(Vec<CompiledExpr>),
    Field(Symbol),
}

#[derive(Clone, Debug)]
pub(crate) struct CompiledExceptUpdate {
    pub(crate) path: Vec<CompiledExceptPath>,
    pub(crate) value: CompiledExpr,
}

#[derive(Clone, Debug)]
pub(crate) struct CompiledCaseArm {
    pub(crate) guard: CompiledExpr,
    pub(crate) body: CompiledExpr,
}

#[derive(Clone, Debug)]
pub(crate) struct CompiledOp {
    pub(crate) name: &'static str,
    pub(crate) body: CompiledExpr,
    pub(crate) let_scope_len: usize,
    pub(crate) is_const: bool,
}

pub(crate) type ActionCont<'a> =
    &'a mut dyn FnMut(&mut [Option<Value>], &mut Vec<Value>) -> Result<bool, TlaSyntaxError>;

/// Borrowed evaluation context shared across value, boolean, set, and EXCEPT evaluators.
#[derive(Clone, Copy)]
pub(crate) struct EvalCtx<'a> {
    pub(crate) current: &'a [Value],
    pub(crate) next: &'a [Option<Value>],
    pub(crate) frame_base: usize,
    pub(crate) except_old: Option<&'a Value>,
    pub(crate) let_ops: &'a [CompiledOp],
    pub(crate) is_init: bool,
}

impl<'a> EvalCtx<'a> {
    #[inline]
    pub(crate) const fn new(
        current: &'a [Value],
        next: &'a [Option<Value>],
        is_init: bool,
    ) -> Self {
        Self { current, next, frame_base: 0, except_old: None, let_ops: &[], is_init }
    }

    #[inline]
    pub(crate) const fn with_frame(self, frame_base: usize, let_ops: &'a [CompiledOp]) -> Self {
        Self { frame_base, except_old: None, let_ops, ..self }
    }

    #[inline]
    pub(crate) const fn with_except_old(self, except_old: Option<&'a Value>) -> Self {
        Self { except_old, ..self }
    }

    #[inline]
    pub(crate) const fn with_let_ops(self, let_ops: &'a [CompiledOp]) -> Self {
        Self { let_ops, ..self }
    }
}

/// Mutable action evaluation environment for `Init` and `Next` backtracking.
pub(crate) struct ActionEnv<'a> {
    pub(crate) current: &'a [Value],
    pub(crate) next: &'a mut [Option<Value>],
    pub(crate) locals: &'a mut Vec<Value>,
    pub(crate) frame_base: usize,
    pub(crate) let_ops: &'a [CompiledOp],
    pub(crate) is_init: bool,
}

impl ActionEnv<'_> {
    #[inline]
    pub(crate) fn split_eval(&mut self) -> (EvalCtx<'_>, &mut Vec<Value>) {
        let ctx = EvalCtx {
            current: self.current,
            next: &*self.next,
            frame_base: self.frame_base,
            except_old: None,
            let_ops: self.let_ops,
            is_init: self.is_init,
        };
        (ctx, self.locals)
    }
}

#[derive(Clone, Debug)]
pub(crate) enum CompiledExpr {
    Literal(Value),
    Var(usize),
    PrimedVar(usize),
    Local(usize),
    At,
    BuiltinSet(BuiltinSetKind),
    BuiltinCall { op: BuiltinOp, args: Vec<CompiledExpr> },
    OpCall { op_id: usize, args: Vec<CompiledExpr> },
    Unary { op: UnaryOp, expr: Box<CompiledExpr> },
    Binary { op: BinaryOp, left: Box<CompiledExpr>, right: Box<CompiledExpr> },
    AndList(Vec<CompiledExpr>),
    OrList(Vec<CompiledExpr>),
    Unchanged(Vec<usize>),
    FuncApply { func: Box<CompiledExpr>, args: Vec<CompiledExpr> },
    FieldAccess { record: Box<CompiledExpr>, field: Symbol },
    Tuple(Vec<CompiledExpr>),
    SetEnum(Vec<CompiledExpr>),
    SetFilter { domain: Box<CompiledExpr>, predicate: Box<CompiledExpr> },
    SetMap { body: Box<CompiledExpr>, bounds: Vec<CompiledBound> },
    Quantifier { kind: Quantifier, bounds: Vec<CompiledBound>, body: Box<CompiledExpr> },
    Choose { domain: Box<CompiledExpr>, body: Box<CompiledExpr> },
    FuncDef { bounds: Vec<CompiledBound>, body: Box<CompiledExpr> },
    FuncSet { domain: Box<CompiledExpr>, codomain: Box<CompiledExpr> },
    RecordLiteral(Vec<(Symbol, CompiledExpr)>),
    RecordSet(Vec<(Symbol, CompiledExpr)>),
    Except { base: Box<CompiledExpr>, updates: Vec<CompiledExceptUpdate> },
    If { cond: Box<CompiledExpr>, then_branch: Box<CompiledExpr>, else_branch: Box<CompiledExpr> },
    Let { defs: Vec<CompiledOp>, body: Box<CompiledExpr> },
    Case { arms: Vec<CompiledCaseArm>, other: Option<Box<CompiledExpr>> },
}

pub(crate) enum ValueRef<'a> {
    Borrowed(&'a Value),
    Owned(Value),
}

impl ValueRef<'_> {
    #[inline]
    pub(crate) fn as_ref(&self) -> &Value {
        match self {
            Self::Borrowed(val) => val,
            Self::Owned(val) => val,
        }
    }
}

/// A compiled TLA+ specification ready to run on `tla_core::check_bfs` / `check_dfid`.
pub struct TlaSpecModel {
    pub(crate) module_name: String,
    pub(crate) var_names: Vec<String>,
    pub(crate) ops: Vec<CompiledOp>,
    pub(crate) const_cache: Vec<OnceLock<Value>>,
    pub(crate) init: CompiledExpr,
    pub(crate) next: CompiledExpr,
    pub(crate) invariants: Vec<(&'static str, CompiledExpr)>,
    pub(crate) constraints: Vec<(&'static str, CompiledExpr)>,
    pub(crate) check_deadlock: bool,
    pub(crate) fp_table: Fp64Table,
    pub(crate) packed: Option<PackedModel>,
    pub(crate) liveness: Option<TlaLivenessData>,
}

impl TlaSpecModel {
    /// Parses and compiles a `.tla` source string together with its `.cfg` configuration.
    pub fn from_sources(tla_src: &str, cfg_src: &str) -> Result<Self, TlaSyntaxError> {
        let module = parse_module(tla_src)?;
        let cfg = parse_cfg(cfg_src)?;
        Self::from_parsed(&module, &cfg)
    }

    /// Compiles an already-parsed `Module` and `CfgConfig`.
    pub fn from_parsed(module: &Module, cfg: &CfgConfig) -> Result<Self, TlaSyntaxError> {
        let mut compiler = Compiler::new(module, cfg)?;
        compiler.compile_model()
    }

    pub fn module_name(&self) -> &str {
        &self.module_name
    }

    pub fn var_names(&self) -> &[String] {
        &self.var_names
    }

    pub const fn check_deadlock(&self) -> bool {
        self.check_deadlock
    }

    pub const fn has_liveness_properties(&self) -> bool {
        self.liveness.is_some()
    }

    pub fn check_liveness(&self, options: LivenessOptions) -> LivenessOutcome<TlaState> {
        let Some(data) = &self.liveness else {
            return LivenessOutcome::Ok(LivenessStats {
                distinct_states: 0,
                state_transitions: 0,
                product_nodes: 0,
                product_edges: 0,
                sccs_checked: 0,
            });
        };
        run_tla_liveness(self, data, options)
    }

    #[doc(hidden)]
    pub fn disable_packed(&mut self) {
        self.packed = None;
    }

    pub(crate) fn decode_state_vars<'a>(&self, state: &'a TlaState) -> Cow<'a, [Value]> {
        if let Some(packed) = &self.packed
            && !matches!(state.repr, StateRepr::General(_))
        {
            let words = packed.unpack_repr(&state.repr);
            return Cow::Owned(packed.decode_vars(&words));
        }
        if let StateRepr::General(vars) = &state.repr {
            return Cow::Borrowed(vars);
        }
        Cow::Owned(Vec::new())
    }

    pub(crate) fn eval_bool_public(
        &self,
        expr: &CompiledExpr,
        current: &[Value],
        next: &[Option<Value>],
        locals: &mut Vec<Value>,
    ) -> Result<bool, TlaSyntaxError> {
        self.eval_bool(expr, EvalCtx::new(current, next, false), locals)
    }

    pub(crate) fn eval_value_public(
        &self,
        expr: &CompiledExpr,
        current: &[Value],
        next: &[Option<Value>],
        locals: &mut Vec<Value>,
    ) -> Result<Value, TlaSyntaxError> {
        self.eval_value(expr, EvalCtx::new(current, next, false), locals)
    }

    pub(crate) fn eval_value_const(
        &self,
        expr: &CompiledExpr,
        locals: &mut Vec<Value>,
    ) -> Result<Value, TlaSyntaxError> {
        self.eval_value(expr, EvalCtx::new(&[], &[], false), locals)
    }

    #[doc(hidden)]
    pub const fn is_packed(&self) -> bool {
        self.packed.is_some()
    }
}
