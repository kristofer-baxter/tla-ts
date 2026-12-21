use std::sync::Arc;

use tla_core::{Transition, Value, splitmix64};

use crate::ast::{BinaryOp, Quantifier, UnaryOp};
use crate::error::TlaSyntaxError;
use crate::eval::{
    BuiltinOp, BuiltinSetKind, CompiledBound, CompiledExceptPath, CompiledExpr, CompiledOp,
    StateRepr, TlaSpecModel, TlaState, intern_static_label, make_function, make_set,
    value_cmp_fast,
};

pub(crate) const MAX_PACKED_VARS: usize = 8;
const MAX_PACKED_LOCALS: usize = 8;
const SEQ_LEN_MASK: u64 = 0xff;
const SEQ_LEN_BITS: u32 = 8;
const PACKED_FP_SEED: u64 = 0x243f_6a88_85a3_08d3;
const PACKED_FP_GAMMA: u64 = 0x9e37_79b9_7f4a_7c15;

trait PackedState: Copy {
    fn read_var(self, var: usize) -> u64;
    fn raw_packed(self) -> u64;
}

impl PackedState for &[u64; MAX_PACKED_VARS] {
    #[inline]
    fn read_var(self, var: usize) -> u64 {
        self[var]
    }

    #[inline]
    fn raw_packed(self) -> u64 {
        0
    }
}

#[derive(Clone, Copy)]
struct Packed1View<'a> {
    packed: u64,
    shifts: &'a [u32; MAX_PACKED_VARS],
    masks: &'a [u64; MAX_PACKED_VARS],
}

impl PackedState for Packed1View<'_> {
    #[inline]
    fn read_var(self, var: usize) -> u64 {
        (self.packed >> self.shifts[var]) & self.masks[var]
    }

    #[inline]
    fn raw_packed(self) -> u64 {
        self.packed
    }
}

#[cold]
fn eval_violation_label(message: &str) -> &'static str {
    intern_static_label(&TlaSyntaxError::eval(message).to_string())
}

#[derive(Clone, Debug)]
enum VarDomain {
    Scalar { values: Vec<Value> },
    BitSet { universe: Vec<Value> },
    Func { domain: Vec<Value>, codomain: Vec<Value>, bits_per_slot: u32, slot_mask: u64 },
    Seq { elem_values: Vec<Value>, bits_per_elem: u32, elem_mask: u64, max_len: usize },
}

impl VarDomain {
    fn bit_width(&self) -> u32 {
        match self {
            Self::Scalar { values } => bits_for_cardinality(values.len()),
            Self::BitSet { universe } => u32::try_from(universe.len()).unwrap_or(64),
            Self::Func { domain, bits_per_slot, .. } => {
                u32::try_from(domain.len()).unwrap_or(64) * *bits_per_slot
            }
            Self::Seq { bits_per_elem, max_len, .. } => {
                SEQ_LEN_BITS + u32::try_from(*max_len).unwrap_or(64 - SEQ_LEN_BITS) * *bits_per_elem
            }
        }
    }

    fn encode(&self, val: &Value) -> Option<u64> {
        match self {
            Self::Scalar { values } => find_value_index(values, val).map(|idx| idx as u64),
            Self::BitSet { universe } => {
                let Value::Set(elems) = val else {
                    return None;
                };
                let mut mask = 0u64;
                for elem in elems.iter() {
                    let bit = find_value_index(universe, elem)?;
                    mask |= 1u64 << bit;
                }
                Some(mask)
            }
            Self::Func { domain, codomain, bits_per_slot, .. } => {
                let mut word = 0u64;
                match val {
                    Value::Map(entries) => {
                        if entries.len() != domain.len() {
                            return None;
                        }
                        for (slot, ((key, v), expected_key)) in
                            entries.iter().zip(domain.iter()).enumerate()
                        {
                            if key != expected_key {
                                return None;
                            }
                            let cod_idx = find_value_index(codomain, v)? as u64;
                            word |= cod_idx << (u32::try_from(slot).ok()? * bits_per_slot);
                        }
                        Some(word)
                    }
                    Value::Record(fields) => {
                        if fields.len() != domain.len() {
                            return None;
                        }
                        for (slot, ((key, v), expected_key)) in
                            fields.iter().zip(domain.iter()).enumerate()
                        {
                            if Value::Str(*key) != *expected_key {
                                return None;
                            }
                            let cod_idx = find_value_index(codomain, v)? as u64;
                            word |= cod_idx << (u32::try_from(slot).ok()? * bits_per_slot);
                        }
                        Some(word)
                    }
                    Value::Tuple(elems) => {
                        if elems.len() != domain.len() {
                            return None;
                        }
                        for (slot, (v, expected_key)) in elems.iter().zip(domain.iter()).enumerate()
                        {
                            let expected_idx = i64::try_from(slot + 1).ok()?;
                            if *expected_key != Value::Int(expected_idx) {
                                return None;
                            }
                            let cod_idx = find_value_index(codomain, v)? as u64;
                            word |= cod_idx << (u32::try_from(slot).ok()? * bits_per_slot);
                        }
                        Some(word)
                    }
                    _ => None,
                }
            }
            Self::Seq { elem_values, bits_per_elem, max_len, .. } => {
                let Value::Tuple(elems) = val else {
                    return None;
                };
                if elems.len() > *max_len {
                    return None;
                }
                let mut word = elems.len() as u64;
                for (slot, elem) in elems.iter().enumerate() {
                    let elem_idx = find_value_index(elem_values, elem)? as u64;
                    word |= elem_idx << (SEQ_LEN_BITS + u32::try_from(slot).ok()? * bits_per_elem);
                }
                Some(word)
            }
        }
    }

    fn decode(&self, word: u64) -> Value {
        match self {
            Self::Scalar { values } => values[usize::try_from(word).unwrap_or(0)].clone(),
            Self::BitSet { universe } => {
                let mut out = Vec::with_capacity(word.count_ones() as usize);
                let mut bits = word;
                while bits != 0 {
                    let idx = bits.trailing_zeros() as usize;
                    out.push(universe[idx].clone());
                    bits &= bits - 1;
                }
                make_set(out)
            }
            Self::Func { domain, codomain, bits_per_slot, slot_mask } => {
                let mut entries = Vec::with_capacity(domain.len());
                for (slot, key) in domain.iter().enumerate() {
                    let shift = u32::try_from(slot).unwrap_or(0) * bits_per_slot;
                    let val_idx = usize::try_from((word >> shift) & slot_mask).unwrap_or(0);
                    entries.push((key.clone(), codomain[val_idx].clone()));
                }
                make_function(entries)
            }
            Self::Seq { elem_values, bits_per_elem, elem_mask, .. } => {
                let len = (word & SEQ_LEN_MASK) as usize;
                let mut elems = Vec::with_capacity(len);
                for slot in 0..len {
                    let shift = SEQ_LEN_BITS + u32::try_from(slot).unwrap_or(0) * bits_per_elem;
                    let val_idx = usize::try_from((word >> shift) & elem_mask).unwrap_or(0);
                    elems.push(elem_values[val_idx].clone());
                }
                Value::tuple(elems)
            }
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum IntCmpOp {
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Neq,
}

#[derive(Clone, Debug)]
enum PInt {
    Const(i64),
    SeqLen(usize),
    SetCard(usize),
    Add(Box<PInt>, Box<PInt>),
    Sub(Box<PInt>, Box<PInt>),
}

impl PInt {
    #[inline]
    fn eval<S: PackedState>(&self, state: S) -> i64 {
        match self {
            Self::Const(num) => *num,
            Self::SeqLen(var) => (state.read_var(*var) & SEQ_LEN_MASK).cast_signed(),
            Self::SetCard(var) => i64::from(state.read_var(*var).count_ones()),
            Self::Add(left, right) => left.eval(state).wrapping_add(right.eval(state)),
            Self::Sub(left, right) => left.eval(state).wrapping_sub(right.eval(state)),
        }
    }
}

#[derive(Clone, Debug)]
enum PIdx {
    Const(u64),
    Var(usize),
    Local(usize),
    FuncApplyLocal {
        var: usize,
        local_slot: usize,
        bits_per_slot: u32,
        slot_mask: u64,
    },
    FuncApply {
        var: usize,
        key: Box<PIdx>,
        bits_per_slot: u32,
        slot_mask: u64,
    },
    SeqHead {
        var: usize,
        elem_mask: u64,
    },
    LocalTable {
        local_slot: usize,
        table: Box<[u64]>,
    },
    /// Maps a local index `0..table.len()` to a target domain index (`u64::MAX` = not present).
    TableLookup {
        index: Box<PIdx>,
        table: Vec<u64>,
    },
}

impl PIdx {
    #[inline]
    #[expect(
        clippy::cast_possible_truncation,
        reason = "value is range-checked or bit-masked before narrowing cast"
    )]
    fn eval<S: PackedState>(
        &self,
        state: S,
        locals: &[u64; MAX_PACKED_LOCALS],
    ) -> Result<u64, &'static str> {
        match self {
            Self::Const(val) => Ok(*val),
            Self::Var(var) => Ok(state.read_var(*var)),
            Self::Local(idx) => Ok(locals[*idx]),
            Self::FuncApplyLocal { var, local_slot, bits_per_slot, slot_mask } => {
                let shift = (locals[*local_slot] as u32) * bits_per_slot;
                Ok((state.read_var(*var) >> shift) & slot_mask)
            }
            Self::FuncApply { var, key, bits_per_slot, slot_mask } => {
                let slot = key.eval(state, locals)?;
                let shift = (slot as u32) * bits_per_slot;
                Ok((state.read_var(*var) >> shift) & slot_mask)
            }
            Self::SeqHead { var, elem_mask } => {
                let seq = state.read_var(*var);
                if (seq & SEQ_LEN_MASK) == 0 {
                    return Err(eval_violation_label("Head of empty sequence"));
                }
                Ok((seq >> SEQ_LEN_BITS) & elem_mask)
            }
            Self::LocalTable { local_slot, table } => {
                let idx = usize::try_from(locals[*local_slot]).unwrap_or(usize::MAX);
                Ok(table.get(idx).copied().unwrap_or(u64::MAX))
            }
            Self::TableLookup { index, table } => {
                let idx = usize::try_from(index.eval(state, locals)?).unwrap_or(usize::MAX);
                Ok(table.get(idx).copied().unwrap_or(u64::MAX))
            }
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum Packed1Bool {
    BitsEq {
        mask: u64,
        expected: u64,
    },
    BitsNeq {
        mask: u64,
        expected: u64,
    },
    BitLocal {
        var_shift: u32,
        local_slot: usize,
    },
    FuncSlotEqConst {
        var_shift: u32,
        local_slot: usize,
        bits_per_slot: u32,
        slot_mask: u64,
        expected: u64,
    },
    FuncSlotNeqConst {
        var_shift: u32,
        local_slot: usize,
        bits_per_slot: u32,
        slot_mask: u64,
        expected: u64,
    },
    ForallFuncSlotNeqConst {
        var_shift: u32,
        domain_len: usize,
        bits_per_slot: u32,
        slot_mask: u64,
        forbidden: u64,
    },
}

impl Packed1Bool {
    #[inline]
    fn eval(self, packed: u64, locals: &[u64; MAX_PACKED_LOCALS]) -> bool {
        match self {
            Self::BitsEq { mask, expected } => (packed & mask) == expected,
            Self::BitsNeq { mask, expected } => (packed & mask) != expected,
            Self::BitLocal { var_shift, local_slot } => {
                let idx = u32::try_from(locals[local_slot] & 0x3f).unwrap_or(0);
                ((packed >> (var_shift + idx)) & 1) != 0
            }
            Self::FuncSlotEqConst { var_shift, local_slot, bits_per_slot, slot_mask, expected } => {
                let idx = u32::try_from(locals[local_slot] & 0x3f).unwrap_or(0);
                eval_packed_slot(packed, var_shift, idx, bits_per_slot, slot_mask) == expected
            }
            Self::FuncSlotNeqConst {
                var_shift,
                local_slot,
                bits_per_slot,
                slot_mask,
                expected,
            } => {
                let idx = u32::try_from(locals[local_slot] & 0x3f).unwrap_or(0);
                eval_packed_slot(packed, var_shift, idx, bits_per_slot, slot_mask) != expected
            }
            Self::ForallFuncSlotNeqConst {
                var_shift,
                domain_len,
                bits_per_slot,
                slot_mask,
                forbidden,
            } => eval_forall_slot_neq(
                packed >> var_shift,
                domain_len,
                bits_per_slot,
                slot_mask,
                forbidden,
            ),
        }
    }
}

#[derive(Clone, Debug)]
enum PBool {
    Const(bool),
    Not(Box<PBool>),
    And(Vec<PBool>),
    Or(Vec<PBool>),
    EqIdx(PIdx, PIdx),
    NeqIdx(PIdx, PIdx),
    FuncSlotEqConst {
        var: usize,
        local_slot: usize,
        bits_per_slot: u32,
        slot_mask: u64,
        expected: u64,
    },
    FuncSlotNeqConst {
        var: usize,
        local_slot: usize,
        bits_per_slot: u32,
        slot_mask: u64,
        expected: u64,
    },
    ForallFuncSlotNeqConst {
        var: usize,
        domain_len: usize,
        bits_per_slot: u32,
        slot_mask: u64,
        forbidden: u64,
    },
    Packed(Packed1Bool),
    BitSetContains {
        var: usize,
        elem: PIdx,
    },
    BitSetEq {
        var: usize,
        mask: u64,
    },
    BitSetSubset {
        var: usize,
        mask: u64,
    },
    SeqIsEmpty {
        var: usize,
        negated: bool,
    },
    IntCmp {
        op: IntCmpOp,
        left: PInt,
        right: PInt,
    },
    Forall {
        local_slot: usize,
        domain_len: usize,
        body: Box<PBool>,
    },
    Exists {
        local_slot: usize,
        domain_len: usize,
        body: Box<PBool>,
    },
    If {
        cond: Box<PBool>,
        then_branch: Box<PBool>,
        else_branch: Box<PBool>,
    },
}

impl PBool {
    #[inline]
    #[expect(
        clippy::cast_possible_truncation,
        reason = "value is range-checked or bit-masked before narrowing cast"
    )]
    fn eval<S: PackedState>(
        &self,
        state: S,
        locals: &mut [u64; MAX_PACKED_LOCALS],
    ) -> Result<bool, &'static str> {
        match self {
            Self::Const(flag) => Ok(*flag),
            Self::Not(inner) => Ok(!inner.eval(state, locals)?),
            Self::And(items) => {
                for item in items {
                    if !item.eval(state, locals)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Self::Or(items) => {
                for item in items {
                    if item.eval(state, locals)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Self::EqIdx(left, right) => Ok(left.eval(state, locals)? == right.eval(state, locals)?),
            Self::NeqIdx(left, right) => {
                Ok(left.eval(state, locals)? != right.eval(state, locals)?)
            }
            Self::FuncSlotEqConst { var, local_slot, bits_per_slot, slot_mask, expected } => {
                let shift = (locals[*local_slot] as u32) * bits_per_slot;
                Ok(((state.read_var(*var) >> shift) & slot_mask) == *expected)
            }
            Self::FuncSlotNeqConst { var, local_slot, bits_per_slot, slot_mask, expected } => {
                let shift = (locals[*local_slot] as u32) * bits_per_slot;
                Ok(((state.read_var(*var) >> shift) & slot_mask) != *expected)
            }
            Self::ForallFuncSlotNeqConst {
                var,
                domain_len,
                bits_per_slot,
                slot_mask,
                forbidden,
            } => Ok(eval_forall_slot_neq(
                state.read_var(*var),
                *domain_len,
                *bits_per_slot,
                *slot_mask,
                *forbidden,
            )),
            Self::Packed(fast) => Ok(fast.eval(state.raw_packed(), locals)),
            Self::BitSetContains { var, elem } => {
                let idx = elem.eval(state, locals)?;
                Ok(idx < 64 && ((state.read_var(*var) >> idx) & 1) != 0)
            }
            Self::BitSetEq { var, mask } => Ok(state.read_var(*var) == *mask),
            Self::BitSetSubset { var, mask } => Ok((state.read_var(*var) & !*mask) == 0),
            Self::SeqIsEmpty { var, negated } => {
                Ok(((state.read_var(*var) & SEQ_LEN_MASK) == 0) ^ *negated)
            }
            Self::IntCmp { op, left, right } => {
                Ok(eval_int_cmp(*op, left.eval(state), right.eval(state)))
            }
            Self::Forall { local_slot, domain_len, body } => {
                for idx in 0..*domain_len {
                    locals[*local_slot] = idx as u64;
                    if !body.eval(state, locals)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Self::Exists { local_slot, domain_len, body } => {
                for idx in 0..*domain_len {
                    locals[*local_slot] = idx as u64;
                    if body.eval(state, locals)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Self::If { cond, then_branch, else_branch } => {
                if cond.eval(state, locals)? {
                    then_branch.eval(state, locals)
                } else {
                    else_branch.eval(state, locals)
                }
            }
        }
    }
}

#[inline]
const fn eval_int_cmp(op: IntCmpOp, lhs: i64, rhs: i64) -> bool {
    match op {
        IntCmpOp::Lt => lhs < rhs,
        IntCmpOp::Le => lhs <= rhs,
        IntCmpOp::Gt => lhs > rhs,
        IntCmpOp::Ge => lhs >= rhs,
        IntCmpOp::Eq => lhs == rhs,
        IntCmpOp::Neq => lhs != rhs,
    }
}

#[inline]
const fn eval_packed_slot(
    packed: u64,
    var_shift: u32,
    slot_idx: u32,
    bits_per_slot: u32,
    slot_mask: u64,
) -> u64 {
    (packed >> (var_shift + slot_idx * bits_per_slot)) & slot_mask
}

#[inline]
fn eval_forall_slot_neq(
    mut word: u64,
    domain_len: usize,
    bits_per_slot: u32,
    slot_mask: u64,
    forbidden: u64,
) -> bool {
    for _ in 0..domain_len {
        if (word & slot_mask) == forbidden {
            return false;
        }
        word >>= bits_per_slot;
    }
    true
}

#[derive(Clone, Debug)]
enum PAssign {
    SetConst {
        var: usize,
        word: u64,
    },
    BitSetInsert {
        var: usize,
        elem: PIdx,
    },
    BitSetRemove {
        var: usize,
        elem: PIdx,
    },
    FuncExcept {
        var: usize,
        key: PIdx,
        val: PIdx,
        bits_per_slot: u32,
        slot_mask: u64,
    },
    SeqAppend {
        var: usize,
        elem: PIdx,
        bits_per_elem: u32,
        max_len: usize,
    },
    SeqTail {
        var: usize,
        bits_per_elem: u32,
    },
    PackedSetConst {
        var: usize,
        clear_mask: u64,
        set_bits: u64,
    },
    PackedBitSetInsertConst {
        var: usize,
        bit_mask: u64,
    },
    PackedBitSetInsertLocal {
        var: usize,
        var_shift: u32,
        local_slot: usize,
    },
    PackedFuncExceptLocalConst {
        var: usize,
        var_shift: u32,
        local_slot: usize,
        bits_per_slot: u32,
        slot_mask: u64,
        new_val: u64,
    },
}

#[derive(Clone, Debug)]
struct HoistedBranch {
    label: Option<&'static str>,
    outer_guards: Vec<PBool>,
    inner_guards: Vec<PBool>,
    assigns: Vec<PAssign>,
}

#[derive(Clone, Debug)]
enum PAction {
    Branch { label: Option<&'static str>, guards: Vec<PBool>, assigns: Vec<PAssign> },
    Or(Vec<PAction>),
    Exists { local_slot: usize, domain_len: usize, body: Box<PAction> },
    ExistsBranches { local_slot: usize, domain_len: usize, branches: Vec<HoistedBranch> },
}

#[derive(Clone, Copy, Debug)]
struct FastFuncSlotUpdate {
    label: Option<&'static str>,
    outer_eq_mask: u64,
    outer_eq_val: u64,
    outer_nz_mask: u64,
    domain_len: u32,
    func_shift: u32,
    bits_per_slot: u32,
    slot_mask: u64,
    guard_val: Option<u64>,
    new_val: u64,
    also_set_bit_shift: Option<u32>,
}

#[derive(Clone, Copy, Debug)]
enum FastPacked1Step {
    ConstBranch {
        label: Option<&'static str>,
        guard_eq_mask: u64,
        guard_eq_val: u64,
        guard_nz_mask: u64,
        clear_mask: u64,
        set_bits: u64,
    },
    ForEachBitSet {
        label: Option<&'static str>,
        outer_eq_mask: u64,
        outer_eq_val: u64,
        outer_nz_mask: u64,
        src_shift: u32,
        src_mask: u64,
        dst_shift: u32,
    },
    ForEachFuncSlotUpdate(FastFuncSlotUpdate),
}

pub(crate) struct PackedModel {
    domains: Vec<VarDomain>,
    bit_shifts: [u32; MAX_PACKED_VARS],
    bit_masks: [u64; MAX_PACKED_VARS],
    single_word: bool,
    init_states: Vec<[u64; MAX_PACKED_VARS]>,
    next: PAction,
    fast_packed1_steps: Option<Vec<FastPacked1Step>>,
    invariants: Vec<(&'static str, PBool)>,
    constraints: Vec<(&'static str, PBool)>,
}

impl PackedModel {
    pub(crate) fn try_compile(model: &TlaSpecModel) -> Option<Self> {
        let var_count = model.var_names().len();
        if var_count == 0 || var_count > MAX_PACKED_VARS {
            return None;
        }

        let domains = infer_var_domains(model)?;
        if domains.len() != var_count {
            return None;
        }

        let mut bit_shifts = [0u32; MAX_PACKED_VARS];
        let mut bit_masks = [0u64; MAX_PACKED_VARS];
        let mut total_bits = 0u32;
        for (idx, dom) in domains.iter().enumerate() {
            let width = dom.bit_width();
            bit_shifts[idx] = total_bits;
            bit_masks[idx] = if width >= 64 { u64::MAX } else { (1u64 << width) - 1 };
            total_bits = total_bits.saturating_add(width);
        }
        let single_word = total_bits <= 64;

        // Encode all initial states using the general evaluator once at compile time.
        let mut raw_init = Vec::new();
        model.eval_init_general(&mut raw_init);
        let mut init_states = Vec::with_capacity(raw_init.len());
        for state in &raw_init {
            if state.runtime_violation.is_some() {
                return None;
            }
            let StateRepr::General(vars) = &state.repr else {
                return None;
            };
            let mut words = [0u64; MAX_PACKED_VARS];
            for (idx, (dom, val)) in domains.iter().zip(vars.iter()).enumerate() {
                words[idx] = dom.encode(val)?;
            }
            init_states.push(words);
        }

        let compiler = PackedCompiler { model, domains: &domains };

        let mut invariants = Vec::with_capacity(model.invariants.len());
        for (name, expr) in &model.invariants {
            let mut pred = optimize_bool(compiler.compile_bool(expr, &[])?);
            if matches!(pred, PBool::Const(true)) {
                continue;
            }
            if single_word {
                pred = specialize_packed1_bool(pred, &bit_shifts, &bit_masks);
            }
            invariants.push((*name, pred));
        }

        let mut constraints = Vec::with_capacity(model.constraints.len());
        for (name, expr) in &model.constraints {
            let mut pred = optimize_bool(compiler.compile_bool(expr, &[])?);
            if matches!(pred, PBool::Const(true)) {
                continue;
            }
            if single_word {
                pred = specialize_packed1_bool(pred, &bit_shifts, &bit_masks);
            }
            constraints.push((*name, pred));
        }

        let mut next = optimize_action(compiler.compile_action(&model.next, Some("Next"), &[])?);
        let fast_packed1_steps = if single_word {
            next = specialize_packed1_action(next, &bit_shifts, &bit_masks);
            try_compile_fast_packed1_steps(&next)
        } else {
            None
        };

        Some(Self {
            domains,
            bit_shifts,
            bit_masks,
            single_word,
            init_states,
            next,
            fast_packed1_steps,
            invariants,
            constraints,
        })
    }

    #[inline]
    const fn packed1_view(&self, packed: u64) -> Packed1View<'_> {
        Packed1View { packed, shifts: &self.bit_shifts, masks: &self.bit_masks }
    }

    #[inline]
    fn unpack_u64(&self, packed: u64) -> [u64; MAX_PACKED_VARS] {
        let mut words = [0u64; MAX_PACKED_VARS];
        for idx in 0..self.domains.len() {
            words[idx] = (packed >> self.bit_shifts[idx]) & self.bit_masks[idx];
        }
        words
    }

    #[inline]
    pub(crate) fn unpack_repr(&self, repr: &StateRepr) -> [u64; MAX_PACKED_VARS] {
        match repr {
            StateRepr::Packed1(packed) => self.unpack_u64(*packed),
            StateRepr::PackedN(words) => **words,
            StateRepr::General(_) => [0u64; MAX_PACKED_VARS],
        }
    }

    #[inline]
    fn make_packed1_state(packed: u64) -> TlaState {
        TlaState {
            repr: StateRepr::from_packed1(packed),
            runtime_violation: None,
            fp: splitmix64(packed),
        }
    }

    #[inline]
    fn make_state(&self, words: [u64; MAX_PACKED_VARS]) -> TlaState {
        if self.single_word {
            let mut packed = 0u64;
            for idx in 0..self.domains.len() {
                packed |= words[idx] << self.bit_shifts[idx];
            }
            Self::make_packed1_state(packed)
        } else {
            let mut fp = PACKED_FP_SEED;
            for &word in &words[..self.domains.len()] {
                fp = splitmix64(fp.wrapping_add(PACKED_FP_GAMMA) ^ word);
            }
            TlaState { repr: StateRepr::from_packed_words(words), runtime_violation: None, fp }
        }
    }

    pub(crate) fn try_pack_vars(&self, vars: &[Value]) -> Option<[u64; MAX_PACKED_VARS]> {
        if vars.len() != self.domains.len() {
            return None;
        }
        let mut words = [0u64; MAX_PACKED_VARS];
        for (idx, (dom, val)) in self.domains.iter().zip(vars.iter()).enumerate() {
            words[idx] = dom.encode(val)?;
        }
        Some(words)
    }

    pub(crate) fn try_pack_state(&self, vars: &[Value]) -> Option<TlaState> {
        let words = self.try_pack_vars(vars)?;
        Some(self.make_state(words))
    }

    pub(crate) fn init_states(&self, out: &mut Vec<TlaState>) {
        out.reserve(self.init_states.len());
        for &words in &self.init_states {
            out.push(self.make_state(words));
        }
    }

    #[inline]
    pub(crate) fn next_states(
        &self,
        model: &TlaSpecModel,
        repr: &StateRepr,
        out: &mut Vec<Transition<TlaState>>,
    ) {
        match repr {
            StateRepr::Packed1(packed) => {
                if let Some(steps) = &self.fast_packed1_steps {
                    Self::exec_fast_packed1_steps(steps, *packed, out);
                } else {
                    let mut locals = [0u64; MAX_PACKED_LOCALS];
                    self.exec_action_u64(&self.next, model, *packed, &mut locals, out);
                }
            }
            StateRepr::PackedN(words) => {
                let mut locals = [0u64; MAX_PACKED_LOCALS];
                self.exec_action(&self.next, model, words, &mut locals, out);
            }
            StateRepr::General(_) => {}
        }
    }

    #[inline]
    fn exec_fast_packed1_steps(
        steps: &[FastPacked1Step],
        cur: u64,
        out: &mut Vec<Transition<TlaState>>,
    ) {
        for step in steps {
            match *step {
                FastPacked1Step::ConstBranch {
                    label,
                    guard_eq_mask,
                    guard_eq_val,
                    guard_nz_mask,
                    clear_mask,
                    set_bits,
                } => {
                    if (cur & guard_eq_mask) == guard_eq_val
                        && (guard_nz_mask == 0 || (cur & guard_nz_mask) != 0)
                    {
                        let next = (cur & clear_mask) | set_bits;
                        out.push(Transition::new(label, Self::make_packed1_state(next)));
                    }
                }
                FastPacked1Step::ForEachBitSet {
                    label,
                    outer_eq_mask,
                    outer_eq_val,
                    outer_nz_mask,
                    src_shift,
                    src_mask,
                    dst_shift,
                } => {
                    if (cur & outer_eq_mask) == outer_eq_val
                        && (outer_nz_mask == 0 || (cur & outer_nz_mask) != 0)
                    {
                        let mut bits = (cur >> src_shift) & src_mask;
                        while bits != 0 {
                            let idx = bits.trailing_zeros();
                            bits &= bits - 1;
                            let next = cur | (1u64 << (dst_shift + idx));
                            out.push(Transition::new(label, Self::make_packed1_state(next)));
                        }
                    }
                }
                FastPacked1Step::ForEachFuncSlotUpdate(upd) => {
                    if (cur & upd.outer_eq_mask) == upd.outer_eq_val
                        && (upd.outer_nz_mask == 0 || (cur & upd.outer_nz_mask) != 0)
                    {
                        Self::exec_fast_func_slot_update(cur, upd, out);
                    }
                }
            }
        }
    }

    #[inline]
    fn exec_fast_func_slot_update(
        cur: u64,
        upd: FastFuncSlotUpdate,
        out: &mut Vec<Transition<TlaState>>,
    ) {
        let mut shift = upd.func_shift;
        match (upd.guard_val, upd.also_set_bit_shift) {
            (None, None) => {
                out.reserve(upd.domain_len as usize);
                for _ in 0..upd.domain_len {
                    let next = (cur & !(upd.slot_mask << shift)) | (upd.new_val << shift);
                    out.push(Transition::new(upd.label, Self::make_packed1_state(next)));
                    shift += upd.bits_per_slot;
                }
            }
            (Some(expected), Some(bit_shift)) => {
                for idx in 0..upd.domain_len {
                    if ((cur >> shift) & upd.slot_mask) == expected {
                        let next = (cur & !(upd.slot_mask << shift))
                            | (upd.new_val << shift)
                            | (1u64 << (bit_shift + idx));
                        out.push(Transition::new(upd.label, Self::make_packed1_state(next)));
                    }
                    shift += upd.bits_per_slot;
                }
            }
            _ => {
                for idx in 0..upd.domain_len {
                    if let Some(expected) = upd.guard_val
                        && ((cur >> shift) & upd.slot_mask) != expected
                    {
                        shift += upd.bits_per_slot;
                        continue;
                    }
                    let mut next = (cur & !(upd.slot_mask << shift)) | (upd.new_val << shift);
                    if let Some(bit_shift) = upd.also_set_bit_shift {
                        next |= 1u64 << (bit_shift + idx);
                    }
                    out.push(Transition::new(upd.label, Self::make_packed1_state(next)));
                    shift += upd.bits_per_slot;
                }
            }
        }
    }

    #[cold]
    fn make_violation_state_u64(
        &self,
        model: &TlaSpecModel,
        packed: u64,
        violation: &'static str,
    ) -> TlaState {
        let words = self.unpack_u64(packed);
        self.make_violation_state(model, &words, violation)
    }

    #[cold]
    fn materialize_overflow_state_u64(
        &self,
        model: &TlaSpecModel,
        packed: u64,
        locals: &[u64; MAX_PACKED_LOCALS],
        assigns: &[PAssign],
    ) -> TlaState {
        let words = self.unpack_u64(packed);
        let mut vars = self.decode_vars(&words);
        let view = self.packed1_view(packed);
        for assign in assigns {
            if let PAssign::SeqAppend { var, elem, .. } = assign {
                let item = match elem.eval(view, locals) {
                    Ok(val) => val,
                    Err(msg) => return self.make_violation_state(model, &words, msg),
                };
                let VarDomain::Seq { elem_values, .. } = &self.domains[*var] else {
                    continue;
                };
                let elem_val = elem_values[usize::try_from(item).unwrap_or(0)].clone();
                let mut elems = match &vars[*var] {
                    Value::Tuple(existing) => existing.to_vec(),
                    _ => Vec::new(),
                };
                elems.push(elem_val);
                vars[*var] = Value::tuple(elems);
            } else {
                let mut tmp = packed;
                if let Err(AssignFallback::RuntimeViolation(msg)) =
                    self.apply_packed_assign_u64(assign, packed, locals, &mut tmp)
                {
                    return self.make_violation_state(model, &words, msg);
                }
                let var = assign_target_var(assign);
                let word = (tmp >> self.bit_shifts[var]) & self.bit_masks[var];
                vars[var] = self.domains[var].decode(word);
            }
        }
        let vars_arc: Arc<[Value]> = Arc::from(vars);
        let fp = model.compute_state_fingerprint(&vars_arc, None);
        TlaState { repr: StateRepr::General(vars_arc), runtime_violation: None, fp }
    }

    #[inline]
    #[expect(
        clippy::cast_possible_truncation,
        reason = "value is range-checked or bit-masked before narrowing cast"
    )]
    fn apply_packed_assign_u64(
        &self,
        assign: &PAssign,
        cur_packed: u64,
        locals: &[u64; MAX_PACKED_LOCALS],
        next: &mut u64,
    ) -> Result<(), AssignFallback> {
        let view = self.packed1_view(cur_packed);
        match assign {
            PAssign::PackedSetConst { clear_mask, set_bits, .. } => {
                *next = (*next & *clear_mask) | *set_bits;
            }
            PAssign::PackedBitSetInsertConst { bit_mask, .. } => {
                *next |= *bit_mask;
            }
            PAssign::PackedBitSetInsertLocal { var_shift, local_slot, .. } => {
                *next |= 1u64 << (var_shift + (locals[*local_slot] as u32));
            }
            PAssign::PackedFuncExceptLocalConst {
                var_shift,
                local_slot,
                bits_per_slot,
                slot_mask,
                new_val,
                ..
            } => {
                let shift = var_shift + (locals[*local_slot] as u32) * bits_per_slot;
                *next = (*next & !(*slot_mask << shift)) | (*new_val << shift);
            }
            PAssign::SetConst { var, word } => {
                let shift = self.bit_shifts[*var];
                *next = (*next & !(self.bit_masks[*var] << shift)) | (*word << shift);
            }
            PAssign::BitSetInsert { var, elem } => {
                let idx = elem.eval(view, locals).map_err(AssignFallback::RuntimeViolation)?;
                *next |= 1u64 << (self.bit_shifts[*var] + (idx as u32));
            }
            PAssign::BitSetRemove { var, elem } => {
                let idx = elem.eval(view, locals).map_err(AssignFallback::RuntimeViolation)?;
                *next &= !(1u64 << (self.bit_shifts[*var] + (idx as u32)));
            }
            PAssign::FuncExcept { var, key, val, bits_per_slot, slot_mask } => {
                let slot = key.eval(view, locals).map_err(AssignFallback::RuntimeViolation)?;
                let new_val = val.eval(view, locals).map_err(AssignFallback::RuntimeViolation)?;
                let shift = self.bit_shifts[*var] + (slot as u32) * bits_per_slot;
                *next = (*next & !(*slot_mask << shift)) | (new_val << shift);
            }
            PAssign::SeqAppend { var, elem, bits_per_elem, max_len } => {
                let var_shift = self.bit_shifts[*var];
                let seq = (cur_packed >> var_shift) & self.bit_masks[*var];
                let len = (seq & SEQ_LEN_MASK) as usize;
                let item = elem.eval(view, locals).map_err(AssignFallback::RuntimeViolation)?;
                if len >= *max_len {
                    return Err(AssignFallback::SeqOverflow);
                }
                let elem_shift = var_shift + SEQ_LEN_BITS + (len as u32) * bits_per_elem;
                *next = (*next + (1u64 << var_shift)) | (item << elem_shift);
            }
            PAssign::SeqTail { var, bits_per_elem } => {
                let var_shift = self.bit_shifts[*var];
                let var_mask = self.bit_masks[*var];
                let seq = (cur_packed >> var_shift) & var_mask;
                let len = seq & SEQ_LEN_MASK;
                if len == 0 {
                    return Err(AssignFallback::RuntimeViolation(eval_violation_label(
                        "Tail of empty sequence",
                    )));
                }
                let elems = (seq >> (SEQ_LEN_BITS + bits_per_elem)) << SEQ_LEN_BITS;
                let new_seq = elems | (len - 1);
                *next = (*next & !(var_mask << var_shift)) | (new_seq << var_shift);
            }
        }
        Ok(())
    }

    #[inline]
    fn emit_branch_assigns_u64(
        &self,
        model: &TlaSpecModel,
        label: Option<&'static str>,
        assigns: &[PAssign],
        cur_packed: u64,
        locals: &[u64; MAX_PACKED_LOCALS],
        out: &mut Vec<Transition<TlaState>>,
    ) -> bool {
        let mut next = cur_packed;
        for assign in assigns {
            match self.apply_packed_assign_u64(assign, cur_packed, locals, &mut next) {
                Ok(()) => {}
                Err(AssignFallback::SeqOverflow) => {
                    let state =
                        self.materialize_overflow_state_u64(model, cur_packed, locals, assigns);
                    out.push(Transition::new(label, state));
                    return true;
                }
                Err(AssignFallback::RuntimeViolation(msg)) => {
                    out.push(Transition::new(
                        label,
                        self.make_violation_state_u64(model, cur_packed, msg),
                    ));
                    return false;
                }
            }
        }
        out.push(Transition::new(label, Self::make_packed1_state(next)));
        true
    }

    fn exec_action_u64(
        &self,
        action: &PAction,
        model: &TlaSpecModel,
        cur_packed: u64,
        locals: &mut [u64; MAX_PACKED_LOCALS],
        out: &mut Vec<Transition<TlaState>>,
    ) {
        let view = self.packed1_view(cur_packed);
        match action {
            PAction::Branch { label, guards, assigns } => {
                for guard in guards {
                    match guard.eval(view, locals) {
                        Ok(true) => {}
                        Ok(false) => return,
                        Err(msg) => {
                            out.push(Transition::new(
                                *label,
                                self.make_violation_state_u64(model, cur_packed, msg),
                            ));
                            return;
                        }
                    }
                }
                self.emit_branch_assigns_u64(model, *label, assigns, cur_packed, locals, out);
            }
            PAction::Or(branches) => {
                for branch in branches {
                    self.exec_action_u64(branch, model, cur_packed, locals, out);
                }
            }
            PAction::Exists { local_slot, domain_len, body } => {
                for idx in 0..*domain_len {
                    locals[*local_slot] = idx as u64;
                    self.exec_action_u64(body, model, cur_packed, locals, out);
                }
            }
            PAction::ExistsBranches { local_slot, domain_len, branches } => {
                for branch in branches {
                    let mut outer_ok = true;
                    for guard in &branch.outer_guards {
                        match guard.eval(view, locals) {
                            Ok(true) => {}
                            Ok(false) => {
                                outer_ok = false;
                                break;
                            }
                            Err(msg) => {
                                out.push(Transition::new(
                                    branch.label,
                                    self.make_violation_state_u64(model, cur_packed, msg),
                                ));
                                outer_ok = false;
                                break;
                            }
                        }
                    }
                    if !outer_ok {
                        continue;
                    }
                    for idx in 0..*domain_len {
                        locals[*local_slot] = idx as u64;
                        let mut inner_ok = true;
                        let mut had_error = false;
                        for guard in &branch.inner_guards {
                            match guard.eval(view, locals) {
                                Ok(true) => {}
                                Ok(false) => {
                                    inner_ok = false;
                                    break;
                                }
                                Err(msg) => {
                                    out.push(Transition::new(
                                        branch.label,
                                        self.make_violation_state_u64(model, cur_packed, msg),
                                    ));
                                    inner_ok = false;
                                    had_error = true;
                                    break;
                                }
                            }
                        }
                        if had_error {
                            break;
                        }
                        if !inner_ok {
                            continue;
                        }
                        if !self.emit_branch_assigns_u64(
                            model,
                            branch.label,
                            &branch.assigns,
                            cur_packed,
                            locals,
                            out,
                        ) {
                            break;
                        }
                    }
                }
            }
        }
    }

    #[cold]
    fn make_violation_state(
        &self,
        model: &TlaSpecModel,
        words: &[u64; MAX_PACKED_VARS],
        violation: &'static str,
    ) -> TlaState {
        let vars: Arc<[Value]> = Arc::from(self.decode_vars(words));
        let fp = model.compute_state_fingerprint(&vars, Some(violation));
        TlaState { repr: StateRepr::General(vars), runtime_violation: Some(violation), fp }
    }

    #[cold]
    fn materialize_overflow_state(
        &self,
        model: &TlaSpecModel,
        cur: &[u64; MAX_PACKED_VARS],
        locals: &[u64; MAX_PACKED_LOCALS],
        assigns: &[PAssign],
    ) -> TlaState {
        let mut vars = self.decode_vars(cur);
        for assign in assigns {
            if let PAssign::SeqAppend { var, elem, .. } = assign {
                let item = match elem.eval(cur, locals) {
                    Ok(val) => val,
                    Err(msg) => return self.make_violation_state(model, cur, msg),
                };
                let VarDomain::Seq { elem_values, .. } = &self.domains[*var] else {
                    continue;
                };
                let elem_val = elem_values[usize::try_from(item).unwrap_or(0)].clone();
                let mut elems = match &vars[*var] {
                    Value::Tuple(existing) => existing.to_vec(),
                    _ => Vec::new(),
                };
                elems.push(elem_val);
                vars[*var] = Value::tuple(elems);
            } else {
                let mut tmp = *cur;
                if let Err(AssignFallback::RuntimeViolation(msg)) =
                    apply_packed_assign(assign, cur, locals, &mut tmp)
                {
                    return self.make_violation_state(model, cur, msg);
                }
                let var = assign_target_var(assign);
                vars[var] = self.domains[var].decode(tmp[var]);
            }
        }
        let vars_arc: Arc<[Value]> = Arc::from(vars);
        let fp = model.compute_state_fingerprint(&vars_arc, None);
        TlaState { repr: StateRepr::General(vars_arc), runtime_violation: None, fp }
    }

    #[inline]
    fn emit_branch_assigns(
        &self,
        model: &TlaSpecModel,
        label: Option<&'static str>,
        assigns: &[PAssign],
        cur: &[u64; MAX_PACKED_VARS],
        locals: &[u64; MAX_PACKED_LOCALS],
        out: &mut Vec<Transition<TlaState>>,
    ) -> bool {
        let mut next = *cur;
        for assign in assigns {
            match apply_packed_assign(assign, cur, locals, &mut next) {
                Ok(()) => {}
                Err(AssignFallback::SeqOverflow) => {
                    let state = self.materialize_overflow_state(model, cur, locals, assigns);
                    out.push(Transition::new(label, state));
                    return true;
                }
                Err(AssignFallback::RuntimeViolation(msg)) => {
                    out.push(Transition::new(label, self.make_violation_state(model, cur, msg)));
                    return false;
                }
            }
        }
        out.push(Transition::new(label, self.make_state(next)));
        true
    }

    fn exec_action(
        &self,
        action: &PAction,
        model: &TlaSpecModel,
        cur: &[u64; MAX_PACKED_VARS],
        locals: &mut [u64; MAX_PACKED_LOCALS],
        out: &mut Vec<Transition<TlaState>>,
    ) {
        match action {
            PAction::Branch { label, guards, assigns } => {
                for guard in guards {
                    match guard.eval(cur, locals) {
                        Ok(true) => {}
                        Ok(false) => return,
                        Err(msg) => {
                            out.push(Transition::new(
                                *label,
                                self.make_violation_state(model, cur, msg),
                            ));
                            return;
                        }
                    }
                }
                self.emit_branch_assigns(model, *label, assigns, cur, locals, out);
            }
            PAction::Or(branches) => {
                for branch in branches {
                    self.exec_action(branch, model, cur, locals, out);
                }
            }
            PAction::Exists { local_slot, domain_len, body } => {
                for idx in 0..*domain_len {
                    locals[*local_slot] = idx as u64;
                    self.exec_action(body, model, cur, locals, out);
                }
            }
            PAction::ExistsBranches { local_slot, domain_len, branches } => {
                for branch in branches {
                    let mut outer_ok = true;
                    for guard in &branch.outer_guards {
                        match guard.eval(cur, locals) {
                            Ok(true) => {}
                            Ok(false) => {
                                outer_ok = false;
                                break;
                            }
                            Err(msg) => {
                                out.push(Transition::new(
                                    branch.label,
                                    self.make_violation_state(model, cur, msg),
                                ));
                                outer_ok = false;
                                break;
                            }
                        }
                    }
                    if !outer_ok {
                        continue;
                    }
                    for idx in 0..*domain_len {
                        locals[*local_slot] = idx as u64;
                        let mut inner_ok = true;
                        let mut had_error = false;
                        for guard in &branch.inner_guards {
                            match guard.eval(cur, locals) {
                                Ok(true) => {}
                                Ok(false) => {
                                    inner_ok = false;
                                    break;
                                }
                                Err(msg) => {
                                    out.push(Transition::new(
                                        branch.label,
                                        self.make_violation_state(model, cur, msg),
                                    ));
                                    inner_ok = false;
                                    had_error = true;
                                    break;
                                }
                            }
                        }
                        if had_error {
                            break;
                        }
                        if !inner_ok {
                            continue;
                        }
                        if !self.emit_branch_assigns(
                            model,
                            branch.label,
                            &branch.assigns,
                            cur,
                            locals,
                            out,
                        ) {
                            break;
                        }
                    }
                }
            }
        }
    }

    #[inline]
    fn check_invariants_state<S: PackedState>(&self, state: S) -> Option<&'static str> {
        let mut locals = [0u64; MAX_PACKED_LOCALS];
        for (name, con) in &self.constraints {
            match con.eval(state, &mut locals) {
                Ok(true) => {}
                Ok(false) => break,
                Err(msg) => return Some(intern_static_label(&format!("{name}: {msg}"))),
            }
        }
        for (name, inv) in &self.invariants {
            match inv.eval(state, &mut locals) {
                Ok(true) => {}
                Ok(false) => return Some(*name),
                Err(msg) => return Some(intern_static_label(&format!("{name}: {msg}"))),
            }
        }
        None
    }

    #[inline]
    pub(crate) fn check_invariants(&self, repr: &StateRepr) -> Option<&'static str> {
        match repr {
            StateRepr::Packed1(packed) => self.check_invariants_state(self.packed1_view(*packed)),
            StateRepr::PackedN(words) => self.check_invariants_state(words.as_ref()),
            StateRepr::General(_) => None,
        }
    }

    #[inline]
    fn satisfies_constraint_state<S: PackedState>(&self, state: S) -> bool {
        let mut locals = [0u64; MAX_PACKED_LOCALS];
        for (_, con) in &self.constraints {
            match con.eval(state, &mut locals) {
                Ok(true) | Err(_) => {}
                Ok(false) => return false,
            }
        }
        true
    }

    #[inline]
    pub(crate) fn satisfies_constraint(&self, repr: &StateRepr) -> bool {
        if self.constraints.is_empty() {
            return true;
        }
        match repr {
            StateRepr::Packed1(packed) => {
                self.satisfies_constraint_state(self.packed1_view(*packed))
            }
            StateRepr::PackedN(words) => self.satisfies_constraint_state(words.as_ref()),
            StateRepr::General(_) => true,
        }
    }

    pub(crate) fn decode_vars(&self, words: &[u64; MAX_PACKED_VARS]) -> Vec<Value> {
        self.domains.iter().enumerate().map(|(idx, dom)| dom.decode(words[idx])).collect()
    }
}

// ---------------------------------------------------------------------------
// Domain inference & compiler
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct LocalDomain {
    values: Vec<Value>,
}

struct PackedCompiler<'a> {
    model: &'a TlaSpecModel,
    domains: &'a [VarDomain],
}

impl PackedCompiler<'_> {
    fn resolve_zero_arg_op<'b>(&'b self, expr: &'b CompiledExpr) -> &'b CompiledExpr {
        let mut cur = expr;
        for _ in 0..8 {
            if let CompiledExpr::OpCall { op_id, args } = cur
                && args.is_empty()
                && *op_id < self.model.ops.len()
            {
                cur = &self.model.ops[*op_id].body;
            } else {
                break;
            }
        }
        cur
    }

    fn eval_const_set(&self, expr: &CompiledExpr) -> Option<Vec<Value>> {
        eval_const_set_for_model(self.model, expr)
    }

    fn compile_int(&self, expr: &CompiledExpr) -> Option<PInt> {
        let expr = self.resolve_zero_arg_op(expr);
        match expr {
            CompiledExpr::Literal(Value::Int(num)) => Some(PInt::Const(*num)),
            CompiledExpr::BuiltinCall { op: BuiltinOp::Len, args } if args.len() == 1 => {
                if let CompiledExpr::Var(var) = self.resolve_zero_arg_op(&args[0])
                    && matches!(self.domains[*var], VarDomain::Seq { .. })
                {
                    return Some(PInt::SeqLen(*var));
                }
                None
            }
            CompiledExpr::BuiltinCall { op: BuiltinOp::Cardinality, args } if args.len() == 1 => {
                if let CompiledExpr::Var(var) = self.resolve_zero_arg_op(&args[0])
                    && matches!(self.domains[*var], VarDomain::BitSet { .. })
                {
                    return Some(PInt::SetCard(*var));
                }
                None
            }
            CompiledExpr::Binary { op: BinaryOp::Add, left, right } => Some(PInt::Add(
                Box::new(self.compile_int(left)?),
                Box::new(self.compile_int(right)?),
            )),
            CompiledExpr::Binary { op: BinaryOp::Sub, left, right } => Some(PInt::Sub(
                Box::new(self.compile_int(left)?),
                Box::new(self.compile_int(right)?),
            )),
            _ => None,
        }
    }

    /// Compiles `expr` into a `PIdx` whose runtime value is an index into `expected_values`.
    fn compile_idx(
        &self,
        expr: &CompiledExpr,
        expected_values: &[Value],
        locals: &[LocalDomain],
    ) -> Option<PIdx> {
        let expr = self.resolve_zero_arg_op(expr);
        match expr {
            CompiledExpr::Literal(val) => {
                find_value_index(expected_values, val).map(|idx| PIdx::Const(idx as u64))
            }
            CompiledExpr::Var(var) => match &self.domains[*var] {
                VarDomain::Scalar { values } if values == expected_values => Some(PIdx::Var(*var)),
                _ => None,
            },
            CompiledExpr::Local(idx) => {
                let local_dom = locals.get(*idx)?;
                if local_dom.values == expected_values {
                    Some(PIdx::Local(*idx))
                } else {
                    let mut table = Vec::with_capacity(local_dom.values.len());
                    for val in &local_dom.values {
                        let mapped = find_value_index(expected_values, val)
                            .map_or(u64::MAX, |pos| pos as u64);
                        table.push(mapped);
                    }
                    Some(PIdx::TableLookup { index: Box::new(PIdx::Local(*idx)), table })
                }
            }
            CompiledExpr::FuncApply { func, args } if args.len() == 1 => {
                let CompiledExpr::Var(var) = self.resolve_zero_arg_op(func) else {
                    return None;
                };
                let VarDomain::Func { domain, codomain, bits_per_slot, slot_mask } =
                    &self.domains[*var]
                else {
                    return None;
                };
                if codomain != expected_values {
                    return None;
                }
                let key = self.compile_idx(&args[0], domain, locals)?;
                if has_missing_table_entry(&key) {
                    return None;
                }
                if let PIdx::Local(local_slot) = key {
                    return Some(PIdx::FuncApplyLocal {
                        var: *var,
                        local_slot,
                        bits_per_slot: *bits_per_slot,
                        slot_mask: *slot_mask,
                    });
                }
                Some(PIdx::FuncApply {
                    var: *var,
                    key: Box::new(key),
                    bits_per_slot: *bits_per_slot,
                    slot_mask: *slot_mask,
                })
            }
            CompiledExpr::BuiltinCall { op: BuiltinOp::Head, args } if args.len() == 1 => {
                let CompiledExpr::Var(var) = self.resolve_zero_arg_op(&args[0]) else {
                    return None;
                };
                let VarDomain::Seq { elem_values, elem_mask, .. } = &self.domains[*var] else {
                    return None;
                };
                if elem_values != expected_values {
                    return None;
                }
                Some(PIdx::SeqHead { var: *var, elem_mask: *elem_mask })
            }
            CompiledExpr::RecordLiteral(fields) => {
                Self::compile_record_literal_idx(fields, expected_values, locals)
            }
            _ => None,
        }
    }

    fn compile_record_literal_idx(
        fields: &[(tla_core::Symbol, CompiledExpr)],
        expected_values: &[Value],
        locals: &[LocalDomain],
    ) -> Option<PIdx> {
        let mut used_local: Option<usize> = None;
        for (_, field_expr) in fields {
            match field_expr {
                CompiledExpr::Literal(_) => {}
                CompiledExpr::Local(idx) => {
                    if let Some(prev) = used_local
                        && prev != *idx
                    {
                        return None;
                    }
                    used_local = Some(*idx);
                }
                _ => return None,
            }
        }
        let local_idx = used_local?;
        let local_dom = locals.get(local_idx)?;
        let mut table = Vec::with_capacity(local_dom.values.len());
        for local_val in &local_dom.values {
            let mut rec_fields = Vec::with_capacity(fields.len());
            for (sym, field_expr) in fields {
                let val = match field_expr {
                    CompiledExpr::Literal(v) => v.clone(),
                    CompiledExpr::Local(_) => local_val.clone(),
                    _ => return None,
                };
                rec_fields.push((*sym, val));
            }
            let rec = Value::Record(Arc::from(rec_fields));
            let mapped = find_value_index(expected_values, &rec).map_or(u64::MAX, |pos| pos as u64);
            table.push(mapped);
        }
        let is_identity = table.iter().enumerate().all(|(idx, &mapped)| mapped == idx as u64);
        if is_identity {
            return Some(PIdx::Local(local_idx));
        }
        Some(PIdx::LocalTable { local_slot: local_idx, table: table.into_boxed_slice() })
    }

    fn infer_expr_values<'b>(
        &'b self,
        expr: &CompiledExpr,
        locals: &'b [LocalDomain],
    ) -> Option<&'b [Value]> {
        let expr = self.resolve_zero_arg_op(expr);
        match expr {
            CompiledExpr::Var(var) => match &self.domains[*var] {
                VarDomain::Scalar { values } => Some(values),
                _ => None,
            },
            CompiledExpr::Local(idx) => locals.get(*idx).map(|dom| dom.values.as_slice()),
            CompiledExpr::FuncApply { func, args } if args.len() == 1 => {
                let CompiledExpr::Var(var) = self.resolve_zero_arg_op(func) else {
                    return None;
                };
                match &self.domains[*var] {
                    VarDomain::Func { codomain, .. } => Some(codomain),
                    _ => None,
                }
            }
            CompiledExpr::BuiltinCall { op: BuiltinOp::Head, args } if args.len() == 1 => {
                let CompiledExpr::Var(var) = self.resolve_zero_arg_op(&args[0]) else {
                    return None;
                };
                match &self.domains[*var] {
                    VarDomain::Seq { elem_values, .. } => Some(elem_values),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn compile_bool(&self, expr: &CompiledExpr, locals: &[LocalDomain]) -> Option<PBool> {
        let expr = self.resolve_zero_arg_op(expr);
        match expr {
            CompiledExpr::Literal(Value::Bool(flag)) => Some(PBool::Const(*flag)),
            CompiledExpr::Unary { op: UnaryOp::Not, expr: inner } => match self
                .compile_bool(inner, locals)?
            {
                PBool::FuncSlotEqConst { var, local_slot, bits_per_slot, slot_mask, expected } => {
                    Some(PBool::FuncSlotNeqConst {
                        var,
                        local_slot,
                        bits_per_slot,
                        slot_mask,
                        expected,
                    })
                }
                PBool::EqIdx(l, r) => Some(PBool::NeqIdx(l, r)),
                other => Some(PBool::Not(Box::new(other))),
            },
            CompiledExpr::AndList(items) => {
                let mut out = Vec::with_capacity(items.len());
                for item in items {
                    let compiled = self.compile_bool(item, locals)?;
                    if !matches!(compiled, PBool::Const(true)) {
                        out.push(compiled);
                    }
                }
                match out.len() {
                    0 => Some(PBool::Const(true)),
                    1 => Some(out.remove(0)),
                    _ => Some(PBool::And(out)),
                }
            }
            CompiledExpr::OrList(items) => {
                let mut out = Vec::with_capacity(items.len());
                for item in items {
                    out.push(self.compile_bool(item, locals)?);
                }
                Some(PBool::Or(out))
            }
            CompiledExpr::Binary { op, left, right } => {
                self.compile_binary_bool(*op, left, right, locals)
            }
            CompiledExpr::Quantifier { kind, bounds, body } => {
                self.compile_quantifier_bool(*kind, bounds, 0, body, locals)
            }
            CompiledExpr::If { cond, then_branch, else_branch } => Some(PBool::If {
                cond: Box::new(self.compile_bool(cond, locals)?),
                then_branch: Box::new(self.compile_bool(then_branch, locals)?),
                else_branch: Box::new(self.compile_bool(else_branch, locals)?),
            }),
            _ => None,
        }
    }

    fn compile_binary_bool(
        &self,
        op: BinaryOp,
        left: &CompiledExpr,
        right: &CompiledExpr,
        locals: &[LocalDomain],
    ) -> Option<PBool> {
        match op {
            BinaryOp::And => Some(PBool::And(vec![
                self.compile_bool(left, locals)?,
                self.compile_bool(right, locals)?,
            ])),
            BinaryOp::Or => Some(PBool::Or(vec![
                self.compile_bool(left, locals)?,
                self.compile_bool(right, locals)?,
            ])),
            BinaryOp::Eq | BinaryOp::Neq => {
                self.compile_eq_bool(matches!(op, BinaryOp::Eq), left, right, locals)
            }
            BinaryOp::In | BinaryOp::NotIn => {
                self.compile_in_bool(matches!(op, BinaryOp::In), left, right, locals)
            }
            BinaryOp::SubsetEq => self.compile_subset_eq_bool(left, right),
            BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
                let l_int = self.compile_int(left)?;
                let r_int = self.compile_int(right)?;
                let cmp = match op {
                    BinaryOp::Lt => IntCmpOp::Lt,
                    BinaryOp::Le => IntCmpOp::Le,
                    BinaryOp::Gt => IntCmpOp::Gt,
                    BinaryOp::Ge => IntCmpOp::Ge,
                    _ => unreachable!(),
                };
                Some(PBool::IntCmp { op: cmp, left: l_int, right: r_int })
            }
            _ => None,
        }
    }

    fn compile_eq_bool(
        &self,
        is_eq: bool,
        left: &CompiledExpr,
        right: &CompiledExpr,
        locals: &[LocalDomain],
    ) -> Option<PBool> {
        let lhs = self.resolve_zero_arg_op(left);
        let rhs = self.resolve_zero_arg_op(right);

        if let (CompiledExpr::Var(var), CompiledExpr::Literal(Value::Tuple(elems))) = (lhs, rhs)
            && elems.is_empty()
            && matches!(self.domains[*var], VarDomain::Seq { .. })
        {
            return Some(PBool::SeqIsEmpty { var: *var, negated: !is_eq });
        }

        if let CompiledExpr::Var(var) = lhs
            && let VarDomain::BitSet { universe } = &self.domains[*var]
            && let Some(rhs_elems) = self.eval_const_set(rhs)
        {
            let mut mask = 0u64;
            for elem in &rhs_elems {
                let Some(bit) = find_value_index(universe, elem) else {
                    return Some(PBool::Const(!is_eq));
                };
                mask |= 1u64 << bit;
            }
            let pred = PBool::BitSetEq { var: *var, mask };
            return Some(if is_eq { pred } else { PBool::Not(Box::new(pred)) });
        }

        if let Some(vals) =
            self.infer_expr_values(lhs, locals).or_else(|| self.infer_expr_values(rhs, locals))
            && let Some(l_idx) = self.compile_idx(lhs, vals, locals)
            && let Some(r_idx) = self.compile_idx(rhs, vals, locals)
        {
            if let (
                PIdx::FuncApplyLocal { var, local_slot, bits_per_slot, slot_mask },
                PIdx::Const(expected),
            ) = (&l_idx, &r_idx)
            {
                return Some(if is_eq {
                    PBool::FuncSlotEqConst {
                        var: *var,
                        local_slot: *local_slot,
                        bits_per_slot: *bits_per_slot,
                        slot_mask: *slot_mask,
                        expected: *expected,
                    }
                } else {
                    PBool::FuncSlotNeqConst {
                        var: *var,
                        local_slot: *local_slot,
                        bits_per_slot: *bits_per_slot,
                        slot_mask: *slot_mask,
                        expected: *expected,
                    }
                });
            }
            return Some(if is_eq {
                PBool::EqIdx(l_idx, r_idx)
            } else {
                PBool::NeqIdx(l_idx, r_idx)
            });
        }

        if let (Some(l_int), Some(r_int)) = (self.compile_int(lhs), self.compile_int(rhs)) {
            return Some(PBool::IntCmp {
                op: if is_eq { IntCmpOp::Eq } else { IntCmpOp::Neq },
                left: l_int,
                right: r_int,
            });
        }

        None
    }

    fn compile_in_bool(
        &self,
        is_in: bool,
        left: &CompiledExpr,
        right: &CompiledExpr,
        locals: &[LocalDomain],
    ) -> Option<PBool> {
        let lhs = self.resolve_zero_arg_op(left);
        let rhs = self.resolve_zero_arg_op(right);

        if let CompiledExpr::Var(var) = rhs
            && let VarDomain::BitSet { universe } = &self.domains[*var]
            && let Some(elem_idx) = self.compile_idx(lhs, universe, locals)
        {
            let pred = PBool::BitSetContains { var: *var, elem: elem_idx };
            return Some(if is_in { pred } else { PBool::Not(Box::new(pred)) });
        }

        if is_in && let CompiledExpr::Var(var) = lhs {
            match (&self.domains[*var], rhs) {
                (
                    VarDomain::Func { domain, codomain, .. },
                    CompiledExpr::FuncSet { domain: d_expr, codomain: c_expr },
                ) => {
                    let d = self.eval_const_set(d_expr)?;
                    let c = self.eval_const_set(c_expr)?;
                    if d == *domain && c == *codomain {
                        return Some(PBool::Const(true));
                    }
                }
                (VarDomain::Scalar { values }, _) => {
                    if let Some(s) = self.eval_const_set(rhs)
                        && s == *values
                    {
                        return Some(PBool::Const(true));
                    }
                }
                (
                    VarDomain::Seq { elem_values, .. },
                    CompiledExpr::BuiltinCall { op: BuiltinOp::Seq, args },
                ) if args.len() == 1 => {
                    if let Some(s) = self.eval_const_set(&args[0])
                        && s == *elem_values
                    {
                        return Some(PBool::Const(true));
                    }
                }
                _ => {}
            }
        }
        None
    }

    fn compile_subset_eq_bool(&self, left: &CompiledExpr, right: &CompiledExpr) -> Option<PBool> {
        let lhs = self.resolve_zero_arg_op(left);
        let CompiledExpr::Var(var) = lhs else {
            return None;
        };
        let VarDomain::BitSet { universe } = &self.domains[*var] else {
            return None;
        };
        let rhs_elems = self.eval_const_set(right)?;
        let mut mask = 0u64;
        for (bit, u_elem) in universe.iter().enumerate() {
            if find_value_index(&rhs_elems, u_elem).is_some() {
                mask |= 1u64 << bit;
            }
        }
        let all_mask = if universe.len() == 64 { u64::MAX } else { (1u64 << universe.len()) - 1 };
        if (mask & all_mask) == all_mask {
            Some(PBool::Const(true))
        } else {
            Some(PBool::BitSetSubset { var: *var, mask })
        }
    }

    fn compile_quantifier_bool(
        &self,
        kind: Quantifier,
        bounds: &[CompiledBound],
        bound_idx: usize,
        body: &CompiledExpr,
        locals: &[LocalDomain],
    ) -> Option<PBool> {
        if bound_idx == bounds.len() {
            return self.compile_bool(body, locals);
        }
        let bound = &bounds[bound_idx];
        let dom_values = self.eval_const_set(&bound.domain)?;
        let mut inner_locals = locals.to_vec();
        let mut slots = Vec::with_capacity(bound.var_count);
        for _ in 0..bound.var_count {
            let slot = inner_locals.len();
            if slot >= MAX_PACKED_LOCALS {
                return None;
            }
            inner_locals.push(LocalDomain { values: dom_values.clone() });
            slots.push(slot);
        }
        let mut compiled =
            self.compile_quantifier_bool(kind, bounds, bound_idx + 1, body, &inner_locals)?;
        let dom_len = dom_values.len();
        for slot in slots.into_iter().rev() {
            compiled = match kind {
                Quantifier::Forall => PBool::Forall {
                    local_slot: slot,
                    domain_len: dom_len,
                    body: Box::new(compiled),
                },
                Quantifier::Exists => PBool::Exists {
                    local_slot: slot,
                    domain_len: dom_len,
                    body: Box::new(compiled),
                },
            };
        }
        Some(compiled)
    }

    fn compile_action(
        &self,
        expr: &CompiledExpr,
        label: Option<&'static str>,
        locals: &[LocalDomain],
    ) -> Option<PAction> {
        match expr {
            CompiledExpr::OrList(items) => {
                let mut branches = Vec::with_capacity(items.len());
                for item in items {
                    let branch_label = self.infer_label(item).or(label);
                    branches.push(self.compile_action(item, branch_label, locals)?);
                }
                Some(PAction::Or(branches))
            }
            CompiledExpr::Binary { op: BinaryOp::Or, left, right } => {
                let l_label = self.infer_label(left).or(label);
                let r_label = self.infer_label(right).or(label);
                Some(PAction::Or(vec![
                    self.compile_action(left, l_label, locals)?,
                    self.compile_action(right, r_label, locals)?,
                ]))
            }
            CompiledExpr::Quantifier { kind: Quantifier::Exists, bounds, body } => {
                if bounds.len() != 1 || bounds[0].var_count != 1 {
                    return None;
                }
                let dom_values = self.eval_const_set(&bounds[0].domain)?;
                let slot = locals.len();
                if slot >= MAX_PACKED_LOCALS {
                    return None;
                }
                let mut inner_locals = locals.to_vec();
                inner_locals.push(LocalDomain { values: dom_values.clone() });
                let compiled_body = self.compile_action(body, label, &inner_locals)?;
                Some(PAction::Exists {
                    local_slot: slot,
                    domain_len: dom_values.len(),
                    body: Box::new(compiled_body),
                })
            }
            CompiledExpr::OpCall { op_id, args } => {
                if *op_id >= self.model.ops.len() {
                    return None;
                }
                let op = &self.model.ops[*op_id];
                let op_label = Some(op.name);
                if args.is_empty() {
                    let compiled = self.compile_action(&op.body, op_label, &[])?;
                    if locals.is_empty() {
                        return Some(compiled);
                    }
                    return remap_action_locals(compiled, &[], locals.len());
                }
                // Map call arguments (currently must be local variables) into callee's frame.
                let mut callee_locals = Vec::with_capacity(args.len());
                let mut local_remap = Vec::with_capacity(args.len());
                for arg in args {
                    if let CompiledExpr::Local(caller_slot) = arg {
                        callee_locals.push(locals.get(*caller_slot)?.clone());
                        local_remap.push(*caller_slot);
                    } else {
                        return None;
                    }
                }
                let compiled = self.compile_action(&op.body, op_label, &callee_locals)?;
                remap_action_locals(compiled, &local_remap, locals.len())
            }
            CompiledExpr::AndList(items) => {
                let mut guards = Vec::new();
                let mut assigns = Vec::new();
                let mut assigned_mask = 0u32;
                self.collect_branch_conjuncts(
                    items,
                    locals,
                    &mut guards,
                    &mut assigns,
                    &mut assigned_mask,
                )?;
                let all_vars_mask = (1u32 << self.domains.len()) - 1;
                if assigned_mask != all_vars_mask {
                    return None;
                }
                Some(PAction::Branch { label, guards, assigns })
            }
            _ => None,
        }
    }

    fn collect_branch_conjuncts(
        &self,
        items: &[CompiledExpr],
        locals: &[LocalDomain],
        guards: &mut Vec<PBool>,
        assigns: &mut Vec<PAssign>,
        assigned_mask: &mut u32,
    ) -> Option<()> {
        let mut seen_fallible_assign = false;
        for item in items {
            match item {
                CompiledExpr::Unchanged(vars) => {
                    for &var in vars {
                        let bit = 1u32 << var;
                        if (*assigned_mask & bit) != 0 {
                            return None;
                        }
                        *assigned_mask |= bit;
                    }
                }
                CompiledExpr::Binary { op: BinaryOp::Eq, left, right }
                    if matches!(left.as_ref(), CompiledExpr::PrimedVar(_)) =>
                {
                    let CompiledExpr::PrimedVar(var) = left.as_ref() else {
                        unreachable!();
                    };
                    let bit = 1u32 << *var;
                    if (*assigned_mask & bit) != 0 {
                        return None;
                    }
                    let assign = self.compile_assign(*var, right, locals)?;
                    if passign_is_fallible(&assign) {
                        seen_fallible_assign = true;
                    }
                    assigns.push(assign);
                    *assigned_mask |= bit;
                }
                _ => {
                    if seen_fallible_assign {
                        return None;
                    }
                    guards.push(self.compile_bool(item, locals)?);
                }
            }
        }
        Some(())
    }

    fn compile_assign(
        &self,
        var: usize,
        rhs: &CompiledExpr,
        locals: &[LocalDomain],
    ) -> Option<PAssign> {
        let rhs = self.resolve_zero_arg_op(rhs);
        match &self.domains[var] {
            VarDomain::Scalar { values } => {
                if let CompiledExpr::Literal(val) = rhs {
                    let idx = find_value_index(values, val)?;
                    return Some(PAssign::SetConst { var, word: idx as u64 });
                }
                None
            }
            VarDomain::BitSet { universe } => {
                if let CompiledExpr::Binary { op: BinaryOp::Cup, left, right } = rhs
                    && matches!(self.resolve_zero_arg_op(left), CompiledExpr::Var(v) if *v == var)
                {
                    let elem_expr = match right.as_ref() {
                        CompiledExpr::SetEnum(items) if items.len() == 1 => &items[0],
                        CompiledExpr::Literal(Value::Set(elems)) if elems.len() == 1 => {
                            let idx = find_value_index(universe, &elems[0])?;
                            return Some(PAssign::BitSetInsert {
                                var,
                                elem: PIdx::Const(idx as u64),
                            });
                        }
                        _ => return None,
                    };
                    let elem = self.compile_idx(elem_expr, universe, locals)?;
                    // Verify every possible value of `elem` is in `universe` (no u64::MAX).
                    if has_missing_table_entry(&elem) {
                        return None;
                    }
                    return Some(PAssign::BitSetInsert { var, elem });
                }
                if let CompiledExpr::Binary { op: BinaryOp::SetMinus, left, right } = rhs
                    && matches!(self.resolve_zero_arg_op(left), CompiledExpr::Var(v) if *v == var)
                    && let CompiledExpr::SetEnum(items) = right.as_ref()
                    && items.len() == 1
                {
                    let elem = self.compile_idx(&items[0], universe, locals)?;
                    if has_missing_table_entry(&elem) {
                        return None;
                    }
                    return Some(PAssign::BitSetRemove { var, elem });
                }
                None
            }
            VarDomain::Func { domain, codomain, bits_per_slot, slot_mask } => {
                if let CompiledExpr::Except { base, updates } = rhs
                    && updates.len() == 1
                    && matches!(self.resolve_zero_arg_op(base), CompiledExpr::Var(v) if *v == var)
                    && updates[0].path.len() == 1
                    && let CompiledExceptPath::Index(idx_exprs) = &updates[0].path[0]
                    && idx_exprs.len() == 1
                {
                    let key = self.compile_idx(&idx_exprs[0], domain, locals)?;
                    let val = self.compile_idx(&updates[0].value, codomain, locals)?;
                    if has_missing_table_entry(&key) || has_missing_table_entry(&val) {
                        return None;
                    }
                    return Some(PAssign::FuncExcept {
                        var,
                        key,
                        val,
                        bits_per_slot: *bits_per_slot,
                        slot_mask: *slot_mask,
                    });
                }
                None
            }
            VarDomain::Seq { elem_values, bits_per_elem, max_len, .. } => match rhs {
                CompiledExpr::BuiltinCall { op: BuiltinOp::Append, args }
                    if args.len() == 2
                        && matches!(self.resolve_zero_arg_op(&args[0]), CompiledExpr::Var(v) if *v == var) =>
                {
                    let elem = self.compile_idx(&args[1], elem_values, locals)?;
                    if has_missing_table_entry(&elem) {
                        return None;
                    }
                    Some(PAssign::SeqAppend {
                        var,
                        elem,
                        bits_per_elem: *bits_per_elem,
                        max_len: *max_len,
                    })
                }
                CompiledExpr::BuiltinCall { op: BuiltinOp::Tail, args }
                    if args.len() == 1
                        && matches!(self.resolve_zero_arg_op(&args[0]), CompiledExpr::Var(v) if *v == var) =>
                {
                    Some(PAssign::SeqTail { var, bits_per_elem: *bits_per_elem })
                }
                _ => None,
            },
        }
    }

    fn infer_label(&self, expr: &CompiledExpr) -> Option<&'static str> {
        match expr {
            CompiledExpr::OpCall { op_id, .. } => self.model.ops.get(*op_id).map(|op| op.name),
            _ => None,
        }
    }
}

fn remap_local_slot(slot: usize, remap: &[usize], caller_locals_len: usize) -> Option<usize> {
    if let Some(&mapped) = remap.get(slot) {
        Some(mapped)
    } else {
        let shifted = caller_locals_len.checked_add(slot - remap.len())?;
        (shifted < MAX_PACKED_LOCALS).then_some(shifted)
    }
}

fn remap_idx_locals(idx: PIdx, remap: &[usize], caller_locals_len: usize) -> Option<PIdx> {
    match idx {
        PIdx::Local(slot) => Some(PIdx::Local(remap_local_slot(slot, remap, caller_locals_len)?)),
        PIdx::FuncApplyLocal { var, local_slot, bits_per_slot, slot_mask } => {
            Some(PIdx::FuncApplyLocal {
                var,
                local_slot: remap_local_slot(local_slot, remap, caller_locals_len)?,
                bits_per_slot,
                slot_mask,
            })
        }
        PIdx::FuncApply { var, key, bits_per_slot, slot_mask } => Some(PIdx::FuncApply {
            var,
            key: Box::new(remap_idx_locals(*key, remap, caller_locals_len)?),
            bits_per_slot,
            slot_mask,
        }),
        PIdx::LocalTable { local_slot, table } => Some(PIdx::LocalTable {
            local_slot: remap_local_slot(local_slot, remap, caller_locals_len)?,
            table,
        }),
        PIdx::TableLookup { index, table } => Some(PIdx::TableLookup {
            index: Box::new(remap_idx_locals(*index, remap, caller_locals_len)?),
            table,
        }),
        other @ (PIdx::Const(_) | PIdx::Var(_) | PIdx::SeqHead { .. }) => Some(other),
    }
}

fn remap_bool_locals(pred: PBool, remap: &[usize], caller_locals_len: usize) -> Option<PBool> {
    match pred {
        PBool::Not(inner) => {
            Some(PBool::Not(Box::new(remap_bool_locals(*inner, remap, caller_locals_len)?)))
        }
        PBool::And(items) => Some(PBool::And(
            items
                .into_iter()
                .map(|item| remap_bool_locals(item, remap, caller_locals_len))
                .collect::<Option<Vec<_>>>()?,
        )),
        PBool::Or(items) => Some(PBool::Or(
            items
                .into_iter()
                .map(|item| remap_bool_locals(item, remap, caller_locals_len))
                .collect::<Option<Vec<_>>>()?,
        )),
        PBool::EqIdx(l, r) => Some(PBool::EqIdx(
            remap_idx_locals(l, remap, caller_locals_len)?,
            remap_idx_locals(r, remap, caller_locals_len)?,
        )),
        PBool::NeqIdx(l, r) => Some(PBool::NeqIdx(
            remap_idx_locals(l, remap, caller_locals_len)?,
            remap_idx_locals(r, remap, caller_locals_len)?,
        )),
        PBool::FuncSlotEqConst { var, local_slot, bits_per_slot, slot_mask, expected } => {
            Some(PBool::FuncSlotEqConst {
                var,
                local_slot: remap_local_slot(local_slot, remap, caller_locals_len)?,
                bits_per_slot,
                slot_mask,
                expected,
            })
        }
        PBool::FuncSlotNeqConst { var, local_slot, bits_per_slot, slot_mask, expected } => {
            Some(PBool::FuncSlotNeqConst {
                var,
                local_slot: remap_local_slot(local_slot, remap, caller_locals_len)?,
                bits_per_slot,
                slot_mask,
                expected,
            })
        }
        PBool::BitSetContains { var, elem } => Some(PBool::BitSetContains {
            var,
            elem: remap_idx_locals(elem, remap, caller_locals_len)?,
        }),
        PBool::Forall { local_slot, domain_len, body } => Some(PBool::Forall {
            local_slot: remap_local_slot(local_slot, remap, caller_locals_len)?,
            domain_len,
            body: Box::new(remap_bool_locals(*body, remap, caller_locals_len)?),
        }),
        PBool::Exists { local_slot, domain_len, body } => Some(PBool::Exists {
            local_slot: remap_local_slot(local_slot, remap, caller_locals_len)?,
            domain_len,
            body: Box::new(remap_bool_locals(*body, remap, caller_locals_len)?),
        }),
        PBool::If { cond, then_branch, else_branch } => Some(PBool::If {
            cond: Box::new(remap_bool_locals(*cond, remap, caller_locals_len)?),
            then_branch: Box::new(remap_bool_locals(*then_branch, remap, caller_locals_len)?),
            else_branch: Box::new(remap_bool_locals(*else_branch, remap, caller_locals_len)?),
        }),
        other @ (PBool::Const(_)
        | PBool::BitSetEq { .. }
        | PBool::BitSetSubset { .. }
        | PBool::SeqIsEmpty { .. }
        | PBool::IntCmp { .. }
        | PBool::ForallFuncSlotNeqConst { .. }
        | PBool::Packed(_)) => Some(other),
    }
}

fn remap_assign_locals(
    assign: PAssign,
    remap: &[usize],
    caller_locals_len: usize,
) -> Option<PAssign> {
    match assign {
        PAssign::BitSetInsert { var, elem } => Some(PAssign::BitSetInsert {
            var,
            elem: remap_idx_locals(elem, remap, caller_locals_len)?,
        }),
        PAssign::BitSetRemove { var, elem } => Some(PAssign::BitSetRemove {
            var,
            elem: remap_idx_locals(elem, remap, caller_locals_len)?,
        }),
        PAssign::FuncExcept { var, key, val, bits_per_slot, slot_mask } => {
            Some(PAssign::FuncExcept {
                var,
                key: remap_idx_locals(key, remap, caller_locals_len)?,
                val: remap_idx_locals(val, remap, caller_locals_len)?,
                bits_per_slot,
                slot_mask,
            })
        }
        PAssign::SeqAppend { var, elem, bits_per_elem, max_len } => Some(PAssign::SeqAppend {
            var,
            elem: remap_idx_locals(elem, remap, caller_locals_len)?,
            bits_per_elem,
            max_len,
        }),
        other @ (PAssign::SetConst { .. }
        | PAssign::SeqTail { .. }
        | PAssign::PackedSetConst { .. }
        | PAssign::PackedBitSetInsertConst { .. }
        | PAssign::PackedBitSetInsertLocal { .. }
        | PAssign::PackedFuncExceptLocalConst { .. }) => Some(other),
    }
}

fn remap_action_locals(
    action: PAction,
    remap: &[usize],
    caller_locals_len: usize,
) -> Option<PAction> {
    match action {
        PAction::Branch { label, guards, assigns } => Some(PAction::Branch {
            label,
            guards: guards
                .into_iter()
                .map(|g| remap_bool_locals(g, remap, caller_locals_len))
                .collect::<Option<Vec<_>>>()?,
            assigns: assigns
                .into_iter()
                .map(|a| remap_assign_locals(a, remap, caller_locals_len))
                .collect::<Option<Vec<_>>>()?,
        }),
        PAction::Or(branches) => Some(PAction::Or(
            branches
                .into_iter()
                .map(|b| remap_action_locals(b, remap, caller_locals_len))
                .collect::<Option<Vec<_>>>()?,
        )),
        PAction::Exists { local_slot, domain_len, body } => Some(PAction::Exists {
            local_slot: remap_local_slot(local_slot, remap, caller_locals_len)?,
            domain_len,
            body: Box::new(remap_action_locals(*body, remap, caller_locals_len)?),
        }),
        PAction::ExistsBranches { local_slot, domain_len, branches } => {
            Some(PAction::ExistsBranches {
                local_slot: remap_local_slot(local_slot, remap, caller_locals_len)?,
                domain_len,
                branches: branches
                    .into_iter()
                    .map(|b| {
                        Some(HoistedBranch {
                            label: b.label,
                            outer_guards: b
                                .outer_guards
                                .into_iter()
                                .map(|g| remap_bool_locals(g, remap, caller_locals_len))
                                .collect::<Option<Vec<_>>>()?,
                            inner_guards: b
                                .inner_guards
                                .into_iter()
                                .map(|g| remap_bool_locals(g, remap, caller_locals_len))
                                .collect::<Option<Vec<_>>>()?,
                            assigns: b
                                .assigns
                                .into_iter()
                                .map(|a| remap_assign_locals(a, remap, caller_locals_len))
                                .collect::<Option<Vec<_>>>()?,
                        })
                    })
                    .collect::<Option<Vec<_>>>()?,
            })
        }
    }
}

enum AssignFallback {
    SeqOverflow,
    RuntimeViolation(&'static str),
}

fn assign_target_var(assign: &PAssign) -> usize {
    match assign {
        PAssign::SetConst { var, .. }
        | PAssign::BitSetInsert { var, .. }
        | PAssign::BitSetRemove { var, .. }
        | PAssign::FuncExcept { var, .. }
        | PAssign::SeqAppend { var, .. }
        | PAssign::SeqTail { var, .. }
        | PAssign::PackedSetConst { var, .. }
        | PAssign::PackedBitSetInsertConst { var, .. }
        | PAssign::PackedBitSetInsertLocal { var, .. }
        | PAssign::PackedFuncExceptLocalConst { var, .. } => *var,
    }
}

#[inline]
#[expect(
    clippy::cast_possible_truncation,
    reason = "value is range-checked or bit-masked before narrowing cast"
)]
fn apply_packed_assign(
    assign: &PAssign,
    cur: &[u64; MAX_PACKED_VARS],
    locals: &[u64; MAX_PACKED_LOCALS],
    next: &mut [u64; MAX_PACKED_VARS],
) -> Result<(), AssignFallback> {
    match assign {
        PAssign::SetConst { var, word } => {
            next[*var] = *word;
        }
        PAssign::BitSetInsert { var, elem } => {
            let idx = elem.eval(cur, locals).map_err(AssignFallback::RuntimeViolation)?;
            next[*var] = cur[*var] | (1u64 << idx);
        }
        PAssign::BitSetRemove { var, elem } => {
            let idx = elem.eval(cur, locals).map_err(AssignFallback::RuntimeViolation)?;
            next[*var] = cur[*var] & !(1u64 << idx);
        }
        PAssign::FuncExcept { var, key, val, bits_per_slot, slot_mask } => {
            let slot = key.eval(cur, locals).map_err(AssignFallback::RuntimeViolation)?;
            let new_val = val.eval(cur, locals).map_err(AssignFallback::RuntimeViolation)?;
            let shift = (slot as u32) * bits_per_slot;
            next[*var] = (cur[*var] & !(*slot_mask << shift)) | (new_val << shift);
        }
        PAssign::SeqAppend { var, elem, bits_per_elem, max_len } => {
            let seq = cur[*var];
            let len = (seq & SEQ_LEN_MASK) as usize;
            let item = elem.eval(cur, locals).map_err(AssignFallback::RuntimeViolation)?;
            if len >= *max_len {
                return Err(AssignFallback::SeqOverflow);
            }
            let shift = SEQ_LEN_BITS + (len as u32) * bits_per_elem;
            next[*var] = (seq + 1) | (item << shift);
        }
        PAssign::SeqTail { var, bits_per_elem } => {
            let seq = cur[*var];
            let len = seq & SEQ_LEN_MASK;
            if len == 0 {
                return Err(AssignFallback::RuntimeViolation(eval_violation_label(
                    "Tail of empty sequence",
                )));
            }
            let elems = (seq >> (SEQ_LEN_BITS + bits_per_elem)) << SEQ_LEN_BITS;
            next[*var] = elems | (len - 1);
        }
        PAssign::PackedSetConst { .. }
        | PAssign::PackedBitSetInsertConst { .. }
        | PAssign::PackedBitSetInsertLocal { .. }
        | PAssign::PackedFuncExceptLocalConst { .. } => {
            unreachable!("Packed1-only assign variants are never evaluated on PackedN");
        }
    }
    Ok(())
}

fn pidx_uses_local(idx: &PIdx, target: usize) -> bool {
    match idx {
        PIdx::Local(slot)
        | PIdx::FuncApplyLocal { local_slot: slot, .. }
        | PIdx::LocalTable { local_slot: slot, .. } => *slot == target,
        PIdx::FuncApply { key, .. } => pidx_uses_local(key, target),
        PIdx::TableLookup { index, .. } => pidx_uses_local(index, target),
        PIdx::Const(_) | PIdx::Var(_) | PIdx::SeqHead { .. } => false,
    }
}

fn pbool_uses_local(pred: &PBool, target: usize) -> bool {
    match pred {
        PBool::Const(_)
        | PBool::BitSetEq { .. }
        | PBool::BitSetSubset { .. }
        | PBool::SeqIsEmpty { .. }
        | PBool::IntCmp { .. }
        | PBool::ForallFuncSlotNeqConst { .. }
        | PBool::Packed(
            Packed1Bool::BitsEq { .. }
            | Packed1Bool::BitsNeq { .. }
            | Packed1Bool::ForallFuncSlotNeqConst { .. },
        ) => false,
        PBool::Not(inner) => pbool_uses_local(inner, target),
        PBool::And(items) | PBool::Or(items) => {
            items.iter().any(|item| pbool_uses_local(item, target))
        }
        PBool::EqIdx(l, r) | PBool::NeqIdx(l, r) => {
            pidx_uses_local(l, target) || pidx_uses_local(r, target)
        }
        PBool::FuncSlotEqConst { local_slot, .. }
        | PBool::FuncSlotNeqConst { local_slot, .. }
        | PBool::Packed(
            Packed1Bool::BitLocal { local_slot, .. }
            | Packed1Bool::FuncSlotEqConst { local_slot, .. }
            | Packed1Bool::FuncSlotNeqConst { local_slot, .. },
        ) => *local_slot == target,
        PBool::BitSetContains { elem, .. } => pidx_uses_local(elem, target),
        PBool::Forall { body, .. } | PBool::Exists { body, .. } => pbool_uses_local(body, target),
        PBool::If { cond, then_branch, else_branch } => {
            pbool_uses_local(cond, target)
                || pbool_uses_local(then_branch, target)
                || pbool_uses_local(else_branch, target)
        }
    }
}

fn passign_is_fallible(assign: &PAssign) -> bool {
    match assign {
        PAssign::SeqTail { .. } => true,
        PAssign::BitSetInsert { elem, .. }
        | PAssign::BitSetRemove { elem, .. }
        | PAssign::SeqAppend { elem, .. } => pidx_is_fallible(elem),
        PAssign::FuncExcept { key, val, .. } => pidx_is_fallible(key) || pidx_is_fallible(val),
        PAssign::SetConst { .. }
        | PAssign::PackedSetConst { .. }
        | PAssign::PackedBitSetInsertConst { .. }
        | PAssign::PackedBitSetInsertLocal { .. }
        | PAssign::PackedFuncExceptLocalConst { .. } => false,
    }
}

fn pidx_is_fallible(idx: &PIdx) -> bool {
    match idx {
        PIdx::SeqHead { .. } => true,
        PIdx::FuncApply { key, .. } => pidx_is_fallible(key),
        PIdx::TableLookup { index, .. } => pidx_is_fallible(index),
        PIdx::Const(_)
        | PIdx::Var(_)
        | PIdx::Local(_)
        | PIdx::FuncApplyLocal { .. }
        | PIdx::LocalTable { .. } => false,
    }
}

fn pbool_is_fallible(pred: &PBool) -> bool {
    match pred {
        PBool::Const(_)
        | PBool::BitSetEq { .. }
        | PBool::BitSetSubset { .. }
        | PBool::SeqIsEmpty { .. }
        | PBool::IntCmp { .. }
        | PBool::FuncSlotEqConst { .. }
        | PBool::FuncSlotNeqConst { .. }
        | PBool::ForallFuncSlotNeqConst { .. }
        | PBool::Packed(_) => false,
        PBool::Not(inner) => pbool_is_fallible(inner),
        PBool::And(items) | PBool::Or(items) => items.iter().any(pbool_is_fallible),
        PBool::EqIdx(l, r) | PBool::NeqIdx(l, r) => pidx_is_fallible(l) || pidx_is_fallible(r),
        PBool::BitSetContains { elem, .. } => pidx_is_fallible(elem),
        PBool::Forall { body, .. } | PBool::Exists { body, .. } => pbool_is_fallible(body),
        PBool::If { cond, then_branch, else_branch } => {
            pbool_is_fallible(cond)
                || pbool_is_fallible(then_branch)
                || pbool_is_fallible(else_branch)
        }
    }
}

fn negate_bool(pred: PBool) -> PBool {
    match pred {
        PBool::Const(flag) => PBool::Const(!flag),
        PBool::Not(inner) => *inner,
        PBool::EqIdx(l, r) => PBool::NeqIdx(l, r),
        PBool::NeqIdx(l, r) => PBool::EqIdx(l, r),
        PBool::FuncSlotEqConst { var, local_slot, bits_per_slot, slot_mask, expected } => {
            PBool::FuncSlotNeqConst { var, local_slot, bits_per_slot, slot_mask, expected }
        }
        PBool::FuncSlotNeqConst { var, local_slot, bits_per_slot, slot_mask, expected } => {
            PBool::FuncSlotEqConst { var, local_slot, bits_per_slot, slot_mask, expected }
        }
        other => PBool::Not(Box::new(other)),
    }
}

fn optimize_bool(pred: PBool) -> PBool {
    match pred {
        PBool::Not(inner) => match optimize_bool(*inner) {
            PBool::And(items) if !items.iter().any(pbool_is_fallible) => {
                PBool::Or(items.into_iter().map(negate_bool).collect())
            }
            other => negate_bool(other),
        },
        PBool::And(items) => PBool::And(items.into_iter().map(optimize_bool).collect()),
        PBool::Or(items) => PBool::Or(items.into_iter().map(optimize_bool).collect()),
        PBool::Forall { local_slot, domain_len, body } => {
            let opt_body = optimize_bool(*body);
            match opt_body {
                PBool::Or(items) if !items.iter().any(pbool_is_fallible) => {
                    let mut outer = Vec::new();
                    let mut inner = Vec::new();
                    for item in items {
                        if pbool_uses_local(&item, local_slot) {
                            inner.push(item);
                        } else {
                            outer.push(item);
                        }
                    }
                    if outer.is_empty() {
                        PBool::Forall { local_slot, domain_len, body: Box::new(PBool::Or(inner)) }
                    } else if inner.is_empty() {
                        if domain_len == 0 {
                            PBool::Const(true)
                        } else if outer.len() == 1 {
                            outer.remove(0)
                        } else {
                            PBool::Or(outer)
                        }
                    } else {
                        let inner_pred =
                            if inner.len() == 1 { inner.remove(0) } else { PBool::Or(inner) };
                        let inner_forall = optimize_bool(PBool::Forall {
                            local_slot,
                            domain_len,
                            body: Box::new(inner_pred),
                        });
                        outer.push(inner_forall);
                        PBool::Or(outer)
                    }
                }
                PBool::FuncSlotNeqConst {
                    var,
                    local_slot: slot,
                    bits_per_slot,
                    slot_mask,
                    expected,
                } if slot == local_slot => PBool::ForallFuncSlotNeqConst {
                    var,
                    domain_len,
                    bits_per_slot,
                    slot_mask,
                    forbidden: expected,
                },
                other => PBool::Forall { local_slot, domain_len, body: Box::new(other) },
            }
        }
        PBool::Exists { local_slot, domain_len, body } => {
            PBool::Exists { local_slot, domain_len, body: Box::new(optimize_bool(*body)) }
        }
        PBool::If { cond, then_branch, else_branch } => PBool::If {
            cond: Box::new(optimize_bool(*cond)),
            then_branch: Box::new(optimize_bool(*then_branch)),
            else_branch: Box::new(optimize_bool(*else_branch)),
        },
        other => other,
    }
}

fn contiguous_table_offset(table: &[u64]) -> Option<u32> {
    let base = *table.first()?;
    let base_u32 = u32::try_from(base).ok()?;
    table.iter().enumerate().all(|(idx, &val)| val == base + (idx as u64)).then_some(base_u32)
}

fn specialize_packed1_bool(
    pred: PBool,
    shifts: &[u32; MAX_PACKED_VARS],
    masks: &[u64; MAX_PACKED_VARS],
) -> PBool {
    match pred {
        PBool::Not(inner) => PBool::Not(Box::new(specialize_packed1_bool(*inner, shifts, masks))),
        PBool::And(items) => PBool::And(
            items.into_iter().map(|it| specialize_packed1_bool(it, shifts, masks)).collect(),
        ),
        PBool::Or(items) => PBool::Or(
            items.into_iter().map(|it| specialize_packed1_bool(it, shifts, masks)).collect(),
        ),
        PBool::EqIdx(PIdx::Var(var), PIdx::Const(val))
        | PBool::EqIdx(PIdx::Const(val), PIdx::Var(var)) => PBool::Packed(Packed1Bool::BitsEq {
            mask: masks[var] << shifts[var],
            expected: val << shifts[var],
        }),
        PBool::NeqIdx(PIdx::Var(var), PIdx::Const(val))
        | PBool::NeqIdx(PIdx::Const(val), PIdx::Var(var)) => PBool::Packed(Packed1Bool::BitsNeq {
            mask: masks[var] << shifts[var],
            expected: val << shifts[var],
        }),
        PBool::BitSetEq { var, mask } => PBool::Packed(Packed1Bool::BitsEq {
            mask: masks[var] << shifts[var],
            expected: mask << shifts[var],
        }),
        PBool::SeqIsEmpty { var, negated } => {
            let len_mask = SEQ_LEN_MASK << shifts[var];
            if negated {
                PBool::Packed(Packed1Bool::BitsNeq { mask: len_mask, expected: 0 })
            } else {
                PBool::Packed(Packed1Bool::BitsEq { mask: len_mask, expected: 0 })
            }
        }
        PBool::BitSetContains { var, elem: PIdx::Const(idx) } => {
            if let Ok(bit) = u32::try_from(idx)
                && bit < 64
                && ((masks[var] >> bit) & 1) != 0
            {
                PBool::Packed(Packed1Bool::BitsNeq {
                    mask: 1u64 << (shifts[var] + bit),
                    expected: 0,
                })
            } else {
                PBool::Const(false)
            }
        }
        PBool::BitSetContains { var, elem: PIdx::Local(local_slot) } => {
            PBool::Packed(Packed1Bool::BitLocal { var_shift: shifts[var], local_slot })
        }
        PBool::BitSetContains { var, elem: PIdx::LocalTable { local_slot, table } } => {
            if let Some(offset) = contiguous_table_offset(&table) {
                PBool::Packed(Packed1Bool::BitLocal { var_shift: shifts[var] + offset, local_slot })
            } else {
                PBool::BitSetContains { var, elem: PIdx::LocalTable { local_slot, table } }
            }
        }
        PBool::FuncSlotEqConst { var, local_slot, bits_per_slot, slot_mask, expected } => {
            PBool::Packed(Packed1Bool::FuncSlotEqConst {
                var_shift: shifts[var],
                local_slot,
                bits_per_slot,
                slot_mask,
                expected,
            })
        }
        PBool::FuncSlotNeqConst { var, local_slot, bits_per_slot, slot_mask, expected } => {
            PBool::Packed(Packed1Bool::FuncSlotNeqConst {
                var_shift: shifts[var],
                local_slot,
                bits_per_slot,
                slot_mask,
                expected,
            })
        }
        PBool::ForallFuncSlotNeqConst { var, domain_len, bits_per_slot, slot_mask, forbidden } => {
            PBool::Packed(Packed1Bool::ForallFuncSlotNeqConst {
                var_shift: shifts[var],
                domain_len,
                bits_per_slot,
                slot_mask,
                forbidden,
            })
        }
        PBool::Forall { local_slot, domain_len, body } => PBool::Forall {
            local_slot,
            domain_len,
            body: Box::new(specialize_packed1_bool(*body, shifts, masks)),
        },
        PBool::Exists { local_slot, domain_len, body } => PBool::Exists {
            local_slot,
            domain_len,
            body: Box::new(specialize_packed1_bool(*body, shifts, masks)),
        },
        PBool::If { cond, then_branch, else_branch } => PBool::If {
            cond: Box::new(specialize_packed1_bool(*cond, shifts, masks)),
            then_branch: Box::new(specialize_packed1_bool(*then_branch, shifts, masks)),
            else_branch: Box::new(specialize_packed1_bool(*else_branch, shifts, masks)),
        },
        other => other,
    }
}

fn specialize_packed1_assign(
    assign: PAssign,
    shifts: &[u32; MAX_PACKED_VARS],
    masks: &[u64; MAX_PACKED_VARS],
) -> PAssign {
    match assign {
        PAssign::SetConst { var, word } => PAssign::PackedSetConst {
            var,
            clear_mask: !(masks[var] << shifts[var]),
            set_bits: word << shifts[var],
        },
        PAssign::BitSetInsert { var, elem: PIdx::Const(idx) } => {
            if let Ok(bit) = u32::try_from(idx) {
                PAssign::PackedBitSetInsertConst { var, bit_mask: 1u64 << (shifts[var] + bit) }
            } else {
                PAssign::BitSetInsert { var, elem: PIdx::Const(idx) }
            }
        }
        PAssign::BitSetInsert { var, elem: PIdx::Local(local_slot) } => {
            PAssign::PackedBitSetInsertLocal { var, var_shift: shifts[var], local_slot }
        }
        PAssign::BitSetInsert { var, elem: PIdx::LocalTable { local_slot, table } } => {
            if let Some(offset) = contiguous_table_offset(&table) {
                PAssign::PackedBitSetInsertLocal {
                    var,
                    var_shift: shifts[var] + offset,
                    local_slot,
                }
            } else {
                PAssign::BitSetInsert { var, elem: PIdx::LocalTable { local_slot, table } }
            }
        }
        PAssign::FuncExcept {
            var,
            key: PIdx::Local(local_slot),
            val: PIdx::Const(new_val),
            bits_per_slot,
            slot_mask,
        } => PAssign::PackedFuncExceptLocalConst {
            var,
            var_shift: shifts[var],
            local_slot,
            bits_per_slot,
            slot_mask,
            new_val,
        },
        other => other,
    }
}

fn specialize_packed1_action(
    action: PAction,
    shifts: &[u32; MAX_PACKED_VARS],
    masks: &[u64; MAX_PACKED_VARS],
) -> PAction {
    match action {
        PAction::Branch { label, guards, assigns } => PAction::Branch {
            label,
            guards: guards
                .into_iter()
                .map(|g| specialize_packed1_bool(optimize_bool(g), shifts, masks))
                .collect(),
            assigns: assigns
                .into_iter()
                .map(|a| specialize_packed1_assign(a, shifts, masks))
                .collect(),
        },
        PAction::Or(branches) => PAction::Or(
            branches.into_iter().map(|b| specialize_packed1_action(b, shifts, masks)).collect(),
        ),
        PAction::Exists { local_slot, domain_len, body } => PAction::Exists {
            local_slot,
            domain_len,
            body: Box::new(specialize_packed1_action(*body, shifts, masks)),
        },
        PAction::ExistsBranches { local_slot, domain_len, branches } => PAction::ExistsBranches {
            local_slot,
            domain_len,
            branches: branches
                .into_iter()
                .map(|b| HoistedBranch {
                    label: b.label,
                    outer_guards: b
                        .outer_guards
                        .into_iter()
                        .map(|g| specialize_packed1_bool(optimize_bool(g), shifts, masks))
                        .collect(),
                    inner_guards: b
                        .inner_guards
                        .into_iter()
                        .map(|g| specialize_packed1_bool(optimize_bool(g), shifts, masks))
                        .collect(),
                    assigns: b
                        .assigns
                        .into_iter()
                        .map(|a| specialize_packed1_assign(a, shifts, masks))
                        .collect(),
                })
                .collect(),
        },
    }
}

fn merge_packed_outer_guards(guards: &[PBool]) -> Option<(u64, u64, u64)> {
    let mut eq_mask = 0u64;
    let mut eq_val = 0u64;
    let mut nz_mask = 0u64;
    for guard in guards {
        match *guard {
            PBool::Packed(Packed1Bool::BitsEq { mask, expected }) => {
                if (eq_mask & mask) != 0 && (eq_val & mask) != (expected & eq_mask) {
                    return None;
                }
                eq_mask |= mask;
                eq_val |= expected;
            }
            PBool::Packed(Packed1Bool::BitsNeq { mask, expected: 0 }) if nz_mask == 0 => {
                nz_mask = mask;
            }
            _ => return None,
        }
    }
    Some((eq_mask, eq_val, nz_mask))
}

fn compile_fast_hoisted_branch(
    branch: &HoistedBranch,
    local_slot: usize,
    domain_len: usize,
) -> Option<FastPacked1Step> {
    let dom_u32 = u32::try_from(domain_len).ok()?;
    let (outer_eq_mask, outer_eq_val, outer_nz_mask) =
        merge_packed_outer_guards(&branch.outer_guards)?;

    if let [PBool::Packed(Packed1Bool::BitLocal { var_shift: src_shift, local_slot: g_slot })] =
        branch.inner_guards.as_slice()
        && *g_slot == local_slot
        && domain_len <= 64
        && let [PAssign::PackedBitSetInsertLocal { var_shift: dst_shift, local_slot: a_slot, .. }] =
            branch.assigns.as_slice()
        && *a_slot == local_slot
    {
        let src_mask = if domain_len == 64 { u64::MAX } else { (1u64 << domain_len) - 1 };
        return Some(FastPacked1Step::ForEachBitSet {
            label: branch.label,
            outer_eq_mask,
            outer_eq_val,
            outer_nz_mask,
            src_shift: *src_shift,
            src_mask,
            dst_shift: *dst_shift,
        });
    }

    let (func_shift, bits_per_slot, slot_mask, new_val, also_set_bit_shift) =
        match branch.assigns.as_slice() {
            [
                PAssign::PackedFuncExceptLocalConst {
                    var_shift,
                    local_slot: f_slot,
                    bits_per_slot,
                    slot_mask,
                    new_val,
                    ..
                },
            ] if *f_slot == local_slot => (*var_shift, *bits_per_slot, *slot_mask, *new_val, None),
            [
                PAssign::PackedFuncExceptLocalConst {
                    var_shift,
                    local_slot: f_slot,
                    bits_per_slot,
                    slot_mask,
                    new_val,
                    ..
                },
                PAssign::PackedBitSetInsertLocal { var_shift: b_shift, local_slot: b_slot, .. },
            ]
            | [
                PAssign::PackedBitSetInsertLocal { var_shift: b_shift, local_slot: b_slot, .. },
                PAssign::PackedFuncExceptLocalConst {
                    var_shift,
                    local_slot: f_slot,
                    bits_per_slot,
                    slot_mask,
                    new_val,
                    ..
                },
            ] if *f_slot == local_slot && *b_slot == local_slot => {
                (*var_shift, *bits_per_slot, *slot_mask, *new_val, Some(*b_shift))
            }
            _ => return None,
        };

    let guard_val = match branch.inner_guards.as_slice() {
        [] => None,
        [
            PBool::Packed(Packed1Bool::FuncSlotEqConst {
                var_shift: g_shift,
                local_slot: g_slot,
                bits_per_slot: g_bps,
                slot_mask: g_mask,
                expected,
            }),
        ] if *g_slot == local_slot
            && *g_shift == func_shift
            && *g_bps == bits_per_slot
            && *g_mask == slot_mask =>
        {
            Some(*expected)
        }
        _ => return None,
    };

    Some(FastPacked1Step::ForEachFuncSlotUpdate(FastFuncSlotUpdate {
        label: branch.label,
        outer_eq_mask,
        outer_eq_val,
        outer_nz_mask,
        domain_len: dom_u32,
        func_shift,
        bits_per_slot,
        slot_mask,
        guard_val,
        new_val,
        also_set_bit_shift,
    }))
}

fn collect_fast_packed1_steps(action: &PAction, out: &mut Vec<FastPacked1Step>) -> bool {
    match action {
        PAction::Or(branches) => {
            branches.iter().all(|branch| collect_fast_packed1_steps(branch, out))
        }
        PAction::Branch { label, guards, assigns } => {
            let Some((guard_eq_mask, guard_eq_val, guard_nz_mask)) =
                merge_packed_outer_guards(guards)
            else {
                return false;
            };
            let mut clear_mask = u64::MAX;
            let mut set_bits = 0u64;
            for assign in assigns {
                match *assign {
                    PAssign::PackedSetConst { clear_mask: cm, set_bits: sb, .. } => {
                        clear_mask &= cm;
                        set_bits |= sb;
                    }
                    PAssign::PackedBitSetInsertConst { bit_mask, .. } => {
                        set_bits |= bit_mask;
                    }
                    _ => return false,
                }
            }
            out.push(FastPacked1Step::ConstBranch {
                label: *label,
                guard_eq_mask,
                guard_eq_val,
                guard_nz_mask,
                clear_mask,
                set_bits,
            });
            true
        }
        PAction::ExistsBranches { local_slot, domain_len, branches } => {
            for branch in branches {
                let Some(step) = compile_fast_hoisted_branch(branch, *local_slot, *domain_len)
                else {
                    return false;
                };
                out.push(step);
            }
            true
        }
        PAction::Exists { .. } => false,
    }
}

fn try_compile_fast_packed1_steps(action: &PAction) -> Option<Vec<FastPacked1Step>> {
    let mut steps = Vec::new();
    collect_fast_packed1_steps(action, &mut steps).then_some(steps)
}

fn flatten_branches(
    action: &PAction,
    out: &mut Vec<(Option<&'static str>, Vec<PBool>, Vec<PAssign>)>,
) -> bool {
    match action {
        PAction::Branch { label, guards, assigns } => {
            out.push((*label, guards.clone(), assigns.clone()));
            true
        }
        PAction::Or(items) => items.iter().all(|item| flatten_branches(item, out)),
        PAction::Exists { .. } | PAction::ExistsBranches { .. } => false,
    }
}

fn optimize_action(action: PAction) -> PAction {
    match action {
        PAction::Or(branches) => PAction::Or(branches.into_iter().map(optimize_action).collect()),
        PAction::Exists { local_slot, domain_len, body } => {
            let mut flat = Vec::new();
            if flatten_branches(&body, &mut flat) {
                let hoisted: Vec<HoistedBranch> = flat
                    .into_iter()
                    .map(|(label, guards, assigns)| {
                        let mut outer_guards = Vec::new();
                        let mut inner_guards = Vec::new();
                        let mut seen_fallible = false;
                        for guard in guards {
                            if pbool_is_fallible(&guard) {
                                seen_fallible = true;
                                inner_guards.push(guard);
                            } else if seen_fallible || pbool_uses_local(&guard, local_slot) {
                                inner_guards.push(guard);
                            } else {
                                outer_guards.push(guard);
                            }
                        }
                        HoistedBranch { label, outer_guards, inner_guards, assigns }
                    })
                    .collect();
                PAction::ExistsBranches { local_slot, domain_len, branches: hoisted }
            } else {
                PAction::Exists { local_slot, domain_len, body: Box::new(optimize_action(*body)) }
            }
        }
        other => other,
    }
}

fn infer_var_domains(model: &TlaSpecModel) -> Option<Vec<VarDomain>> {
    let var_count = model.var_names().len();
    let mut domains: Vec<Option<VarDomain>> = vec![None; var_count];
    let mut seq_bounds: Vec<Option<usize>> = vec![None; var_count];

    // Inspect invariants and constraints for domain & sequence-length declarations.
    for (_, expr) in model.invariants.iter().chain(model.constraints.iter()) {
        collect_domain_hints(model, expr, &mut domains, &mut seq_bounds);
    }

    let mut result = Vec::with_capacity(var_count);
    for (idx, dom_opt) in domains.into_iter().enumerate() {
        let mut dom = dom_opt?;
        if let VarDomain::Seq { max_len, .. } = &mut dom {
            // Require a statically known upper bound with +1 headroom for constraint-rejected states.
            let bound = seq_bounds[idx]?;
            if bound + 1 > *max_len {
                return None;
            }
            *max_len = bound + 1;
        }
        result.push(dom);
    }
    Some(result)
}

fn resolve_zero_arg_op_for_model<'a>(
    model: &'a TlaSpecModel,
    mut expr: &'a CompiledExpr,
) -> &'a CompiledExpr {
    for _ in 0..8 {
        if let CompiledExpr::OpCall { op_id, args } = expr
            && args.is_empty()
            && *op_id < model.ops.len()
        {
            expr = &model.ops[*op_id].body;
        } else {
            break;
        }
    }
    expr
}

fn infer_domain_from_membership(model: &TlaSpecModel, rhs: &CompiledExpr) -> Option<VarDomain> {
    match resolve_zero_arg_op_for_model(model, rhs) {
        CompiledExpr::FuncSet { domain, codomain } => {
            let d = eval_const_set_for_model(model, domain)?;
            let c = eval_const_set_for_model(model, codomain)?;
            if d.is_empty() || c.is_empty() {
                return None;
            }
            let bits_per_slot = bits_for_cardinality(c.len());
            if d.len() * (bits_per_slot as usize) > 64 {
                return None;
            }
            let slot_mask = (1u64 << bits_per_slot) - 1;
            Some(VarDomain::Func { domain: d, codomain: c, bits_per_slot, slot_mask })
        }
        CompiledExpr::Unary { op: UnaryOp::Subset, expr: base } => {
            let u = eval_const_set_for_model(model, base)?;
            (u.len() <= 64).then_some(VarDomain::BitSet { universe: u })
        }
        CompiledExpr::BuiltinCall { op: BuiltinOp::Seq, args } if args.len() == 1 => {
            let elems = eval_const_set_for_model(model, &args[0])?;
            if elems.is_empty() {
                return None;
            }
            let bits_per_elem = bits_for_cardinality(elems.len());
            let max_len = (64 - SEQ_LEN_BITS as usize) / (bits_per_elem as usize);
            if max_len == 0 {
                return None;
            }
            let elem_mask = (1u64 << bits_per_elem) - 1;
            Some(VarDomain::Seq { elem_values: elems, bits_per_elem, elem_mask, max_len })
        }
        CompiledExpr::BuiltinSet(BuiltinSetKind::Boolean) => {
            Some(VarDomain::Scalar { values: vec![Value::Bool(false), Value::Bool(true)] })
        }
        other => {
            let vals = eval_const_set_for_model(model, other)?;
            (!vals.is_empty()).then_some(VarDomain::Scalar { values: vals })
        }
    }
}

fn collect_domain_hints(
    model: &TlaSpecModel,
    expr: &CompiledExpr,
    domains: &mut [Option<VarDomain>],
    seq_bounds: &mut [Option<usize>],
) {
    let cur = resolve_zero_arg_op_for_model(model, expr);
    match cur {
        CompiledExpr::AndList(items) => {
            for item in items {
                collect_domain_hints(model, item, domains, seq_bounds);
            }
        }
        CompiledExpr::Binary { op: BinaryOp::And, left, right } => {
            collect_domain_hints(model, left, domains, seq_bounds);
            collect_domain_hints(model, right, domains, seq_bounds);
        }
        CompiledExpr::Binary { op: BinaryOp::In, left, right } => {
            if let CompiledExpr::Var(var) = left.as_ref()
                && domains[*var].is_none()
            {
                domains[*var] = infer_domain_from_membership(model, right);
            }
        }
        CompiledExpr::Binary { op: BinaryOp::SubsetEq, left, right } => {
            if let CompiledExpr::Var(var) = left.as_ref()
                && domains[*var].is_none()
                && let Some(u) = eval_const_set_for_model(model, right)
                && u.len() <= 64
            {
                domains[*var] = Some(VarDomain::BitSet { universe: u });
            }
        }
        CompiledExpr::Binary { op: BinaryOp::Le | BinaryOp::Lt, left, right } => {
            if let CompiledExpr::BuiltinCall { op: BuiltinOp::Len, args } = left.as_ref()
                && args.len() == 1
                && let CompiledExpr::Var(var) = &args[0]
                && let CompiledExpr::Literal(Value::Int(bound)) = right.as_ref()
                && *bound >= 0
            {
                let max_allowed = if matches!(cur, CompiledExpr::Binary { op: BinaryOp::Lt, .. }) {
                    usize::try_from((*bound - 1).max(0)).unwrap_or(0)
                } else {
                    usize::try_from(*bound).unwrap_or(0)
                };
                seq_bounds[*var] =
                    Some(seq_bounds[*var].map_or(max_allowed, |prev| prev.min(max_allowed)));
            }
        }
        _ => {}
    }
}

fn expr_has_runtime_refs(expr: &CompiledExpr, ops: &[CompiledOp], visited: &mut [bool]) -> bool {
    match expr {
        CompiledExpr::Literal(_) | CompiledExpr::BuiltinSet(_) => false,
        CompiledExpr::Var(_)
        | CompiledExpr::PrimedVar(_)
        | CompiledExpr::Local(_)
        | CompiledExpr::At
        | CompiledExpr::Unchanged(_)
        | CompiledExpr::Let { .. }
        | CompiledExpr::Case { .. } => true,
        CompiledExpr::BuiltinCall { args, .. }
        | CompiledExpr::AndList(args)
        | CompiledExpr::OrList(args)
        | CompiledExpr::Tuple(args)
        | CompiledExpr::SetEnum(args) => {
            args.iter().any(|arg| expr_has_runtime_refs(arg, ops, visited))
        }
        CompiledExpr::OpCall { op_id, args } => {
            if args.iter().any(|arg| expr_has_runtime_refs(arg, ops, visited)) {
                return true;
            }
            if *op_id >= ops.len() || visited[*op_id] {
                return true;
            }
            visited[*op_id] = true;
            let has_refs = expr_has_runtime_refs(&ops[*op_id].body, ops, visited);
            visited[*op_id] = false;
            has_refs
        }
        CompiledExpr::Unary { expr: inner, .. }
        | CompiledExpr::FieldAccess { record: inner, .. } => {
            expr_has_runtime_refs(inner, ops, visited)
        }
        CompiledExpr::Binary { left, right, .. }
        | CompiledExpr::FuncSet { domain: left, codomain: right }
        | CompiledExpr::SetFilter { domain: left, predicate: right }
        | CompiledExpr::Choose { domain: left, body: right } => {
            expr_has_runtime_refs(left, ops, visited) || expr_has_runtime_refs(right, ops, visited)
        }
        CompiledExpr::FuncApply { func, args } => {
            expr_has_runtime_refs(func, ops, visited)
                || args.iter().any(|arg| expr_has_runtime_refs(arg, ops, visited))
        }
        CompiledExpr::SetMap { body, bounds }
        | CompiledExpr::Quantifier { bounds, body, .. }
        | CompiledExpr::FuncDef { bounds, body } => {
            bounds.iter().any(|bound| expr_has_runtime_refs(&bound.domain, ops, visited))
                || expr_has_runtime_refs(body, ops, visited)
        }
        CompiledExpr::RecordLiteral(fields) | CompiledExpr::RecordSet(fields) => {
            fields.iter().any(|(_, val)| expr_has_runtime_refs(val, ops, visited))
        }
        CompiledExpr::Except { base, updates } => {
            expr_has_runtime_refs(base, ops, visited)
                || updates.iter().any(|upd| {
                    expr_has_runtime_refs(&upd.value, ops, visited)
                        || upd.path.iter().any(|seg| match seg {
                            CompiledExceptPath::Index(exprs) => {
                                exprs.iter().any(|item| expr_has_runtime_refs(item, ops, visited))
                            }
                            CompiledExceptPath::Field(_) => false,
                        })
                })
        }
        CompiledExpr::If { cond, then_branch, else_branch } => {
            expr_has_runtime_refs(cond, ops, visited)
                || expr_has_runtime_refs(then_branch, ops, visited)
                || expr_has_runtime_refs(else_branch, ops, visited)
        }
    }
}

fn eval_const_set_for_model(model: &TlaSpecModel, expr: &CompiledExpr) -> Option<Vec<Value>> {
    let mut visited = vec![false; model.ops.len()];
    if expr_has_runtime_refs(expr, &model.ops, &mut visited) {
        return None;
    }
    let mut locals = Vec::new();
    let val = model.eval_value_const(expr, &mut locals).ok()?;
    let Value::Set(elems) = val else {
        return None;
    };
    Some(elems.to_vec())
}

fn has_missing_table_entry(idx: &PIdx) -> bool {
    match idx {
        PIdx::LocalTable { table, .. } => table.contains(&u64::MAX),
        PIdx::TableLookup { index, table } => {
            table.contains(&u64::MAX) || has_missing_table_entry(index)
        }
        PIdx::FuncApply { key, .. } => has_missing_table_entry(key),
        PIdx::Const(_)
        | PIdx::Var(_)
        | PIdx::Local(_)
        | PIdx::FuncApplyLocal { .. }
        | PIdx::SeqHead { .. } => false,
    }
}

#[inline]
fn bits_for_cardinality(len: usize) -> u32 {
    if len <= 1 { 1 } else { (len - 1).bit_width().max(1) }
}

#[inline]
fn find_value_index(sorted_values: &[Value], target: &Value) -> Option<usize> {
    if sorted_values.len() <= 16 {
        sorted_values.iter().position(|val| val == target)
    } else {
        sorted_values.binary_search_by(|val| value_cmp_fast(val, target)).ok()
    }
}
