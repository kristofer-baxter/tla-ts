use std::sync::Arc;

use tla_core::{Symbol, Value};
use tla_fp64::Fp64Table;

use crate::error::TlaSyntaxError;
use crate::eval::CompiledOp;

pub(crate) fn resolve_op<'a>(
    module_ops: &'a [CompiledOp],
    let_ops: &'a [CompiledOp],
    op_id: usize,
) -> &'a CompiledOp {
    if op_id < module_ops.len() { &module_ops[op_id] } else { &let_ops[op_id - module_ops.len()] }
}

#[inline]
const fn value_tag(value: &Value) -> u8 {
    match value {
        Value::Bool(_) => 1,
        Value::Int(_) => 2,
        Value::Str(_) => 3,
        Value::ModelValue(_) => 4,
        Value::Tuple(_) => 5,
        Value::Set(_) => 6,
        Value::Record(_) => 7,
        Value::Map(_) => 8,
        Value::OrderedSet(_) => 9,
    }
}

/// Lock-free total canonical order on `Value` using `Symbol::id()` instead of locking the interner.
pub(crate) fn value_cmp_fast(left: &Value, right: &Value) -> std::cmp::Ordering {
    let tag_ord = value_tag(left).cmp(&value_tag(right));
    if tag_ord != std::cmp::Ordering::Equal {
        return tag_ord;
    }
    match (left, right) {
        (Value::Bool(a), Value::Bool(b)) => a.cmp(b),
        (Value::Int(a), Value::Int(b)) => a.cmp(b),
        (Value::Str(a), Value::Str(b)) | (Value::ModelValue(a), Value::ModelValue(b)) => {
            a.id().cmp(&b.id())
        }
        (Value::Tuple(a), Value::Tuple(b))
        | (Value::Set(a), Value::Set(b))
        | (Value::OrderedSet(a), Value::OrderedSet(b)) => {
            let len_ord = a.len().cmp(&b.len());
            if len_ord != std::cmp::Ordering::Equal {
                return len_ord;
            }
            for (x, y) in a.iter().zip(b.iter()) {
                let ord = value_cmp_fast(x, y);
                if ord != std::cmp::Ordering::Equal {
                    return ord;
                }
            }
            std::cmp::Ordering::Equal
        }
        (Value::Record(a), Value::Record(b)) => {
            let len_ord = a.len().cmp(&b.len());
            if len_ord != std::cmp::Ordering::Equal {
                return len_ord;
            }
            for ((ak, av), (bk, bv)) in a.iter().zip(b.iter()) {
                let key_ord = ak.id().cmp(&bk.id());
                if key_ord != std::cmp::Ordering::Equal {
                    return key_ord;
                }
                let val_ord = value_cmp_fast(av, bv);
                if val_ord != std::cmp::Ordering::Equal {
                    return val_ord;
                }
            }
            std::cmp::Ordering::Equal
        }
        (Value::Map(a), Value::Map(b)) => {
            let len_ord = a.len().cmp(&b.len());
            if len_ord != std::cmp::Ordering::Equal {
                return len_ord;
            }
            for ((ak, av), (bk, bv)) in a.iter().zip(b.iter()) {
                let key_ord = value_cmp_fast(ak, bk);
                if key_ord != std::cmp::Ordering::Equal {
                    return key_ord;
                }
                let val_ord = value_cmp_fast(av, bv);
                if val_ord != std::cmp::Ordering::Equal {
                    return val_ord;
                }
            }
            std::cmp::Ordering::Equal
        }
        _ => std::cmp::Ordering::Equal,
    }
}

#[inline]
pub(crate) const fn mix_var_fp(mut value: u64) -> u64 {
    value = (value ^ (value >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    value ^ (value >> 31)
}

#[inline]
pub(crate) fn undo_assigned(next: &mut [Option<Value>], mut mask: u64, overflow: &[usize]) {
    while mask != 0 {
        let idx = mask.trailing_zeros() as usize;
        next[idx] = None;
        mask &= mask - 1;
    }
    for &idx in overflow {
        next[idx] = None;
    }
}

#[inline]
pub(crate) fn value_same_fast(left: &Value, right: &Value) -> bool {
    match (left, right) {
        (Value::Bool(a), Value::Bool(b)) => a == b,
        (Value::Int(a), Value::Int(b)) => a == b,
        (Value::Str(a), Value::Str(b)) | (Value::ModelValue(a), Value::ModelValue(b)) => a == b,
        (Value::Tuple(a), Value::Tuple(b))
        | (Value::Set(a), Value::Set(b))
        | (Value::OrderedSet(a), Value::OrderedSet(b)) => Arc::ptr_eq(a, b),
        (Value::Record(a), Value::Record(b)) => Arc::ptr_eq(a, b),
        (Value::Map(a), Value::Map(b)) => Arc::ptr_eq(a, b),
        _ => false,
    }
}

#[inline]
pub(crate) fn set_insert_one(set: &Arc<[Value]>, elem: Value) -> Value {
    let Err(pos) = set.binary_search_by(|item| value_cmp_fast(item, &elem)) else {
        return Value::Set(Arc::clone(set));
    };
    let mut elem_opt = Some(elem);
    let new_elems: Arc<[Value]> = (0..=set.len())
        .map(|idx| match idx.cmp(&pos) {
            std::cmp::Ordering::Less => set[idx].clone(),
            std::cmp::Ordering::Equal => elem_opt.take().expect("pos visited once"),
            std::cmp::Ordering::Greater => set[idx - 1].clone(),
        })
        .collect();
    Value::Set(new_elems)
}

/// Lock-free TLC FP64 structural fingerprint hashing packed tags + `Symbol::id()` directly.
#[inline]
pub(crate) fn fast_fingerprint_value(value: &Value, table: &Fp64Table, mut fp: u64) -> u64 {
    match value {
        Value::Bool(flag) => table.extend_byte(fp, (1u8 << 1) | u8::from(*flag)),
        Value::Int(num) => {
            fp = table.extend_byte(fp, 2);
            table.extend_long(fp, *num)
        }
        Value::Str(sym) => {
            let id = sym.id();
            if id < (1 << 24) {
                table.extend_int(fp, ((3u32 << 24) | id).cast_signed())
            } else {
                fp = table.extend_byte(fp, 3);
                table.extend_int(fp, id.cast_signed())
            }
        }
        Value::ModelValue(sym) => {
            let id = sym.id();
            if id < (1 << 24) {
                table.extend_int(fp, ((4u32 << 24) | id).cast_signed())
            } else {
                fp = table.extend_byte(fp, 4);
                table.extend_int(fp, id.cast_signed())
            }
        }
        Value::Tuple(elems) | Value::Set(elems) | Value::OrderedSet(elems) => {
            let tag = value_tag(value);
            let len = elems.len();
            if len < (1 << 24) {
                let header = (u32::from(tag) << 24) | u32::try_from(len).unwrap_or(0);
                fp = table.extend_int(fp, header.cast_signed());
            } else {
                fp = table.extend_byte(fp, tag);
                fp = table.extend_long(fp, (len as u64).cast_signed());
            }
            for elem in elems.iter() {
                fp = fast_fingerprint_value(elem, table, fp);
            }
            fp
        }
        Value::Record(fields) => {
            let len = fields.len();
            if len < (1 << 24) {
                let header = (7u32 << 24) | u32::try_from(len).unwrap_or(0);
                fp = table.extend_int(fp, header.cast_signed());
            } else {
                fp = table.extend_byte(fp, 7);
                fp = table.extend_long(fp, (len as u64).cast_signed());
            }
            for (key, val) in fields.iter() {
                fp = table.extend_int(fp, key.id().cast_signed());
                fp = fast_fingerprint_value(val, table, fp);
            }
            fp
        }
        Value::Map(entries) => {
            let len = entries.len();
            if len < (1 << 24) {
                let header = (8u32 << 24) | u32::try_from(len).unwrap_or(0);
                fp = table.extend_int(fp, header.cast_signed());
            } else {
                fp = table.extend_byte(fp, 8);
                fp = table.extend_long(fp, (len as u64).cast_signed());
            }
            for (key, val) in entries.iter() {
                fp = fast_fingerprint_value(key, table, fp);
                fp = fast_fingerprint_value(val, table, fp);
            }
            fp
        }
    }
}

pub(crate) fn make_set(mut elements: Vec<Value>) -> Value {
    elements.sort_by(value_cmp_fast);
    elements.dedup();
    Value::Set(Arc::from(elements))
}

pub(crate) fn normalize_value(value: Value) -> Value {
    match value {
        Value::Set(elems) => make_set(elems.iter().cloned().map(normalize_value).collect()),
        Value::Tuple(elems) => {
            Value::tuple(elems.iter().cloned().map(normalize_value).collect::<Vec<_>>())
        }
        Value::Record(fields) => {
            if fields.is_empty() {
                return Value::Tuple(Arc::from([]));
            }
            let mut out: Vec<(Symbol, Value)> =
                fields.iter().map(|(k, v)| (*k, normalize_value(v.clone()))).collect();
            out.sort_by_key(|(k, _)| k.id());
            Value::Record(Arc::from(out))
        }
        Value::Map(entries) => {
            let out: Vec<(Value, Value)> = entries
                .iter()
                .map(|(k, v)| (normalize_value(k.clone()), normalize_value(v.clone())))
                .collect();
            make_function(out)
        }
        other => other,
    }
}

#[inline]
pub(crate) fn set_contains(elems: &[Value], target: &Value) -> bool {
    if elems.len() <= 16 {
        elems.iter().any(|elem| elem == target)
    } else {
        elems.binary_search_by(|elem| value_cmp_fast(elem, target)).is_ok()
    }
}

#[inline]
pub(crate) fn map_find_index(entries: &[(Value, Value)], key: &Value) -> Option<usize> {
    if entries.len() <= 16 {
        entries.iter().position(|(k, _)| k == key)
    } else {
        entries.binary_search_by(|(k, _)| value_cmp_fast(k, key)).ok()
    }
}

pub(crate) fn make_function(mut entries: Vec<(Value, Value)>) -> Value {
    if entries.is_empty() {
        return Value::Tuple(Arc::from([]));
    }
    entries.sort_by(|left, right| value_cmp_fast(&left.0, &right.0));
    let is_seq = entries.iter().enumerate().all(|(idx, (key, _))| {
        i64::try_from(idx + 1).is_ok_and(|expected| *key == Value::Int(expected))
    });
    if is_seq {
        let elems: Vec<Value> = entries.into_iter().map(|(_, val)| val).collect();
        return Value::Tuple(Arc::from(elems));
    }
    if entries.iter().all(|(key, _)| matches!(key, Value::Str(_))) {
        let fields: Vec<(Symbol, Value)> = entries
            .into_iter()
            .filter_map(|(key, val)| match key {
                Value::Str(sym) => Some((sym, val)),
                _ => None,
            })
            .collect();
        return Value::Record(Arc::from(fields));
    }
    Value::Map(Arc::from(entries))
}

pub(crate) fn apply_function_ref<'a>(
    target: &'a Value,
    key: &Value,
) -> Result<&'a Value, TlaSyntaxError> {
    match target {
        Value::Map(entries) => map_find_index(entries, key)
            .map(|pos| &entries[pos].1)
            .ok_or_else(|| TlaSyntaxError::eval(format!("key {key} not in function domain"))),
        Value::Tuple(elems) => {
            let Value::Int(idx) = *key else {
                return Err(TlaSyntaxError::eval(format!(
                    "tuple index must be integer, got {key}"
                )));
            };
            if idx < 1 {
                return Err(TlaSyntaxError::eval(format!("tuple index {idx} out of bounds")));
            }
            let pos = usize::try_from(idx - 1).unwrap_or(usize::MAX);
            elems.get(pos).ok_or_else(|| {
                TlaSyntaxError::eval(format!(
                    "tuple index {idx} out of bounds for length {}",
                    elems.len()
                ))
            })
        }
        Value::Record(fields) => {
            let Value::Str(sym) = *key else {
                return Err(TlaSyntaxError::eval(format!("record key must be string, got {key}")));
            };
            fields
                .iter()
                .find(|(k, _)| *k == sym)
                .map(|(_, val)| val)
                .ok_or_else(|| TlaSyntaxError::eval(format!("missing record field '{sym}'")))
        }
        other => Err(TlaSyntaxError::eval(format!("cannot apply non-function {other} to {key}"))),
    }
}

pub(crate) fn apply_function(target: &Value, key: &Value) -> Result<Value, TlaSyntaxError> {
    apply_function_ref(target, key).cloned()
}

#[inline]
pub(crate) fn set_contains_record_fields_opt(
    elems: &[Value],
    target_fields: &[Option<(Symbol, Value)>],
) -> bool {
    if elems.len() <= 16 {
        elems.iter().any(|elem| {
            let Value::Record(fields) = elem else {
                return false;
            };
            if fields.len() != target_fields.len() {
                return false;
            }
            fields
                .iter()
                .zip(target_fields.iter())
                .all(|((ak, av), slot)| slot.as_ref().is_some_and(|(bk, bv)| ak == bk && av == bv))
        })
    } else {
        elems
            .binary_search_by(|elem| match value_tag(elem).cmp(&7) {
                std::cmp::Ordering::Equal => {
                    let Value::Record(fields) = elem else {
                        return std::cmp::Ordering::Equal;
                    };
                    let len_ord = fields.len().cmp(&target_fields.len());
                    if len_ord != std::cmp::Ordering::Equal {
                        return len_ord;
                    }
                    for ((ak, av), slot) in fields.iter().zip(target_fields.iter()) {
                        let Some((bk, bv)) = slot.as_ref() else {
                            return std::cmp::Ordering::Greater;
                        };
                        let k_ord = ak.id().cmp(&bk.id());
                        if k_ord != std::cmp::Ordering::Equal {
                            return k_ord;
                        }
                        let v_ord = value_cmp_fast(av, bv);
                        if v_ord != std::cmp::Ordering::Equal {
                            return v_ord;
                        }
                    }
                    std::cmp::Ordering::Equal
                }
                other => other,
            })
            .is_ok()
    }
}

pub(crate) fn tla_values_equal(left: &Value, right: &Value) -> bool {
    if left == right {
        return true;
    }
    // In TLA+, records and tuples are functions over string / 1..n domains.
    match (left, right) {
        (Value::Map(entries), Value::Record(fields))
        | (Value::Record(fields), Value::Map(entries)) => {
            entries.len() == fields.len()
                && entries
                    .iter()
                    .zip(fields.iter())
                    .all(|((mk, mv), (rk, rv))| *mk == Value::Str(*rk) && tla_values_equal(mv, rv))
        }
        (Value::Map(entries), Value::Tuple(items)) | (Value::Tuple(items), Value::Map(entries)) => {
            entries.len() == items.len()
                && entries.iter().enumerate().all(|(idx, (mk, mv))| {
                    *mk == Value::Int(i64::try_from(idx + 1).unwrap_or(i64::MAX))
                        && tla_values_equal(mv, &items[idx])
                })
        }
        _ => false,
    }
}

pub(crate) fn set_union(left: &[Value], right: &[Value]) -> Value {
    let mut out = Vec::with_capacity(left.len() + right.len());
    let (mut li, mut ri) = (0usize, 0usize);
    while li < left.len() && ri < right.len() {
        match value_cmp_fast(&left[li], &right[ri]) {
            std::cmp::Ordering::Less => {
                out.push(left[li].clone());
                li += 1;
            }
            std::cmp::Ordering::Greater => {
                out.push(right[ri].clone());
                ri += 1;
            }
            std::cmp::Ordering::Equal => {
                out.push(left[li].clone());
                li += 1;
                ri += 1;
            }
        }
    }
    out.extend(left[li..].iter().cloned());
    out.extend(right[ri..].iter().cloned());
    Value::Set(Arc::from(out))
}

pub(crate) fn set_intersection(left: &[Value], right: &[Value]) -> Value {
    let mut out = Vec::new();
    let (mut li, mut ri) = (0usize, 0usize);
    while li < left.len() && ri < right.len() {
        match value_cmp_fast(&left[li], &right[ri]) {
            std::cmp::Ordering::Less => li += 1,
            std::cmp::Ordering::Greater => ri += 1,
            std::cmp::Ordering::Equal => {
                out.push(left[li].clone());
                li += 1;
                ri += 1;
            }
        }
    }
    Value::Set(Arc::from(out))
}

pub(crate) fn set_difference(left: &[Value], right: &[Value]) -> Value {
    let mut out = Vec::with_capacity(left.len());
    let (mut li, mut ri) = (0usize, 0usize);
    while li < left.len() && ri < right.len() {
        match value_cmp_fast(&left[li], &right[ri]) {
            std::cmp::Ordering::Less => {
                out.push(left[li].clone());
                li += 1;
            }
            std::cmp::Ordering::Greater => ri += 1,
            std::cmp::Ordering::Equal => {
                li += 1;
                ri += 1;
            }
        }
    }
    out.extend(left[li..].iter().cloned());
    Value::Set(Arc::from(out))
}

pub(crate) fn build_func_set(dom: &[Value], cod: &[Value], out: &mut Vec<Value>) {
    if dom.is_empty() {
        out.push(Value::Tuple(Arc::from([])));
        return;
    }
    let is_seq = dom.iter().enumerate().all(|(idx, key)| {
        i64::try_from(idx + 1).is_ok_and(|expected| *key == Value::Int(expected))
    });
    if is_seq {
        let mut cur = Vec::with_capacity(dom.len());
        build_tuple_func_set(dom.len(), cod, &mut cur, out);
        return;
    }
    if dom.iter().all(|key| matches!(key, Value::Str(_))) {
        let keys: Vec<Symbol> = dom
            .iter()
            .filter_map(|key| match key {
                Value::Str(sym) => Some(*sym),
                _ => None,
            })
            .collect();
        let mut cur = Vec::with_capacity(keys.len());
        build_record_func_set(&keys, cod, 0, &mut cur, out);
        return;
    }
    let mut cur = Vec::with_capacity(dom.len());
    build_map_func_set(dom, cod, 0, &mut cur, out);
}

fn build_tuple_func_set(len: usize, cod: &[Value], cur: &mut Vec<Value>, out: &mut Vec<Value>) {
    if cur.len() == len {
        out.push(Value::Tuple(Arc::from(cur.as_slice())));
        return;
    }
    for val in cod {
        cur.push(val.clone());
        build_tuple_func_set(len, cod, cur, out);
        cur.pop();
    }
}

fn build_record_func_set(
    keys: &[Symbol],
    cod: &[Value],
    idx: usize,
    cur: &mut Vec<(Symbol, Value)>,
    out: &mut Vec<Value>,
) {
    if idx == keys.len() {
        out.push(Value::Record(Arc::from(cur.as_slice())));
        return;
    }
    for val in cod {
        cur.push((keys[idx], val.clone()));
        build_record_func_set(keys, cod, idx + 1, cur, out);
        cur.pop();
    }
}

fn build_map_func_set(
    dom: &[Value],
    cod: &[Value],
    idx: usize,
    cur: &mut Vec<(Value, Value)>,
    out: &mut Vec<Value>,
) {
    if idx == dom.len() {
        out.push(Value::Map(Arc::from(cur.as_slice())));
        return;
    }
    for val in cod {
        cur.push((dom[idx].clone(), val.clone()));
        build_map_func_set(dom, cod, idx + 1, cur, out);
        cur.pop();
    }
}

pub(crate) fn build_record_set(
    fields: &[(Symbol, Arc<[Value]>)],
    idx: usize,
    cur: &mut Vec<(Symbol, Value)>,
    out: &mut Vec<Value>,
) {
    if idx == fields.len() {
        out.push(Value::Record(Arc::from(cur.clone())));
        return;
    }
    let (name, ref elems) = fields[idx];
    for val in elems.iter() {
        cur.push((name, val.clone()));
        build_record_set(fields, idx + 1, cur, out);
        cur.pop();
    }
}

// ---------------------------------------------------------------------------
// AST -> CompiledExpr compiler
// ---------------------------------------------------------------------------
