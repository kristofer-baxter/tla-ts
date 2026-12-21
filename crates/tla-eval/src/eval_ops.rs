use std::sync::{Arc, OnceLock};

use tla_core::{Symbol, Value, intern};

use crate::eval::{ControlFlow, ResolvedStep, is_truthy};
use crate::ir::{AssignOp, BinaryOp, UnaryOp, is_null, is_nullish, is_undefined, undefined_value};

#[inline]
fn size_sym() -> Symbol {
    static SYM: OnceLock<Symbol> = OnceLock::new();
    *SYM.get_or_init(|| intern("size"))
}

#[inline]
fn length_sym() -> Symbol {
    static SYM: OnceLock<Symbol> = OnceLock::new();
    *SYM.get_or_init(|| intern("length"))
}

pub(crate) fn update_nested(
    current: &Value,
    steps: &[ResolvedStep],
    value: Value,
) -> Result<Value, ControlFlow> {
    if steps.is_empty() {
        return Ok(value);
    }
    match &steps[0] {
        ResolvedStep::Property(sym) => {
            let child = eval_member(current, *sym);
            let updated_child = update_nested(&child, &steps[1..], value)?;
            current.record_set(*sym, updated_child).ok_or_else(|| {
                ControlFlow::Unsupported("cannot assign property on non-object".to_owned())
            })
        }
        ResolvedStep::Index(idx_val) => match current {
            Value::Tuple(elems) => {
                let Ok(idx) = usize::try_from(value_to_int(idx_val)?) else {
                    return Err(ControlFlow::Unsupported(
                        "negative array index assignment".to_owned(),
                    ));
                };
                let child = elems.get(idx).cloned().unwrap_or_else(undefined_value);
                let updated_child = update_nested(&child, &steps[1..], value)?;
                let mut next = elems.to_vec();
                if idx >= next.len() {
                    next.resize(idx + 1, undefined_value());
                }
                next[idx] = updated_child;
                Ok(Value::Tuple(Arc::from(next)))
            }
            Value::Record(_) => {
                let key = intern(&value_to_js_string(idx_val));
                let child = eval_member(current, key);
                let updated_child = update_nested(&child, &steps[1..], value)?;
                current
                    .record_set(key, updated_child)
                    .ok_or_else(|| ControlFlow::Unsupported("record update failed".to_owned()))
            }
            _ => {
                Err(ControlFlow::Unsupported("cannot index-assign on non-array/object".to_owned()))
            }
        },
    }
}

#[inline]
pub(crate) fn eval_member(obj: &Value, property: Symbol) -> Value {
    match obj {
        Value::Record(_) => obj.record_get(property).cloned().unwrap_or_else(undefined_value),
        Value::Map(entries) if property == size_sym() => {
            Value::Int(i64::try_from(entries.len()).unwrap_or(i64::MAX))
        }
        Value::OrderedSet(elems) | Value::Set(elems) if property == size_sym() => {
            Value::Int(i64::try_from(elems.len()).unwrap_or(i64::MAX))
        }
        Value::Tuple(elems) if property == length_sym() => {
            Value::Int(i64::try_from(elems.len()).unwrap_or(i64::MAX))
        }
        Value::Str(sym) if property == length_sym() => {
            let len = sym.as_str().encode_utf16().count();
            Value::Int(i64::try_from(len).unwrap_or(i64::MAX))
        }
        _ => undefined_value(),
    }
}

pub(crate) fn eval_index(obj: &Value, index: &Value) -> Value {
    match obj {
        Value::Tuple(elems) => {
            if let Value::Int(num) = index
                && *num >= 0
                && let Ok(idx) = usize::try_from(*num)
            {
                return elems.get(idx).cloned().unwrap_or_else(undefined_value);
            }
            undefined_value()
        }
        Value::Record(_) => {
            let key = intern(&value_to_js_string(index));
            obj.record_get(key).cloned().unwrap_or_else(undefined_value)
        }
        Value::Str(sym) => {
            if let Value::Int(num) = index
                && *num >= 0
                && let Ok(idx) = usize::try_from(*num)
            {
                return sym.with_str(|text| {
                    text.chars()
                        .nth(idx)
                        .map_or_else(undefined_value, |ch| Value::str(&ch.to_string()))
                });
            }
            undefined_value()
        }
        _ => undefined_value(),
    }
}

fn to_int32(val: i64) -> i32 {
    let bytes = val.to_le_bytes();
    i32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]])
}

pub(crate) fn eval_unary(op: UnaryOp, val: &Value) -> Result<Value, ControlFlow> {
    match op {
        UnaryOp::Not => Ok(Value::Bool(!is_truthy(val))),
        UnaryOp::Neg => Ok(Value::Int(value_to_int(val)?.wrapping_neg())),
        UnaryOp::Plus => Ok(Value::Int(value_to_int(val)?)),
        UnaryOp::BitNot => Ok(Value::Int(i64::from(!to_int32(value_to_int(val)?)))),
        UnaryOp::TypeOf => {
            let kind = match val {
                Value::Bool(_) => "boolean",
                Value::Int(_) => "number",
                Value::Str(_) => "string",
                Value::ModelValue(_) if is_undefined(val) => "undefined",
                Value::ModelValue(_) if is_null(val) => "object",
                _ => "object",
            };
            Ok(Value::str(kind))
        }
    }
}

pub(crate) fn eval_binary(op: BinaryOp, lhs: &Value, rhs: &Value) -> Result<Value, ControlFlow> {
    match op {
        BinaryOp::Eq => Ok(Value::Bool(values_strict_eq(lhs, rhs))),
        BinaryOp::Neq => Ok(Value::Bool(!values_strict_eq(lhs, rhs))),
        BinaryOp::LooseEq => Ok(Value::Bool(values_loose_eq(lhs, rhs)?)),
        BinaryOp::LooseNeq => Ok(Value::Bool(!values_loose_eq(lhs, rhs)?)),
        BinaryOp::Add => {
            if matches!(lhs, Value::Str(_)) || matches!(rhs, Value::Str(_)) {
                let mut combined = value_to_js_string(lhs);
                combined.push_str(&value_to_js_string(rhs));
                Ok(Value::str(&combined))
            } else {
                Ok(Value::Int(value_to_int(lhs)?.wrapping_add(value_to_int(rhs)?)))
            }
        }
        BinaryOp::Sub => Ok(Value::Int(value_to_int(lhs)?.wrapping_sub(value_to_int(rhs)?))),
        BinaryOp::Mul => Ok(Value::Int(value_to_int(lhs)?.wrapping_mul(value_to_int(rhs)?))),
        BinaryOp::Div => {
            let numer = value_to_int(lhs)?;
            let denom = value_to_int(rhs)?;
            if denom == 0 {
                return Err(ControlFlow::Unsupported("division by zero".to_owned()));
            }
            if numer == i64::MIN && denom == -1 {
                return Err(ControlFlow::Unsupported("integer division overflow".to_owned()));
            }
            if numer % denom != 0 {
                return Err(ControlFlow::Unsupported(format!(
                    "unsupported non-integer division: {numer} / {denom}"
                )));
            }
            Ok(Value::Int(numer / denom))
        }
        BinaryOp::Mod => {
            let denom = value_to_int(rhs)?;
            if denom == 0 {
                return Err(ControlFlow::Unsupported("modulo by zero".to_owned()));
            }
            Ok(Value::Int(value_to_int(lhs)?.wrapping_rem(denom)))
        }
        BinaryOp::Lt => Ok(Value::Bool(compare_values(lhs, rhs)?.is_lt())),
        BinaryOp::Lte => Ok(Value::Bool(compare_values(lhs, rhs)?.is_le())),
        BinaryOp::Gt => Ok(Value::Bool(compare_values(lhs, rhs)?.is_gt())),
        BinaryOp::Gte => Ok(Value::Bool(compare_values(lhs, rhs)?.is_ge())),
        BinaryOp::BitAnd => {
            Ok(Value::Int(i64::from(to_int32(value_to_int(lhs)?) & to_int32(value_to_int(rhs)?))))
        }
        BinaryOp::BitOr => {
            Ok(Value::Int(i64::from(to_int32(value_to_int(lhs)?) | to_int32(value_to_int(rhs)?))))
        }
        BinaryOp::BitXor => {
            Ok(Value::Int(i64::from(to_int32(value_to_int(lhs)?) ^ to_int32(value_to_int(rhs)?))))
        }
        BinaryOp::Shl => {
            let shift = u32::try_from(value_to_int(rhs)? & 31).unwrap_or(0);
            Ok(Value::Int(i64::from(to_int32(value_to_int(lhs)?).wrapping_shl(shift))))
        }
        BinaryOp::Shr => {
            let shift = u32::try_from(value_to_int(rhs)? & 31).unwrap_or(0);
            Ok(Value::Int(i64::from(to_int32(value_to_int(lhs)?).wrapping_shr(shift))))
        }
    }
}

pub(crate) fn apply_compound_assign(
    op: AssignOp,
    current: &Value,
    rhs: &Value,
) -> Result<Value, ControlFlow> {
    let bin_op = match op {
        AssignOp::Assign => return Ok(rhs.clone()),
        AssignOp::AddAssign => BinaryOp::Add,
        AssignOp::SubAssign => BinaryOp::Sub,
        AssignOp::MulAssign => BinaryOp::Mul,
        AssignOp::DivAssign => BinaryOp::Div,
        AssignOp::ModAssign => BinaryOp::Mod,
    };
    eval_binary(bin_op, current, rhs)
}

pub(crate) fn eval_math_method(method: Symbol, args: &[Value]) -> Result<Value, ControlFlow> {
    let name = method.as_str();
    match name {
        "min" => {
            let mut acc = i64::MAX;
            for arg in args {
                acc = acc.min(value_to_int(arg)?);
            }
            Ok(Value::Int(acc))
        }
        "max" => {
            let mut acc = i64::MIN;
            for arg in args {
                acc = acc.max(value_to_int(arg)?);
            }
            Ok(Value::Int(acc))
        }
        "abs" => {
            let num = args.first().map_or(Ok(0), value_to_int)?;
            Ok(Value::Int(num.wrapping_abs()))
        }
        "floor" | "ceil" | "trunc" | "round" => {
            let num = args.first().map_or(Ok(0), value_to_int)?;
            Ok(Value::Int(num))
        }
        _ => Err(ControlFlow::Unsupported(format!("unsupported Math.{name}"))),
    }
}

fn compare_values(lhs: &Value, rhs: &Value) -> Result<std::cmp::Ordering, ControlFlow> {
    match (lhs, rhs) {
        (Value::Int(a), Value::Int(b)) => Ok(a.cmp(b)),
        (Value::Str(a), Value::Str(b)) => Ok(a.cmp(b)),
        _ => Ok(value_to_int(lhs)?.cmp(&value_to_int(rhs)?)),
    }
}

pub(crate) fn eval_rounded_div(
    method: &str,
    lhs: &Value,
    rhs: &Value,
) -> Result<Value, ControlFlow> {
    let numer = value_to_int(lhs)?;
    let denom = value_to_int(rhs)?;
    if denom == 0 {
        return Err(ControlFlow::Unsupported("division by zero".to_owned()));
    }
    if numer == i64::MIN && denom == -1 {
        return Err(ControlFlow::Unsupported("integer division overflow".to_owned()));
    }
    let q = numer / denom;
    let r = numer % denom;
    let result = match method {
        "floor" => {
            if r != 0 && (r < 0) != (denom < 0) {
                q - 1
            } else {
                q
            }
        }
        "ceil" => {
            if r != 0 && (r < 0) == (denom < 0) {
                q + 1
            } else {
                q
            }
        }
        _ => q,
    };
    Ok(Value::Int(result))
}

#[inline]
pub(crate) fn values_strict_eq(lhs: &Value, rhs: &Value) -> bool {
    lhs == rhs
}

fn values_loose_eq(lhs: &Value, rhs: &Value) -> Result<bool, ControlFlow> {
    if (is_null(lhs) && is_undefined(rhs)) || (is_undefined(lhs) && is_null(rhs)) {
        return Ok(true);
    }
    if is_nullish(lhs) || is_nullish(rhs) {
        return Ok(values_strict_eq(lhs, rhs));
    }
    match (lhs, rhs) {
        (Value::Int(a), Value::Int(b)) => Ok(a == b),
        (Value::Bool(a), Value::Bool(b)) => Ok(a == b),
        (Value::Str(a), Value::Str(b)) => Ok(a == b),
        (Value::Bool(b), other) => values_loose_eq(&Value::Int(i64::from(*b)), other),
        (other, Value::Bool(b)) => values_loose_eq(other, &Value::Int(i64::from(*b))),
        (Value::Int(num), Value::Str(sym)) | (Value::Str(sym), Value::Int(num)) => {
            Ok(str_eq_int(*sym, *num))
        }
        (Value::Record(_), Value::Record(_))
        | (Value::Tuple(_), Value::Tuple(_))
        | (Value::Map(_), Value::Map(_))
        | (Value::OrderedSet(_), Value::OrderedSet(_))
        | (Value::Set(_), Value::Set(_))
        | (Value::ModelValue(_), Value::ModelValue(_)) => Ok(values_strict_eq(lhs, rhs)),
        _ => Err(ControlFlow::Unsupported("unsupported loose equality coercion".to_owned())),
    }
}

fn str_eq_int(sym: Symbol, num: i64) -> bool {
    sym.with_str(|text| {
        let trimmed = text.trim();
        if trimmed.is_empty() {
            return num == 0;
        }
        if let Ok(parsed) = trimmed.parse::<i64>() {
            return parsed == num;
        }
        if let Ok(parsed) = trimmed.parse::<f64>()
            && parsed.is_finite()
            && parsed.fract() == 0.0
            && (-9_007_199_254_740_991.0..=9_007_199_254_740_991.0).contains(&parsed)
        {
            #[expect(
                clippy::cast_possible_truncation,
                reason = "value is range-checked or bit-masked before narrowing cast"
            )]
            return (parsed as i64) == num;
        }
        false
    })
}

pub(crate) fn value_to_int(value: &Value) -> Result<i64, ControlFlow> {
    match value {
        Value::Int(num) => Ok(*num),
        Value::Bool(flag) => Ok(i64::from(*flag)),
        _ => Err(ControlFlow::Unsupported(format!("expected integer value, got {value}"))),
    }
}

pub(crate) fn value_to_js_string(value: &Value) -> String {
    match value {
        Value::Str(sym) | Value::ModelValue(sym) => sym.with_str(ToOwned::to_owned),
        Value::Int(num) => num.to_string(),
        Value::Bool(true) => "true".to_owned(),
        Value::Bool(false) => "false".to_owned(),
        other => other.to_string(),
    }
}

pub(crate) fn extract_iterable(value: &Value) -> Result<Vec<Value>, ControlFlow> {
    match value {
        Value::Tuple(elems) | Value::Set(elems) | Value::OrderedSet(elems) => Ok(elems.to_vec()),
        Value::Map(entries) => Ok(entries
            .iter()
            .map(|(k, v)| Value::Tuple(Arc::from([k.clone(), v.clone()])))
            .collect()),
        Value::Str(sym) => {
            Ok(sym.with_str(|text| text.chars().map(|ch| Value::str(&ch.to_string())).collect()))
        }
        _ => Err(ControlFlow::Throw(Value::str("TypeError: value is not iterable"))),
    }
}
