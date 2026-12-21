use std::fmt;
use std::hash::{Hash, Hasher};

use tla_core::{Fingerprint64, Symbol};

/// Identifier of an object allocated on `HeapState`.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct ObjId(pub u32);

impl ObjId {
    #[inline]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Identifier of a lexical `Environment` allocated on `HeapState`.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct EnvId(pub u32);

impl EnvId {
    #[inline]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Identifier of a lowered function definition in `HeapModule`.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct FnId(pub u32);

impl FnId {
    #[inline]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Canonical IEEE 754 quiet NaN bit pattern so all NaN values compare and hash identically.
const CANONICAL_NAN_BITS: u64 = 0x7ff8_0000_0000_0000;

#[inline]
pub fn canonical_f64_bits(value: f64) -> u64 {
    if value.is_nan() { CANONICAL_NAN_BITS } else { value.to_bits() }
}

/// Reference-semantics JavaScript runtime value.
///
/// Structural equality (`PartialEq`/`Eq`) uses exact IEEE 754 bit patterns for `Num`,
/// distinguishing `-0.0` from `+0.0` and treating all `NaN`s as equal.
#[derive(Copy, Clone, Debug)]
pub enum JsVal {
    Undefined,
    Null,
    Bool(bool),
    Num(f64),
    Str(Symbol),
    Obj(ObjId),
    Random(u32),
}

impl PartialEq for JsVal {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Undefined, Self::Undefined) | (Self::Null, Self::Null) => true,
            (Self::Bool(lhs), Self::Bool(rhs)) => lhs == rhs,
            (Self::Num(lhs), Self::Num(rhs)) => {
                canonical_f64_bits(*lhs) == canonical_f64_bits(*rhs)
            }
            (Self::Str(lhs), Self::Str(rhs)) => lhs == rhs,
            (Self::Obj(lhs), Self::Obj(rhs)) => lhs == rhs,
            (Self::Random(lhs), Self::Random(rhs)) => lhs == rhs,
            _ => false,
        }
    }
}

impl Eq for JsVal {}

impl Hash for JsVal {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        std::mem::discriminant(self).hash(state);
        match self {
            Self::Undefined | Self::Null => {}
            Self::Bool(value) => value.hash(state),
            Self::Num(value) => canonical_f64_bits(*value).hash(state),
            Self::Str(sym) => sym.hash(state),
            Self::Obj(id) => id.hash(state),
            Self::Random(id) => id.hash(state),
        }
    }
}

impl JsVal {
    /// JavaScript `ToBoolean` coercion.
    #[inline]
    pub fn is_truthy(self) -> bool {
        match self {
            Self::Undefined | Self::Null => false,
            Self::Bool(value) => value,
            Self::Num(value) => value != 0.0 && !value.is_nan(),
            Self::Str(sym) => sym.with_str(|text| !text.is_empty()),
            Self::Obj(_) | Self::Random(_) => true,
        }
    }

    /// JavaScript `===` (Strict Equality Comparison).
    #[inline]
    pub fn strict_eq(self, other: Self) -> bool {
        match (self, other) {
            (Self::Undefined, Self::Undefined) | (Self::Null, Self::Null) => true,
            (Self::Bool(lhs), Self::Bool(rhs)) => lhs == rhs,
            (Self::Num(lhs), Self::Num(rhs)) => lhs == rhs,
            (Self::Str(lhs), Self::Str(rhs)) => lhs == rhs,
            (Self::Obj(lhs), Self::Obj(rhs)) => lhs == rhs,
            (Self::Random(lhs), Self::Random(rhs)) => lhs == rhs,
            _ => false,
        }
    }

    /// JavaScript `SameValueZero` (used by `Map`, `Set`, `Array.prototype.includes`).
    #[inline]
    #[expect(
        clippy::float_cmp,
        reason = "ECMAScript SameValueZero handles NaN explicitly and compares +0.0 == -0.0 via IEEE-754 =="
    )]
    pub fn same_value_zero(self, other: Self) -> bool {
        match (self, other) {
            (Self::Num(lhs), Self::Num(rhs)) => (lhs.is_nan() && rhs.is_nan()) || lhs == rhs,
            _ => self.strict_eq(other),
        }
    }

    /// JavaScript `SameValue` (`Object.is`).
    #[inline]
    pub fn same_value(self, other: Self) -> bool {
        self == other
    }

    /// JavaScript `==` (Abstract Equality Comparison for primitives & objects).
    pub fn loose_eq(self, other: Self) -> bool {
        match (self, other) {
            (Self::Undefined | Self::Null, Self::Undefined | Self::Null) => true,
            (Self::Undefined | Self::Null, _) | (_, Self::Undefined | Self::Null) => false,
            (Self::Bool(b), rhs) => Self::Num(if b { 1.0 } else { 0.0 }).loose_eq(rhs),
            (lhs, Self::Bool(b)) => lhs.loose_eq(Self::Num(if b { 1.0 } else { 0.0 })),
            (Self::Num(_), Self::Str(_)) | (Self::Str(_), Self::Num(_)) => {
                self.to_number() == other.to_number()
            }
            _ => self.strict_eq(other),
        }
    }

    /// JavaScript `ToNumber` coercion for primitive values.
    pub fn to_number(self) -> f64 {
        match self {
            Self::Undefined | Self::Obj(_) | Self::Random(_) => f64::NAN,
            Self::Null => 0.0,
            Self::Bool(value) => {
                if value {
                    1.0
                } else {
                    0.0
                }
            }
            Self::Num(value) => value,
            Self::Str(sym) => sym.with_str(|text| {
                let trimmed = text.trim();
                if trimmed.is_empty() {
                    0.0
                } else if trimmed == "Infinity" || trimmed == "+Infinity" {
                    f64::INFINITY
                } else if trimmed == "-Infinity" {
                    f64::NEG_INFINITY
                } else {
                    trimmed.parse::<f64>().unwrap_or(f64::NAN)
                }
            }),
        }
    }

    /// Converts a primitive value to its JS string representation.
    pub fn to_primitive_string(self) -> String {
        match self {
            Self::Undefined => String::from("undefined"),
            Self::Null => String::from("null"),
            Self::Bool(value) => {
                if value {
                    String::from("true")
                } else {
                    String::from("false")
                }
            }
            Self::Num(value) => format_js_number(value),
            Self::Str(sym) => sym.resolve().to_string(),
            Self::Obj(_) => String::from("[object Object]"),
            Self::Random(_) => String::from("[random]"),
        }
    }

    /// Writes this value's exact canonical representation into a 64-bit fingerprint hasher.
    #[inline]
    pub fn fingerprint_with(self, hasher: &mut impl Fingerprint64) {
        match self {
            Self::Undefined => hasher.write_u8(0),
            Self::Null => hasher.write_u8(1),
            Self::Bool(value) => {
                hasher.write_u8(2);
                hasher.write_bool(value);
            }
            Self::Num(value) => {
                hasher.write_u8(3);
                hasher.write_u64(canonical_f64_bits(value));
            }
            Self::Str(sym) => {
                hasher.write_u8(4);
                sym.with_str(|text| hasher.write_str(text));
            }
            Self::Obj(id) => {
                hasher.write_u8(5);
                hasher.write_u32(id.0);
            }
            Self::Random(id) => {
                hasher.write_u8(6);
                hasher.write_u32(id);
            }
        }
    }
}

/// Formats an `f64` according to JavaScript `Number.prototype.toString()`.
pub fn format_js_number(value: f64) -> String {
    if value.is_nan() {
        return String::from("NaN");
    }
    if value == 0.0 {
        return String::from("0");
    }
    if value.is_infinite() {
        return if value.is_sign_positive() {
            String::from("Infinity")
        } else {
            String::from("-Infinity")
        };
    }
    if value.fract() == 0.0 && value.abs() < 1e20 {
        format!("{value:.0}")
    } else {
        format!("{value}")
    }
}

impl fmt::Display for JsVal {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Undefined => formatter.write_str("undefined"),
            Self::Null => formatter.write_str("null"),
            Self::Bool(value) => write!(formatter, "{value}"),
            Self::Num(value) => {
                if *value == 0.0 && value.is_sign_negative() {
                    formatter.write_str("-0")
                } else {
                    formatter.write_str(&format_js_number(*value))
                }
            }
            Self::Str(sym) => sym.with_str(|text| write!(formatter, "{text:?}")),
            Self::Obj(id) => write!(formatter, "@obj{}", id.0),
            Self::Random(id) => write!(formatter, "Random({id})"),
        }
    }
}
