use std::cmp::Ordering;
use std::collections::HashMap;
use std::fmt;
use std::sync::{Arc, OnceLock, RwLock};

use crate::fp::{Fingerprint64, SplitMixHasher};

const SYMBOL_CHUNK_BITS: u32 = 10;
const SYMBOL_CHUNK_SIZE: usize = 1 << SYMBOL_CHUNK_BITS;
const SYMBOL_CHUNK_MASK: usize = SYMBOL_CHUNK_SIZE - 1;
const SYMBOL_CHUNK_COUNT: usize = 1024;

type SymbolChunk = Box<[OnceLock<&'static str>]>;

static SYMBOL_TABLE: [OnceLock<SymbolChunk>; SYMBOL_CHUNK_COUNT] =
    [const { OnceLock::new() }; SYMBOL_CHUNK_COUNT];

struct SymbolInterner {
    to_id: HashMap<&'static str, Symbol>,
    next_id: u32,
}

impl SymbolInterner {
    fn new() -> Self {
        Self { to_id: HashMap::new(), next_id: 0 }
    }
}

fn global_interner() -> &'static RwLock<SymbolInterner> {
    static INTERNER: OnceLock<RwLock<SymbolInterner>> = OnceLock::new();
    INTERNER.get_or_init(|| RwLock::new(SymbolInterner::new()))
}

/// Compact interned string / identifier symbol (`Copy`, 4 bytes, lock-free reads).
#[derive(Copy, Clone, Eq, PartialEq, Hash)]
pub struct Symbol(u32);

/// Interns `text` into the process-wide symbol table and returns its `Symbol`.
pub fn intern(text: &str) -> Symbol {
    {
        let reader = global_interner().read().expect("interner lock poisoned");
        if let Some(&sym) = reader.to_id.get(text) {
            return sym;
        }
    }
    let mut writer = global_interner().write().expect("interner lock poisoned");
    if let Some(&sym) = writer.to_id.get(text) {
        return sym;
    }
    let id = writer.next_id;
    let chunk_idx = (id >> SYMBOL_CHUNK_BITS) as usize;
    let slot_idx = (id as usize) & SYMBOL_CHUNK_MASK;
    assert!(chunk_idx < SYMBOL_CHUNK_COUNT, "symbol table overflow");

    let leaked: &'static str = Box::leak(text.to_owned().into_boxed_str());
    let chunk = SYMBOL_TABLE[chunk_idx].get_or_init(|| {
        (0..SYMBOL_CHUNK_SIZE).map(|_| OnceLock::new()).collect::<Vec<_>>().into_boxed_slice()
    });
    chunk[slot_idx].set(leaked).expect("fresh symbol slot is unoccupied");

    let sym = Symbol(id);
    writer.next_id = id.checked_add(1).expect("symbol table overflow");
    writer.to_id.insert(leaked, sym);
    sym
}

/// Interns `text` and returns its process-lifetime `&'static str` slice.
#[inline]
#[must_use]
pub fn intern_label(text: &str) -> &'static str {
    intern(text).as_str()
}

impl Symbol {
    #[inline]
    pub const fn id(self) -> u32 {
        self.0
    }

    #[inline]
    pub fn as_str(self) -> &'static str {
        let chunk_idx = (self.0 >> SYMBOL_CHUNK_BITS) as usize;
        let slot_idx = (self.0 as usize) & SYMBOL_CHUNK_MASK;
        SYMBOL_TABLE[chunk_idx]
            .get()
            .and_then(|chunk| chunk[slot_idx].get())
            .copied()
            .expect("invalid symbol id")
    }

    #[inline]
    pub fn resolve(self) -> Arc<str> {
        Arc::from(self.as_str())
    }

    #[inline]
    pub fn with_str<R>(self, func: impl FnOnce(&str) -> R) -> R {
        func(self.as_str())
    }
}

impl From<&str> for Symbol {
    #[inline]
    fn from(text: &str) -> Self {
        intern(text)
    }
}

impl Ord for Symbol {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        if self.0 == other.0 {
            return Ordering::Equal;
        }
        self.as_str().cmp(other.as_str())
    }
}

impl PartialOrd for Symbol {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Symbol {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(self.as_str())
    }
}

impl fmt::Debug for Symbol {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), formatter)
    }
}

/// Compact TLA+ and lowered-TS value representation.
///
/// - `Set` stores elements in canonical sorted, deduplicated order (TLA+ set semantics).
/// - `Record` stores fields sorted by `Symbol` (TLA+ record semantics).
/// - `Map` stores key-value pairs in exact insertion order (JS `Map` / lowered-TS semantics).
/// - `OrderedSet` stores unique elements in exact insertion order (JS `Set` / lowered-TS semantics).
#[derive(Clone, Eq, Debug)]
pub enum Value {
    Bool(bool),
    Int(i64),
    Str(Symbol),
    ModelValue(Symbol),
    Tuple(Arc<[Value]>),
    Set(Arc<[Value]>),
    Record(Arc<[(Symbol, Value)]>),
    Map(Arc<[(Value, Value)]>),
    OrderedSet(Arc<[Value]>),
}

impl PartialEq for Value {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Bool(a), Self::Bool(b)) => a == b,
            (Self::Int(a), Self::Int(b)) => a == b,
            (Self::Str(a), Self::Str(b)) | (Self::ModelValue(a), Self::ModelValue(b)) => a == b,
            (Self::Tuple(a), Self::Tuple(b))
            | (Self::Set(a), Self::Set(b))
            | (Self::OrderedSet(a), Self::OrderedSet(b)) => Arc::ptr_eq(a, b) || a == b,
            (Self::Record(a), Self::Record(b)) => Arc::ptr_eq(a, b) || a == b,
            (Self::Map(a), Self::Map(b)) => Arc::ptr_eq(a, b) || a == b,
            _ => false,
        }
    }
}

impl Value {
    #[inline]
    pub fn str(text: &str) -> Self {
        Self::Str(intern(text))
    }

    #[inline]
    pub fn model_value(name: &str) -> Self {
        Self::ModelValue(intern(name))
    }

    pub fn tuple(elements: impl Into<Arc<[Value]>>) -> Self {
        Self::Tuple(elements.into())
    }

    /// Constructs a canonical TLA+ set (sorted and deduplicated).
    pub fn set(mut elements: Vec<Value>) -> Self {
        elements.sort();
        elements.dedup();
        Self::Set(Arc::from(elements))
    }

    /// Constructs a canonical TLA+ record (fields sorted by name).
    pub fn record(mut fields: Vec<(Symbol, Value)>) -> Self {
        fields.sort_by_key(|entry| entry.0);
        Self::Record(Arc::from(fields))
    }

    /// Constructs an insertion-ordered map, deduplicating later keys in place.
    pub fn map(entries: Vec<(Value, Value)>) -> Self {
        let mut out: Vec<(Value, Value)> = Vec::with_capacity(entries.len());
        for (key, value) in entries {
            if let Some(existing) = out.iter_mut().find(|(existing_key, _)| existing_key == &key) {
                existing.1 = value;
            } else {
                out.push((key, value));
            }
        }
        Self::Map(Arc::from(out))
    }

    /// Constructs an insertion-ordered set (JS `Set`), preserving first-seen order.
    pub fn ordered_set(elements: Vec<Value>) -> Self {
        let mut out: Vec<Value> = Vec::with_capacity(elements.len());
        for elem in elements {
            if !out.contains(&elem) {
                out.push(elem);
            }
        }
        Self::OrderedSet(Arc::from(out))
    }

    #[inline]
    const fn tag(&self) -> u8 {
        match self {
            Self::Bool(_) => 1,
            Self::Int(_) => 2,
            Self::Str(_) => 3,
            Self::ModelValue(_) => 4,
            Self::Tuple(_) => 5,
            Self::Set(_) => 6,
            Self::Record(_) => 7,
            Self::Map(_) => 8,
            Self::OrderedSet(_) => 9,
        }
    }

    /// Looks up a field in a `Value::Record`.
    pub fn record_get(&self, field: Symbol) -> Option<&Value> {
        let Self::Record(fields) = self else {
            return None;
        };
        fields.iter().find(|(key, _)| *key == field).map(|(_, val)| val)
    }

    /// Returns a new `Value::Record` with `field` updated to `value`.
    pub fn record_set(&self, field: Symbol, value: Value) -> Option<Self> {
        let Self::Record(fields) = self else {
            return None;
        };
        let mut updated = fields.to_vec();
        if let Some(entry) = updated.iter_mut().find(|(key, _)| *key == field) {
            entry.1 = value;
        } else {
            updated.push((field, value));
            updated.sort_by_key(|entry| entry.0);
        }
        Some(Self::Record(Arc::from(updated)))
    }

    /// Computes a 64-bit structural fingerprint using any `Fingerprint64` hasher.
    pub fn fingerprint_with<H: Fingerprint64>(&self, hasher: &mut H) {
        hasher.write_u8(self.tag());
        match self {
            Self::Bool(flag) => hasher.write_bool(*flag),
            Self::Int(number) => hasher.write_i64(*number),
            Self::Str(sym) | Self::ModelValue(sym) => {
                hasher.write_str(sym.as_str());
            }
            Self::Tuple(elems) | Self::Set(elems) | Self::OrderedSet(elems) => {
                hasher.write_u64(elems.len() as u64);
                for elem in elems.iter() {
                    elem.fingerprint_with(hasher);
                }
            }
            Self::Record(fields) => {
                hasher.write_u64(fields.len() as u64);
                for (key, val) in fields.iter() {
                    hasher.write_str(key.as_str());
                    val.fingerprint_with(hasher);
                }
            }
            Self::Map(entries) => {
                hasher.write_u64(entries.len() as u64);
                for (key, val) in entries.iter() {
                    key.fingerprint_with(hasher);
                    val.fingerprint_with(hasher);
                }
            }
        }
    }

    /// Computes a fast 64-bit structural fingerprint using `SplitMixHasher`.
    #[inline]
    pub fn fingerprint(&self) -> u64 {
        let mut hasher = SplitMixHasher::new();
        self.fingerprint_with(&mut hasher);
        hasher.finish()
    }
}

impl Ord for Value {
    fn cmp(&self, other: &Self) -> Ordering {
        let tag_ord = self.tag().cmp(&other.tag());
        if tag_ord != Ordering::Equal {
            return tag_ord;
        }
        match (self, other) {
            (Self::Bool(left), Self::Bool(right)) => left.cmp(right),
            (Self::Int(left), Self::Int(right)) => left.cmp(right),
            (Self::Str(left), Self::Str(right))
            | (Self::ModelValue(left), Self::ModelValue(right)) => left.cmp(right),
            (Self::Tuple(left), Self::Tuple(right))
            | (Self::Set(left), Self::Set(right))
            | (Self::OrderedSet(left), Self::OrderedSet(right)) => {
                left.len().cmp(&right.len()).then_with(|| left.cmp(right))
            }
            (Self::Record(left), Self::Record(right)) => {
                left.len().cmp(&right.len()).then_with(|| left.cmp(right))
            }
            (Self::Map(left), Self::Map(right)) => {
                left.len().cmp(&right.len()).then_with(|| left.cmp(right))
            }
            _ => unreachable!("tags already compared equal"),
        }
    }
}

impl PartialOrd for Value {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Value {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Bool(true) => formatter.write_str("TRUE"),
            Self::Bool(false) => formatter.write_str("FALSE"),
            Self::Int(number) => write!(formatter, "{number}"),
            Self::Str(sym) => sym.with_str(|text| write!(formatter, "\"{text}\"")),
            Self::ModelValue(sym) => write!(formatter, "{sym}"),
            Self::Tuple(elems) => {
                formatter.write_str("<<")?;
                for (index, elem) in elems.iter().enumerate() {
                    if index > 0 {
                        formatter.write_str(", ")?;
                    }
                    write!(formatter, "{elem}")?;
                }
                formatter.write_str(">>")
            }
            Self::Set(elems) | Self::OrderedSet(elems) => {
                formatter.write_str("{")?;
                for (index, elem) in elems.iter().enumerate() {
                    if index > 0 {
                        formatter.write_str(", ")?;
                    }
                    write!(formatter, "{elem}")?;
                }
                formatter.write_str("}")
            }
            Self::Record(fields) => {
                formatter.write_str("[")?;
                for (index, (key, val)) in fields.iter().enumerate() {
                    if index > 0 {
                        formatter.write_str(", ")?;
                    }
                    write!(formatter, "{key} |-> {val}")?;
                }
                formatter.write_str("]")
            }
            Self::Map(entries) => {
                formatter.write_str("Map(")?;
                for (index, (key, val)) in entries.iter().enumerate() {
                    if index > 0 {
                        formatter.write_str(", ")?;
                    }
                    write!(formatter, "{key} => {val}")?;
                }
                formatter.write_str(")")
            }
        }
    }
}
