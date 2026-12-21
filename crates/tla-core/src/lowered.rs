use std::sync::Arc;

use crate::value::Value;

/// Creates an empty lowered-TS `Map`.
#[inline]
pub fn lmap_new() -> Value {
    Value::Map(Arc::from([]))
}

/// JS `map.get(key)`.
#[inline]
pub fn lmap_get<'a>(map: &'a Value, key: &Value) -> Option<&'a Value> {
    let Value::Map(entries) = map else {
        return None;
    };
    entries.iter().find(|(entry_key, _)| entry_key == key).map(|(_, val)| val)
}

/// JS `map.has(key)`.
#[inline]
pub fn lmap_has(map: &Value, key: &Value) -> bool {
    lmap_get(map, key).is_some()
}

/// JS `map.size`.
#[inline]
pub fn lmap_size(map: &Value) -> usize {
    let Value::Map(entries) = map else {
        return 0;
    };
    entries.len()
}

/// JS `map.keys().next().value` — returns the oldest key in insertion order.
#[inline]
pub fn lmap_keys_first(map: &Value) -> Option<&Value> {
    let Value::Map(entries) = map else {
        return None;
    };
    entries.first().map(|(key, _)| key)
}

/// JS `map.set(key, value)` — updates in place if `key` exists (preserving
/// insertion order), otherwise appends `(key, value)` at the end.
pub fn lmap_set(map: &Value, key: Value, value: Value) -> Value {
    let Value::Map(entries) = map else {
        return Value::Map(Arc::from([(key, value)]));
    };
    if let Some(pos) = entries.iter().position(|(entry_key, _)| entry_key == &key) {
        if entries[pos].1 == value {
            return map.clone();
        }
        let mut updated = Vec::with_capacity(entries.len());
        updated.extend_from_slice(entries);
        updated[pos].1 = value;
        return Value::Map(Arc::from(updated));
    }
    let mut updated = Vec::with_capacity(entries.len() + 1);
    updated.extend_from_slice(entries);
    updated.push((key, value));
    Value::Map(Arc::from(updated))
}

/// JS `map.delete(key)` — removes `key` while preserving insertion order of
/// all remaining entries. Returns `(next_map, was_deleted)`.
pub fn lmap_delete(map: &Value, key: &Value) -> (Value, bool) {
    let Value::Map(entries) = map else {
        return (map.clone(), false);
    };
    let Some(pos) = entries.iter().position(|(entry_key, _)| entry_key == key) else {
        return (map.clone(), false);
    };
    let mut updated = Vec::with_capacity(entries.len() - 1);
    updated.extend_from_slice(&entries[..pos]);
    updated.extend_from_slice(&entries[pos + 1..]);
    (Value::Map(Arc::from(updated)), true)
}

/// JS `map.clear()`.
#[inline]
pub fn lmap_clear() -> Value {
    lmap_new()
}

/// Creates an empty lowered-TS `Set` (insertion-ordered).
#[inline]
pub fn lset_new() -> Value {
    Value::OrderedSet(Arc::from([]))
}

/// JS `set.has(elem)`.
#[inline]
pub fn lset_has(set: &Value, elem: &Value) -> bool {
    let Value::OrderedSet(elems) = set else {
        return false;
    };
    elems.iter().any(|existing| existing == elem)
}

/// JS `set.size`.
#[inline]
pub fn lset_size(set: &Value) -> usize {
    let Value::OrderedSet(elems) = set else {
        return 0;
    };
    elems.len()
}

/// JS `set.add(elem)` — no-op if already present (preserving insertion order),
/// otherwise appends at the end.
pub fn lset_add(set: &Value, elem: Value) -> Value {
    let Value::OrderedSet(elems) = set else {
        return Value::OrderedSet(Arc::from([elem]));
    };
    if elems.iter().any(|existing| existing == &elem) {
        return set.clone();
    }
    let mut updated = Vec::with_capacity(elems.len() + 1);
    updated.extend_from_slice(elems);
    updated.push(elem);
    Value::OrderedSet(Arc::from(updated))
}

/// JS `set.delete(elem)` — removes `elem` while preserving insertion order of
/// remaining elements. Returns `(next_set, was_deleted)`.
pub fn lset_delete(set: &Value, elem: &Value) -> (Value, bool) {
    let Value::OrderedSet(elems) = set else {
        return (set.clone(), false);
    };
    let Some(pos) = elems.iter().position(|existing| existing == elem) else {
        return (set.clone(), false);
    };
    let mut updated = Vec::with_capacity(elems.len() - 1);
    updated.extend_from_slice(&elems[..pos]);
    updated.extend_from_slice(&elems[pos + 1..]);
    (Value::OrderedSet(Arc::from(updated)), true)
}

/// JS `set.clear()`.
#[inline]
pub fn lset_clear() -> Value {
    lset_new()
}

/// JS `array.push(elem)` on a `Value::Tuple`.
pub fn larray_push(array: &Value, elem: Value) -> Value {
    let Value::Tuple(elems) = array else {
        return Value::Tuple(Arc::from([elem]));
    };
    let mut updated = Vec::with_capacity(elems.len() + 1);
    updated.extend_from_slice(elems);
    updated.push(elem);
    Value::Tuple(Arc::from(updated))
}

/// JS `array.pop()` on a `Value::Tuple`. Returns `(next_array, popped_element)`.
pub fn larray_pop(array: &Value) -> (Value, Option<Value>) {
    let Value::Tuple(elems) = array else {
        return (array.clone(), None);
    };
    let Some((last, rest)) = elems.split_last() else {
        return (array.clone(), None);
    };
    (Value::Tuple(Arc::from(rest)), Some(last.clone()))
}

/// JS `array.shift()` on a `Value::Tuple`. Returns `(next_array, shifted_element)`.
pub fn larray_shift(array: &Value) -> (Value, Option<Value>) {
    let Value::Tuple(elems) = array else {
        return (array.clone(), None);
    };
    let Some((first, rest)) = elems.split_first() else {
        return (array.clone(), None);
    };
    (Value::Tuple(Arc::from(rest)), Some(first.clone()))
}
