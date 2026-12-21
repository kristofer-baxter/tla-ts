use std::sync::atomic::{AtomicU64, Ordering};

use tla_fp64::Fp64Table;

/// Pluggable 64-bit structural fingerprint hasher (hook for `tla-fp64`).
pub trait Fingerprint64 {
    fn write_u8(&mut self, value: u8);
    fn write_u32(&mut self, value: u32);
    fn write_u64(&mut self, value: u64);
    fn write_i64(&mut self, value: i64);
    fn write_bool(&mut self, value: bool);
    fn write_bytes(&mut self, bytes: &[u8]);

    #[inline]
    fn write_str(&mut self, text: &str) {
        self.write_u64(text.len() as u64);
        self.write_bytes(text.as_bytes());
    }

    fn finish(&self) -> u64;
}

const SPLITMIX64_MUL_1: u64 = 0xbf58_476d_1ce4_e5b9;
const SPLITMIX64_MUL_2: u64 = 0x94d0_49bb_1331_11eb;

/// Applies the `SplitMix64` finalizer mixing function to `x`.
#[inline]
#[must_use]
pub const fn splitmix64(mut x: u64) -> u64 {
    x = (x ^ (x >> 30)).wrapping_mul(SPLITMIX64_MUL_1);
    x = (x ^ (x >> 27)).wrapping_mul(SPLITMIX64_MUL_2);
    x ^ (x >> 31)
}

/// Fast deterministic 64-bit structural hasher based on `SplitMix64` mixing.
#[derive(Clone, Debug)]
pub struct SplitMixHasher {
    state: u64,
}

impl Default for SplitMixHasher {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl SplitMixHasher {
    const INIT: u64 = 0x243f_6a88_85a3_08d3;
    const GAMMA: u64 = 0x9e37_79b9_7f4a_7c15;

    #[inline]
    pub const fn new() -> Self {
        Self { state: Self::INIT }
    }

    #[inline]
    pub const fn with_seed(seed: u64) -> Self {
        Self { state: seed }
    }

    #[inline]
    fn absorb(&mut self, value: u64) {
        self.state = splitmix64(self.state.wrapping_add(Self::GAMMA) ^ value);
    }
}

impl Fingerprint64 for SplitMixHasher {
    #[inline]
    fn write_u8(&mut self, value: u8) {
        self.absorb(u64::from(value));
    }

    #[inline]
    fn write_u32(&mut self, value: u32) {
        self.absorb(u64::from(value));
    }

    #[inline]
    fn write_u64(&mut self, value: u64) {
        self.absorb(value);
    }

    #[inline]
    fn write_i64(&mut self, value: i64) {
        self.absorb(value.cast_unsigned());
    }

    #[inline]
    fn write_bool(&mut self, value: bool) {
        self.absorb(u64::from(value));
    }

    #[inline]
    fn write_bytes(&mut self, bytes: &[u8]) {
        let (chunks, remainder) = bytes.as_chunks::<8>();
        for chunk in chunks {
            self.absorb(u64::from_le_bytes(*chunk));
        }
        if !remainder.is_empty() {
            let mut tail = [0u8; 8];
            tail[..remainder.len()].copy_from_slice(remainder);
            self.absorb(u64::from_le_bytes(tail));
        }
    }

    #[inline]
    fn finish(&self) -> u64 {
        splitmix64(self.state)
    }
}

/// Bit-exact TLC GF(2)[x]/P(x) 64-bit fingerprint hasher backed by `tla-fp64`.
#[derive(Clone, Debug)]
pub struct TlcFp64Hasher<'a> {
    table: &'a Fp64Table,
    fp: u64,
}

impl<'a> TlcFp64Hasher<'a> {
    #[inline]
    pub const fn new(table: &'a Fp64Table) -> Self {
        Self { table, fp: table.initial_fingerprint() }
    }
}

impl Fingerprint64 for TlcFp64Hasher<'_> {
    #[inline]
    fn write_u8(&mut self, value: u8) {
        self.fp = self.table.extend_byte(self.fp, value);
    }

    #[inline]
    fn write_u32(&mut self, value: u32) {
        self.fp = self.table.extend_int(self.fp, value.cast_signed());
    }

    #[inline]
    fn write_u64(&mut self, value: u64) {
        self.fp = self.table.extend_long(self.fp, value.cast_signed());
    }

    #[inline]
    fn write_i64(&mut self, value: i64) {
        self.fp = self.table.extend_long(self.fp, value);
    }

    #[inline]
    fn write_bool(&mut self, value: bool) {
        self.fp = self.table.extend_bool(self.fp, value);
    }

    #[inline]
    fn write_bytes(&mut self, bytes: &[u8]) {
        let (chunks, remainder) = bytes.as_chunks::<4>();
        for &chunk in chunks {
            self.fp = self.table.extend_int(self.fp, u32::from_le_bytes(chunk).cast_signed());
        }
        for &byte in remainder {
            self.fp = self.table.extend_byte(self.fp, byte);
        }
    }

    #[inline]
    fn finish(&self) -> u64 {
        self.fp
    }
}

#[inline]
const fn non_zero_fp(fp: u64) -> u64 {
    if fp == 0 { 1 } else { fp }
}

#[inline]
fn slot_index(key: u64, mask: usize) -> usize {
    usize::try_from(key & (mask as u64)).unwrap_or(0)
}

/// Single-threaded open-addressing 64-bit fingerprint set.
pub struct FpSet {
    slots: Vec<u64>,
    mask: usize,
    len: usize,
    grow_at: usize,
}

impl FpSet {
    pub fn with_capacity(min_capacity: usize) -> Self {
        let cap = min_capacity.max(1024).next_power_of_two();
        Self { slots: vec![0; cap], mask: cap - 1, len: 0, grow_at: (cap * 65) / 100 }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Inserts `fp` and returns `true` if it was newly added.
    #[inline]
    pub fn insert(&mut self, fp: u64) -> bool {
        if self.len >= self.grow_at {
            self.grow();
        }
        let key = non_zero_fp(fp);
        let mut idx = slot_index(key, self.mask);
        loop {
            let slot = self.slots[idx];
            if slot == 0 {
                self.slots[idx] = key;
                self.len += 1;
                return true;
            }
            if slot == key {
                return false;
            }
            idx = (idx + 1) & self.mask;
        }
    }

    #[inline]
    pub fn contains(&self, fp: u64) -> bool {
        let key = non_zero_fp(fp);
        let mut idx = slot_index(key, self.mask);
        loop {
            let slot = self.slots[idx];
            if slot == 0 {
                return false;
            }
            if slot == key {
                return true;
            }
            idx = (idx + 1) & self.mask;
        }
    }

    fn grow(&mut self) {
        let new_cap = self.slots.len() * 2;
        let new_mask = new_cap - 1;
        let mut new_slots = vec![0u64; new_cap];
        for &key in &self.slots {
            if key == 0 {
                continue;
            }
            let mut idx = slot_index(key, new_mask);
            while new_slots[idx] != 0 {
                idx = (idx + 1) & new_mask;
            }
            new_slots[idx] = key;
        }
        self.slots = new_slots;
        self.mask = new_mask;
        self.grow_at = (new_cap * 65) / 100;
    }
}

/// Outcome of a lock-free `try_insert` on `ShardedAtomicFpSet`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InsertOutcome {
    Inserted,
    Existing,
    TableFull,
}

/// Lock-free open-addressing 64-bit atomic fingerprint set for multi-worker BFS.
///
/// Parallel workers call `try_insert` with zero locks and zero shared counters
/// (only a single atomic load and CAS on new keys). The coordinator updates the
/// count and grows the table between levels or on probe overflow.
pub struct ShardedAtomicFpSet {
    slots: Vec<AtomicU64>,
    mask: usize,
    len: usize,
    grow_at: usize,
}

impl ShardedAtomicFpSet {
    const MAX_PARALLEL_PROBES: usize = 64;

    pub fn with_capacity(total_capacity: usize) -> Self {
        let cap = total_capacity.max(1024).next_power_of_two();
        let mut slots = Vec::with_capacity(cap);
        for _ in 0..cap {
            slots.push(AtomicU64::new(0));
        }
        Self { slots, mask: cap - 1, len: 0, grow_at: (cap * 65) / 100 }
    }

    /// Lock-free insert with zero shared counters.
    #[inline]
    pub fn try_insert(&self, fp: u64) -> InsertOutcome {
        let key = non_zero_fp(fp);
        let mut idx = slot_index(key, self.mask);
        for _ in 0..Self::MAX_PARALLEL_PROBES {
            let slot = self.slots[idx].load(Ordering::Relaxed);
            if slot == key {
                return InsertOutcome::Existing;
            }
            if slot == 0 {
                match self.slots[idx].compare_exchange_weak(
                    0,
                    key,
                    Ordering::Relaxed,
                    Ordering::Relaxed,
                ) {
                    Ok(_) => return InsertOutcome::Inserted,
                    Err(observed) => {
                        if observed == key {
                            return InsertOutcome::Existing;
                        }
                        continue;
                    }
                }
            }
            idx = (idx + 1) & self.mask;
        }
        InsertOutcome::TableFull
    }

    /// Records `added` newly inserted keys after a parallel level completes.
    #[inline]
    pub fn add_len(&mut self, added: usize) {
        self.len += added;
    }

    /// Single-threaded insert that grows automatically if needed.
    #[inline]
    pub fn insert(&mut self, fp: u64) -> bool {
        if self.len >= self.grow_at {
            self.grow();
        }
        loop {
            match self.try_insert(fp) {
                InsertOutcome::Inserted => {
                    self.len += 1;
                    return true;
                }
                InsertOutcome::Existing => return false,
                InsertOutcome::TableFull => self.grow(),
            }
        }
    }

    pub fn grow_if_needed(&mut self, expected_additions: usize) {
        while self.len + expected_additions >= self.grow_at {
            self.grow();
        }
    }

    pub fn grow(&mut self) {
        let new_cap = self.slots.len() * 2;
        let new_mask = new_cap - 1;
        let mut new_slots = Vec::with_capacity(new_cap);
        for _ in 0..new_cap {
            new_slots.push(AtomicU64::new(0));
        }
        for slot in &mut self.slots {
            let key = *slot.get_mut();
            if key == 0 {
                continue;
            }
            let mut idx = slot_index(key, new_mask);
            while *new_slots[idx].get_mut() != 0 {
                idx = (idx + 1) & new_mask;
            }
            *new_slots[idx].get_mut() = key;
        }
        self.slots = new_slots;
        self.mask = new_mask;
        self.grow_at = (new_cap * 65) / 100;
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }
}

/// Fast single-threaded open-addressing `u64 -> u32` map for DFID status bits.
pub struct FpStatusMap {
    keys: Vec<u64>,
    values: Vec<u32>,
    mask: usize,
    len: usize,
    grow_at: usize,
}

impl FpStatusMap {
    pub fn with_capacity(min_capacity: usize) -> Self {
        let cap = min_capacity.max(1024).next_power_of_two();
        Self {
            keys: vec![0; cap],
            values: vec![0; cap],
            mask: cap - 1,
            len: 0,
            grow_at: (cap * 65) / 100,
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    pub fn get(&self, fp: u64) -> u32 {
        let key = non_zero_fp(fp);
        let mut idx = slot_index(key, self.mask);
        loop {
            let slot = self.keys[idx];
            if slot == 0 {
                return 0;
            }
            if slot == key {
                return self.values[idx];
            }
            idx = (idx + 1) & self.mask;
        }
    }

    #[inline]
    pub fn set(&mut self, fp: u64, value: u32) {
        if self.len >= self.grow_at {
            self.grow();
        }
        let key = non_zero_fp(fp);
        let mut idx = slot_index(key, self.mask);
        loop {
            let slot = self.keys[idx];
            if slot == 0 {
                self.keys[idx] = key;
                self.values[idx] = value;
                self.len += 1;
                return;
            }
            if slot == key {
                self.values[idx] = value;
                return;
            }
            idx = (idx + 1) & self.mask;
        }
    }

    /// If `fp` is present, ORs `or_bits` into its status and returns the old status.
    /// Otherwise inserts `initial_value` and returns `0`.
    #[inline]
    pub fn or_or_insert(&mut self, fp: u64, or_bits: u32, initial_value: u32) -> u32 {
        if self.len >= self.grow_at {
            self.grow();
        }
        let key = non_zero_fp(fp);
        let mut idx = slot_index(key, self.mask);
        loop {
            let slot = self.keys[idx];
            if slot == 0 {
                self.keys[idx] = key;
                self.values[idx] = initial_value;
                self.len += 1;
                return 0;
            }
            if slot == key {
                let old = self.values[idx];
                self.values[idx] = old | or_bits;
                return old;
            }
            idx = (idx + 1) & self.mask;
        }
    }

    fn grow(&mut self) {
        let new_cap = self.keys.len() * 2;
        let new_mask = new_cap - 1;
        let mut new_keys = vec![0u64; new_cap];
        let mut new_values = vec![0u32; new_cap];
        for index in 0..self.keys.len() {
            let key = self.keys[index];
            if key == 0 {
                continue;
            }
            let mut idx = slot_index(key, new_mask);
            while new_keys[idx] != 0 {
                idx = (idx + 1) & new_mask;
            }
            new_keys[idx] = key;
            new_values[idx] = self.values[index];
        }
        self.keys = new_keys;
        self.values = new_values;
        self.mask = new_mask;
        self.grow_at = (new_cap * 65) / 100;
    }
}
