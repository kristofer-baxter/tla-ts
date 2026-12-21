use crate::fp::{Fingerprint64, SplitMixHasher};
use crate::lowered::{
    lmap_clear, lmap_delete, lmap_get, lmap_has, lmap_keys_first, lmap_new, lmap_set, lmap_size,
    lset_add, lset_new,
};
use crate::search::{Transition, TransitionSystem};
use crate::value::Value;

// ---------------------------------------------------------------------------
// 1. TwoPhaseCommit (`benchmarks/commit/Commit.tla`, Participants = p1..p7)
//    Expected: 2,304,538 generated / 282,251 distinct
// ---------------------------------------------------------------------------

const PARTICIPANTS: usize = 7;
const ALL_PREPARED_MASK: u8 = (1u8 << PARTICIPANTS) - 1;
const MSG_COMMIT_BIT: u16 = 1u16 << PARTICIPANTS;
const MSG_ABORT_BIT: u16 = 1u16 << (PARTICIPANTS + 1);

const PS_WORKING: u8 = 0;
const PS_PREPARED: u8 = 1;
const PS_COMMITTED: u8 = 2;
const PS_ABORTED: u8 = 3;

const CS_INIT: u8 = 0;
const CS_DONE: u8 = 1;

#[derive(Clone, Copy, Eq, PartialEq, Debug)]
pub struct TwoPhaseCommitState {
    pub participant_state: [u8; PARTICIPANTS],
    pub coordinator_state: u8,
    pub prepared: u8,
    pub messages: u16,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct TwoPhaseCommit;

impl TransitionSystem for TwoPhaseCommit {
    type State = TwoPhaseCommitState;

    fn init_states(&self, out: &mut Vec<Self::State>) {
        out.push(TwoPhaseCommitState {
            participant_state: [PS_WORKING; PARTICIPANTS],
            coordinator_state: CS_INIT,
            prepared: 0,
            messages: 0,
        });
    }

    #[inline]
    fn next_states(&self, state: &Self::State, out: &mut Vec<Transition<Self::State>>) {
        if state.coordinator_state == CS_INIT {
            if state.prepared == ALL_PREPARED_MASK {
                let mut next = *state;
                next.coordinator_state = CS_DONE;
                next.messages |= MSG_COMMIT_BIT;
                out.push(Transition::new(Some("CoordinatorCommit"), next));
            }
            let mut abort_next = *state;
            abort_next.coordinator_state = CS_DONE;
            abort_next.messages |= MSG_ABORT_BIT;
            out.push(Transition::new(Some("CoordinatorAbort"), abort_next));
        }

        let has_commit = (state.messages & MSG_COMMIT_BIT) != 0;
        let has_abort = (state.messages & MSG_ABORT_BIT) != 0;

        for participant in 0..PARTICIPANTS {
            let p_bit = 1u8 << participant;
            let msg_bit = 1u16 << participant;

            if state.coordinator_state == CS_INIT && (state.messages & msg_bit) != 0 {
                let mut next = *state;
                next.prepared |= p_bit;
                out.push(Transition::new(Some("CoordinatorReceive"), next));
            }

            if state.participant_state[participant] == PS_WORKING {
                let mut next = *state;
                next.participant_state[participant] = PS_PREPARED;
                next.messages |= msg_bit;
                out.push(Transition::new(Some("Prepare"), next));
            }

            if has_commit {
                let mut next = *state;
                next.participant_state[participant] = PS_COMMITTED;
                out.push(Transition::new(Some("Decide"), next));
            }

            if has_abort {
                let mut next = *state;
                next.participant_state[participant] = PS_ABORTED;
                out.push(Transition::new(Some("Decide"), next));
            }
        }
    }

    #[inline]
    fn check_invariants(&self, state: &Self::State) -> Option<&'static str> {
        if state.coordinator_state > CS_DONE {
            return Some("TypeOK");
        }
        let mut saw_aborted = false;
        let mut saw_committed = false;
        for &p_state in &state.participant_state {
            if p_state > PS_ABORTED {
                return Some("TypeOK");
            }
            saw_aborted |= p_state == PS_ABORTED;
            saw_committed |= p_state == PS_COMMITTED;
        }
        if saw_aborted && saw_committed {
            return Some("Consistent");
        }
        None
    }

    #[inline]
    fn fingerprint(&self, state: &Self::State) -> u64 {
        let mut packed_participants = 0u64;
        for (index, &p_state) in state.participant_state.iter().enumerate() {
            packed_participants |= u64::from(p_state) << (index * 2);
        }
        let packed = packed_participants
            | (u64::from(state.coordinator_state) << 16)
            | (u64::from(state.prepared) << 24)
            | (u64::from(state.messages) << 32);
        let mut hasher = SplitMixHasher::new();
        hasher.write_u64(packed);
        hasher.finish()
    }

    fn format_state(&self, state: &Self::State) -> String {
        let names = ["working", "prepared", "committed", "aborted"];
        let ps: Vec<String> = state
            .participant_state
            .iter()
            .enumerate()
            .map(|(index, &code)| format!("p{} |-> \"{}\"", index + 1, names[code as usize]))
            .collect();
        let coord = if state.coordinator_state == CS_INIT { "init" } else { "done" };
        format!(
            "/\\ participantState = [{}]\n/\\ coordinatorState = \"{coord}\"\n/\\ prepared = 0x{:02x}\n/\\ messages = 0x{:03x}",
            ps.join(", "),
            state.prepared,
            state.messages
        )
    }
}

// ---------------------------------------------------------------------------
// 2. BoundedQueue (`benchmarks/queue/Queue.tla`, Items = {a,b,c}, Cap = 4,
//    CONSTRAINT Len(received) <= 5)
//    Expected: 87,361 generated / 44,044 distinct
// ---------------------------------------------------------------------------

const QUEUE_ITEMS: u8 = 3;
const QUEUE_CAPACITY: usize = 4;
const RECEIVED_BOUND: usize = 5;

#[derive(Clone, Copy, Eq, PartialEq, Debug)]
pub struct BoundedQueueState {
    pub queue_len: u8,
    pub queue: [u8; QUEUE_CAPACITY],
    pub received_len: u8,
    pub received: [u8; RECEIVED_BOUND + 1],
}

#[derive(Clone, Copy, Debug, Default)]
pub struct BoundedQueue;

impl TransitionSystem for BoundedQueue {
    type State = BoundedQueueState;

    fn init_states(&self, out: &mut Vec<Self::State>) {
        out.push(BoundedQueueState {
            queue_len: 0,
            queue: [0; QUEUE_CAPACITY],
            received_len: 0,
            received: [0; RECEIVED_BOUND + 1],
        });
    }

    #[inline]
    fn next_states(&self, state: &Self::State, out: &mut Vec<Transition<Self::State>>) {
        let q_len = state.queue_len as usize;
        if q_len < QUEUE_CAPACITY {
            for item in 0..QUEUE_ITEMS {
                let mut next = *state;
                next.queue[q_len] = item;
                next.queue_len = state.queue_len + 1;
                out.push(Transition::new(Some("Produce"), next));
            }
        }
        if q_len > 0 {
            let r_len = state.received_len as usize;
            let mut next = *state;
            if r_len < next.received.len() {
                next.received[r_len] = state.queue[0];
            }
            next.received_len = state.received_len + 1;
            for idx in 1..q_len {
                next.queue[idx - 1] = state.queue[idx];
            }
            next.queue[q_len - 1] = 0;
            next.queue_len = state.queue_len - 1;
            out.push(Transition::new(Some("Consume"), next));
        }
    }

    #[inline]
    fn satisfies_constraint(&self, state: &Self::State) -> bool {
        (state.received_len as usize) <= RECEIVED_BOUND
    }

    #[inline]
    fn check_invariants(&self, state: &Self::State) -> Option<&'static str> {
        if (state.queue_len as usize) > QUEUE_CAPACITY {
            return Some("TypeOK");
        }
        if state.queue.iter().take(state.queue_len as usize).any(|&item| item >= QUEUE_ITEMS) {
            return Some("TypeOK");
        }
        let recv_len = (state.received_len as usize).min(state.received.len());
        if state.received.iter().take(recv_len).any(|&item| item >= QUEUE_ITEMS) {
            return Some("TypeOK");
        }
        None
    }

    #[inline]
    fn fingerprint(&self, state: &Self::State) -> u64 {
        let mut packed = u64::from(state.queue_len) | (u64::from(state.received_len) << 8);
        for (idx, &item) in state.queue.iter().enumerate().take(state.queue_len as usize) {
            packed |= u64::from(item + 1) << (16 + idx * 4);
        }
        let recv_len = (state.received_len as usize).min(RECEIVED_BOUND);
        for (idx, &item) in state.received.iter().enumerate().take(recv_len) {
            packed |= u64::from(item + 1) << (32 + idx * 4);
        }
        let mut hasher = SplitMixHasher::new();
        hasher.write_u64(packed);
        hasher.finish()
    }

    fn format_state(&self, state: &Self::State) -> String {
        let labels = ["a", "b", "c"];
        let queue_str: Vec<&str> = state.queue[..state.queue_len as usize]
            .iter()
            .map(|&item| labels[item as usize])
            .collect();
        let recv_len = (state.received_len as usize).min(state.received.len());
        let recv_str: Vec<&str> =
            state.received[..recv_len].iter().map(|&item| labels[item as usize]).collect();
        format!(
            "/\\ queue = <<{}>>\n/\\ received = <<{}>>",
            queue_str.join(", "),
            recv_str.join(", ")
        )
    }
}

// ---------------------------------------------------------------------------
// 3. CoffeeCan (`tests/fixtures/typescript/examples/coffee-can/coffee-can.ts`)
//    MaxBeanCount = 100
//    Expected: 20,002 generated / 5,150 distinct
// ---------------------------------------------------------------------------

const MAX_BEAN_COUNT: u8 = 100;

#[derive(Clone, Copy, Eq, PartialEq, Debug)]
pub struct CoffeeCanState {
    pub black: u8,
    pub white: u8,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct CoffeeCan;

impl TransitionSystem for CoffeeCan {
    type State = CoffeeCanState;

    fn init_states(&self, out: &mut Vec<Self::State>) {
        out.reserve(5_150);
        for black in 0..=MAX_BEAN_COUNT {
            for white in 0..=(MAX_BEAN_COUNT - black) {
                if black + white >= 1 {
                    out.push(CoffeeCanState { black, white });
                }
            }
        }
    }

    #[inline]
    fn next_states(&self, state: &Self::State, out: &mut Vec<Transition<Self::State>>) {
        let total = state.black + state.white;
        if total > 1 && state.white >= 2 {
            out.push(Transition::new(
                Some("pickSameColorWhite"),
                CoffeeCanState { black: state.black + 1, white: state.white - 2 },
            ));
        }
        if total > 1 && state.black >= 2 {
            out.push(Transition::new(
                Some("pickSameColorBlack"),
                CoffeeCanState { black: state.black - 1, white: state.white },
            ));
        }
        if total > 1 && state.black >= 1 && state.white >= 1 {
            out.push(Transition::new(
                Some("pickDifferentColor"),
                CoffeeCanState { black: state.black - 1, white: state.white },
            ));
        }
        if total == 1 {
            out.push(Transition::new(Some("termination"), *state));
        }
    }

    #[inline]
    fn check_invariants(&self, state: &Self::State) -> Option<&'static str> {
        if state.black <= MAX_BEAN_COUNT && state.white <= MAX_BEAN_COUNT {
            None
        } else {
            Some("typeInvariant")
        }
    }

    #[inline]
    fn fingerprint(&self, state: &Self::State) -> u64 {
        let mut hasher = SplitMixHasher::new();
        hasher.write_u64((u64::from(state.black) << 8) | u64::from(state.white));
        hasher.finish()
    }

    fn format_state(&self, state: &Self::State) -> String {
        format!("/\\ can = [black |-> {}, white |-> {}]", state.black, state.white)
    }
}

// ---------------------------------------------------------------------------
// 4. CurrencyOffsetCache (`currencyOffsetCache.ts`, `-dfid 3`)
//    Exercises Value::Map + lmap_* / lset_* with exact JS LRU semantics.
//    Expected at DFID depth 3: 148,995 generated / 98,689 distinct
// ---------------------------------------------------------------------------

const OFFSET_CACHE_LIMIT: usize = 4;

pub struct CurrencyOffsetCache {
    keys: Vec<Value>,
    offset_sets: Vec<Value>,
}

impl Default for CurrencyOffsetCache {
    fn default() -> Self {
        Self::new()
    }
}

impl CurrencyOffsetCache {
    pub fn new() -> Self {
        let keys = vec![Value::str("s0"), Value::str("s1"), Value::str("s2")];
        let mut offset_sets = Vec::with_capacity(128);
        for mask in 0u8..128 {
            let mut set = lset_new();
            for bit in 0..7u8 {
                if (mask & (1u8 << bit)) != 0 {
                    set = lset_add(&set, Value::Int(i64::from(bit)));
                }
            }
            offset_sets.push(set);
        }
        Self { keys, offset_sets }
    }
}

impl TransitionSystem for CurrencyOffsetCache {
    type State = Value;

    fn init_states(&self, out: &mut Vec<Self::State>) {
        out.push(lmap_new());
    }

    fn next_states(&self, state: &Self::State, out: &mut Vec<Transition<Self::State>>) {
        // readCurrencyOffsetCache(content): hits refresh LRU recency
        for key in &self.keys {
            if let Some(cached) = lmap_get(state, key) {
                let (after_delete, _) = lmap_delete(state, key);
                let refreshed = lmap_set(&after_delete, key.clone(), cached.clone());
                out.push(Transition::new(Some("readCurrencyOffsetCache"), refreshed));
            }
        }

        // writeCurrencyOffsetCache(content, offsets): evict oldest only for a new key at cap
        for key in &self.keys {
            let is_existing = lmap_has(state, key);
            let base = if !is_existing && lmap_size(state) >= OFFSET_CACHE_LIMIT {
                if let Some(oldest) = lmap_keys_first(state).cloned() {
                    lmap_delete(state, &oldest).0
                } else {
                    state.clone()
                }
            } else {
                state.clone()
            };

            for offsets in &self.offset_sets {
                let next = lmap_set(&base, key.clone(), offsets.clone());
                out.push(Transition::new(Some("writeCurrencyOffsetCache"), next));
            }
        }

        // clearCurrencyOffsetCache()
        out.push(Transition::new(Some("clearCurrencyOffsetCache"), lmap_clear()));
    }

    #[inline]
    fn check_invariants(&self, state: &Self::State) -> Option<&'static str> {
        if lmap_size(state) <= OFFSET_CACHE_LIMIT { None } else { Some("cacheSizeBounded") }
    }

    #[inline]
    fn fingerprint(&self, state: &Self::State) -> u64 {
        state.fingerprint()
    }

    fn format_state(&self, state: &Self::State) -> String {
        format!("/\\ offsetCache = {state}")
    }
}
