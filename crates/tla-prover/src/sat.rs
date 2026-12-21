#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Lit(u32);

impl Lit {
    pub const fn pos(var: u32) -> Self {
        Self(var << 1)
    }

    pub const fn neg(var: u32) -> Self {
        Self((var << 1) | 1)
    }

    pub const fn var(self) -> usize {
        (self.0 >> 1) as usize
    }

    pub const fn var_u32(self) -> u32 {
        self.0 >> 1
    }

    pub const fn is_neg(self) -> bool {
        (self.0 & 1) != 0
    }

    #[must_use]
    pub const fn negate(self) -> Self {
        Self(self.0 ^ 1)
    }

    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SatResult {
    Sat(Vec<bool>),
    Unsat,
}

#[derive(Debug, Clone)]
struct Clause {
    lits: Vec<Lit>,
}

#[derive(Debug, Clone)]
pub struct SatSolver {
    num_vars: usize,
    clauses: Vec<Clause>,
    watches: Vec<Vec<usize>>,
    values: Vec<Option<bool>>,
    trail: Vec<Lit>,
    trail_lim: Vec<usize>,
    reason: Vec<Option<usize>>,
    level: Vec<u32>,
    qhead: usize,
    activity: Vec<f64>,
    var_inc: f64,
    seen: Vec<bool>,
    unsat: bool,
    conflicts: u64,
}

impl Default for SatSolver {
    fn default() -> Self {
        Self::new()
    }
}

impl SatSolver {
    pub fn new() -> Self {
        Self {
            num_vars: 0,
            clauses: Vec::new(),
            watches: Vec::new(),
            values: Vec::new(),
            trail: Vec::new(),
            trail_lim: Vec::new(),
            reason: Vec::new(),
            level: Vec::new(),
            qhead: 0,
            activity: Vec::new(),
            var_inc: 1.0,
            seen: Vec::new(),
            unsat: false,
            conflicts: 0,
        }
    }

    pub fn new_var(&mut self) -> u32 {
        let var = u32::try_from(self.num_vars).expect("variable count exceeds u32::MAX");
        self.num_vars += 1;
        self.watches.push(Vec::new());
        self.watches.push(Vec::new());
        self.values.push(None);
        self.reason.push(None);
        self.level.push(0);
        self.activity.push(0.0);
        self.seen.push(false);
        var
    }

    pub fn num_vars(&self) -> usize {
        self.num_vars
    }

    pub fn conflicts(&self) -> u64 {
        self.conflicts
    }

    fn eval_lit(&self, lit: Lit) -> Option<bool> {
        self.values[lit.var()].map(|val| if lit.is_neg() { !val } else { val })
    }

    fn decision_level(&self) -> u32 {
        u32::try_from(self.trail_lim.len()).expect("decision level exceeds u32::MAX")
    }

    fn enqueue(&mut self, lit: Lit, reason: Option<usize>) -> bool {
        if let Some(current) = self.eval_lit(lit) {
            return current;
        }
        let var = lit.var();
        self.values[var] = Some(!lit.is_neg());
        self.reason[var] = reason;
        self.level[var] = self.decision_level();
        self.trail.push(lit);
        true
    }

    fn backtrack(&mut self, target_level: u32) {
        let target = target_level as usize;
        if self.trail_lim.len() <= target {
            return;
        }
        let cut = self.trail_lim[target];
        for idx in (cut..self.trail.len()).rev() {
            let var = self.trail[idx].var();
            self.values[var] = None;
            self.reason[var] = None;
            self.level[var] = 0;
        }
        self.trail.truncate(cut);
        self.trail_lim.truncate(target);
        self.qhead = self.trail.len();
    }

    pub fn add_clause(&mut self, mut lits: Vec<Lit>) -> bool {
        if self.unsat {
            return false;
        }
        self.backtrack(0);

        lits.sort_unstable();
        lits.dedup();

        let mut filtered = Vec::with_capacity(lits.len());
        let mut prev: Option<Lit> = None;
        for lit in lits {
            if let Some(previous) = prev
                && previous == lit.negate()
            {
                return true;
            }
            prev = Some(lit);
            match self.eval_lit(lit) {
                Some(true) => return true,
                Some(false) => {}
                None => filtered.push(lit),
            }
        }

        if filtered.is_empty() {
            self.unsat = true;
            return false;
        }
        if filtered.len() == 1 {
            if !self.enqueue(filtered[0], None) {
                self.unsat = true;
                return false;
            }
            return true;
        }

        let clause_idx = self.clauses.len();
        let watch0 = filtered[0].index();
        let watch1 = filtered[1].index();
        self.clauses.push(Clause { lits: filtered });
        self.watches[watch0].push(clause_idx);
        self.watches[watch1].push(clause_idx);
        true
    }

    fn propagate(&mut self) -> Option<usize> {
        while self.qhead < self.trail.len() {
            let lit = self.trail[self.qhead];
            self.qhead += 1;
            let false_lit = lit.negate();
            let watch_idx = false_lit.index();

            let mut watch_list = std::mem::take(&mut self.watches[watch_idx]);
            let mut keep_idx = 0;
            let mut scan_idx = 0;
            let mut conflict: Option<usize> = None;

            while scan_idx < watch_list.len() {
                let clause_idx = watch_list[scan_idx];
                scan_idx += 1;

                if self.clauses[clause_idx].lits[0] == false_lit {
                    self.clauses[clause_idx].lits.swap(0, 1);
                }

                let first_lit = self.clauses[clause_idx].lits[0];
                if self.eval_lit(first_lit) == Some(true) {
                    watch_list[keep_idx] = clause_idx;
                    keep_idx += 1;
                    continue;
                }

                let mut found_replacement = false;
                let clause_len = self.clauses[clause_idx].lits.len();
                for candidate_idx in 2..clause_len {
                    let candidate = self.clauses[clause_idx].lits[candidate_idx];
                    if self.eval_lit(candidate) != Some(false) {
                        self.clauses[clause_idx].lits.swap(1, candidate_idx);
                        self.watches[candidate.index()].push(clause_idx);
                        found_replacement = true;
                        break;
                    }
                }

                if found_replacement {
                    continue;
                }

                watch_list[keep_idx] = clause_idx;
                keep_idx += 1;

                if self.eval_lit(first_lit) == Some(false) {
                    conflict = Some(clause_idx);
                    while scan_idx < watch_list.len() {
                        watch_list[keep_idx] = watch_list[scan_idx];
                        keep_idx += 1;
                        scan_idx += 1;
                    }
                    self.qhead = self.trail.len();
                    break;
                }

                self.enqueue(first_lit, Some(clause_idx));
            }

            watch_list.truncate(keep_idx);
            self.watches[watch_idx] = watch_list;

            if conflict.is_some() {
                return conflict;
            }
        }
        None
    }

    fn bump_var_activity(&mut self, var: usize) {
        self.activity[var] += self.var_inc;
        if self.activity[var] > 1e100 {
            for score in &mut self.activity {
                *score *= 1e-100;
            }
            self.var_inc *= 1e-100;
        }
    }

    fn decay_var_activity(&mut self) {
        self.var_inc /= 0.95;
    }

    fn analyze(&mut self, conflict_idx: usize) -> (Vec<Lit>, u32) {
        let current_level = self.decision_level();
        let mut learnt = vec![Lit(0)];
        let mut counter = 0usize;
        let mut resolved_lit: Option<Lit> = None;
        let mut clause_idx = conflict_idx;
        let mut trail_idx = self.trail.len();

        loop {
            let clause_lits = self.clauses[clause_idx].lits.clone();
            for lit in clause_lits {
                if Some(lit) == resolved_lit {
                    continue;
                }
                let var = lit.var();
                if !self.seen[var] && self.level[var] > 0 {
                    self.seen[var] = true;
                    self.bump_var_activity(var);
                    if self.level[var] == current_level {
                        counter += 1;
                    } else {
                        learnt.push(lit);
                    }
                }
            }

            let next_lit = loop {
                trail_idx -= 1;
                let candidate = self.trail[trail_idx];
                if self.seen[candidate.var()] {
                    break candidate;
                }
            };

            let next_var = next_lit.var();
            self.seen[next_var] = false;
            counter -= 1;

            if counter == 0 {
                learnt[0] = next_lit.negate();
                break;
            }

            resolved_lit = Some(next_lit);
            if let Some(reason_idx) = self.reason[next_var] {
                clause_idx = reason_idx;
            } else {
                learnt[0] = next_lit.negate();
                break;
            }
        }

        for lit in learnt.iter().skip(1) {
            self.seen[lit.var()] = false;
        }

        let backjump_level = if learnt.len() == 1 {
            0
        } else {
            let mut max_idx = 1;
            let mut max_level = self.level[learnt[1].var()];
            for idx in 2..learnt.len() {
                let candidate_level = self.level[learnt[idx].var()];
                if candidate_level > max_level {
                    max_level = candidate_level;
                    max_idx = idx;
                }
            }
            learnt.swap(1, max_idx);
            max_level
        };

        self.decay_var_activity();
        (learnt, backjump_level)
    }

    fn pick_branch_var(&self) -> Option<u32> {
        let mut best_var: Option<usize> = None;
        let mut best_activity = -1.0_f64;
        for var in 0..self.num_vars {
            if self.values[var].is_none() {
                let score = self.activity[var];
                if best_var.is_none() || score > best_activity {
                    best_activity = score;
                    best_var = Some(var);
                }
            }
        }
        best_var.map(|var| u32::try_from(var).expect("variable index exceeds u32::MAX"))
    }

    pub fn solve(&mut self) -> SatResult {
        if self.unsat {
            return SatResult::Unsat;
        }

        let mut restart_index = 1u64;
        let mut conflicts_since_restart = 0u64;
        let mut restart_limit = luby(restart_index) * 100;

        loop {
            if let Some(conflict_idx) = self.propagate() {
                self.conflicts += 1;
                conflicts_since_restart += 1;

                if self.decision_level() == 0 {
                    self.unsat = true;
                    return SatResult::Unsat;
                }

                let (learnt, backjump_level) = self.analyze(conflict_idx);
                self.backtrack(backjump_level);

                if learnt.len() == 1 {
                    if !self.enqueue(learnt[0], None) {
                        self.unsat = true;
                        return SatResult::Unsat;
                    }
                } else {
                    let assert_lit = learnt[0];
                    let watch0 = learnt[0].index();
                    let watch1 = learnt[1].index();
                    let clause_idx = self.clauses.len();
                    self.clauses.push(Clause { lits: learnt });
                    self.watches[watch0].push(clause_idx);
                    self.watches[watch1].push(clause_idx);
                    self.enqueue(assert_lit, Some(clause_idx));
                }
            } else {
                if conflicts_since_restart >= restart_limit {
                    self.backtrack(0);
                    conflicts_since_restart = 0;
                    restart_index += 1;
                    restart_limit = luby(restart_index) * 100;
                    continue;
                }

                if let Some(var) = self.pick_branch_var() {
                    self.trail_lim.push(self.trail.len());
                    self.enqueue(Lit::pos(var), None);
                } else {
                    let model = self.values.iter().map(|val| val.unwrap_or(false)).collect();
                    return SatResult::Sat(model);
                }
            }
        }
    }
}

fn luby(index: u64) -> u64 {
    let mut size = 1u64;
    let mut seq = 0u64;
    while size < index + 1 {
        seq += 1;
        size = 2 * size + 1;
    }
    let mut current = index;
    while size - 1 != current {
        size = (size - 1) >> 1;
        seq -= 1;
        current %= size;
    }
    1u64 << seq
}
