use std::collections::{HashMap, HashSet};

use crate::formula::{ActionPredId, Formula, StatePredId};

/// TLA+ semantic level of a normalized liveness expression.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum LiveLevel {
    Constant = 0,
    Variable = 1,
    Action = 2,
    Temporal = 3,
}

/// Normalized temporal expression used for NNF, DNF, and tableau construction.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum LiveExpr {
    Bool(bool),
    StatePred(StatePredId),
    /// Action predicate evaluated on `(from, to, action, is_stuttering)`.
    ActionPred(ActionPredId),
    /// Non-stuttering action step `<<A>>_v`: `!is_stuttering && A(from, to)`.
    FairAction(ActionPredId),
    /// `ENABLED <<A>>_v`: whether a non-stuttering `A` transition exists from the current state.
    Enabled(ActionPredId),
    Not(Box<LiveExpr>),
    And(Vec<LiveExpr>),
    Or(Vec<LiveExpr>),
    Always(Box<LiveExpr>),
    Eventually(Box<LiveExpr>),
    Next(Box<LiveExpr>),
}

impl LiveExpr {
    pub fn level(&self) -> LiveLevel {
        match self {
            Self::Bool(_) => LiveLevel::Constant,
            Self::StatePred(_) | Self::Enabled(_) => LiveLevel::Variable,
            Self::ActionPred(_) | Self::FairAction(_) | Self::Next(_) => LiveLevel::Action,
            Self::Not(body) => body.level(),
            Self::Always(_) | Self::Eventually(_) => LiveLevel::Temporal,
            Self::And(operands) | Self::Or(operands) => {
                operands.iter().map(Self::level).max().unwrap_or(LiveLevel::Constant)
            }
        }
    }

    fn is_atom(&self) -> bool {
        matches!(
            self,
            Self::StatePred(_) | Self::Enabled(_) | Self::ActionPred(_) | Self::FairAction(_)
        )
    }

    fn is_literal_atom(&self) -> bool {
        self.is_atom() || matches!(self, Self::Bool(_))
    }

    fn from_formula(formula: &Formula) -> Self {
        match formula {
            Formula::Bool(value) => Self::Bool(*value),
            Formula::StatePred(id) => Self::StatePred(*id),
            Formula::ActionPred(id) => Self::ActionPred(*id),
            Formula::Enabled(id) => Self::Enabled(*id),
            Formula::Not(inner) => Self::Not(Box::new(Self::from_formula(inner))),
            Formula::And(items) => {
                create_junction(true, items.iter().map(Self::from_formula).collect())
            }
            Formula::Or(items) => {
                create_junction(false, items.iter().map(Self::from_formula).collect())
            }
            Formula::Always(inner) => Self::Always(Box::new(Self::from_formula(inner))),
            Formula::Eventually(inner) => Self::Eventually(Box::new(Self::from_formula(inner))),
            Formula::LeadsTo(premise, target) => Self::Always(Box::new(Self::Or(vec![
                Self::Not(Box::new(Self::from_formula(premise))),
                Self::Eventually(Box::new(Self::from_formula(target))),
            ]))),
            Formula::AlwaysEventually(inner) => {
                Self::Always(Box::new(Self::Eventually(Box::new(Self::from_formula(inner)))))
            }
            Formula::EventuallyAlways(inner) => {
                Self::Eventually(Box::new(Self::Always(Box::new(Self::from_formula(inner)))))
            }
            Formula::WeakFairness(action_id) => Self::Or(vec![
                Self::Always(Box::new(Self::Eventually(Box::new(Self::Not(Box::new(
                    Self::Enabled(*action_id),
                )))))),
                Self::Always(Box::new(Self::Eventually(Box::new(Self::FairAction(*action_id))))),
            ]),
            Formula::StrongFairness(action_id) => Self::Or(vec![
                Self::Eventually(Box::new(Self::Always(Box::new(Self::Not(Box::new(
                    Self::Enabled(*action_id),
                )))))),
                Self::Always(Box::new(Self::Eventually(Box::new(Self::FairAction(*action_id))))),
            ]),
        }
    }
}

/// Converts a `Formula` into Negation Normal Form (NNF) and simplifies Boolean/temporal redundancies.
pub fn to_nnf(formula: &Formula) -> LiveExpr {
    let raw = LiveExpr::from_formula(formula);
    simplify(&push_negation(&raw, false))
}

fn create_junction(is_and: bool, operands: Vec<LiveExpr>) -> LiveExpr {
    let mut flat = Vec::with_capacity(operands.len());
    for operand in operands {
        match (is_and, operand) {
            (true, LiveExpr::And(nested)) | (false, LiveExpr::Or(nested)) => flat.extend(nested),
            (_, other) => flat.push(other),
        }
    }
    if is_and { LiveExpr::And(flat) } else { LiveExpr::Or(flat) }
}

fn push_negation(expr: &LiveExpr, is_negated: bool) -> LiveExpr {
    match expr {
        LiveExpr::Bool(value) => LiveExpr::Bool(if is_negated { !*value } else { *value }),
        LiveExpr::StatePred(_)
        | LiveExpr::ActionPred(_)
        | LiveExpr::FairAction(_)
        | LiveExpr::Enabled(_)
        | LiveExpr::Next(_) => {
            if is_negated {
                LiveExpr::Not(Box::new(expr.clone()))
            } else {
                expr.clone()
            }
        }
        LiveExpr::Not(body) => push_negation(body, !is_negated),
        LiveExpr::And(operands) => create_junction(
            !is_negated,
            operands.iter().map(|item| push_negation(item, is_negated)).collect(),
        ),
        LiveExpr::Or(operands) => create_junction(
            is_negated,
            operands.iter().map(|item| push_negation(item, is_negated)).collect(),
        ),
        LiveExpr::Always(body) => {
            let inner = Box::new(push_negation(body, is_negated));
            if is_negated { LiveExpr::Eventually(inner) } else { LiveExpr::Always(inner) }
        }
        LiveExpr::Eventually(body) => {
            let inner = Box::new(push_negation(body, is_negated));
            if is_negated { LiveExpr::Always(inner) } else { LiveExpr::Eventually(inner) }
        }
    }
}

fn negate(expr: &LiveExpr) -> LiveExpr {
    match expr {
        LiveExpr::Bool(value) => LiveExpr::Bool(!*value),
        LiveExpr::Not(body) => (**body).clone(),
        LiveExpr::And(operands) => create_junction(false, operands.iter().map(negate).collect()),
        LiveExpr::Or(operands) => create_junction(true, operands.iter().map(negate).collect()),
        LiveExpr::Always(body) => LiveExpr::Eventually(Box::new(negate(body))),
        LiveExpr::Eventually(body) => LiveExpr::Always(Box::new(negate(body))),
        _ => LiveExpr::Not(Box::new(expr.clone())),
    }
}

fn simplify(expr: &LiveExpr) -> LiveExpr {
    match expr {
        LiveExpr::And(operands) => simplify_junction(true, operands),
        LiveExpr::Or(operands) => simplify_junction(false, operands),
        LiveExpr::Not(body) => match simplify(body) {
            LiveExpr::Bool(value) => LiveExpr::Bool(!value),
            other => LiveExpr::Not(Box::new(other)),
        },
        LiveExpr::Always(body) => match simplify(body) {
            LiveExpr::Always(inner) => LiveExpr::Always(inner),
            LiveExpr::Bool(value) => LiveExpr::Bool(value),
            other => LiveExpr::Always(Box::new(other)),
        },
        LiveExpr::Eventually(body) => match simplify(body) {
            LiveExpr::Eventually(inner) => LiveExpr::Eventually(inner),
            LiveExpr::Bool(value) => LiveExpr::Bool(value),
            other => LiveExpr::Eventually(Box::new(other)),
        },
        LiveExpr::Next(body) => LiveExpr::Next(Box::new(simplify(body))),
        _ => expr.clone(),
    }
}

fn simplify_junction(is_and: bool, operands: &[LiveExpr]) -> LiveExpr {
    let absorbing = !is_and;
    let mut kept = Vec::with_capacity(operands.len());
    for operand in operands {
        let simplified = simplify(operand);
        if let LiveExpr::Bool(value) = simplified {
            if value == absorbing {
                return LiveExpr::Bool(absorbing);
            }
        } else {
            kept.push(simplified);
        }
    }
    if kept.is_empty() {
        return LiveExpr::Bool(!absorbing);
    }
    if kept.len() == 1 {
        return kept.remove(0);
    }
    create_junction(is_and, kept)
}

fn get_infinitely_often_body(expr: &LiveExpr) -> Option<&LiveExpr> {
    if let LiveExpr::Always(inner) = expr
        && let LiveExpr::Eventually(body) = inner.as_ref()
    {
        return Some(body.as_ref());
    }
    None
}

const MAX_DNF_DISJUNCTS: usize = 65_536;

fn to_dnf(expr: &LiveExpr) -> LiveExpr {
    match expr {
        LiveExpr::And(operands) => {
            let mut items = Vec::with_capacity(operands.len());
            let mut total: usize = 1;
            for operand in operands {
                let normal = to_dnf(operand);
                match normal {
                    LiveExpr::And(nested) => items.extend(nested),
                    LiveExpr::Or(ref disjuncts) => {
                        total = total.saturating_mul(disjuncts.len());
                        assert!(
                            total <= MAX_DNF_DISJUNCTS,
                            "temporal formula exceeds maximum DNF size ({MAX_DNF_DISJUNCTS})"
                        );
                        items.push(normal);
                    }
                    other => items.push(other),
                }
            }
            if total == 1 {
                return LiveExpr::And(items);
            }
            let mut conjunctions: Vec<Vec<LiveExpr>> = vec![Vec::new(); total];
            let mut groups: usize = 1;
            let mut repeat = total;
            for item in items {
                if let LiveExpr::Or(disjuncts) = item {
                    let count = disjuncts.len();
                    repeat /= count;
                    let mut position = 0;
                    for _group in 0..groups {
                        for disjunct in &disjuncts {
                            for _copy in 0..repeat {
                                conjunctions[position].push(disjunct.clone());
                                position += 1;
                            }
                        }
                    }
                    groups *= count;
                } else {
                    for conjunction in &mut conjunctions {
                        conjunction.push(item.clone());
                    }
                }
            }
            LiveExpr::Or(conjunctions.into_iter().map(|conj| create_junction(true, conj)).collect())
        }
        LiveExpr::Or(operands) => {
            let mut infinitely_often = Vec::new();
            let mut disjuncts = Vec::new();
            for operand in operands {
                let normal = to_dnf(operand);
                let pieces = match normal {
                    LiveExpr::Or(nested) => nested,
                    single => vec![single],
                };
                for item in pieces {
                    if let Some(body) = get_infinitely_often_body(&item) {
                        infinitely_often.push(body.clone());
                    } else {
                        disjuncts.push(item);
                    }
                }
            }
            if !infinitely_often.is_empty() {
                let body = if infinitely_often.len() == 1 {
                    infinitely_often.remove(0)
                } else {
                    create_junction(false, infinitely_often)
                };
                disjuncts.push(LiveExpr::Always(Box::new(LiveExpr::Eventually(Box::new(body)))));
            }
            create_junction(false, disjuncts)
        }
        LiveExpr::Not(body) => {
            if body.is_atom() {
                expr.clone()
            } else {
                to_dnf(&negate(body))
            }
        }
        _ => expr.clone(),
    }
}

fn flatten_single_junctions(expr: &LiveExpr) -> LiveExpr {
    match expr {
        LiveExpr::And(operands) => {
            if operands.len() == 1 {
                flatten_single_junctions(&operands[0])
            } else {
                create_junction(true, operands.iter().map(flatten_single_junctions).collect())
            }
        }
        LiveExpr::Or(operands) => {
            if operands.len() == 1 {
                flatten_single_junctions(&operands[0])
            } else {
                create_junction(false, operands.iter().map(flatten_single_junctions).collect())
            }
        }
        LiveExpr::Not(body) => {
            if let LiveExpr::Not(inner) = body.as_ref() {
                flatten_single_junctions(inner)
            } else {
                LiveExpr::Not(Box::new(flatten_single_junctions(body)))
            }
        }
        LiveExpr::Always(body) => LiveExpr::Always(Box::new(flatten_single_junctions(body))),
        LiveExpr::Eventually(body) => {
            LiveExpr::Eventually(Box::new(flatten_single_junctions(body)))
        }
        LiveExpr::Next(body) => LiveExpr::Next(Box::new(flatten_single_junctions(body))),
        _ => expr.clone(),
    }
}

fn make_binary(expr: &LiveExpr) -> LiveExpr {
    match expr {
        LiveExpr::And(operands) => make_binary_junction(true, operands),
        LiveExpr::Or(operands) => make_binary_junction(false, operands),
        LiveExpr::Not(body) => LiveExpr::Not(Box::new(make_binary(body))),
        LiveExpr::Always(body) => LiveExpr::Always(Box::new(make_binary(body))),
        LiveExpr::Eventually(body) => LiveExpr::Eventually(Box::new(make_binary(body))),
        LiveExpr::Next(body) => LiveExpr::Next(Box::new(make_binary(body))),
        _ => expr.clone(),
    }
}

fn make_binary_junction(is_and: bool, operands: &[LiveExpr]) -> LiveExpr {
    if operands.len() == 1 {
        return make_binary(&operands[0]);
    }
    let mid = operands.len() / 2;
    let left = make_binary_junction(is_and, &operands[..mid]);
    let right = make_binary_junction(is_and, &operands[mid..]);
    if is_and { LiveExpr::And(vec![left, right]) } else { LiveExpr::Or(vec![left, right]) }
}

fn extract_promises(expr: &LiveExpr, promises: &mut Vec<LiveExpr>) {
    if matches!(expr, LiveExpr::Eventually(_)) && !promises.contains(expr) {
        promises.push(expr.clone());
    }
    match expr {
        LiveExpr::Not(body)
        | LiveExpr::Always(body)
        | LiveExpr::Eventually(body)
        | LiveExpr::Next(body) => extract_promises(body, promises),
        LiveExpr::And(operands) | LiveExpr::Or(operands) => {
            for operand in operands {
                extract_promises(operand, promises);
            }
        }
        LiveExpr::Bool(_)
        | LiveExpr::StatePred(_)
        | LiveExpr::ActionPred(_)
        | LiveExpr::FairAction(_)
        | LiveExpr::Enabled(_) => {}
    }
}

/// One node (particle) in an LTL tableau automaton.
#[derive(Clone, Debug)]
pub struct TableauNode {
    pub particle: Vec<LiveExpr>,
    pub successors: Vec<usize>,
    /// State-level consistency obligations (level <= `Variable`) checked on `s`.
    pub state_predicates: Vec<LiveExpr>,
    /// Action-level consistency obligations (level == `Action`, excluding `Next`) checked on `(s, t)`.
    pub action_predicates: Vec<LiveExpr>,
}

/// LTL tableau automaton whose first `initial_count` nodes are valid initial particles.
#[derive(Clone, Debug)]
pub struct Tableau {
    pub nodes: Vec<TableauNode>,
    pub initial_count: usize,
}

#[derive(Clone)]
struct ExpansionTriple {
    whole: LiveExpr,
    first: LiveExpr,
    second: LiveExpr,
    whole_id: usize,
    first_id: usize,
    second_id: usize,
}

#[derive(Clone)]
struct Particle {
    terms: Vec<LiveExpr>,
    bits: Vec<u64>,
}

fn has_bit(bits: &[u64], id: usize) -> bool {
    let word = id >> 6;
    word < bits.len() && ((bits[word] >> (id & 63)) & 1) == 1
}

fn set_bit(bits: &mut Vec<u64>, id: usize) {
    let word = id >> 6;
    if bits.len() <= word {
        bits.resize(word + 1, 0);
    }
    bits[word] |= 1u64 << (id & 63);
}

fn particle_key(particle: &Particle) -> Vec<u64> {
    let mut end = particle.bits.len();
    while end > 0 && particle.bits[end - 1] == 0 {
        end -= 1;
    }
    particle.bits[..end].to_vec()
}

fn get_positive_closure(terms: &[LiveExpr]) -> Vec<LiveExpr> {
    let mut pending: Vec<LiveExpr> = terms.to_vec();
    let mut closure = Vec::new();
    while let Some(term) = pending.pop() {
        match &term {
            LiveExpr::Not(body) => pending.push((**body).clone()),
            LiveExpr::Next(body) => {
                pending.push((**body).clone());
                closure.push(term);
            }
            LiveExpr::Always(body) | LiveExpr::Eventually(body) => {
                pending.push((**body).clone());
                closure.push(LiveExpr::Next(Box::new(term.clone())));
                closure.push(term);
            }
            LiveExpr::And(operands) | LiveExpr::Or(operands) => {
                for operand in operands {
                    pending.push(operand.clone());
                }
                closure.push(term);
            }
            LiveExpr::Bool(_)
            | LiveExpr::StatePred(_)
            | LiveExpr::ActionPred(_)
            | LiveExpr::FairAction(_)
            | LiveExpr::Enabled(_) => {
                closure.push(term);
            }
        }
    }
    closure
}

struct TermIdTable {
    ids: HashMap<LiveExpr, usize>,
}

impl TermIdTable {
    fn new() -> Self {
        Self { ids: HashMap::new() }
    }

    fn get_id(&mut self, term: &LiveExpr) -> usize {
        if let Some(&id) = self.ids.get(term) {
            return id;
        }
        let id = self.ids.len();
        self.ids.insert(term.clone(), id);
        id
    }
}

fn collect_triples(
    closure: &[LiveExpr],
    is_alpha: bool,
    table: &mut TermIdTable,
) -> Vec<ExpansionTriple> {
    let mut triples = Vec::new();
    let mut seen = HashSet::new();
    for term in closure {
        let pair = if is_alpha {
            match term {
                LiveExpr::Always(body) => {
                    Some(((**body).clone(), LiveExpr::Next(Box::new(term.clone()))))
                }
                LiveExpr::And(operands) if operands.len() == 2 => {
                    Some((operands[0].clone(), operands[1].clone()))
                }
                _ => None,
            }
        } else {
            match term {
                LiveExpr::Eventually(body) => {
                    Some(((**body).clone(), LiveExpr::Next(Box::new(term.clone()))))
                }
                LiveExpr::Or(operands) if operands.len() == 2 => {
                    Some((operands[0].clone(), operands[1].clone()))
                }
                _ => None,
            }
        };
        if let Some((first, second)) = pair {
            let whole_id = table.get_id(term);
            if seen.insert(whole_id) {
                let first_id = table.get_id(&first);
                let second_id = table.get_id(&second);
                triples.push(ExpansionTriple {
                    whole: term.clone(),
                    first,
                    second,
                    whole_id,
                    first_id,
                    second_id,
                });
            }
        }
    }
    triples
}

fn is_locally_consistent(particle: &Particle, table: &mut TermIdTable) -> bool {
    for term in &particle.terms {
        if matches!(term, LiveExpr::Bool(false)) {
            return false;
        }
        if let LiveExpr::Not(body) = term
            && body.is_literal_atom()
            && has_bit(&particle.bits, table.get_id(body))
        {
            return false;
        }
    }
    true
}

fn extend_particle(particle: &Particle, term: &LiveExpr, term_id: usize) -> Particle {
    let mut terms = particle.terms.clone();
    let mut bits = particle.bits.clone();
    terms.push(term.clone());
    set_bit(&mut bits, term_id);
    Particle { terms, bits }
}

fn union_particles(left: Vec<Particle>, right: Vec<Particle>) -> Vec<Particle> {
    let right_keys: HashSet<Vec<u64>> = right.iter().map(particle_key).collect();
    let mut merged: Vec<Particle> =
        left.into_iter().filter(|item| !right_keys.contains(&particle_key(item))).collect();
    merged.extend(right);
    merged
}

struct ClosureContext<'a> {
    alphas: &'a [ExpansionTriple],
    betas: &'a [ExpansionTriple],
    alpha_of: &'a HashMap<usize, usize>,
    beta_of: &'a HashMap<usize, usize>,
}

fn expand_particle(
    particle: Particle,
    ctx: &ClosureContext<'_>,
    table: &mut TermIdTable,
) -> Vec<Particle> {
    if !is_locally_consistent(&particle, table) {
        return Vec::new();
    }
    let initial_len = particle.terms.len();
    let mut expanded = particle;
    let mut index = 0;
    while index < expanded.terms.len() {
        let term_id = table.get_id(&expanded.terms[index]);
        if let Some(&alpha_idx) = ctx.alpha_of.get(&term_id) {
            let alpha = &ctx.alphas[alpha_idx];
            if !has_bit(&expanded.bits, alpha.first_id) {
                expanded.terms.push(alpha.first.clone());
                set_bit(&mut expanded.bits, alpha.first_id);
            }
            if !has_bit(&expanded.bits, alpha.second_id) {
                expanded.terms.push(alpha.second.clone());
                set_bit(&mut expanded.bits, alpha.second_id);
            }
        }
        index += 1;
    }

    let mut is_changed = true;
    while is_changed {
        is_changed = false;
        for alpha in ctx.alphas {
            if has_bit(&expanded.bits, alpha.first_id)
                && has_bit(&expanded.bits, alpha.second_id)
                && !has_bit(&expanded.bits, alpha.whole_id)
            {
                expanded.terms.push(alpha.whole.clone());
                set_bit(&mut expanded.bits, alpha.whole_id);
                is_changed = true;
            }
        }
    }

    if expanded.terms.len() > initial_len && !is_locally_consistent(&expanded, table) {
        return Vec::new();
    }
    expand_beta(expanded, ctx, table)
}

fn expand_beta(
    particle: Particle,
    ctx: &ClosureContext<'_>,
    table: &mut TermIdTable,
) -> Vec<Particle> {
    for term in &particle.terms {
        let term_id = table.get_id(term);
        if let Some(&beta_idx) = ctx.beta_of.get(&term_id) {
            let beta = &ctx.betas[beta_idx];
            if has_bit(&particle.bits, beta.first_id) || has_bit(&particle.bits, beta.second_id) {
                continue;
            }
            let left =
                expand_particle(extend_particle(&particle, &beta.first, beta.first_id), ctx, table);
            let right = expand_particle(
                extend_particle(&particle, &beta.second, beta.second_id),
                ctx,
                table,
            );
            return union_particles(left, right);
        }
    }
    for beta in ctx.betas {
        if (has_bit(&particle.bits, beta.first_id) || has_bit(&particle.bits, beta.second_id))
            && !has_bit(&particle.bits, beta.whole_id)
        {
            return expand_particle(
                extend_particle(&particle, &beta.whole, beta.whole_id),
                ctx,
                table,
            );
        }
    }
    vec![particle]
}

fn get_particle_closure(terms: &[LiveExpr], table: &mut TermIdTable) -> Vec<Particle> {
    let closure = get_positive_closure(terms);
    let alphas = collect_triples(&closure, true, table);
    let betas = collect_triples(&closure, false, table);
    let alpha_of: HashMap<usize, usize> =
        alphas.iter().enumerate().map(|(idx, triple)| (triple.whole_id, idx)).collect();
    let beta_of: HashMap<usize, usize> =
        betas.iter().enumerate().map(|(idx, triple)| (triple.whole_id, idx)).collect();
    let ctx =
        ClosureContext { alphas: &alphas, betas: &betas, alpha_of: &alpha_of, beta_of: &beta_of };
    let mut bits = Vec::new();
    for term in terms {
        let id = table.get_id(term);
        set_bit(&mut bits, id);
    }
    let initial = Particle { terms: terms.to_vec(), bits };
    expand_particle(initial, &ctx, table)
}

fn is_next_expr(expr: &LiveExpr) -> bool {
    match expr {
        LiveExpr::Next(_) => true,
        LiveExpr::Not(body) => is_next_expr(body),
        LiveExpr::And(items) | LiveExpr::Or(items) => items.iter().any(is_next_expr),
        _ => false,
    }
}

fn create_tableau_node(particle: Vec<LiveExpr>) -> TableauNode {
    let state_predicates: Vec<LiveExpr> =
        particle.iter().filter(|term| term.level() <= LiveLevel::Variable).cloned().collect();
    let action_predicates: Vec<LiveExpr> = particle
        .iter()
        .filter(|term| term.level() == LiveLevel::Action && !is_next_expr(term))
        .cloned()
        .collect();
    TableauNode { particle, successors: Vec::new(), state_predicates, action_predicates }
}

/// Builds the LTL tableau automaton for a normalized, binary `LiveExpr`.
pub fn build_tableau(formula: &LiveExpr) -> Tableau {
    let mut table = TermIdTable::new();
    let initial_particles = get_particle_closure(std::slice::from_ref(formula), &mut table);
    let mut nodes: Vec<TableauNode> = initial_particles
        .iter()
        .map(|particle| create_tableau_node(particle.terms.clone()))
        .collect();
    let initial_count = nodes.len();
    let mut indices: HashMap<Vec<u64>, usize> = HashMap::new();
    for (index, particle) in initial_particles.iter().enumerate() {
        indices.entry(particle_key(particle)).or_insert(index);
    }

    let mut index = 0;
    while index < nodes.len() {
        let implied: Vec<LiveExpr> =
            nodes[index]
                .particle
                .iter()
                .filter_map(|term| {
                    if let LiveExpr::Next(body) = term { Some((**body).clone()) } else { None }
                })
                .collect();
        let next_particles = get_particle_closure(&implied, &mut table);
        let mut successors = Vec::with_capacity(next_particles.len());
        for particle in next_particles {
            let key = particle_key(&particle);
            let target = if let Some(&existing) = indices.get(&key) {
                existing
            } else {
                let new_id = nodes.len();
                indices.insert(key, new_id);
                nodes.push(create_tableau_node(particle.terms));
                new_id
            };
            successors.push(target);
        }
        nodes[index].successors = successors;
        index += 1;
    }

    Tableau { nodes, initial_count }
}

/// One DNF error model specifying `<>[]` (edge filter) and `[]<>` (SCC acceptance) conditions.
#[derive(Clone, Debug)]
pub struct ErrorModel {
    /// Indices into `Solution::action_checks` that must hold on every edge in the accepting SCC.
    pub eventually_always: Vec<usize>,
    /// Indices into `Solution::state_checks` that must hold on at least one node in the SCC.
    pub infinitely_often_states: Vec<usize>,
    /// Indices into `Solution::action_checks` that must hold on at least one edge in the SCC.
    pub infinitely_often_actions: Vec<usize>,
}

/// A compiled liveness check branch (optional tableau + promise obligations + error models).
#[derive(Clone, Debug)]
pub struct Solution {
    pub tableau: Option<Tableau>,
    pub promises: Vec<LiveExpr>,
    pub state_checks: Vec<LiveExpr>,
    pub action_checks: Vec<LiveExpr>,
    pub models: Vec<ErrorModel>,
    /// Flat matrix `fulfillments[tableau_node * promises.len() + promise_idx]`.
    pub fulfillments: Vec<bool>,
}

impl Solution {
    /// Returns whether `tableau_node` fulfills `promise_idx`.
    pub fn is_promise_fulfilled(&self, tableau_node: usize, promise_idx: usize) -> bool {
        let count = self.promises.len();
        if count == 0 {
            return true;
        }
        self.fulfillments[tableau_node * count + promise_idx]
    }
}

struct Classification {
    eventually_always: Vec<LiveExpr>,
    infinitely_often_states: Vec<LiveExpr>,
    infinitely_often_actions: Vec<LiveExpr>,
    formulas: Vec<LiveExpr>,
}

struct SolutionGroup {
    formula: Option<LiveExpr>,
    classifications: Vec<Classification>,
}

fn classify(expr: &LiveExpr, out: &mut Classification) {
    if let LiveExpr::Eventually(inner) = expr
        && let LiveExpr::Always(body) = inner.as_ref()
        && body.level() < LiveLevel::Temporal
    {
        out.eventually_always.push((**body).clone());
        return;
    }
    if let Some(body) = get_infinitely_often_body(expr) {
        let level = body.level();
        if level <= LiveLevel::Variable {
            out.infinitely_often_states.push(body.clone());
            return;
        }
        if level == LiveLevel::Action {
            out.infinitely_often_actions.push(body.clone());
            return;
        }
    }
    out.formulas.push(expr.clone());
}

fn add_to_bin(bin: &mut Vec<LiveExpr>, expr: &LiveExpr) -> usize {
    if let Some(pos) = bin.iter().position(|item| item == expr) {
        return pos;
    }
    bin.push(expr.clone());
    bin.len() - 1
}

fn is_fulfilling(particle: &[LiveExpr], promise: &LiveExpr) -> bool {
    if !particle.contains(promise) {
        return true;
    }
    if let LiveExpr::Eventually(body) = promise { particle.contains(body.as_ref()) } else { true }
}

/// Compiles a negated temporal formula into DNF `Solution` groups with tableaux and error models.
pub fn build_solutions(negated_formula: &Formula) -> Vec<Solution> {
    let nnf = to_nnf(negated_formula);
    let normal = to_dnf(&nnf);
    if matches!(normal, LiveExpr::Bool(false)) {
        return Vec::new();
    }
    let disjuncts = match normal {
        LiveExpr::Or(items) => items,
        single => vec![single],
    };

    let mut groups: Vec<SolutionGroup> = Vec::new();
    for disjunct in disjuncts {
        let flattened = flatten_single_junctions(&disjunct);
        let mut classification = Classification {
            eventually_always: Vec::new(),
            infinitely_often_states: Vec::new(),
            infinitely_often_actions: Vec::new(),
            formulas: Vec::new(),
        };
        let conjuncts = match flattened {
            LiveExpr::And(items) => items,
            single => vec![single],
        };
        for conjunct in &conjuncts {
            classify(conjunct, &mut classification);
        }
        let temporal = match classification.formulas.len() {
            0 => None,
            1 => Some(classification.formulas[0].clone()),
            _ => Some(create_junction(true, classification.formulas.clone())),
        };
        if let Some(existing) = groups.iter_mut().find(|group| group.formula == temporal) {
            existing.classifications.push(classification);
        } else {
            groups.push(SolutionGroup { formula: temporal, classifications: vec![classification] });
        }
    }

    groups
        .into_iter()
        .map(|group| {
            let binary = group.formula.as_ref().map(make_binary);
            let mut promises = Vec::new();
            if let Some(ref bin_expr) = binary {
                extract_promises(bin_expr, &mut promises);
            }
            let tableau = binary.as_ref().map(build_tableau);
            let mut state_checks = Vec::new();
            let mut action_checks = Vec::new();
            let models = group
                .classifications
                .into_iter()
                .map(|classification| ErrorModel {
                    infinitely_often_actions: classification
                        .infinitely_often_actions
                        .iter()
                        .map(|check| add_to_bin(&mut action_checks, check))
                        .collect(),
                    infinitely_often_states: classification
                        .infinitely_often_states
                        .iter()
                        .map(|check| add_to_bin(&mut state_checks, check))
                        .collect(),
                    eventually_always: classification
                        .eventually_always
                        .iter()
                        .map(|check| add_to_bin(&mut action_checks, check))
                        .collect(),
                })
                .collect();

            let fulfillments = if let Some(ref tab) = tableau {
                let mut table = Vec::with_capacity(tab.nodes.len() * promises.len());
                for node in &tab.nodes {
                    for promise in &promises {
                        table.push(is_fulfilling(&node.particle, promise));
                    }
                }
                table
            } else {
                Vec::new()
            };

            Solution { tableau, promises, state_checks, action_checks, models, fulfillments }
        })
        .collect()
}
