use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::formula::{Formula, Term};
use crate::obligation::{Model, ModelValue, Obligation, ProofVerdict};

const MAX_BRANCH_STEPS: usize = 2000;
const MAX_GAMMA_INSTANTIATIONS: usize = 8;

pub fn prove(obligation: &Obligation) -> ProofVerdict {
    if obligation.contains_temporal() {
        return ProofVerdict::Unknown {
            reason: "tableau backend does not handle temporal operators".to_string(),
        };
    }
    if obligation.contains_arithmetic() {
        return ProofVerdict::Unknown {
            reason: "tableau backend delegates arithmetic to smt".to_string(),
        };
    }

    let initial = obligation.negated_conjunction();
    let mut state =
        TableauState { fresh_counter: 0, steps: 0, hit_limit: false, used_gamma: false };

    let branch = Branch::from_formulas(initial);
    match state.close_branch(branch) {
        BranchOutcome::Closed => ProofVerdict::Proved { backend: "tableau".to_string() },
        BranchOutcome::Open(model) => {
            if state.hit_limit
                || state.used_gamma
                || obligation.contains_quantifiers()
                || obligation_contains_set_relations(obligation)
            {
                ProofVerdict::Unknown {
                    reason: "tableau branch open with quantifiers, set theory, or bound reached"
                        .to_string(),
                }
            } else {
                ProofVerdict::Counterexample { model }
            }
        }
        BranchOutcome::Incomplete(reason) => ProofVerdict::Unknown { reason },
    }
}

fn obligation_contains_set_relations(obligation: &Obligation) -> bool {
    formula_contains_set_relations(&obligation.goal)
        || obligation.hypotheses.iter().any(formula_contains_set_relations)
}

fn formula_contains_set_relations(formula: &Formula) -> bool {
    match formula {
        Formula::Mem(_, _) | Formula::SubsetEq(_, _) => true,
        Formula::True
        | Formula::False
        | Formula::Atom(_)
        | Formula::Eq(_, _)
        | Formula::Neq(_, _)
        | Formula::Lt(_, _)
        | Formula::Le(_, _) => false,
        Formula::Not(inner)
        | Formula::Always(inner)
        | Formula::Eventually(inner)
        | Formula::Forall { body: inner, .. }
        | Formula::Exists { body: inner, .. } => formula_contains_set_relations(inner),
        Formula::And(items) | Formula::Or(items) => {
            items.iter().any(formula_contains_set_relations)
        }
        Formula::Implies(lhs, rhs) | Formula::Iff(lhs, rhs) => {
            formula_contains_set_relations(lhs) || formula_contains_set_relations(rhs)
        }
    }
}

enum BranchOutcome {
    Closed,
    Open(Model),
    Incomplete(String),
}

#[derive(Debug, Clone)]
struct GammaEntry {
    var: String,
    body: Formula,
    instantiated_terms: BTreeSet<Term>,
    count: usize,
}

#[derive(Debug, Clone)]
struct Branch {
    pending: Vec<Formula>,
    seen: BTreeSet<Formula>,
    pos_literals: BTreeSet<Formula>,
    neg_literals: BTreeSet<Formula>,
    gammas: Vec<GammaEntry>,
    ground_terms: BTreeSet<Term>,
}

impl Branch {
    fn from_formulas(formulas: Vec<Formula>) -> Self {
        let mut branch = Self {
            pending: Vec::new(),
            seen: BTreeSet::new(),
            pos_literals: BTreeSet::new(),
            neg_literals: BTreeSet::new(),
            gammas: Vec::new(),
            ground_terms: BTreeSet::new(),
        };
        for formula in formulas {
            branch.add_formula(formula);
        }
        branch
    }

    fn add_formula(&mut self, formula: Formula) {
        collect_ground_terms(&formula, &mut self.ground_terms);
        if self.seen.insert(formula.clone()) {
            self.pending.push(formula);
        }
    }

    fn is_closed(&self) -> bool {
        if self.pos_literals.contains(&Formula::False) || self.neg_literals.contains(&Formula::True)
        {
            return true;
        }
        for pos in &self.pos_literals {
            if self.neg_literals.contains(pos) {
                return true;
            }
            // Check unification-based closure for meta-variables
            for neg in &self.neg_literals {
                if unify_formulas(pos, neg).is_some() {
                    return true;
                }
            }
        }
        for neg in &self.neg_literals {
            if let Formula::Eq(lhs, rhs) = neg
                && (lhs == rhs || unify_terms(lhs, rhs).is_some())
            {
                return true;
            }
        }
        self.check_ground_equality_contradiction()
    }

    fn check_ground_equality_contradiction(&self) -> bool {
        let eqs: Vec<(&Term, &Term)> = self
            .pos_literals
            .iter()
            .filter_map(|lit| match lit {
                Formula::Eq(lhs, rhs) => Some((lhs, rhs)),
                _ => None,
            })
            .collect();
        if eqs.is_empty() {
            return false;
        }

        let (terms, term_ids, parent) = self.build_congruence_classes(&eqs);

        for idx_a in 0..terms.len() {
            for idx_b in (idx_a + 1)..terms.len() {
                if are_distinct_constants(&terms[idx_a], &terms[idx_b])
                    && uf_find(&parent, idx_a) == uf_find(&parent, idx_b)
                {
                    return true;
                }
            }
        }

        for lit in &self.neg_literals {
            if let Formula::Eq(lhs, rhs) = lit
                && uf_find(&parent, term_ids[lhs]) == uf_find(&parent, term_ids[rhs])
            {
                return true;
            }
        }

        for pos in &self.pos_literals {
            if let Formula::Mem(elem_p, set_p) = pos {
                for neg in &self.neg_literals {
                    if let Formula::Mem(elem_n, set_n) = neg
                        && uf_find(&parent, term_ids[elem_p]) == uf_find(&parent, term_ids[elem_n])
                        && uf_find(&parent, term_ids[set_p]) == uf_find(&parent, term_ids[set_n])
                    {
                        return true;
                    }
                }
            }
        }

        false
    }

    fn build_congruence_classes(
        &self,
        eqs: &[(&Term, &Term)],
    ) -> (Vec<Term>, HashMap<Term, usize>, Vec<usize>) {
        let mut term_ids: HashMap<Term, usize> = HashMap::new();
        let mut terms: Vec<Term> = Vec::new();
        let mut get_id = |term: &Term| -> usize {
            if let Some(&id) = term_ids.get(term) {
                return id;
            }
            let id = terms.len();
            terms.push(term.clone());
            term_ids.insert(term.clone(), id);
            id
        };

        for &(lhs, rhs) in eqs {
            get_id(lhs);
            get_id(rhs);
        }
        for lit in self.neg_literals.iter().chain(self.pos_literals.iter()) {
            match lit {
                Formula::Eq(lhs, rhs) | Formula::Mem(lhs, rhs) => {
                    get_id(lhs);
                    get_id(rhs);
                }
                _ => {}
            }
        }

        let mut parent: Vec<usize> = (0..terms.len()).collect();
        for &(lhs, rhs) in eqs {
            let root_a = uf_find(&parent, term_ids[lhs]);
            let root_b = uf_find(&parent, term_ids[rhs]);
            if root_a != root_b {
                parent[root_a] = root_b;
            }
        }

        loop {
            let mut changed = false;
            for idx_a in 0..terms.len() {
                for idx_b in (idx_a + 1)..terms.len() {
                    if uf_find(&parent, idx_a) == uf_find(&parent, idx_b) {
                        continue;
                    }
                    if terms_congruent(&terms[idx_a], &terms[idx_b], &term_ids, &parent) {
                        let root_a = uf_find(&parent, idx_a);
                        let root_b = uf_find(&parent, idx_b);
                        parent[root_a] = root_b;
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }

        (terms, term_ids, parent)
    }

    fn has_incomplete_theory_literals(&self) -> bool {
        self.pos_literals.iter().chain(self.neg_literals.iter()).any(|lit| match lit {
            Formula::Eq(lhs, rhs) | Formula::Neq(lhs, rhs) | Formula::Mem(lhs, rhs) => {
                term_contains_set_expr(lhs)
                    || term_contains_set_expr(rhs)
                    || lhs.contains_arithmetic()
                    || rhs.contains_arithmetic()
            }
            Formula::Lt(_, _) | Formula::Le(_, _) | Formula::SubsetEq(_, _) => true,
            _ => false,
        })
    }

    fn extract_model(&self) -> Model {
        let mut model = Model::new();
        for lit in &self.pos_literals {
            if let Formula::Atom(name) = lit {
                model.insert(name.clone(), ModelValue::Bool(true));
            }
        }
        for lit in &self.neg_literals {
            if let Formula::Atom(name) = lit {
                model.insert(name.clone(), ModelValue::Bool(false));
            }
        }
        model
    }
}

struct TableauState {
    fresh_counter: usize,
    steps: usize,
    hit_limit: bool,
    used_gamma: bool,
}

impl TableauState {
    fn fresh_skolem(&mut self, prefix: &str) -> Term {
        let id = self.fresh_counter;
        self.fresh_counter += 1;
        Term::var(format!("__tab_{prefix}_{id}"))
    }

    fn fresh_var_name(&mut self, prefix: &str) -> String {
        let id = self.fresh_counter;
        self.fresh_counter += 1;
        format!("__tab_{prefix}_{id}")
    }

    fn close_branch(&mut self, mut branch: Branch) -> BranchOutcome {
        loop {
            if branch.is_closed() {
                return BranchOutcome::Closed;
            }
            if self.steps >= MAX_BRANCH_STEPS {
                self.hit_limit = true;
                return BranchOutcome::Incomplete("tableau search budget reached".to_string());
            }
            self.steps += 1;

            let next_idx = branch
                .pending
                .iter()
                .position(|formula| !is_branching(formula))
                .or(if branch.pending.is_empty() { None } else { Some(0) });

            let Some(idx) = next_idx else {
                if self.try_instantiate_gamma(&mut branch) {
                    continue;
                }
                if branch.has_incomplete_theory_literals() {
                    return BranchOutcome::Incomplete(
                        "tableau open branch contains incomplete theory literals".to_string(),
                    );
                }
                return BranchOutcome::Open(branch.extract_model());
            };

            let formula = branch.pending.remove(idx);
            let step = match formula {
                Formula::Not(inner) => self.expand_negative(&mut branch, *inner),
                other => self.expand_positive(&mut branch, other),
            };
            if let Some(outcome) = step {
                return outcome;
            }
        }
    }

    fn expand_positive(&mut self, branch: &mut Branch, formula: Formula) -> Option<BranchOutcome> {
        match formula {
            Formula::True => {
                branch.pos_literals.insert(Formula::True);
            }
            Formula::False => {
                branch.pos_literals.insert(Formula::False);
                return Some(BranchOutcome::Closed);
            }
            Formula::Atom(_) | Formula::Eq(_, _) => {
                branch.pos_literals.insert(formula);
            }
            Formula::Neq(lhs, rhs) => {
                branch.add_formula(Formula::negate(Formula::eq(lhs, rhs)));
            }
            Formula::Mem(elem, set) => return expand_mem_positive(branch, elem, set),
            Formula::SubsetEq(lhs, rhs) => {
                if lhs != rhs {
                    let var_name = self.fresh_var_name("elem");
                    let var_term = Term::var(var_name.clone());
                    branch.add_formula(Formula::forall(
                        var_name,
                        Formula::implies(
                            Formula::mem(var_term.clone(), lhs),
                            Formula::mem(var_term, rhs),
                        ),
                    ));
                }
            }
            Formula::And(items) => {
                for item in items {
                    branch.add_formula(item);
                }
            }
            Formula::Or(items) => {
                if items.is_empty() {
                    return Some(BranchOutcome::Closed);
                }
                return Some(
                    self.split_branch(branch, items.into_iter().map(|item| vec![item]).collect()),
                );
            }
            Formula::Implies(lhs, rhs) => {
                return Some(
                    self.split_branch(branch, vec![vec![Formula::negate(*lhs)], vec![*rhs]]),
                );
            }
            Formula::Iff(lhs, rhs) => {
                return Some(self.split_branch(
                    branch,
                    vec![
                        vec![*lhs.clone(), *rhs.clone()],
                        vec![Formula::negate(*lhs), Formula::negate(*rhs)],
                    ],
                ));
            }
            Formula::Exists { var, body } => {
                let skolem = self.fresh_skolem("sk");
                branch.add_formula(body.subst(&var, &skolem));
            }
            Formula::Forall { var, body } => {
                self.used_gamma = true;
                branch.gammas.push(GammaEntry {
                    var,
                    body: *body,
                    instantiated_terms: BTreeSet::new(),
                    count: 0,
                });
            }
            Formula::Not(_)
            | Formula::Lt(_, _)
            | Formula::Le(_, _)
            | Formula::Always(_)
            | Formula::Eventually(_) => {
                return Some(BranchOutcome::Incomplete(
                    "tableau encountered unsupported operator".to_string(),
                ));
            }
        }
        None
    }

    fn expand_negative(&mut self, branch: &mut Branch, inner: Formula) -> Option<BranchOutcome> {
        match inner {
            Formula::True => {
                branch.neg_literals.insert(Formula::True);
                return Some(BranchOutcome::Closed);
            }
            Formula::False => {}
            Formula::Not(double_inner) => {
                branch.add_formula(*double_inner);
            }
            Formula::Atom(_) | Formula::Eq(_, _) => {
                branch.neg_literals.insert(inner);
            }
            Formula::Neq(lhs, rhs) => {
                branch.add_formula(Formula::eq(lhs, rhs));
            }
            Formula::Mem(elem, set) => return self.expand_mem_negative(branch, elem, set),
            Formula::SubsetEq(lhs, rhs) => {
                let skolem = self.fresh_skolem("sub");
                branch.add_formula(Formula::mem(skolem.clone(), lhs));
                branch.add_formula(Formula::negate(Formula::mem(skolem, rhs)));
            }
            Formula::And(items) => {
                if items.is_empty() {
                    return Some(BranchOutcome::Closed);
                }
                return Some(self.split_branch(
                    branch,
                    items.into_iter().map(|item| vec![Formula::negate(item)]).collect(),
                ));
            }
            Formula::Or(items) => {
                for item in items {
                    branch.add_formula(Formula::negate(item));
                }
            }
            Formula::Implies(lhs, rhs) => {
                branch.add_formula(*lhs);
                branch.add_formula(Formula::negate(*rhs));
            }
            Formula::Iff(lhs, rhs) => {
                return Some(self.split_branch(
                    branch,
                    vec![
                        vec![*lhs.clone(), Formula::negate(*rhs.clone())],
                        vec![Formula::negate(*lhs), *rhs],
                    ],
                ));
            }
            Formula::Forall { var, body } => {
                let skolem = self.fresh_skolem("sk");
                branch.add_formula(Formula::negate(body.subst(&var, &skolem)));
            }
            Formula::Exists { var, body } => {
                self.used_gamma = true;
                branch.gammas.push(GammaEntry {
                    var,
                    body: Formula::negate(*body),
                    instantiated_terms: BTreeSet::new(),
                    count: 0,
                });
            }
            Formula::Lt(_, _) | Formula::Le(_, _) | Formula::Always(_) | Formula::Eventually(_) => {
                return Some(BranchOutcome::Incomplete(
                    "tableau encountered unsupported operator".to_string(),
                ));
            }
        }
        None
    }

    fn expand_mem_negative(
        &mut self,
        branch: &mut Branch,
        elem: Term,
        set: Term,
    ) -> Option<BranchOutcome> {
        match set {
            Term::SetEnum(elements) => {
                for item in elements {
                    branch.add_formula(Formula::negate(Formula::eq(elem.clone(), item)));
                }
            }
            Term::SetUnion(lhs, rhs) => {
                branch.add_formula(Formula::negate(Formula::mem(elem.clone(), *lhs)));
                branch.add_formula(Formula::negate(Formula::mem(elem, *rhs)));
            }
            Term::SetInter(lhs, rhs) => {
                return Some(self.split_branch(
                    branch,
                    vec![
                        vec![Formula::negate(Formula::mem(elem.clone(), *lhs))],
                        vec![Formula::negate(Formula::mem(elem, *rhs))],
                    ],
                ));
            }
            Term::SetDiff(lhs, rhs) => {
                return Some(self.split_branch(
                    branch,
                    vec![
                        vec![Formula::negate(Formula::mem(elem.clone(), *lhs))],
                        vec![Formula::mem(elem, *rhs)],
                    ],
                ));
            }
            Term::Subset(inner_set) => {
                branch.add_formula(Formula::negate(Formula::subset_eq(elem, *inner_set)));
            }
            other => {
                branch.neg_literals.insert(Formula::Mem(elem, other));
            }
        }
        None
    }

    fn split_branch(&mut self, branch: &Branch, alternatives: Vec<Vec<Formula>>) -> BranchOutcome {
        for alternative in alternatives {
            let mut sub_branch = branch.clone();
            for formula in alternative {
                sub_branch.add_formula(formula);
            }
            match self.close_branch(sub_branch) {
                BranchOutcome::Closed => {}
                other => return other,
            }
        }
        BranchOutcome::Closed
    }

    fn try_instantiate_gamma(&mut self, branch: &mut Branch) -> bool {
        if branch.gammas.is_empty() {
            return false;
        }
        if branch.ground_terms.is_empty() {
            let witness = self.fresh_skolem("dom");
            branch.ground_terms.insert(witness);
        }

        let candidate_terms: Vec<Term> = branch.ground_terms.iter().cloned().collect();
        let mut instantiated_any = false;
        let mut new_formulas = Vec::new();

        for gamma in &mut branch.gammas {
            if gamma.count >= MAX_GAMMA_INSTANTIATIONS {
                self.hit_limit = true;
                continue;
            }
            for term in &candidate_terms {
                if gamma.count >= MAX_GAMMA_INSTANTIATIONS {
                    self.hit_limit = true;
                    break;
                }
                if gamma.instantiated_terms.insert(term.clone()) {
                    gamma.count += 1;
                    new_formulas.push(gamma.body.subst(&gamma.var, term));
                    instantiated_any = true;
                }
            }
        }

        for formula in new_formulas {
            branch.add_formula(formula);
        }
        instantiated_any
    }
}

fn expand_mem_positive(branch: &mut Branch, elem: Term, set: Term) -> Option<BranchOutcome> {
    match set {
        Term::SetEnum(elements) => {
            if elements.is_empty() {
                return Some(BranchOutcome::Closed);
            }
            branch.add_formula(Formula::or(
                elements.into_iter().map(|item| Formula::eq(elem.clone(), item)).collect(),
            ));
        }
        Term::SetUnion(lhs, rhs) => {
            branch.add_formula(Formula::or(vec![
                Formula::mem(elem.clone(), *lhs),
                Formula::mem(elem, *rhs),
            ]));
        }
        Term::SetInter(lhs, rhs) => {
            branch.add_formula(Formula::mem(elem.clone(), *lhs));
            branch.add_formula(Formula::mem(elem, *rhs));
        }
        Term::SetDiff(lhs, rhs) => {
            branch.add_formula(Formula::mem(elem.clone(), *lhs));
            branch.add_formula(Formula::negate(Formula::mem(elem, *rhs)));
        }
        Term::Subset(inner) => {
            branch.add_formula(Formula::subset_eq(elem, *inner));
        }
        other => {
            branch.pos_literals.insert(Formula::Mem(elem, other));
        }
    }
    None
}

fn are_distinct_constants(lhs: &Term, rhs: &Term) -> bool {
    matches!((lhs, rhs), (Term::Bool(a), Term::Bool(b)) if a != b)
        || matches!((lhs, rhs), (Term::Int(a), Term::Int(b)) if a != b)
}

fn term_contains_set_expr(term: &Term) -> bool {
    if term.is_set_expr() {
        return true;
    }
    match term {
        Term::Var(_) | Term::Int(_) | Term::Bool(_) => false,
        Term::App { args, .. } => args.iter().any(term_contains_set_expr),
        Term::Add(lhs, rhs) | Term::Sub(lhs, rhs) | Term::Mul(lhs, rhs) => {
            term_contains_set_expr(lhs) || term_contains_set_expr(rhs)
        }
        Term::SetEnum(_)
        | Term::SetUnion(_, _)
        | Term::SetInter(_, _)
        | Term::SetDiff(_, _)
        | Term::Subset(_) => true,
    }
}

fn uf_find(parents: &[usize], mut node: usize) -> usize {
    while parents[node] != node {
        node = parents[node];
    }
    node
}

fn terms_congruent(
    lhs: &Term,
    rhs: &Term,
    term_ids: &HashMap<Term, usize>,
    parent: &[usize],
) -> bool {
    let (Term::App { func: func_a, args: args_a }, Term::App { func: func_b, args: args_b }) =
        (lhs, rhs)
    else {
        return false;
    };
    func_a == func_b
        && args_a.len() == args_b.len()
        && args_a.iter().zip(args_b.iter()).all(|(arg_a, arg_b)| {
            arg_a == arg_b
                || term_ids
                    .get(arg_a)
                    .zip(term_ids.get(arg_b))
                    .is_some_and(|(&id_a, &id_b)| uf_find(parent, id_a) == uf_find(parent, id_b))
        })
}

fn is_branching(formula: &Formula) -> bool {
    match formula {
        Formula::Or(_) | Formula::Implies(_, _) | Formula::Iff(_, _) => true,
        Formula::Not(inner) => matches!(inner.as_ref(), Formula::And(_) | Formula::Iff(_, _)),
        _ => false,
    }
}

fn collect_ground_terms(formula: &Formula, out: &mut BTreeSet<Term>) {
    match formula {
        Formula::Eq(lhs, rhs)
        | Formula::Neq(lhs, rhs)
        | Formula::Lt(lhs, rhs)
        | Formula::Le(lhs, rhs)
        | Formula::Mem(lhs, rhs)
        | Formula::SubsetEq(lhs, rhs) => {
            collect_term_atoms(lhs, out);
            collect_term_atoms(rhs, out);
        }
        Formula::Not(inner) => collect_ground_terms(inner, out),
        Formula::And(items) | Formula::Or(items) => {
            for item in items {
                collect_ground_terms(item, out);
            }
        }
        Formula::Implies(lhs, rhs) | Formula::Iff(lhs, rhs) => {
            collect_ground_terms(lhs, out);
            collect_ground_terms(rhs, out);
        }
        Formula::True
        | Formula::False
        | Formula::Atom(_)
        | Formula::Forall { .. }
        | Formula::Exists { .. }
        | Formula::Always(_)
        | Formula::Eventually(_) => {}
    }
}

fn collect_term_atoms(term: &Term, out: &mut BTreeSet<Term>) {
    match term {
        Term::Var(_) | Term::Int(_) | Term::Bool(_) => {
            out.insert(term.clone());
        }
        Term::App { args, .. } => {
            out.insert(term.clone());
            for arg in args {
                collect_term_atoms(arg, out);
            }
        }
        Term::SetEnum(elements) => {
            for elem in elements {
                collect_term_atoms(elem, out);
            }
        }
        Term::Add(lhs, rhs)
        | Term::Sub(lhs, rhs)
        | Term::Mul(lhs, rhs)
        | Term::SetUnion(lhs, rhs)
        | Term::SetInter(lhs, rhs)
        | Term::SetDiff(lhs, rhs) => {
            collect_term_atoms(lhs, out);
            collect_term_atoms(rhs, out);
        }
        Term::Subset(inner) => collect_term_atoms(inner, out),
    }
}

// ---------- First-Order Robinson Unification (for meta-variables) ----------

fn is_meta_var(name: &str) -> bool {
    name.starts_with('?')
}

fn unify_formulas(lhs: &Formula, rhs: &Formula) -> Option<BTreeMap<String, Term>> {
    match (lhs, rhs) {
        (Formula::Atom(a), Formula::Atom(b)) if a == b => Some(BTreeMap::new()),
        (Formula::Eq(a1, a2), Formula::Eq(b1, b2))
        | (Formula::Mem(a1, a2), Formula::Mem(b1, b2)) => {
            let mut subst = BTreeMap::new();
            unify_terms_with_subst(a1, b1, &mut subst)?;
            unify_terms_with_subst(a2, b2, &mut subst)?;
            Some(subst)
        }
        _ => None,
    }
}

pub(crate) fn unify_terms(lhs: &Term, rhs: &Term) -> Option<BTreeMap<String, Term>> {
    let mut subst = BTreeMap::new();
    unify_terms_with_subst(lhs, rhs, &mut subst)?;
    Some(subst)
}

fn apply_subst(term: &Term, subst: &BTreeMap<String, Term>) -> Term {
    let mut current = term.clone();
    for (var, replacement) in subst {
        current = current.subst(var, replacement);
    }
    current
}

fn occurs(var: &str, term: &Term) -> bool {
    let mut vars = BTreeSet::new();
    term.collect_free_vars(&mut vars);
    vars.contains(var)
}

fn unify_terms_with_subst(
    lhs: &Term,
    rhs: &Term,
    subst: &mut BTreeMap<String, Term>,
) -> Option<()> {
    let left = apply_subst(lhs, subst);
    let right = apply_subst(rhs, subst);
    if left == right {
        return Some(());
    }
    match (left, right) {
        (Term::Var(name), other) if is_meta_var(&name) => {
            if occurs(&name, &other) {
                return None;
            }
            subst.insert(name, other);
            Some(())
        }
        (other, Term::Var(name)) if is_meta_var(&name) => {
            if occurs(&name, &other) {
                return None;
            }
            subst.insert(name, other);
            Some(())
        }
        (Term::App { func: func_a, args: args_a }, Term::App { func: func_b, args: args_b })
            if func_a == func_b && args_a.len() == args_b.len() =>
        {
            for (arg_a, arg_b) in args_a.iter().zip(args_b.iter()) {
                unify_terms_with_subst(arg_a, arg_b, subst)?;
            }
            Some(())
        }
        _ => None,
    }
}
