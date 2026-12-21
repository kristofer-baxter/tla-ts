use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::ops::{Add, Div, Mul, Neg, Sub};

use crate::formula::{Formula, Term};
use crate::obligation::{Model, ModelValue, Obligation, ProofVerdict};
use crate::sat::{Lit, SatResult, SatSolver};

const MAX_THEORY_ITERATIONS: usize = 2000;
const MAX_INT_SPLITS: usize = 64;
const MAX_COMBINATION_SPLITS: usize = 64;
const MAX_GROUND_TERMS: usize = 16;
const MAX_GROUND_INSTANCES: usize = 64;

#[derive(Default)]
struct TheoryBudgets {
    int_splits: usize,
    combo_splits: usize,
}

pub fn prove(obligation: &Obligation) -> ProofVerdict {
    if obligation.contains_temporal() {
        return ProofVerdict::Unknown {
            reason: "smt backend does not handle temporal operators".to_string(),
        };
    }

    let negated = obligation.negated_conjunction();
    if obligation.contains_quantifiers() {
        let instantiated = instantiate_quantifiers(&negated);
        return match solve_ground(&instantiated) {
            ProofVerdict::Proved { backend } => ProofVerdict::Proved { backend },
            ProofVerdict::Counterexample { .. } => ProofVerdict::Unknown {
                reason: "smt bounded quantifier instantiation did not find a proof".to_string(),
            },
            ProofVerdict::Unknown { reason } => ProofVerdict::Unknown { reason },
        };
    }

    solve_ground(&negated)
}

fn solve_ground(negated: &[Formula]) -> ProofVerdict {
    let expanded = expand_set_axioms(negated);

    let mut encoder = TseitinEncoder::new();
    for formula in &expanded {
        let lit = encoder.encode(formula);
        encoder.solver.add_clause(vec![lit]);
    }

    let mut budgets = TheoryBudgets::default();
    let mut euf = EufSolver::new();

    for _ in 0..MAX_THEORY_ITERATIONS {
        match encoder.solver.solve() {
            SatResult::Unsat => {
                return ProofVerdict::Proved { backend: "smt".to_string() };
            }
            SatResult::Sat(assignment) => {
                match check_theories(&mut encoder, &mut euf, &assignment, &mut budgets) {
                    TheoryOutcome::Lemma(lemma) => {
                        if !encoder.solver.add_clause(lemma) {
                            return ProofVerdict::Proved { backend: "smt".to_string() };
                        }
                    }
                    TheoryOutcome::Consistent => {
                        let model = extract_model(&encoder, &assignment);
                        return ProofVerdict::Counterexample { model };
                    }
                    TheoryOutcome::Unknown(reason) => {
                        return ProofVerdict::Unknown { reason };
                    }
                }
            }
        }
    }

    ProofVerdict::Unknown { reason: "smt theory iteration limit reached".to_string() }
}

// ---------- Bounded Ground Instantiation for Quantifiers ----------

struct QuantifierFlattener {
    avoid: BTreeSet<String>,
    skolem_counter: usize,
    ground_formulas: Vec<Formula>,
    universals: Vec<(Vec<String>, Formula)>,
}

impl QuantifierFlattener {
    fn new(formulas: &[Formula]) -> Self {
        let mut avoid = BTreeSet::new();
        for formula in formulas {
            formula.collect_free_vars(&mut avoid);
        }
        Self { avoid, skolem_counter: 0, ground_formulas: Vec::new(), universals: Vec::new() }
    }

    fn fresh_skolem(&mut self) -> Term {
        loop {
            let candidate = format!("__sk_q_{}", self.skolem_counter);
            self.skolem_counter += 1;
            if self.avoid.insert(candidate.clone()) {
                return Term::var(candidate);
            }
        }
    }

    fn flatten(&mut self, formula: &Formula, positive: bool) {
        if positive {
            match formula {
                Formula::And(items) => {
                    for item in items {
                        self.flatten(item, true);
                    }
                }
                Formula::Not(inner) => self.flatten(inner, false),
                Formula::Exists { var, body } => {
                    let skolem = self.fresh_skolem();
                    self.flatten(&body.subst(var, &skolem), true);
                }
                Formula::Forall { .. } => {
                    self.universals.push(peel_universals(formula, true));
                }
                other if !other.contains_quantifiers() => {
                    self.ground_formulas.push(other.clone());
                }
                _ => {}
            }
        } else {
            match formula {
                Formula::Or(items) => {
                    for item in items {
                        self.flatten(item, false);
                    }
                }
                Formula::Implies(lhs, rhs) => {
                    self.flatten(lhs, true);
                    self.flatten(rhs, false);
                }
                Formula::Not(inner) => self.flatten(inner, true),
                Formula::Forall { var, body } => {
                    let skolem = self.fresh_skolem();
                    self.flatten(&body.subst(var, &skolem), false);
                }
                Formula::Exists { .. } => {
                    self.universals.push(peel_universals(formula, false));
                }
                other if !other.contains_quantifiers() => {
                    self.ground_formulas.push(Formula::negate(other.clone()));
                }
                _ => {}
            }
        }
    }
}

fn instantiate_quantifiers(formulas: &[Formula]) -> Vec<Formula> {
    let mut flattener = QuantifierFlattener::new(formulas);
    for formula in formulas {
        flattener.flatten(formula, true);
    }

    let mut ground_terms = BTreeSet::new();
    for formula in &flattener.ground_formulas {
        collect_ground_terms_from_formula(formula, &mut ground_terms);
    }
    if ground_terms.is_empty() {
        ground_terms.insert(Term::int(0));
    }
    let term_pool: Vec<Term> = ground_terms.into_iter().take(MAX_GROUND_TERMS).collect();

    let mut instances = 0usize;
    for (vars, body) in flattener.universals {
        if instances >= MAX_GROUND_INSTANCES {
            break;
        }
        match vars.as_slice() {
            [var_a] => {
                for term in &term_pool {
                    if instances >= MAX_GROUND_INSTANCES {
                        break;
                    }
                    let inst = body.subst(var_a, term);
                    if !inst.contains_quantifiers() {
                        flattener.ground_formulas.push(inst);
                        instances += 1;
                    }
                }
            }
            [var_a, var_b] => {
                'outer: for term_a in &term_pool {
                    for term_b in &term_pool {
                        if instances >= MAX_GROUND_INSTANCES {
                            break 'outer;
                        }
                        let inst = body.subst(var_a, term_a).subst(var_b, term_b);
                        if !inst.contains_quantifiers() {
                            flattener.ground_formulas.push(inst);
                            instances += 1;
                        }
                    }
                }
            }
            many => {
                for term in &term_pool {
                    if instances >= MAX_GROUND_INSTANCES {
                        break;
                    }
                    let mut inst = body.clone();
                    for var in many {
                        inst = inst.subst(var, term);
                    }
                    if !inst.contains_quantifiers() {
                        flattener.ground_formulas.push(inst);
                        instances += 1;
                    }
                }
            }
        }
    }

    flattener.ground_formulas
}

fn peel_universals(mut formula: &Formula, mut positive: bool) -> (Vec<String>, Formula) {
    let mut vars = Vec::new();
    loop {
        if positive {
            match formula {
                Formula::Forall { var, body } => {
                    vars.push(var.clone());
                    formula = body;
                }
                Formula::Not(inner) => {
                    positive = false;
                    formula = inner;
                }
                _ => break,
            }
        } else {
            match formula {
                Formula::Exists { var, body } => {
                    vars.push(var.clone());
                    formula = body;
                }
                Formula::Not(inner) => {
                    positive = true;
                    formula = inner;
                }
                _ => break,
            }
        }
    }
    let body = if positive { formula.clone() } else { Formula::negate(formula.clone()) };
    (vars, body)
}

fn collect_ground_terms_from_formula(formula: &Formula, out: &mut BTreeSet<Term>) {
    if out.len() >= MAX_GROUND_TERMS {
        return;
    }
    match formula {
        Formula::Eq(lhs, rhs)
        | Formula::Neq(lhs, rhs)
        | Formula::Lt(lhs, rhs)
        | Formula::Le(lhs, rhs)
        | Formula::Mem(lhs, rhs)
        | Formula::SubsetEq(lhs, rhs) => {
            collect_ground_terms_from_term(lhs, out);
            collect_ground_terms_from_term(rhs, out);
        }
        Formula::Not(inner) | Formula::Always(inner) | Formula::Eventually(inner) => {
            collect_ground_terms_from_formula(inner, out);
        }
        Formula::And(items) | Formula::Or(items) => {
            for item in items {
                collect_ground_terms_from_formula(item, out);
            }
        }
        Formula::Implies(lhs, rhs) | Formula::Iff(lhs, rhs) => {
            collect_ground_terms_from_formula(lhs, out);
            collect_ground_terms_from_formula(rhs, out);
        }
        Formula::True
        | Formula::False
        | Formula::Atom(_)
        | Formula::Forall { .. }
        | Formula::Exists { .. } => {}
    }
}

fn collect_ground_terms_from_term(term: &Term, out: &mut BTreeSet<Term>) {
    if out.len() >= MAX_GROUND_TERMS {
        return;
    }
    match term {
        Term::Var(_) | Term::Int(_) => {
            out.insert(term.clone());
        }
        Term::App { args, .. } => {
            out.insert(term.clone());
            for arg in args {
                collect_ground_terms_from_term(arg, out);
            }
        }
        Term::Add(lhs, rhs)
        | Term::Sub(lhs, rhs)
        | Term::Mul(lhs, rhs)
        | Term::SetUnion(lhs, rhs)
        | Term::SetInter(lhs, rhs)
        | Term::SetDiff(lhs, rhs) => {
            collect_ground_terms_from_term(lhs, out);
            collect_ground_terms_from_term(rhs, out);
        }
        Term::SetEnum(elements) => {
            for elem in elements {
                collect_ground_terms_from_term(elem, out);
            }
        }
        Term::Subset(inner) => collect_ground_terms_from_term(inner, out),
        Term::Bool(_) => {}
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum TheoryAtom {
    BoolAtom(String),
    Eq(Term, Term),
    Lt(Term, Term),
    Le(Term, Term),
    Mem(Term, Term),
    SubsetEq(Term, Term),
}

struct TseitinEncoder {
    solver: SatSolver,
    atom_to_var: HashMap<TheoryAtom, u32>,
    atoms: Vec<(u32, TheoryAtom)>,
    true_var: u32,
}

impl TseitinEncoder {
    fn new() -> Self {
        let mut solver = SatSolver::new();
        let true_var = solver.new_var();
        solver.add_clause(vec![Lit::pos(true_var)]);
        Self { solver, atom_to_var: HashMap::new(), atoms: Vec::new(), true_var }
    }

    fn intern_atom(&mut self, atom: TheoryAtom) -> u32 {
        if let Some(&var) = self.atom_to_var.get(&atom) {
            return var;
        }
        let var = self.solver.new_var();
        self.atom_to_var.insert(atom.clone(), var);
        self.atoms.push((var, atom));
        var
    }

    fn encode(&mut self, formula: &Formula) -> Lit {
        match formula {
            Formula::True => Lit::pos(self.true_var),
            Formula::False => Lit::neg(self.true_var),
            Formula::Atom(name) => Lit::pos(self.intern_atom(TheoryAtom::BoolAtom(name.clone()))),
            Formula::Eq(lhs, rhs) => {
                if lhs == rhs {
                    return Lit::pos(self.true_var);
                }
                let (first, second) = canonical_pair(lhs, rhs);
                Lit::pos(self.intern_atom(TheoryAtom::Eq(first, second)))
            }
            Formula::Neq(lhs, rhs) => {
                if lhs == rhs {
                    return Lit::neg(self.true_var);
                }
                let (first, second) = canonical_pair(lhs, rhs);
                Lit::neg(self.intern_atom(TheoryAtom::Eq(first, second)))
            }
            Formula::Lt(lhs, rhs) => {
                Lit::pos(self.intern_atom(TheoryAtom::Lt(lhs.clone(), rhs.clone())))
            }
            Formula::Le(lhs, rhs) => {
                Lit::pos(self.intern_atom(TheoryAtom::Le(lhs.clone(), rhs.clone())))
            }
            Formula::Mem(elem, set) => {
                Lit::pos(self.intern_atom(TheoryAtom::Mem(elem.clone(), set.clone())))
            }
            Formula::SubsetEq(lhs, rhs) => {
                if lhs == rhs {
                    return Lit::pos(self.true_var);
                }
                Lit::pos(self.intern_atom(TheoryAtom::SubsetEq(lhs.clone(), rhs.clone())))
            }
            Formula::Not(inner) => self.encode(inner).negate(),
            Formula::And(items) => {
                if items.is_empty() {
                    return Lit::pos(self.true_var);
                }
                if items.len() == 1 {
                    return self.encode(&items[0]);
                }
                let child_lits: Vec<Lit> = items.iter().map(|item| self.encode(item)).collect();
                let fresh = Lit::pos(self.solver.new_var());
                let mut back_clause = Vec::with_capacity(child_lits.len() + 1);
                back_clause.push(fresh);
                for &child in &child_lits {
                    self.solver.add_clause(vec![fresh.negate(), child]);
                    back_clause.push(child.negate());
                }
                self.solver.add_clause(back_clause);
                fresh
            }
            Formula::Or(items) => {
                if items.is_empty() {
                    return Lit::neg(self.true_var);
                }
                if items.len() == 1 {
                    return self.encode(&items[0]);
                }
                let child_lits: Vec<Lit> = items.iter().map(|item| self.encode(item)).collect();
                let fresh = Lit::pos(self.solver.new_var());
                let mut forward_clause = Vec::with_capacity(child_lits.len() + 1);
                forward_clause.push(fresh.negate());
                for &child in &child_lits {
                    self.solver.add_clause(vec![fresh, child.negate()]);
                    forward_clause.push(child);
                }
                self.solver.add_clause(forward_clause);
                fresh
            }
            Formula::Implies(lhs, rhs) => {
                let left = self.encode(lhs);
                let right = self.encode(rhs);
                let fresh = Lit::pos(self.solver.new_var());
                self.solver.add_clause(vec![fresh.negate(), left.negate(), right]);
                self.solver.add_clause(vec![fresh, left]);
                self.solver.add_clause(vec![fresh, right.negate()]);
                fresh
            }
            Formula::Iff(lhs, rhs) => {
                let left = self.encode(lhs);
                let right = self.encode(rhs);
                let fresh = Lit::pos(self.solver.new_var());
                self.solver.add_clause(vec![fresh.negate(), left.negate(), right]);
                self.solver.add_clause(vec![fresh.negate(), left, right.negate()]);
                self.solver.add_clause(vec![fresh, left, right]);
                self.solver.add_clause(vec![fresh, left.negate(), right.negate()]);
                fresh
            }
            Formula::Forall { .. }
            | Formula::Exists { .. }
            | Formula::Always(_)
            | Formula::Eventually(_) => Lit::pos(self.solver.new_var()),
        }
    }
}

fn canonical_pair(lhs: &Term, rhs: &Term) -> (Term, Term) {
    if lhs <= rhs { (lhs.clone(), rhs.clone()) } else { (rhs.clone(), lhs.clone()) }
}

// ---------- Sound TLA+ Set Axiom Expansion ----------

fn expand_set_axioms(formulas: &[Formula]) -> Vec<Formula> {
    let mut set_vars = BTreeSet::new();
    for formula in formulas {
        collect_set_terms(formula, &mut set_vars);
    }

    let mut rewritten: Vec<Formula> =
        formulas.iter().map(|formula| rewrite_set_formula(formula, &set_vars)).collect();

    let mut subset_pairs: BTreeSet<(Term, Term)> = BTreeSet::new();
    let mut elem_terms: BTreeSet<Term> = BTreeSet::new();
    for formula in &rewritten {
        collect_subset_and_elements(formula, &mut subset_pairs, &mut elem_terms);
    }

    let mut axioms = Vec::new();
    for (idx, (lhs, rhs)) in subset_pairs.iter().enumerate() {
        let witness = Term::var(format!("__sk_sub_{idx}"));
        elem_terms.insert(witness.clone());
        let not_subset = Formula::negate(Formula::subset_eq(lhs.clone(), rhs.clone()));
        let witness_formula = Formula::and(vec![
            rewrite_mem(&witness, lhs),
            Formula::negate(rewrite_mem(&witness, rhs)),
        ]);
        axioms.push(Formula::implies(not_subset, witness_formula));
    }

    if elem_terms.is_empty() && !subset_pairs.is_empty() {
        elem_terms.insert(Term::var("__sk_elem_0"));
    }

    for (lhs, rhs) in &subset_pairs {
        for elem in &elem_terms {
            let sub = Formula::subset_eq(lhs.clone(), rhs.clone());
            let impl_mem = Formula::implies(rewrite_mem(elem, lhs), rewrite_mem(elem, rhs));
            axioms.push(Formula::implies(sub, impl_mem));
        }
    }

    rewritten.extend(axioms);
    rewritten
}

fn collect_set_terms(formula: &Formula, set_vars: &mut BTreeSet<Term>) {
    match formula {
        Formula::Mem(_, set) => {
            set_vars.insert(set.clone());
            collect_nested_set_terms(set, set_vars);
        }
        Formula::SubsetEq(lhs, rhs) => {
            set_vars.insert(lhs.clone());
            set_vars.insert(rhs.clone());
            collect_nested_set_terms(lhs, set_vars);
            collect_nested_set_terms(rhs, set_vars);
        }
        Formula::Eq(lhs, rhs) | Formula::Neq(lhs, rhs) => {
            if lhs.is_set_expr() || rhs.is_set_expr() {
                set_vars.insert(lhs.clone());
                set_vars.insert(rhs.clone());
            }
            collect_nested_set_terms(lhs, set_vars);
            collect_nested_set_terms(rhs, set_vars);
        }
        Formula::Not(inner) => collect_set_terms(inner, set_vars),
        Formula::And(items) | Formula::Or(items) => {
            for item in items {
                collect_set_terms(item, set_vars);
            }
        }
        Formula::Implies(lhs, rhs) | Formula::Iff(lhs, rhs) => {
            collect_set_terms(lhs, set_vars);
            collect_set_terms(rhs, set_vars);
        }
        Formula::True
        | Formula::False
        | Formula::Atom(_)
        | Formula::Lt(_, _)
        | Formula::Le(_, _)
        | Formula::Forall { .. }
        | Formula::Exists { .. }
        | Formula::Always(_)
        | Formula::Eventually(_) => {}
    }
}

fn collect_nested_set_terms(term: &Term, set_vars: &mut BTreeSet<Term>) {
    match term {
        Term::SetUnion(lhs, rhs) | Term::SetInter(lhs, rhs) | Term::SetDiff(lhs, rhs) => {
            set_vars.insert(lhs.as_ref().clone());
            set_vars.insert(rhs.as_ref().clone());
            collect_nested_set_terms(lhs, set_vars);
            collect_nested_set_terms(rhs, set_vars);
        }
        Term::Subset(inner) => {
            set_vars.insert(inner.as_ref().clone());
            collect_nested_set_terms(inner, set_vars);
        }
        _ => {}
    }
}

fn rewrite_mem(elem: &Term, set: &Term) -> Formula {
    match set {
        Term::SetEnum(elements) => {
            if elements.is_empty() {
                Formula::False
            } else {
                Formula::or(
                    elements.iter().map(|item| Formula::eq(elem.clone(), item.clone())).collect(),
                )
            }
        }
        Term::SetUnion(lhs, rhs) => {
            Formula::or(vec![rewrite_mem(elem, lhs), rewrite_mem(elem, rhs)])
        }
        Term::SetInter(lhs, rhs) => {
            Formula::and(vec![rewrite_mem(elem, lhs), rewrite_mem(elem, rhs)])
        }
        Term::SetDiff(lhs, rhs) => {
            Formula::and(vec![rewrite_mem(elem, lhs), Formula::negate(rewrite_mem(elem, rhs))])
        }
        Term::Subset(inner) => rewrite_subset_eq(elem, inner),
        _ => Formula::mem(elem.clone(), set.clone()),
    }
}

fn rewrite_subset_eq(lhs: &Term, rhs: &Term) -> Formula {
    if lhs == rhs {
        return Formula::True;
    }
    if let Term::SetInter(right_a, right_b) = rhs {
        return Formula::and(vec![
            rewrite_subset_eq(lhs, right_a),
            rewrite_subset_eq(lhs, right_b),
        ]);
    }
    if let Term::SetUnion(left_a, left_b) = lhs {
        return Formula::and(vec![rewrite_subset_eq(left_a, rhs), rewrite_subset_eq(left_b, rhs)]);
    }
    if let Term::SetEnum(elements) = lhs {
        if elements.is_empty() {
            return Formula::True;
        }
        return Formula::and(elements.iter().map(|elem| rewrite_mem(elem, rhs)).collect());
    }
    Formula::subset_eq(lhs.clone(), rhs.clone())
}

fn rewrite_set_formula(formula: &Formula, set_vars: &BTreeSet<Term>) -> Formula {
    match formula {
        Formula::Mem(elem, set) => rewrite_mem(elem, set),
        Formula::SubsetEq(lhs, rhs) => rewrite_subset_eq(lhs, rhs),
        Formula::Eq(lhs, rhs) => {
            if lhs.is_set_expr()
                || rhs.is_set_expr()
                || (set_vars.contains(lhs) && set_vars.contains(rhs))
            {
                Formula::and(vec![rewrite_subset_eq(lhs, rhs), rewrite_subset_eq(rhs, lhs)])
            } else {
                formula.clone()
            }
        }
        Formula::Neq(lhs, rhs) => {
            if lhs.is_set_expr()
                || rhs.is_set_expr()
                || (set_vars.contains(lhs) && set_vars.contains(rhs))
            {
                Formula::negate(Formula::and(vec![
                    rewrite_subset_eq(lhs, rhs),
                    rewrite_subset_eq(rhs, lhs),
                ]))
            } else {
                formula.clone()
            }
        }
        Formula::Not(inner) => Formula::negate(rewrite_set_formula(inner, set_vars)),
        Formula::And(items) => {
            Formula::and(items.iter().map(|item| rewrite_set_formula(item, set_vars)).collect())
        }
        Formula::Or(items) => {
            Formula::or(items.iter().map(|item| rewrite_set_formula(item, set_vars)).collect())
        }
        Formula::Implies(lhs, rhs) => {
            Formula::implies(rewrite_set_formula(lhs, set_vars), rewrite_set_formula(rhs, set_vars))
        }
        Formula::Iff(lhs, rhs) => {
            Formula::iff(rewrite_set_formula(lhs, set_vars), rewrite_set_formula(rhs, set_vars))
        }
        _ => formula.clone(),
    }
}

fn collect_subset_and_elements(
    formula: &Formula,
    subset_pairs: &mut BTreeSet<(Term, Term)>,
    elem_terms: &mut BTreeSet<Term>,
) {
    match formula {
        Formula::SubsetEq(lhs, rhs) => {
            subset_pairs.insert((lhs.clone(), rhs.clone()));
        }
        Formula::Mem(elem, _) => {
            elem_terms.insert(elem.clone());
        }
        Formula::Not(inner) => collect_subset_and_elements(inner, subset_pairs, elem_terms),
        Formula::And(items) | Formula::Or(items) => {
            for item in items {
                collect_subset_and_elements(item, subset_pairs, elem_terms);
            }
        }
        Formula::Implies(lhs, rhs) | Formula::Iff(lhs, rhs) => {
            collect_subset_and_elements(lhs, subset_pairs, elem_terms);
            collect_subset_and_elements(rhs, subset_pairs, elem_terms);
        }
        _ => {}
    }
}

// ---------- Combined Theory Check (EUF + LIA/LRA + Nelson-Oppen) ----------

fn check_theories(
    encoder: &mut TseitinEncoder,
    euf: &mut EufSolver,
    assignment: &[bool],
    budgets: &mut TheoryBudgets,
) -> TheoryOutcome {
    let mut true_eqs: Vec<(usize, usize, Lit)> = Vec::new();
    let mut false_eqs: Vec<(usize, usize, Lit)> = Vec::new();
    let mut true_mems: Vec<(usize, usize, Lit)> = Vec::new();
    let mut false_mems: Vec<(usize, usize, Lit)> = Vec::new();
    for &(var, ref atom) in &encoder.atoms {
        let is_true = assignment[var as usize];
        let active_lit = if is_true { Lit::pos(var) } else { Lit::neg(var) };
        match atom {
            TheoryAtom::Eq(lhs, rhs) => {
                let left_id = euf.intern_term(lhs);
                let right_id = euf.intern_term(rhs);
                if is_true {
                    true_eqs.push((left_id, right_id, active_lit));
                } else {
                    false_eqs.push((left_id, right_id, active_lit));
                }
            }
            TheoryAtom::Mem(elem, set) => {
                let elem_id = euf.intern_term(elem);
                let set_id = euf.intern_term(set);
                if is_true {
                    true_mems.push((elem_id, set_id, active_lit));
                } else {
                    false_mems.push((elem_id, set_id, active_lit));
                }
            }
            _ => {}
        }
    }

    let mark = euf.checkpoint();
    let outcome = match check_euf_merged(euf, &true_eqs, &false_eqs, &true_mems, &false_mems) {
        Err(lemma) => TheoryOutcome::Lemma(lemma),
        Ok(()) => check_lia(encoder, assignment, euf, budgets),
    };
    euf.rollback(mark);
    outcome
}

fn check_euf_merged(
    euf: &mut EufSolver,
    true_eqs: &[(usize, usize, Lit)],
    false_eqs: &[(usize, usize, Lit)],
    true_mems: &[(usize, usize, Lit)],
    false_mems: &[(usize, usize, Lit)],
) -> Result<(), Vec<Lit>> {
    for &(lhs, rhs, lit) in true_eqs {
        euf.merge(lhs, rhs, ProofReason::Asserted(lit));
    }

    for &(lhs, rhs, dis_lit) in false_eqs {
        if euf.find(lhs) == euf.find(rhs) {
            let mut explanation = euf.explain(lhs, rhs);
            explanation.push(dis_lit);
            return Err(negate_clause(&explanation));
        }
    }

    for &(elem_t, set_t, lit_t) in true_mems {
        for &(elem_f, set_f, lit_f) in false_mems {
            if euf.find(elem_t) == euf.find(elem_f) && euf.find(set_t) == euf.find(set_f) {
                let mut explanation = euf.explain(elem_t, elem_f);
                explanation.extend(euf.explain(set_t, set_f));
                explanation.push(lit_t);
                explanation.push(lit_f);
                return Err(negate_clause(&explanation));
            }
        }
    }

    check_distinct_consts(euf, &euf.int_consts)?;
    check_distinct_consts(euf, &euf.bool_consts)?;
    Ok(())
}

fn check_distinct_consts<T: Eq + Copy>(
    euf: &EufSolver,
    const_ids: &[(T, usize)],
) -> Result<(), Vec<Lit>> {
    for idx_a in 0..const_ids.len() {
        for idx_b in (idx_a + 1)..const_ids.len() {
            if const_ids[idx_a].0 != const_ids[idx_b].0
                && euf.find(const_ids[idx_a].1) == euf.find(const_ids[idx_b].1)
            {
                let explanation = euf.explain(const_ids[idx_a].1, const_ids[idx_b].1);
                return Err(negate_clause(&explanation));
            }
        }
    }
    Ok(())
}

enum TheoryOutcome {
    Consistent,
    Lemma(Vec<Lit>),
    Unknown(String),
}

enum SimplexCheck {
    Satisfiable,
    Conflict(Vec<Lit>),
    Exhausted,
}

struct LiaAtoms {
    has_arith: bool,
    dropped_arith: bool,
    diseqs: Vec<(Term, Term, Lit)>,
}

fn check_lia(
    encoder: &mut TseitinEncoder,
    assignment: &[bool],
    euf: &EufSolver,
    budgets: &mut TheoryBudgets,
) -> TheoryOutcome {
    let mut simplex = SimplexSolver::new();
    let lia_atoms = match assert_lia_atoms(encoder, assignment, &mut simplex) {
        Ok(result) => result,
        Err(lemma) => return TheoryOutcome::Lemma(lemma),
    };

    let shared_terms = collect_shared_lia_euf_terms(encoder, assignment, euf, &simplex);

    if !lia_atoms.has_arith && shared_terms.is_empty() {
        return TheoryOutcome::Consistent;
    }

    if let Some(lemma) = propagate_euf_equalities_to_lia(euf, &mut simplex) {
        return TheoryOutcome::Lemma(lemma);
    }

    match simplex.check() {
        SimplexCheck::Satisfiable => {}
        SimplexCheck::Conflict(conflict) => return TheoryOutcome::Lemma(negate_clause(&conflict)),
        SimplexCheck::Exhausted => {
            return TheoryOutcome::Unknown("smt simplex pivot limit reached".to_string());
        }
    }

    for (lhs, rhs, diseq_lit) in lia_atoms.diseqs {
        if let (Some(left_expr), Some(right_expr)) =
            (simplex.parse_linear(&lhs), simplex.parse_linear(&rhs))
            && simplex.eval_expr(&left_expr) == simplex.eval_expr(&right_expr)
        {
            let lt_lr = encoder.encode(&Formula::lt(lhs.clone(), rhs.clone()));
            let lt_rl = encoder.encode(&Formula::lt(rhs, lhs));
            return TheoryOutcome::Lemma(vec![diseq_lit.negate(), lt_lr, lt_rl]);
        }
    }

    for (term, &var_idx) in &simplex.term_to_var {
        let value = simplex.values[var_idx];
        if !value.is_integer() {
            if budgets.int_splits >= MAX_INT_SPLITS {
                return TheoryOutcome::Unknown(
                    "smt integer branch-and-bound split limit reached".to_string(),
                );
            }
            budgets.int_splits += 1;
            let floor_val = i64::try_from(value.floor_i128()).unwrap_or(0);
            let ceil_val = i64::try_from(value.ceil_i128()).unwrap_or(1);
            let le_lit = encoder.encode(&Formula::le(term.clone(), Term::int(floor_val)));
            let ge_lit = encoder.encode(&Formula::ge(term.clone(), Term::int(ceil_val)));
            return TheoryOutcome::Lemma(vec![le_lit, ge_lit]);
        }
    }

    if lia_atoms.dropped_arith {
        return TheoryOutcome::Unknown("smt cannot decide non-linear arithmetic".to_string());
    }

    if !shared_terms.is_empty()
        && let Some(outcome) =
            propagate_lia_equalities_to_euf(encoder, euf, &mut simplex, &shared_terms, budgets)
    {
        return outcome;
    }

    TheoryOutcome::Consistent
}

fn collect_shared_lia_euf_terms(
    encoder: &TseitinEncoder,
    assignment: &[bool],
    euf: &EufSolver,
    simplex: &SimplexSolver,
) -> BTreeSet<Term> {
    let mut shared = BTreeSet::new();
    #[expect(
        clippy::iter_over_hash_type,
        reason = "order-independent: only inserts terms into a BTreeSet"
    )]
    for term in euf.term_to_id.keys() {
        collect_app_shared_args(term, simplex, &mut shared);
    }
    for (var, atom) in &encoder.atoms {
        if assignment.get(*var as usize).is_none() {
            continue;
        }
        if let TheoryAtom::Mem(elem, set) = atom {
            if elem.contains_arithmetic() || simplex.term_to_var.contains_key(elem) {
                shared.insert(elem.clone());
            }
            if set.contains_arithmetic() || simplex.term_to_var.contains_key(set) {
                shared.insert(set.clone());
            }
        }
    }
    shared
}

fn collect_app_shared_args(term: &Term, simplex: &SimplexSolver, shared: &mut BTreeSet<Term>) {
    match term {
        Term::App { args, .. } => {
            for arg in args {
                if arg.contains_arithmetic() || simplex.term_to_var.contains_key(arg) {
                    shared.insert(arg.clone());
                }
                collect_app_shared_args(arg, simplex, shared);
            }
        }
        Term::Add(lhs, rhs)
        | Term::Sub(lhs, rhs)
        | Term::Mul(lhs, rhs)
        | Term::SetUnion(lhs, rhs)
        | Term::SetInter(lhs, rhs)
        | Term::SetDiff(lhs, rhs) => {
            collect_app_shared_args(lhs, simplex, shared);
            collect_app_shared_args(rhs, simplex, shared);
        }
        Term::SetEnum(elements) => {
            for elem in elements {
                collect_app_shared_args(elem, simplex, shared);
            }
        }
        Term::Subset(inner) => collect_app_shared_args(inner, simplex, shared),
        Term::Var(_) | Term::Int(_) | Term::Bool(_) => {}
    }
}

fn propagate_lia_equalities_to_euf(
    encoder: &mut TseitinEncoder,
    euf: &EufSolver,
    simplex: &mut SimplexSolver,
    shared_terms: &BTreeSet<Term>,
    budgets: &mut TheoryBudgets,
) -> Option<TheoryOutcome> {
    let mut evaluated: Vec<(&Term, Ratio, usize)> = Vec::with_capacity(shared_terms.len());
    for term in shared_terms {
        let Some(expr) = simplex.parse_linear(term) else {
            return Some(TheoryOutcome::Unknown(
                "smt cannot evaluate non-linear shared arithmetic term".to_string(),
            ));
        };
        let value = simplex.eval_expr(&expr);
        if !value.is_integer() {
            return Some(TheoryOutcome::Unknown(
                "smt shared arithmetic term has non-integer model value".to_string(),
            ));
        }
        if let Some(euf_id) = euf.lookup_term(term) {
            evaluated.push((term, value, euf_id));
        }
    }

    for idx_a in 0..evaluated.len() {
        let (term_a, val_a, id_a) = evaluated[idx_a];
        for &(term_b, val_b, id_b) in &evaluated[(idx_a + 1)..] {
            if val_a == val_b && euf.find(id_a) != euf.find(id_b) {
                if budgets.combo_splits >= MAX_COMBINATION_SPLITS {
                    return Some(TheoryOutcome::Unknown(
                        "smt theory combination split limit reached".to_string(),
                    ));
                }
                budgets.combo_splits += 1;
                let eq_lit = encoder.encode(&Formula::eq(term_a.clone(), term_b.clone()));
                let lt_ab = encoder.encode(&Formula::lt(term_a.clone(), term_b.clone()));
                let lt_ba = encoder.encode(&Formula::lt(term_b.clone(), term_a.clone()));
                return Some(TheoryOutcome::Lemma(vec![eq_lit, lt_ab, lt_ba]));
            }
        }
    }

    None
}

fn assert_lia_atoms(
    encoder: &TseitinEncoder,
    assignment: &[bool],
    simplex: &mut SimplexSolver,
) -> Result<LiaAtoms, Vec<Lit>> {
    let mut diseqs: Vec<(Term, Term, Lit)> = Vec::new();
    let mut has_arith = false;
    let mut dropped_arith = false;

    for &(var, ref atom) in &encoder.atoms {
        let is_true = assignment[var as usize];
        let active_lit = if is_true { Lit::pos(var) } else { Lit::neg(var) };
        match atom {
            TheoryAtom::Lt(lhs, rhs) => {
                has_arith = true;
                if let (Some(left_expr), Some(right_expr)) =
                    (simplex.parse_linear(lhs), simplex.parse_linear(rhs))
                {
                    let (diff, rhs_bound) = if is_true {
                        (left_expr.sub_expr(&right_expr), Ratio::from_i64(-1))
                    } else {
                        (right_expr.sub_expr(&left_expr), Ratio::ZERO)
                    };
                    if let Some(conflict) = simplex.assert_le(diff, rhs_bound, vec![active_lit]) {
                        return Err(negate_clause(&conflict));
                    }
                } else {
                    dropped_arith = true;
                }
            }
            TheoryAtom::Le(lhs, rhs) => {
                has_arith = true;
                if let (Some(left_expr), Some(right_expr)) =
                    (simplex.parse_linear(lhs), simplex.parse_linear(rhs))
                {
                    let (diff, rhs_bound) = if is_true {
                        (left_expr.sub_expr(&right_expr), Ratio::ZERO)
                    } else {
                        (right_expr.sub_expr(&left_expr), Ratio::from_i64(-1))
                    };
                    if let Some(conflict) = simplex.assert_le(diff, rhs_bound, vec![active_lit]) {
                        return Err(negate_clause(&conflict));
                    }
                } else {
                    dropped_arith = true;
                }
            }
            TheoryAtom::Eq(lhs, rhs) => {
                if let (Some(left_expr), Some(right_expr)) =
                    (simplex.parse_linear(lhs), simplex.parse_linear(rhs))
                {
                    if lhs.contains_arithmetic() || rhs.contains_arithmetic() {
                        has_arith = true;
                    }
                    if is_true {
                        if let Some(conflict) = simplex.assert_le(
                            left_expr.sub_expr(&right_expr),
                            Ratio::ZERO,
                            vec![active_lit],
                        ) {
                            return Err(negate_clause(&conflict));
                        }
                        if let Some(conflict) = simplex.assert_le(
                            right_expr.sub_expr(&left_expr),
                            Ratio::ZERO,
                            vec![active_lit],
                        ) {
                            return Err(negate_clause(&conflict));
                        }
                    } else {
                        diseqs.push((lhs.clone(), rhs.clone(), active_lit));
                    }
                } else if lhs.contains_arithmetic() || rhs.contains_arithmetic() {
                    has_arith = true;
                    dropped_arith = true;
                }
            }
            _ => {}
        }
    }

    Ok(LiaAtoms { has_arith, dropped_arith, diseqs })
}

fn propagate_euf_equalities_to_lia(
    euf: &EufSolver,
    simplex: &mut SimplexSolver,
) -> Option<Vec<Lit>> {
    let shared_terms: Vec<(Term, usize)> =
        simplex.term_to_var.iter().map(|(term, &var)| (term.clone(), var)).collect();
    for idx_a in 0..shared_terms.len() {
        for idx_b in (idx_a + 1)..shared_terms.len() {
            if let (Some(id_a), Some(id_b)) =
                (euf.lookup_term(&shared_terms[idx_a].0), euf.lookup_term(&shared_terms[idx_b].0))
                && euf.find(id_a) == euf.find(id_b)
            {
                let explanation = euf.explain(id_a, id_b);
                if !explanation.is_empty() {
                    let var_a = shared_terms[idx_a].1;
                    let var_b = shared_terms[idx_b].1;
                    let diff_ab = LinearExpr::var(var_a).sub_expr(&LinearExpr::var(var_b));
                    let diff_ba = LinearExpr::var(var_b).sub_expr(&LinearExpr::var(var_a));
                    if let Some(conflict) =
                        simplex.assert_le(diff_ab, Ratio::ZERO, explanation.clone())
                    {
                        return Some(negate_clause(&conflict));
                    }
                    if let Some(conflict) = simplex.assert_le(diff_ba, Ratio::ZERO, explanation) {
                        return Some(negate_clause(&conflict));
                    }
                }
            }
        }
    }
    None
}

fn negate_clause(lits: &[Lit]) -> Vec<Lit> {
    let mut clause: Vec<Lit> = lits.iter().map(|lit| lit.negate()).collect();
    clause.sort_unstable();
    clause.dedup();
    clause
}

fn extract_model(encoder: &TseitinEncoder, assignment: &[bool]) -> Model {
    let mut model = Model::new();
    let mut simplex = SimplexSolver::new();

    for &(var, ref atom) in &encoder.atoms {
        let is_true = assignment[var as usize];
        match atom {
            TheoryAtom::BoolAtom(name) => {
                model.insert(name.clone(), ModelValue::Bool(is_true));
            }
            TheoryAtom::Lt(lhs, rhs) => {
                if let (Some(left_expr), Some(right_expr)) =
                    (simplex.parse_linear(lhs), simplex.parse_linear(rhs))
                {
                    if is_true {
                        let _ = simplex.assert_le(
                            left_expr.sub_expr(&right_expr),
                            Ratio::from_i64(-1),
                            Vec::new(),
                        );
                    } else {
                        let _ = simplex.assert_le(
                            right_expr.sub_expr(&left_expr),
                            Ratio::ZERO,
                            Vec::new(),
                        );
                    }
                }
            }
            TheoryAtom::Le(lhs, rhs) => {
                if let (Some(left_expr), Some(right_expr)) =
                    (simplex.parse_linear(lhs), simplex.parse_linear(rhs))
                {
                    if is_true {
                        let _ = simplex.assert_le(
                            left_expr.sub_expr(&right_expr),
                            Ratio::ZERO,
                            Vec::new(),
                        );
                    } else {
                        let _ = simplex.assert_le(
                            right_expr.sub_expr(&left_expr),
                            Ratio::from_i64(-1),
                            Vec::new(),
                        );
                    }
                }
            }
            TheoryAtom::Eq(lhs, rhs) if is_true => {
                if let (Some(left_expr), Some(right_expr)) =
                    (simplex.parse_linear(lhs), simplex.parse_linear(rhs))
                {
                    let _ =
                        simplex.assert_le(left_expr.sub_expr(&right_expr), Ratio::ZERO, Vec::new());
                    let _ =
                        simplex.assert_le(right_expr.sub_expr(&left_expr), Ratio::ZERO, Vec::new());
                }
            }
            _ => {}
        }
    }

    if matches!(simplex.check(), SimplexCheck::Satisfiable) {
        for (term, &var_idx) in &simplex.term_to_var {
            if let Term::Var(name) = term
                && !name.starts_with("__sk_")
                && let Ok(int_val) = i64::try_from(simplex.values[var_idx].floor_i128())
            {
                model.insert(name.clone(), ModelValue::Int(int_val));
            }
        }
    }

    model
}

// ---------- EUF Congruence Closure with Undo Trail & Proof Forest ----------

#[derive(Debug, Clone)]
struct EufNode {
    func: String,
    args: Vec<usize>,
}

#[derive(Debug, Clone, Copy)]
enum ProofReason {
    Asserted(Lit),
    Congruence(usize, usize),
}

#[derive(Debug, Clone)]
enum UndoEntry {
    Union { child: usize, root: usize, old_root_size: usize, old_use_len: usize },
    SigInsert { key: (String, Vec<usize>), previous: Option<usize> },
    ProofEdge { node: usize, previous: Option<(usize, ProofReason)> },
}

struct EufSolver {
    nodes: Vec<EufNode>,
    term_to_id: HashMap<Term, usize>,
    int_consts: Vec<(i64, usize)>,
    bool_consts: Vec<(bool, usize)>,
    parent: Vec<usize>,
    size: Vec<usize>,
    use_list: Vec<Vec<usize>>,
    sig_table: HashMap<(String, Vec<usize>), usize>,
    proof_parent: Vec<Option<(usize, ProofReason)>>,
    undo_trail: Vec<UndoEntry>,
    pending: VecDeque<(usize, usize, ProofReason)>,
}

impl EufSolver {
    fn new() -> Self {
        Self {
            nodes: Vec::new(),
            term_to_id: HashMap::new(),
            int_consts: Vec::new(),
            bool_consts: Vec::new(),
            parent: Vec::new(),
            size: Vec::new(),
            use_list: Vec::new(),
            sig_table: HashMap::new(),
            proof_parent: Vec::new(),
            undo_trail: Vec::new(),
            pending: VecDeque::new(),
        }
    }

    fn lookup_term(&self, term: &Term) -> Option<usize> {
        self.term_to_id.get(term).copied()
    }

    fn intern_term(&mut self, term: &Term) -> usize {
        if let Some(&id) = self.term_to_id.get(term) {
            return id;
        }
        let (func, args) = match term {
            Term::Var(name) => (format!("var:{name}"), Vec::new()),
            Term::Int(value) => (format!("int:{value}"), Vec::new()),
            Term::Bool(value) => (format!("bool:{value}"), Vec::new()),
            Term::App { func, args } => {
                let arg_ids = args.iter().map(|arg| self.intern_term(arg)).collect();
                (format!("fn:{func}"), arg_ids)
            }
            Term::Add(lhs, rhs) => {
                ("op:add".to_string(), vec![self.intern_term(lhs), self.intern_term(rhs)])
            }
            Term::Sub(lhs, rhs) => {
                ("op:sub".to_string(), vec![self.intern_term(lhs), self.intern_term(rhs)])
            }
            Term::Mul(lhs, rhs) => {
                ("op:mul".to_string(), vec![self.intern_term(lhs), self.intern_term(rhs)])
            }
            Term::SetEnum(elements) => (
                "op:set_enum".to_string(),
                elements.iter().map(|elem| self.intern_term(elem)).collect(),
            ),
            Term::SetUnion(lhs, rhs) => {
                ("op:set_union".to_string(), vec![self.intern_term(lhs), self.intern_term(rhs)])
            }
            Term::SetInter(lhs, rhs) => {
                ("op:set_inter".to_string(), vec![self.intern_term(lhs), self.intern_term(rhs)])
            }
            Term::SetDiff(lhs, rhs) => {
                ("op:set_diff".to_string(), vec![self.intern_term(lhs), self.intern_term(rhs)])
            }
            Term::Subset(inner) => ("op:subset".to_string(), vec![self.intern_term(inner)]),
        };

        let id = self.nodes.len();
        self.nodes.push(EufNode { func: func.clone(), args: args.clone() });
        self.term_to_id.insert(term.clone(), id);
        self.parent.push(id);
        self.size.push(1);
        self.use_list.push(Vec::new());
        self.proof_parent.push(None);

        if let Term::Int(value) = term {
            self.int_consts.push((*value, id));
        } else if let Term::Bool(value) = term {
            self.bool_consts.push((*value, id));
        }

        if !args.is_empty() {
            let sig_args: Vec<usize> = args.iter().map(|&arg| self.find(arg)).collect();
            for &arg_rep in &sig_args {
                self.use_list[arg_rep].push(id);
            }
            let key = (func, sig_args);
            if let Some(&existing) = self.sig_table.get(&key) {
                self.pending.push_back((id, existing, ProofReason::Congruence(id, existing)));
            } else {
                self.sig_table.insert(key, id);
            }
        }

        id
    }

    fn find(&self, mut node: usize) -> usize {
        while self.parent[node] != node {
            node = self.parent[node];
        }
        node
    }

    fn checkpoint(&self) -> usize {
        self.undo_trail.len()
    }

    fn rollback(&mut self, mark: usize) {
        self.pending.clear();
        while self.undo_trail.len() > mark {
            if let Some(entry) = self.undo_trail.pop() {
                match entry {
                    UndoEntry::Union { child, root, old_root_size, old_use_len } => {
                        self.parent[child] = child;
                        self.size[root] = old_root_size;
                        self.use_list[root].truncate(old_use_len);
                    }
                    UndoEntry::SigInsert { key, previous } => {
                        if let Some(prev_id) = previous {
                            self.sig_table.insert(key, prev_id);
                        } else {
                            self.sig_table.remove(&key);
                        }
                    }
                    UndoEntry::ProofEdge { node, previous } => {
                        self.proof_parent[node] = previous;
                    }
                }
            }
        }
    }

    fn merge(&mut self, lhs: usize, rhs: usize, reason: ProofReason) {
        self.pending.push_back((lhs, rhs, reason));
        self.propagate();
    }

    fn propagate(&mut self) {
        while let Some((lhs, rhs, reason)) = self.pending.pop_front() {
            let root_a = self.find(lhs);
            let root_b = self.find(rhs);
            if root_a == root_b {
                continue;
            }

            self.add_proof_edge(lhs, rhs, reason);

            let (child, root) = if self.size[root_a] < self.size[root_b] {
                (root_a, root_b)
            } else {
                (root_b, root_a)
            };

            let old_root_size = self.size[root];
            let old_use_len = self.use_list[root].len();
            self.parent[child] = root;
            self.size[root] += self.size[child];
            self.undo_trail.push(UndoEntry::Union { child, root, old_root_size, old_use_len });

            let child_uses = self.use_list[child].clone();
            for parent_term in child_uses {
                let sig_args: Vec<usize> =
                    self.nodes[parent_term].args.iter().map(|&arg| self.find(arg)).collect();
                let key = (self.nodes[parent_term].func.clone(), sig_args);
                if let Some(&existing) = self.sig_table.get(&key) {
                    if self.find(existing) != self.find(parent_term) {
                        self.pending.push_back((
                            parent_term,
                            existing,
                            ProofReason::Congruence(parent_term, existing),
                        ));
                    }
                } else {
                    let previous = self.sig_table.insert(key.clone(), parent_term);
                    self.undo_trail.push(UndoEntry::SigInsert { key, previous });
                }
                self.use_list[root].push(parent_term);
            }
        }
    }

    fn add_proof_edge(&mut self, lhs: usize, rhs: usize, reason: ProofReason) {
        self.reroot_proof(lhs);
        self.undo_trail.push(UndoEntry::ProofEdge { node: lhs, previous: self.proof_parent[lhs] });
        self.proof_parent[lhs] = Some((rhs, reason));
    }

    fn reroot_proof(&mut self, start: usize) {
        let mut chain = Vec::new();
        let mut curr = start;
        while let Some((next, reason)) = self.proof_parent[curr] {
            chain.push((curr, next, reason));
            curr = next;
        }
        if !chain.is_empty() {
            self.undo_trail
                .push(UndoEntry::ProofEdge { node: start, previous: self.proof_parent[start] });
            self.proof_parent[start] = None;
            for (child, parent, reason) in chain {
                self.undo_trail.push(UndoEntry::ProofEdge {
                    node: parent,
                    previous: self.proof_parent[parent],
                });
                self.proof_parent[parent] = Some((child, reason));
            }
        }
    }

    fn explain(&self, lhs: usize, rhs: usize) -> Vec<Lit> {
        let mut result = Vec::new();
        let mut worklist = VecDeque::new();
        let mut visited_pairs: HashSet<(usize, usize)> = HashSet::new();
        worklist.push_back((lhs, rhs));

        while let Some((first, second)) = worklist.pop_front() {
            if first == second {
                continue;
            }
            let key = if first < second { (first, second) } else { (second, first) };
            if !visited_pairs.insert(key) {
                continue;
            }

            let path_a = self.path_to_proof_root(first);
            let mut ancestors_a: HashMap<usize, usize> = HashMap::new();
            for (idx, &(node, _)) in path_a.iter().enumerate() {
                ancestors_a.insert(node, idx);
            }

            let path_b = self.path_to_proof_root(second);
            let mut lca_idx_a = 0usize;
            let mut lca_idx_b = 0usize;
            for (idx_b, &(node_b, _)) in path_b.iter().enumerate() {
                if let Some(&idx_a) = ancestors_a.get(&node_b) {
                    lca_idx_a = idx_a;
                    lca_idx_b = idx_b;
                    break;
                }
            }

            for &(_, maybe_reason) in &path_a[..lca_idx_a] {
                if let Some(reason) = maybe_reason {
                    self.collect_reason(reason, &mut result, &mut worklist);
                }
            }
            for &(_, maybe_reason) in &path_b[..lca_idx_b] {
                if let Some(reason) = maybe_reason {
                    self.collect_reason(reason, &mut result, &mut worklist);
                }
            }
        }

        result
    }

    fn path_to_proof_root(&self, start: usize) -> Vec<(usize, Option<ProofReason>)> {
        let mut path = Vec::new();
        let mut curr = start;
        loop {
            if let Some((next, reason)) = self.proof_parent[curr] {
                path.push((curr, Some(reason)));
                curr = next;
            } else {
                path.push((curr, None));
                break;
            }
        }
        path
    }

    fn collect_reason(
        &self,
        reason: ProofReason,
        result: &mut Vec<Lit>,
        worklist: &mut VecDeque<(usize, usize)>,
    ) {
        match reason {
            ProofReason::Asserted(lit) => result.push(lit),
            ProofReason::Congruence(term_a, term_b) => {
                let args_a = &self.nodes[term_a].args;
                let args_b = &self.nodes[term_b].args;
                for (&arg_a, &arg_b) in args_a.iter().zip(args_b.iter()) {
                    if arg_a != arg_b {
                        worklist.push_back((arg_a, arg_b));
                    }
                }
            }
        }
    }
}

// ---------- Exact Rational Arithmetic ----------

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct Ratio {
    num: i128,
    den: i128,
}

impl Ratio {
    const ZERO: Self = Self { num: 0, den: 1 };
    const ONE: Self = Self { num: 1, den: 1 };

    fn new(num: i128, den: i128) -> Self {
        debug_assert!(den != 0);
        if num == 0 {
            return Self::ZERO;
        }
        let (norm_num, norm_den) = if den < 0 { (-num, -den) } else { (num, den) };
        let divisor = gcd(norm_num.unsigned_abs(), norm_den.unsigned_abs());
        let div_i128 = i128::try_from(divisor).unwrap_or(1);
        Self { num: norm_num / div_i128, den: norm_den / div_i128 }
    }

    const fn from_i64(value: i64) -> Self {
        Self { num: value as i128, den: 1 }
    }

    const fn is_zero(self) -> bool {
        self.num == 0
    }

    const fn is_positive(self) -> bool {
        self.num > 0
    }

    const fn is_negative(self) -> bool {
        self.num < 0
    }

    const fn is_integer(self) -> bool {
        self.den == 1
    }

    fn floor_i128(self) -> i128 {
        self.num.div_euclid(self.den)
    }

    fn ceil_i128(self) -> i128 {
        if self.num % self.den == 0 {
            self.num / self.den
        } else {
            self.num.div_euclid(self.den) + 1
        }
    }
}

const fn gcd(mut first: u128, mut second: u128) -> u128 {
    while second != 0 {
        let rem = first % second;
        first = second;
        second = rem;
    }
    first
}

impl Ord for Ratio {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        (self.num * other.den).cmp(&(other.num * self.den))
    }
}

impl PartialOrd for Ratio {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Add for Ratio {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        Self::new(self.num * rhs.den + rhs.num * self.den, self.den * rhs.den)
    }
}

impl Sub for Ratio {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        Self::new(self.num * rhs.den - rhs.num * self.den, self.den * rhs.den)
    }
}

impl Mul for Ratio {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        Self::new(self.num * rhs.num, self.den * rhs.den)
    }
}

impl Div for Ratio {
    type Output = Self;
    fn div(self, rhs: Self) -> Self {
        Self::new(self.num * rhs.den, self.den * rhs.num)
    }
}

impl Neg for Ratio {
    type Output = Self;
    fn neg(self) -> Self {
        Self { num: -self.num, den: self.den }
    }
}

// ---------- Simplex Solver (Dutertre & de Moura) ----------

#[derive(Debug, Clone)]
struct LinearExpr {
    constant: Ratio,
    coeffs: BTreeMap<usize, Ratio>,
}

impl LinearExpr {
    fn constant(value: Ratio) -> Self {
        Self { constant: value, coeffs: BTreeMap::new() }
    }

    fn var(var: usize) -> Self {
        let mut coeffs = BTreeMap::new();
        coeffs.insert(var, Ratio::ONE);
        Self { constant: Ratio::ZERO, coeffs }
    }

    fn add_expr(&self, other: &Self) -> Self {
        let mut coeffs = self.coeffs.clone();
        for (&var, &coeff) in &other.coeffs {
            let entry = coeffs.entry(var).or_insert(Ratio::ZERO);
            *entry = *entry + coeff;
            if entry.is_zero() {
                coeffs.remove(&var);
            }
        }
        Self { constant: self.constant + other.constant, coeffs }
    }

    fn sub_expr(&self, other: &Self) -> Self {
        let mut coeffs = self.coeffs.clone();
        for (&var, &coeff) in &other.coeffs {
            let entry = coeffs.entry(var).or_insert(Ratio::ZERO);
            *entry = *entry - coeff;
            if entry.is_zero() {
                coeffs.remove(&var);
            }
        }
        Self { constant: self.constant - other.constant, coeffs }
    }

    fn scale(&self, factor: Ratio) -> Self {
        if factor.is_zero() {
            return Self::constant(Ratio::ZERO);
        }
        let coeffs = self.coeffs.iter().map(|(&var, &coeff)| (var, coeff * factor)).collect();
        Self { constant: self.constant * factor, coeffs }
    }
}

#[derive(Debug, Clone)]
struct Bound {
    value: Ratio,
    reasons: Vec<Lit>,
}

struct SimplexSolver {
    term_to_var: BTreeMap<Term, usize>,
    num_vars: usize,
    is_basic: Vec<bool>,
    rows: BTreeMap<usize, BTreeMap<usize, Ratio>>,
    values: Vec<Ratio>,
    lower: Vec<Option<Bound>>,
    upper: Vec<Option<Bound>>,
}

impl SimplexSolver {
    fn new() -> Self {
        Self {
            term_to_var: BTreeMap::new(),
            num_vars: 0,
            is_basic: Vec::new(),
            rows: BTreeMap::new(),
            values: Vec::new(),
            lower: Vec::new(),
            upper: Vec::new(),
        }
    }

    fn alloc_var(&mut self, basic: bool) -> usize {
        let id = self.num_vars;
        self.num_vars += 1;
        self.is_basic.push(basic);
        self.values.push(Ratio::ZERO);
        self.lower.push(None);
        self.upper.push(None);
        id
    }

    fn intern_arith_var(&mut self, term: &Term) -> usize {
        if let Some(&var) = self.term_to_var.get(term) {
            return var;
        }
        let var = self.alloc_var(false);
        self.term_to_var.insert(term.clone(), var);
        var
    }

    fn parse_linear(&mut self, term: &Term) -> Option<LinearExpr> {
        match term {
            Term::Int(value) => Some(LinearExpr::constant(Ratio::from_i64(*value))),
            Term::Add(lhs, rhs) => {
                let left = self.parse_linear(lhs)?;
                let right = self.parse_linear(rhs)?;
                Some(left.add_expr(&right))
            }
            Term::Sub(lhs, rhs) => {
                let left = self.parse_linear(lhs)?;
                let right = self.parse_linear(rhs)?;
                Some(left.sub_expr(&right))
            }
            Term::Mul(lhs, rhs) => {
                let left = self.parse_linear(lhs)?;
                let right = self.parse_linear(rhs)?;
                if left.coeffs.is_empty() {
                    Some(right.scale(left.constant))
                } else if right.coeffs.is_empty() {
                    Some(left.scale(right.constant))
                } else {
                    None
                }
            }
            Term::Var(_) | Term::App { .. } => Some(LinearExpr::var(self.intern_arith_var(term))),
            Term::Bool(_)
            | Term::SetEnum(_)
            | Term::SetUnion(_, _)
            | Term::SetInter(_, _)
            | Term::SetDiff(_, _)
            | Term::Subset(_) => None,
        }
    }

    fn eval_expr(&self, expr: &LinearExpr) -> Ratio {
        let mut total = expr.constant;
        for (&var, &coeff) in &expr.coeffs {
            total = total + coeff * self.values[var];
        }
        total
    }

    /// Assert `expr <= rhs` with explanation `reasons`. Returns `Some(conflict)` on immediate contradiction.
    fn assert_le(&mut self, expr: LinearExpr, rhs: Ratio, reasons: Vec<Lit>) -> Option<Vec<Lit>> {
        let bound_val = rhs - expr.constant;
        if expr.coeffs.is_empty() {
            if Ratio::ZERO > bound_val {
                return Some(reasons);
            }
            return None;
        }

        if expr.coeffs.len() == 1
            && let Some((&var, &coeff)) = expr.coeffs.iter().next()
        {
            if coeff.is_positive() {
                return self.assert_upper(var, bound_val / coeff, reasons);
            }
            return self.assert_lower(var, bound_val / coeff, reasons);
        }

        // Introduce slack basic variable s = sum(a_j * x_j), rewriting in terms of current non-basic vars
        let slack = self.alloc_var(true);
        let mut row: BTreeMap<usize, Ratio> = BTreeMap::new();
        for (var, coeff) in expr.coeffs {
            if self.is_basic[var] {
                if let Some(basic_row) = self.rows.get(&var) {
                    for (&nb_var, &nb_coeff) in basic_row {
                        let entry = row.entry(nb_var).or_insert(Ratio::ZERO);
                        *entry = *entry + coeff * nb_coeff;
                        if entry.is_zero() {
                            row.remove(&nb_var);
                        }
                    }
                }
            } else {
                let entry = row.entry(var).or_insert(Ratio::ZERO);
                *entry = *entry + coeff;
                if entry.is_zero() {
                    row.remove(&var);
                }
            }
        }

        let mut slack_val = Ratio::ZERO;
        for (&nb_var, &nb_coeff) in &row {
            slack_val = slack_val + nb_coeff * self.values[nb_var];
        }
        self.values[slack] = slack_val;
        self.rows.insert(slack, row);
        self.assert_upper(slack, bound_val, reasons)
    }

    fn assert_upper(&mut self, var: usize, limit: Ratio, reasons: Vec<Lit>) -> Option<Vec<Lit>> {
        if let Some(ref current_upper) = self.upper[var]
            && limit >= current_upper.value
        {
            return None;
        }
        if let Some(ref current_lower) = self.lower[var]
            && limit < current_lower.value
        {
            let mut conflict = reasons;
            conflict.extend(current_lower.reasons.iter().copied());
            return Some(conflict);
        }
        self.upper[var] = Some(Bound { value: limit, reasons });
        if !self.is_basic[var] && self.values[var] > limit {
            self.update_non_basic(var, limit);
        }
        None
    }

    fn assert_lower(&mut self, var: usize, limit: Ratio, reasons: Vec<Lit>) -> Option<Vec<Lit>> {
        if let Some(ref current_lower) = self.lower[var]
            && limit <= current_lower.value
        {
            return None;
        }
        if let Some(ref current_upper) = self.upper[var]
            && limit > current_upper.value
        {
            let mut conflict = reasons;
            conflict.extend(current_upper.reasons.iter().copied());
            return Some(conflict);
        }
        self.lower[var] = Some(Bound { value: limit, reasons });
        if !self.is_basic[var] && self.values[var] < limit {
            self.update_non_basic(var, limit);
        }
        None
    }

    fn update_non_basic(&mut self, nb_var: usize, new_val: Ratio) {
        let delta = new_val - self.values[nb_var];
        self.values[nb_var] = new_val;
        for (&basic_var, row) in &self.rows {
            if let Some(&coeff) = row.get(&nb_var) {
                self.values[basic_var] = self.values[basic_var] + coeff * delta;
            }
        }
    }

    fn pivot_and_update(&mut self, basic_var: usize, nb_var: usize, target_val: Ratio) {
        let old_row = self.rows.remove(&basic_var).unwrap_or_default();
        let pivot_coeff = old_row.get(&nb_var).copied().unwrap_or(Ratio::ONE);
        let theta = (target_val - self.values[basic_var]) / pivot_coeff;

        self.values[basic_var] = target_val;
        self.values[nb_var] = self.values[nb_var] + theta;

        for (&other_basic, other_row) in &self.rows {
            if let Some(&coeff) = other_row.get(&nb_var) {
                self.values[other_basic] = self.values[other_basic] + coeff * theta;
            }
        }

        // Solve old_row for nb_var: nb_var = (1/pivot_coeff)*basic_var - sum_{k != nb_var} (a_k / pivot_coeff)*x_k
        let mut new_nb_row: BTreeMap<usize, Ratio> = BTreeMap::new();
        new_nb_row.insert(basic_var, Ratio::ONE / pivot_coeff);
        for (&col_var, &coeff) in &old_row {
            if col_var != nb_var {
                let scaled = -(coeff / pivot_coeff);
                if !scaled.is_zero() {
                    new_nb_row.insert(col_var, scaled);
                }
            }
        }

        // Substitute nb_var in all other rows
        for other_row in self.rows.values_mut() {
            if let Some(coeff_in_other) = other_row.remove(&nb_var) {
                for (&col_var, &sub_coeff) in &new_nb_row {
                    let entry = other_row.entry(col_var).or_insert(Ratio::ZERO);
                    *entry = *entry + coeff_in_other * sub_coeff;
                    if entry.is_zero() {
                        other_row.remove(&col_var);
                    }
                }
            }
        }

        self.is_basic[basic_var] = false;
        self.is_basic[nb_var] = true;
        self.rows.insert(nb_var, new_nb_row);
    }

    fn check(&mut self) -> SimplexCheck {
        const MAX_PIVOTS: usize = 10_000;

        for _ in 0..MAX_PIVOTS {
            let mut violated: Option<(usize, bool, Ratio)> = None;
            for &basic_var in self.rows.keys() {
                if let Some(ref lower) = self.lower[basic_var]
                    && self.values[basic_var] < lower.value
                {
                    violated = Some((basic_var, true, lower.value));
                    break;
                }
                if let Some(ref upper) = self.upper[basic_var]
                    && self.values[basic_var] > upper.value
                {
                    violated = Some((basic_var, false, upper.value));
                    break;
                }
            }

            let Some((basic_var, is_below_lower, target_val)) = violated else {
                return SimplexCheck::Satisfiable;
            };

            let row = self.rows.get(&basic_var).cloned().unwrap_or_default();
            let mut pivot_candidate: Option<usize> = None;

            for (&nb_var, &coeff) in &row {
                let can_move = if is_below_lower {
                    (coeff.is_positive()
                        && self.upper[nb_var]
                            .as_ref()
                            .is_none_or(|upper| self.values[nb_var] < upper.value))
                        || (coeff.is_negative()
                            && self.lower[nb_var]
                                .as_ref()
                                .is_none_or(|lower| self.values[nb_var] > lower.value))
                } else {
                    (coeff.is_positive()
                        && self.lower[nb_var]
                            .as_ref()
                            .is_none_or(|lower| self.values[nb_var] > lower.value))
                        || (coeff.is_negative()
                            && self.upper[nb_var]
                                .as_ref()
                                .is_none_or(|upper| self.values[nb_var] < upper.value))
                };
                if can_move {
                    pivot_candidate = Some(nb_var);
                    break;
                }
            }

            if let Some(nb_var) = pivot_candidate {
                self.pivot_and_update(basic_var, nb_var, target_val);
            } else {
                let mut conflict = Vec::new();
                if is_below_lower {
                    if let Some(ref lower) = self.lower[basic_var] {
                        conflict.extend(lower.reasons.iter().copied());
                    }
                    for (&nb_var, &coeff) in &row {
                        if coeff.is_positive() {
                            if let Some(ref upper) = self.upper[nb_var] {
                                conflict.extend(upper.reasons.iter().copied());
                            }
                        } else if let Some(ref lower) = self.lower[nb_var] {
                            conflict.extend(lower.reasons.iter().copied());
                        }
                    }
                } else {
                    if let Some(ref upper) = self.upper[basic_var] {
                        conflict.extend(upper.reasons.iter().copied());
                    }
                    for (&nb_var, &coeff) in &row {
                        if coeff.is_positive() {
                            if let Some(ref lower) = self.lower[nb_var] {
                                conflict.extend(lower.reasons.iter().copied());
                            }
                        } else if let Some(ref upper) = self.upper[nb_var] {
                            conflict.extend(upper.reasons.iter().copied());
                        }
                    }
                }
                return SimplexCheck::Conflict(conflict);
            }
        }

        SimplexCheck::Exhausted
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn euf_checkpoint_and_rollback_restores_classes() {
        let mut euf = EufSolver::new();
        let a = euf.intern_term(&Term::var("a"));
        let b = euf.intern_term(&Term::var("b"));
        let fa = euf.intern_term(&Term::app("f", vec![Term::var("a")]));
        let fb = euf.intern_term(&Term::app("f", vec![Term::var("b")]));

        assert_ne!(euf.find(fa), euf.find(fb));
        let mark = euf.checkpoint();
        euf.merge(a, b, ProofReason::Asserted(Lit::pos(0)));
        assert_eq!(euf.find(a), euf.find(b));
        assert_eq!(euf.find(fa), euf.find(fb));

        euf.rollback(mark);
        assert_ne!(euf.find(a), euf.find(b));
        assert_ne!(euf.find(fa), euf.find(fb));
    }
}
