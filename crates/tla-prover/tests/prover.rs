use std::time::Instant;

use tla_prover::{
    Formula, Lit, ModelValue, Obligation, ProofVerdict, SatResult, SatSolver, Term,
    prove_obligation, prove_obligation_default,
};

fn ob(name: &str, hypotheses: Vec<Formula>, goal: Formula) -> Obligation {
    Obligation::new(name, name, hypotheses, goal)
}

// ---------- Propositional Logic & CDCL SAT ----------

#[test]
fn proves_de_morgan_and_peirce() {
    let p = Formula::atom("P");
    let q = Formula::atom("Q");

    let de_morgan_1 = ob(
        "de-morgan-1",
        vec![],
        Formula::iff(
            Formula::negate(Formula::and(vec![p.clone(), q.clone()])),
            Formula::or(vec![Formula::negate(p.clone()), Formula::negate(q.clone())]),
        ),
    );
    assert!(prove_obligation(&de_morgan_1, &["tableau"]).is_proved());
    assert!(prove_obligation(&de_morgan_1, &["smt"]).is_proved());

    let de_morgan_2 = ob(
        "de-morgan-2",
        vec![],
        Formula::iff(
            Formula::negate(Formula::or(vec![p.clone(), q.clone()])),
            Formula::and(vec![Formula::negate(p.clone()), Formula::negate(q.clone())]),
        ),
    );
    assert!(prove_obligation_default(&de_morgan_2).is_proved());

    let peirce = ob(
        "peirce",
        vec![],
        Formula::implies(Formula::implies(Formula::implies(p.clone(), q), p.clone()), p),
    );
    assert!(prove_obligation(&peirce, &["tableau"]).is_proved());
    assert!(prove_obligation(&peirce, &["smt"]).is_proved());
}

#[test]
fn finds_propositional_counterexample() {
    let p = Formula::atom("P");
    let q = Formula::atom("Q");
    let invalid = ob("invalid-imp", vec![], Formula::implies(p, q));

    let verdict = prove_obligation(&invalid, &["smt"]);
    match verdict {
        ProofVerdict::Counterexample { model } => {
            assert_eq!(model.get("P"), Some(&ModelValue::Bool(true)));
            assert_eq!(model.get("Q"), Some(&ModelValue::Bool(false)));
        }
        other => panic!("expected counterexample, got {other:?}"),
    }
}

fn solve_pigeonhole(pigeons: usize, holes: usize) -> SatResult {
    let mut solver = SatSolver::new();
    let mut vars = vec![vec![0u32; holes]; pigeons];
    for row in &mut vars {
        for cell in row.iter_mut() {
            *cell = solver.new_var();
        }
    }

    // Every pigeon must be in at least one hole
    for row in &vars {
        let clause: Vec<Lit> = row.iter().map(|&var| Lit::pos(var)).collect();
        solver.add_clause(clause);
    }

    // No two pigeons in the same hole
    for hole in 0..holes {
        for p1 in 0..pigeons {
            for p2 in (p1 + 1)..pigeons {
                solver.add_clause(vec![Lit::neg(vars[p1][hole]), Lit::neg(vars[p2][hole])]);
            }
        }
    }

    solver.solve()
}

#[test]
fn pigeonhole_php_4_3_unsat_fast() {
    let start = Instant::now();
    assert_eq!(solve_pigeonhole(4, 3), SatResult::Unsat);
    let elapsed = start.elapsed();
    assert!(elapsed.as_millis() < 500, "PHP(4, 3) took too long: {elapsed:?}");
}

#[test]
fn pigeonhole_php_5_4_and_6_5_unsat_and_php_3_3_sat() {
    let start_5_4 = Instant::now();
    assert_eq!(solve_pigeonhole(5, 4), SatResult::Unsat);
    assert!(start_5_4.elapsed().as_millis() < 500);

    let start_6_5 = Instant::now();
    assert_eq!(solve_pigeonhole(6, 5), SatResult::Unsat);
    assert!(start_6_5.elapsed().as_millis() < 2000);

    assert!(matches!(solve_pigeonhole(3, 3), SatResult::Sat(_)));
}

// ---------- EUF (Congruence Closure) ----------

#[test]
fn euf_congruence_and_transitivity() {
    let a = Term::var("a");
    let b = Term::var("b");
    let c = Term::var("c");
    let d = Term::var("d");

    let cong = ob(
        "euf-cong",
        vec![
            Formula::eq(a.clone(), b.clone()),
            Formula::eq(Term::app("f", vec![a.clone()]), c.clone()),
        ],
        Formula::eq(Term::app("f", vec![b.clone()]), c.clone()),
    );
    assert!(prove_obligation(&cong, &["smt"]).is_proved());
    assert!(prove_obligation(&cong, &["tableau"]).is_proved());

    // Long transitivity chain
    let mut hyps = Vec::new();
    for idx in 0..10 {
        hyps.push(Formula::eq(Term::var(format!("x{idx}")), Term::var(format!("x{}", idx + 1))));
    }
    let chain = ob(
        "euf-chain",
        hyps,
        Formula::eq(Term::app("f", vec![Term::var("x0")]), Term::app("f", vec![Term::var("x10")])),
    );
    assert!(prove_obligation(&chain, &["smt"]).is_proved());

    // Nested congruence
    let nested = ob(
        "euf-nested",
        vec![Formula::eq(a.clone(), b.clone()), Formula::eq(c.clone(), d.clone())],
        Formula::eq(
            Term::app("g", vec![Term::app("f", vec![a.clone()]), c]),
            Term::app("g", vec![Term::app("f", vec![b.clone()]), d]),
        ),
    );
    assert!(prove_obligation(&nested, &["smt"]).is_proved());

    // Invalid: a != b does not imply f(a) = f(b)
    let invalid = ob(
        "euf-invalid",
        vec![Formula::neq(a.clone(), b.clone())],
        Formula::eq(Term::app("f", vec![a]), Term::app("f", vec![b])),
    );
    assert!(prove_obligation(&invalid, &["smt"]).is_counterexample());
}

// ---------- Linear Arithmetic (LIA / LRA) ----------

#[test]
fn lia_proves_unsat_inequalities_and_valid_goals() {
    let x = Term::var("x");
    let y = Term::var("y");
    let z = Term::var("z");

    // x <= y /\ y <= z /\ z < x  =>  FALSE
    let cycle = ob(
        "lia-cycle",
        vec![
            Formula::le(x.clone(), y.clone()),
            Formula::le(y.clone(), z.clone()),
            Formula::lt(z, x.clone()),
        ],
        Formula::False,
    );
    assert_eq!(
        prove_obligation_default(&cycle),
        ProofVerdict::Proved { backend: "smt".to_string() }
    );

    // 2*x + 3*y <= 10 /\ x >= 3 /\ y >= 2  =>  FALSE
    let weighted = ob(
        "lia-weighted",
        vec![
            Formula::le(
                Term::plus(
                    Term::times(Term::int(2), x.clone()),
                    Term::times(Term::int(3), y.clone()),
                ),
                Term::int(10),
            ),
            Formula::ge(x.clone(), Term::int(3)),
            Formula::ge(y.clone(), Term::int(2)),
        ],
        Formula::False,
    );
    assert!(prove_obligation_default(&weighted).is_proved());

    // x >= 0  =>  x + 1 > 0
    let succ_pos = ob(
        "lia-succ-pos",
        vec![Formula::ge(x.clone(), Term::int(0))],
        Formula::gt(Term::plus(x.clone(), Term::int(1)), Term::int(0)),
    );
    assert!(prove_obligation_default(&succ_pos).is_proved());

    // Pure integer infeasibility via branch-and-bound: 2*x = 1 => FALSE
    let parity = ob(
        "lia-parity",
        vec![Formula::eq(Term::times(Term::int(2), x.clone()), Term::int(1))],
        Formula::False,
    );
    assert!(prove_obligation(&parity, &["smt"]).is_proved());

    // Arithmetic disequality split: x <= y /\ y <= x /\ x /= y => FALSE
    let diseq_unsat = ob(
        "lia-diseq-split",
        vec![
            Formula::le(x.clone(), y.clone()),
            Formula::le(y.clone(), x.clone()),
            Formula::neq(x.clone(), y.clone()),
        ],
        Formula::False,
    );
    assert!(prove_obligation(&diseq_unsat, &["smt"]).is_proved());

    // Subtraction with negative coefficients: x - 2*y <= 3 /\ 2*y - x <= -4 => FALSE
    let sub_unsat = ob(
        "lia-sub-unsat",
        vec![
            Formula::le(Term::minus(x.clone(), Term::times(Term::int(2), y.clone())), Term::int(3)),
            Formula::le(
                Term::minus(Term::times(Term::int(2), y.clone()), x.clone()),
                Term::int(-4),
            ),
        ],
        Formula::False,
    );
    assert!(prove_obligation(&sub_unsat, &["smt"]).is_proved());

    // Combined EUF + LIA (Nelson-Oppen): x = y /\ x + 1 <= 3 => y <= 2
    let combined = ob(
        "euf-lia-combined",
        vec![
            Formula::eq(x.clone(), y.clone()),
            Formula::le(Term::plus(x.clone(), Term::int(1)), Term::int(3)),
        ],
        Formula::le(y, Term::int(2)),
    );
    assert!(prove_obligation_default(&combined).is_proved());

    // Satisfiable LIA counterexample: x >= 0 => x >= 10
    let invalid_lia = ob(
        "lia-counterexample",
        vec![Formula::ge(x.clone(), Term::int(0))],
        Formula::ge(x, Term::int(10)),
    );
    match prove_obligation_default(&invalid_lia) {
        ProofVerdict::Counterexample { model } => {
            let Some(ModelValue::Int(val)) = model.get("x") else {
                panic!("expected integer value for x, got {model:?}");
            };
            assert!(*val >= 0 && *val < 10, "invalid counterexample x={val}");
        }
        other => panic!("expected counterexample, got {other:?}"),
    }
}

// ---------- Set-Theoretic Soundness ----------

#[test]
fn set_theory_sound_and_rejects_zenon_bug() {
    let a = Term::var("A");
    let b = Term::var("B");
    let c = Term::var("C");
    let x = Term::var("x");

    // Sound equivalence: A \subseteq (B \cap C) <=> (A \subseteq B /\ A \subseteq C)
    let sound_subset_inter = ob(
        "set-subset-inter-iff",
        vec![],
        Formula::iff(
            Formula::subset_eq(a.clone(), Term::inter(b.clone(), c.clone())),
            Formula::and(vec![
                Formula::subset_eq(a.clone(), b.clone()),
                Formula::subset_eq(a.clone(), c.clone()),
            ]),
        ),
    );
    assert!(prove_obligation(&sound_subset_inter, &["tableau"]).is_proved());
    assert!(prove_obligation(&sound_subset_inter, &["smt"]).is_proved());

    // Unsound Zenon rule: A \subseteq B => A \subseteq (B \cap C) MUST NOT be proved!
    let unsound_zenon = ob(
        "set-unsound-zenon",
        vec![Formula::subset_eq(a.clone(), b.clone())],
        Formula::subset_eq(a.clone(), Term::inter(b.clone(), c.clone())),
    );
    assert!(!prove_obligation(&unsound_zenon, &["tableau"]).is_proved());
    assert!(!prove_obligation(&unsound_zenon, &["smt"]).is_proved());
    assert!(!prove_obligation_default(&unsound_zenon).is_proved());

    // Set union subset: (A \cup B) \subseteq C <=> A \subseteq C /\ B \subseteq C
    let union_sub = ob(
        "set-union-sub",
        vec![],
        Formula::iff(
            Formula::subset_eq(Term::union(a.clone(), b.clone()), c.clone()),
            Formula::and(vec![
                Formula::subset_eq(a.clone(), c.clone()),
                Formula::subset_eq(b.clone(), c),
            ]),
        ),
    );
    assert!(prove_obligation(&union_sub, &["smt"]).is_proved());

    // Set difference: x \in (A \ B) => ~(x \in B)
    let diff_mem = ob(
        "set-diff-mem",
        vec![Formula::mem(x.clone(), Term::diff(a.clone(), b.clone()))],
        Formula::negate(Formula::mem(x.clone(), b.clone())),
    );
    assert!(prove_obligation_default(&diff_mem).is_proved());

    // Set enumeration: x \in {a, b} /\ x /= a => x = b
    let enum_mem = ob(
        "set-enum-mem",
        vec![
            Formula::mem(x.clone(), Term::set_enum(vec![a.clone(), b.clone()])),
            Formula::neq(x.clone(), a.clone()),
        ],
        Formula::eq(x, b.clone()),
    );
    assert!(prove_obligation_default(&enum_mem).is_proved());

    // Powerset: A \in SUBSET B => A \subseteq B
    let powerset = ob(
        "set-powerset",
        vec![Formula::mem(a.clone(), Term::powerset(b.clone()))],
        Formula::subset_eq(a.clone(), b.clone()),
    );
    assert!(prove_obligation_default(&powerset).is_proved());

    // Empty set: {} \subseteq A and ~(x \in {})
    let empty_sub =
        ob("set-empty-sub", vec![], Formula::subset_eq(Term::set_enum(vec![]), a.clone()));
    assert!(prove_obligation_default(&empty_sub).is_proved());

    // Extensionality: (A \cup B) = (B \cup A)
    let union_comm = ob(
        "set-union-comm",
        vec![],
        Formula::eq(Term::union(a.clone(), b.clone()), Term::union(b, a)),
    );
    assert!(prove_obligation(&union_comm, &["smt"]).is_proved());
}

// ---------- First-Order Quantifiers (Tableau) ----------

#[test]
fn tableau_proves_first_order_quantifier_obligations() {
    let x = Term::var("x");
    let y = Term::var("y");
    let a = Term::var("a");
    let c = Term::var("c");
    let set_a = Term::var("A");
    let set_b = Term::var("B");

    let modus_ponens_fo = ob(
        "fo-mp",
        vec![
            Formula::forall(
                "x",
                Formula::implies(
                    Formula::mem(x.clone(), set_a.clone()),
                    Formula::mem(x.clone(), set_b.clone()),
                ),
            ),
            Formula::mem(a.clone(), set_a),
        ],
        Formula::mem(a, set_b),
    );
    assert_eq!(
        prove_obligation_default(&modus_ponens_fo),
        ProofVerdict::Proved { backend: "tableau".to_string() }
    );

    // (\E x : \A y : r(x, y) = c) => (\A y : \E x : r(x, y) = c)
    let quant_swap = ob(
        "fo-quant-swap",
        vec![Formula::exists(
            "x",
            Formula::forall(
                "y",
                Formula::eq(Term::app("r", vec![x.clone(), y.clone()]), c.clone()),
            ),
        )],
        Formula::forall("y", Formula::exists("x", Formula::eq(Term::app("r", vec![x, y]), c))),
    );
    assert_eq!(
        prove_obligation_default(&quant_swap),
        ProofVerdict::Proved { backend: "tableau".to_string() }
    );
}

// ---------- Propositional Temporal Logic (PTL) ----------

#[test]
fn ptl_proves_valid_and_rejects_invalid_temporal_obligations() {
    let p = Formula::atom("P");
    let q = Formula::atom("Q");
    let r = Formula::atom("R");

    // []P => P
    let box_elim = ob("ptl-box-elim", vec![Formula::always(p.clone())], p.clone());
    assert_eq!(
        prove_obligation_default(&box_elim),
        ProofVerdict::Proved { backend: "ptl".to_string() }
    );

    // [](P => Q) /\ []P => []Q
    let box_k = ob(
        "ptl-box-k",
        vec![Formula::always(Formula::implies(p.clone(), q.clone())), Formula::always(p.clone())],
        Formula::always(q.clone()),
    );
    assert_eq!(
        prove_obligation_default(&box_k),
        ProofVerdict::Proved { backend: "ptl".to_string() }
    );

    // <>[]P => []<>P
    let eventually_always = ob(
        "ptl-ev-alw",
        vec![Formula::eventually(Formula::always(p.clone()))],
        Formula::always(Formula::eventually(p.clone())),
    );
    assert!(prove_obligation_default(&eventually_always).is_proved());

    // (P ~> Q) /\ (Q ~> R) => (P ~> R)
    let leads_to_trans = ob(
        "ptl-leads-to-trans",
        vec![Formula::leads_to(p.clone(), q.clone()), Formula::leads_to(q.clone(), r.clone())],
        Formula::leads_to(p.clone(), r),
    );
    assert!(prove_obligation_default(&leads_to_trans).is_proved());

    // [](P /\ Q) <=> ([]P /\ []Q)
    let box_and = ob(
        "ptl-box-and",
        vec![],
        Formula::iff(
            Formula::always(Formula::and(vec![p.clone(), q.clone()])),
            Formula::and(vec![Formula::always(p.clone()), Formula::always(q.clone())]),
        ),
    );
    assert!(prove_obligation_default(&box_and).is_proved());

    // Invalid: <>P => P MUST NOT be proved
    let invalid_ev_now = ob("ptl-invalid-ev-now", vec![Formula::eventually(p.clone())], p.clone());
    assert!(prove_obligation_default(&invalid_ev_now).is_counterexample());

    // Invalid: <>P => []P MUST NOT be proved
    let invalid_ev_to_alw =
        ob("ptl-invalid-ev-alw", vec![Formula::eventually(p.clone())], Formula::always(p.clone()));
    assert!(prove_obligation_default(&invalid_ev_to_alw).is_counterexample());

    // Invalid: []<>P => <>[]P MUST NOT be proved
    let invalid_gf_to_fg = ob(
        "ptl-invalid-gf-fg",
        vec![Formula::always(Formula::eventually(p.clone()))],
        Formula::eventually(Formula::always(p)),
    );
    assert!(prove_obligation_default(&invalid_gf_to_fg).is_counterexample());
}

// ---------- Backend Dispatcher ----------

#[test]
fn reports_missing_backend_without_invoking_external_path() {
    let obligation = ob("missing-backend", vec![], Formula::True);
    let verdict = prove_obligation(&obligation, &["z3"]);
    assert_eq!(verdict, ProofVerdict::Unknown { reason: "tla-ts has no z3 backend".to_string() });
}

// ---------- Bosun Soundness Regressions ----------

#[test]
fn subst_avoids_variable_capture_for_forall_and_exists() {
    let x = Term::var("x");
    let y = Term::var("y");

    // Exists capture non-theorem: (\A x : \E y : x /= y) /\ (y = y) => FALSE
    // Satisfiable in any domain with >= 2 elements; naive subst x -> y captures y into \E y : y /= y.
    let exists_capture = ob(
        "capture-exists-non-theorem",
        vec![
            Formula::forall("x", Formula::exists("y", Formula::neq(x.clone(), y.clone()))),
            Formula::eq(y.clone(), y.clone()),
        ],
        Formula::False,
    );
    assert!(!prove_obligation(&exists_capture, &["tableau"]).is_proved());
    assert!(!prove_obligation_default(&exists_capture).is_proved());

    // Forall capture non-theorem: (y = y) => (\E x : \A y : x = y)
    // Invalid in any domain with >= 2 elements; naive subst x -> y captures y into \A y : y = y.
    let forall_capture = ob(
        "capture-forall-non-theorem",
        vec![Formula::eq(y.clone(), y.clone())],
        Formula::exists("x", Formula::forall("y", Formula::eq(x, y))),
    );
    assert!(!prove_obligation(&forall_capture, &["tableau"]).is_proved());
    assert!(!prove_obligation_default(&forall_capture).is_proved());
}

#[test]
fn tableau_closes_distinct_constants_and_delegates_set_extensionality() {
    let a = Term::var("A");
    let b = Term::var("B");

    // Default pipeline must prove A \cup B = B \cup A via tableau -> Unknown -> smt -> Proved.
    let union_comm = ob(
        "default-set-union-comm",
        vec![],
        Formula::eq(Term::union(a.clone(), b.clone()), Term::union(b, a)),
    );
    assert!(matches!(prove_obligation(&union_comm, &["tableau"]), ProofVerdict::Unknown { .. }));
    assert_eq!(
        prove_obligation_default(&union_comm),
        ProofVerdict::Proved { backend: "smt".to_string() }
    );

    // Distinct boolean constants: TRUE = FALSE => FALSE
    let bool_distinct = ob(
        "distinct-bool-consts",
        vec![Formula::eq(Term::bool_val(true), Term::bool_val(false))],
        Formula::False,
    );
    assert!(prove_obligation(&bool_distinct, &["tableau"]).is_proved());
    assert!(prove_obligation_default(&bool_distinct).is_proved());

    // Distinct integer constants: 1 = 2 => FALSE
    let int_distinct =
        ob("distinct-int-consts", vec![Formula::eq(Term::int(1), Term::int(2))], Formula::False);
    assert!(prove_obligation_default(&int_distinct).is_proved());
}

#[test]
fn smt_reports_unknown_for_nonlinear_arithmetic_and_split_budget() {
    let x = Term::var("x");
    let y = Term::var("y");

    // Valid non-linear theorem: x * y = 1 => x /= 0.
    // Must NEVER be reported as Counterexample when parse_linear drops x * y.
    let nonlinear = ob(
        "nonlinear-mul-nonzero",
        vec![Formula::eq(Term::times(x.clone(), y.clone()), Term::int(1))],
        Formula::neq(x.clone(), Term::int(0)),
    );
    let nl_verdict = prove_obligation(&nonlinear, &["smt"]);
    assert!(
        !nl_verdict.is_counterexample(),
        "non-linear valid formula must not return Counterexample, got {nl_verdict:?}"
    );
    let nl_default = prove_obligation_default(&nonlinear);
    assert!(
        !nl_default.is_counterexample(),
        "non-linear valid formula must not return Counterexample under default backends, got {nl_default:?}"
    );

    // Integer infeasibility requiring more than MAX_INT_SPLITS (64) branch-and-bound splits:
    // 2*x + 2*y = 1 /\ 0 <= x <= 200 /\ -200 <= y <= 200 => FALSE
    // Must NEVER report Counterexample when split budget is exhausted.
    let split_exhaust = ob(
        "lia-split-budget-exhaust",
        vec![
            Formula::eq(
                Term::plus(
                    Term::times(Term::int(2), x.clone()),
                    Term::times(Term::int(2), y.clone()),
                ),
                Term::int(1),
            ),
            Formula::ge(x.clone(), Term::int(0)),
            Formula::le(x, Term::int(200)),
            Formula::ge(y.clone(), Term::int(-200)),
            Formula::le(y, Term::int(200)),
        ],
        Formula::False,
    );
    let split_verdict = prove_obligation_default(&split_exhaust);
    assert!(
        !split_verdict.is_counterexample(),
        "unsat LIA obligation must not return Counterexample on split exhaustion, got {split_verdict:?}"
    );
}

#[test]
fn tableau_delegates_subset_antisymmetry_and_smt_proves_it() {
    let a = Term::var("A");
    let b = Term::var("B");

    // A \subseteq B /\ B \subseteq A => A = B
    // Tableau must return Unknown (used_gamma / SubsetEq) so default chain delegates to smt -> Proved.
    let antisym = ob(
        "subset-antisymmetry",
        vec![Formula::subset_eq(a.clone(), b.clone()), Formula::subset_eq(b.clone(), a.clone())],
        Formula::eq(a, b),
    );
    assert!(matches!(prove_obligation(&antisym, &["tableau"]), ProofVerdict::Unknown { .. }));
    assert_eq!(
        prove_obligation_default(&antisym),
        ProofVerdict::Proved { backend: "smt".to_string() }
    );
}

#[test]
fn recursive_arithmetic_and_shared_lia_euf_app_terms_never_false_counterexample() {
    let x = Term::var("x");
    let y = Term::var("y");

    // f(1 + 1) = f(2): arithmetic nested inside Term::App must never yield Counterexample.
    let nested_arith_app = ob(
        "app-nested-arith",
        vec![],
        Formula::eq(
            Term::app("f", vec![Term::plus(Term::int(1), Term::int(1))]),
            Term::app("f", vec![Term::int(2)]),
        ),
    );
    assert!(nested_arith_app.contains_arithmetic());
    let nested_verdict = prove_obligation_default(&nested_arith_app);
    assert!(
        !nested_verdict.is_counterexample(),
        "f(1 + 1) = f(2) must not return Counterexample, got {nested_verdict:?}"
    );

    // x = 1 /\ y = 1 => f(x) = f(y): must never return Counterexample (proved via EUF).
    let eq_const_app = ob(
        "lia-euf-eq-const-app",
        vec![Formula::eq(x.clone(), Term::int(1)), Formula::eq(y.clone(), Term::int(1))],
        Formula::eq(Term::app("f", vec![x.clone()]), Term::app("f", vec![y.clone()])),
    );
    let eq_const_verdict = prove_obligation_default(&eq_const_app);
    assert!(
        !eq_const_verdict.is_counterexample(),
        "x = 1 /\\ y = 1 => f(x) = f(y) must not return Counterexample, got {eq_const_verdict:?}"
    );

    // x <= y /\ y <= x => f(x) = f(y): shared LIA<->EUF App arguments must never yield Counterexample.
    let le_antisym_app = ob(
        "lia-euf-le-antisym-app",
        vec![Formula::le(x.clone(), y.clone()), Formula::le(y.clone(), x.clone())],
        Formula::eq(Term::app("f", vec![x]), Term::app("f", vec![y])),
    );
    let le_antisym_verdict = prove_obligation_default(&le_antisym_app);
    assert!(
        !le_antisym_verdict.is_counterexample(),
        "x <= y /\\ y <= x => f(x) = f(y) must not return Counterexample, got {le_antisym_verdict:?}"
    );
}

#[test]
fn smt_model_based_lia_to_euf_and_set_equality_propagation() {
    let x = Term::var("x");
    let y = Term::var("y");
    let s = Term::var("S");

    // [x <= y, y <= x] => f(x) = f(y) -> PROVED
    let le_antisym_app = ob(
        "lia-euf-antisym-app",
        vec![Formula::le(x.clone(), y.clone()), Formula::le(y.clone(), x.clone())],
        Formula::eq(Term::app("f", vec![x.clone()]), Term::app("f", vec![y.clone()])),
    );
    assert_eq!(
        prove_obligation(&le_antisym_app, &["smt"]),
        ProofVerdict::Proved { backend: "smt".to_string() }
    );
    assert!(prove_obligation_default(&le_antisym_app).is_proved());

    // [x <= y, y <= x, x \in S] => y \in S -> PROVED
    let le_antisym_mem = ob(
        "lia-mem-antisym",
        vec![
            Formula::le(x.clone(), y.clone()),
            Formula::le(y.clone(), x.clone()),
            Formula::mem(x.clone(), s.clone()),
        ],
        Formula::mem(y.clone(), s.clone()),
    );
    assert_eq!(
        prove_obligation(&le_antisym_mem, &["smt"]),
        ProofVerdict::Proved { backend: "smt".to_string() }
    );

    // (1 + 1) \in S => 2 \in S -> PROVED
    let arith_mem = ob(
        "lia-mem-const-add",
        vec![Formula::mem(Term::plus(Term::int(1), Term::int(1)), s.clone())],
        Formula::mem(Term::int(2), s),
    );
    assert_eq!(
        prove_obligation(&arith_mem, &["smt"]),
        ProofVerdict::Proved { backend: "smt".to_string() }
    );

    // f(1 + 1) = f(2) -> PROVED
    let arith_app = ob(
        "lia-euf-const-add",
        vec![],
        Formula::eq(
            Term::app("f", vec![Term::plus(Term::int(1), Term::int(1))]),
            Term::app("f", vec![Term::int(2)]),
        ),
    );
    assert_eq!(
        prove_obligation(&arith_app, &["smt"]),
        ProofVerdict::Proved { backend: "smt".to_string() }
    );

    // Invalid mixed formula: [x <= y] => f(x) = f(y) must NEVER be Proved.
    let invalid_mixed = ob(
        "lia-euf-invalid-le",
        vec![Formula::le(x.clone(), y.clone())],
        Formula::eq(Term::app("f", vec![x]), Term::app("f", vec![y])),
    );
    let invalid_verdict = prove_obligation(&invalid_mixed, &["smt"]);
    assert!(
        !invalid_verdict.is_proved(),
        "[x <= y] => f(x) = f(y) must not be Proved, got {invalid_verdict:?}"
    );
}

#[test]
fn smt_bounded_ground_instantiation_for_quantifiers_and_lia() {
    let x = Term::var("x");
    let a = Term::var("a");

    // (\A x : x >= 0 => f(x) > 0) /\ a >= 1 => f(a) > 0 -> PROVED
    let valid_quant_lia = ob(
        "quant-lia-valid",
        vec![
            Formula::forall(
                "x",
                Formula::implies(
                    Formula::ge(x.clone(), Term::int(0)),
                    Formula::gt(Term::app("f", vec![x.clone()]), Term::int(0)),
                ),
            ),
            Formula::ge(a.clone(), Term::int(1)),
        ],
        Formula::gt(Term::app("f", vec![a.clone()]), Term::int(0)),
    );
    assert_eq!(
        prove_obligation(&valid_quant_lia, &["smt"]),
        ProofVerdict::Proved { backend: "smt".to_string() }
    );
    assert!(prove_obligation_default(&valid_quant_lia).is_proved());

    // Existential goal: a >= 1 => (\E x : x > 0) -> PROVED
    let valid_exists_lia = ob(
        "quant-lia-exists-goal",
        vec![Formula::ge(a.clone(), Term::int(1))],
        Formula::exists("x", Formula::gt(x.clone(), Term::int(0))),
    );
    assert_eq!(
        prove_obligation(&valid_exists_lia, &["smt"]),
        ProofVerdict::Proved { backend: "smt".to_string() }
    );

    // Invalid quantified LIA: (\A x : x >= 0 => f(x) > 0) /\ a >= -5 => f(a) > 0
    // MUST return Unknown (NEVER Proved, NEVER false Counterexample).
    let invalid_quant_lia = ob(
        "quant-lia-invalid",
        vec![
            Formula::forall(
                "x",
                Formula::implies(
                    Formula::ge(x.clone(), Term::int(0)),
                    Formula::gt(Term::app("f", vec![x]), Term::int(0)),
                ),
            ),
            Formula::ge(a.clone(), Term::int(-5)),
        ],
        Formula::gt(Term::app("f", vec![a]), Term::int(0)),
    );
    let verdict = prove_obligation(&invalid_quant_lia, &["smt"]);
    assert!(verdict.is_unknown(), "invalid quantified LIA must return Unknown, got {verdict:?}");
    let default_verdict = prove_obligation_default(&invalid_quant_lia);
    assert!(
        default_verdict.is_unknown(),
        "invalid quantified LIA must return Unknown under default backends, got {default_verdict:?}"
    );
}
