use std::path::PathBuf;

use tla_core::{
    BfsOptions, CheckOutcome, DfidOptions, TransitionSystem, check_bfs, check_dfid,
    format_counterexample_trace,
};
use tla_syntax::{TlaSpecModel, TlaSyntaxError, parse_cfg, parse_module};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|parent| parent.parent())
        .expect("crates/tla-syntax sits two levels below repo root")
        .to_path_buf()
}

fn load_fixture(tla_rel: &str, cfg_rel: &str) -> TlaSpecModel {
    let root = repo_root();
    let tla_src = std::fs::read_to_string(root.join(tla_rel)).expect("read .tla fixture");
    let cfg_src = std::fs::read_to_string(root.join(cfg_rel)).expect("read .cfg fixture");
    TlaSpecModel::from_sources(&tla_src, &cfg_src).expect("compile TLA+ fixture")
}

#[test]
fn commit_exact_parity_single_and_multi_worker() {
    let model = load_fixture(
        "packages/tla-ts/benchmarks/commit/Commit.tla",
        "packages/tla-ts/benchmarks/commit/Commit.cfg",
    );

    let outcome_1w = check_bfs(
        &model,
        BfsOptions { workers: 1, initial_capacity: 1 << 19, record_trace: false },
    );
    let CheckOutcome::Ok(stats_1w) = outcome_1w else {
        panic!("expected Commit.tla 1w BFS to succeed, got {outcome_1w:?}");
    };
    assert_eq!(stats_1w.generated_states, 2_304_538);
    assert_eq!(stats_1w.distinct_states, 282_251);

    let outcome_4w = check_bfs(
        &model,
        BfsOptions { workers: 4, initial_capacity: 1 << 19, record_trace: false },
    );
    let CheckOutcome::Ok(stats_4w) = outcome_4w else {
        panic!("expected Commit.tla 4w BFS to succeed, got {outcome_4w:?}");
    };
    assert_eq!(stats_4w.generated_states, 2_304_538);
    assert_eq!(stats_4w.distinct_states, 282_251);
}

#[test]
fn queue_exact_parity_bfs_and_dfid() {
    let model = load_fixture(
        "packages/tla-ts/benchmarks/queue/Queue.tla",
        "packages/tla-ts/benchmarks/queue/Queue.cfg",
    );

    let outcome_1w =
        check_bfs(&model, BfsOptions { workers: 1, initial_capacity: 1 << 16, record_trace: true });
    let CheckOutcome::Ok(stats_1w) = outcome_1w else {
        panic!("expected Queue.tla 1w BFS to succeed, got {outcome_1w:?}");
    };
    assert_eq!(stats_1w.generated_states, 87_361);
    assert_eq!(stats_1w.distinct_states, 44_044);

    let outcome_4w =
        check_bfs(&model, BfsOptions { workers: 4, initial_capacity: 1 << 16, record_trace: true });
    let CheckOutcome::Ok(stats_4w) = outcome_4w else {
        panic!("expected Queue.tla 4w BFS to succeed, got {outcome_4w:?}");
    };
    assert_eq!(stats_4w.generated_states, 87_361);
    assert_eq!(stats_4w.distinct_states, 44_044);

    let dfid = check_dfid(&model, DfidOptions { max_depth: 100, initial_capacity: 1 << 16 });
    let CheckOutcome::Ok(dfid_stats) = dfid else {
        panic!("expected Queue.tla DFID to succeed, got {dfid:?}");
    };
    assert_eq!(dfid_stats.distinct_states, 44_044);
}

#[test]
fn dining_philosophers_exact_parity() {
    let root = repo_root();
    let tla_src = std::fs::read_to_string(
        root.join("packages/tla-ts/tests/fixtures/typescript/examples/dining-philosophers/DiningPhilosophers.tla"),
    )
    .expect("read DiningPhilosophers.tla");
    let cfg_src = std::fs::read_to_string(
        root.join("packages/tla-ts/tests/fixtures/typescript/examples/dining-philosophers/DiningPhilosophers.cfg"),
    )
    .expect("read DiningPhilosophers.cfg");

    // Raw DiningPhilosophers.cfg includes PROPERTY NoLivelock NoStarvation, which checks natively.
    let model = TlaSpecModel::from_sources(&tla_src, &cfg_src).expect("compile DiningPhilosophers");
    assert!(model.has_liveness_properties());

    let outcome =
        check_bfs(&model, BfsOptions { workers: 1, initial_capacity: 1024, record_trace: true });
    let CheckOutcome::Ok(stats) = outcome else {
        panic!("expected DiningPhilosophers.tla BFS to succeed, got {outcome:?}");
    };
    assert_eq!(stats.generated_states, 174);
    assert_eq!(stats.distinct_states, 58);

    let live = model.check_liveness(tla_liveness::LivenessOptions::default());
    assert!(
        live.is_ok(),
        "expected DiningPhilosophers.tla liveness (NoLivelock, NoStarvation) to pass, got {live:?}"
    );
}

#[test]
fn invariant_violation_produces_counterexample_trace() {
    let root = repo_root();
    let tla_src = std::fs::read_to_string(root.join("packages/tla-ts/benchmarks/queue/Queue.tla"))
        .expect("read Queue.tla");
    let cfg_src = r"
SPECIFICATION Spec
CONSTANTS
  Items = {a, b}
  Capacity = 2
CONSTRAINT ReceivedIsBounded
INVARIANT TypeOK ReceivedIsShort
CHECK_DEADLOCK FALSE
";
    let model = TlaSpecModel::from_sources(&tla_src, cfg_src).expect("compile Queue violation");
    let outcome =
        check_bfs(&model, BfsOptions { workers: 1, initial_capacity: 1024, record_trace: true });

    let CheckOutcome::InvariantViolation(violation) = outcome else {
        panic!("expected ReceivedIsShort invariant violation, got {outcome:?}");
    };
    assert_eq!(violation.invariant, "ReceivedIsShort");
    // 1 initial state + 3 Produce + 3 Consume = 7 states in minimal trace
    assert_eq!(violation.steps.len(), 7);

    let trace = format_counterexample_trace(&model, &violation);
    assert!(trace.contains("Error: Invariant ReceivedIsShort is violated."));
    assert!(trace.contains("State 1: <Initial predicate>"));
    assert!(trace.contains("State 7:"));
    assert!(trace.contains("received = <<"));
}

#[test]
fn syntax_features_let_case_except_sets_sequences_and_nested_comments() {
    let tla_src = r#"
---- MODULE FeatureTest ----
(* outer (* nested *) comment *)
\* line comment
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS Limit

VARIABLES x, rec, seq

Init ==
  /\ x = 0
  /\ rec = [a |-> 1, b |-> 2]
  /\ seq = <<1, 2>>

Step ==
  LET doubled == x * 2
      tag == CASE x = 0 -> "zero"
               [] x = 1 -> "one"
               [] OTHER -> "many"
  IN /\ x < Limit
     /\ x' = x + 1
     /\ rec' = [rec EXCEPT !.a = @ + 1, !.b = doubled]
     /\ seq' = IF tag = "zero" THEN SubSeq(seq \o <<3>>, 1, 2) ELSE Append(Tail(seq), x)

Inv ==
  /\ x \in 0..Limit
  /\ rec.a >= 1
  /\ DOMAIN rec = {"a", "b"}
  /\ Cardinality({n \in 1..4 : n % 2 = 0}) = 2
  /\ {n * 2 : n \in 1..3} = {2, 4, 6}
  /\ UNION {{1}, {2, 3}} = 1..3
  /\ {1} \in SUBSET {1, 2}
  /\ ({1, 2} \X {"x"}) = {<<1, "x">>, <<2, "x">>}
  /\ (7 \div 2) = 3
  /\ Len(seq) = 2
====
"#;
    let cfg_src = r"
INIT Init
NEXT Step
CONSTANT Limit = 3
INVARIANT Inv
CHECK_DEADLOCK FALSE
";
    let model = TlaSpecModel::from_sources(tla_src, cfg_src).expect("compile FeatureTest");
    let outcome = check_bfs(&model, BfsOptions::default());
    let CheckOutcome::Ok(stats) = outcome else {
        panic!("expected FeatureTest to pass, got {outcome:?}");
    };
    assert_eq!(stats.distinct_states, 4);
    assert_eq!(stats.generated_states, 4);
}

#[test]
fn rejects_unsupported_constructs_with_typed_error() {
    let instance_tla = r"
---- MODULE BadInstance ----
INSTANCE Other
====
";
    let err = parse_module(instance_tla).expect_err("INSTANCE should be rejected");
    assert!(matches!(err, TlaSyntaxError::Unsupported { .. }));

    let temporal_inv_tla = r"
---- MODULE BadTemporalInv ----
VARIABLE x
Init == x = 0
Next == x' = x
BadInv == [] (x = 0)
====
";
    let cfg = parse_cfg("INIT Init\nNEXT Next\nINVARIANT BadInv\n").expect("parse cfg");
    let module = parse_module(temporal_inv_tla).expect("parse temporal module");
    let err = TlaSpecModel::from_parsed(&module, &cfg)
        .err()
        .expect("temporal invariant should be rejected");
    assert!(matches!(err, TlaSyntaxError::Unsupported { .. }));
}

#[test]
fn sequential_existentials_preserve_conjunct_locals_layout() {
    let tla_src = r"
---- MODULE SeqExists ----
VARIABLES x, y

Init ==
  /\ x = 0
  /\ y = 7

Next ==
  (\E a \in {1, 2} : x' = a) /\ (\E b \in {7} : y' = b)

YIsSeven == y = 7
====
";
    let cfg_src = "INIT Init\nNEXT Next\nINVARIANT YIsSeven\n";
    let model = TlaSpecModel::from_sources(tla_src, cfg_src).expect("compile SeqExists");
    let outcome = check_bfs(&model, BfsOptions::default());
    let CheckOutcome::Ok(stats) = outcome else {
        panic!("expected SeqExists to satisfy YIsSeven, got {outcome:?}");
    };
    assert_eq!(stats.distinct_states, 3);
}

#[test]
fn assume_false_and_failing_assume_return_model_error() {
    let assume_false_tla = r"
---- MODULE AssumeFalse ----
ASSUME FALSE
VARIABLE x
Init == x = 0
Next == x' = x
====
";
    let err = TlaSpecModel::from_sources(assume_false_tla, "INIT Init\nNEXT Next\n")
        .err()
        .expect("ASSUME FALSE must fail");
    assert!(matches!(err, TlaSyntaxError::Model { .. }));

    let assume_div_zero_tla = r"
---- MODULE AssumeErr ----
ASSUME (1 \div 0) = 0
VARIABLE x
Init == x = 0
Next == x' = x
====
";
    let err = TlaSpecModel::from_sources(assume_div_zero_tla, "INIT Init\nNEXT Next\n")
        .err()
        .expect("failing ASSUME must fail");
    assert!(matches!(err, TlaSyntaxError::Model { .. }));
}

#[test]
fn rejects_unimplemented_cfg_directives_with_unsupported() {
    let tla_src = r"
---- MODULE CfgDirectives ----
VARIABLE x
Init == x = 0
Next == x' = x
P == x = 0
====
";
    for directive in ["ACTION_CONSTRAINT P", "SYMMETRY P", "VIEW P", "ALIAS P"] {
        let cfg_src = format!("INIT Init\nNEXT Next\n{directive}\n");
        let err = TlaSpecModel::from_sources(tla_src, &cfg_src)
            .err()
            .unwrap_or_else(|| panic!("{directive} should be rejected"));
        assert!(
            matches!(err, TlaSyntaxError::Unsupported { .. }),
            "expected Unsupported for {directive}, got {err:?}"
        );
    }
}

#[test]
fn tla_liveness_violation_and_weak_fairness_pass() {
    let tla_src = r"
---- MODULE FairCounter ----
EXTENDS Naturals
VARIABLE x
vars == <<x>>
Init == x = 0
Next == IF x < 2 THEN x' = x + 1 ELSE x' = x
UnfairSpec == Init /\ [][Next]_vars
FairSpec == Init /\ [][Next]_vars /\ WF_vars(Next)
ReachesTwo == <>(x = 2)
ZeroLeadsToTwo == (x = 0) ~> (x = 2)
====
";

    let unfair_cfg = "SPECIFICATION UnfairSpec\nPROPERTY ReachesTwo\n";
    let unfair_model = TlaSpecModel::from_sources(tla_src, unfair_cfg).expect("compile UnfairSpec");
    assert!(unfair_model.has_liveness_properties());
    let unfair_live = unfair_model.check_liveness(tla_liveness::LivenessOptions::default());
    match unfair_live {
        tla_liveness::LivenessOutcome::Violation(lasso) => {
            assert!(!lasso.cycle.is_empty(), "lasso cycle must be non-empty");
        }
        other => panic!("expected liveness violation without WF_vars(Next), got {other:?}"),
    }

    let fair_cfg = "SPECIFICATION FairSpec\nPROPERTY ReachesTwo ZeroLeadsToTwo\n";
    let fair_model = TlaSpecModel::from_sources(tla_src, fair_cfg).expect("compile FairSpec");
    assert!(fair_model.has_liveness_properties());
    let fair_live = fair_model.check_liveness(tla_liveness::LivenessOptions::default());
    assert!(
        fair_live.is_ok(),
        "expected FairSpec liveness to pass with WF_vars(Next): {fair_live:?}"
    );

    // Evaluation error in a temporal premise must fail closed as Incomplete, not vacuously pass.
    let err_tla = r"
---- MODULE LivenessEvalError ----
EXTENDS Naturals
VARIABLE f, done
vars == <<f, done>>
Init == f = [i \in {1} |-> 0] /\ done = FALSE
Next == done' = done /\ f' = f
Spec == Init /\ [][Next]_vars
BadLeadsTo == (f[99] = 1) ~> done
====
";
    let err_cfg = "SPECIFICATION Spec\nPROPERTY BadLeadsTo\n";
    let err_model =
        TlaSpecModel::from_sources(err_tla, err_cfg).expect("compile LivenessEvalError");
    let err_live = err_model.check_liveness(tla_liveness::LivenessOptions::default());
    assert!(
        matches!(err_live, tla_liveness::LivenessOutcome::Incomplete(_)),
        "expected Incomplete on out-of-domain liveness premise, got {err_live:?}"
    );
}

#[test]
fn deadlock_detected_when_check_deadlock_true_and_ignored_when_false() {
    let tla_src = r"
---- MODULE DeadlockTest ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = x + 1
====
";
    let model_true =
        TlaSpecModel::from_sources(tla_src, "INIT Init\nNEXT Next\nCHECK_DEADLOCK TRUE\n")
            .expect("compile DeadlockTest (TRUE)");
    let outcome_true = check_bfs(&model_true, BfsOptions::default());
    let CheckOutcome::InvariantViolation(violation) = outcome_true else {
        panic!("expected Deadlock reached violation, got {outcome_true:?}");
    };
    assert_eq!(violation.invariant, "Deadlock reached");

    let model_false =
        TlaSpecModel::from_sources(tla_src, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n")
            .expect("compile DeadlockTest (FALSE)");
    let outcome_false = check_bfs(&model_false, BfsOptions::default());
    let CheckOutcome::Ok(stats) = outcome_false else {
        panic!("expected DeadlockTest with CHECK_DEADLOCK FALSE to pass, got {outcome_false:?}");
    };
    assert_eq!(stats.distinct_states, 2);
}

#[test]
fn let_operator_calling_module_operator_does_not_leak_let_scope() {
    let tla_src = r"
---- MODULE LetScope ----
EXTENDS Naturals
VARIABLE x

Helper ==
  LET inner == 10
  IN inner

Init == x = 0

Next ==
  LET a == 1
      b == Helper + a
      outer ==
        LET nested == 20
        IN nested
      c ==
        LET extra == 99
        IN outer + extra
  IN x' = b + c

Inv == x \in {0, 130}
====
";
    let model = TlaSpecModel::from_sources(tla_src, "INIT Init\nNEXT Next\nINVARIANT Inv\n")
        .expect("compile LetScope");
    let outcome = check_bfs(&model, BfsOptions::default());
    let CheckOutcome::Ok(stats) = outcome else {
        panic!("expected LetScope to pass without scope leakage, got {outcome:?}");
    };
    assert_eq!(stats.distinct_states, 2);
}

#[test]
fn constraint_evaluation_error_surfaces_as_violation() {
    let tla_src = r"
---- MODULE BadConstraint ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x
BadCon == (1 \div x) = 0
====
";
    let model = TlaSpecModel::from_sources(tla_src, "INIT Init\nNEXT Next\nCONSTRAINT BadCon\n")
        .expect("compile BadConstraint");
    let outcome = check_bfs(&model, BfsOptions::default());
    let CheckOutcome::InvariantViolation(violation) = outcome else {
        panic!("expected BadConstraint error to surface as violation, got {outcome:?}");
    };
    assert!(
        violation.invariant.starts_with("BadCon: "),
        "unexpected violation label: {}",
        violation.invariant
    );
}

#[test]
fn init_var_reads_assigned_next_and_errors_without_panicking_when_unassigned() {
    let ok_tla = r"
---- MODULE InitVarOk ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 3 /\ y = x + 1
Next == x' = x /\ y' = y
Inv == y = 4
====
";
    let ok_model = TlaSpecModel::from_sources(ok_tla, "INIT Init\nNEXT Next\nINVARIANT Inv\n")
        .expect("compile InitVarOk");
    let ok_outcome = check_bfs(&ok_model, BfsOptions::default());
    assert!(matches!(ok_outcome, CheckOutcome::Ok(_)));

    let err_tla = r"
---- MODULE InitVarErr ----
EXTENDS Naturals
VARIABLES x, y
Init == y = x + 1 /\ x = 3
Next == x' = x /\ y' = y
====
";
    let err_model =
        TlaSpecModel::from_sources(err_tla, "INIT Init\nNEXT Next\n").expect("compile InitVarErr");
    let err_outcome = check_bfs(&err_model, BfsOptions::default());
    let CheckOutcome::InvariantViolation(violation) = err_outcome else {
        panic!("expected unassigned Init var to surface as violation, got {err_outcome:?}");
    };
    assert!(
        violation.invariant.contains("read before assignment in Init"),
        "unexpected violation label: {}",
        violation.invariant
    );
}

#[test]
fn canonicalizes_sequence_record_and_empty_functions() {
    let parity_tla = r#"
---- MODULE CanonFn ----
EXTENDS Naturals, Sequences, FiniteSets

VARIABLES f, r, e

Init ==
  /\ f = [i \in 1..2 |-> 0]
  /\ r = [k \in {"a"} |-> 1]
  /\ e = [k \in {} |-> 0]

Next ==
  /\ f' = <<0, 0>>
  /\ r' = [a |-> 1]
  /\ e' = <<>>

CanonInv ==
  /\ f = <<0, 0>>
  /\ f \in {<<0, 0>>}
  /\ Cardinality({f, <<0, 0>>}) = 1
  /\ [1..2 -> {0}] = {<<0, 0>>}
  /\ DOMAIN f = 1..2
  /\ f[1] = 0
  /\ Len(f) = 2
  /\ Head(f) = 0
  /\ Tail(f) = <<0>>
  /\ SubSeq(f, 1, 1) = <<0>>
  /\ [f EXCEPT ![2] = 5] = <<0, 5>>
  /\ r = [a |-> 1]
  /\ r \in {[a |-> 1]}
  /\ Cardinality({r, [a |-> 1]}) = 1
  /\ [{"a"} -> {1}] = {[a |-> 1]}
  /\ DOMAIN r = {"a"}
  /\ r["a"] = 1
  /\ r.a = 1
  /\ [r EXCEPT !.a = 2] = [a |-> 2]
  /\ e = <<>>
  /\ e \in {<<>>}
  /\ [{} -> {1}] = {<<>>}
  /\ DOMAIN e = {}
  /\ Len(e) = 0

NotInTupleSet == f \notin {<<0, 0>>}
====
"#;

    let ok_model =
        TlaSpecModel::from_sources(parity_tla, "INIT Init\nNEXT Next\nINVARIANT CanonInv\n")
            .expect("compile CanonFn");
    let ok_outcome = check_bfs(&ok_model, BfsOptions::default());
    let CheckOutcome::Ok(stats) = ok_outcome else {
        panic!("expected CanonFn to pass CanonInv, got {ok_outcome:?}");
    };
    assert_eq!(stats.distinct_states, 1);

    let violation_model =
        TlaSpecModel::from_sources(parity_tla, "INIT Init\nNEXT Next\nINVARIANT NotInTupleSet\n")
            .expect("compile CanonFn violation");
    let violation_outcome = check_bfs(&violation_model, BfsOptions::default());
    let CheckOutcome::InvariantViolation(violation) = violation_outcome else {
        panic!("expected NotInTupleSet to fail, got {violation_outcome:?}");
    };
    assert_eq!(violation.invariant, "NotInTupleSet");
}

#[test]
fn packed_local_dependent_quantifier_domains_do_not_panic() {
    let tla = r"
---- MODULE LocalDepDom ----
EXTENDS Naturals

S == {1, 2, 3}
VARIABLE x

TypeOK == x \in [S -> {0, 1}]

Init == x = [i \in S |-> 0]

Send(p) == \E q \in S \ {p} : x' = [x EXCEPT ![q] = 1]

Next == \E p \in S : Send(p)

PairInv == \A i \in S, j \in S \ {i} : x[i] \in {0, 1} /\ x[j] \in {0, 1}
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT PairInv\n";
    let model = TlaSpecModel::from_sources(tla, cfg).expect("compile LocalDepDom");
    let outcome = check_bfs(&model, BfsOptions::default());
    let CheckOutcome::Ok(stats) = outcome else {
        panic!("expected LocalDepDom to pass, got {outcome:?}");
    };
    assert_eq!(stats.distinct_states, 8);
}

#[test]
fn packed_seq_append_out_of_domain_reports_typeok_violation() {
    let tla = r"
---- MODULE SeqAppendEscape ----
EXTENDS Naturals, Sequences

VARIABLE q

TypeOK == q \in Seq({1, 2}) /\ Len(q) <= 2

Init == q = <<>>

Next == \E m \in {1, 2, 3} : Len(q) < 2 /\ q' = Append(q, m)
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\n";
    let model = TlaSpecModel::from_sources(tla, cfg).expect("compile SeqAppendEscape");
    let outcome = check_bfs(&model, BfsOptions::default());
    let CheckOutcome::InvariantViolation(violation) = outcome else {
        panic!("expected TypeOK violation for out-of-domain Append, got {outcome:?}");
    };
    assert_eq!(violation.invariant, "TypeOK");
}

#[test]
fn packed_seq_append_unguarded_length_reports_typeok_violation() {
    let tla = r"
---- MODULE SeqAppendLen ----
EXTENDS Naturals, Sequences

VARIABLE q

TypeOK == q \in Seq({1, 2}) /\ Len(q) <= 2

Init == q = <<>>

Next == q' = Append(q, 1)
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\n";
    let model = TlaSpecModel::from_sources(tla, cfg).expect("compile SeqAppendLen");
    let outcome = check_bfs(&model, BfsOptions::default());
    let CheckOutcome::InvariantViolation(violation) = outcome else {
        panic!("expected TypeOK violation when Len(q) reaches 3, got {outcome:?}");
    };
    assert_eq!(violation.invariant, "TypeOK");
}

#[test]
fn packed_empty_seq_tail_and_head_report_runtime_violation() {
    let tail_tla = r"
---- MODULE EmptyTail ----
EXTENDS Naturals, Sequences

VARIABLE q

TypeOK == q \in Seq({1, 2}) /\ Len(q) <= 2

Init == q = <<>>

Next == q' = Tail(q)
====
";
    let tail_model =
        TlaSpecModel::from_sources(tail_tla, "INIT Init\nNEXT Next\nINVARIANT TypeOK\n")
            .expect("compile EmptyTail");
    let tail_outcome = check_bfs(&tail_model, BfsOptions::default());
    let CheckOutcome::InvariantViolation(tail_violation) = tail_outcome else {
        panic!("expected runtime violation for Tail(<<>>), got {tail_outcome:?}");
    };
    assert!(
        tail_violation.invariant.contains("Tail of empty sequence"),
        "unexpected Tail violation: {}",
        tail_violation.invariant
    );

    let head_tla = r"
---- MODULE EmptyHead ----
EXTENDS Naturals, Sequences

VARIABLE q

TypeOK == q \in Seq({1, 2}) /\ Len(q) <= 2

Init == q = <<>>

Next == Head(q) = 1 /\ q' = q
====
";
    let head_model =
        TlaSpecModel::from_sources(head_tla, "INIT Init\nNEXT Next\nINVARIANT TypeOK\n")
            .expect("compile EmptyHead");
    let head_outcome = check_bfs(&head_model, BfsOptions::default());
    let CheckOutcome::InvariantViolation(head_violation) = head_outcome else {
        panic!("expected runtime violation for Head(<<>>), got {head_outcome:?}");
    };
    assert!(
        head_violation.invariant.contains("Head of empty sequence"),
        "unexpected Head violation: {}",
        head_violation.invariant
    );
}

#[test]
fn packed_func_apply_out_of_domain_reports_runtime_violation() {
    let tla = r"
---- MODULE FuncApplyOob ----
EXTENDS Naturals

VARIABLE f

TypeOK == f \in [{1, 2} -> {0, 1}]

Init == f = [i \in {1, 2} |-> 0]

Next == \E k \in {1, 2, 3} : f[k] = 0 /\ f' = f
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\n";
    let model = TlaSpecModel::from_sources(tla, cfg).expect("compile FuncApplyOob");
    let outcome = check_bfs(&model, BfsOptions::default());
    let CheckOutcome::InvariantViolation(violation) = outcome else {
        panic!("expected runtime violation for out-of-domain FuncApply, got {outcome:?}");
    };
    assert!(
        violation.invariant.contains("evaluation error"),
        "unexpected FuncApply violation: {}",
        violation.invariant
    );
}

#[test]
fn packed_exists_does_not_hoist_fallible_head_past_local_guard() {
    let tla = r"
---- MODULE ShortCircuitHead ----
EXTENDS Naturals, Sequences

VARIABLES x, q

TypeOK ==
    /\ x \in [{1, 2} -> {0, 1}]
    /\ q \in Seq({1, 2})
    /\ Len(q) <= 2

Init ==
    /\ x = [i \in {1, 2} |-> 0]
    /\ q = <<>>

Next ==
    \/ (\E i \in {1, 2} : x[i] = 1 /\ Head(q) = 1 /\ x' = [x EXCEPT ![i] = 0] /\ q' = Tail(q))
    \/ (q = <<>> /\ UNCHANGED <<x, q>>)
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\n";
    let model = TlaSpecModel::from_sources(tla, cfg).expect("compile ShortCircuitHead");
    let outcome = check_bfs(&model, BfsOptions::default());
    assert!(
        matches!(outcome, CheckOutcome::Ok(stats) if stats.distinct_states == 1),
        "expected CheckOutcome::Ok with 1 distinct state, got {outcome:?}"
    );
}

fn assert_packed_matches_general(
    label: &str,
    mut model: TlaSpecModel,
    options: BfsOptions,
) -> CheckOutcome<tla_syntax::TlaState> {
    let packed_outcome = check_bfs(&model, options);
    model.disable_packed();
    let general_outcome = check_bfs(&model, options);

    match (&packed_outcome, &general_outcome) {
        (CheckOutcome::Ok(packed), CheckOutcome::Ok(general)) => {
            assert_eq!(
                packed.distinct_states, general.distinct_states,
                "{label}: distinct_states mismatch (packed vs general)"
            );
            assert_eq!(
                packed.generated_states, general.generated_states,
                "{label}: generated_states mismatch (packed vs general)"
            );
        }
        (CheckOutcome::InvariantViolation(packed), CheckOutcome::InvariantViolation(general)) => {
            assert_eq!(
                packed.invariant, general.invariant,
                "{label}: violation invariant mismatch (packed vs general)"
            );
            assert_eq!(
                packed.steps.len(),
                general.steps.len(),
                "{label}: counterexample length mismatch (packed vs general)"
            );
        }
        _ => {
            panic!(
                "{label}: outcome kind mismatch: packed={packed_outcome:?}, general={general_outcome:?}"
            );
        }
    }
    packed_outcome
}

#[test]
fn packed_vs_general_differential_benchmarks() {
    let commit = load_fixture(
        "packages/tla-ts/benchmarks/commit/Commit.tla",
        "packages/tla-ts/benchmarks/commit/Commit.cfg",
    );
    assert!(commit.is_packed(), "Commit.tla should use packed path");
    assert_packed_matches_general(
        "Commit.tla",
        commit,
        BfsOptions { workers: 1, initial_capacity: 1 << 19, record_trace: false },
    );

    let queue = load_fixture(
        "packages/tla-ts/benchmarks/queue/Queue.tla",
        "packages/tla-ts/benchmarks/queue/Queue.cfg",
    );
    assert!(queue.is_packed(), "Queue.tla should use packed path");
    assert_packed_matches_general(
        "Queue.tla",
        queue,
        BfsOptions { workers: 1, initial_capacity: 1 << 16, record_trace: false },
    );

    let root = repo_root();
    let tla_src = std::fs::read_to_string(
        root.join("packages/tla-ts/tests/fixtures/typescript/examples/dining-philosophers/DiningPhilosophers.tla"),
    )
    .expect("read DiningPhilosophers.tla");
    let cfg_src = std::fs::read_to_string(
        root.join("packages/tla-ts/tests/fixtures/typescript/examples/dining-philosophers/DiningPhilosophers.cfg"),
    )
    .expect("read DiningPhilosophers.cfg");
    let module = parse_module(&tla_src).expect("parse DiningPhilosophers.tla");
    let mut cfg = parse_cfg(&cfg_src).expect("parse DiningPhilosophers.cfg");
    cfg.properties.clear();
    let dining = TlaSpecModel::from_parsed(&module, &cfg).expect("compile DiningPhilosophers");
    assert_packed_matches_general(
        "DiningPhilosophers.tla",
        dining,
        BfsOptions { workers: 1, initial_capacity: 1024, record_trace: false },
    );
}

#[test]
fn packed_vs_general_parameterized_action_with_quantifier_guards() {
    let tla = r"
---- MODULE ParamQuantGuard ----
EXTENDS Naturals

S == {1, 2, 3}
VARIABLE f

TypeOK == f \in [S -> {0, 1}]

Init == f = [i \in S |-> 0]

SetIfAllowed(p) ==
    /\ \A x \in S : f[p] = 0 /\ (\E y \in S : y = x /\ (f[y] = 0 \/ f[y] = 1))
    /\ \E y \in S : y = p /\ f[y] = 0
    /\ f' = [f EXCEPT ![p] = 1]

Reset(p) ==
    /\ f[p] = 1
    /\ \A z \in S : f[p] = 1 /\ (f[z] = 0 \/ f[z] = 1)
    /\ f' = [f EXCEPT ![p] = 0]

Next ==
    \/ (\E dummy \in {1} : \E q \in S : SetIfAllowed(q))
    \/ (\E dummy \in {1} : \E q \in S : Reset(q))
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";
    let model = TlaSpecModel::from_sources(tla, cfg).expect("compile ParamQuantGuard");
    assert!(model.is_packed(), "ParamQuantGuard should compile to packed path");
    let outcome = assert_packed_matches_general("ParamQuantGuard", model, BfsOptions::default());
    assert!(
        matches!(outcome, CheckOutcome::Ok(stats) if stats.distinct_states == 8),
        "expected 8 distinct states, got {outcome:?}"
    );
}

#[test]
fn packed_vs_general_fallible_assign_before_guard_reports_runtime_violation() {
    let tail_tla = r"
---- MODULE TailBeforeGuard ----
EXTENDS Naturals, Sequences

VARIABLE q

TypeOK == q \in Seq({1, 2}) /\ Len(q) <= 2

Init == q = <<>>

Next == q' = Tail(q) /\ q # <<>>
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";
    let tail_model = TlaSpecModel::from_sources(tail_tla, cfg).expect("compile TailBeforeGuard");
    assert!(
        !tail_model.is_packed(),
        "TailBeforeGuard must fall back to general evaluator to preserve source order"
    );
    let outcome =
        assert_packed_matches_general("TailBeforeGuard", tail_model, BfsOptions::default());
    let CheckOutcome::InvariantViolation(violation) = outcome else {
        panic!("expected runtime violation for Tail(<<>>) before guard, got {outcome:?}");
    };
    assert!(
        violation.invariant.contains("Tail of empty sequence"),
        "unexpected violation: {}",
        violation.invariant
    );

    let head_tla = r"
---- MODULE HeadAssignBeforeGuard ----
EXTENDS Naturals, Sequences

VARIABLES q, s

TypeOK ==
    /\ q \in Seq({1, 2})
    /\ Len(q) <= 2
    /\ s \subseteq {1, 2}

Init ==
    /\ q = <<>>
    /\ s = {}

Next ==
    /\ s' = s \cup {Head(q)}
    /\ q # <<>>
    /\ UNCHANGED q
====
";
    let head_model =
        TlaSpecModel::from_sources(head_tla, cfg).expect("compile HeadAssignBeforeGuard");
    assert!(
        !head_model.is_packed(),
        "HeadAssignBeforeGuard must fall back to general evaluator to preserve source order"
    );
    let head_outcome =
        assert_packed_matches_general("HeadAssignBeforeGuard", head_model, BfsOptions::default());
    let CheckOutcome::InvariantViolation(head_violation) = head_outcome else {
        panic!(
            "expected runtime violation for Head(<<>>) assign before guard, got {head_outcome:?}"
        );
    };
    assert!(
        head_violation.invariant.contains("Head of empty sequence"),
        "unexpected violation: {}",
        head_violation.invariant
    );
}

#[test]
fn packed_seq_overflow_then_tail_shrink_preserves_fingerprint_parity() {
    // 1..257 requires 9 bits per element, so packed max_len = 56 / 9 = 6.
    let tla = r"
---- MODULE SeqOverflowShrink ----
EXTENDS Naturals, Sequences

VARIABLE q

TypeOK == q \in Seq(1..257) /\ Len(q) <= 5

Init == q = <<1, 1, 1, 1, 1, 1>>

Next ==
    \/ (Len(q) < 7 /\ q' = Append(q, 1))
    \/ (q # <<>> /\ q' = Tail(q))
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";
    let model = TlaSpecModel::from_sources(tla, cfg).expect("compile SeqOverflowShrink");
    assert!(model.is_packed(), "SeqOverflowShrink should compile to packed path");

    let mut init = Vec::new();
    model.init_states(&mut init);
    assert_eq!(init.len(), 1);
    let init_state = &init[0];
    let init_fp = model.fingerprint(init_state);

    // Step from len=6 (packed) to len=7 (SeqOverflow -> StateRepr::General).
    let mut step1 = Vec::new();
    model.next_states(init_state, &mut step1);
    let overflow_state = step1
        .iter()
        .find(|tr| model.format_state(&tr.state).contains("<<1, 1, 1, 1, 1, 1, 1>>"))
        .expect("expected Append to produce len=7 overflow state");

    // Step from len=7 (General) via Tail back to len=6; must repack to identical Packed state + fp.
    let mut step2 = Vec::new();
    model.next_states(&overflow_state.state, &mut step2);
    let shrunk_state = step2
        .iter()
        .find(|tr| model.format_state(&tr.state) == model.format_state(init_state))
        .expect("expected Tail to shrink back to len=6 state");

    assert_eq!(
        model.fingerprint(&shrunk_state.state),
        init_fp,
        "repacked state after SeqOverflow -> Tail must match packed fingerprint"
    );
    assert_eq!(
        &shrunk_state.state, init_state,
        "repacked state after SeqOverflow -> Tail must equal original packed state"
    );

    // Also run full BFS differential test on a bounded grow-and-shrink sequence spec.
    let bfs_tla = r"
---- MODULE SeqGrowShrinkBfs ----
EXTENDS Naturals, Sequences

VARIABLE q

TypeOK == q \in Seq(1..257)
Bound == Len(q) <= 5

Init == q = <<>>

Next ==
    \/ (Len(q) < 6 /\ q' = Append(q, 1))
    \/ (Len(q) < 6 /\ q' = Append(q, 2))
    \/ (q # <<>> /\ q' = Tail(q))
====
";
    let bfs_cfg =
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCONSTRAINT Bound\nCHECK_DEADLOCK FALSE\n";
    let bfs_model = TlaSpecModel::from_sources(bfs_tla, bfs_cfg).expect("compile SeqGrowShrinkBfs");
    assert!(bfs_model.is_packed(), "SeqGrowShrinkBfs should compile to packed path");
    let outcome =
        assert_packed_matches_general("SeqGrowShrinkBfs", bfs_model, BfsOptions::default());
    assert!(
        matches!(outcome, CheckOutcome::Ok(stats) if stats.distinct_states == 63),
        "expected 63 distinct states (1+2+4+8+16+32), got {outcome:?}"
    );
}
