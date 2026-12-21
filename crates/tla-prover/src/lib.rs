pub mod formula;
pub mod obligation;
pub mod ptl;
pub mod sat;
pub mod smt;
pub mod tableau;

pub use formula::{Formula, Term};
pub use obligation::{Model, ModelValue, Obligation, ProofVerdict};
pub use sat::{Lit, SatResult, SatSolver};

pub const DEFAULT_BACKENDS: &[&str] = &["tableau", "smt", "ptl"];

pub fn prove_obligation(obligation: &Obligation, backends: &[&str]) -> ProofVerdict {
    let mut last_reason = "no backends configured".to_string();

    for &backend in backends {
        let verdict = match backend {
            "tableau" => tableau::prove(obligation),
            "smt" => smt::prove(obligation),
            "ptl" => ptl::prove(obligation),
            other => ProofVerdict::Unknown { reason: format!("tla-ts has no {other} backend") },
        };

        match verdict {
            ProofVerdict::Proved { .. } | ProofVerdict::Counterexample { .. } => return verdict,
            ProofVerdict::Unknown { reason } => {
                last_reason = reason;
            }
        }
    }

    ProofVerdict::Unknown { reason: last_reason }
}

pub fn prove_obligation_default(obligation: &Obligation) -> ProofVerdict {
    prove_obligation(obligation, DEFAULT_BACKENDS)
}
