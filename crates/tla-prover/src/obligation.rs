use std::collections::BTreeMap;
use std::fmt;

use crate::formula::Formula;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Obligation {
    pub id: String,
    pub name: String,
    pub hypotheses: Vec<Formula>,
    pub goal: Formula,
}

impl Obligation {
    pub fn new(
        id: impl Into<String>,
        name: impl Into<String>,
        hypotheses: Vec<Formula>,
        goal: Formula,
    ) -> Self {
        Self { id: id.into(), name: name.into(), hypotheses, goal }
    }

    pub fn negated_conjunction(&self) -> Vec<Formula> {
        let mut items = Vec::with_capacity(self.hypotheses.len() + 1);
        items.extend(self.hypotheses.iter().cloned());
        items.push(Formula::negate(self.goal.clone()));
        items
    }

    pub fn contains_temporal(&self) -> bool {
        self.goal.contains_temporal() || self.hypotheses.iter().any(Formula::contains_temporal)
    }

    pub fn contains_quantifiers(&self) -> bool {
        self.goal.contains_quantifiers()
            || self.hypotheses.iter().any(Formula::contains_quantifiers)
    }

    pub fn contains_arithmetic(&self) -> bool {
        self.goal.contains_arithmetic() || self.hypotheses.iter().any(Formula::contains_arithmetic)
    }

    pub fn is_propositional_temporal(&self) -> bool {
        self.goal.is_propositional_temporal()
            && self.hypotheses.iter().all(Formula::is_propositional_temporal)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ModelValue {
    Bool(bool),
    Int(i64),
    Symbol(String),
}

impl fmt::Display for ModelValue {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Bool(value) => write!(formatter, "{}", if *value { "TRUE" } else { "FALSE" }),
            Self::Int(value) => write!(formatter, "{value}"),
            Self::Symbol(symbol) => write!(formatter, "{symbol}"),
        }
    }
}

pub type Model = BTreeMap<String, ModelValue>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProofVerdict {
    Proved { backend: String },
    Counterexample { model: Model },
    Unknown { reason: String },
}

impl ProofVerdict {
    pub fn is_proved(&self) -> bool {
        matches!(self, Self::Proved { .. })
    }

    pub fn is_counterexample(&self) -> bool {
        matches!(self, Self::Counterexample { .. })
    }

    pub fn is_unknown(&self) -> bool {
        matches!(self, Self::Unknown { .. })
    }
}
