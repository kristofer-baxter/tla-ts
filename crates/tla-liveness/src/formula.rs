use std::fmt;

/// Identifier for a state-level predicate evaluated on a single state.
pub type StatePredId = usize;

/// Identifier for an action-level predicate evaluated on a transition `(from, to)`.
pub type ActionPredId = usize;

/// TLA+ / LTL temporal formula AST.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum Formula {
    Bool(bool),
    StatePred(StatePredId),
    ActionPred(ActionPredId),
    Enabled(ActionPredId),
    Not(Box<Formula>),
    And(Vec<Formula>),
    Or(Vec<Formula>),
    /// `[]P` (always).
    Always(Box<Formula>),
    /// `<>P` (eventually).
    Eventually(Box<Formula>),
    /// `P ~> Q` (leads-to, equivalent to `[](P => <>Q)`).
    LeadsTo(Box<Formula>, Box<Formula>),
    /// `[]<>P` (infinitely often / recurrence).
    AlwaysEventually(Box<Formula>),
    /// `<>[]P` (eventually always / stabilization).
    EventuallyAlways(Box<Formula>),
    /// `WF_v(A)` (weak fairness: `<>[] (ENABLED <<A>>_v) => []<> <<A>>_v`).
    WeakFairness(ActionPredId),
    /// `SF_v(A)` (strong fairness: `[]<> (ENABLED <<A>>_v) => []<> <<A>>_v`).
    StrongFairness(ActionPredId),
}

impl Formula {
    pub const fn bool_const(value: bool) -> Self {
        Self::Bool(value)
    }

    pub const fn state(id: StatePredId) -> Self {
        Self::StatePred(id)
    }

    pub const fn action(id: ActionPredId) -> Self {
        Self::ActionPred(id)
    }

    pub const fn enabled(id: ActionPredId) -> Self {
        Self::Enabled(id)
    }

    pub fn negate(inner: Self) -> Self {
        Self::Not(Box::new(inner))
    }

    pub fn and(operands: Vec<Self>) -> Self {
        Self::And(operands)
    }

    pub fn and2(left: Self, right: Self) -> Self {
        Self::And(vec![left, right])
    }

    pub fn or(operands: Vec<Self>) -> Self {
        Self::Or(operands)
    }

    pub fn or2(left: Self, right: Self) -> Self {
        Self::Or(vec![left, right])
    }

    pub fn implies(premise: Self, conclusion: Self) -> Self {
        Self::Or(vec![Self::negate(premise), conclusion])
    }

    pub fn always(inner: Self) -> Self {
        Self::Always(Box::new(inner))
    }

    pub fn eventually(inner: Self) -> Self {
        Self::Eventually(Box::new(inner))
    }

    pub fn leads_to(premise: Self, target: Self) -> Self {
        Self::LeadsTo(Box::new(premise), Box::new(target))
    }

    pub fn always_eventually(inner: Self) -> Self {
        Self::AlwaysEventually(Box::new(inner))
    }

    pub fn eventually_always(inner: Self) -> Self {
        Self::EventuallyAlways(Box::new(inner))
    }

    pub const fn weak_fairness(action_id: ActionPredId) -> Self {
        Self::WeakFairness(action_id)
    }

    pub const fn strong_fairness(action_id: ActionPredId) -> Self {
        Self::StrongFairness(action_id)
    }
}

impl std::ops::Not for Formula {
    type Output = Self;

    fn not(self) -> Self::Output {
        Self::Not(Box::new(self))
    }
}

impl fmt::Display for Formula {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Bool(true) => formatter.write_str("TRUE"),
            Self::Bool(false) => formatter.write_str("FALSE"),
            Self::StatePred(id) => write!(formatter, "P{id}"),
            Self::ActionPred(id) => write!(formatter, "A{id}"),
            Self::Enabled(id) => write!(formatter, "ENABLED(A{id})"),
            Self::Not(inner) => write!(formatter, "~({inner})"),
            Self::And(items) => {
                if items.is_empty() {
                    return formatter.write_str("TRUE");
                }
                formatter.write_str("(")?;
                for (index, item) in items.iter().enumerate() {
                    if index > 0 {
                        formatter.write_str(" /\\ ")?;
                    }
                    write!(formatter, "{item}")?;
                }
                formatter.write_str(")")
            }
            Self::Or(items) => {
                if items.is_empty() {
                    return formatter.write_str("FALSE");
                }
                formatter.write_str("(")?;
                for (index, item) in items.iter().enumerate() {
                    if index > 0 {
                        formatter.write_str(" \\/ ")?;
                    }
                    write!(formatter, "{item}")?;
                }
                formatter.write_str(")")
            }
            Self::Always(inner) => write!(formatter, "[]({inner})"),
            Self::Eventually(inner) => write!(formatter, "<>({inner})"),
            Self::LeadsTo(left, right) => write!(formatter, "({left} ~> {right})"),
            Self::AlwaysEventually(inner) => write!(formatter, "[]<>({inner})"),
            Self::EventuallyAlways(inner) => write!(formatter, "<>[]({inner})"),
            Self::WeakFairness(id) => write!(formatter, "WF(A{id})"),
            Self::StrongFairness(id) => write!(formatter, "SF(A{id})"),
        }
    }
}
