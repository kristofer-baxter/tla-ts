use std::collections::BTreeSet;
use std::fmt;

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Term {
    Var(String),
    Int(i64),
    Bool(bool),
    App { func: String, args: Vec<Self> },
    Add(Box<Self>, Box<Self>),
    Sub(Box<Self>, Box<Self>),
    Mul(Box<Self>, Box<Self>),
    SetEnum(Vec<Self>),
    SetUnion(Box<Self>, Box<Self>),
    SetInter(Box<Self>, Box<Self>),
    SetDiff(Box<Self>, Box<Self>),
    Subset(Box<Self>),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Formula {
    True,
    False,
    Atom(String),
    Eq(Term, Term),
    Neq(Term, Term),
    Lt(Term, Term),
    Le(Term, Term),
    Mem(Term, Term),
    SubsetEq(Term, Term),
    Not(Box<Self>),
    And(Vec<Self>),
    Or(Vec<Self>),
    Implies(Box<Self>, Box<Self>),
    Iff(Box<Self>, Box<Self>),
    Forall { var: String, body: Box<Self> },
    Exists { var: String, body: Box<Self> },
    Always(Box<Self>),
    Eventually(Box<Self>),
}

impl Term {
    pub fn var(name: impl Into<String>) -> Self {
        Self::Var(name.into())
    }

    pub fn int(value: i64) -> Self {
        Self::Int(value)
    }

    pub fn bool_val(value: bool) -> Self {
        Self::Bool(value)
    }

    pub fn app(func: impl Into<String>, args: Vec<Self>) -> Self {
        Self::App { func: func.into(), args }
    }

    pub fn plus(lhs: Self, rhs: Self) -> Self {
        Self::Add(Box::new(lhs), Box::new(rhs))
    }

    pub fn minus(lhs: Self, rhs: Self) -> Self {
        Self::Sub(Box::new(lhs), Box::new(rhs))
    }

    pub fn times(lhs: Self, rhs: Self) -> Self {
        Self::Mul(Box::new(lhs), Box::new(rhs))
    }

    pub fn set_enum(elements: Vec<Self>) -> Self {
        Self::SetEnum(elements)
    }

    pub fn union(lhs: Self, rhs: Self) -> Self {
        Self::SetUnion(Box::new(lhs), Box::new(rhs))
    }

    pub fn inter(lhs: Self, rhs: Self) -> Self {
        Self::SetInter(Box::new(lhs), Box::new(rhs))
    }

    pub fn diff(lhs: Self, rhs: Self) -> Self {
        Self::SetDiff(Box::new(lhs), Box::new(rhs))
    }

    pub fn powerset(inner: Self) -> Self {
        Self::Subset(Box::new(inner))
    }

    #[must_use]
    pub fn subst(&self, target: &str, replacement: &Self) -> Self {
        match self {
            Self::Var(name) if name == target => replacement.clone(),
            Self::Var(_) | Self::Int(_) | Self::Bool(_) => self.clone(),
            Self::App { func, args } => Self::App {
                func: func.clone(),
                args: args.iter().map(|arg| arg.subst(target, replacement)).collect(),
            },
            Self::Add(lhs, rhs) => {
                Self::plus(lhs.subst(target, replacement), rhs.subst(target, replacement))
            }
            Self::Sub(lhs, rhs) => {
                Self::minus(lhs.subst(target, replacement), rhs.subst(target, replacement))
            }
            Self::Mul(lhs, rhs) => {
                Self::times(lhs.subst(target, replacement), rhs.subst(target, replacement))
            }
            Self::SetEnum(elements) => Self::SetEnum(
                elements.iter().map(|element| element.subst(target, replacement)).collect(),
            ),
            Self::SetUnion(lhs, rhs) => {
                Self::union(lhs.subst(target, replacement), rhs.subst(target, replacement))
            }
            Self::SetInter(lhs, rhs) => {
                Self::inter(lhs.subst(target, replacement), rhs.subst(target, replacement))
            }
            Self::SetDiff(lhs, rhs) => {
                Self::diff(lhs.subst(target, replacement), rhs.subst(target, replacement))
            }
            Self::Subset(inner) => Self::powerset(inner.subst(target, replacement)),
        }
    }

    pub fn collect_free_vars(&self, out: &mut BTreeSet<String>) {
        match self {
            Self::Var(name) => {
                out.insert(name.clone());
            }
            Self::Int(_) | Self::Bool(_) => {}
            Self::App { args, .. } | Self::SetEnum(args) => {
                for arg in args {
                    arg.collect_free_vars(out);
                }
            }
            Self::Add(lhs, rhs)
            | Self::Sub(lhs, rhs)
            | Self::Mul(lhs, rhs)
            | Self::SetUnion(lhs, rhs)
            | Self::SetInter(lhs, rhs)
            | Self::SetDiff(lhs, rhs) => {
                lhs.collect_free_vars(out);
                rhs.collect_free_vars(out);
            }
            Self::Subset(inner) => inner.collect_free_vars(out),
        }
    }

    pub fn is_set_expr(&self) -> bool {
        matches!(
            self,
            Self::SetEnum(_)
                | Self::SetUnion(_, _)
                | Self::SetInter(_, _)
                | Self::SetDiff(_, _)
                | Self::Subset(_)
        )
    }

    pub fn is_arith_expr(&self) -> bool {
        matches!(self, Self::Int(_) | Self::Add(_, _) | Self::Sub(_, _) | Self::Mul(_, _))
    }

    pub fn contains_arithmetic(&self) -> bool {
        match self {
            Self::Int(_) | Self::Add(_, _) | Self::Sub(_, _) | Self::Mul(_, _) => true,
            Self::Var(_) | Self::Bool(_) => false,
            Self::App { args, .. } | Self::SetEnum(args) => {
                args.iter().any(Self::contains_arithmetic)
            }
            Self::SetUnion(lhs, rhs) | Self::SetInter(lhs, rhs) | Self::SetDiff(lhs, rhs) => {
                lhs.contains_arithmetic() || rhs.contains_arithmetic()
            }
            Self::Subset(inner) => inner.contains_arithmetic(),
        }
    }
}

impl Formula {
    pub fn atom(name: impl Into<String>) -> Self {
        Self::Atom(name.into())
    }

    pub fn eq(lhs: Term, rhs: Term) -> Self {
        Self::Eq(lhs, rhs)
    }

    pub fn neq(lhs: Term, rhs: Term) -> Self {
        Self::Neq(lhs, rhs)
    }

    pub fn lt(lhs: Term, rhs: Term) -> Self {
        Self::Lt(lhs, rhs)
    }

    pub fn le(lhs: Term, rhs: Term) -> Self {
        Self::Le(lhs, rhs)
    }

    pub fn gt(lhs: Term, rhs: Term) -> Self {
        Self::Lt(rhs, lhs)
    }

    pub fn ge(lhs: Term, rhs: Term) -> Self {
        Self::Le(rhs, lhs)
    }

    pub fn mem(element: Term, set: Term) -> Self {
        Self::Mem(element, set)
    }

    pub fn subset_eq(lhs: Term, rhs: Term) -> Self {
        Self::SubsetEq(lhs, rhs)
    }

    pub fn negate(inner: Self) -> Self {
        Self::Not(Box::new(inner))
    }

    pub fn and(items: Vec<Self>) -> Self {
        Self::And(items)
    }

    pub fn or(items: Vec<Self>) -> Self {
        Self::Or(items)
    }

    pub fn implies(lhs: Self, rhs: Self) -> Self {
        Self::Implies(Box::new(lhs), Box::new(rhs))
    }

    pub fn iff(lhs: Self, rhs: Self) -> Self {
        Self::Iff(Box::new(lhs), Box::new(rhs))
    }

    pub fn forall(var: impl Into<String>, body: Self) -> Self {
        Self::Forall { var: var.into(), body: Box::new(body) }
    }

    pub fn exists(var: impl Into<String>, body: Self) -> Self {
        Self::Exists { var: var.into(), body: Box::new(body) }
    }

    pub fn always(inner: Self) -> Self {
        Self::Always(Box::new(inner))
    }

    pub fn eventually(inner: Self) -> Self {
        Self::Eventually(Box::new(inner))
    }

    pub fn leads_to(lhs: Self, rhs: Self) -> Self {
        Self::always(Self::implies(lhs, Self::eventually(rhs)))
    }

    #[must_use]
    pub fn subst(&self, target: &str, replacement: &Term) -> Self {
        match self {
            Self::True | Self::False | Self::Atom(_) => self.clone(),
            Self::Eq(lhs, rhs) => {
                Self::Eq(lhs.subst(target, replacement), rhs.subst(target, replacement))
            }
            Self::Neq(lhs, rhs) => {
                Self::Neq(lhs.subst(target, replacement), rhs.subst(target, replacement))
            }
            Self::Lt(lhs, rhs) => {
                Self::Lt(lhs.subst(target, replacement), rhs.subst(target, replacement))
            }
            Self::Le(lhs, rhs) => {
                Self::Le(lhs.subst(target, replacement), rhs.subst(target, replacement))
            }
            Self::Mem(element, set) => {
                Self::Mem(element.subst(target, replacement), set.subst(target, replacement))
            }
            Self::SubsetEq(lhs, rhs) => {
                Self::SubsetEq(lhs.subst(target, replacement), rhs.subst(target, replacement))
            }
            Self::Not(inner) => Self::negate(inner.subst(target, replacement)),
            Self::And(items) => {
                Self::And(items.iter().map(|item| item.subst(target, replacement)).collect())
            }
            Self::Or(items) => {
                Self::Or(items.iter().map(|item| item.subst(target, replacement)).collect())
            }
            Self::Implies(lhs, rhs) => {
                Self::implies(lhs.subst(target, replacement), rhs.subst(target, replacement))
            }
            Self::Iff(lhs, rhs) => {
                Self::iff(lhs.subst(target, replacement), rhs.subst(target, replacement))
            }
            Self::Forall { var, body } => {
                let (new_var, new_body) = subst_quantified(var, body, target, replacement);
                Self::Forall { var: new_var, body: new_body }
            }
            Self::Exists { var, body } => {
                let (new_var, new_body) = subst_quantified(var, body, target, replacement);
                Self::Exists { var: new_var, body: new_body }
            }
            Self::Always(inner) => Self::always(inner.subst(target, replacement)),
            Self::Eventually(inner) => Self::eventually(inner.subst(target, replacement)),
        }
    }

    pub fn collect_free_vars(&self, out: &mut BTreeSet<String>) {
        match self {
            Self::True | Self::False | Self::Atom(_) => {}
            Self::Eq(lhs, rhs)
            | Self::Neq(lhs, rhs)
            | Self::Lt(lhs, rhs)
            | Self::Le(lhs, rhs)
            | Self::Mem(lhs, rhs)
            | Self::SubsetEq(lhs, rhs) => {
                lhs.collect_free_vars(out);
                rhs.collect_free_vars(out);
            }
            Self::Not(inner) | Self::Always(inner) | Self::Eventually(inner) => {
                inner.collect_free_vars(out);
            }
            Self::And(items) | Self::Or(items) => {
                for item in items {
                    item.collect_free_vars(out);
                }
            }
            Self::Implies(lhs, rhs) | Self::Iff(lhs, rhs) => {
                lhs.collect_free_vars(out);
                rhs.collect_free_vars(out);
            }
            Self::Forall { var, body } | Self::Exists { var, body } => {
                let mut inner_vars = BTreeSet::new();
                body.collect_free_vars(&mut inner_vars);
                inner_vars.remove(var);
                out.extend(inner_vars);
            }
        }
    }

    pub fn contains_temporal(&self) -> bool {
        match self {
            Self::Always(_) | Self::Eventually(_) => true,
            Self::True
            | Self::False
            | Self::Atom(_)
            | Self::Eq(_, _)
            | Self::Neq(_, _)
            | Self::Lt(_, _)
            | Self::Le(_, _)
            | Self::Mem(_, _)
            | Self::SubsetEq(_, _) => false,
            Self::Not(inner)
            | Self::Forall { body: inner, .. }
            | Self::Exists { body: inner, .. } => inner.contains_temporal(),
            Self::And(items) | Self::Or(items) => items.iter().any(Self::contains_temporal),
            Self::Implies(lhs, rhs) | Self::Iff(lhs, rhs) => {
                lhs.contains_temporal() || rhs.contains_temporal()
            }
        }
    }

    pub fn contains_quantifiers(&self) -> bool {
        match self {
            Self::Forall { .. } | Self::Exists { .. } => true,
            Self::True
            | Self::False
            | Self::Atom(_)
            | Self::Eq(_, _)
            | Self::Neq(_, _)
            | Self::Lt(_, _)
            | Self::Le(_, _)
            | Self::Mem(_, _)
            | Self::SubsetEq(_, _) => false,
            Self::Not(inner) | Self::Always(inner) | Self::Eventually(inner) => {
                inner.contains_quantifiers()
            }
            Self::And(items) | Self::Or(items) => items.iter().any(Self::contains_quantifiers),
            Self::Implies(lhs, rhs) | Self::Iff(lhs, rhs) => {
                lhs.contains_quantifiers() || rhs.contains_quantifiers()
            }
        }
    }

    pub fn contains_arithmetic(&self) -> bool {
        match self {
            Self::Lt(_, _) | Self::Le(_, _) => true,
            Self::Eq(lhs, rhs)
            | Self::Neq(lhs, rhs)
            | Self::Mem(lhs, rhs)
            | Self::SubsetEq(lhs, rhs) => lhs.contains_arithmetic() || rhs.contains_arithmetic(),
            Self::True | Self::False | Self::Atom(_) => false,
            Self::Not(inner)
            | Self::Always(inner)
            | Self::Eventually(inner)
            | Self::Forall { body: inner, .. }
            | Self::Exists { body: inner, .. } => inner.contains_arithmetic(),
            Self::And(items) | Self::Or(items) => items.iter().any(Self::contains_arithmetic),
            Self::Implies(lhs, rhs) | Self::Iff(lhs, rhs) => {
                lhs.contains_arithmetic() || rhs.contains_arithmetic()
            }
        }
    }

    pub fn is_propositional_temporal(&self) -> bool {
        match self {
            Self::True | Self::False | Self::Atom(_) => true,
            Self::Not(inner) | Self::Always(inner) | Self::Eventually(inner) => {
                inner.is_propositional_temporal()
            }
            Self::And(items) | Self::Or(items) => items.iter().all(Self::is_propositional_temporal),
            Self::Implies(lhs, rhs) | Self::Iff(lhs, rhs) => {
                lhs.is_propositional_temporal() && rhs.is_propositional_temporal()
            }
            Self::Eq(_, _)
            | Self::Neq(_, _)
            | Self::Lt(_, _)
            | Self::Le(_, _)
            | Self::Mem(_, _)
            | Self::SubsetEq(_, _)
            | Self::Forall { .. }
            | Self::Exists { .. } => false,
        }
    }
}

fn subst_quantified(
    var: &str,
    body: &Formula,
    target: &str,
    replacement: &Term,
) -> (String, Box<Formula>) {
    if var == target {
        return (var.to_string(), Box::new(body.clone()));
    }
    let mut repl_free = BTreeSet::new();
    replacement.collect_free_vars(&mut repl_free);
    if !repl_free.contains(var) {
        return (var.to_string(), Box::new(body.subst(target, replacement)));
    }
    let mut body_free = BTreeSet::new();
    body.collect_free_vars(&mut body_free);
    if !body_free.contains(target) {
        return (var.to_string(), Box::new(body.clone()));
    }
    let mut avoid = body_free;
    avoid.extend(repl_free);
    avoid.insert(target.to_string());
    let mut suffix = 0usize;
    let fresh = loop {
        let candidate = format!("{var}__{suffix}");
        if !avoid.contains(&candidate) {
            break candidate;
        }
        suffix += 1;
    };
    let renamed = body.subst(var, &Term::var(fresh.clone()));
    (fresh, Box::new(renamed.subst(target, replacement)))
}

impl fmt::Display for Term {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Var(name) => write!(formatter, "{name}"),
            Self::Int(value) => write!(formatter, "{value}"),
            Self::Bool(value) => write!(formatter, "{}", if *value { "TRUE" } else { "FALSE" }),
            Self::App { func, args } => {
                write!(formatter, "{func}(")?;
                for (index, arg) in args.iter().enumerate() {
                    if index > 0 {
                        write!(formatter, ", ")?;
                    }
                    write!(formatter, "{arg}")?;
                }
                write!(formatter, ")")
            }
            Self::Add(lhs, rhs) => write!(formatter, "({lhs} + {rhs})"),
            Self::Sub(lhs, rhs) => write!(formatter, "({lhs} - {rhs})"),
            Self::Mul(lhs, rhs) => write!(formatter, "({lhs} * {rhs})"),
            Self::SetEnum(elements) => {
                write!(formatter, "{{")?;
                for (index, element) in elements.iter().enumerate() {
                    if index > 0 {
                        write!(formatter, ", ")?;
                    }
                    write!(formatter, "{element}")?;
                }
                write!(formatter, "}}")
            }
            Self::SetUnion(lhs, rhs) => write!(formatter, "({lhs} \\cup {rhs})"),
            Self::SetInter(lhs, rhs) => write!(formatter, "({lhs} \\cap {rhs})"),
            Self::SetDiff(lhs, rhs) => write!(formatter, "({lhs} \\ {rhs})"),
            Self::Subset(inner) => write!(formatter, "(SUBSET {inner})"),
        }
    }
}

impl fmt::Display for Formula {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::True => write!(formatter, "TRUE"),
            Self::False => write!(formatter, "FALSE"),
            Self::Atom(name) => write!(formatter, "{name}"),
            Self::Eq(lhs, rhs) => write!(formatter, "({lhs} = {rhs})"),
            Self::Neq(lhs, rhs) => write!(formatter, "({lhs} /= {rhs})"),
            Self::Lt(lhs, rhs) => write!(formatter, "({lhs} < {rhs})"),
            Self::Le(lhs, rhs) => write!(formatter, "({lhs} <= {rhs})"),
            Self::Mem(element, set) => write!(formatter, "({element} \\in {set})"),
            Self::SubsetEq(lhs, rhs) => write!(formatter, "({lhs} \\subseteq {rhs})"),
            Self::Not(inner) => write!(formatter, "~{inner}"),
            Self::And(items) => {
                if items.is_empty() {
                    return write!(formatter, "TRUE");
                }
                write!(formatter, "(")?;
                for (index, item) in items.iter().enumerate() {
                    if index > 0 {
                        write!(formatter, " /\\ ")?;
                    }
                    write!(formatter, "{item}")?;
                }
                write!(formatter, ")")
            }
            Self::Or(items) => {
                if items.is_empty() {
                    return write!(formatter, "FALSE");
                }
                write!(formatter, "(")?;
                for (index, item) in items.iter().enumerate() {
                    if index > 0 {
                        write!(formatter, " \\/ ")?;
                    }
                    write!(formatter, "{item}")?;
                }
                write!(formatter, ")")
            }
            Self::Implies(lhs, rhs) => write!(formatter, "({lhs} => {rhs})"),
            Self::Iff(lhs, rhs) => write!(formatter, "({lhs} <=> {rhs})"),
            Self::Forall { var, body } => write!(formatter, "(\\A {var} : {body})"),
            Self::Exists { var, body } => write!(formatter, "(\\E {var} : {body})"),
            Self::Always(inner) => write!(formatter, "[]{inner}"),
            Self::Eventually(inner) => write!(formatter, "<>{inner}"),
        }
    }
}
