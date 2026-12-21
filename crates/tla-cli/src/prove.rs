use std::path::Path;

use serde::Deserialize;
use tla_prover::{Formula, Obligation, ProofVerdict, Term, prove_obligation};
use tla_syntax::{BinaryOp, Expr, ExprKind, Quantifier, UnaryOp, parse_module};

#[derive(Debug, Deserialize)]
#[serde(untagged)]
enum ProveInput {
    List(Vec<ObligationDto>),
    Wrapped { obligations: Vec<ObligationDto> },
    Single(ObligationDto),
}

#[derive(Debug, Deserialize)]
struct ObligationDto {
    #[serde(default)]
    id: Option<String>,
    name: String,
    #[serde(default, alias = "hypotheses")]
    assumptions: Vec<FormulaDto>,
    goal: FormulaDto,
}

#[derive(Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum TermDto {
    Var { name: String },
    Int { value: i64 },
    Bool { value: bool },
    App { func: String, args: Vec<Self> },
    Add { lhs: Box<Self>, rhs: Box<Self> },
    Sub { lhs: Box<Self>, rhs: Box<Self> },
    Mul { lhs: Box<Self>, rhs: Box<Self> },
    SetEnum { elements: Vec<Self> },
    SetUnion { lhs: Box<Self>, rhs: Box<Self> },
    SetInter { lhs: Box<Self>, rhs: Box<Self> },
    SetDiff { lhs: Box<Self>, rhs: Box<Self> },
    Subset { inner: Box<Self> },
}

#[derive(Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum FormulaDto {
    True,
    False,
    Atom { name: String },
    Eq { lhs: TermDto, rhs: TermDto },
    Neq { lhs: TermDto, rhs: TermDto },
    Lt { lhs: TermDto, rhs: TermDto },
    Le { lhs: TermDto, rhs: TermDto },
    Gt { lhs: TermDto, rhs: TermDto },
    Ge { lhs: TermDto, rhs: TermDto },
    Mem { element: TermDto, set: TermDto },
    SubsetEq { lhs: TermDto, rhs: TermDto },
    Not { inner: Box<Self> },
    And { items: Vec<Self> },
    Or { items: Vec<Self> },
    Implies { lhs: Box<Self>, rhs: Box<Self> },
    Iff { lhs: Box<Self>, rhs: Box<Self> },
    Forall { var: String, body: Box<Self> },
    Exists { var: String, body: Box<Self> },
    Always { inner: Box<Self> },
    Eventually { inner: Box<Self> },
    LeadsTo { lhs: Box<Self>, rhs: Box<Self> },
}

impl From<TermDto> for Term {
    fn from(dto: TermDto) -> Self {
        match dto {
            TermDto::Var { name } => Self::var(name),
            TermDto::Int { value } => Self::int(value),
            TermDto::Bool { value } => Self::bool_val(value),
            TermDto::App { func, args } => {
                Self::app(func, args.into_iter().map(Self::from).collect())
            }
            TermDto::Add { lhs, rhs } => Self::plus(Self::from(*lhs), Self::from(*rhs)),
            TermDto::Sub { lhs, rhs } => Self::minus(Self::from(*lhs), Self::from(*rhs)),
            TermDto::Mul { lhs, rhs } => Self::times(Self::from(*lhs), Self::from(*rhs)),
            TermDto::SetEnum { elements } => {
                Self::set_enum(elements.into_iter().map(Self::from).collect())
            }
            TermDto::SetUnion { lhs, rhs } => Self::union(Self::from(*lhs), Self::from(*rhs)),
            TermDto::SetInter { lhs, rhs } => Self::inter(Self::from(*lhs), Self::from(*rhs)),
            TermDto::SetDiff { lhs, rhs } => Self::diff(Self::from(*lhs), Self::from(*rhs)),
            TermDto::Subset { inner } => Self::powerset(Self::from(*inner)),
        }
    }
}

impl From<FormulaDto> for Formula {
    fn from(dto: FormulaDto) -> Self {
        match dto {
            FormulaDto::True => Self::True,
            FormulaDto::False => Self::False,
            FormulaDto::Atom { name } => Self::atom(name),
            FormulaDto::Eq { lhs, rhs } => Self::eq(lhs.into(), rhs.into()),
            FormulaDto::Neq { lhs, rhs } => Self::neq(lhs.into(), rhs.into()),
            FormulaDto::Lt { lhs, rhs } => Self::lt(lhs.into(), rhs.into()),
            FormulaDto::Le { lhs, rhs } => Self::le(lhs.into(), rhs.into()),
            FormulaDto::Gt { lhs, rhs } => Self::gt(lhs.into(), rhs.into()),
            FormulaDto::Ge { lhs, rhs } => Self::ge(lhs.into(), rhs.into()),
            FormulaDto::Mem { element, set } => Self::mem(element.into(), set.into()),
            FormulaDto::SubsetEq { lhs, rhs } => Self::subset_eq(lhs.into(), rhs.into()),
            FormulaDto::Not { inner } => Self::negate(Self::from(*inner)),
            FormulaDto::And { items } => Self::and(items.into_iter().map(Self::from).collect()),
            FormulaDto::Or { items } => Self::or(items.into_iter().map(Self::from).collect()),
            FormulaDto::Implies { lhs, rhs } => Self::implies(Self::from(*lhs), Self::from(*rhs)),
            FormulaDto::Iff { lhs, rhs } => Self::iff(Self::from(*lhs), Self::from(*rhs)),
            FormulaDto::Forall { var, body } => Self::forall(var, Self::from(*body)),
            FormulaDto::Exists { var, body } => Self::exists(var, Self::from(*body)),
            FormulaDto::Always { inner } => Self::always(Self::from(*inner)),
            FormulaDto::Eventually { inner } => Self::eventually(Self::from(*inner)),
            FormulaDto::LeadsTo { lhs, rhs } => Self::leads_to(Self::from(*lhs), Self::from(*rhs)),
        }
    }
}

impl ObligationDto {
    fn into_obligation(self, index: usize) -> Obligation {
        let id = self.id.unwrap_or_else(|| format!("ob_{index}"));
        let hypotheses = self.assumptions.into_iter().map(Formula::from).collect();
        Obligation::new(id, self.name, hypotheses, self.goal.into())
    }
}

pub(crate) fn run_prove_file(path: &Path, backends: &[&str]) -> bool {
    let raw = match std::fs::read_to_string(path) {
        Ok(text) => text,
        Err(err) => {
            eprintln!("Error: failed to read {}: {err}", path.display());
            return false;
        }
    };

    let is_tla = path
        .extension()
        .and_then(|ext| ext.to_str())
        .is_some_and(|ext| ext.eq_ignore_ascii_case("tla"));

    let obligations = if is_tla {
        match load_tla_obligations(&raw, path) {
            Ok(items) => items,
            Err(err) => {
                eprintln!("Error: {err}");
                return false;
            }
        }
    } else {
        match load_json_obligations(&raw, path) {
            Ok(items) => items,
            Err(err) => {
                eprintln!("Error: {err}");
                return false;
            }
        }
    };

    println!("File: {}", path.display());
    if obligations.is_empty() {
        println!("  No proof obligations found.");
        return true;
    }

    let mut all_proved = true;
    for obligation in obligations {
        let verdict = prove_obligation(&obligation, backends);
        match verdict {
            ProofVerdict::Proved { backend } => {
                println!("  PROVED: {} (backend: {backend})", obligation.name);
            }
            ProofVerdict::Counterexample { model } => {
                all_proved = false;
                let assignments = model
                    .iter()
                    .map(|(var, value)| format!("{var} = {value}"))
                    .collect::<Vec<_>>()
                    .join(", ");
                eprintln!("  COUNTEREXAMPLE: {} ({{{assignments}}})", obligation.name);
            }
            ProofVerdict::Unknown { reason } => {
                all_proved = false;
                eprintln!("  UNKNOWN: {}: {reason}", obligation.name);
            }
        }
    }
    all_proved
}

fn load_json_obligations(raw: &str, path: &Path) -> Result<Vec<Obligation>, String> {
    let input: ProveInput = serde_json::from_str(raw)
        .map_err(|err| format!("failed to parse {}: {err}", path.display()))?;
    let dtos = match input {
        ProveInput::List(items) | ProveInput::Wrapped { obligations: items } => items,
        ProveInput::Single(item) => vec![item],
    };
    Ok(dtos.into_iter().enumerate().map(|(index, dto)| dto.into_obligation(index)).collect())
}

fn load_tla_obligations(raw: &str, path: &Path) -> Result<Vec<Obligation>, String> {
    let module = parse_module(raw)
        .map_err(|err| format!("failed to parse TLA+ module {}: {err}", path.display()))?;

    if module.theorems.is_empty() {
        return Err(format!("no THEOREM declarations found in {}", path.display()));
    }

    let mut assumptions = Vec::with_capacity(module.assumptions.len());
    for (index, assume) in module.assumptions.iter().enumerate() {
        let formula = lower_formula(&assume.body, &[]).map_err(|err| {
            let label =
                assume.name.as_deref().map_or_else(|| format!("ASSUME #{index}"), str::to_string);
            format!("failed to lower {label} in {}: {err}", path.display())
        })?;
        assumptions.push(formula);
    }

    let mut obligations = Vec::with_capacity(module.theorems.len());
    for (index, theorem) in module.theorems.into_iter().enumerate() {
        let name = theorem.name.unwrap_or_else(|| format!("theorem_{index}"));
        let goal = lower_formula(&theorem.body, &[]).map_err(|err| {
            format!("failed to lower THEOREM {name} in {}: {err}", path.display())
        })?;
        obligations.push(Obligation::new(format!("thm_{index}"), name, assumptions.clone(), goal));
    }

    Ok(obligations)
}

fn lower_formula(expr: &Expr, bound: &[String]) -> Result<Formula, String> {
    match &expr.kind {
        ExprKind::Bool(value) => Ok(if *value { Formula::True } else { Formula::False }),
        ExprKind::Ident(name) => {
            if bound.iter().any(|var| var == name) {
                Ok(Formula::eq(Term::var(name.clone()), Term::bool_val(true)))
            } else {
                Ok(Formula::atom(name.clone()))
            }
        }
        ExprKind::Unary { op, expr: inner } => match op {
            UnaryOp::Not => Ok(Formula::negate(lower_formula(inner, bound)?)),
            UnaryOp::Box => Ok(Formula::always(lower_formula(inner, bound)?)),
            UnaryOp::Diamond => Ok(Formula::eventually(lower_formula(inner, bound)?)),
            other => Err(format!("unsupported unary operator in formula: {other:?}")),
        },
        ExprKind::Binary { op, left, right } => match op {
            BinaryOp::And => {
                Ok(Formula::and(vec![lower_formula(left, bound)?, lower_formula(right, bound)?]))
            }
            BinaryOp::Or => {
                Ok(Formula::or(vec![lower_formula(left, bound)?, lower_formula(right, bound)?]))
            }
            BinaryOp::Implies => {
                Ok(Formula::implies(lower_formula(left, bound)?, lower_formula(right, bound)?))
            }
            BinaryOp::Iff => {
                Ok(Formula::iff(lower_formula(left, bound)?, lower_formula(right, bound)?))
            }
            BinaryOp::LeadsTo => {
                Ok(Formula::leads_to(lower_formula(left, bound)?, lower_formula(right, bound)?))
            }
            BinaryOp::Eq => Ok(Formula::eq(lower_term(left)?, lower_term(right)?)),
            BinaryOp::Neq => Ok(Formula::neq(lower_term(left)?, lower_term(right)?)),
            BinaryOp::Lt => Ok(Formula::lt(lower_term(left)?, lower_term(right)?)),
            BinaryOp::Le => Ok(Formula::le(lower_term(left)?, lower_term(right)?)),
            BinaryOp::Gt => Ok(Formula::gt(lower_term(left)?, lower_term(right)?)),
            BinaryOp::Ge => Ok(Formula::ge(lower_term(left)?, lower_term(right)?)),
            BinaryOp::In => Ok(Formula::mem(lower_term(left)?, lower_term(right)?)),
            BinaryOp::NotIn => {
                Ok(Formula::negate(Formula::mem(lower_term(left)?, lower_term(right)?)))
            }
            BinaryOp::SubsetEq => Ok(Formula::subset_eq(lower_term(left)?, lower_term(right)?)),
            other => Err(format!("unsupported binary operator in formula: {other:?}")),
        },
        ExprKind::Quantifier { kind, bounds, body } => {
            let mut inner_bound = bound.to_vec();
            for item in bounds {
                inner_bound.extend(item.names.iter().cloned());
            }
            let mut acc = lower_formula(body, &inner_bound)?;
            for item in bounds.iter().rev() {
                let domain = lower_term(&item.domain)?;
                for var_name in item.names.iter().rev() {
                    let guard = Formula::mem(Term::var(var_name.clone()), domain.clone());
                    acc = match kind {
                        Quantifier::Forall => {
                            Formula::forall(var_name.clone(), Formula::implies(guard, acc))
                        }
                        Quantifier::Exists => {
                            Formula::exists(var_name.clone(), Formula::and(vec![guard, acc]))
                        }
                    };
                }
            }
            Ok(acc)
        }
        other => Err(format!("unsupported TLA+ expression in formula position: {other:?}")),
    }
}

fn lower_term(expr: &Expr) -> Result<Term, String> {
    match &expr.kind {
        ExprKind::Ident(name) => Ok(Term::var(name.clone())),
        ExprKind::Int(value) => Ok(Term::int(*value)),
        ExprKind::Bool(value) => Ok(Term::bool_val(*value)),
        ExprKind::Call { name, args } => {
            let lowered = args.iter().map(lower_term).collect::<Result<Vec<_>, _>>()?;
            Ok(Term::app(name.clone(), lowered))
        }
        ExprKind::FuncApply { func, args } => {
            let ExprKind::Ident(name) = &func.kind else {
                return Err(
                    "unsupported higher-order function application in term position".to_string()
                );
            };
            let lowered = args.iter().map(lower_term).collect::<Result<Vec<_>, _>>()?;
            Ok(Term::app(name.clone(), lowered))
        }
        ExprKind::SetEnum(elements) => {
            let lowered = elements.iter().map(lower_term).collect::<Result<Vec<_>, _>>()?;
            Ok(Term::set_enum(lowered))
        }
        ExprKind::Unary { op, expr: inner } => match op {
            UnaryOp::Neg => {
                if let ExprKind::Int(value) = inner.kind
                    && let Some(negated) = value.checked_neg()
                {
                    return Ok(Term::int(negated));
                }
                Ok(Term::minus(Term::int(0), lower_term(inner)?))
            }
            UnaryOp::Subset => Ok(Term::powerset(lower_term(inner)?)),
            other => Err(format!("unsupported unary operator in term: {other:?}")),
        },
        ExprKind::Binary { op, left, right } => match op {
            BinaryOp::Add => Ok(Term::plus(lower_term(left)?, lower_term(right)?)),
            BinaryOp::Sub => Ok(Term::minus(lower_term(left)?, lower_term(right)?)),
            BinaryOp::Mul => Ok(Term::times(lower_term(left)?, lower_term(right)?)),
            BinaryOp::Cup => Ok(Term::union(lower_term(left)?, lower_term(right)?)),
            BinaryOp::Cap => Ok(Term::inter(lower_term(left)?, lower_term(right)?)),
            BinaryOp::SetMinus => Ok(Term::diff(lower_term(left)?, lower_term(right)?)),
            other => Err(format!("unsupported binary operator in term: {other:?}")),
        },
        other => Err(format!("unsupported TLA+ expression in term position: {other:?}")),
    }
}
