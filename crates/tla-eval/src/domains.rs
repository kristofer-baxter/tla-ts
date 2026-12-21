use std::collections::BTreeMap;
use std::sync::Arc;

use tla_core::{Value, intern};
pub use tla_oxc::{
    DEFAULT_INT_MAX, DEFAULT_INT_MIN, DEFAULT_MAX_ARG_TUPLES, DEFAULT_MAX_ARRAY_LENGTH,
    DEFAULT_STATE_DOMAIN_LIMIT, DomainOptions, cartesian_product,
};
use tla_oxc::{DomainDescriptor, DomainRung, ParamPlan, build_rungs};

use crate::ir::{null_value, undefined_value};

/// Environment of resolved type aliases and top-level scalar constants (for `typeof X` and `UpTo<N>`).
#[derive(Debug, Default, Clone)]
pub struct TypeEnv {
    pub aliases: BTreeMap<String, DomainDescriptor>,
    pub const_values: BTreeMap<String, Value>,
    pub up_to_aliases: BTreeMap<String, bool>,
}

/// Result of resolving a TypeScript type to a finite list of `Value`s.
#[derive(Debug, Clone)]
pub enum DomainResolution {
    Finite(Vec<Value>),
    Unsupported(String),
}

/// Resolves a domain descriptor for an uninitialized state variable at rung 0.
pub fn resolve_state_domain(
    descriptor: &DomainDescriptor,
    env: &TypeEnv,
    options: DomainOptions,
) -> DomainResolution {
    let rungs = build_rungs(options);
    resolve_at_rung(descriptor, env, &rungs[0], DEFAULT_STATE_DOMAIN_LIMIT, 0)
}

/// Resolves a domain descriptor at a specific rung index (`0..=2`).
pub fn resolve_domain(
    descriptor: &DomainDescriptor,
    env: &TypeEnv,
    options: DomainOptions,
) -> DomainResolution {
    let rungs = build_rungs(options);
    resolve_at_rung(descriptor, env, &rungs[0], options.max_arg_tuples, 0)
}

/// Generates argument tuples for a function's parameters, automatically shrinking
/// across rungs when the cartesian product exceeds `options.max_arg_tuples` (default 10,000).
pub fn generate_param_tuples(
    params: &[ParamPlan],
    env: &TypeEnv,
    options: DomainOptions,
) -> Result<Vec<Vec<Value>>, String> {
    if params.is_empty() {
        return Ok(vec![Vec::new()]);
    }
    let rungs = build_rungs(options);
    let mut last_size_error = String::new();

    for rung in &rungs {
        let mut param_domains: Vec<Vec<Value>> = Vec::with_capacity(params.len());
        let mut total_count: usize = 1;
        let mut exceeded = false;

        for param in params {
            if param.is_rest {
                return Err(format!("rest parameter ...{} is not supported", param.name));
            }
            let Some(domain) = &param.domain else {
                return Err(format!("parameter '{}' has no type annotation", param.name));
            };
            let mut values = match resolve_at_rung(domain, env, rung, options.max_arg_tuples, 0) {
                DomainResolution::Finite(vals) => vals,
                DomainResolution::Unsupported(reason) => {
                    return Err(format!("parameter '{}': {reason}", param.name));
                }
            };
            if param.optional && !values.iter().any(|val| *val == undefined_value()) {
                values.push(undefined_value());
            }
            total_count = total_count.saturating_mul(values.len());
            if total_count > options.max_arg_tuples {
                exceeded = true;
                last_size_error = format!(
                    "parameter domain product ({total_count}) exceeds limit {}",
                    options.max_arg_tuples
                );
                break;
            }
            param_domains.push(values);
        }

        if !exceeded {
            return Ok(cartesian_product(&param_domains));
        }
    }

    Err(last_size_error)
}

fn unknown_values() -> Vec<Value> {
    vec![
        undefined_value(),
        null_value(),
        Value::Int(0),
        Value::str(""),
        Value::Bool(true),
        Value::Record(Arc::from([])),
        Value::Tuple(Arc::from([])),
    ]
}

#[expect(
    clippy::too_many_lines,
    reason = "dispatch/lowering function kept unified to preserve control flow and parity"
)]
fn resolve_at_rung(
    descriptor: &DomainDescriptor,
    env: &TypeEnv,
    rung: &DomainRung,
    limit: usize,
    depth: usize,
) -> DomainResolution {
    if depth > 16 {
        return DomainResolution::Unsupported("recursive type exceeds depth limit".to_owned());
    }
    match descriptor {
        DomainDescriptor::Number => {
            let mut values = Vec::new();
            let mut current = rung.int_min;
            while current <= rung.int_max {
                values.push(Value::Int(current));
                current += 1;
            }
            DomainResolution::Finite(values)
        }
        DomainDescriptor::Boolean => {
            DomainResolution::Finite(vec![Value::Bool(false), Value::Bool(true)])
        }
        DomainDescriptor::String => {
            DomainResolution::Finite(rung.strings.iter().map(|text| Value::str(text)).collect())
        }
        DomainDescriptor::Null => DomainResolution::Finite(vec![null_value()]),
        DomainDescriptor::Undefined | DomainDescriptor::Void => {
            DomainResolution::Finite(vec![undefined_value()])
        }
        DomainDescriptor::Unknown => DomainResolution::Finite(unknown_values()),
        DomainDescriptor::Never => DomainResolution::Finite(Vec::new()),
        DomainDescriptor::NumberLiteral { value } => {
            if value.fract() == 0.0
                && *value >= -9_007_199_254_740_991.0
                && *value <= 9_007_199_254_740_991.0
            {
                #[expect(
                    clippy::cast_possible_truncation,
                    reason = "value is range-checked or bit-masked before narrowing cast"
                )]
                let as_i64 = *value as i64;
                DomainResolution::Finite(vec![Value::Int(as_i64)])
            } else {
                DomainResolution::Unsupported(format!("non-integer number literal {value}"))
            }
        }
        DomainDescriptor::StringLiteral { value } => {
            DomainResolution::Finite(vec![Value::str(value)])
        }
        DomainDescriptor::BooleanLiteral { value } => {
            DomainResolution::Finite(vec![Value::Bool(*value)])
        }
        DomainDescriptor::Union { members } => {
            let mut out = Vec::new();
            for member in members {
                match resolve_at_rung(member, env, rung, limit, depth + 1) {
                    DomainResolution::Finite(vals) => {
                        for val in vals {
                            if !out.contains(&val) {
                                out.push(val);
                            }
                        }
                    }
                    DomainResolution::Unsupported(reason) => {
                        return DomainResolution::Unsupported(reason);
                    }
                }
            }
            DomainResolution::Finite(out)
        }
        DomainDescriptor::Array { element, .. } => {
            let elem_vals = match resolve_at_rung(element, env, rung, limit, depth + 1) {
                DomainResolution::Finite(vals) => vals,
                DomainResolution::Unsupported(reason) => {
                    return DomainResolution::Unsupported(reason);
                }
            };
            let mut arrays = Vec::new();
            arrays.push(Value::Tuple(Arc::from([])));
            let mut prev_level: Vec<Vec<Value>> = vec![Vec::new()];
            for _len in 1..=rung.max_len {
                let mut next_level = Vec::new();
                for prefix in &prev_level {
                    for elem in &elem_vals {
                        if arrays.len() >= limit {
                            return DomainResolution::Unsupported(format!(
                                "array domain exceeds {limit} values"
                            ));
                        }
                        let mut item = Vec::with_capacity(prefix.len() + 1);
                        item.extend_from_slice(prefix);
                        item.push(elem.clone());
                        arrays.push(Value::Tuple(Arc::from(item.as_slice())));
                        next_level.push(item);
                    }
                }
                prev_level = next_level;
            }
            DomainResolution::Finite(arrays)
        }
        DomainDescriptor::Tuple { elements } => {
            let mut slots = Vec::with_capacity(elements.len());
            let mut total: usize = 1;
            for elem in elements {
                match resolve_at_rung(elem, env, rung, limit, depth + 1) {
                    DomainResolution::Finite(vals) => {
                        total = total.saturating_mul(vals.len());
                        if total > limit {
                            return DomainResolution::Unsupported(format!(
                                "tuple domain ({total}) exceeds {limit} values"
                            ));
                        }
                        slots.push(vals);
                    }
                    DomainResolution::Unsupported(reason) => {
                        return DomainResolution::Unsupported(reason);
                    }
                }
            }
            let tuples = cartesian_product(&slots)
                .into_iter()
                .map(|elems| Value::Tuple(Arc::from(elems)))
                .collect();
            DomainResolution::Finite(tuples)
        }
        DomainDescriptor::Set { element, .. } => {
            let elem_vals = match resolve_at_rung(element, env, rung, limit, depth + 1) {
                DomainResolution::Finite(vals) => vals,
                DomainResolution::Unsupported(reason) => {
                    return DomainResolution::Unsupported(reason);
                }
            };
            if elem_vals.len() >= 14 || (1usize << elem_vals.len()) > limit {
                return DomainResolution::Unsupported(format!(
                    "Set domain 2^{} exceeds {limit} values",
                    elem_vals.len()
                ));
            }
            let subset_count = 1usize << elem_vals.len();
            let mut subsets = Vec::with_capacity(subset_count);
            for mask in 0..subset_count {
                let mut members = Vec::new();
                for (bit, elem) in elem_vals.iter().enumerate() {
                    if (mask & (1usize << bit)) != 0 {
                        members.push(elem.clone());
                    }
                }
                subsets.push(Value::OrderedSet(Arc::from(members)));
            }
            DomainResolution::Finite(subsets)
        }
        DomainDescriptor::Map { key, value, .. } => {
            let keys = match resolve_at_rung(key, env, rung, limit, depth + 1) {
                DomainResolution::Finite(vals) => vals,
                DomainResolution::Unsupported(reason) => {
                    return DomainResolution::Unsupported(reason);
                }
            };
            let vals = match resolve_at_rung(value, env, rung, limit, depth + 1) {
                DomainResolution::Finite(v) => v,
                DomainResolution::Unsupported(reason) => {
                    return DomainResolution::Unsupported(reason);
                }
            };
            let choices_per_key = vals.len() + 1;
            let mut total: usize = 1;
            for _ in 0..keys.len() {
                total = total.saturating_mul(choices_per_key);
                if total > limit {
                    return DomainResolution::Unsupported(format!(
                        "Map domain exceeds {limit} values"
                    ));
                }
            }
            let mut maps: Vec<Vec<(Value, Value)>> = vec![Vec::new()];
            for k in &keys {
                let mut next_maps = Vec::with_capacity(maps.len() * choices_per_key);
                for existing in &maps {
                    next_maps.push(existing.clone());
                    for v in &vals {
                        let mut extended = Vec::with_capacity(existing.len() + 1);
                        extended.extend_from_slice(existing);
                        extended.push((k.clone(), v.clone()));
                        next_maps.push(extended);
                    }
                }
                maps = next_maps;
            }
            DomainResolution::Finite(
                maps.into_iter().map(|entries| Value::Map(Arc::from(entries))).collect(),
            )
        }
        DomainDescriptor::Object { fields } => {
            let mut field_names = Vec::with_capacity(fields.len());
            let mut field_domains = Vec::with_capacity(fields.len());
            let mut total: usize = 1;
            for field in fields {
                let mut vals = match resolve_at_rung(&field.domain, env, rung, limit, depth + 1) {
                    DomainResolution::Finite(v) => v,
                    DomainResolution::Unsupported(reason) => {
                        return DomainResolution::Unsupported(reason);
                    }
                };
                if field.optional && !vals.iter().any(|val| *val == undefined_value()) {
                    vals.push(undefined_value());
                }
                total = total.saturating_mul(vals.len());
                if total > limit {
                    return DomainResolution::Unsupported(format!(
                        "object domain ({total}) exceeds {limit} values"
                    ));
                }
                field_names.push(intern(&field.name));
                field_domains.push(vals);
            }
            let records = cartesian_product(&field_domains)
                .into_iter()
                .map(|vals| {
                    let pairs = field_names.iter().copied().zip(vals).collect::<Vec<_>>();
                    Value::record(pairs)
                })
                .collect();
            DomainResolution::Finite(records)
        }
        DomainDescriptor::Reference { name, type_args } => {
            resolve_reference(name, type_args, env, rung, limit, depth)
        }
        DomainDescriptor::Any => {
            DomainResolution::Unsupported("type 'any' is not finite".to_owned())
        }
        DomainDescriptor::BigInt => {
            DomainResolution::Unsupported("type 'bigint' is not supported".to_owned())
        }
        DomainDescriptor::Symbol => {
            DomainResolution::Unsupported("type 'symbol' is not supported".to_owned())
        }
        DomainDescriptor::Function { .. } => {
            DomainResolution::Unsupported("function-typed parameter is not supported".to_owned())
        }
        DomainDescriptor::Intersection { .. } => {
            DomainResolution::Unsupported("intersection type is not supported".to_owned())
        }
    }
}

fn resolve_reference(
    name: &str,
    type_args: &[DomainDescriptor],
    env: &TypeEnv,
    rung: &DomainRung,
    limit: usize,
    depth: usize,
) -> DomainResolution {
    if let Some(const_name) = name.strip_prefix("typeof ") {
        if let Some(val) = env.const_values.get(const_name.trim()) {
            return DomainResolution::Finite(vec![val.clone()]);
        }
        return DomainResolution::Unsupported(format!("unknown constant in '{name}'"));
    }

    if env.up_to_aliases.get(name).copied().unwrap_or(false) && type_args.len() == 1 {
        if let DomainResolution::Finite(bound_vals) =
            resolve_at_rung(&type_args[0], env, rung, limit, depth + 1)
            && bound_vals.len() == 1
            && let Value::Int(max_n) = bound_vals[0]
            && max_n >= 0
        {
            let count = usize::try_from(max_n + 1).unwrap_or(usize::MAX);
            if count > limit {
                return DomainResolution::Unsupported(format!(
                    "{name}<{max_n}> exceeds limit {limit}"
                ));
            }
            let values = (0..=max_n).map(Value::Int).collect();
            return DomainResolution::Finite(values);
        }
        return DomainResolution::Unsupported(format!("cannot evaluate {name}<...> bound"));
    }

    if let Some(alias) = env.aliases.get(name) {
        return resolve_at_rung(alias, env, rung, limit, depth + 1);
    }

    DomainResolution::Unsupported(format!("unresolved type reference '{name}'"))
}
