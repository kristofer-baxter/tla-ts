use std::collections::HashMap;
use std::fmt;

use tla_core::{Symbol, intern};
pub use tla_oxc::{
    DEFAULT_INT_MAX, DEFAULT_INT_MIN, DEFAULT_MAX_ARG_TUPLES, DEFAULT_MAX_ARRAY_LENGTH,
    DomainOptions, cartesian_product,
};
use tla_oxc::{DomainDescriptor, DomainRung, ParamPlan, build_rungs};

use crate::heap::{HeapState, JsObject};
use crate::value::{JsVal, format_js_number};

/// Heap-independent argument value template, materialized into a `HeapState` per transition.
#[derive(Clone, Debug)]
pub enum ArgTemplate {
    Undefined,
    Null,
    Bool(bool),
    Num(f64),
    Str(Symbol),
    Array(Vec<ArgTemplate>),
    Object(Vec<(Symbol, ArgTemplate)>),
}

impl ArgTemplate {
    /// Materializes this template into `heap` as a `JsVal`.
    pub fn materialize(&self, heap: &mut HeapState) -> JsVal {
        match self {
            Self::Undefined => JsVal::Undefined,
            Self::Null => JsVal::Null,
            Self::Bool(value) => JsVal::Bool(*value),
            Self::Num(value) => JsVal::Num(*value),
            Self::Str(sym) => JsVal::Str(*sym),
            Self::Array(items) => {
                let vals = items.iter().map(|item| item.materialize(heap)).collect();
                JsVal::Obj(heap.alloc_obj(JsObject::Array(vals)))
            }
            Self::Object(fields) => {
                let props = fields.iter().map(|(key, val)| (*key, val.materialize(heap))).collect();
                JsVal::Obj(heap.alloc_obj(JsObject::Plain {
                    proto: None,
                    props,
                    accessors: Vec::new(),
                }))
            }
        }
    }
}

impl fmt::Display for ArgTemplate {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Undefined => formatter.write_str("undefined"),
            Self::Null => formatter.write_str("null"),
            Self::Bool(value) => write!(formatter, "{value}"),
            Self::Num(value) => formatter.write_str(&format_js_number(*value)),
            Self::Str(sym) => sym.with_str(|text| write!(formatter, "{text:?}")),
            Self::Array(items) => {
                let parts: Vec<String> = items.iter().map(ToString::to_string).collect();
                write!(formatter, "[{}]", parts.join(", "))
            }
            Self::Object(fields) => {
                let parts: Vec<String> =
                    fields.iter().map(|(key, val)| format!("{key}: {val}")).collect();
                write!(formatter, "{{ {} }}", parts.join(", "))
            }
        }
    }
}

/// Environment of resolved TypeScript type aliases.
#[derive(Debug, Default, Clone)]
pub struct TypeEnv {
    pub aliases: HashMap<String, DomainDescriptor>,
}

/// Resolves a `DomainDescriptor` to a finite list of `ArgTemplate` values.
pub fn resolve_domain(
    descriptor: &DomainDescriptor,
    env: &TypeEnv,
    options: DomainOptions,
) -> Result<Vec<ArgTemplate>, String> {
    let rungs = build_rungs(options);
    resolve_at_rung(descriptor, env, &rungs[0], options.max_arg_tuples, 0)
}

/// Generates argument tuples for a function's parameters, shrinking across rungs if needed.
pub fn generate_param_tuples(
    params: &[ParamPlan],
    env: &TypeEnv,
    options: DomainOptions,
) -> Result<Vec<Vec<ArgTemplate>>, String> {
    if params.is_empty() {
        return Ok(vec![Vec::new()]);
    }
    let rungs = build_rungs(options);
    let mut last_error = String::new();

    for rung in &rungs {
        let mut param_domains: Vec<Vec<ArgTemplate>> = Vec::with_capacity(params.len());
        let mut total = 1usize;
        let mut exceeded = false;

        for param in params {
            if param.is_rest {
                return Err(format!("rest parameter ...{} is not supported", param.name));
            }
            let Some(domain) = &param.domain else {
                return Err(format!("parameter '{}' has no type annotation", param.name));
            };
            let mut vals = resolve_at_rung(domain, env, rung, options.max_arg_tuples, 0)?;
            if param.optional && !vals.iter().any(|val| matches!(val, ArgTemplate::Undefined)) {
                vals.push(ArgTemplate::Undefined);
            }
            total = total.saturating_mul(vals.len());
            if total > options.max_arg_tuples {
                exceeded = true;
                last_error = format!(
                    "parameter domain product ({total}) exceeds limit {}",
                    options.max_arg_tuples
                );
                break;
            }
            param_domains.push(vals);
        }

        if !exceeded {
            return Ok(cartesian_product(&param_domains));
        }
    }

    Err(last_error)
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
) -> Result<Vec<ArgTemplate>, String> {
    if depth > 16 {
        return Err(String::from("recursive type alias depth exceeded"));
    }
    match descriptor {
        DomainDescriptor::Undefined | DomainDescriptor::Void => Ok(vec![ArgTemplate::Undefined]),
        DomainDescriptor::Null => Ok(vec![ArgTemplate::Null]),
        DomainDescriptor::Never => Ok(Vec::new()),
        DomainDescriptor::Boolean => Ok(vec![ArgTemplate::Bool(false), ArgTemplate::Bool(true)]),
        DomainDescriptor::BooleanLiteral { value } => Ok(vec![ArgTemplate::Bool(*value)]),
        DomainDescriptor::NumberLiteral { value } => Ok(vec![ArgTemplate::Num(*value)]),
        DomainDescriptor::StringLiteral { value } => Ok(vec![ArgTemplate::Str(intern(value))]),
        DomainDescriptor::Number => {
            let mut vals = Vec::new();
            for num in rung.int_min..=rung.int_max {
                #[expect(
                    clippy::cast_precision_loss,
                    reason = "ECMAScript Number is IEEE-754 f64; integer-to-f64 conversion matches JS semantics"
                )]
                vals.push(ArgTemplate::Num(num as f64));
            }
            Ok(vals)
        }
        DomainDescriptor::String => {
            Ok(rung.strings.iter().map(|text| ArgTemplate::Str(intern(text))).collect())
        }
        DomainDescriptor::Union { members } => {
            let mut out = Vec::new();
            for member in members {
                let sub = resolve_at_rung(member, env, rung, limit, depth + 1)?;
                for item in sub {
                    out.push(item);
                    if out.len() > limit {
                        return Err(format!("union domain exceeds limit {limit}"));
                    }
                }
            }
            Ok(out)
        }
        DomainDescriptor::Tuple { elements } => {
            let mut domains = Vec::with_capacity(elements.len());
            for elem in elements {
                domains.push(resolve_at_rung(elem, env, rung, limit, depth + 1)?);
            }
            Ok(cartesian_product(&domains).into_iter().map(ArgTemplate::Array).collect())
        }
        DomainDescriptor::Array { element, .. } => {
            let elem_vals = resolve_at_rung(element, env, rung, limit, depth + 1)?;
            let mut out = vec![ArgTemplate::Array(Vec::new())];
            let mut current = vec![Vec::new()];
            for _ in 0..rung.max_len {
                let mut next = Vec::new();
                for prefix in &current {
                    for val in &elem_vals {
                        let mut arr = prefix.clone();
                        arr.push(val.clone());
                        out.push(ArgTemplate::Array(arr.clone()));
                        if out.len() > limit {
                            return Err(format!("array domain exceeds limit {limit}"));
                        }
                        next.push(arr);
                    }
                }
                current = next;
            }
            Ok(out)
        }
        DomainDescriptor::Object { fields } => {
            let mut field_names = Vec::with_capacity(fields.len());
            let mut field_domains = Vec::with_capacity(fields.len());
            for field in fields {
                let mut vals = resolve_at_rung(&field.domain, env, rung, limit, depth + 1)?;
                if field.optional && !vals.iter().any(|val| matches!(val, ArgTemplate::Undefined)) {
                    vals.push(ArgTemplate::Undefined);
                }
                field_names.push(intern(&field.name));
                field_domains.push(vals);
            }
            Ok(cartesian_product(&field_domains)
                .into_iter()
                .map(|tuple| {
                    let props = field_names.iter().copied().zip(tuple).collect();
                    ArgTemplate::Object(props)
                })
                .collect())
        }
        DomainDescriptor::Reference { name, type_args } => {
            if name == "Record" && type_args.len() == 2 {
                let keys = resolve_at_rung(&type_args[0], env, rung, limit, depth + 1)?;
                let vals = resolve_at_rung(&type_args[1], env, rung, limit, depth + 1)?;
                let mut key_syms = Vec::with_capacity(keys.len());
                for key in keys {
                    match key {
                        ArgTemplate::Str(sym) => key_syms.push(sym),
                        ArgTemplate::Num(num) => key_syms.push(intern(&format_js_number(num))),
                        _ => return Err(String::from("Record key must be string or number")),
                    }
                }
                let domains = vec![vals; key_syms.len()];
                return Ok(cartesian_product(&domains)
                    .into_iter()
                    .map(|tuple| ArgTemplate::Object(key_syms.iter().copied().zip(tuple).collect()))
                    .collect());
            }
            if let Some(aliased) = env.aliases.get(name) {
                return resolve_at_rung(aliased, env, rung, limit, depth + 1);
            }
            Err(format!("unresolved type reference '{name}'"))
        }
        other => Err(format!("unsupported domain descriptor {other:?}")),
    }
}
