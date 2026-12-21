use std::sync::Arc;

use tla_core::{Symbol, Value};

use crate::error::TlaSyntaxError;
use crate::eval::{CompiledExceptPath, CompiledExpr, EvalCtx, TlaSpecModel};
use crate::eval_helpers::map_find_index;

impl TlaSpecModel {
    pub(crate) fn apply_except_update(
        &self,
        target: &Value,
        path: &[CompiledExceptPath],
        value_expr: &CompiledExpr,
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<Value, TlaSyntaxError> {
        let Some((head, tail)) = path.split_first() else {
            return self.eval_value(value_expr, ctx.with_except_old(Some(target)), locals);
        };
        match head {
            CompiledExceptPath::Index(index_exprs) => {
                self.apply_except_index(target, index_exprs, tail, value_expr, ctx, locals)
            }
            CompiledExceptPath::Field(field) => {
                self.apply_except_field(target, *field, tail, value_expr, ctx, locals)
            }
        }
    }

    fn apply_except_index(
        &self,
        target: &Value,
        index_exprs: &[CompiledExpr],
        tail: &[CompiledExceptPath],
        value_expr: &CompiledExpr,
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<Value, TlaSyntaxError> {
        let key_ctx = ctx.with_except_old(None);
        let key = if index_exprs.len() == 1 {
            self.eval_value(&index_exprs[0], key_ctx, locals)?
        } else {
            let mut elems = Vec::with_capacity(index_exprs.len());
            for expr in index_exprs {
                elems.push(self.eval_value(expr, key_ctx, locals)?);
            }
            Value::tuple(elems)
        };
        match target {
            Value::Map(entries) => {
                let Some(pos) = map_find_index(entries, &key) else {
                    return Ok(target.clone());
                };
                let updated =
                    self.apply_except_update(&entries[pos].1, tail, value_expr, ctx, locals)?;
                Ok(replace_map_entry(target, entries, pos, updated))
            }
            Value::Tuple(elems) => {
                let Value::Int(idx) = key else {
                    return Ok(target.clone());
                };
                if idx < 1 {
                    return Ok(target.clone());
                }
                let pos = usize::try_from(idx - 1).unwrap_or(usize::MAX);
                if pos >= elems.len() {
                    return Ok(target.clone());
                }
                let updated =
                    self.apply_except_update(&elems[pos], tail, value_expr, ctx, locals)?;
                if elems[pos] == updated {
                    return Ok(target.clone());
                }
                let mut updated_opt = Some(updated);
                let new_elems: Arc<[Value]> = elems
                    .iter()
                    .enumerate()
                    .map(|(i, v)| {
                        if i == pos {
                            updated_opt.take().unwrap_or_else(|| v.clone())
                        } else {
                            v.clone()
                        }
                    })
                    .collect();
                Ok(Value::Tuple(new_elems))
            }
            Value::Record(fields) => {
                let Value::Str(sym) = key else {
                    return Ok(target.clone());
                };
                let Some(pos) = fields.iter().position(|(k, _)| *k == sym) else {
                    return Ok(target.clone());
                };
                let updated =
                    self.apply_except_update(&fields[pos].1, tail, value_expr, ctx, locals)?;
                Ok(replace_record_field(target, fields, pos, updated))
            }
            other => Err(TlaSyntaxError::eval(format!("EXCEPT ![...] on non-function {other}"))),
        }
    }

    fn apply_except_field(
        &self,
        target: &Value,
        field: Symbol,
        tail: &[CompiledExceptPath],
        value_expr: &CompiledExpr,
        ctx: EvalCtx<'_>,
        locals: &mut Vec<Value>,
    ) -> Result<Value, TlaSyntaxError> {
        match target {
            Value::Record(fields) => {
                let Some(pos) = fields.iter().position(|(k, _)| *k == field) else {
                    return Ok(target.clone());
                };
                let updated =
                    self.apply_except_update(&fields[pos].1, tail, value_expr, ctx, locals)?;
                Ok(replace_record_field(target, fields, pos, updated))
            }
            Value::Map(entries) => {
                let Some(pos) = map_find_index(entries, &Value::Str(field)) else {
                    return Ok(target.clone());
                };
                let updated =
                    self.apply_except_update(&entries[pos].1, tail, value_expr, ctx, locals)?;
                Ok(replace_map_entry(target, entries, pos, updated))
            }
            Value::Tuple(_) => Ok(target.clone()),
            other => Err(TlaSyntaxError::eval(format!("EXCEPT !.{field} on non-record {other}"))),
        }
    }
}

fn replace_map_entry(
    target: &Value,
    entries: &[(Value, Value)],
    pos: usize,
    updated: Value,
) -> Value {
    if entries[pos].1 == updated {
        return target.clone();
    }
    let mut updated_opt = Some(updated);
    let new_entries: Arc<[(Value, Value)]> = entries
        .iter()
        .enumerate()
        .map(|(idx, (k, v))| {
            if idx == pos {
                (k.clone(), updated_opt.take().unwrap_or_else(|| v.clone()))
            } else {
                (k.clone(), v.clone())
            }
        })
        .collect();
    Value::Map(new_entries)
}

fn replace_record_field(
    target: &Value,
    fields: &[(Symbol, Value)],
    pos: usize,
    updated: Value,
) -> Value {
    if fields[pos].1 == updated {
        return target.clone();
    }
    let mut updated_opt = Some(updated);
    let new_fields: Arc<[(Symbol, Value)]> = fields
        .iter()
        .enumerate()
        .map(|(idx, (k, v))| {
            if idx == pos {
                (*k, updated_opt.take().unwrap_or_else(|| v.clone()))
            } else {
                (*k, v.clone())
            }
        })
        .collect();
    Value::Record(new_fields)
}
