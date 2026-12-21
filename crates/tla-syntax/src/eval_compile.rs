use std::collections::HashMap;
use std::sync::{Arc, OnceLock};

use tla_core::{Symbol, Value, intern};
use tla_fp64::Fp64Table;

use crate::ast::{
    BinaryOp, BoundVars, ExceptPathPart, ExceptUpdate, Expr, ExprKind, Module, OperatorDef,
    Quantifier, UnaryOp,
};
use crate::cfg::{CfgConfig, ConstantAssignment};
use crate::error::{Span, TlaSyntaxError};
use crate::eval::{
    BuiltinOp, BuiltinSetKind, CompiledBound, CompiledCaseArm, CompiledExceptPath,
    CompiledExceptUpdate, CompiledExpr, CompiledOp, EvalCtx, TlaSpecModel, intern_static_label,
};
use crate::eval_helpers::{make_set, normalize_value};
use crate::liveness::{TemporalLowerer, contains_temporal, expr_contains_action_level_helper};
use crate::packed::PackedModel;

pub(crate) struct Compiler<'a> {
    module: &'a Module,
    cfg: &'a CfgConfig,
    var_map: HashMap<String, usize>,
    const_map: HashMap<String, Value>,
    op_overrides: HashMap<String, String>,
    op_ids: HashMap<String, usize>,
    ast_ops: HashMap<String, &'a OperatorDef>,
    compiled_ops: Vec<Option<CompiledOp>>,
}

impl<'a> Compiler<'a> {
    pub(crate) fn new(module: &'a Module, cfg: &'a CfgConfig) -> Result<Self, TlaSyntaxError> {
        let mut var_map = HashMap::new();
        for (idx, name) in module.variables.iter().enumerate() {
            var_map.insert(name.clone(), idx);
        }

        let mut const_map = HashMap::new();
        let mut op_overrides = HashMap::new();
        for assignment in &cfg.constants {
            match assignment {
                ConstantAssignment::Value { name, value } => {
                    const_map.insert(name.clone(), normalize_value(value.to_value()));
                }
                ConstantAssignment::Override { name, target } => {
                    op_overrides.insert(name.clone(), target.clone());
                }
            }
        }

        for constant in &module.constants {
            if !const_map.contains_key(constant) && !op_overrides.contains_key(constant) {
                return Err(TlaSyntaxError::model(format!(
                    "CONSTANT '{constant}' is declared in module '{}' but not assigned in .cfg",
                    module.name
                )));
            }
        }

        let mut op_ids = HashMap::new();
        let mut ast_ops = HashMap::new();
        for (idx, op) in module.operators.iter().enumerate() {
            op_ids.insert(op.name.clone(), idx);
            ast_ops.insert(op.name.clone(), op);
        }

        let compiled_ops = vec![None; module.operators.len()];
        Ok(Self { module, cfg, var_map, const_map, op_overrides, op_ids, ast_ops, compiled_ops })
    }

    fn validate_supported_cfg(&self) -> Result<(), TlaSyntaxError> {
        if !self.cfg.action_constraints.is_empty() {
            return Err(TlaSyntaxError::unsupported(
                Span::default(),
                format!("ACTION_CONSTRAINT directive ({})", self.cfg.action_constraints.join(", ")),
            ));
        }
        if let Some(symmetry) = &self.cfg.symmetry {
            return Err(TlaSyntaxError::unsupported(
                Span::default(),
                format!("SYMMETRY directive ({symmetry})"),
            ));
        }
        if let Some(view) = &self.cfg.view {
            return Err(TlaSyntaxError::unsupported(
                Span::default(),
                format!("VIEW directive ({view})"),
            ));
        }
        if let Some(alias) = &self.cfg.alias {
            return Err(TlaSyntaxError::unsupported(
                Span::default(),
                format!("ALIAS directive ({alias})"),
            ));
        }
        Ok(())
    }

    pub(crate) fn lookup_ast_op(&self, name: &str) -> Option<&'a OperatorDef> {
        let resolved = self.op_overrides.get(name).map_or(name, String::as_str);
        self.ast_ops.get(resolved).copied()
    }

    pub(crate) fn expr_contains_temporal(&self, expr: &Expr) -> bool {
        contains_temporal(expr, &self.ast_ops, &self.op_overrides, 0)
    }

    pub(crate) fn expr_contains_action_level(&self, expr: &Expr) -> bool {
        expr_contains_action_level_helper(expr, &self.ast_ops, &self.op_overrides)
    }

    pub(crate) fn compile_expr_public(
        &mut self,
        expr: &Expr,
        locals: &[String],
    ) -> Result<CompiledExpr, TlaSyntaxError> {
        self.compile_expr(expr, locals, &[])
    }

    pub(crate) fn sync_compiled_ops_into(&self, model: &mut TlaSpecModel) {
        for (idx, slot) in self.compiled_ops.iter().enumerate() {
            if let Some(compiled) = slot
                && idx < model.ops.len()
            {
                model.ops[idx] = compiled.clone();
            }
        }
    }

    pub(crate) fn compile_model(&mut self) -> Result<TlaSpecModel, TlaSyntaxError> {
        self.validate_supported_cfg()?;

        let (init_ast, next_ast, fairness_asts) = self.resolve_spec()?;
        let init = self.compile_expr(&init_ast, &[], &[])?;
        let next = self.compile_expr(&next_ast, &[], &[])?;

        let mut invariants = Vec::with_capacity(self.cfg.invariants.len());
        for inv_name in &self.cfg.invariants {
            let op_id = self.ensure_op_compiled(inv_name)?;
            invariants.push((
                intern_static_label(inv_name),
                CompiledExpr::OpCall { op_id, args: Vec::new() },
            ));
        }

        let mut constraints = Vec::with_capacity(self.cfg.constraints.len());
        for con_name in &self.cfg.constraints {
            let op_id = self.ensure_op_compiled(con_name)?;
            constraints.push((
                intern_static_label(con_name),
                CompiledExpr::OpCall { op_id, args: Vec::new() },
            ));
        }

        let mut compiled_assumptions = Vec::with_capacity(self.module.assumptions.len());
        for assume in &self.module.assumptions {
            let compiled = self.compile_expr(&assume.body, &[], &[])?;
            let label = assume.name.clone().unwrap_or_else(|| format!("at {}", assume.span));
            compiled_assumptions.push((label, compiled));
        }

        // Fill any uncompiled operator slots with dummy placeholders so indices stay stable.
        let ops: Vec<CompiledOp> = self
            .compiled_ops
            .iter()
            .enumerate()
            .map(|(idx, slot)| {
                slot.clone().unwrap_or_else(|| CompiledOp {
                    name: intern_static_label(&self.module.operators[idx].name),
                    body: CompiledExpr::Literal(Value::Bool(false)),
                    let_scope_len: 0,
                    is_const: false,
                })
            })
            .collect();

        let const_cache: Vec<OnceLock<Value>> = (0..ops.len()).map(|_| OnceLock::new()).collect();

        let mut model = TlaSpecModel {
            module_name: self.module.name.clone(),
            var_names: self.module.variables.clone(),
            ops,
            const_cache,
            init,
            next,
            invariants,
            constraints,
            check_deadlock: self.cfg.check_deadlock,
            fp_table: Fp64Table::new(0),
            packed: None,
            liveness: None,
        };

        if !self.cfg.properties.is_empty() {
            let properties = self.cfg.properties.clone();
            let liveness_data =
                TemporalLowerer::new(self, &mut model).lower_spec(&fairness_asts, &properties)?;
            model.liveness = Some(liveness_data);
        }

        for idx in 0..model.ops.len() {
            let is_zero_arg = self.module.operators[idx].params.is_empty();
            if is_zero_arg && expr_is_pure_const(&model.ops[idx].body, &model.ops, 0) {
                model.ops[idx].is_const = true;
            }
        }

        let mut locals = Vec::new();
        for (label, expr) in &compiled_assumptions {
            match model.eval_bool(expr, EvalCtx::new(&[], &[], false), &mut locals) {
                Ok(true) => {}
                Ok(false) => {
                    return Err(TlaSyntaxError::model(format!(
                        "ASSUME {label} evaluated to FALSE"
                    )));
                }
                Err(err) => {
                    return Err(TlaSyntaxError::model(format!(
                        "failed to evaluate ASSUME {label}: {err}"
                    )));
                }
            }
        }

        model.packed = PackedModel::try_compile(&model);

        Ok(model)
    }

    fn resolve_spec(&self) -> Result<(Expr, Expr, Vec<Expr>), TlaSyntaxError> {
        if let (Some(init_name), Some(next_name)) = (&self.cfg.init, &self.cfg.next) {
            let init_def = self.ast_ops.get(init_name).ok_or_else(|| {
                TlaSyntaxError::model(format!("INIT operator '{init_name}' not found"))
            })?;
            let next_def = self.ast_ops.get(next_name).ok_or_else(|| {
                TlaSyntaxError::model(format!("NEXT operator '{next_name}' not found"))
            })?;
            return Ok((
                Expr::new(ExprKind::Ident(init_def.name.clone()), init_def.span),
                Expr::new(ExprKind::Ident(next_def.name.clone()), next_def.span),
                Vec::new(),
            ));
        }

        let Some(spec_name) = &self.cfg.specification else {
            return Err(TlaSyntaxError::model("missing SPECIFICATION or INIT/NEXT in .cfg"));
        };
        let spec_def = self.ast_ops.get(spec_name).ok_or_else(|| {
            TlaSyntaxError::model(format!("SPECIFICATION operator '{spec_name}' not found"))
        })?;

        let mut conjuncts = Vec::new();
        self.collect_spec_conjuncts(&spec_def.body, &mut conjuncts, 0);

        let mut init_parts: Vec<Expr> = Vec::new();
        let mut next_expr: Option<Expr> = None;
        let mut fairness_parts: Vec<Expr> = Vec::new();

        for conj in conjuncts {
            if let Some(action) = extract_box_stutter_action(conj) {
                next_expr = Some(action.clone());
            } else if is_fairness_conjunct(conj) {
                fairness_parts.push(conj.clone());
            } else {
                init_parts.push(conj.clone());
            }
        }

        let init_expr = init_parts
            .into_iter()
            .reduce(|acc, item| {
                let span = item.span;
                Expr::new(
                    ExprKind::Binary {
                        op: BinaryOp::And,
                        left: Box::new(acc),
                        right: Box::new(item),
                    },
                    span,
                )
            })
            .ok_or_else(|| {
                TlaSyntaxError::model(format!(
                    "could not extract Init predicate from SPECIFICATION '{spec_name}'"
                ))
            })?;

        let next = next_expr.ok_or_else(|| {
            TlaSyntaxError::model(format!(
                "could not extract [][Next]_vars from SPECIFICATION '{spec_name}'"
            ))
        })?;

        Ok((init_expr, next, fairness_parts))
    }

    fn collect_spec_conjuncts(&self, expr: &'a Expr, out: &mut Vec<&'a Expr>, depth: usize) {
        if depth > 32 {
            out.push(expr);
            return;
        }
        if let ExprKind::Binary { op: BinaryOp::And, left, right } = &expr.kind {
            self.collect_spec_conjuncts(left, out, depth + 1);
            self.collect_spec_conjuncts(right, out, depth + 1);
        } else if let ExprKind::Ident(name) = &expr.kind
            && let Some(op_def) = self.lookup_ast_op(name)
            && op_def.params.is_empty()
            && self.expr_contains_temporal(&op_def.body)
        {
            self.collect_spec_conjuncts(&op_def.body, out, depth + 1);
        } else {
            out.push(expr);
        }
    }

    fn ensure_op_compiled(&mut self, name: &str) -> Result<usize, TlaSyntaxError> {
        let resolved_name = self.op_overrides.get(name).map_or(name, String::as_str);
        let Some(&op_id) = self.op_ids.get(resolved_name) else {
            return Err(TlaSyntaxError::model(format!(
                "operator '{resolved_name}' not found in module '{}'",
                self.module.name
            )));
        };
        if self.compiled_ops[op_id].is_some() {
            return Ok(op_id);
        }
        // Insert placeholder to guard against recursive cycles
        let op_def = &self.module.operators[op_id];
        self.compiled_ops[op_id] = Some(CompiledOp {
            name: intern_static_label(&op_def.name),
            body: CompiledExpr::Literal(Value::Bool(false)),
            let_scope_len: 0,
            is_const: false,
        });
        let body = self.compile_expr(&op_def.body, &op_def.params, &[])?;
        self.compiled_ops[op_id] = Some(CompiledOp {
            name: intern_static_label(&op_def.name),
            body,
            let_scope_len: 0,
            is_const: false,
        });
        Ok(op_id)
    }

    fn compile_expr(
        &mut self,
        expr: &Expr,
        locals: &[String],
        let_names: &[(String, usize)],
    ) -> Result<CompiledExpr, TlaSyntaxError> {
        match &expr.kind {
            ExprKind::Bool(flag) => Ok(CompiledExpr::Literal(Value::Bool(*flag))),
            ExprKind::Int(num) => Ok(CompiledExpr::Literal(Value::Int(*num))),
            ExprKind::Str(text) => Ok(CompiledExpr::Literal(Value::str(text))),
            ExprKind::At => Ok(CompiledExpr::At),
            ExprKind::Ident(name) => self.compile_ident(name, expr.span, locals, let_names),
            ExprKind::Unary { op, expr: inner } => {
                self.compile_unary(*op, inner, expr.span, locals, let_names)
            }
            ExprKind::Binary { op, left, right } => {
                self.compile_binary(*op, left, right, expr.span, locals, let_names)
            }
            ExprKind::Call { name, args } => {
                self.compile_call(name, args, expr.span, locals, let_names)
            }
            ExprKind::FuncApply { func, args } => {
                let compiled_func = self.compile_expr(func, locals, let_names)?;
                let mut compiled_args = Vec::with_capacity(args.len());
                for arg in args {
                    compiled_args.push(self.compile_expr(arg, locals, let_names)?);
                }
                Ok(CompiledExpr::FuncApply { func: Box::new(compiled_func), args: compiled_args })
            }
            ExprKind::FieldAccess { record, field } => {
                let compiled_rec = self.compile_expr(record, locals, let_names)?;
                Ok(CompiledExpr::FieldAccess {
                    record: Box::new(compiled_rec),
                    field: intern(field),
                })
            }
            ExprKind::Tuple(items) => self.compile_sequence_expr(items, false, locals, let_names),
            ExprKind::SetEnum(items) => self.compile_sequence_expr(items, true, locals, let_names),
            ExprKind::SetFilter { var, domain, predicate } => {
                self.compile_set_filter(var, domain, predicate, locals, let_names)
            }
            ExprKind::SetMap { body, bounds } => {
                let (compiled_bounds, inner_locals) =
                    self.compile_bounds(bounds, locals, let_names)?;
                let compiled_body = self.compile_expr(body, &inner_locals, let_names)?;
                Ok(CompiledExpr::SetMap { body: Box::new(compiled_body), bounds: compiled_bounds })
            }
            ExprKind::Quantifier { kind, bounds, body } => {
                let (compiled_bounds, inner_locals) =
                    self.compile_bounds(bounds, locals, let_names)?;
                let compiled_body = self.compile_expr(body, &inner_locals, let_names)?;
                Ok(hoist_forall_quantifier(
                    *kind,
                    compiled_bounds,
                    compiled_body,
                    inner_locals.len(),
                ))
            }
            ExprKind::Choose { var, domain, body } => {
                self.compile_choose(var, domain.as_deref(), body, expr.span, locals, let_names)
            }
            ExprKind::FuncDef { bounds, body } => {
                let (compiled_bounds, inner_locals) =
                    self.compile_bounds(bounds, locals, let_names)?;
                let compiled_body = self.compile_expr(body, &inner_locals, let_names)?;
                Ok(CompiledExpr::FuncDef { bounds: compiled_bounds, body: Box::new(compiled_body) })
            }
            ExprKind::FuncSet { domain, codomain } => {
                let compiled_dom = self.compile_expr(domain, locals, let_names)?;
                let compiled_cod = self.compile_expr(codomain, locals, let_names)?;
                Ok(CompiledExpr::FuncSet {
                    domain: Box::new(compiled_dom),
                    codomain: Box::new(compiled_cod),
                })
            }
            ExprKind::RecordLiteral(fields) => {
                self.compile_record_literal(fields, locals, let_names)
            }
            ExprKind::RecordSet(fields) => self.compile_record_set(fields, locals, let_names),
            ExprKind::Except { base, updates } => {
                self.compile_except(base, updates, locals, let_names)
            }
            ExprKind::If { cond, then_branch, else_branch } => Ok(CompiledExpr::If {
                cond: Box::new(self.compile_expr(cond, locals, let_names)?),
                then_branch: Box::new(self.compile_expr(then_branch, locals, let_names)?),
                else_branch: Box::new(self.compile_expr(else_branch, locals, let_names)?),
            }),
            ExprKind::Let { defs, body } => self.compile_let(defs, body, locals, let_names),
            ExprKind::Case { arms, other } => {
                self.compile_case(arms, other.as_deref(), locals, let_names)
            }
            ExprKind::StutterAction { .. } => {
                Err(TlaSyntaxError::unsupported(expr.span, "[A]_v action"))
            }
            ExprKind::Fairness { .. } => {
                Err(TlaSyntaxError::unsupported(expr.span, "temporal fairness operator WF/SF"))
            }
        }
    }

    fn compile_set_filter(
        &mut self,
        var: &str,
        domain: &Expr,
        predicate: &Expr,
        locals: &[String],
        let_names: &[(String, usize)],
    ) -> Result<CompiledExpr, TlaSyntaxError> {
        let compiled_dom = self.compile_expr(domain, locals, let_names)?;
        let mut inner_locals = locals.to_vec();
        inner_locals.push(var.to_owned());
        let compiled_pred = self.compile_expr(predicate, &inner_locals, let_names)?;
        Ok(CompiledExpr::SetFilter {
            domain: Box::new(compiled_dom),
            predicate: Box::new(compiled_pred),
        })
    }

    fn compile_choose(
        &mut self,
        var: &str,
        domain: Option<&Expr>,
        body: &Expr,
        span: Span,
        locals: &[String],
        let_names: &[(String, usize)],
    ) -> Result<CompiledExpr, TlaSyntaxError> {
        let Some(dom) = domain else {
            return Err(TlaSyntaxError::unsupported(span, "unbounded CHOOSE without \\in domain"));
        };
        let compiled_dom = self.compile_expr(dom, locals, let_names)?;
        let mut inner_locals = locals.to_vec();
        inner_locals.push(var.to_owned());
        let compiled_body = self.compile_expr(body, &inner_locals, let_names)?;
        Ok(CompiledExpr::Choose { domain: Box::new(compiled_dom), body: Box::new(compiled_body) })
    }

    fn compile_sequence_expr(
        &mut self,
        items: &[Expr],
        is_set: bool,
        locals: &[String],
        let_names: &[(String, usize)],
    ) -> Result<CompiledExpr, TlaSyntaxError> {
        let mut out = Vec::with_capacity(items.len());
        let mut all_const = true;
        for item in items {
            let compiled = self.compile_expr(item, locals, let_names)?;
            all_const &= matches!(compiled, CompiledExpr::Literal(_));
            out.push(compiled);
        }
        if all_const {
            let vals: Vec<Value> = out
                .into_iter()
                .filter_map(|item| match item {
                    CompiledExpr::Literal(val) => Some(val),
                    _ => None,
                })
                .collect();
            return Ok(CompiledExpr::Literal(if is_set {
                make_set(vals)
            } else {
                Value::tuple(vals)
            }));
        }
        Ok(if is_set { CompiledExpr::SetEnum(out) } else { CompiledExpr::Tuple(out) })
    }

    fn compile_record_literal(
        &mut self,
        fields: &[(String, Expr)],
        locals: &[String],
        let_names: &[(String, usize)],
    ) -> Result<CompiledExpr, TlaSyntaxError> {
        let mut out = Vec::with_capacity(fields.len());
        let mut all_const = true;
        for (name, field_expr) in fields {
            let compiled = self.compile_expr(field_expr, locals, let_names)?;
            all_const &= matches!(compiled, CompiledExpr::Literal(_));
            out.push((intern(name), compiled));
        }
        out.sort_by_key(|(sym, _)| sym.id());
        if all_const {
            let vals: Vec<(Symbol, Value)> = out
                .into_iter()
                .filter_map(|(sym, item)| match item {
                    CompiledExpr::Literal(val) => Some((sym, val)),
                    _ => None,
                })
                .collect();
            return Ok(CompiledExpr::Literal(Value::Record(Arc::from(vals))));
        }
        Ok(CompiledExpr::RecordLiteral(out))
    }

    fn compile_record_set(
        &mut self,
        fields: &[(String, Expr)],
        locals: &[String],
        let_names: &[(String, usize)],
    ) -> Result<CompiledExpr, TlaSyntaxError> {
        let mut out = Vec::with_capacity(fields.len());
        for (name, field_expr) in fields {
            let compiled = self.compile_expr(field_expr, locals, let_names)?;
            out.push((intern(name), compiled));
        }
        out.sort_by_key(|(sym, _)| sym.id());
        Ok(CompiledExpr::RecordSet(out))
    }

    fn compile_except(
        &mut self,
        base: &Expr,
        updates: &[ExceptUpdate],
        locals: &[String],
        let_names: &[(String, usize)],
    ) -> Result<CompiledExpr, TlaSyntaxError> {
        let compiled_base = self.compile_expr(base, locals, let_names)?;
        let mut compiled_updates = Vec::with_capacity(updates.len());
        for update in updates {
            let mut path = Vec::with_capacity(update.path.len());
            for part in &update.path {
                match part {
                    ExceptPathPart::Index(exprs) => {
                        let mut indices = Vec::with_capacity(exprs.len());
                        for idx_expr in exprs {
                            indices.push(self.compile_expr(idx_expr, locals, let_names)?);
                        }
                        path.push(CompiledExceptPath::Index(indices));
                    }
                    ExceptPathPart::Field(field) => {
                        path.push(CompiledExceptPath::Field(intern(field)));
                    }
                }
            }
            let value = self.compile_expr(&update.value, locals, let_names)?;
            compiled_updates.push(CompiledExceptUpdate { path, value });
        }
        Ok(CompiledExpr::Except { base: Box::new(compiled_base), updates: compiled_updates })
    }

    fn compile_let(
        &mut self,
        defs: &[OperatorDef],
        body: &Expr,
        locals: &[String],
        let_names: &[(String, usize)],
    ) -> Result<CompiledExpr, TlaSyntaxError> {
        let base_id = self.module.operators.len() + let_names.len();
        let mut inner_lets = let_names.to_vec();
        for (offset, def) in defs.iter().enumerate() {
            inner_lets.push((def.name.clone(), base_id + offset));
        }
        let mut compiled_defs = Vec::with_capacity(defs.len());
        let let_scope_len = inner_lets.len();
        for def in defs {
            let compiled_body = self.compile_expr(&def.body, &def.params, &inner_lets)?;
            compiled_defs.push(CompiledOp {
                name: intern_static_label(&def.name),
                body: compiled_body,
                let_scope_len,
                is_const: false,
            });
        }
        let compiled_body = self.compile_expr(body, locals, &inner_lets)?;
        Ok(CompiledExpr::Let { defs: compiled_defs, body: Box::new(compiled_body) })
    }

    fn compile_case(
        &mut self,
        arms: &[crate::ast::CaseArm],
        other: Option<&Expr>,
        locals: &[String],
        let_names: &[(String, usize)],
    ) -> Result<CompiledExpr, TlaSyntaxError> {
        let mut compiled_arms = Vec::with_capacity(arms.len());
        for arm in arms {
            compiled_arms.push(CompiledCaseArm {
                guard: self.compile_expr(&arm.guard, locals, let_names)?,
                body: self.compile_expr(&arm.body, locals, let_names)?,
            });
        }
        let compiled_other = match other {
            Some(expr) => Some(Box::new(self.compile_expr(expr, locals, let_names)?)),
            None => None,
        };
        Ok(CompiledExpr::Case { arms: compiled_arms, other: compiled_other })
    }

    fn compile_ident(
        &mut self,
        name: &str,
        span: Span,
        locals: &[String],
        let_names: &[(String, usize)],
    ) -> Result<CompiledExpr, TlaSyntaxError> {
        // 1. Local variables (innermost first)
        if let Some(pos) = locals.iter().rposition(|local| local == name) {
            return Ok(CompiledExpr::Local(pos));
        }
        // 2. LET-bound operators
        if let Some((_, op_id)) = let_names.iter().rev().find(|(lname, _)| lname == name) {
            return Ok(CompiledExpr::OpCall { op_id: *op_id, args: Vec::new() });
        }
        // 3. State variables
        if let Some(&idx) = self.var_map.get(name) {
            return Ok(CompiledExpr::Var(idx));
        }
        // 4. Constants
        if let Some(val) = self.const_map.get(name) {
            return Ok(CompiledExpr::Literal(val.clone()));
        }
        // 5. Builtin sets
        match name {
            "Nat" => return Ok(CompiledExpr::BuiltinSet(BuiltinSetKind::Nat)),
            "Int" => return Ok(CompiledExpr::BuiltinSet(BuiltinSetKind::Int)),
            "BOOLEAN" => return Ok(CompiledExpr::BuiltinSet(BuiltinSetKind::Boolean)),
            "STRING" => return Ok(CompiledExpr::BuiltinSet(BuiltinSetKind::String)),
            _ => {}
        }
        // 6. Module operators (0-arg)
        if self.op_ids.contains_key(name) || self.op_overrides.contains_key(name) {
            let op_id = self.ensure_op_compiled(name)?;
            return Ok(CompiledExpr::OpCall { op_id, args: Vec::new() });
        }
        Err(TlaSyntaxError::parse(span, format!("unresolved identifier '{name}'")))
    }

    fn compile_call(
        &mut self,
        name: &str,
        args: &[Expr],
        span: Span,
        locals: &[String],
        let_names: &[(String, usize)],
    ) -> Result<CompiledExpr, TlaSyntaxError> {
        let mut compiled_args = Vec::with_capacity(args.len());
        for arg in args {
            compiled_args.push(self.compile_expr(arg, locals, let_names)?);
        }

        if let Some(builtin) = match name {
            "Cardinality" => Some(BuiltinOp::Cardinality),
            "Len" => Some(BuiltinOp::Len),
            "Head" => Some(BuiltinOp::Head),
            "Tail" => Some(BuiltinOp::Tail),
            "Append" => Some(BuiltinOp::Append),
            "SubSeq" => Some(BuiltinOp::SubSeq),
            "Seq" => Some(BuiltinOp::Seq),
            "SelectSeq" => Some(BuiltinOp::SelectSeq),
            _ => None,
        } {
            return Ok(CompiledExpr::BuiltinCall { op: builtin, args: compiled_args });
        }

        if let Some((_, op_id)) = let_names.iter().rev().find(|(lname, _)| lname == name) {
            return Ok(CompiledExpr::OpCall { op_id: *op_id, args: compiled_args });
        }

        let Ok(op_id) = self.ensure_op_compiled(name) else {
            return Err(TlaSyntaxError::parse(span, format!("unknown operator '{name}'")));
        };
        Ok(CompiledExpr::OpCall { op_id, args: compiled_args })
    }

    fn compile_unary(
        &mut self,
        op: UnaryOp,
        inner: &Expr,
        span: Span,
        locals: &[String],
        let_names: &[(String, usize)],
    ) -> Result<CompiledExpr, TlaSyntaxError> {
        match op {
            UnaryOp::Prime => {
                if let ExprKind::Ident(name) = &inner.kind
                    && let Some(&idx) = self.var_map.get(name)
                {
                    return Ok(CompiledExpr::PrimedVar(idx));
                }
                Err(TlaSyntaxError::unsupported(span, "priming non-variable expression"))
            }
            UnaryOp::Unchanged => {
                let vars = self.resolve_unchanged_vars(inner, span)?;
                Ok(CompiledExpr::Unchanged(vars))
            }
            UnaryOp::Box => Err(TlaSyntaxError::unsupported(span, "temporal operator []")),
            UnaryOp::Diamond => Err(TlaSyntaxError::unsupported(span, "temporal operator <>")),
            _ => Ok(CompiledExpr::Unary {
                op,
                expr: Box::new(self.compile_expr(inner, locals, let_names)?),
            }),
        }
    }

    fn compile_binary(
        &mut self,
        op: BinaryOp,
        left: &Expr,
        right: &Expr,
        span: Span,
        locals: &[String],
        let_names: &[(String, usize)],
    ) -> Result<CompiledExpr, TlaSyntaxError> {
        if op == BinaryOp::LeadsTo {
            return Err(TlaSyntaxError::unsupported(span, "temporal operator ~>"));
        }
        if op == BinaryOp::And {
            let mut items = Vec::new();
            self.collect_compiled_and(left, locals, let_names, &mut items)?;
            self.collect_compiled_and(right, locals, let_names, &mut items)?;
            return Ok(CompiledExpr::AndList(items));
        }
        if op == BinaryOp::Or {
            let mut items = Vec::new();
            self.collect_compiled_or(left, locals, let_names, &mut items)?;
            self.collect_compiled_or(right, locals, let_names, &mut items)?;
            return Ok(CompiledExpr::OrList(items));
        }
        let compiled_left = self.compile_expr(left, locals, let_names)?;
        let compiled_right = self.compile_expr(right, locals, let_names)?;
        Ok(CompiledExpr::Binary {
            op,
            left: Box::new(compiled_left),
            right: Box::new(compiled_right),
        })
    }

    fn collect_compiled_and(
        &mut self,
        expr: &Expr,
        locals: &[String],
        let_names: &[(String, usize)],
        out: &mut Vec<CompiledExpr>,
    ) -> Result<(), TlaSyntaxError> {
        if let ExprKind::Binary { op: BinaryOp::And, left, right } = &expr.kind {
            self.collect_compiled_and(left, locals, let_names, out)?;
            self.collect_compiled_and(right, locals, let_names, out)?;
        } else {
            out.push(self.compile_expr(expr, locals, let_names)?);
        }
        Ok(())
    }

    fn collect_compiled_or(
        &mut self,
        expr: &Expr,
        locals: &[String],
        let_names: &[(String, usize)],
        out: &mut Vec<CompiledExpr>,
    ) -> Result<(), TlaSyntaxError> {
        if let ExprKind::Binary { op: BinaryOp::Or, left, right } = &expr.kind {
            self.collect_compiled_or(left, locals, let_names, out)?;
            self.collect_compiled_or(right, locals, let_names, out)?;
        } else {
            out.push(self.compile_expr(expr, locals, let_names)?);
        }
        Ok(())
    }

    fn compile_bounds(
        &mut self,
        bounds: &[BoundVars],
        locals: &[String],
        let_names: &[(String, usize)],
    ) -> Result<(Vec<CompiledBound>, Vec<String>), TlaSyntaxError> {
        let mut inner_locals = locals.to_vec();
        let mut compiled = Vec::with_capacity(bounds.len());
        for bound in bounds {
            let domain = self.compile_expr(&bound.domain, &inner_locals, let_names)?;
            inner_locals.extend(bound.names.iter().cloned());
            compiled.push(CompiledBound { var_count: bound.names.len(), domain });
        }
        Ok((compiled, inner_locals))
    }

    fn resolve_unchanged_vars(
        &self,
        expr: &Expr,
        span: Span,
    ) -> Result<Vec<usize>, TlaSyntaxError> {
        match &expr.kind {
            ExprKind::Ident(name) => {
                if let Some(&idx) = self.var_map.get(name) {
                    return Ok(vec![idx]);
                }
                if let Some(op_def) = self.ast_ops.get(name)
                    && op_def.params.is_empty()
                {
                    return self.resolve_unchanged_vars(&op_def.body, span);
                }
                Err(TlaSyntaxError::parse(
                    span,
                    format!("UNCHANGED target '{name}' is not a state variable"),
                ))
            }
            ExprKind::Tuple(items) => {
                let mut out = Vec::with_capacity(items.len());
                for item in items {
                    out.extend(self.resolve_unchanged_vars(item, span)?);
                }
                Ok(out)
            }
            _ => Err(TlaSyntaxError::unsupported(span, "UNCHANGED on complex expression")),
        }
    }
}

fn extract_box_stutter_action(expr: &Expr) -> Option<&Expr> {
    if let ExprKind::Unary { op: UnaryOp::Box, expr: inner } = &expr.kind
        && let ExprKind::StutterAction { action, .. } = &inner.kind
    {
        return Some(action);
    }
    None
}

fn is_fairness_conjunct(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Fairness { .. } => true,
        ExprKind::Quantifier { body, .. } => is_fairness_conjunct(body),
        _ => false,
    }
}

fn expr_uses_local(expr: &CompiledExpr, target_local: usize) -> bool {
    match expr {
        CompiledExpr::Local(idx) => *idx == target_local,
        CompiledExpr::Literal(_)
        | CompiledExpr::Var(_)
        | CompiledExpr::PrimedVar(_)
        | CompiledExpr::At
        | CompiledExpr::BuiltinSet(_)
        | CompiledExpr::Unchanged(_) => false,
        CompiledExpr::BuiltinCall { args, .. } | CompiledExpr::OpCall { args, .. } => {
            args.iter().any(|arg| expr_uses_local(arg, target_local))
        }
        CompiledExpr::Unary { expr: inner, .. } => expr_uses_local(inner, target_local),
        CompiledExpr::Binary { left, right, .. } => {
            expr_uses_local(left, target_local) || expr_uses_local(right, target_local)
        }
        CompiledExpr::AndList(items)
        | CompiledExpr::OrList(items)
        | CompiledExpr::Tuple(items)
        | CompiledExpr::SetEnum(items) => {
            items.iter().any(|item| expr_uses_local(item, target_local))
        }
        CompiledExpr::FuncApply { func, args } => {
            expr_uses_local(func, target_local)
                || args.iter().any(|arg| expr_uses_local(arg, target_local))
        }
        CompiledExpr::FieldAccess { record, .. } => expr_uses_local(record, target_local),
        CompiledExpr::SetFilter { domain, predicate } => {
            expr_uses_local(domain, target_local) || expr_uses_local(predicate, target_local)
        }
        CompiledExpr::SetMap { body, bounds }
        | CompiledExpr::Quantifier { body, bounds, .. }
        | CompiledExpr::FuncDef { body, bounds } => {
            bounds.iter().any(|bound| expr_uses_local(&bound.domain, target_local))
                || expr_uses_local(body, target_local)
        }
        CompiledExpr::Choose { domain, body } => {
            expr_uses_local(domain, target_local) || expr_uses_local(body, target_local)
        }
        CompiledExpr::FuncSet { domain, codomain } => {
            expr_uses_local(domain, target_local) || expr_uses_local(codomain, target_local)
        }
        CompiledExpr::RecordLiteral(fields) | CompiledExpr::RecordSet(fields) => {
            fields.iter().any(|(_, field_expr)| expr_uses_local(field_expr, target_local))
        }
        CompiledExpr::Except { base, updates } => {
            expr_uses_local(base, target_local)
                || updates.iter().any(|update| {
                    expr_uses_local(&update.value, target_local)
                        || update.path.iter().any(|part| match part {
                            CompiledExceptPath::Index(exprs) => {
                                exprs.iter().any(|e| expr_uses_local(e, target_local))
                            }
                            CompiledExceptPath::Field(_) => false,
                        })
                })
        }
        CompiledExpr::If { cond, then_branch, else_branch } => {
            expr_uses_local(cond, target_local)
                || expr_uses_local(then_branch, target_local)
                || expr_uses_local(else_branch, target_local)
        }
        CompiledExpr::Let { .. } => true,
        CompiledExpr::Case { arms, other } => {
            arms.iter().any(|arm| {
                expr_uses_local(&arm.guard, target_local)
                    || expr_uses_local(&arm.body, target_local)
            }) || other.as_ref().is_some_and(|expr| expr_uses_local(expr, target_local))
        }
    }
}

fn hoist_forall_quantifier(
    kind: Quantifier,
    bounds: Vec<CompiledBound>,
    body: CompiledExpr,
    total_locals: usize,
) -> CompiledExpr {
    if kind != Quantifier::Forall || total_locals < 2 {
        return CompiledExpr::Quantifier { kind, bounds, body: Box::new(body) };
    }

    let (outer_bound, inner_bound) = if bounds.len() == 1 && bounds[0].var_count == 2 {
        let dom = bounds[0].domain.clone();
        (
            CompiledBound { var_count: 1, domain: dom.clone() },
            CompiledBound { var_count: 1, domain: dom },
        )
    } else if bounds.len() == 2 && bounds[0].var_count == 1 && bounds[1].var_count == 1 {
        (bounds[0].clone(), bounds[1].clone())
    } else {
        return CompiledExpr::Quantifier { kind, bounds, body: Box::new(body) };
    };

    // Only hoist when the inner domain is statically known non-empty, preserving exact
    // vacuous-truth error semantics for empty domains.
    let inner_domain_non_empty = matches!(
        &inner_bound.domain,
        CompiledExpr::Literal(Value::Set(elems)) if !elems.is_empty()
    );
    if !inner_domain_non_empty {
        return CompiledExpr::Quantifier { kind, bounds, body: Box::new(body) };
    }

    let inner_local = total_locals - 1;
    match body {
        CompiledExpr::Unary { op: UnaryOp::Not, expr: inner } => match *inner {
            CompiledExpr::AndList(mut items)
                if items.len() >= 2 && !expr_uses_local(&items[0], inner_local) =>
            {
                let hoisted_guard = items.remove(0);
                let remaining =
                    if items.len() == 1 { items.remove(0) } else { CompiledExpr::AndList(items) };
                CompiledExpr::Quantifier {
                    kind: Quantifier::Forall,
                    bounds: vec![outer_bound],
                    body: Box::new(CompiledExpr::If {
                        cond: Box::new(hoisted_guard),
                        then_branch: Box::new(CompiledExpr::Quantifier {
                            kind: Quantifier::Forall,
                            bounds: vec![inner_bound],
                            body: Box::new(CompiledExpr::Unary {
                                op: UnaryOp::Not,
                                expr: Box::new(remaining),
                            }),
                        }),
                        else_branch: Box::new(CompiledExpr::Literal(Value::Bool(true))),
                    }),
                }
            }
            other => CompiledExpr::Quantifier {
                kind,
                bounds,
                body: Box::new(CompiledExpr::Unary { op: UnaryOp::Not, expr: Box::new(other) }),
            },
        },
        CompiledExpr::Binary { op: BinaryOp::Implies, left, right }
            if !expr_uses_local(&left, inner_local) =>
        {
            CompiledExpr::Quantifier {
                kind: Quantifier::Forall,
                bounds: vec![outer_bound],
                body: Box::new(CompiledExpr::If {
                    cond: left,
                    then_branch: Box::new(CompiledExpr::Quantifier {
                        kind: Quantifier::Forall,
                        bounds: vec![inner_bound],
                        body: right,
                    }),
                    else_branch: Box::new(CompiledExpr::Literal(Value::Bool(true))),
                }),
            }
        }
        other => CompiledExpr::Quantifier { kind, bounds, body: Box::new(other) },
    }
}

fn expr_is_pure_const(expr: &CompiledExpr, ops: &[CompiledOp], depth: usize) -> bool {
    if depth > 16 {
        return false;
    }
    match expr {
        CompiledExpr::Literal(_) => true,
        CompiledExpr::Var(_)
        | CompiledExpr::PrimedVar(_)
        | CompiledExpr::Local(_)
        | CompiledExpr::At
        | CompiledExpr::BuiltinSet(_)
        | CompiledExpr::Unchanged(_)
        | CompiledExpr::SetFilter { .. }
        | CompiledExpr::SetMap { .. }
        | CompiledExpr::Quantifier { .. }
        | CompiledExpr::Choose { .. }
        | CompiledExpr::FuncDef { .. }
        | CompiledExpr::Let { .. }
        | CompiledExpr::Except { .. }
        | CompiledExpr::Case { .. } => false,
        CompiledExpr::BuiltinCall { op, args } => {
            !matches!(op, BuiltinOp::Seq | BuiltinOp::SelectSeq)
                && args.iter().all(|arg| expr_is_pure_const(arg, ops, depth + 1))
        }
        CompiledExpr::OpCall { op_id, args } => {
            args.is_empty()
                && *op_id < ops.len()
                && expr_is_pure_const(&ops[*op_id].body, ops, depth + 1)
        }
        CompiledExpr::Unary { op, expr: inner } => {
            !matches!(op, UnaryOp::Enabled | UnaryOp::Prime | UnaryOp::Unchanged)
                && expr_is_pure_const(inner, ops, depth + 1)
        }
        CompiledExpr::Binary { left, right, .. } => {
            expr_is_pure_const(left, ops, depth + 1) && expr_is_pure_const(right, ops, depth + 1)
        }
        CompiledExpr::AndList(items)
        | CompiledExpr::OrList(items)
        | CompiledExpr::Tuple(items)
        | CompiledExpr::SetEnum(items) => {
            items.iter().all(|item| expr_is_pure_const(item, ops, depth + 1))
        }
        CompiledExpr::FuncApply { func, args } => {
            expr_is_pure_const(func, ops, depth + 1)
                && args.iter().all(|arg| expr_is_pure_const(arg, ops, depth + 1))
        }
        CompiledExpr::FieldAccess { record, .. } => expr_is_pure_const(record, ops, depth + 1),
        CompiledExpr::FuncSet { domain, codomain } => {
            expr_is_pure_const(domain, ops, depth + 1)
                && expr_is_pure_const(codomain, ops, depth + 1)
        }
        CompiledExpr::RecordLiteral(fields) | CompiledExpr::RecordSet(fields) => {
            fields.iter().all(|(_, val)| expr_is_pure_const(val, ops, depth + 1))
        }
        CompiledExpr::If { cond, then_branch, else_branch } => {
            expr_is_pure_const(cond, ops, depth + 1)
                && expr_is_pure_const(then_branch, ops, depth + 1)
                && expr_is_pure_const(else_branch, ops, depth + 1)
        }
    }
}
