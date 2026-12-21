use tla_core::{Symbol, intern};

use crate::eval::{
    Control, Evaluator, FN_DEFAULT_CTOR, FN_LIVE_EXPORT_GETTER, FN_PROMISE_ALL_FULFILL,
    FN_PROMISE_ALL_REJECT, FN_PROMISE_REJECT, FN_PROMISE_RESOLVE, MAX_CALL_DEPTH, upsert_accessor,
};
use crate::heap::{Accessor, JsObject, PromiseState, PropLookup, SetterLookup};
use crate::ir::{
    AssignOp, AssignTarget, BinaryOp, CallArg, Expr, FnDef, LogicalOp, MemberKey, ObjectProp,
    UnaryOp, UpdateOp,
};
use crate::value::{EnvId, FnId, JsVal, ObjId};

impl Evaluator<'_> {
    pub(crate) fn eval_expr(&mut self, expr: &Expr, env: EnvId, this_val: JsVal) -> Control {
        if let Err(ctrl) = self.tick() {
            return ctrl;
        }
        match expr {
            Expr::Undefined => Control::Normal(JsVal::Undefined),
            Expr::Null => Control::Normal(JsVal::Null),
            Expr::Bool(value) => Control::Normal(JsVal::Bool(*value)),
            Expr::Num(value) => Control::Normal(JsVal::Num(*value)),
            Expr::Str(sym) => Control::Normal(JsVal::Str(*sym)),
            Expr::This => Control::Normal(this_val),
            Expr::Super => Control::Normal(
                self.heap.lookup_binding(env, intern("__super")).unwrap_or(JsVal::Undefined),
            ),
            Expr::Ident(name) => self.eval_ident(*name, env),
            Expr::Function(fn_id) => self.eval_function_expr(*fn_id, env, this_val),
            Expr::Template { quasis, exprs } => self.eval_template(quasis, exprs, env, this_val),
            Expr::Array(items) => {
                let vals = match self.eval_call_args(items, env, this_val) {
                    Ok(v) => v,
                    Err(ctrl) => return ctrl,
                };
                Control::Normal(JsVal::Obj(self.heap.alloc_obj(JsObject::Array(vals))))
            }
            Expr::Object(props) => self.eval_object_literal(props, env, this_val),
            Expr::Unary { op, arg } => self.eval_unary(*op, arg, env, this_val),
            Expr::Delete { object, property, optional } => {
                self.eval_delete(object, property, *optional, env, this_val)
            }
            Expr::Update { op, prefix, target } => {
                self.eval_update(*op, *prefix, target, env, this_val)
            }
            Expr::Binary { op, left, right } => {
                self.eval_binary_expr(*op, left, right, env, this_val)
            }
            Expr::Logical { op, left, right } => self.eval_logical(*op, left, right, env, this_val),
            Expr::Conditional { test, consequent, alternate } => {
                let cond = match self.eval_expr(test, env, this_val) {
                    Control::Normal(v) => v,
                    other => return other,
                };
                if cond.is_truthy() {
                    self.eval_expr(consequent, env, this_val)
                } else {
                    self.eval_expr(alternate, env, this_val)
                }
            }
            Expr::Assign { op, target, value } => {
                self.eval_assign(*op, target, value, env, this_val)
            }
            Expr::Member { object, property, optional } => {
                self.eval_member(object, property, *optional, env, this_val)
            }
            Expr::Chain(inner) => match self.eval_expr(inner, env, this_val) {
                Control::ChainShortCircuit => Control::Normal(JsVal::Undefined),
                other => other,
            },
            Expr::Call { callee, args, optional } => {
                self.eval_call(callee, args, *optional, env, this_val)
            }
            Expr::New { callee, args } => self.eval_new(callee, args, env, this_val),
            Expr::Await(inner) => self.eval_await(inner, env, this_val),
            Expr::Sequence(exprs) => {
                let mut last = JsVal::Undefined;
                for item in exprs {
                    last = match self.eval_expr(item, env, this_val) {
                        Control::Normal(v) => v,
                        other => return other,
                    };
                }
                Control::Normal(last)
            }
        }
    }

    fn eval_ident(&self, name: Symbol, env: EnvId) -> Control {
        if let Some(val) = self.heap.lookup_binding(env, name) {
            return Control::Normal(val);
        }
        name.with_str(|text| match text {
            "NaN" => Control::Normal(JsVal::Num(f64::NAN)),
            "Infinity" => Control::Normal(JsVal::Num(f64::INFINITY)),
            _ => Control::Normal(JsVal::Undefined),
        })
    }

    fn eval_function_expr(&mut self, fn_id: FnId, env: EnvId, this_val: JsVal) -> Control {
        let bound_this =
            if self.module.functions[fn_id.index()].is_arrow { Some(this_val) } else { None };
        let obj_id = self.heap.alloc_obj(JsObject::Closure {
            fn_id,
            env,
            bound_this,
            bound_args: Vec::new(),
            props: Vec::new(),
            accessors: Vec::new(),
        });
        Control::Normal(JsVal::Obj(obj_id))
    }

    fn eval_template(
        &mut self,
        quasis: &[Symbol],
        exprs: &[Expr],
        env: EnvId,
        this_val: JsVal,
    ) -> Control {
        let mut result = String::new();
        for (idx, quasi) in quasis.iter().enumerate() {
            quasi.with_str(|s| result.push_str(s));
            if let Some(sub) = exprs.get(idx) {
                let val = match self.eval_expr(sub, env, this_val) {
                    Control::Normal(v) => v,
                    other => return other,
                };
                let text = match self.val_to_js_string(val) {
                    Ok(s) => s,
                    Err(ctrl) => return ctrl,
                };
                result.push_str(&text);
            }
        }
        Control::Normal(JsVal::Str(intern(&result)))
    }

    fn eval_object_literal(
        &mut self,
        props: &[ObjectProp],
        env: EnvId,
        this_val: JsVal,
    ) -> Control {
        let mut out_props: Vec<(Symbol, JsVal)> = Vec::with_capacity(props.len());
        let mut out_accessors: Vec<(Symbol, Accessor)> = Vec::new();
        for prop in props {
            match prop {
                ObjectProp::KeyValue { key, value } => {
                    let key_sym = match self.eval_member_key(key, env, this_val) {
                        Ok(k) => k,
                        Err(ctrl) => return ctrl,
                    };
                    let val = match self.eval_expr(value, env, this_val) {
                        Control::Normal(v) => v,
                        other => return other,
                    };
                    set_object_data_prop(&mut out_props, &mut out_accessors, key_sym, val);
                }
                ObjectProp::Getter { key, fn_id } => {
                    let key_sym = match self.eval_member_key(key, env, this_val) {
                        Ok(k) => k,
                        Err(ctrl) => return ctrl,
                    };
                    out_props.retain(|(existing, _)| *existing != key_sym);
                    let fn_obj = self.alloc_closure(*fn_id, env);
                    upsert_accessor(&mut out_accessors, key_sym, Some(JsVal::Obj(fn_obj)), None);
                }
                ObjectProp::Setter { key, fn_id } => {
                    let key_sym = match self.eval_member_key(key, env, this_val) {
                        Ok(k) => k,
                        Err(ctrl) => return ctrl,
                    };
                    out_props.retain(|(existing, _)| *existing != key_sym);
                    let fn_obj = self.alloc_closure(*fn_id, env);
                    upsert_accessor(&mut out_accessors, key_sym, None, Some(JsVal::Obj(fn_obj)));
                }
                ObjectProp::Spread(spread_expr) => {
                    if let Err(ctrl) = self.eval_object_spread(
                        spread_expr,
                        env,
                        this_val,
                        &mut out_props,
                        &mut out_accessors,
                    ) {
                        return ctrl;
                    }
                }
            }
        }
        let id = self.heap.alloc_obj(JsObject::Plain {
            proto: None,
            props: out_props,
            accessors: out_accessors,
        });
        Control::Normal(JsVal::Obj(id))
    }

    fn eval_object_spread(
        &mut self,
        spread_expr: &Expr,
        env: EnvId,
        this_val: JsVal,
        out_props: &mut Vec<(Symbol, JsVal)>,
        out_accessors: &mut Vec<(Symbol, Accessor)>,
    ) -> Result<(), Control> {
        let val = match self.eval_expr(spread_expr, env, this_val) {
            Control::Normal(v) => v,
            other => return Err(other),
        };
        if let JsVal::Obj(obj_id) = val
            && let JsObject::Plain { props: src, accessors: src_acc, .. } =
                self.heap.get_obj(obj_id).clone()
        {
            for (k, v) in src {
                set_object_data_prop(out_props, out_accessors, k, v);
            }
            for (k, _) in src_acc {
                let v = self.read_property(val, k)?;
                set_object_data_prop(out_props, out_accessors, k, v);
            }
        }
        Ok(())
    }

    fn eval_unary(&mut self, op: UnaryOp, arg: &Expr, env: EnvId, this_val: JsVal) -> Control {
        let val = match self.eval_expr(arg, env, this_val) {
            Control::Normal(v) => v,
            other => return other,
        };
        let res = match op {
            UnaryOp::Not => JsVal::Bool(!val.is_truthy()),
            UnaryOp::Neg => JsVal::Num(-val.to_number()),
            UnaryOp::Plus => JsVal::Num(val.to_number()),
            UnaryOp::BitNot => JsVal::Num(f64::from(!to_int32(val.to_number()))),
            UnaryOp::Void => JsVal::Undefined,
            UnaryOp::Typeof => {
                let ty = match val {
                    JsVal::Undefined => "undefined",
                    JsVal::Null => "object",
                    JsVal::Bool(_) => "boolean",
                    JsVal::Num(_) | JsVal::Random(_) => "number",
                    JsVal::Str(_) => "string",
                    JsVal::Obj(id) => match self.heap.get_obj(id) {
                        JsObject::Closure { .. } => "function",
                        _ => "object",
                    },
                };
                JsVal::Str(intern(ty))
            }
        };
        Control::Normal(res)
    }

    fn eval_delete(
        &mut self,
        object: &Expr,
        property: &MemberKey,
        optional: bool,
        env: EnvId,
        this_val: JsVal,
    ) -> Control {
        let obj_val = match self.eval_expr(object, env, this_val) {
            Control::Normal(v) => v,
            Control::ChainShortCircuit => return Control::Normal(JsVal::Bool(true)),
            other => return other,
        };
        if optional && matches!(obj_val, JsVal::Null | JsVal::Undefined) {
            return Control::Normal(JsVal::Bool(true));
        }
        if let Err(ctrl) =
            self.require_object_coercible(obj_val, "convert undefined or null to object")
        {
            return ctrl;
        }
        let key = match self.eval_member_key(property, env, this_val) {
            Ok(k) => k,
            Err(ctrl) => return ctrl,
        };
        let deleted = match obj_val {
            JsVal::Obj(id) => self.heap.delete_prop(id, key),
            _ => true,
        };
        Control::Normal(JsVal::Bool(deleted))
    }

    fn eval_update(
        &mut self,
        op: UpdateOp,
        prefix: bool,
        target: &AssignTarget,
        env: EnvId,
        this_val: JsVal,
    ) -> Control {
        let current = match self.read_target(target, env, this_val) {
            Ok(v) => v,
            Err(ctrl) => return ctrl,
        };
        let old_num = current.to_number();
        let new_num = match op {
            UpdateOp::Inc => old_num + 1.0,
            UpdateOp::Dec => old_num - 1.0,
        };
        let new_val = JsVal::Num(new_num);
        if let Err(ctrl) = self.write_target(target, new_val, env, this_val) {
            return ctrl;
        }
        Control::Normal(if prefix { new_val } else { JsVal::Num(old_num) })
    }

    fn eval_binary_expr(
        &mut self,
        op: BinaryOp,
        left: &Expr,
        right: &Expr,
        env: EnvId,
        this_val: JsVal,
    ) -> Control {
        let lhs = match self.eval_expr(left, env, this_val) {
            Control::Normal(v) => v,
            other => return other,
        };
        let rhs = match self.eval_expr(right, env, this_val) {
            Control::Normal(v) => v,
            other => return other,
        };
        match self.eval_binary(op, lhs, rhs) {
            Ok(val) => Control::Normal(val),
            Err(ctrl) => ctrl,
        }
    }

    fn eval_logical(
        &mut self,
        op: LogicalOp,
        left: &Expr,
        right: &Expr,
        env: EnvId,
        this_val: JsVal,
    ) -> Control {
        let lhs = match self.eval_expr(left, env, this_val) {
            Control::Normal(v) => v,
            other => return other,
        };
        match op {
            LogicalOp::And => {
                if lhs.is_truthy() {
                    self.eval_expr(right, env, this_val)
                } else {
                    Control::Normal(lhs)
                }
            }
            LogicalOp::Or => {
                if lhs.is_truthy() {
                    Control::Normal(lhs)
                } else {
                    self.eval_expr(right, env, this_val)
                }
            }
            LogicalOp::Nullish => {
                if matches!(lhs, JsVal::Null | JsVal::Undefined) {
                    self.eval_expr(right, env, this_val)
                } else {
                    Control::Normal(lhs)
                }
            }
        }
    }

    fn eval_assign(
        &mut self,
        op: AssignOp,
        target: &AssignTarget,
        value: &Expr,
        env: EnvId,
        this_val: JsVal,
    ) -> Control {
        if op == AssignOp::Assign {
            let val = match self.eval_expr(value, env, this_val) {
                Control::Normal(v) => v,
                other => return other,
            };
            if let Err(ctrl) = self.write_target(target, val, env, this_val) {
                return ctrl;
            }
            return Control::Normal(val);
        }
        let lhs = match self.read_target(target, env, this_val) {
            Ok(v) => v,
            Err(ctrl) => return ctrl,
        };
        let new_val = match op {
            AssignOp::AndAssign => {
                if !lhs.is_truthy() {
                    return Control::Normal(lhs);
                }
                match self.eval_expr(value, env, this_val) {
                    Control::Normal(v) => v,
                    other => return other,
                }
            }
            AssignOp::OrAssign => {
                if lhs.is_truthy() {
                    return Control::Normal(lhs);
                }
                match self.eval_expr(value, env, this_val) {
                    Control::Normal(v) => v,
                    other => return other,
                }
            }
            AssignOp::NullishAssign => {
                if !matches!(lhs, JsVal::Null | JsVal::Undefined) {
                    return Control::Normal(lhs);
                }
                match self.eval_expr(value, env, this_val) {
                    Control::Normal(v) => v,
                    other => return other,
                }
            }
            _ => {
                let rhs = match self.eval_expr(value, env, this_val) {
                    Control::Normal(v) => v,
                    other => return other,
                };
                let bin_op = match op {
                    AssignOp::AddAssign => BinaryOp::Add,
                    AssignOp::SubAssign => BinaryOp::Sub,
                    AssignOp::MulAssign => BinaryOp::Mul,
                    AssignOp::DivAssign => BinaryOp::Div,
                    AssignOp::RemAssign => BinaryOp::Rem,
                    AssignOp::Assign
                    | AssignOp::AndAssign
                    | AssignOp::OrAssign
                    | AssignOp::NullishAssign => unreachable!(),
                };
                match self.eval_binary(bin_op, lhs, rhs) {
                    Ok(v) => v,
                    Err(ctrl) => return ctrl,
                }
            }
        };
        if let Err(ctrl) = self.write_target(target, new_val, env, this_val) {
            return ctrl;
        }
        Control::Normal(new_val)
    }

    fn eval_member(
        &mut self,
        object: &Expr,
        property: &MemberKey,
        optional: bool,
        env: EnvId,
        this_val: JsVal,
    ) -> Control {
        if let (Expr::Ident(ns), MemberKey::Static(prop)) = (object, property)
            && self.heap.lookup_binding(env, *ns).is_none()
            && let Some(val) = eval_static_global_prop(*ns, *prop)
        {
            return Control::Normal(val);
        }
        let obj_val = match self.eval_expr(object, env, this_val) {
            Control::Normal(v) => v,
            other => return other,
        };
        if optional && matches!(obj_val, JsVal::Null | JsVal::Undefined) {
            return Control::ChainShortCircuit;
        }
        if let Err(ctrl) = self.require_object_coercible(obj_val, "read properties") {
            return ctrl;
        }
        let key = match self.eval_member_key(property, env, this_val) {
            Ok(k) => k,
            Err(ctrl) => return ctrl,
        };
        match self.read_property(obj_val, key) {
            Ok(v) => Control::Normal(v),
            Err(ctrl) => ctrl,
        }
    }

    fn eval_await(&mut self, inner: &Expr, env: EnvId, this_val: JsVal) -> Control {
        let awaited = match self.eval_expr(inner, env, this_val) {
            Control::Normal(v) => v,
            other => return other,
        };
        if let JsVal::Obj(promise_id) = awaited
            && matches!(self.heap.get_obj(promise_id), JsObject::Promise { .. })
        {
            if let JsObject::Promise { handled, .. } = self.heap.get_obj_mut(promise_id) {
                *handled = true;
            }
            if matches!(
                self.heap.get_obj(promise_id),
                JsObject::Promise { state: PromiseState::Pending, .. }
            ) {
                match self.drain_microtasks_until(Some(promise_id)) {
                    Control::Normal(_) | Control::Return(_) => {}
                    other => return other,
                }
            }
            return match self.heap.get_obj(promise_id) {
                JsObject::Promise { state: PromiseState::Fulfilled(val), .. } => {
                    Control::Normal(*val)
                }
                JsObject::Promise { state: PromiseState::Rejected(reason), .. } => {
                    Control::Throw(*reason)
                }
                _ => Control::EngineError(String::from("await on promise that never settles")),
            };
        }
        Control::Normal(awaited)
    }

    fn eval_binary(&self, op: BinaryOp, lhs: JsVal, rhs: JsVal) -> Result<JsVal, Control> {
        let val = match op {
            BinaryOp::Add => {
                if matches!(lhs, JsVal::Str(_)) || matches!(rhs, JsVal::Str(_)) {
                    let mut combined = self.val_to_js_string(lhs)?;
                    combined.push_str(&self.val_to_js_string(rhs)?);
                    JsVal::Str(intern(&combined))
                } else {
                    JsVal::Num(lhs.to_number() + rhs.to_number())
                }
            }
            BinaryOp::Sub => JsVal::Num(lhs.to_number() - rhs.to_number()),
            BinaryOp::Mul => JsVal::Num(lhs.to_number() * rhs.to_number()),
            BinaryOp::Div => JsVal::Num(lhs.to_number() / rhs.to_number()),
            BinaryOp::Rem => JsVal::Num(lhs.to_number() % rhs.to_number()),
            BinaryOp::Pow => JsVal::Num(lhs.to_number().powf(rhs.to_number())),
            BinaryOp::StrictEq => JsVal::Bool(lhs.strict_eq(rhs)),
            BinaryOp::StrictNe => JsVal::Bool(!lhs.strict_eq(rhs)),
            BinaryOp::LooseEq => JsVal::Bool(lhs.loose_eq(rhs)),
            BinaryOp::LooseNe => JsVal::Bool(!lhs.loose_eq(rhs)),
            BinaryOp::Lt => match (lhs, rhs) {
                (JsVal::Str(a), JsVal::Str(b)) => JsVal::Bool(a < b),
                _ => JsVal::Bool(lhs.to_number() < rhs.to_number()),
            },
            BinaryOp::Le => match (lhs, rhs) {
                (JsVal::Str(a), JsVal::Str(b)) => JsVal::Bool(a <= b),
                _ => JsVal::Bool(lhs.to_number() <= rhs.to_number()),
            },
            BinaryOp::Gt => match (lhs, rhs) {
                (JsVal::Str(a), JsVal::Str(b)) => JsVal::Bool(a > b),
                _ => JsVal::Bool(lhs.to_number() > rhs.to_number()),
            },
            BinaryOp::Ge => match (lhs, rhs) {
                (JsVal::Str(a), JsVal::Str(b)) => JsVal::Bool(a >= b),
                _ => JsVal::Bool(lhs.to_number() >= rhs.to_number()),
            },
            BinaryOp::BitAnd => {
                let res = to_int32(lhs.to_number()) & to_int32(rhs.to_number());
                JsVal::Num(f64::from(res))
            }
            BinaryOp::BitOr => {
                let res = to_int32(lhs.to_number()) | to_int32(rhs.to_number());
                JsVal::Num(f64::from(res))
            }
            BinaryOp::BitXor => {
                let res = to_int32(lhs.to_number()) ^ to_int32(rhs.to_number());
                JsVal::Num(f64::from(res))
            }
            BinaryOp::Shl => {
                let shift = to_uint32(rhs.to_number()) & 31;
                let res = to_int32(lhs.to_number()).wrapping_shl(shift);
                JsVal::Num(f64::from(res))
            }
            BinaryOp::Shr => {
                let shift = to_uint32(rhs.to_number()) & 31;
                let res = to_int32(lhs.to_number()).wrapping_shr(shift);
                JsVal::Num(f64::from(res))
            }
            BinaryOp::UShr => {
                let shift = to_uint32(rhs.to_number()) & 31;
                let res = to_uint32(lhs.to_number()).wrapping_shr(shift);
                JsVal::Num(f64::from(res))
            }
            BinaryOp::In => {
                let key = intern(&self.val_to_js_string(lhs)?);
                match rhs {
                    JsVal::Obj(id) => JsVal::Bool(self.heap.has_prop(id, key)),
                    _ => JsVal::Bool(false),
                }
            }
            BinaryOp::Instanceof => {
                let JsVal::Obj(lhs_id) = lhs else {
                    return Ok(JsVal::Bool(false));
                };
                let JsVal::Obj(rhs_id) = rhs else {
                    return Ok(JsVal::Bool(false));
                };
                let JsVal::Obj(target_proto) = self.heap.get_prop(rhs_id, intern("prototype"))
                else {
                    return Ok(JsVal::Bool(false));
                };
                let mut cur = lhs_id;
                for _ in 0..64 {
                    if let JsObject::Plain { proto: Some(p), .. } = self.heap.get_obj(cur) {
                        if *p == target_proto {
                            return Ok(JsVal::Bool(true));
                        }
                        cur = *p;
                    } else {
                        break;
                    }
                }
                JsVal::Bool(false)
            }
        };
        Ok(val)
    }

    fn eval_member_key(
        &mut self,
        key: &MemberKey,
        env: EnvId,
        this_val: JsVal,
    ) -> Result<Symbol, Control> {
        match key {
            MemberKey::Static(sym) => Ok(*sym),
            MemberKey::Computed(expr) => match self.eval_expr(expr, env, this_val) {
                Control::Normal(val) => Ok(intern(&self.val_to_js_string(val)?)),
                other => Err(other),
            },
        }
    }

    pub(crate) fn read_property(&mut self, obj_val: JsVal, key: Symbol) -> Result<JsVal, Control> {
        match obj_val {
            JsVal::Obj(id) => match self.heap.lookup_prop(id, key) {
                PropLookup::Data(val) => Ok(val),
                PropLookup::Getter(getter_fn) => match self.call_value(getter_fn, obj_val, &[]) {
                    Control::Normal(v) | Control::Return(v) => Ok(v),
                    other => Err(other),
                },
                PropLookup::Missing => Ok(JsVal::Undefined),
            },
            JsVal::Str(sym) => Ok(key.with_str(|k| {
                if k == "length" {
                    #[expect(
                        clippy::cast_precision_loss,
                        reason = "ECMAScript Number is IEEE-754 f64; integer-to-f64 conversion matches JS semantics"
                    )]
                    JsVal::Num(sym.with_str(|s| s.encode_utf16().count()) as f64)
                } else if let Ok(idx) = k.parse::<usize>() {
                    sym.with_str(|s| {
                        s.encode_utf16().nth(idx).map_or(JsVal::Undefined, |unit| {
                            JsVal::Str(intern(&String::from_utf16_lossy(&[unit])))
                        })
                    })
                } else {
                    JsVal::Undefined
                }
            })),
            _ => Ok(JsVal::Undefined),
        }
    }

    pub(crate) fn write_property(
        &mut self,
        id: ObjId,
        key: Symbol,
        val: JsVal,
    ) -> Result<(), Control> {
        match self.heap.lookup_setter(id, key) {
            SetterLookup::Setter(setter_fn) => {
                match self.call_value(setter_fn, JsVal::Obj(id), &[val]) {
                    Control::Normal(_) | Control::Return(_) => Ok(()),
                    other => Err(other),
                }
            }
            SetterLookup::ReadOnlyGetter => Err(Control::Throw(self.alloc_error(
                "TypeError",
                &format!("Cannot set property {key} which has only a getter"),
            ))),
            SetterLookup::None => {
                self.heap.set_prop(id, key, val);
                Ok(())
            }
        }
    }

    fn read_target(
        &mut self,
        target: &AssignTarget,
        env: EnvId,
        this_val: JsVal,
    ) -> Result<JsVal, Control> {
        match target {
            AssignTarget::Ident(name) => {
                Ok(self.heap.lookup_binding(env, *name).unwrap_or(JsVal::Undefined))
            }
            AssignTarget::Member { object, property } => {
                let obj_val = match self.eval_expr(object, env, this_val) {
                    Control::Normal(v) => v,
                    other => return Err(other),
                };
                self.require_object_coercible(obj_val, "read properties")?;
                let key = self.eval_member_key(property, env, this_val)?;
                self.read_property(obj_val, key)
            }
        }
    }

    fn write_target(
        &mut self,
        target: &AssignTarget,
        val: JsVal,
        env: EnvId,
        this_val: JsVal,
    ) -> Result<(), Control> {
        match target {
            AssignTarget::Ident(name) => {
                if !self.heap.assign_binding(env, *name, val) {
                    self.heap.define_binding(self.heap.root_env, *name, val);
                }
                Ok(())
            }
            AssignTarget::Member { object, property } => {
                let obj_val = match self.eval_expr(object, env, this_val) {
                    Control::Normal(v) => v,
                    other => return Err(other),
                };
                self.require_object_coercible(obj_val, "set properties")?;
                let key = self.eval_member_key(property, env, this_val)?;
                if let JsVal::Obj(id) = obj_val {
                    self.write_property(id, key, val)?;
                }
                Ok(())
            }
        }
    }

    fn eval_call_args(
        &mut self,
        args: &[CallArg],
        env: EnvId,
        this_val: JsVal,
    ) -> Result<Vec<JsVal>, Control> {
        let mut out = Vec::with_capacity(args.len());
        for arg in args {
            match arg {
                CallArg::Expr(expr) => match self.eval_expr(expr, env, this_val) {
                    Control::Normal(v) => out.push(v),
                    other => return Err(other),
                },
                CallArg::Spread(expr) => match self.eval_expr(expr, env, this_val) {
                    Control::Normal(v) => out.extend(self.collect_iterable(v)?),
                    other => return Err(other),
                },
            }
        }
        Ok(out)
    }

    fn eval_call(
        &mut self,
        callee: &Expr,
        raw_args: &[CallArg],
        optional: bool,
        env: EnvId,
        this_val: JsVal,
    ) -> Control {
        if matches!(callee, Expr::Super) {
            return self.eval_super_call(raw_args, env, this_val);
        }

        if let Expr::Member { object, property: MemberKey::Static(method), optional: member_opt } =
            callee
        {
            if let Expr::Ident(ns) = object.as_ref()
                && self.heap.lookup_binding(env, *ns).is_none()
            {
                let args = match self.eval_call_args(raw_args, env, this_val) {
                    Ok(v) => v,
                    Err(ctrl) => return ctrl,
                };
                if let Some(ctrl) = self.call_global_namespace_method(*ns, *method, &args) {
                    return ctrl;
                }
            }

            let receiver = match self.eval_expr(object, env, this_val) {
                Control::Normal(v) => v,
                other => return other,
            };
            if *member_opt && matches!(receiver, JsVal::Null | JsVal::Undefined) {
                return Control::ChainShortCircuit;
            }
            if optional {
                if let Err(ctrl) = self.require_object_coercible(receiver, "read properties") {
                    return ctrl;
                }
                if let JsVal::Obj(obj_id) = receiver
                    && matches!(self.heap.get_obj(obj_id), JsObject::Plain { .. })
                    && !method.with_str(|m| m == "hasOwnProperty")
                    && matches!(self.heap.get_prop(obj_id, *method), JsVal::Null | JsVal::Undefined)
                {
                    return Control::ChainShortCircuit;
                }
            }
            let args = match self.eval_call_args(raw_args, env, this_val) {
                Ok(v) => v,
                Err(ctrl) => return ctrl,
            };
            return self.call_method(receiver, *method, &args);
        }

        if let Expr::Ident(name) = callee
            && self.heap.lookup_binding(env, *name).is_none()
        {
            let args = match self.eval_call_args(raw_args, env, this_val) {
                Ok(v) => v,
                Err(ctrl) => return ctrl,
            };
            if let Some(ctrl) = self.call_global_function(*name, &args) {
                return ctrl;
            }
        }

        let callee_val = match self.eval_expr(callee, env, this_val) {
            Control::Normal(v) => v,
            other => return other,
        };
        if optional && matches!(callee_val, JsVal::Null | JsVal::Undefined) {
            return Control::ChainShortCircuit;
        }
        let args = match self.eval_call_args(raw_args, env, this_val) {
            Ok(v) => v,
            Err(ctrl) => return ctrl,
        };
        self.call_value(callee_val, JsVal::Undefined, &args)
    }

    fn eval_super_call(&mut self, raw_args: &[CallArg], env: EnvId, this_val: JsVal) -> Control {
        let args = match self.eval_call_args(raw_args, env, this_val) {
            Ok(v) => v,
            Err(ctrl) => return ctrl,
        };
        let super_ctor =
            self.heap.lookup_binding(env, intern("__super")).unwrap_or(JsVal::Undefined);
        let ret_val = match self.call_value(super_ctor, this_val, &args) {
            Control::Normal(v) | Control::Return(v) => v,
            other => return other,
        };
        if let Some(init_fn) = self.heap.lookup_binding(env, intern("__init_fields"))
            && !matches!(init_fn, JsVal::Undefined)
        {
            let target_this = if matches!(ret_val, JsVal::Obj(_)) { ret_val } else { this_val };
            match self.call_value(init_fn, target_this, &[]) {
                Control::Normal(_) | Control::Return(_) => {}
                other => return other,
            }
        }
        Control::Normal(ret_val)
    }

    fn eval_new(
        &mut self,
        callee: &Expr,
        raw_args: &[CallArg],
        env: EnvId,
        this_val: JsVal,
    ) -> Control {
        let args = match self.eval_call_args(raw_args, env, this_val) {
            Ok(v) => v,
            Err(ctrl) => return ctrl,
        };
        if let Expr::Ident(name) = callee
            && self.heap.lookup_binding(env, *name).is_none()
            && let Some(ctrl) = self.construct_builtin(*name, &args)
        {
            return ctrl;
        }
        let ctor_val = match self.eval_expr(callee, env, this_val) {
            Control::Normal(v) => v,
            other => return other,
        };
        let JsVal::Obj(ctor_id) = ctor_val else {
            return Control::Throw(self.alloc_error("TypeError", "callee is not a constructor"));
        };
        let proto = match self.heap.get_prop(ctor_id, intern("prototype")) {
            JsVal::Obj(proto_id) => Some(proto_id),
            _ => None,
        };
        let instance = self.heap.alloc_obj(JsObject::Plain {
            proto,
            props: Vec::new(),
            accessors: Vec::new(),
        });
        match self.call_value(ctor_val, JsVal::Obj(instance), &args) {
            Control::Normal(JsVal::Obj(ret_obj)) | Control::Return(JsVal::Obj(ret_obj)) => {
                Control::Normal(JsVal::Obj(ret_obj))
            }
            Control::Normal(_) | Control::Return(_) => Control::Normal(JsVal::Obj(instance)),
            other => other,
        }
    }

    pub(crate) fn call_value(&mut self, callee: JsVal, this_val: JsVal, args: &[JsVal]) -> Control {
        let JsVal::Obj(callee_id) = callee else {
            return Control::Throw(self.alloc_error("TypeError", "value is not callable"));
        };
        let (fn_id, closure_env, bound_this, has_bound_args) = match self.heap.get_obj(callee_id) {
            JsObject::Closure { fn_id, env, bound_this, bound_args, .. } => {
                (*fn_id, *env, *bound_this, !bound_args.is_empty())
            }
            _ => {
                return Control::Throw(self.alloc_error("TypeError", "object is not callable"));
            }
        };

        if let Some(ctrl) = self.call_builtin_fn_id(fn_id, closure_env, bound_this, args) {
            return ctrl;
        }
        if self.call_depth >= MAX_CALL_DEPTH {
            return Control::EngineError(String::from("maximum call stack depth exceeded"));
        }

        let effective_this = bound_this.unwrap_or(this_val);
        if !has_bound_args {
            return self.call_user_fn(fn_id, callee, closure_env, effective_this, args);
        }
        let mut combined = match self.heap.get_obj(callee_id) {
            JsObject::Closure { bound_args, .. } => bound_args.clone(),
            _ => Vec::new(),
        };
        combined.extend_from_slice(args);
        self.call_user_fn(fn_id, callee, closure_env, effective_this, &combined)
    }

    fn call_builtin_fn_id(
        &mut self,
        fn_id: FnId,
        closure_env: EnvId,
        bound_this: Option<JsVal>,
        args: &[JsVal],
    ) -> Option<Control> {
        if fn_id == FN_DEFAULT_CTOR {
            return Some(Control::Normal(JsVal::Undefined));
        }
        if fn_id == FN_LIVE_EXPORT_GETTER {
            let val = match bound_this {
                Some(JsVal::Str(origin_local)) => {
                    self.heap.lookup_binding(closure_env, origin_local).unwrap_or(JsVal::Undefined)
                }
                _ => JsVal::Undefined,
            };
            return Some(Control::Normal(val));
        }
        if fn_id == FN_PROMISE_RESOLVE {
            if let Some(JsVal::Obj(pid)) =
                self.heap.lookup_binding(closure_env, intern("__promise"))
            {
                let val = args.first().copied().unwrap_or(JsVal::Undefined);
                self.resolve_promise(pid, val);
            }
            return Some(Control::Normal(JsVal::Undefined));
        }
        if fn_id == FN_PROMISE_REJECT {
            if let Some(JsVal::Obj(pid)) =
                self.heap.lookup_binding(closure_env, intern("__promise"))
            {
                let reason = args.first().copied().unwrap_or(JsVal::Undefined);
                self.reject_promise(pid, reason);
            }
            return Some(Control::Normal(JsVal::Undefined));
        }
        if fn_id == FN_PROMISE_ALL_FULFILL {
            self.handle_promise_all_fulfill(closure_env, args);
            return Some(Control::Normal(JsVal::Undefined));
        }
        if fn_id == FN_PROMISE_ALL_REJECT {
            self.handle_promise_all_reject(closure_env, args);
            return Some(Control::Normal(JsVal::Undefined));
        }
        None
    }

    fn handle_promise_all_fulfill(&mut self, closure_env: EnvId, args: &[JsVal]) {
        let settled = matches!(
            self.heap.lookup_binding(closure_env, intern("__settled")),
            Some(JsVal::Bool(true))
        );
        if settled {
            return;
        }
        let (
            Some(JsVal::Obj(derived)),
            Some(JsVal::Obj(results_id)),
            Some(JsVal::Num(rem)),
            Some(JsVal::Num(idx_num)),
        ) = (
            self.heap.lookup_binding(closure_env, intern("__derived")),
            self.heap.lookup_binding(closure_env, intern("__results")),
            self.heap.lookup_binding(closure_env, intern("__remaining")),
            self.heap.lookup_binding(closure_env, intern("__index")),
        )
        else {
            return;
        };
        let val = args.first().copied().unwrap_or(JsVal::Undefined);
        #[expect(
            clippy::cast_possible_truncation,
            reason = "value is range-checked or bit-masked before narrowing cast"
        )]
        #[expect(
            clippy::cast_sign_loss,
            reason = "value is checked non-negative before unsigned cast"
        )]
        let idx = idx_num as usize;
        if let JsObject::Array(items) = self.heap.get_obj_mut(results_id)
            && idx < items.len()
        {
            items[idx] = val;
        }
        let next_rem = rem - 1.0;
        self.heap.assign_binding(closure_env, intern("__remaining"), JsVal::Num(next_rem));
        if next_rem <= 0.0 {
            self.heap.assign_binding(closure_env, intern("__settled"), JsVal::Bool(true));
            self.resolve_promise(derived, JsVal::Obj(results_id));
        }
    }

    fn handle_promise_all_reject(&mut self, closure_env: EnvId, args: &[JsVal]) {
        let settled = matches!(
            self.heap.lookup_binding(closure_env, intern("__settled")),
            Some(JsVal::Bool(true))
        );
        if !settled
            && let Some(JsVal::Obj(derived)) =
                self.heap.lookup_binding(closure_env, intern("__derived"))
        {
            self.heap.assign_binding(closure_env, intern("__settled"), JsVal::Bool(true));
            let reason = args.first().copied().unwrap_or(JsVal::Undefined);
            self.reject_promise(derived, reason);
        }
    }

    fn call_user_fn(
        &mut self,
        fn_id: FnId,
        callee: JsVal,
        closure_env: EnvId,
        effective_this: JsVal,
        effective_args: &[JsVal],
    ) -> Control {
        let fn_def: &FnDef = &self.module.functions[fn_id.index()];
        let cap = fn_def.params.len() + usize::from(fn_def.name.is_some());
        let call_env = self.heap.alloc_env_with_capacity(Some(closure_env), cap);
        if let Some(fn_name) = fn_def.name {
            self.heap.define_binding(call_env, fn_name, callee);
        }

        for (idx, param) in fn_def.params.iter().enumerate() {
            let val = if param.is_rest {
                let tail = effective_args.get(idx..).unwrap_or(&[]).to_vec();
                JsVal::Obj(self.heap.alloc_obj(JsObject::Array(tail)))
            } else {
                let raw = effective_args.get(idx).copied().unwrap_or(JsVal::Undefined);
                if matches!(raw, JsVal::Undefined)
                    && let Some(def_expr) = &param.default
                {
                    match self.eval_expr(def_expr, call_env, effective_this) {
                        Control::Normal(v) => v,
                        other => return other,
                    }
                } else {
                    raw
                }
            };
            match self.bind_pattern(&param.pattern, val, call_env, effective_this) {
                Control::Normal(_) => {}
                other => return other,
            }
        }

        self.call_depth += 1;
        let outcome = self.exec_block(&fn_def.body, call_env, effective_this);
        self.call_depth -= 1;

        if fn_def.is_async {
            match outcome {
                Control::Normal(v) | Control::Return(v) => {
                    let pid = self.heap.alloc_obj(JsObject::Promise {
                        state: PromiseState::Fulfilled(v),
                        reactions: Vec::new(),
                        handled: false,
                    });
                    Control::Normal(JsVal::Obj(pid))
                }
                Control::Throw(err) => {
                    let pid = self.heap.alloc_obj(JsObject::Promise {
                        state: PromiseState::Rejected(err),
                        reactions: Vec::new(),
                        handled: false,
                    });
                    Control::Normal(JsVal::Obj(pid))
                }
                other => other,
            }
        } else {
            match outcome {
                Control::Return(v) => Control::Normal(v),
                Control::Normal(_) => Control::Normal(JsVal::Undefined),
                other => other,
            }
        }
    }
}

fn set_object_data_prop(
    out_props: &mut Vec<(Symbol, JsVal)>,
    out_accessors: &mut Vec<(Symbol, Accessor)>,
    key: Symbol,
    val: JsVal,
) {
    out_accessors.retain(|(existing, _)| *existing != key);
    if let Some((_, slot)) = out_props.iter_mut().find(|(existing, _)| *existing == key) {
        *slot = val;
    } else {
        out_props.push((key, val));
    }
}

fn eval_static_global_prop(ns: Symbol, prop: Symbol) -> Option<JsVal> {
    let ns_str = ns.resolve();
    let prop_str = prop.resolve();
    match (ns_str.as_ref(), prop_str.as_ref()) {
        ("Math", "PI") => Some(JsVal::Num(std::f64::consts::PI)),
        ("Math", "E") => Some(JsVal::Num(std::f64::consts::E)),
        ("Number", "MAX_SAFE_INTEGER") => Some(JsVal::Num(9_007_199_254_740_991.0)),
        ("Number", "MIN_SAFE_INTEGER") => Some(JsVal::Num(-9_007_199_254_740_991.0)),
        ("Number", "POSITIVE_INFINITY") => Some(JsVal::Num(f64::INFINITY)),
        ("Number", "NEGATIVE_INFINITY") => Some(JsVal::Num(f64::NEG_INFINITY)),
        ("Number", "NaN") => Some(JsVal::Num(f64::NAN)),
        _ => None,
    }
}

fn to_uint32(value: f64) -> u32 {
    if !value.is_finite() || value == 0.0 {
        return 0;
    }
    #[expect(
        clippy::cast_possible_truncation,
        reason = "value is range-checked or bit-masked before narrowing cast"
    )]
    #[expect(clippy::cast_sign_loss, reason = "value is checked non-negative before unsigned cast")]
    {
        value.trunc().rem_euclid(4_294_967_296.0) as u32
    }
}

fn to_int32(value: f64) -> i32 {
    #[expect(
        clippy::cast_possible_wrap,
        reason = "length/index fits within signed range for JS negative-index arithmetic"
    )]
    {
        to_uint32(value) as i32
    }
}
