use tla_core::{Symbol, intern};

use crate::eval::{Control, Evaluator, FN_DEFAULT_CTOR, upsert_accessor};
use crate::heap::{Accessor, JsObject};
use crate::ir::{ClassDef, Expr, Pattern, Stmt, SwitchCase, VarDeclarator};
use crate::value::{EnvId, FnId, JsVal, ObjId};

impl Evaluator<'_> {
    pub(crate) fn exec_block(&mut self, stmts: &[Stmt], env: EnvId, this_val: JsVal) -> Control {
        for stmt in stmts {
            if let Stmt::FnDecl { name, fn_id } = stmt {
                let obj = self.alloc_closure(*fn_id, env);
                self.heap.define_binding(env, *name, JsVal::Obj(obj));
            }
        }
        for stmt in stmts {
            if matches!(stmt, Stmt::FnDecl { .. }) {
                continue;
            }
            match self.exec_stmt(stmt, env, this_val) {
                Control::Normal(_) => {}
                other => return other,
            }
        }
        Control::Normal(JsVal::Undefined)
    }

    pub(crate) fn exec_stmt(&mut self, stmt: &Stmt, env: EnvId, this_val: JsVal) -> Control {
        if let Err(ctrl) = self.tick() {
            return ctrl;
        }
        match stmt {
            Stmt::Empty => Control::Normal(JsVal::Undefined),
            Stmt::Expr(expr) => self.eval_expr(expr, env, this_val),
            Stmt::Block(stmts) => {
                let block_env = self.heap.alloc_env(Some(env));
                self.exec_block(stmts, block_env, this_val)
            }
            Stmt::VarDecl { decls, .. } => self.exec_var_decl(decls, env, this_val),
            Stmt::FnDecl { name, fn_id } => {
                let obj = self.alloc_closure(*fn_id, env);
                self.heap.define_binding(env, *name, JsVal::Obj(obj));
                Control::Normal(JsVal::Undefined)
            }
            Stmt::ClassDecl(class_def) => self.exec_class_decl(class_def, env, this_val),
            Stmt::If { test, consequent, alternate } => {
                self.exec_if(test, consequent, alternate.as_deref(), env, this_val)
            }
            Stmt::While { test, body } => self.exec_while(test, body, env, this_val),
            Stmt::DoWhile { body, test } => self.exec_do_while(body, test, env, this_val),
            Stmt::For { init, test, update, body } => {
                self.exec_for(init.as_deref(), test.as_ref(), update.as_ref(), body, env, this_val)
            }
            Stmt::ForOf { binding, iterable, body } => {
                self.exec_for_of(binding, iterable, body, env, this_val)
            }
            Stmt::ForIn { binding, object, body } => {
                self.exec_for_in(binding, object, body, env, this_val)
            }
            Stmt::Switch { discriminant, cases } => {
                self.exec_switch(discriminant, cases, env, this_val)
            }
            Stmt::Try { block, catch_param, catch_body, finally_body } => self.exec_try(
                block,
                catch_param.as_ref(),
                catch_body.as_deref(),
                finally_body.as_deref(),
                env,
                this_val,
            ),
            Stmt::Return(expr) => match expr {
                Some(inner) => match self.eval_expr(inner, env, this_val) {
                    Control::Normal(v) => Control::Return(v),
                    other => other,
                },
                None => Control::Return(JsVal::Undefined),
            },
            Stmt::Throw(expr) => match self.eval_expr(expr, env, this_val) {
                Control::Normal(v) => Control::Throw(v),
                other => other,
            },
            Stmt::Break => Control::Break,
            Stmt::Continue => Control::Continue,
        }
    }

    fn exec_var_decl(&mut self, decls: &[VarDeclarator], env: EnvId, this_val: JsVal) -> Control {
        for decl in decls {
            let val = match &decl.init {
                Some(expr) => match self.eval_expr(expr, env, this_val) {
                    Control::Normal(v) => v,
                    other => return other,
                },
                None => JsVal::Undefined,
            };
            match self.bind_pattern(&decl.pattern, val, env, this_val) {
                Control::Normal(_) => {}
                other => return other,
            }
        }
        Control::Normal(JsVal::Undefined)
    }

    fn exec_if(
        &mut self,
        test: &Expr,
        consequent: &Stmt,
        alternate: Option<&Stmt>,
        env: EnvId,
        this_val: JsVal,
    ) -> Control {
        let cond = match self.eval_expr(test, env, this_val) {
            Control::Normal(v) => v,
            other => return other,
        };
        if cond.is_truthy() {
            self.exec_stmt(consequent, env, this_val)
        } else if let Some(alt) = alternate {
            self.exec_stmt(alt, env, this_val)
        } else {
            Control::Normal(JsVal::Undefined)
        }
    }

    fn exec_while(&mut self, test: &Expr, body: &Stmt, env: EnvId, this_val: JsVal) -> Control {
        loop {
            if let Err(ctrl) = self.tick() {
                return ctrl;
            }
            let cond = match self.eval_expr(test, env, this_val) {
                Control::Normal(v) => v,
                other => return other,
            };
            if !cond.is_truthy() {
                break;
            }
            match self.exec_stmt(body, env, this_val) {
                Control::Normal(_) | Control::Continue => {}
                Control::Break => break,
                other => return other,
            }
        }
        Control::Normal(JsVal::Undefined)
    }

    fn exec_do_while(&mut self, body: &Stmt, test: &Expr, env: EnvId, this_val: JsVal) -> Control {
        loop {
            if let Err(ctrl) = self.tick() {
                return ctrl;
            }
            match self.exec_stmt(body, env, this_val) {
                Control::Normal(_) | Control::Continue => {}
                Control::Break => break,
                other => return other,
            }
            let cond = match self.eval_expr(test, env, this_val) {
                Control::Normal(v) => v,
                other => return other,
            };
            if !cond.is_truthy() {
                break;
            }
        }
        Control::Normal(JsVal::Undefined)
    }

    fn exec_for(
        &mut self,
        init: Option<&Stmt>,
        test: Option<&Expr>,
        update: Option<&Expr>,
        body: &Stmt,
        env: EnvId,
        this_val: JsVal,
    ) -> Control {
        let loop_env = self.heap.alloc_env(Some(env));
        if let Some(init_stmt) = init {
            match self.exec_stmt(init_stmt, loop_env, this_val) {
                Control::Normal(_) => {}
                other => return other,
            }
        }
        loop {
            if let Err(ctrl) = self.tick() {
                return ctrl;
            }
            if let Some(test_expr) = test {
                let cond = match self.eval_expr(test_expr, loop_env, this_val) {
                    Control::Normal(v) => v,
                    other => return other,
                };
                if !cond.is_truthy() {
                    break;
                }
            }
            let iter_env = self.heap.alloc_env(Some(loop_env));
            let snapshot = self.heap.get_env(loop_env).bindings.clone();
            for (name, val) in snapshot {
                self.heap.define_binding(iter_env, name, val);
            }
            match self.exec_stmt(body, iter_env, this_val) {
                Control::Normal(_) | Control::Continue => {}
                Control::Break => break,
                other => return other,
            }
            let updated = self.heap.get_env(iter_env).bindings.clone();
            for (name, val) in updated {
                let _ = self.heap.assign_binding(loop_env, name, val);
            }
            if let Some(update_expr) = update {
                match self.eval_expr(update_expr, loop_env, this_val) {
                    Control::Normal(_) => {}
                    other => return other,
                }
            }
        }
        Control::Normal(JsVal::Undefined)
    }

    fn exec_for_of(
        &mut self,
        binding: &Pattern,
        iterable: &Expr,
        body: &Stmt,
        env: EnvId,
        this_val: JsVal,
    ) -> Control {
        let iter_val = match self.eval_expr(iterable, env, this_val) {
            Control::Normal(v) => v,
            other => return other,
        };
        if let JsVal::Obj(coll_id) = iter_val
            && matches!(self.heap.get_obj(coll_id), JsObject::Map(_) | JsObject::Set(_))
        {
            return self.exec_for_of_collection(coll_id, binding, body, env, this_val);
        }
        let items = match self.collect_iterable(iter_val) {
            Ok(v) => v,
            Err(ctrl) => return ctrl,
        };
        for item in items {
            if let Err(ctrl) = self.tick() {
                return ctrl;
            }
            let iter_env = self.heap.alloc_env(Some(env));
            match self.bind_pattern(binding, item, iter_env, this_val) {
                Control::Normal(_) => {}
                other => return other,
            }
            match self.exec_stmt(body, iter_env, this_val) {
                Control::Normal(_) | Control::Continue => {}
                Control::Break => break,
                other => return other,
            }
        }
        Control::Normal(JsVal::Undefined)
    }

    fn exec_for_of_collection(
        &mut self,
        coll_id: ObjId,
        binding: &Pattern,
        body: &Stmt,
        env: EnvId,
        this_val: JsVal,
    ) -> Control {
        let cursor_slot = self.active_cursors.len();
        self.active_cursors.push((coll_id, 0));
        let mut result = Control::Normal(JsVal::Undefined);
        loop {
            let cursor = self.active_cursors[cursor_slot].1;
            let next_item = match self.heap.get_obj(coll_id) {
                JsObject::Map(entries) => {
                    if let Some(&(k, v)) = entries.get(cursor) {
                        let pair_id = self.heap.alloc_obj(JsObject::Array(vec![k, v]));
                        Some(JsVal::Obj(pair_id))
                    } else {
                        None
                    }
                }
                JsObject::Set(items) => items.get(cursor).copied(),
                _ => None,
            };
            let Some(item) = next_item else {
                break;
            };
            self.active_cursors[cursor_slot].1 = cursor + 1;
            if let Err(ctrl) = self.tick() {
                result = ctrl;
                break;
            }
            let iter_env = self.heap.alloc_env(Some(env));
            match self.bind_pattern(binding, item, iter_env, this_val) {
                Control::Normal(_) => {}
                other => {
                    result = other;
                    break;
                }
            }
            match self.exec_stmt(body, iter_env, this_val) {
                Control::Normal(_) | Control::Continue => {}
                Control::Break => break,
                other => {
                    result = other;
                    break;
                }
            }
        }
        self.active_cursors.pop();
        result
    }

    fn exec_for_in(
        &mut self,
        binding: &Pattern,
        object: &Expr,
        body: &Stmt,
        env: EnvId,
        this_val: JsVal,
    ) -> Control {
        let obj_val = match self.eval_expr(object, env, this_val) {
            Control::Normal(v) => v,
            other => return other,
        };
        let keys = self.collect_object_keys(obj_val);
        for key in keys {
            if let Err(ctrl) = self.tick() {
                return ctrl;
            }
            let iter_env = self.heap.alloc_env(Some(env));
            match self.bind_pattern(binding, JsVal::Str(key), iter_env, this_val) {
                Control::Normal(_) => {}
                other => return other,
            }
            match self.exec_stmt(body, iter_env, this_val) {
                Control::Normal(_) | Control::Continue => {}
                Control::Break => break,
                other => return other,
            }
        }
        Control::Normal(JsVal::Undefined)
    }

    fn exec_switch(
        &mut self,
        discriminant: &Expr,
        cases: &[SwitchCase],
        env: EnvId,
        this_val: JsVal,
    ) -> Control {
        let disc = match self.eval_expr(discriminant, env, this_val) {
            Control::Normal(v) => v,
            other => return other,
        };
        let mut matched_idx = None;
        let mut default_idx = None;
        for (idx, case) in cases.iter().enumerate() {
            if let Some(test_expr) = &case.test {
                let test_val = match self.eval_expr(test_expr, env, this_val) {
                    Control::Normal(v) => v,
                    other => return other,
                };
                if disc.strict_eq(test_val) {
                    matched_idx = Some(idx);
                    break;
                }
            } else {
                default_idx = Some(idx);
            }
        }
        if let Some(start_idx) = matched_idx.or(default_idx) {
            let switch_env = self.heap.alloc_env(Some(env));
            for case in &cases[start_idx..] {
                for item in &case.consequent {
                    match self.exec_stmt(item, switch_env, this_val) {
                        Control::Normal(_) => {}
                        Control::Break => return Control::Normal(JsVal::Undefined),
                        other => return other,
                    }
                }
            }
        }
        Control::Normal(JsVal::Undefined)
    }

    fn exec_try(
        &mut self,
        block: &[Stmt],
        catch_param: Option<&Pattern>,
        catch_body: Option<&[Stmt]>,
        finally_body: Option<&[Stmt]>,
        env: EnvId,
        this_val: JsVal,
    ) -> Control {
        let try_env = self.heap.alloc_env(Some(env));
        let mut outcome = self.exec_block(block, try_env, this_val);
        if let Control::Throw(err_val) = outcome
            && let Some(c_body) = catch_body
        {
            let catch_env = self.heap.alloc_env(Some(env));
            if let Some(param) = catch_param {
                match self.bind_pattern(param, err_val, catch_env, this_val) {
                    Control::Normal(_) => {}
                    other => return other,
                }
            }
            outcome = self.exec_block(c_body, catch_env, this_val);
        }
        if let Some(f_body) = finally_body {
            let finally_env = self.heap.alloc_env(Some(env));
            match self.exec_block(f_body, finally_env, this_val) {
                Control::Normal(_) => outcome,
                override_ctrl => override_ctrl,
            }
        } else {
            outcome
        }
    }

    fn exec_class_decl(&mut self, class_def: &ClassDef, env: EnvId, this_val: JsVal) -> Control {
        let (super_ctor, super_proto) =
            match self.resolve_super_class(class_def.super_expr.as_ref(), env, this_val) {
                Ok(pair) => pair,
                Err(ctrl) => return ctrl,
            };
        let class_env = self.build_class_env(super_ctor, class_def.field_init_fn, env);
        let proto_props = self.alloc_method_props(&class_def.methods, class_env);
        let proto_accessors =
            self.alloc_accessors(&class_def.getters, &class_def.setters, class_env);
        let proto_id = self.heap.alloc_obj(JsObject::Plain {
            proto: super_proto,
            props: proto_props,
            accessors: proto_accessors,
        });

        let mut ctor_props = vec![(intern("prototype"), JsVal::Obj(proto_id))];
        for &(field_name, ref init_expr) in &class_def.static_fields {
            let val = match init_expr {
                Some(expr) => match self.eval_expr(expr, class_env, this_val) {
                    Control::Normal(v) => v,
                    other => return other,
                },
                None => JsVal::Undefined,
            };
            ctor_props.push((field_name, val));
        }
        ctor_props.extend(self.alloc_method_props(&class_def.static_methods, class_env));
        let ctor_accessors =
            self.alloc_accessors(&class_def.static_getters, &class_def.static_setters, class_env);

        let ctor_fn = class_def.ctor.unwrap_or(FN_DEFAULT_CTOR);
        let ctor_id = self.heap.alloc_obj(JsObject::Closure {
            fn_id: ctor_fn,
            env: class_env,
            bound_this: None,
            bound_args: Vec::new(),
            props: ctor_props,
            accessors: ctor_accessors,
        });
        self.heap.define_binding(env, class_def.name, JsVal::Obj(ctor_id));
        Control::Normal(JsVal::Undefined)
    }

    fn resolve_super_class(
        &mut self,
        super_expr: Option<&Expr>,
        env: EnvId,
        this_val: JsVal,
    ) -> Result<(Option<ObjId>, Option<ObjId>), Control> {
        let Some(expr) = super_expr else {
            return Ok((None, None));
        };
        let super_val = match self.eval_expr(expr, env, this_val) {
            Control::Normal(v) => v,
            other => return Err(other),
        };
        match super_val {
            JsVal::Obj(super_id) => {
                let proto = match self.heap.get_prop(super_id, intern("prototype")) {
                    JsVal::Obj(proto_id) => Some(proto_id),
                    _ => None,
                };
                Ok((Some(super_id), proto))
            }
            _ => Ok((None, None)),
        }
    }

    fn build_class_env(
        &mut self,
        super_ctor: Option<ObjId>,
        field_init_fn: Option<FnId>,
        env: EnvId,
    ) -> EnvId {
        let Some(super_id) = super_ctor else {
            return env;
        };
        let child_env = self.heap.alloc_env(Some(env));
        self.heap.define_binding(child_env, intern("__super"), JsVal::Obj(super_id));
        let init_val = match field_init_fn {
            Some(init_fn_id) => JsVal::Obj(self.alloc_closure(init_fn_id, child_env)),
            None => JsVal::Undefined,
        };
        self.heap.define_binding(child_env, intern("__init_fields"), init_val);
        child_env
    }

    fn alloc_method_props(
        &mut self,
        methods: &[(Symbol, FnId)],
        env: EnvId,
    ) -> Vec<(Symbol, JsVal)> {
        let mut props = Vec::with_capacity(methods.len());
        for &(method_name, fn_id) in methods {
            let method_obj = self.alloc_closure(fn_id, env);
            props.push((method_name, JsVal::Obj(method_obj)));
        }
        props
    }

    fn alloc_accessors(
        &mut self,
        getters: &[(Symbol, FnId)],
        setters: &[(Symbol, FnId)],
        env: EnvId,
    ) -> Vec<(Symbol, Accessor)> {
        let mut accessors: Vec<(Symbol, Accessor)> = Vec::new();
        for &(acc_name, fn_id) in getters {
            let fn_obj = self.alloc_closure(fn_id, env);
            upsert_accessor(&mut accessors, acc_name, Some(JsVal::Obj(fn_obj)), None);
        }
        for &(acc_name, fn_id) in setters {
            let fn_obj = self.alloc_closure(fn_id, env);
            upsert_accessor(&mut accessors, acc_name, None, Some(JsVal::Obj(fn_obj)));
        }
        accessors
    }

    pub(crate) fn alloc_closure(&mut self, fn_id: FnId, env: EnvId) -> ObjId {
        self.heap.alloc_obj(JsObject::Closure {
            fn_id,
            env,
            bound_this: None,
            bound_args: Vec::new(),
            props: Vec::new(),
            accessors: Vec::new(),
        })
    }

    pub(crate) fn bind_pattern(
        &mut self,
        pattern: &Pattern,
        val: JsVal,
        env: EnvId,
        this_val: JsVal,
    ) -> Control {
        match pattern {
            Pattern::Ident(name) => {
                self.heap.define_binding(env, *name, val);
                Control::Normal(JsVal::Undefined)
            }
            Pattern::Assign { left, default } => {
                let effective = if matches!(val, JsVal::Undefined) {
                    match self.eval_expr(default, env, this_val) {
                        Control::Normal(v) => v,
                        other => return other,
                    }
                } else {
                    val
                };
                self.bind_pattern(left, effective, env, this_val)
            }
            Pattern::Array { elements, rest } => {
                let items = match self.collect_iterable(val) {
                    Ok(v) => v,
                    Err(ctrl) => return ctrl,
                };
                for (idx, elem_pat) in elements.iter().enumerate() {
                    if let Some(pat) = elem_pat {
                        let item = items.get(idx).copied().unwrap_or(JsVal::Undefined);
                        match self.bind_pattern(pat, item, env, this_val) {
                            Control::Normal(_) => {}
                            other => return other,
                        }
                    }
                }
                if let Some(rest_pat) = rest {
                    let tail = items.get(elements.len()..).unwrap_or(&[]).to_vec();
                    let arr_id = self.heap.alloc_obj(JsObject::Array(tail));
                    return self.bind_pattern(rest_pat, JsVal::Obj(arr_id), env, this_val);
                }
                Control::Normal(JsVal::Undefined)
            }
            Pattern::Object { props, rest } => {
                if let Err(ctrl) = self.require_object_coercible(val, "destructure property") {
                    return ctrl;
                }
                let mut consumed = Vec::with_capacity(props.len());
                for (key, pat, default) in props {
                    consumed.push(*key);
                    let mut prop_val = match self.read_property(val, *key) {
                        Ok(v) => v,
                        Err(ctrl) => return ctrl,
                    };
                    if matches!(prop_val, JsVal::Undefined)
                        && let Some(def_expr) = default
                    {
                        prop_val = match self.eval_expr(def_expr, env, this_val) {
                            Control::Normal(v) => v,
                            other => return other,
                        };
                    }
                    match self.bind_pattern(pat, prop_val, env, this_val) {
                        Control::Normal(_) => {}
                        other => return other,
                    }
                }
                if let Some(rest_name) = rest {
                    let mut rest_props = Vec::new();
                    if let JsVal::Obj(id) = val
                        && let JsObject::Plain { props: obj_props, .. } =
                            self.heap.get_obj(id).clone()
                    {
                        for (k, v) in obj_props {
                            if !consumed.contains(&k) {
                                rest_props.push((k, v));
                            }
                        }
                    }
                    let rest_obj = self.heap.alloc_obj(JsObject::Plain {
                        proto: None,
                        props: rest_props,
                        accessors: Vec::new(),
                    });
                    self.heap.define_binding(env, *rest_name, JsVal::Obj(rest_obj));
                }
                Control::Normal(JsVal::Undefined)
            }
        }
    }
}
