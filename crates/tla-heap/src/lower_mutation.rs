use std::collections::{BTreeMap, HashMap, HashSet};

use tla_core::Symbol;

use crate::ir::{
    AssignTarget, CallArg, ClassDef, Expr, FnDef, MemberKey, ObjectProp, Pattern, Stmt,
    UninitStateVar,
};
use crate::lower::Lowerer;
use crate::value::FnId;

struct MutationCtx<'a> {
    all_fns: &'a [FnDef],
    top_level_fns: BTreeMap<Symbol, FnId>,
    top_level_bindings: HashSet<Symbol>,
    top_level_classes: HashMap<Symbol, &'a ClassDef>,
    user_methods: HashMap<Symbol, Vec<FnId>>,
    user_method_non_fn: HashSet<Symbol>,
}

impl Lowerer {
    pub(crate) fn compute_export_mutation_flags(
        &self,
        top_level: &[Stmt],
        uninit_vars: &[UninitStateVar],
    ) -> HashMap<Symbol, bool> {
        let mut top_level_fns = BTreeMap::new();
        let mut top_level_bindings = HashSet::new();
        let mut top_level_classes = HashMap::new();
        let mut user_methods: HashMap<Symbol, Vec<FnId>> = HashMap::new();
        let mut user_method_non_fn: HashSet<Symbol> = HashSet::new();

        for var in uninit_vars {
            top_level_bindings.insert(var.name);
        }
        for stmt in top_level {
            match stmt {
                Stmt::FnDecl { name, fn_id } => {
                    top_level_fns.insert(*name, *fn_id);
                    top_level_bindings.insert(*name);
                }
                Stmt::VarDecl { decls, .. } => {
                    for decl in decls {
                        collect_pattern_bindings(&decl.pattern, &mut top_level_bindings);
                        if let (Pattern::Ident(name), Some(Expr::Function(fn_id))) =
                            (&decl.pattern, &decl.init)
                        {
                            top_level_fns.insert(*name, *fn_id);
                        }
                    }
                }
                Stmt::ClassDecl(class_def) => {
                    top_level_bindings.insert(class_def.name);
                    top_level_classes.insert(class_def.name, class_def);
                }
                _ => {}
            }
            collect_stmt_user_methods(stmt, &mut user_methods, &mut user_method_non_fn);
        }
        for fn_def in &self.functions {
            for param in &fn_def.params {
                if let Some(default_expr) = &param.default {
                    collect_expr_user_methods(
                        default_expr,
                        &mut user_methods,
                        &mut user_method_non_fn,
                    );
                }
                collect_pattern_user_methods(
                    &param.pattern,
                    &mut user_methods,
                    &mut user_method_non_fn,
                );
            }
            for stmt in &fn_def.body {
                collect_stmt_user_methods(stmt, &mut user_methods, &mut user_method_non_fn);
            }
        }

        let ctx = MutationCtx {
            all_fns: &self.functions,
            top_level_fns,
            top_level_bindings,
            top_level_classes,
            user_methods,
            user_method_non_fn,
        };
        let mut out = HashMap::new();
        for (&name, &fn_id) in &ctx.top_level_fns {
            let mut visited = HashSet::new();
            out.insert(name, fn_may_mutate(fn_id, &ctx, &mut visited));
        }
        out
    }
}

pub(crate) fn collect_pattern_bindings(pat: &Pattern, out: &mut impl Extend<Symbol>) {
    match pat {
        Pattern::Ident(sym) => {
            out.extend([*sym]);
        }
        Pattern::Assign { left, .. } => collect_pattern_bindings(left, out),
        Pattern::Array { elements, rest } => {
            for elem in elements.iter().flatten() {
                collect_pattern_bindings(elem, out);
            }
            if let Some(rest_pat) = rest {
                collect_pattern_bindings(rest_pat, out);
            }
        }
        Pattern::Object { props, rest } => {
            for (_, sub_pat, _) in props {
                collect_pattern_bindings(sub_pat, out);
            }
            if let Some(rest_sym) = rest {
                out.extend([*rest_sym]);
            }
        }
    }
}

fn collect_pattern_user_methods(
    pat: &Pattern,
    user_methods: &mut HashMap<Symbol, Vec<FnId>>,
    user_method_non_fn: &mut HashSet<Symbol>,
) {
    match pat {
        Pattern::Ident(_) => {}
        Pattern::Assign { left, default } => {
            collect_pattern_user_methods(left, user_methods, user_method_non_fn);
            collect_expr_user_methods(default, user_methods, user_method_non_fn);
        }
        Pattern::Array { elements, rest } => {
            for elem in elements.iter().flatten() {
                collect_pattern_user_methods(elem, user_methods, user_method_non_fn);
            }
            if let Some(rest_pat) = rest {
                collect_pattern_user_methods(rest_pat, user_methods, user_method_non_fn);
            }
        }
        Pattern::Object { props, .. } => {
            for (_, sub_pat, default_expr) in props {
                collect_pattern_user_methods(sub_pat, user_methods, user_method_non_fn);
                if let Some(expr) = default_expr {
                    collect_expr_user_methods(expr, user_methods, user_method_non_fn);
                }
            }
        }
    }
}

fn collect_class_user_methods(
    class_def: &ClassDef,
    user_methods: &mut HashMap<Symbol, Vec<FnId>>,
    user_method_non_fn: &mut HashSet<Symbol>,
) {
    for &(name, fn_id) in class_def
        .methods
        .iter()
        .chain(&class_def.getters)
        .chain(&class_def.setters)
        .chain(&class_def.static_methods)
        .chain(&class_def.static_getters)
        .chain(&class_def.static_setters)
    {
        user_methods.entry(name).or_default().push(fn_id);
    }
    for (name, init) in class_def.instance_fields.iter().chain(&class_def.static_fields) {
        if let Some(expr) = init {
            if let Expr::Function(fn_id) = expr {
                user_methods.entry(*name).or_default().push(*fn_id);
            } else {
                user_method_non_fn.insert(*name);
            }
            collect_expr_user_methods(expr, user_methods, user_method_non_fn);
        }
    }
    if let Some(super_expr) = &class_def.super_expr {
        collect_expr_user_methods(super_expr, user_methods, user_method_non_fn);
    }
}

fn collect_stmt_user_methods(
    stmt: &Stmt,
    user_methods: &mut HashMap<Symbol, Vec<FnId>>,
    user_method_non_fn: &mut HashSet<Symbol>,
) {
    match stmt {
        Stmt::Empty | Stmt::Break | Stmt::Continue | Stmt::FnDecl { .. } => {}
        Stmt::ClassDecl(class_def) => {
            collect_class_user_methods(class_def, user_methods, user_method_non_fn);
        }
        Stmt::Expr(expr) | Stmt::Throw(expr) => {
            collect_expr_user_methods(expr, user_methods, user_method_non_fn);
        }
        Stmt::Return(expr) => {
            if let Some(inner) = expr {
                collect_expr_user_methods(inner, user_methods, user_method_non_fn);
            }
        }
        Stmt::Block(stmts) => {
            for s in stmts {
                collect_stmt_user_methods(s, user_methods, user_method_non_fn);
            }
        }
        Stmt::VarDecl { decls, .. } => {
            for decl in decls {
                collect_pattern_user_methods(&decl.pattern, user_methods, user_method_non_fn);
                if let Some(init) = &decl.init {
                    collect_expr_user_methods(init, user_methods, user_method_non_fn);
                }
            }
        }
        Stmt::If { test, consequent, alternate } => {
            collect_expr_user_methods(test, user_methods, user_method_non_fn);
            collect_stmt_user_methods(consequent, user_methods, user_method_non_fn);
            if let Some(alt) = alternate {
                collect_stmt_user_methods(alt, user_methods, user_method_non_fn);
            }
        }
        Stmt::While { test, body } | Stmt::DoWhile { body, test } => {
            collect_expr_user_methods(test, user_methods, user_method_non_fn);
            collect_stmt_user_methods(body, user_methods, user_method_non_fn);
        }
        Stmt::For { init, test, update, body } => {
            if let Some(s) = init {
                collect_stmt_user_methods(s, user_methods, user_method_non_fn);
            }
            if let Some(e) = test {
                collect_expr_user_methods(e, user_methods, user_method_non_fn);
            }
            if let Some(e) = update {
                collect_expr_user_methods(e, user_methods, user_method_non_fn);
            }
            collect_stmt_user_methods(body, user_methods, user_method_non_fn);
        }
        Stmt::ForOf { binding, iterable: target, body }
        | Stmt::ForIn { binding, object: target, body } => {
            collect_pattern_user_methods(binding, user_methods, user_method_non_fn);
            collect_expr_user_methods(target, user_methods, user_method_non_fn);
            collect_stmt_user_methods(body, user_methods, user_method_non_fn);
        }
        Stmt::Switch { discriminant, cases } => {
            collect_expr_user_methods(discriminant, user_methods, user_method_non_fn);
            for c in cases {
                if let Some(t) = &c.test {
                    collect_expr_user_methods(t, user_methods, user_method_non_fn);
                }
                for s in &c.consequent {
                    collect_stmt_user_methods(s, user_methods, user_method_non_fn);
                }
            }
        }
        Stmt::Try { block, catch_param, catch_body, finally_body } => {
            for s in block {
                collect_stmt_user_methods(s, user_methods, user_method_non_fn);
            }
            if let Some(pat) = catch_param {
                collect_pattern_user_methods(pat, user_methods, user_method_non_fn);
            }
            for body in [catch_body, finally_body].into_iter().flatten() {
                for s in body {
                    collect_stmt_user_methods(s, user_methods, user_method_non_fn);
                }
            }
        }
    }
}

fn collect_object_props_user_methods(
    props: &[ObjectProp],
    user_methods: &mut HashMap<Symbol, Vec<FnId>>,
    user_method_non_fn: &mut HashSet<Symbol>,
) {
    for prop in props {
        match prop {
            ObjectProp::KeyValue { key, value } => {
                if let MemberKey::Static(sym) = key {
                    if let Expr::Function(fn_id) = value {
                        user_methods.entry(*sym).or_default().push(*fn_id);
                    } else {
                        user_method_non_fn.insert(*sym);
                    }
                } else if let MemberKey::Computed(k) = key {
                    collect_expr_user_methods(k, user_methods, user_method_non_fn);
                }
                collect_expr_user_methods(value, user_methods, user_method_non_fn);
            }
            ObjectProp::Getter { key, fn_id } | ObjectProp::Setter { key, fn_id } => {
                if let MemberKey::Static(sym) = key {
                    user_methods.entry(*sym).or_default().push(*fn_id);
                } else if let MemberKey::Computed(k) = key {
                    collect_expr_user_methods(k, user_methods, user_method_non_fn);
                }
            }
            ObjectProp::Spread(e) => {
                collect_expr_user_methods(e, user_methods, user_method_non_fn);
            }
        }
    }
}

fn collect_expr_user_methods(
    expr: &Expr,
    user_methods: &mut HashMap<Symbol, Vec<FnId>>,
    user_method_non_fn: &mut HashSet<Symbol>,
) {
    match expr {
        Expr::Undefined
        | Expr::Null
        | Expr::Bool(_)
        | Expr::Num(_)
        | Expr::Str(_)
        | Expr::This
        | Expr::Super
        | Expr::Ident(_)
        | Expr::Function(_) => {}
        Expr::Unary { arg, .. } | Expr::Await(arg) | Expr::Chain(arg) => {
            collect_expr_user_methods(arg, user_methods, user_method_non_fn);
        }
        Expr::Delete { object, property, .. } | Expr::Member { object, property, .. } => {
            collect_expr_user_methods(object, user_methods, user_method_non_fn);
            if let MemberKey::Computed(inner) = property {
                collect_expr_user_methods(inner, user_methods, user_method_non_fn);
            }
        }
        Expr::Update { target, .. } => {
            if let AssignTarget::Member { object, property } = target {
                collect_expr_user_methods(object, user_methods, user_method_non_fn);
                if let MemberKey::Computed(inner) = property {
                    collect_expr_user_methods(inner, user_methods, user_method_non_fn);
                }
            }
        }
        Expr::Assign { target, value, .. } => {
            if let AssignTarget::Member { object, property } = target {
                if let MemberKey::Static(key) = property {
                    if let Expr::Function(fn_id) = value.as_ref() {
                        user_methods.entry(*key).or_default().push(*fn_id);
                    } else {
                        user_method_non_fn.insert(*key);
                    }
                }
                collect_expr_user_methods(object, user_methods, user_method_non_fn);
                if let MemberKey::Computed(inner) = property {
                    collect_expr_user_methods(inner, user_methods, user_method_non_fn);
                }
            }
            collect_expr_user_methods(value, user_methods, user_method_non_fn);
        }
        Expr::Binary { left, right, .. } | Expr::Logical { left, right, .. } => {
            collect_expr_user_methods(left, user_methods, user_method_non_fn);
            collect_expr_user_methods(right, user_methods, user_method_non_fn);
        }
        Expr::Conditional { test, consequent, alternate } => {
            collect_expr_user_methods(test, user_methods, user_method_non_fn);
            collect_expr_user_methods(consequent, user_methods, user_method_non_fn);
            collect_expr_user_methods(alternate, user_methods, user_method_non_fn);
        }
        Expr::Array(items) => {
            for item in items {
                match item {
                    CallArg::Expr(e) | CallArg::Spread(e) => {
                        collect_expr_user_methods(e, user_methods, user_method_non_fn);
                    }
                }
            }
        }
        Expr::Object(props) => {
            collect_object_props_user_methods(props, user_methods, user_method_non_fn);
        }
        Expr::Template { exprs, .. } | Expr::Sequence(exprs) => {
            for e in exprs {
                collect_expr_user_methods(e, user_methods, user_method_non_fn);
            }
        }
        Expr::Call { callee, args, .. } | Expr::New { callee, args } => {
            collect_expr_user_methods(callee, user_methods, user_method_non_fn);
            for arg in args {
                match arg {
                    CallArg::Expr(e) | CallArg::Spread(e) => {
                        collect_expr_user_methods(e, user_methods, user_method_non_fn);
                    }
                }
            }
        }
    }
}

/// Conservative syntactic check for whether a zero-arg exported function mutates state.
/// Used for implicit invariant detection when `explicit_invariants` is false.
fn fn_may_mutate(fn_id: FnId, ctx: &MutationCtx<'_>, visited: &mut HashSet<FnId>) -> bool {
    if !visited.insert(fn_id) {
        return false;
    }
    let fn_def = &ctx.all_fns[fn_id.index()];
    let mut locals = HashSet::new();
    if let Some(name) = fn_def.name {
        locals.insert(name);
    }
    for param in &fn_def.params {
        if let Some(default_expr) = &param.default
            && expr_may_mutate(default_expr, ctx, &locals, visited)
        {
            return true;
        }
        if pattern_may_mutate(&param.pattern, ctx, &locals, visited) {
            return true;
        }
        collect_pattern_bindings(&param.pattern, &mut locals);
    }
    stmts_may_mutate(&fn_def.body, ctx, &locals, visited)
}

fn pattern_may_mutate(
    pat: &Pattern,
    ctx: &MutationCtx<'_>,
    locals: &HashSet<Symbol>,
    visited: &mut HashSet<FnId>,
) -> bool {
    match pat {
        Pattern::Ident(_) => false,
        Pattern::Assign { left, default } => {
            expr_may_mutate(default, ctx, locals, visited)
                || pattern_may_mutate(left, ctx, locals, visited)
        }
        Pattern::Array { elements, rest } => {
            elements.iter().flatten().any(|elem| pattern_may_mutate(elem, ctx, locals, visited))
                || rest.as_ref().is_some_and(|r| pattern_may_mutate(r, ctx, locals, visited))
        }
        Pattern::Object { props, .. } => props.iter().any(|(_, sub_pat, default_expr)| {
            default_expr.as_ref().is_some_and(|expr| expr_may_mutate(expr, ctx, locals, visited))
                || pattern_may_mutate(sub_pat, ctx, locals, visited)
        }),
    }
}

fn stmts_may_mutate(
    stmts: &[Stmt],
    ctx: &MutationCtx<'_>,
    outer_locals: &HashSet<Symbol>,
    visited: &mut HashSet<FnId>,
) -> bool {
    let mut locals = outer_locals.clone();
    for stmt in stmts {
        if let Stmt::FnDecl { name, .. } = stmt {
            locals.insert(*name);
        }
    }
    for stmt in stmts {
        if stmt_may_mutate(stmt, ctx, &mut locals, visited) {
            return true;
        }
    }
    false
}

fn for_iter_may_mutate(
    binding: &Pattern,
    target: &Expr,
    body: &Stmt,
    ctx: &MutationCtx<'_>,
    locals: &HashSet<Symbol>,
    visited: &mut HashSet<FnId>,
) -> bool {
    if expr_may_mutate(target, ctx, locals, visited) {
        return true;
    }
    let mut loop_locals = locals.clone();
    if pattern_may_mutate(binding, ctx, &loop_locals, visited) {
        return true;
    }
    collect_pattern_bindings(binding, &mut loop_locals);
    stmts_may_mutate(std::slice::from_ref(body), ctx, &loop_locals, visited)
}

fn stmt_may_mutate(
    stmt: &Stmt,
    ctx: &MutationCtx<'_>,
    locals: &mut HashSet<Symbol>,
    visited: &mut HashSet<FnId>,
) -> bool {
    match stmt {
        Stmt::Empty | Stmt::Break | Stmt::Continue | Stmt::FnDecl { .. } => false,
        Stmt::ClassDecl(class_def) => {
            locals.insert(class_def.name);
            class_def.super_expr.as_ref().is_some_and(|e| expr_may_mutate(e, ctx, locals, visited))
                || class_def.static_fields.iter().any(|(_, init)| {
                    init.as_ref().is_some_and(|e| expr_may_mutate(e, ctx, locals, visited))
                })
        }
        Stmt::Expr(expr) | Stmt::Throw(expr) => expr_may_mutate(expr, ctx, locals, visited),
        Stmt::Return(expr) => {
            expr.as_ref().is_some_and(|inner| expr_may_mutate(inner, ctx, locals, visited))
        }
        Stmt::Block(stmts) => stmts_may_mutate(stmts, ctx, locals, visited),
        Stmt::VarDecl { decls, .. } => {
            for decl in decls {
                if decl
                    .init
                    .as_ref()
                    .is_some_and(|expr| expr_may_mutate(expr, ctx, locals, visited))
                    || pattern_may_mutate(&decl.pattern, ctx, locals, visited)
                {
                    return true;
                }
                collect_pattern_bindings(&decl.pattern, locals);
            }
            false
        }
        Stmt::If { test, consequent, alternate } => {
            expr_may_mutate(test, ctx, locals, visited)
                || stmts_may_mutate(std::slice::from_ref(consequent.as_ref()), ctx, locals, visited)
                || alternate.as_ref().is_some_and(|alt| {
                    stmts_may_mutate(std::slice::from_ref(alt.as_ref()), ctx, locals, visited)
                })
        }
        Stmt::While { test, body } | Stmt::DoWhile { body, test } => {
            expr_may_mutate(test, ctx, locals, visited)
                || stmts_may_mutate(std::slice::from_ref(body.as_ref()), ctx, locals, visited)
        }
        Stmt::For { init, test, update, body } => {
            let mut loop_locals = locals.clone();
            init.as_ref().is_some_and(|s| stmt_may_mutate(s, ctx, &mut loop_locals, visited))
                || test.as_ref().is_some_and(|e| expr_may_mutate(e, ctx, &loop_locals, visited))
                || update.as_ref().is_some_and(|e| expr_may_mutate(e, ctx, &loop_locals, visited))
                || stmts_may_mutate(std::slice::from_ref(body.as_ref()), ctx, &loop_locals, visited)
        }
        Stmt::ForOf { binding, iterable: target, body }
        | Stmt::ForIn { binding, object: target, body } => {
            for_iter_may_mutate(binding, target, body, ctx, locals, visited)
        }
        Stmt::Switch { discriminant, cases } => {
            if expr_may_mutate(discriminant, ctx, locals, visited) {
                return true;
            }
            let mut switch_locals = locals.clone();
            for c in cases {
                if c.test.as_ref().is_some_and(|t| expr_may_mutate(t, ctx, &switch_locals, visited))
                {
                    return true;
                }
                for s in &c.consequent {
                    if stmt_may_mutate(s, ctx, &mut switch_locals, visited) {
                        return true;
                    }
                }
            }
            false
        }
        Stmt::Try { block, catch_param, catch_body, finally_body } => {
            if stmts_may_mutate(block, ctx, locals, visited) {
                return true;
            }
            if let Some(body) = catch_body {
                let mut catch_locals = locals.clone();
                if let Some(pat) = catch_param {
                    if pattern_may_mutate(pat, ctx, &catch_locals, visited) {
                        return true;
                    }
                    collect_pattern_bindings(pat, &mut catch_locals);
                }
                if stmts_may_mutate(body, ctx, &catch_locals, visited) {
                    return true;
                }
            }
            finally_body.as_ref().is_some_and(|b| stmts_may_mutate(b, ctx, locals, visited))
        }
    }
}

fn is_pure_global_fn(sym: Symbol) -> bool {
    sym.with_str(|name| {
        matches!(
            name,
            "Number"
                | "String"
                | "Boolean"
                | "parseInt"
                | "parseFloat"
                | "isNaN"
                | "isFinite"
                | "Array"
        )
    })
}

fn is_pure_builtin_ctor(sym: Symbol) -> bool {
    sym.with_str(|name| {
        matches!(
            name,
            "Set"
                | "Map"
                | "WeakMap"
                | "WeakSet"
                | "Error"
                | "TypeError"
                | "RangeError"
                | "ReferenceError"
                | "URL"
                | "Array"
        )
    })
}

fn is_pure_namespace_method(ns: Symbol, method: Symbol) -> bool {
    ns.with_str(|ns_name| {
        method.with_str(|method_name| match ns_name {
            "Math" => method_name != "random",
            "Number" => true,
            "Object" => matches!(
                method_name,
                "keys" | "values" | "entries" | "is" | "fromEntries" | "hasOwn"
            ),
            "Array" => matches!(method_name, "isArray" | "from" | "of"),
            "String" => matches!(method_name, "fromCharCode" | "fromCodePoint"),
            "JSON" => matches!(method_name, "stringify" | "parse"),
            "Date" | "performance" => method_name == "now",
            _ => false,
        })
    })
}

fn is_pure_readonly_method(method: Symbol) -> bool {
    method.with_str(|name| {
        matches!(
            name,
            "get"
                | "has"
                | "includes"
                | "slice"
                | "indexOf"
                | "lastIndexOf"
                | "startsWith"
                | "endsWith"
                | "trim"
                | "trimStart"
                | "trimEnd"
                | "toLowerCase"
                | "toUpperCase"
                | "substring"
                | "substr"
                | "split"
                | "replace"
                | "replaceAll"
                | "charAt"
                | "charCodeAt"
                | "codePointAt"
                | "repeat"
                | "padStart"
                | "padEnd"
                | "at"
                | "concat"
                | "join"
                | "flat"
                | "toReversed"
                | "toSorted"
                | "toSpliced"
                | "with"
                | "keys"
                | "values"
                | "entries"
                | "union"
                | "intersection"
                | "difference"
                | "symmetricDifference"
                | "isSubsetOf"
                | "isSupersetOf"
                | "isDisjointFrom"
                | "toString"
                | "toFixed"
                | "valueOf"
                | "hasOwnProperty"
        )
    })
}

fn is_pure_higher_order_method(method: Symbol) -> bool {
    method.with_str(|name| {
        matches!(
            name,
            "every"
                | "some"
                | "filter"
                | "map"
                | "reduce"
                | "reduceRight"
                | "find"
                | "findIndex"
                | "findLast"
                | "findLastIndex"
                | "flatMap"
        )
    })
}

fn class_may_mutate(
    class_def: &ClassDef,
    ctx: &MutationCtx<'_>,
    visited: &mut HashSet<FnId>,
    visited_classes: &mut HashSet<Symbol>,
) -> bool {
    if !visited_classes.insert(class_def.name) {
        return false;
    }
    if let Some(ctor_id) = class_def.ctor
        && fn_may_mutate(ctor_id, ctx, visited)
    {
        return true;
    }
    if let Some(init_id) = class_def.field_init_fn
        && fn_may_mutate(init_id, ctx, visited)
    {
        return true;
    }
    let empty_locals = HashSet::new();
    for (_, init) in &class_def.instance_fields {
        if let Some(expr) = init
            && expr_may_mutate(expr, ctx, &empty_locals, visited)
        {
            return true;
        }
    }
    if let Some(super_expr) = &class_def.super_expr {
        match super_expr {
            Expr::Ident(super_name) => match ctx.top_level_classes.get(super_name) {
                Some(super_class) => {
                    if class_may_mutate(super_class, ctx, visited, visited_classes) {
                        return true;
                    }
                }
                None => return true,
            },
            _ => return true,
        }
    }
    false
}

fn args_may_mutate(
    args: &[CallArg],
    callback_idx: Option<usize>,
    ctx: &MutationCtx<'_>,
    locals: &HashSet<Symbol>,
    visited: &mut HashSet<FnId>,
) -> bool {
    args.iter().enumerate().any(|(idx, arg)| {
        if callback_idx == Some(idx) {
            match arg {
                CallArg::Expr(Expr::Function(fn_id)) => fn_may_mutate(*fn_id, ctx, visited),
                CallArg::Expr(Expr::Ident(sym)) => {
                    if locals.contains(sym) {
                        return true;
                    }
                    ctx.top_level_fns
                        .get(sym)
                        .is_none_or(|&fn_id| fn_may_mutate(fn_id, ctx, visited))
                }
                _ => true,
            }
        } else {
            match arg {
                CallArg::Expr(e) | CallArg::Spread(e) => match e {
                    Expr::Function(fn_id) => fn_may_mutate(*fn_id, ctx, visited),
                    other => expr_may_mutate(other, ctx, locals, visited),
                },
            }
        }
    })
}

fn call_may_mutate(
    callee: &Expr,
    args: &[CallArg],
    ctx: &MutationCtx<'_>,
    locals: &HashSet<Symbol>,
    visited: &mut HashSet<FnId>,
) -> bool {
    if expr_may_mutate(callee, ctx, locals, visited) {
        return true;
    }
    match callee {
        Expr::Ident(sym) => {
            if locals.contains(sym) {
                return true;
            }
            if sym.with_str(|name| matches!(name, "advanceClock" | "queueMicrotask")) {
                return true;
            }
            if let Some(&fn_id) = ctx.top_level_fns.get(sym) {
                return fn_may_mutate(fn_id, ctx, visited)
                    || args_may_mutate(args, None, ctx, locals, visited);
            }
            if ctx.top_level_bindings.contains(sym) {
                return true;
            }
            if is_pure_global_fn(*sym) {
                return args_may_mutate(args, None, ctx, locals, visited);
            }
            true
        }
        Expr::Member { object, property: MemberKey::Static(method), .. } => {
            if let Expr::Ident(ns) = object.as_ref()
                && !locals.contains(ns)
                && !ctx.top_level_bindings.contains(ns)
                && is_pure_namespace_method(*ns, *method)
            {
                let callback_idx =
                    if ns.with_str(|n| n == "Array") && method.with_str(|m| m == "from") {
                        Some(1)
                    } else {
                        None
                    };
                return args_may_mutate(args, callback_idx, ctx, locals, visited);
            }
            if ctx.user_method_non_fn.contains(method) {
                return true;
            }
            if let Some(user_fn_ids) = ctx.user_methods.get(method) {
                if user_fn_ids.iter().any(|&fn_id| fn_may_mutate(fn_id, ctx, visited)) {
                    return true;
                }
                let callback_idx =
                    if is_pure_higher_order_method(*method) { Some(0) } else { None };
                return args_may_mutate(args, callback_idx, ctx, locals, visited);
            }
            if is_pure_readonly_method(*method) {
                return args_may_mutate(args, None, ctx, locals, visited);
            }
            if is_pure_higher_order_method(*method) {
                return args_may_mutate(args, Some(0), ctx, locals, visited);
            }
            true
        }
        Expr::Function(fn_id) => {
            fn_may_mutate(*fn_id, ctx, visited) || args_may_mutate(args, None, ctx, locals, visited)
        }
        _ => true,
    }
}

fn expr_may_mutate(
    expr: &Expr,
    ctx: &MutationCtx<'_>,
    locals: &HashSet<Symbol>,
    visited: &mut HashSet<FnId>,
) -> bool {
    match expr {
        Expr::Assign { .. } | Expr::Update { .. } | Expr::Delete { .. } => true,
        Expr::Undefined
        | Expr::Null
        | Expr::Bool(_)
        | Expr::Num(_)
        | Expr::Str(_)
        | Expr::This
        | Expr::Super
        | Expr::Ident(_)
        | Expr::Function(_) => false,
        Expr::Unary { arg, .. } | Expr::Await(arg) | Expr::Chain(arg) => {
            expr_may_mutate(arg, ctx, locals, visited)
        }
        Expr::Binary { left, right, .. } | Expr::Logical { left, right, .. } => {
            expr_may_mutate(left, ctx, locals, visited)
                || expr_may_mutate(right, ctx, locals, visited)
        }
        Expr::Conditional { test, consequent, alternate } => {
            expr_may_mutate(test, ctx, locals, visited)
                || expr_may_mutate(consequent, ctx, locals, visited)
                || expr_may_mutate(alternate, ctx, locals, visited)
        }
        Expr::Member { object, property, .. } => {
            expr_may_mutate(object, ctx, locals, visited)
                || matches!(
                    property,
                    MemberKey::Computed(inner) if expr_may_mutate(inner, ctx, locals, visited)
                )
        }
        Expr::Array(items) => items.iter().any(|item| match item {
            CallArg::Expr(e) | CallArg::Spread(e) => expr_may_mutate(e, ctx, locals, visited),
        }),
        Expr::Object(props) => props.iter().any(|prop| match prop {
            ObjectProp::KeyValue { key, value } => {
                matches!(
                    key,
                    MemberKey::Computed(e) if expr_may_mutate(e, ctx, locals, visited)
                ) || expr_may_mutate(value, ctx, locals, visited)
            }
            ObjectProp::Getter { key, .. } | ObjectProp::Setter { key, .. } => {
                matches!(
                    key,
                    MemberKey::Computed(e) if expr_may_mutate(e, ctx, locals, visited)
                )
            }
            ObjectProp::Spread(e) => expr_may_mutate(e, ctx, locals, visited),
        }),
        Expr::Template { exprs, .. } | Expr::Sequence(exprs) => {
            exprs.iter().any(|e| expr_may_mutate(e, ctx, locals, visited))
        }
        Expr::New { callee, args } => {
            if expr_may_mutate(callee, ctx, locals, visited) {
                return true;
            }
            match callee.as_ref() {
                Expr::Ident(sym) => {
                    if locals.contains(sym) {
                        return true;
                    }
                    if let Some(class_def) = ctx.top_level_classes.get(sym) {
                        let mut visited_classes = HashSet::new();
                        return class_may_mutate(class_def, ctx, visited, &mut visited_classes)
                            || args_may_mutate(args, None, ctx, locals, visited);
                    }
                    if ctx.top_level_bindings.contains(sym) {
                        return true;
                    }
                    if sym.with_str(|name| name == "Promise") {
                        return args_may_mutate(args, Some(0), ctx, locals, visited);
                    }
                    if is_pure_builtin_ctor(*sym) {
                        return args_may_mutate(args, None, ctx, locals, visited);
                    }
                    true
                }
                _ => true,
            }
        }
        Expr::Call { callee, args, .. } => call_may_mutate(callee, args, ctx, locals, visited),
    }
}
