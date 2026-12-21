use tla_core::{Symbol, intern};

use crate::heap::{Accessor, HeapState, JsObject, PromiseState};
use crate::ir::{DepModule, ExportBinding, HeapModule, ImportBinding, Stmt};
use crate::value::{EnvId, FnId, JsVal, ObjId};

pub(crate) const MAX_CALL_DEPTH: usize = 128;
const MAX_LOOP_STEPS: usize = 100_000;
pub(crate) const MAX_MICROTASKS: usize = 10_000;

pub(crate) const FN_PROMISE_RESOLVE: FnId = FnId(u32::MAX - 1);
pub(crate) const FN_PROMISE_REJECT: FnId = FnId(u32::MAX - 2);
pub(crate) const FN_DEFAULT_CTOR: FnId = FnId(u32::MAX - 3);
pub(crate) const FN_PROMISE_ALL_FULFILL: FnId = FnId(u32::MAX - 4);
pub(crate) const FN_PROMISE_ALL_REJECT: FnId = FnId(u32::MAX - 5);
pub(crate) const FN_LIVE_EXPORT_GETTER: FnId = FnId(u32::MAX - 6);

/// Outcome of executing module initialization or a function call on `HeapState`.
#[derive(Clone, Debug)]
pub struct ExecResult {
    pub return_value: JsVal,
    pub thrown: Option<JsVal>,
    pub exited: bool,
    pub engine_error: Option<String>,
}

impl ExecResult {
    fn ok(val: JsVal) -> Self {
        Self { return_value: val, thrown: None, exited: false, engine_error: None }
    }

    fn thrown(err: JsVal) -> Self {
        Self {
            return_value: JsVal::Undefined,
            thrown: Some(err),
            exited: false,
            engine_error: None,
        }
    }

    fn exited() -> Self {
        Self { return_value: JsVal::Undefined, thrown: None, exited: true, engine_error: None }
    }

    fn engine_error(msg: String) -> Self {
        Self {
            return_value: JsVal::Undefined,
            thrown: None,
            exited: false,
            engine_error: Some(msg),
        }
    }
}

pub(crate) enum Control {
    Normal(JsVal),
    Return(JsVal),
    Break,
    Continue,
    ChainShortCircuit,
    Throw(JsVal),
    Exit,
    EngineError(String),
}

pub(crate) struct Evaluator<'a> {
    pub(crate) heap: &'a mut HeapState,
    pub(crate) module: &'a HeapModule,
    pub(crate) call_depth: usize,
    steps: usize,
    pub(crate) active_cursors: Vec<(ObjId, usize)>,
}

type ModuleExportSlots = Vec<(Symbol, EnvId, Symbol)>;

fn find_export_slot(slots: &[(Symbol, EnvId, Symbol)], name: Symbol) -> Option<(EnvId, Symbol)> {
    slots
        .iter()
        .find(|(exported, _, _)| *exported == name)
        .map(|&(_, origin_env, origin_local)| (origin_env, origin_local))
}

fn upsert_export_slot(
    slots: &mut ModuleExportSlots,
    exported: Symbol,
    origin_env: EnvId,
    origin_local: Symbol,
) {
    if let Some((_, existing_env, existing_local)) =
        slots.iter_mut().find(|(k, _, _)| *k == exported)
    {
        *existing_env = origin_env;
        *existing_local = origin_local;
    } else {
        slots.push((exported, origin_env, origin_local));
    }
}

fn bind_module_imports(
    heap: &mut HeapState,
    target_env: EnvId,
    imports: &[ImportBinding],
    module_export_slots: &[ModuleExportSlots],
    module_namespaces: &[ObjId],
) {
    for binding in imports {
        match binding {
            ImportBinding::Named { local, source_mod, exported } => {
                if let Some(slots) = module_export_slots.get(*source_mod)
                    && let Some((origin_env, origin_local)) = find_export_slot(slots, *exported)
                {
                    heap.define_live_import(target_env, *local, origin_env, origin_local);
                }
            }
            ImportBinding::Default { local, source_mod } => {
                if let Some(slots) = module_export_slots.get(*source_mod)
                    && let Some((origin_env, origin_local)) =
                        find_export_slot(slots, intern("default"))
                {
                    heap.define_live_import(target_env, *local, origin_env, origin_local);
                }
            }
            ImportBinding::Namespace { local, source_mod } => {
                if let Some(&ns_id) = module_namespaces.get(*source_mod) {
                    heap.define_binding(target_env, *local, JsVal::Obj(ns_id));
                }
            }
        }
    }
}

/// Executes top-level statements of `module` into `heap.root_env` and drains microtasks.
pub fn init_heap_from_module(heap: &mut HeapState, module: &HeapModule) -> ExecResult {
    let root_env = heap.root_env;
    let mut eval = Evaluator { heap, module, call_depth: 0, steps: 0, active_cursors: Vec::new() };

    let mut module_export_slots: Vec<ModuleExportSlots> =
        Vec::with_capacity(module.dep_modules.len());
    let mut module_namespaces: Vec<ObjId> = Vec::with_capacity(module.dep_modules.len());
    for dep in &module.dep_modules {
        let (slots, ns_id) =
            match eval.init_dep_module(dep, &module_export_slots, &module_namespaces) {
                Ok(pair) => pair,
                Err(result) => return result,
            };
        module_export_slots.push(slots);
        module_namespaces.push(ns_id);
    }

    bind_module_imports(
        eval.heap,
        root_env,
        &module.entry_imports,
        &module_export_slots,
        &module_namespaces,
    );

    eval.hoist_fn_decls(&module.top_level, root_env);
    if let Some(early) = eval.exec_top_level_stmts(&module.top_level, root_env, true) {
        return early;
    }

    match eval.drain_microtasks_inner() {
        Control::Normal(_) | Control::Break | Control::Continue | Control::ChainShortCircuit => {
            ExecResult::ok(JsVal::Undefined)
        }
        Control::Return(val) => ExecResult::ok(val),
        Control::Throw(err) => ExecResult::thrown(err),
        Control::Exit => ExecResult::exited(),
        Control::EngineError(msg) => ExecResult::engine_error(msg),
    }
}

/// Calls a named function bound in `heap.root_env`, draining all resulting microtasks.
pub fn call_root_function(
    heap: &mut HeapState,
    module: &HeapModule,
    name: Symbol,
    args: &[JsVal],
) -> ExecResult {
    let Some(callee) = heap.lookup_binding(heap.root_env, name) else {
        return ExecResult::engine_error(format!("function '{name}' is not defined in root_env"));
    };

    let mut eval = Evaluator { heap, module, call_depth: 0, steps: 0, active_cursors: Vec::new() };

    let ret = match eval.call_value(callee, JsVal::Undefined, args) {
        Control::Normal(val) | Control::Return(val) => val,
        Control::Throw(err) => return ExecResult::thrown(err),
        Control::Exit => return ExecResult::exited(),
        Control::EngineError(msg) => return ExecResult::engine_error(msg),
        Control::Break | Control::Continue | Control::ChainShortCircuit => JsVal::Undefined,
    };

    match eval.drain_microtasks_inner() {
        Control::Normal(_)
        | Control::Return(_)
        | Control::Break
        | Control::Continue
        | Control::ChainShortCircuit => {
            if let JsVal::Obj(pid) = ret
                && let JsObject::Promise { state: PromiseState::Rejected(reason), .. } =
                    eval.heap.get_obj(pid)
            {
                let reason = *reason;
                if let JsObject::Promise { handled, .. } = eval.heap.get_obj_mut(pid) {
                    *handled = true;
                }
                return ExecResult::thrown(reason);
            }
            ExecResult::ok(ret)
        }
        Control::Throw(err) => ExecResult::thrown(err),
        Control::Exit => ExecResult::exited(),
        Control::EngineError(msg) => ExecResult::engine_error(msg),
    }
}

/// Drains all pending microtasks on `heap` in FIFO order.
pub fn drain_microtasks(heap: &mut HeapState, module: &HeapModule) -> ExecResult {
    let mut eval = Evaluator { heap, module, call_depth: 0, steps: 0, active_cursors: Vec::new() };
    match eval.drain_microtasks_inner() {
        Control::Normal(val) | Control::Return(val) => ExecResult::ok(val),
        Control::Throw(err) => ExecResult::thrown(err),
        Control::Exit => ExecResult::exited(),
        Control::EngineError(msg) => ExecResult::engine_error(msg),
        Control::Break | Control::Continue | Control::ChainShortCircuit => {
            ExecResult::ok(JsVal::Undefined)
        }
    }
}

impl Evaluator<'_> {
    fn init_dep_module(
        &mut self,
        dep: &DepModule,
        module_export_slots: &[ModuleExportSlots],
        module_namespaces: &[ObjId],
    ) -> Result<(ModuleExportSlots, ObjId), ExecResult> {
        let mod_env = self.heap.alloc_env(None);
        bind_module_imports(
            self.heap,
            mod_env,
            &dep.imports,
            module_export_slots,
            module_namespaces,
        );
        self.hoist_fn_decls(&dep.stmts, mod_env);
        if let Some(early) = self.exec_top_level_stmts(&dep.stmts, mod_env, false) {
            return Err(early);
        }
        let slots = collect_module_exports(self.heap, mod_env, &dep.exports, module_export_slots);
        let ns_id = alloc_module_namespace(self.heap, &slots);
        Ok((slots, ns_id))
    }

    fn hoist_fn_decls(&mut self, stmts: &[Stmt], env: EnvId) {
        for stmt in stmts {
            if let Stmt::FnDecl { name, fn_id } = stmt {
                let obj_id = self.alloc_closure(*fn_id, env);
                self.heap.define_binding(env, *name, JsVal::Obj(obj_id));
            }
        }
    }

    fn exec_top_level_stmts(
        &mut self,
        stmts: &[Stmt],
        env: EnvId,
        return_exits_init: bool,
    ) -> Option<ExecResult> {
        for stmt in stmts {
            if matches!(stmt, Stmt::FnDecl { .. }) {
                continue;
            }
            match self.exec_stmt(stmt, env, JsVal::Undefined) {
                Control::Normal(_)
                | Control::Break
                | Control::Continue
                | Control::ChainShortCircuit => {}
                Control::Return(val) => {
                    if return_exits_init {
                        return Some(ExecResult::ok(val));
                    }
                    break;
                }
                Control::Throw(err) => return Some(ExecResult::thrown(err)),
                Control::Exit => return Some(ExecResult::exited()),
                Control::EngineError(msg) => return Some(ExecResult::engine_error(msg)),
            }
        }
        None
    }

    pub(crate) fn tick(&mut self) -> Result<(), Control> {
        self.steps += 1;
        if self.steps > MAX_LOOP_STEPS {
            return Err(Control::EngineError(String::from("evaluation step limit exceeded")));
        }
        Ok(())
    }

    pub(crate) fn alloc_error(&mut self, name: &str, message: &str) -> JsVal {
        let id =
            self.heap.alloc_obj(JsObject::Error { name: intern(name), message: intern(message) });
        JsVal::Obj(id)
    }
}

fn collect_module_exports(
    heap: &HeapState,
    mod_env: EnvId,
    exports: &[ExportBinding],
    module_export_slots: &[ModuleExportSlots],
) -> ModuleExportSlots {
    let mut slots: ModuleExportSlots = Vec::new();
    let default_sym = intern("default");
    for export in exports {
        match export {
            ExportBinding::Local { exported, local } => {
                let (origin_env, origin_local) = heap
                    .get_env(mod_env)
                    .live_imports
                    .iter()
                    .find(|(loc, _, _)| *loc == *local)
                    .map_or((mod_env, *local), |&(_, target_env, target_name)| {
                        (target_env, target_name)
                    });
                upsert_export_slot(&mut slots, *exported, origin_env, origin_local);
            }
            ExportBinding::ReExport { exported, source_mod, source_exported } => {
                if let Some(src_slots) = module_export_slots.get(*source_mod)
                    && let Some((origin_env, origin_local)) =
                        find_export_slot(src_slots, *source_exported)
                {
                    upsert_export_slot(&mut slots, *exported, origin_env, origin_local);
                }
            }
            ExportBinding::ReExportAll { source_mod } => {
                if let Some(src_slots) = module_export_slots.get(*source_mod) {
                    for &(k, origin_env, origin_local) in src_slots {
                        if k == default_sym {
                            continue;
                        }
                        upsert_export_slot(&mut slots, k, origin_env, origin_local);
                    }
                }
            }
        }
    }
    slots
}

fn alloc_module_namespace(heap: &mut HeapState, slots: &ModuleExportSlots) -> ObjId {
    let mut ns_accessors: Vec<(Symbol, Accessor)> = Vec::with_capacity(slots.len());
    for &(exported, origin_env, origin_local) in slots {
        let getter_id = heap.alloc_obj(JsObject::Closure {
            fn_id: FN_LIVE_EXPORT_GETTER,
            env: origin_env,
            bound_this: Some(JsVal::Str(origin_local)),
            bound_args: Vec::new(),
            props: Vec::new(),
            accessors: Vec::new(),
        });
        ns_accessors
            .push((exported, Accessor { getter: Some(JsVal::Obj(getter_id)), setter: None }));
    }
    heap.alloc_obj(JsObject::Plain { proto: None, props: Vec::new(), accessors: ns_accessors })
}

pub(crate) fn upsert_accessor(
    accessors: &mut Vec<(Symbol, Accessor)>,
    key: Symbol,
    getter: Option<JsVal>,
    setter: Option<JsVal>,
) {
    if let Some((_, existing)) = accessors.iter_mut().find(|(k, _)| *k == key) {
        if let Some(g) = getter {
            existing.getter = Some(g);
        }
        if let Some(s) = setter {
            existing.setter = Some(s);
        }
    } else {
        accessors.push((key, Accessor { getter, setter }));
    }
}
