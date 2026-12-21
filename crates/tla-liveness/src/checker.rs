use std::collections::{HashMap, HashSet, VecDeque};
use std::fmt::Write as _;

use tla_core::{Transition, TransitionSystem};

use crate::formula::{ActionPredId, Formula, StatePredId};
use crate::tableau::{ErrorModel, LiveExpr, Solution, build_solutions};

/// Evaluates state predicates, action predicates, and `ENABLED` checks on a `TransitionSystem`.
pub trait LivenessEvaluator<S> {
    /// Evaluates `Formula::StatePred(id)` on `state`.
    fn eval_state_pred(&self, id: StatePredId, state: &S) -> bool;

    /// Evaluates `Formula::ActionPred(id)` on transition `from -> to`.
    /// `action` is the action label from `Transition::action` (`None` for implicit stuttering).
    /// `is_stuttering` is `true` when `from` and `to` have the same state fingerprint.
    fn eval_action_pred(
        &self,
        id: ActionPredId,
        from: &S,
        to: &S,
        action: Option<&'static str>,
        is_stuttering: bool,
    ) -> bool;

    /// Optional override for `ENABLED <<A>>_v` on `state`.
    /// When `None` is returned, enabledness is derived automatically from outgoing
    /// non-stuttering transitions in the reachable state graph.
    fn eval_enabled(&self, _id: ActionPredId, _state: &S) -> Option<bool> {
        None
    }
}

/// Temporal specification to check: `fairness_1 /\ ... /\ fairness_k => property`.
#[derive(Clone, Debug)]
pub struct LivenessSpec {
    pub fairness: Vec<Formula>,
    pub property: Formula,
}

impl LivenessSpec {
    pub const fn new(property: Formula) -> Self {
        Self { fairness: Vec::new(), property }
    }

    pub const fn with_fairness(property: Formula, fairness: Vec<Formula>) -> Self {
        Self { fairness, property }
    }
}

/// Options controlling state-graph construction and liveness checking.
#[derive(Clone, Copy, Debug)]
pub struct LivenessOptions {
    /// Optional cap on distinct states explored in the state graph.
    pub max_states: Option<usize>,
    /// Whether every state has an implicit stuttering self-loop `(s, s)`.
    /// Defaults to `true` (standard TLA+ semantics).
    pub allow_stuttering: bool,
}

impl Default for LivenessOptions {
    fn default() -> Self {
        Self { max_states: None, allow_stuttering: true }
    }
}

/// Statistics collected during liveness checking.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LivenessStats {
    pub distinct_states: usize,
    pub state_transitions: usize,
    pub product_nodes: usize,
    pub product_edges: usize,
    pub sccs_checked: usize,
}

/// One step in a lasso counterexample trace.
#[derive(Clone, Debug)]
pub struct LassoStep<S> {
    pub state_number: usize,
    pub action: Option<&'static str>,
    pub is_stuttering: bool,
    pub state: S,
}

/// Minimal lasso counterexample: `prefix` followed by an infinite repetition of `cycle`.
#[derive(Clone, Debug)]
pub struct LassoCounterexample<S> {
    /// Finite prefix leading up to (but not including) `cycle[0]`.
    pub prefix: Vec<LassoStep<S>>,
    /// Non-empty cycle starting at the loop-back state; the closing transition returns to `cycle[0]`.
    pub cycle: Vec<LassoStep<S>>,
    /// Action label of the closing transition from `cycle.last()` back to `cycle[0]`.
    pub loop_action: Option<&'static str>,
    /// Whether the closing transition from `cycle.last()` back to `cycle[0]` is a stuttering step.
    pub loop_is_stuttering: bool,
    pub stats: LivenessStats,
}

/// Result of running `check_liveness`.
#[derive(Clone, Debug)]
pub enum LivenessOutcome<S> {
    Ok(LivenessStats),
    Incomplete(LivenessStats),
    Violation(LassoCounterexample<S>),
}

impl<S> LivenessOutcome<S> {
    pub const fn is_ok(&self) -> bool {
        matches!(self, Self::Ok(_))
    }

    pub const fn stats(&self) -> LivenessStats {
        match self {
            Self::Ok(stats) | Self::Incomplete(stats) => *stats,
            Self::Violation(lasso) => lasso.stats,
        }
    }
}

/// Formats a lasso counterexample in a human-readable TLC-style trace.
pub fn format_lasso_counterexample<M: TransitionSystem>(
    model: &M,
    lasso: &LassoCounterexample<M::State>,
) -> String {
    let mut out = String::new();
    writeln!(out, "Error: Temporal properties were violated.")
        .expect("writing to a String cannot fail");
    writeln!(out, "The following behavior constitutes a counter-example:")
        .expect("writing to a String cannot fail");
    for step in &lasso.prefix {
        write_lasso_step(&mut out, model, step);
    }
    for step in &lasso.cycle {
        write_lasso_step(&mut out, model, step);
    }
    if let Some(loop_start) = lasso.cycle.first() {
        let label = if lasso.loop_is_stuttering {
            lasso.loop_action.unwrap_or("Stuttering")
        } else {
            lasso.loop_action.unwrap_or("Action")
        };
        writeln!(out, "Back to state {}: <{label}>", loop_start.state_number)
            .expect("writing to a String cannot fail");
    }
    out
}

fn write_lasso_step<M: TransitionSystem>(out: &mut String, model: &M, step: &LassoStep<M::State>) {
    let label = match (step.state_number, step.action, step.is_stuttering) {
        (1, _, _) => "Initial predicate",
        (_, Some(name), _) => name,
        (_, None, true) => "Stuttering",
        (_, None, false) => "Action",
    };
    writeln!(out, "State {}: <{label}>", step.state_number)
        .expect("writing to a String cannot fail");
    for line in model.format_state(&step.state).lines() {
        writeln!(out, "  {line}").expect("writing to a String cannot fail");
    }
}

#[derive(Clone, Copy, Debug)]
struct StateEdge {
    target: usize,
    action: Option<&'static str>,
    is_stuttering: bool,
}

struct StateGraph<S> {
    states: Vec<S>,
    initial: Vec<usize>,
    edges: Vec<Vec<StateEdge>>,
    total_edges: usize,
    truncated: bool,
}

fn build_state_graph<M: TransitionSystem>(
    model: &M,
    options: LivenessOptions,
) -> StateGraph<M::State> {
    let mut states = Vec::new();
    let mut initial = Vec::new();
    let mut edges: Vec<Vec<StateEdge>> = Vec::new();
    let mut fp_to_id: HashMap<u64, usize> = HashMap::new();
    let mut init_buf = Vec::new();
    let mut truncated = false;
    model.init_states(&mut init_buf);

    for state in init_buf {
        if !model.satisfies_constraint(&state) {
            continue;
        }
        let fp = model.fingerprint(&state);
        if let std::collections::hash_map::Entry::Vacant(entry) = fp_to_id.entry(fp) {
            if let Some(limit) = options.max_states
                && states.len() >= limit
            {
                truncated = true;
                break;
            }
            let id = states.len();
            entry.insert(id);
            states.push(state);
            edges.push(Vec::new());
            initial.push(id);
        }
    }

    let mut cursor = 0;
    let mut next_buf: Vec<Transition<M::State>> = Vec::new();
    let mut total_edges = 0;

    while cursor < states.len() {
        next_buf.clear();
        model.next_states(&states[cursor], &mut next_buf);

        let mut outgoing: Vec<StateEdge> = Vec::with_capacity(next_buf.len() + 1);
        let mut has_stuttering = false;

        for transition in next_buf.drain(..) {
            if !model.satisfies_constraint(&transition.state) {
                continue;
            }
            let fp = model.fingerprint(&transition.state);
            let target = if let Some(&existing) = fp_to_id.get(&fp) {
                existing
            } else {
                if let Some(limit) = options.max_states
                    && states.len() >= limit
                {
                    truncated = true;
                    continue;
                }
                let id = states.len();
                fp_to_id.insert(fp, id);
                states.push(transition.state);
                edges.push(Vec::new());
                id
            };
            let is_stuttering = target == cursor;
            if is_stuttering {
                has_stuttering = true;
            }
            let candidate = StateEdge { target, action: transition.action, is_stuttering };
            if !outgoing.iter().any(|existing| {
                existing.target == candidate.target
                    && existing.action == candidate.action
                    && existing.is_stuttering == candidate.is_stuttering
            }) {
                outgoing.push(candidate);
            }
        }

        if options.allow_stuttering && !has_stuttering {
            outgoing.push(StateEdge { target: cursor, action: None, is_stuttering: true });
        }

        total_edges += outgoing.len();
        edges[cursor] = outgoing;
        cursor += 1;
    }

    StateGraph { states, initial, edges, total_edges, truncated }
}

struct EvalContext<'a, S, E: LivenessEvaluator<S>> {
    graph: &'a StateGraph<S>,
    evaluator: &'a E,
    enabled_cache: HashMap<(usize, ActionPredId), bool>,
}

impl<'a, S, E: LivenessEvaluator<S>> EvalContext<'a, S, E> {
    fn new(graph: &'a StateGraph<S>, evaluator: &'a E) -> Self {
        Self { graph, evaluator, enabled_cache: HashMap::new() }
    }

    fn is_enabled(&mut self, state_id: usize, action_id: ActionPredId) -> bool {
        if let Some(&cached) = self.enabled_cache.get(&(state_id, action_id)) {
            return cached;
        }
        let state = &self.graph.states[state_id];
        let result = self.evaluator.eval_enabled(action_id, state).unwrap_or_else(|| {
            self.graph.edges[state_id].iter().any(|edge| {
                !edge.is_stuttering
                    && self.evaluator.eval_action_pred(
                        action_id,
                        state,
                        &self.graph.states[edge.target],
                        edge.action,
                        false,
                    )
            })
        });
        self.enabled_cache.insert((state_id, action_id), result);
        result
    }

    fn eval_state_expr(&mut self, expr: &LiveExpr, state_id: usize) -> bool {
        match expr {
            LiveExpr::Bool(value) => *value,
            LiveExpr::StatePred(id) => {
                self.evaluator.eval_state_pred(*id, &self.graph.states[state_id])
            }
            LiveExpr::Enabled(id) => self.is_enabled(state_id, *id),
            LiveExpr::Not(body) => !self.eval_state_expr(body, state_id),
            LiveExpr::And(operands) => {
                operands.iter().all(|item| self.eval_state_expr(item, state_id))
            }
            LiveExpr::Or(operands) => {
                operands.iter().any(|item| self.eval_state_expr(item, state_id))
            }
            LiveExpr::ActionPred(_)
            | LiveExpr::FairAction(_)
            | LiveExpr::Always(_)
            | LiveExpr::Eventually(_)
            | LiveExpr::Next(_) => false,
        }
    }

    fn eval_edge_expr(&mut self, expr: &LiveExpr, from_id: usize, edge: StateEdge) -> bool {
        match expr {
            LiveExpr::Bool(value) => *value,
            LiveExpr::StatePred(id) => {
                self.evaluator.eval_state_pred(*id, &self.graph.states[from_id])
            }
            LiveExpr::Enabled(id) => self.is_enabled(from_id, *id),
            LiveExpr::ActionPred(id) => self.evaluator.eval_action_pred(
                *id,
                &self.graph.states[from_id],
                &self.graph.states[edge.target],
                edge.action,
                edge.is_stuttering,
            ),
            LiveExpr::FairAction(id) => {
                !edge.is_stuttering
                    && self.evaluator.eval_action_pred(
                        *id,
                        &self.graph.states[from_id],
                        &self.graph.states[edge.target],
                        edge.action,
                        false,
                    )
            }
            LiveExpr::Not(body) => !self.eval_edge_expr(body, from_id, edge),
            LiveExpr::And(operands) => {
                operands.iter().all(|item| self.eval_edge_expr(item, from_id, edge))
            }
            LiveExpr::Or(operands) => {
                operands.iter().any(|item| self.eval_edge_expr(item, from_id, edge))
            }
            LiveExpr::Next(body) => self.eval_state_expr(body, edge.target),
            LiveExpr::Always(_) | LiveExpr::Eventually(_) => false,
        }
    }

    fn holds_state_predicates(&mut self, predicates: &[LiveExpr], state_id: usize) -> bool {
        predicates.iter().all(|pred| self.eval_state_expr(pred, state_id))
    }

    fn holds_action_predicates(
        &mut self,
        predicates: &[LiveExpr],
        from_id: usize,
        edge: StateEdge,
    ) -> bool {
        predicates.iter().all(|pred| self.eval_edge_expr(pred, from_id, edge))
    }
}

#[derive(Clone, Debug)]
struct ProductEdge {
    target: usize,
    action: Option<&'static str>,
    is_stuttering: bool,
    action_bits: Vec<u64>,
}

struct ProductGraph {
    node_states: Vec<usize>,
    node_tableaux: Vec<usize>,
    state_bits: Vec<Vec<u64>>,
    edges: Vec<Vec<ProductEdge>>,
    initial: Vec<usize>,
    total_edges: usize,
}

fn has_bit(bits: &[u64], index: usize) -> bool {
    let word = index >> 6;
    word < bits.len() && ((bits[word] >> (index & 63)) & 1) == 1
}

fn set_bit(bits: &mut [u64], index: usize) {
    bits[index >> 6] |= 1u64 << (index & 63);
}

fn word_count(bit_count: usize) -> usize {
    bit_count.div_ceil(64)
}

fn eval_state_bits<S, E: LivenessEvaluator<S>>(
    checks: &[LiveExpr],
    state_id: usize,
    ctx: &mut EvalContext<'_, S, E>,
) -> Vec<u64> {
    let mut bits = vec![0u64; word_count(checks.len())];
    for (idx, check) in checks.iter().enumerate() {
        if ctx.eval_state_expr(check, state_id) {
            set_bit(&mut bits, idx);
        }
    }
    bits
}

fn eval_action_bits<S, E: LivenessEvaluator<S>>(
    checks: &[LiveExpr],
    from_id: usize,
    edge: StateEdge,
    ctx: &mut EvalContext<'_, S, E>,
) -> Vec<u64> {
    let mut bits = vec![0u64; word_count(checks.len())];
    for (idx, check) in checks.iter().enumerate() {
        if ctx.eval_edge_expr(check, from_id, edge) {
            set_bit(&mut bits, idx);
        }
    }
    bits
}

fn build_plain_product_graph<S, E: LivenessEvaluator<S>>(
    solution: &Solution,
    ctx: &mut EvalContext<'_, S, E>,
) -> ProductGraph {
    let count = ctx.graph.states.len();
    let mut state_bits = Vec::with_capacity(count);
    let mut edges = Vec::with_capacity(count);
    let mut total_edges = 0;

    for state_id in 0..count {
        state_bits.push(eval_state_bits(&solution.state_checks, state_id, ctx));
        let state_edges = &ctx.graph.edges[state_id];
        let mut prod_edges = Vec::with_capacity(state_edges.len());
        for &edge in state_edges {
            let action_bits = eval_action_bits(&solution.action_checks, state_id, edge, ctx);
            prod_edges.push(ProductEdge {
                target: edge.target,
                action: edge.action,
                is_stuttering: edge.is_stuttering,
                action_bits,
            });
        }
        total_edges += prod_edges.len();
        edges.push(prod_edges);
    }

    ProductGraph {
        node_states: (0..count).collect(),
        node_tableaux: vec![0; count],
        state_bits,
        edges,
        initial: ctx.graph.initial.clone(),
        total_edges,
    }
}

fn build_product_graph<S, E: LivenessEvaluator<S>>(
    solution: &Solution,
    ctx: &mut EvalContext<'_, S, E>,
) -> ProductGraph {
    let Some(ref tableau) = solution.tableau else {
        return build_plain_product_graph(solution, ctx);
    };

    let mut node_states = Vec::new();
    let mut node_tableaux = Vec::new();
    let mut state_bits = Vec::new();
    let mut edges: Vec<Vec<ProductEdge>> = Vec::new();
    let mut initial = Vec::new();
    let mut pair_to_node: HashMap<(usize, usize), usize> = HashMap::new();

    for &state_id in &ctx.graph.initial {
        for (q, node) in tableau.nodes.iter().enumerate().take(tableau.initial_count) {
            if !ctx.holds_state_predicates(&node.state_predicates, state_id) {
                continue;
            }
            if let std::collections::hash_map::Entry::Vacant(entry) =
                pair_to_node.entry((state_id, q))
            {
                let node_id = node_states.len();
                entry.insert(node_id);
                node_states.push(state_id);
                node_tableaux.push(q);
                state_bits.push(eval_state_bits(&solution.state_checks, state_id, ctx));
                edges.push(Vec::new());
                initial.push(node_id);
            }
        }
    }

    let mut cursor = 0;
    let mut total_edges = 0;
    while cursor < node_states.len() {
        let state_id = node_states[cursor];
        let q = node_tableaux[cursor];
        let state_edges = ctx.graph.edges[state_id].clone();
        let mut prod_edges = Vec::new();

        for edge in state_edges {
            if !ctx.holds_action_predicates(&tableau.nodes[q].action_predicates, state_id, edge) {
                continue;
            }
            let action_bits = eval_action_bits(&solution.action_checks, state_id, edge, ctx);
            for &q_next in &tableau.nodes[q].successors {
                if !ctx.holds_state_predicates(&tableau.nodes[q_next].state_predicates, edge.target)
                {
                    continue;
                }
                let target = if let Some(&existing) = pair_to_node.get(&(edge.target, q_next)) {
                    existing
                } else {
                    let node_id = node_states.len();
                    pair_to_node.insert((edge.target, q_next), node_id);
                    node_states.push(edge.target);
                    node_tableaux.push(q_next);
                    state_bits.push(eval_state_bits(&solution.state_checks, edge.target, ctx));
                    edges.push(Vec::new());
                    node_id
                };
                prod_edges.push(ProductEdge {
                    target,
                    action: edge.action,
                    is_stuttering: edge.is_stuttering,
                    action_bits: action_bits.clone(),
                });
            }
        }
        total_edges += prod_edges.len();
        edges[cursor] = prod_edges;
        cursor += 1;
    }

    ProductGraph { node_states, node_tableaux, state_bits, edges, initial, total_edges }
}

fn is_edge_allowed(edge: &ProductEdge, eventually_always: &[usize]) -> bool {
    eventually_always.iter().all(|&check_idx| has_bit(&edge.action_bits, check_idx))
}

struct TarjanFrame {
    node: usize,
    edge_idx: usize,
}

const UNVISITED: u32 = u32::MAX;

struct RawLasso {
    /// Product edges from an initial node to `entry` (`node_before`, `edge_idx`).
    prefix_edges: Vec<(usize, usize)>,
    /// Product node where the cycle starts and ends.
    entry: usize,
    /// Product edges forming the cycle starting and ending at `entry`.
    cycle_edges: Vec<(usize, usize)>,
}

fn find_accepting_scc_lasso(
    product: &ProductGraph,
    solution: &Solution,
    error_model: &ErrorModel,
    sccs_checked: &mut usize,
) -> Option<RawLasso> {
    let node_count = product.node_states.len();
    if node_count == 0 {
        return None;
    }

    let mut index = vec![UNVISITED; node_count];
    let mut lowlink = vec![0u32; node_count];
    let mut on_stack = vec![false; node_count];
    let mut queued = vec![false; node_count];
    let mut reach_queue: VecDeque<usize> = VecDeque::new();

    for &init_node in &product.initial {
        if !queued[init_node] {
            queued[init_node] = true;
            reach_queue.push_back(init_node);
        }
    }

    let mut tarjan_stack: Vec<usize> = Vec::new();
    let mut call_stack: Vec<TarjanFrame> = Vec::new();
    let mut next_index: u32 = 0;

    while let Some(start) = reach_queue.pop_front() {
        if index[start] != UNVISITED {
            continue;
        }
        index[start] = next_index;
        lowlink[start] = next_index;
        next_index += 1;
        on_stack[start] = true;
        tarjan_stack.push(start);
        call_stack.push(TarjanFrame { node: start, edge_idx: 0 });

        while let Some(frame) = call_stack.last_mut() {
            let current = frame.node;
            if frame.edge_idx < product.edges[current].len() {
                let edge = &product.edges[current][frame.edge_idx];
                frame.edge_idx += 1;
                let next = edge.target;

                if !is_edge_allowed(edge, &error_model.eventually_always) {
                    if index[next] == UNVISITED && !queued[next] {
                        queued[next] = true;
                        reach_queue.push_back(next);
                    }
                    continue;
                }

                if index[next] == UNVISITED {
                    index[next] = next_index;
                    lowlink[next] = next_index;
                    next_index += 1;
                    on_stack[next] = true;
                    tarjan_stack.push(next);
                    call_stack.push(TarjanFrame { node: next, edge_idx: 0 });
                } else if on_stack[next] {
                    lowlink[current] = lowlink[current].min(index[next]);
                }
            } else {
                call_stack.pop();
                if let Some(parent) = call_stack.last() {
                    lowlink[parent.node] = lowlink[parent.node].min(lowlink[current]);
                }
                if lowlink[current] == index[current] {
                    let mut scc = Vec::new();
                    while let Some(member) = tarjan_stack.pop() {
                        on_stack[member] = false;
                        scc.push(member);
                        if member == current {
                            break;
                        }
                    }
                    *sccs_checked += 1;

                    let is_nontrivial = scc.len() > 1
                        || product.edges[current].iter().any(|edge| {
                            edge.target == current
                                && is_edge_allowed(edge, &error_model.eventually_always)
                        });
                    if !is_nontrivial {
                        continue;
                    }

                    let scc_set: HashSet<usize> = scc.iter().copied().collect();
                    if is_scc_accepting(product, solution, error_model, &scc, &scc_set) {
                        return Some(reconstruct_minimal_lasso(
                            product,
                            solution,
                            error_model,
                            &scc_set,
                        ));
                    }
                }
            }
        }
    }

    None
}

fn is_scc_accepting(
    product: &ProductGraph,
    solution: &Solution,
    error_model: &ErrorModel,
    scc: &[usize],
    scc_set: &HashSet<usize>,
) -> bool {
    for &state_check in &error_model.infinitely_often_states {
        if !scc.iter().any(|&node| has_bit(&product.state_bits[node], state_check)) {
            return false;
        }
    }

    for promise_idx in 0..solution.promises.len() {
        if !scc
            .iter()
            .any(|&node| solution.is_promise_fulfilled(product.node_tableaux[node], promise_idx))
        {
            return false;
        }
    }

    if !error_model.infinitely_often_actions.is_empty() {
        let mut taken = vec![0u64; word_count(solution.action_checks.len())];
        for &node in scc {
            for edge in &product.edges[node] {
                if scc_set.contains(&edge.target)
                    && is_edge_allowed(edge, &error_model.eventually_always)
                {
                    for (word_idx, &word) in edge.action_bits.iter().enumerate() {
                        taken[word_idx] |= word;
                    }
                }
            }
        }
        for &action_check in &error_model.infinitely_often_actions {
            if !has_bit(&taken, action_check) {
                return false;
            }
        }
    }

    true
}

fn shortest_prefix_to_scc(
    product: &ProductGraph,
    scc_set: &HashSet<usize>,
) -> (usize, Vec<(usize, usize)>) {
    let mut visited = vec![false; product.node_states.len()];
    let mut parent: HashMap<usize, (usize, usize)> = HashMap::new();
    let mut queue: VecDeque<usize> = VecDeque::new();

    for &init_node in &product.initial {
        if scc_set.contains(&init_node) {
            return (init_node, Vec::new());
        }
        if !visited[init_node] {
            visited[init_node] = true;
            queue.push_back(init_node);
        }
    }

    while let Some(current) = queue.pop_front() {
        for (edge_idx, edge) in product.edges[current].iter().enumerate() {
            let next = edge.target;
            if visited[next] {
                continue;
            }
            visited[next] = true;
            parent.insert(next, (current, edge_idx));
            if scc_set.contains(&next) {
                let mut path = Vec::new();
                let mut cursor = next;
                while let Some(&(prev, prev_edge)) = parent.get(&cursor) {
                    path.push((prev, prev_edge));
                    cursor = prev;
                }
                path.reverse();
                return (next, path);
            }
            queue.push_back(next);
        }
    }

    // Reachable SCCs always have a path from `product.initial`.
    let fallback = scc_set.iter().next().copied().unwrap_or(0);
    (fallback, Vec::new())
}

fn shortest_allowed_path_in_scc<FNode, FEdge>(
    product: &ProductGraph,
    scc_set: &HashSet<usize>,
    eventually_always: &[usize],
    start: usize,
    mut matches_node: FNode,
    mut matches_edge: FEdge,
) -> Option<(usize, Vec<(usize, usize)>)>
where
    FNode: FnMut(usize) -> bool,
    FEdge: FnMut(&ProductEdge) -> bool,
{
    let mut visited: HashSet<usize> = HashSet::new();
    let mut parent: HashMap<usize, (usize, usize)> = HashMap::new();
    let mut queue: VecDeque<usize> = VecDeque::new();
    visited.insert(start);
    queue.push_back(start);

    while let Some(current) = queue.pop_front() {
        for (edge_idx, edge) in product.edges[current].iter().enumerate() {
            let next = edge.target;
            if !scc_set.contains(&next) || !is_edge_allowed(edge, eventually_always) {
                continue;
            }
            if matches_edge(edge) || matches_node(next) {
                let mut path = vec![(current, edge_idx)];
                let mut cursor = current;
                while let Some(&(prev, prev_edge)) = parent.get(&cursor) {
                    path.push((prev, prev_edge));
                    cursor = prev;
                }
                path.reverse();
                return Some((next, path));
            }
            if visited.insert(next) {
                parent.insert(next, (current, edge_idx));
                queue.push_back(next);
            }
        }
    }
    None
}

fn mark_node_obligations(
    node: usize,
    product: &ProductGraph,
    solution: &Solution,
    rem_states: &mut Vec<usize>,
    rem_promises: &mut Vec<usize>,
) {
    rem_states.retain(|&check_idx| !has_bit(&product.state_bits[node], check_idx));
    let tab_node = product.node_tableaux[node];
    rem_promises.retain(|&promise_idx| !solution.is_promise_fulfilled(tab_node, promise_idx));
}

fn reconstruct_minimal_lasso(
    product: &ProductGraph,
    solution: &Solution,
    error_model: &ErrorModel,
    scc_set: &HashSet<usize>,
) -> RawLasso {
    let (entry, prefix_edges) = shortest_prefix_to_scc(product, scc_set);

    let mut rem_states = error_model.infinitely_often_states.clone();
    let mut rem_actions = error_model.infinitely_often_actions.clone();
    let mut rem_promises: Vec<usize> = (0..solution.promises.len()).collect();

    mark_node_obligations(entry, product, solution, &mut rem_states, &mut rem_promises);

    let mut current = entry;
    let mut cycle_edges: Vec<(usize, usize)> = Vec::new();

    while !rem_states.is_empty() || !rem_actions.is_empty() || !rem_promises.is_empty() {
        let Some((next, segment)) = shortest_allowed_path_in_scc(
            product,
            scc_set,
            &error_model.eventually_always,
            current,
            |candidate| {
                let tab_node = product.node_tableaux[candidate];
                rem_states
                    .iter()
                    .any(|&check_idx| has_bit(&product.state_bits[candidate], check_idx))
                    || rem_promises
                        .iter()
                        .any(|&promise_idx| solution.is_promise_fulfilled(tab_node, promise_idx))
            },
            |edge| rem_actions.iter().any(|&check_idx| has_bit(&edge.action_bits, check_idx)),
        ) else {
            break;
        };

        for &(from_node, edge_idx) in &segment {
            let edge = &product.edges[from_node][edge_idx];
            rem_actions.retain(|&check_idx| !has_bit(&edge.action_bits, check_idx));
            mark_node_obligations(
                edge.target,
                product,
                solution,
                &mut rem_states,
                &mut rem_promises,
            );
            cycle_edges.push((from_node, edge_idx));
        }
        current = next;
    }

    if cycle_edges.is_empty() {
        // Prefer an allowed self-loop if one exists; otherwise shortest non-empty cycle back to `entry`.
        if let Some((edge_idx, _)) = product.edges[entry].iter().enumerate().find(|(_, edge)| {
            edge.target == entry && is_edge_allowed(edge, &error_model.eventually_always)
        }) {
            cycle_edges.push((entry, edge_idx));
        } else if let Some((_, closing)) = shortest_allowed_path_in_scc(
            product,
            scc_set,
            &error_model.eventually_always,
            entry,
            |candidate| candidate == entry,
            |_| false,
        ) {
            cycle_edges.extend(closing);
        }
    } else if current != entry
        && let Some((_, closing)) = shortest_allowed_path_in_scc(
            product,
            scc_set,
            &error_model.eventually_always,
            current,
            |candidate| candidate == entry,
            |_| false,
        )
    {
        cycle_edges.extend(closing);
    }

    RawLasso { prefix_edges, entry, cycle_edges }
}

fn materialize_lasso<S: Clone>(
    raw: &RawLasso,
    product: &ProductGraph,
    state_graph: &StateGraph<S>,
    stats: LivenessStats,
) -> LassoCounterexample<S> {
    let mut prefix = Vec::with_capacity(raw.prefix_edges.len());
    let mut state_number = 1;

    if let Some(&(first_node, _)) = raw.prefix_edges.first() {
        prefix.push(LassoStep {
            state_number,
            action: None,
            is_stuttering: false,
            state: state_graph.states[product.node_states[first_node]].clone(),
        });
        state_number += 1;

        for &(from_node, edge_idx) in
            raw.prefix_edges.iter().take(raw.prefix_edges.len().saturating_sub(1))
        {
            let edge = &product.edges[from_node][edge_idx];
            prefix.push(LassoStep {
                state_number,
                action: edge.action,
                is_stuttering: edge.is_stuttering,
                state: state_graph.states[product.node_states[edge.target]].clone(),
            });
            state_number += 1;
        }
    }

    let (entry_action, entry_stuttering) =
        raw.prefix_edges.last().map_or((None, false), |&(from_node, edge_idx)| {
            let edge = &product.edges[from_node][edge_idx];
            (edge.action, edge.is_stuttering)
        });

    let mut cycle = Vec::with_capacity(raw.cycle_edges.len().max(1));
    cycle.push(LassoStep {
        state_number,
        action: entry_action,
        is_stuttering: entry_stuttering,
        state: state_graph.states[product.node_states[raw.entry]].clone(),
    });
    state_number += 1;

    for &(from_node, edge_idx) in
        raw.cycle_edges.iter().take(raw.cycle_edges.len().saturating_sub(1))
    {
        let edge = &product.edges[from_node][edge_idx];
        cycle.push(LassoStep {
            state_number,
            action: edge.action,
            is_stuttering: edge.is_stuttering,
            state: state_graph.states[product.node_states[edge.target]].clone(),
        });
        state_number += 1;
    }

    let (loop_action, loop_is_stuttering) =
        raw.cycle_edges.last().map_or((None, true), |&(from_node, edge_idx)| {
            let edge = &product.edges[from_node][edge_idx];
            (edge.action, edge.is_stuttering)
        });

    LassoCounterexample { prefix, cycle, loop_action, loop_is_stuttering, stats }
}

/// Checks a temporal liveness specification against a `TransitionSystem`.
pub fn check_liveness<M, E>(
    model: &M,
    evaluator: &E,
    spec: &LivenessSpec,
    options: LivenessOptions,
) -> LivenessOutcome<M::State>
where
    M: TransitionSystem,
    E: LivenessEvaluator<M::State>,
{
    let state_graph = build_state_graph(model, options);

    let mut conjuncts = Vec::with_capacity(spec.fairness.len() + 1);
    conjuncts.extend(spec.fairness.iter().cloned());
    conjuncts.push(Formula::negate(spec.property.clone()));
    let negated = Formula::and(conjuncts);

    let solutions = build_solutions(&negated);

    let mut stats = LivenessStats {
        distinct_states: state_graph.states.len(),
        state_transitions: state_graph.total_edges,
        product_nodes: 0,
        product_edges: 0,
        sccs_checked: 0,
    };

    if state_graph.truncated {
        return LivenessOutcome::Incomplete(stats);
    }

    if solutions.is_empty() || state_graph.initial.is_empty() {
        return LivenessOutcome::Ok(stats);
    }

    let mut eval_ctx = EvalContext::new(&state_graph, evaluator);

    for solution in &solutions {
        let product = build_product_graph(solution, &mut eval_ctx);
        stats.product_nodes += product.node_states.len();
        stats.product_edges += product.total_edges;

        for error_model in &solution.models {
            if let Some(raw_lasso) =
                find_accepting_scc_lasso(&product, solution, error_model, &mut stats.sccs_checked)
            {
                let lasso = materialize_lasso(&raw_lasso, &product, &state_graph, stats);
                return LivenessOutcome::Violation(lasso);
            }
        }
    }

    LivenessOutcome::Ok(stats)
}
