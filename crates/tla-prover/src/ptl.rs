use std::collections::{BTreeSet, HashMap, VecDeque};

use crate::formula::Formula;
use crate::obligation::{Model, ModelValue, Obligation, ProofVerdict};

const MAX_PTL_STATES: usize = 4096;

pub fn prove(obligation: &Obligation) -> ProofVerdict {
    if !obligation.is_propositional_temporal() {
        return ProofVerdict::Unknown {
            reason: "ptl backend handles propositional temporal obligations only".to_string(),
        };
    }

    let mut interner = PtlInterner::new();
    let initial_seeds: Vec<usize> = obligation
        .negated_conjunction()
        .iter()
        .map(|formula| interner.convert_to_nnf(formula, true))
        .collect();

    let Some(graph) = build_tableau_graph(&interner, &initial_seeds) else {
        return ProofVerdict::Unknown { reason: "ptl tableau state limit reached".to_string() };
    };

    if let Some(init_state_idx) = find_accepting_run(&interner, &graph) {
        let model = extract_ptl_model(&interner, &graph.states[init_state_idx]);
        ProofVerdict::Counterexample { model }
    } else {
        ProofVerdict::Proved { backend: "ptl".to_string() }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum PtlNode {
    True,
    False,
    Atom(usize),
    NotAtom(usize),
    And(usize, usize),
    Or(usize, usize),
    Always(usize),
    Eventually(usize),
}

struct PtlInterner {
    nodes: Vec<PtlNode>,
    node_to_id: HashMap<PtlNode, usize>,
    atom_names: Vec<String>,
    atom_to_id: HashMap<String, usize>,
}

impl PtlInterner {
    fn new() -> Self {
        Self {
            nodes: Vec::new(),
            node_to_id: HashMap::new(),
            atom_names: Vec::new(),
            atom_to_id: HashMap::new(),
        }
    }

    fn intern(&mut self, node: PtlNode) -> usize {
        if let Some(&id) = self.node_to_id.get(&node) {
            return id;
        }
        let id = self.nodes.len();
        self.nodes.push(node.clone());
        self.node_to_id.insert(node, id);
        id
    }

    fn intern_atom(&mut self, name: &str) -> usize {
        if let Some(&id) = self.atom_to_id.get(name) {
            return id;
        }
        let id = self.atom_names.len();
        self.atom_names.push(name.to_string());
        self.atom_to_id.insert(name.to_string(), id);
        id
    }

    fn intern_nary(&mut self, items: &[Formula], positive: bool, as_and: bool) -> usize {
        if items.is_empty() {
            return self.intern(if as_and { PtlNode::True } else { PtlNode::False });
        }
        let mut acc = self.convert_to_nnf(&items[0], positive);
        for item in items.iter().skip(1) {
            let rhs = self.convert_to_nnf(item, positive);
            acc = if as_and {
                self.intern(PtlNode::And(acc, rhs))
            } else {
                self.intern(PtlNode::Or(acc, rhs))
            };
        }
        acc
    }

    fn convert_to_nnf(&mut self, formula: &Formula, positive: bool) -> usize {
        match formula {
            Formula::True => self.intern(if positive { PtlNode::True } else { PtlNode::False }),
            Formula::False => self.intern(if positive { PtlNode::False } else { PtlNode::True }),
            Formula::Atom(name) => {
                let atom_id = self.intern_atom(name);
                self.intern(if positive {
                    PtlNode::Atom(atom_id)
                } else {
                    PtlNode::NotAtom(atom_id)
                })
            }
            Formula::Not(inner) => self.convert_to_nnf(inner, !positive),
            Formula::And(items) => self.intern_nary(items, positive, positive),
            Formula::Or(items) => self.intern_nary(items, positive, !positive),
            Formula::Implies(lhs, rhs) => {
                let left = self.convert_to_nnf(lhs, !positive);
                let right = self.convert_to_nnf(rhs, positive);
                self.intern(if positive {
                    PtlNode::Or(left, right)
                } else {
                    PtlNode::And(left, right)
                })
            }
            Formula::Iff(lhs, rhs) => {
                let p_pos = self.convert_to_nnf(lhs, true);
                let q_pos = self.convert_to_nnf(rhs, true);
                let p_neg = self.convert_to_nnf(lhs, false);
                let q_neg = self.convert_to_nnf(rhs, false);
                let (left, right) = if positive {
                    (
                        self.intern(PtlNode::And(p_pos, q_pos)),
                        self.intern(PtlNode::And(p_neg, q_neg)),
                    )
                } else {
                    (
                        self.intern(PtlNode::And(p_pos, q_neg)),
                        self.intern(PtlNode::And(p_neg, q_pos)),
                    )
                };
                self.intern(PtlNode::Or(left, right))
            }
            Formula::Always(inner) => {
                let sub = self.convert_to_nnf(inner, positive);
                self.intern(if positive { PtlNode::Always(sub) } else { PtlNode::Eventually(sub) })
            }
            Formula::Eventually(inner) => {
                let sub = self.convert_to_nnf(inner, positive);
                self.intern(if positive { PtlNode::Eventually(sub) } else { PtlNode::Always(sub) })
            }
            _ => self.intern(PtlNode::False),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct TableauState {
    now: BTreeSet<usize>,
    next: BTreeSet<usize>,
}

struct TableauGraph {
    states: Vec<TableauState>,
    initial_states: Vec<usize>,
    edges: Vec<Vec<usize>>,
}

fn expand_seeds(interner: &PtlInterner, seeds: &[usize]) -> Vec<TableauState> {
    let mut results = Vec::new();
    let mut stack: Vec<(Vec<usize>, BTreeSet<usize>, BTreeSet<usize>)> =
        vec![(seeds.to_vec(), BTreeSet::new(), BTreeSet::new())];

    while let Some((mut todo, mut now, mut next)) = stack.pop() {
        let mut contradicted = false;
        while let Some(formula_id) = todo.pop() {
            if !now.insert(formula_id) {
                continue;
            }
            match interner.nodes[formula_id] {
                PtlNode::True => {}
                PtlNode::False => {
                    contradicted = true;
                    break;
                }
                PtlNode::Atom(atom_id) => {
                    if let Some(&neg_id) = interner.node_to_id.get(&PtlNode::NotAtom(atom_id))
                        && now.contains(&neg_id)
                    {
                        contradicted = true;
                        break;
                    }
                }
                PtlNode::NotAtom(atom_id) => {
                    if let Some(&pos_id) = interner.node_to_id.get(&PtlNode::Atom(atom_id))
                        && now.contains(&pos_id)
                    {
                        contradicted = true;
                        break;
                    }
                }
                PtlNode::And(lhs, rhs) => {
                    todo.push(lhs);
                    todo.push(rhs);
                }
                PtlNode::Or(lhs, rhs) => {
                    let mut right_todo = todo.clone();
                    right_todo.push(rhs);
                    stack.push((right_todo, now.clone(), next.clone()));
                    todo.push(lhs);
                }
                PtlNode::Always(inner) => {
                    next.insert(formula_id);
                    todo.push(inner);
                }
                PtlNode::Eventually(inner) => {
                    // Branch 1: defer <>inner to next state
                    let mut defer_next = next.clone();
                    defer_next.insert(formula_id);
                    stack.push((todo.clone(), now.clone(), defer_next));
                    // Branch 2: fulfill inner now
                    todo.push(inner);
                }
            }
        }
        if !contradicted {
            results.push(TableauState { now, next });
        }
    }

    results
}

fn build_tableau_graph(interner: &PtlInterner, initial_seeds: &[usize]) -> Option<TableauGraph> {
    let mut states: Vec<TableauState> = Vec::new();
    let mut state_to_id: HashMap<TableauState, usize> = HashMap::new();
    let mut edges: Vec<Vec<usize>> = Vec::new();
    let mut queue: VecDeque<usize> = VecDeque::new();
    let mut initial_states: Vec<usize> = Vec::new();

    for init_state in expand_seeds(interner, initial_seeds) {
        if let Some(&existing) = state_to_id.get(&init_state) {
            if !initial_states.contains(&existing) {
                initial_states.push(existing);
            }
        } else {
            if states.len() >= MAX_PTL_STATES {
                return None;
            }
            let id = states.len();
            states.push(init_state.clone());
            state_to_id.insert(init_state, id);
            edges.push(Vec::new());
            initial_states.push(id);
            queue.push_back(id);
        }
    }

    while let Some(state_id) = queue.pop_front() {
        let next_seeds: Vec<usize> = states[state_id].next.iter().copied().collect();
        let successors = expand_seeds(interner, &next_seeds);
        let mut succ_ids = Vec::new();
        for succ in successors {
            let succ_id = if let Some(&existing) = state_to_id.get(&succ) {
                existing
            } else {
                if states.len() >= MAX_PTL_STATES {
                    return None;
                }
                let id = states.len();
                states.push(succ.clone());
                state_to_id.insert(succ, id);
                edges.push(Vec::new());
                queue.push_back(id);
                id
            };
            if !succ_ids.contains(&succ_id) {
                succ_ids.push(succ_id);
            }
        }
        edges[state_id] = succ_ids;
    }

    Some(TableauGraph { states, initial_states, edges })
}

/// Emerson-Lei / Tarjan SCC fixpoint to check whether any initial state can reach
/// a non-trivial SCC where every `<>P` present in the SCC is fulfilled by `P` in the SCC.
fn find_accepting_run(interner: &PtlInterner, graph: &TableauGraph) -> Option<usize> {
    let num_states = graph.states.len();
    if num_states == 0 || graph.initial_states.is_empty() {
        return None;
    }

    let mut active = vec![true; num_states];
    let mut accepting_scc_nodes = vec![false; num_states];

    loop {
        let sccs = tarjan_sccs(graph, &active);
        let mut removed_any = false;
        accepting_scc_nodes.fill(false);

        for scc in sccs {
            let is_nontrivial =
                scc.len() > 1 || (scc.len() == 1 && graph.edges[scc[0]].contains(&scc[0]));
            if !is_nontrivial {
                continue;
            }

            let mut union_now: BTreeSet<usize> = BTreeSet::new();
            for &node in &scc {
                union_now.extend(graph.states[node].now.iter().copied());
            }

            let mut unfulfilled_eventualities: Vec<usize> = Vec::new();
            for &formula_id in &union_now {
                if let PtlNode::Eventually(inner) = interner.nodes[formula_id]
                    && !union_now.contains(&inner)
                {
                    unfulfilled_eventualities.push(formula_id);
                }
            }

            if unfulfilled_eventualities.is_empty() {
                for &node in &scc {
                    accepting_scc_nodes[node] = true;
                }
            } else {
                for &node in &scc {
                    if unfulfilled_eventualities
                        .iter()
                        .any(|ev| graph.states[node].now.contains(ev))
                    {
                        active[node] = false;
                        removed_any = true;
                    }
                }
            }
        }

        if !removed_any {
            break;
        }
    }

    // Check if any initial state can reach an accepting SCC node in the original graph
    for &init in &graph.initial_states {
        let mut visited = vec![false; num_states];
        let mut queue = VecDeque::new();
        visited[init] = true;
        queue.push_back(init);
        while let Some(curr) = queue.pop_front() {
            if accepting_scc_nodes[curr] {
                return Some(init);
            }
            for &next in &graph.edges[curr] {
                if !visited[next] {
                    visited[next] = true;
                    queue.push_back(next);
                }
            }
        }
    }

    None
}

fn tarjan_sccs(graph: &TableauGraph, active: &[bool]) -> Vec<Vec<usize>> {
    struct TarjanState<'a> {
        graph: &'a TableauGraph,
        active: &'a [bool],
        index: usize,
        indices: Vec<Option<usize>>,
        lowlink: Vec<usize>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        sccs: Vec<Vec<usize>>,
    }

    fn strongconnect(state: &mut TarjanState<'_>, node: usize) {
        state.indices[node] = Some(state.index);
        state.lowlink[node] = state.index;
        state.index += 1;
        state.stack.push(node);
        state.on_stack[node] = true;

        for &succ in &state.graph.edges[node] {
            if !state.active[succ] {
                continue;
            }
            if state.indices[succ].is_none() {
                strongconnect(state, succ);
                state.lowlink[node] = state.lowlink[node].min(state.lowlink[succ]);
            } else if state.on_stack[succ]
                && let Some(succ_idx) = state.indices[succ]
            {
                state.lowlink[node] = state.lowlink[node].min(succ_idx);
            }
        }

        if state.indices[node] == Some(state.lowlink[node]) {
            let mut component = Vec::new();
            while let Some(member) = state.stack.pop() {
                state.on_stack[member] = false;
                component.push(member);
                if member == node {
                    break;
                }
            }
            state.sccs.push(component);
        }
    }

    let num_states = graph.states.len();
    let mut state = TarjanState {
        graph,
        active,
        index: 0,
        indices: vec![None; num_states],
        lowlink: vec![0; num_states],
        on_stack: vec![false; num_states],
        stack: Vec::new(),
        sccs: Vec::new(),
    };

    for node in 0..num_states {
        if active[node] && state.indices[node].is_none() {
            strongconnect(&mut state, node);
        }
    }

    state.sccs
}

fn extract_ptl_model(interner: &PtlInterner, state: &TableauState) -> Model {
    let mut model = Model::new();
    for &formula_id in &state.now {
        match interner.nodes[formula_id] {
            PtlNode::Atom(atom_id) => {
                model.insert(interner.atom_names[atom_id].clone(), ModelValue::Bool(true));
            }
            PtlNode::NotAtom(atom_id) => {
                model.insert(interner.atom_names[atom_id].clone(), ModelValue::Bool(false));
            }
            _ => {}
        }
    }
    model
}
