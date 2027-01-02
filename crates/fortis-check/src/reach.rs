use super::*;
use std::collections::HashSet;

/// Call graph with local and transitive effect traces.
///
/// Vertices cover free functions, constructors (`Type.make`), methods
/// (`Type.method`), and nested functions (`name@file$offset`).
pub(crate) struct Graph {
    /// Direct effects produced by each vertex's own body.
    pub(crate) own: HashMap<
        String,
        Vec<(&'static str, Span, Option<EffectParamId>)>,
    >,
    /// Outgoing edges: `(callee_vertex, call_span, effect_substitution)`.
    pub(crate) calls: HashMap<String, Vec<(String, Span, EffectSubst)>>,
    /// Transitive effect trace visible when calling each vertex.
    pub(crate) trace: HashMap<String, BTreeSet<&'static str>>,
    /// Contract words (including implied guarantees) for each vertex.
    pub(crate) contracts: HashMap<String, Vec<&'static str>>,
    pub(crate) where_is: HashMap<String, (u32, bool)>,
    pub(crate) declared: HashMap<String, BTreeSet<&'static str>>,
    /// Declared positive effect boundary and `(E)` parameters for each vertex.
    pub(crate) decl_spec: HashMap<String, ContractSpec>,
    /// Effect parameter `(E)` substitutions indexed by call span (including calls
    /// in conditions and at module boundaries).
    pub(crate) substs: HashMap<(u32, u32, u32), EffectSubst>,
    /// Vertices that can reach an effect-parameter carrier along calls.
    reaches_var: HashSet<String>,
    /// Vertices that can reach a call into another file along calls.
    reaches_foreign: HashSet<String>,
}

/// Effects of a body, computed by [`Graph::reached`].
#[derive(Default)]
pub(crate) struct Reached {
    pub(crate) facts: BTreeSet<&'static str>,
    /// Effect parameters `(E)` whose effects the body has.
    pub(crate) params: BTreeSet<EffectParamId>,
    /// First call that uses a function value without a contract. Its effects
    /// are not in `facts`.
    pub(crate) uncontracted: Option<Span>,
    /// Callees from other files that need a list and have none.
    pub(crate) crossed: BTreeSet<String>,
}

impl Graph {
    fn foreign(&self, file: u32, callee: &str) -> bool {
        self.where_is
            .get(callee)
            .is_some_and(|(from, _)| *from != file)
    }

    fn public(&self, callee: &str) -> bool {
        self.where_is.get(callee).is_some_and(|(_, public)| *public)
    }

    fn carries(&self, callee: &str, word: &str) -> bool {
        self.contracts
            .get(callee)
            .is_some_and(|p| p.contains(&word))
    }

    /// Returns whether `callee` declares a positive effect boundary (`()`, `(io)`, or `(E)`).
    fn declares(&self, callee: &str) -> bool {
        self.decl_spec
            .get(callee)
            .is_some_and(|spec| spec.trace.is_some())
    }

    /// Returns whether a callee's `(E)` boundary proves `pure` or `no_alloc` after
    /// substitution. Carried contract words (`CARRIED`) are never proved by trace alone.
    fn boundary_proves(&self, callee: &str, word: &str) -> bool {
        (word == "pure" || word == "no_alloc")
            && self.decl_spec.get(callee).is_some_and(|spec| {
                spec.trace
                    .as_ref()
                    .is_some_and(|trace| !trace.vars.is_empty())
            })
    }

    /// Returns the `(E)` substitution recorded at span `at`, or an empty map.
    fn subst_at(&self, at: Span) -> EffectSubst {
        self.substs
            .get(&(at.file, at.start, at.end))
            .cloned()
            .unwrap_or_default()
    }

    /// Computes the facts reachable from a vertex after substituting call-edge `(E)`
    /// parameters, stopping at declared foreign boundaries.
    fn facts_of(
        &self,
        file: u32,
        callee: &str,
        subst: &EffectSubst,
    ) -> BTreeSet<&'static str> {
        let mut out = BTreeSet::new();
        let mut seen: Vec<(String, EffectSubst)> =
            vec![(callee.to_string(), subst.clone())];
        let mut cursor = 0;
        while cursor < seen.len() {
            let (vertex, cur) = seen[cursor].clone();
            cursor += 1;
            if self.foreign(file, &vertex) {
                if let Some(declared) = self.declared.get(&vertex) {
                    out.extend(declared.iter().copied());
                }
                if let Some(spec) = self.decl_spec.get(&vertex)
                    && spec.trace.is_some()
                {
                    let bound = spec.substituted(&cur).boundary();
                    out.extend(bound.facts());
                    if !bound.vars.is_empty() {
                        for fact in OBSERVABLE.iter().copied() {
                            if !spec.forbids(fact) {
                                out.insert(fact);
                            }
                        }
                    }
                }
                continue;
            }
            for (fact, _, condition) in
                self.own.get(&vertex).into_iter().flatten()
            {
                let active = match condition {
                    None => true,
                    Some(id) => var_gives(cur.get(id), fact),
                };
                if active {
                    out.insert(*fact);
                }
            }
            for (next, _, edge) in
                self.calls.get(&vertex).into_iter().flatten()
            {
                let state = (next.clone(), compose_for(&cur, next, edge));
                if !seen.contains(&state) {
                    seen.push(state);
                }
            }
        }
        out
    }

    /// Returns whether the call at `at` in `vertex` may have every effect: it
    /// reaches a function value whose type has no contract.
    fn any_effect(&self, file: u32, vertex: &str, at: Span) -> bool {
        self.calls.get(vertex).into_iter().flatten().any(
            |(callee, site, subst)| {
                let facts = || self.facts_of(file, callee, subst);
                *site == at && every_effect(facts().into_iter())
            },
        )
    }

    /// Collects what the body of `start` may do, with every effect parameter
    /// replaced by its value at the call. A callee from another file counts by
    /// its list, or by its body when `unlisted` names it.
    pub(crate) fn reached(&self, start: &str, unlisted: &[String]) -> Reached {
        let whole = |set: &EffectSet| {
            set.mask.contains(EffectMask::ALL_OBSERVABLE)
        };
        let mut out = Reached::default();
        let mut seen = vec![(start.to_string(), EffectSubst::new(), false)];
        let mut cursor = 0;
        while let Some((vertex, subst, listed)) = seen.get(cursor).cloned() {
            cursor += 1;
            if listed {
                out.facts
                    .extend(self.declared.get(&vertex).into_iter().flatten());
                if let Some(spec) = self.decl_spec.get(&vertex)
                    && spec.trace.is_some()
                {
                    let bound = spec.substituted(&subst).boundary();
                    if !whole(&bound) {
                        out.facts.extend(bound.facts());
                    }
                    out.params.extend(bound.vars);
                }
                continue;
            }
            let own = self.own.get(&vertex).map_or(&[][..], |own| own);
            for (fact, at, condition) in own {
                match condition.map(|id| (id, subst.get(&id))) {
                    None if any_effect_at(own, *at) => {
                        out.uncontracted = out.uncontracted.or(Some(*at));
                    }
                    None => {
                        out.facts.insert(*fact);
                    }
                    Some((id, None)) => {
                        out.params.insert(id);
                    }
                    Some((_, Some(set))) => {
                        if !whole(set) && set.facts().any(|f| f == *fact) {
                            out.facts.insert(*fact);
                        }
                        out.params.extend(set.vars.iter().copied());
                    }
                }
            }
            let file = self.where_is.get(&vertex).map(|(file, _)| *file);
            for (callee, at, edge) in
                self.calls.get(&vertex).into_iter().flatten()
            {
                if edge.values().any(whole) {
                    out.uncontracted = out.uncontracted.or(Some(*at));
                }
                let foreign = file.is_some_and(|f| self.foreign(f, callee));
                let open = foreign && unlisted.contains(callee);
                if open {
                    out.crossed.insert(callee.clone());
                }
                let next = (
                    callee.clone(),
                    compose_for(&subst, callee, edge),
                    foreign && !open,
                );
                if !seen.contains(&next) {
                    seen.push(next);
                }
            }
        }
        out
    }

    fn effects_from(
        &self,
        file: u32,
        callee: &str,
    ) -> Option<&BTreeSet<&'static str>> {
        if !self.foreign(file, callee) {
            self.trace.get(callee)
        } else if self.public(callee) {
            self.declared.get(callee)
        } else {
            None
        }
    }

    /// Returns public boundaries reachable from a body along with their composed `(E)` substitutions.
    fn boundaries<'a>(
        &'a self,
        file: u32,
        calls: impl IntoIterator<Item = (&'a str, Span, EffectSubst)>,
    ) -> Vec<(&'a str, Span, EffectSubst)> {
        let mut todo: std::collections::VecDeque<_> =
            calls.into_iter().collect();
        let mut seen = BTreeSet::new();
        let mut out = Vec::new();
        while let Some((callee, site, subst)) = todo.pop_front() {
            if self.foreign(file, callee) {
                if self.public(callee) {
                    out.push((callee, site, subst));
                }
            } else if self.reaches_foreign.contains(callee)
                && seen.insert(callee)
            {
                todo.extend(
                    self.calls
                        .get(callee)
                        .into_iter()
                        .flatten()
                        .map(|(next, _, edge)| {
                            (
                                next.as_str(),
                                site,
                                compose_for(&subst, next, edge),
                            )
                        }),
                );
            }
        }
        out
    }
}

/// Returns the vertices that can reach a goal through `calls`, goals included.
fn reaching<'a>(
    calls: &'a HashMap<String, Vec<(String, Span, EffectSubst)>>,
    goals: &'a HashSet<String>,
) -> HashSet<String> {
    let mut back: HashMap<&str, Vec<&str>> = HashMap::new();
    for (from, edges) in calls {
        for (to, _, _) in edges {
            back.entry(to.as_str()).or_default().push(from.as_str());
        }
    }
    let mut found: HashSet<&str> =
        goals.iter().map(String::as_str).collect();
    let mut queue: Vec<&str> = found.iter().copied().collect();
    let mut cursor = 0;
    while let Some(here) = queue.get(cursor).copied() {
        cursor += 1;
        for prev in back.get(here).into_iter().flatten() {
            if found.insert(prev) {
                queue.push(prev);
            }
        }
    }
    found.into_iter().map(str::to_string).collect()
}

fn every_effect(facts: impl Iterator<Item = &'static str>) -> bool {
    let facts: BTreeSet<_> = facts.collect();
    OBSERVABLE.iter().all(|word| facts.contains(word))
}

/// Returns whether the call at `at` in a body with direct effects `own` may
/// have every effect: its function value has a type without a contract, or
/// with an effect parameter.
pub(crate) fn any_effect_at(
    own: &[(&'static str, Span, Option<EffectParamId>)],
    at: Span,
) -> bool {
    every_effect(
        own.iter().filter(|(_, site, _)| *site == at).map(|(e, _, _)| *e),
    )
}

pub(crate) const NO_CONTRACT: &str = "any effect is possible here: the type of \
     the function value has no contract";

/// Explains a call that may have any effect. Such a call is reported once
/// instead of once for every effect.
fn explained(said: Diagnostic, vertex: &str, g: &Graph) -> Diagnostic {
    let said = match g.reached(vertex, &[]).uncontracted {
        Some(at) => said.with_place(at, NO_CONTRACT),
        None => said,
    };
    said.with_help(NAME_CONTRACT)
}

pub(crate) const NAME_CONTRACT: &str = "give the type of the function value a \
     contract, such as `(pure)`, or pass its effects on with an effect \
     parameter `(E)`";

pub(crate) fn observable(effects: &[(String, Span)]) -> BTreeSet<&'static str> {
    OBSERVABLE
        .iter()
        .copied()
        .filter(|e| effects.iter().any(|(name, _)| name == e))
        .collect()
}

/// Contract words that cannot be inferred from an execution trace alone (such as
/// `stateless` or reentrancy guarantees) and must be declared explicitly.
pub(crate) const CARRIED: [&str; 5] = [
    "stateless",
    "idempotent",
    "thread_safe",
    "parallel",
    "reentrant",
];

/// Lists every body in the program paired with its graph vertex key.
pub(crate) fn bodies(program: &Program) -> Vec<(String, &Block)> {
    let mut out: Vec<(String, &Block)> = program
        .functions
        .iter()
        .map(|f| (f.name.clone(), &f.body))
        .collect();
    for d in &program.types {
        if let Some(m) = &d.make {
            out.push((format!("{}.make", d.name), &m.body));
        }
        for m in &d.methods {
            out.push((format!("{}.{}", d.name, m.name), &m.body));
        }
    }
    for f in nested_functions(program) {
        out.push((nested_key(f), &f.body));
    }
    out
}

/// Resolves a call to its target graph vertex keys.
/// Dotted calls use the previously inferred receiver type so unrelated types
/// sharing a method name do not create false edges. Built-in methods have no vertex.
pub(crate) fn targets(
    call: &InferCall,
    program: &Program,
    receivers: &HashMap<(u32, u32, u32), Ty>,
) -> Vec<String> {
    if call.on_value {
        let key = (call.at.file, call.at.start, call.at.end);
        return match receivers.get(&key).map(Ty::behind) {
            Some(
                Ty::Data(name, _) | Ty::Cell(name) | Ty::Addr(name),
            )
                if program.types.iter().any(|d| {
                    d.name == *name
                        && d.methods.iter().any(|m| {
                            m.name == call.name
                        })
                }) =>
            {
                vec![format!("{name}.{}", call.name)]
            }
            _ => Vec::new(),
        };
    }
    if program.functions.iter().any(|f| f.name == call.name) {
        return vec![call.name.clone()];
    }
    if program
        .types
        .iter()
        .any(|d| d.name == call.name && d.make.is_some())
    {
        return vec![format!("{}.make", call.name)];
    }
    Vec::new()
}

/// Builds the effect call graph and iterates traces to a fixed point.
/// Terminates because effect sets grow monotonically within a finite catalog.
pub(crate) fn graph(
    program: &Program,
    panics: &[Span],
    cost: &cost::Cost,
    substs: &HashMap<(u32, u32, u32), EffectSubst>,
) -> Graph {
    let mut where_is = HashMap::new();
    let mut declared = HashMap::new();
    let mut decl_spec = HashMap::new();
    let mut signature =
        |name: String,
         at: Span,
         vis: Vis,
         spec: ContractSpec,
         effects: &[(String, Span)]| {
            let mut seen = observable(effects);
            if spec.has("pure") && seen.is_empty() {
                seen.insert("panic");
            }
            declared.insert(name.clone(), seen);
            decl_spec.insert(name.clone(), spec);
            where_is.insert(name, (at.file, vis.is_public()));
        };
    for f in &program.functions {
        let effects = declared_effects(f);
        signature(
            f.name.clone(),
            f.name_span,
            f.vis,
            ContractSpec::from_effects(
                f.effects.as_deref(),
                &effect_scope_around(program, f),
            ),
            effects,
        );
    }
    for f in nested_functions(program) {
        let effects = declared_effects(f);
        signature(
            nested_key(f),
            f.name_span,
            f.vis,
            ContractSpec::from_effects(
                f.effects.as_deref(),
                &effect_scope_around(program, f),
            ),
            effects,
        );
    }
    for d in &program.types {
        if let Some(m) = &d.make {
            let effects = m.effects.as_deref();
            signature(
                format!("{}.make", d.name),
                m.span,
                m.vis,
                ContractSpec::from_effects(effects, &[]),
                effects.unwrap_or(&[]),
            );
        }
        for m in &d.methods {
            let effects = m.effects.as_deref();
            signature(
                format!("{}.{}", d.name, m.name),
                m.name_span,
                m.vis,
                ContractSpec::from_effects(effects, &[]),
                effects.unwrap_or(&[]),
            );
        }
    }
    let all = bodies(program);
    let mut receivers = HashMap::new();
    let defaults: Vec<Block> = program
        .types
        .iter()
        .flat_map(|d| d.fields.iter())
        .filter_map(|f| f.default.clone())
        .map(|e| Block {
            id: NodeId::DUMMY,
            span: e.span,
            statements: vec![Stmt::Expr(e)],
            tail: false,
        })
        .collect();
    for body in all.iter().map(|(_, b)| *b).chain(defaults.iter()) {
        first_where(&body.statements, &mut |e| {
            if let ExprKind::MethodCall { base, .. } = &e.kind {
                receivers.insert(
                    (e.span.file, e.span.start, e.span.end),
                    cost.ty(base),
                );
            }
            if let ExprKind::Fn(f) = &e.kind {
                for c in &f.captures {
                    if c.copy
                        && let Some(ty) = cost.ty_id(c.id)
                    {
                        receivers.insert(
                            (c.span.file, c.span.start, c.span.end),
                            ty,
                        );
                    }
                }
            }
            None
        });
    }
    for f in &program.functions {
        for c in &f.requires {
            expr_where(c, &mut |e| {
                if let ExprKind::MethodCall { base, .. } = &e.kind {
                    receivers.insert(
                        (e.span.file, e.span.start, e.span.end),
                        cost.ty(base),
                    );
                }
                None
            });
        }
    }
    let mut own: HashMap<
        String,
        Vec<(&'static str, Span, Option<EffectParamId>)>,
    > = HashMap::new();
    let mut calls: HashMap<String, Vec<(String, Span, EffectSubst)>> =
        HashMap::new();
    let mut contracts: HashMap<String, Vec<&'static str>> =
        HashMap::new();
    let sub = |at: Span| {
        substs
            .get(&(at.file, at.start, at.end))
            .cloned()
            .unwrap_or_default()
    };
    for (name, body) in &all {
        own.insert(
            name.clone(),
            own_effects(body, cost, panics, program),
        );
        let mut found = Vec::new();
        collect_acts(&body.statements, &cost.resolution, &mut found);
        let mut edges: Vec<(String, Span, EffectSubst)> =
            call_edges(&found, program, &receivers)
                .into_iter()
                .map(|(to, at)| (to, at, sub(at)))
                .collect();
        for (d, site) in
            defaults_in(&body.statements, program, &cost.resolution)
        {
            let mut inner = Vec::new();
            collect_acts(&[Stmt::Expr(d.clone())], &cost.resolution, &mut inner);
            edges.extend(
                call_edges(&inner, program, &receivers)
                    .into_iter()
                    .map(|(to, at)| (to, site, sub(at))),
            );
        }
        calls.insert(name.clone(), edges);
        contracts.insert(name.clone(), Vec::new());
    }
    for f in &program.functions {
        if !f.requires.is_empty() {
            let entry = own.entry(f.name.clone()).or_default();
            if !entry.iter().any(|(e, _, _)| *e == "panic") {
                entry.push(("panic", f.requires[0].span, None));
            }
            let req_stmts: Vec<Stmt> =
                f.requires.iter().cloned().map(Stmt::Expr).collect();
            let mut found = Vec::new();
            collect_acts(&req_stmts, &cost.resolution, &mut found);
            let edges = calls.entry(f.name.clone()).or_default();
            edges.extend(
                call_edges(&found, program, &receivers)
                    .into_iter()
                    .map(|(to, at)| (to, at, sub(at))),
            );
            for (d, site) in
                defaults_in(&req_stmts, program, &cost.resolution)
            {
                let mut inner = Vec::new();
                collect_acts(&[Stmt::Expr(d.clone())], &cost.resolution, &mut inner);
                edges.extend(
                    call_edges(&inner, program, &receivers)
                        .into_iter()
                        .map(|(to, at)| (to, site, sub(at))),
                );
            }
        }
        contracts.insert(f.name.clone(), contract_words_of(f));
    }
    for f in signed_bodies(program) {
        contracts.insert(f.name.clone(), contract_words_of(&f));
    }
    for f in nested_functions(program) {
        contracts.insert(nested_key(f), contract_words_of(f));
    }

    let trace = own
        .iter()
        .map(|(name, effects)| {
            (
                name.clone(),
                effects
                    .iter()
                    .filter(|(_, _, condition)| condition.is_none())
                    .map(|(e, _, _)| *e)
                    .collect(),
            )
        })
        .collect();
    let mut var_goals = HashSet::new();
    for (name, effects) in &own {
        if effects.iter().any(|(_, _, condition)| condition.is_some()) {
            var_goals.insert(name.clone());
        }
    }
    for (name, spec) in &decl_spec {
        if spec
            .trace
            .as_ref()
            .is_some_and(|trace| !trace.vars.is_empty())
        {
            var_goals.insert(name.clone());
        }
    }
    let reaches_var = reaching(&calls, &var_goals);
    let mut foreign_goals = HashSet::new();
    for (from, edges) in &calls {
        let here = where_is.get(from).map(|(file, _)| *file);
        for (to, _, _) in edges {
            let there = where_is.get(to).map(|(file, _)| *file);
            if here.is_none() || there.is_none() || here != there {
                foreign_goals.insert(from.clone());
                break;
            }
        }
    }
    let reaches_foreign = reaching(&calls, &foreign_goals);
    let mut graph = Graph {
        own,
        calls,
        trace,
        contracts,
        where_is,
        declared,
        decl_spec,
        substs: substs.clone(),
        reaches_var,
        reaches_foreign,
    };

    loop {
        let mut changed = false;
        for (name, _) in &all {
            let file = graph.where_is[name].0;
            let mut gained = BTreeSet::new();
            for (callee, _, _) in &graph.calls[name] {
                if let Some(t) = graph.effects_from(file, callee) {
                    gained.extend(t.iter().copied());
                }
            }
            let mine = graph.trace.get_mut(name).unwrap();
            for e in gained {
                changed |= mine.insert(e);
            }
        }
        if !changed {
            return graph;
        }
    }
}

/// Finds the shortest path from `start` to a vertex producing a fact (using BFS
/// so diagnostic chains stay as short as possible).
pub(crate) fn path_to(
    start: &str,
    fact: &str,
    g: &Graph,
) -> Option<(Vec<String>, Span)> {
    let mut seen: Vec<String> = vec![start.to_string()];
    let mut came: HashMap<String, (String, Span)> = HashMap::new();
    let mut cursor = 0;
    while cursor < seen.len() {
        let here = seen[cursor].clone();
        cursor += 1;
        let foreign = g.foreign(g.where_is[start].0, &here);
        let born = if foreign {
            g.public(&here)
                && g.declared
                    .get(&here)
                    .is_some_and(|e| e.contains(fact))
        } else {
            g.own.get(&here).is_some_and(|o| {
                o.iter()
                    .any(|(e, _, cond)| *e == fact && cond.is_none())
            })
        };
        if here != start && born {
            return Some(walked(&came, start, &here));
        }
        if foreign {
            continue;
        }
        for (callee, at, _) in
            g.calls.get(&here).into_iter().flatten()
        {
            if seen.iter().any(|n| n == callee) {
                continue;
            }
            came.insert(callee.clone(), (here.clone(), *at));
            seen.push(callee.clone());
        }
    }
    None
}

/// Reconstructs a call path from a BFS predecessor map.
pub(crate) fn walked(
    came: &HashMap<String, (String, Span)>,
    start: &str,
    here: &str,
) -> (Vec<String>, Span) {
    let mut path = vec![here.to_string()];
    let mut hop = here.to_string();
    let mut first = came[here].1;
    while let Some((prev, span)) = came.get(&hop) {
        path.push(prev.clone());
        if prev == start {
            first = *span;
        }
        hop = prev.clone();
    }
    path.reverse();
    (path, first)
}

/// Composes an outgoing edge's `(E)` substitution with the caller's substitution.
/// Nested and anonymous functions inherit their enclosing `(E)` scope.
pub(crate) fn compose_for(
    caller: &EffectSubst,
    next: &str,
    edge: &EffectSubst,
) -> EffectSubst {
    let mut out = match is_nested_vertex(next) {
        true => caller.clone(),
        false => EffectSubst::new(),
    };
    for (id, set) in edge {
        out.insert(*id, set.substituted(caller));
    }
    out
}

/// Returns whether an effect symbol may produce `fact` (unresolved symbols are
/// conservatively assumed capable of producing any non-forbidden fact).
pub(crate) fn var_gives(set: Option<&EffectSet>, fact: &str) -> bool {
    match set {
        None => true,
        Some(set) => {
            !set.vars.is_empty()
                || contracts::effect_bit(fact)
                    .is_some_and(|bit| set.mask.contains(bit))
        }
    }
}

/// Constructs an `EffectSet` representing an unsubstituted effect parameter `(E)`.
pub(crate) fn sym_set(id: EffectParamId) -> EffectSet {
    EffectSet {
        mask: EffectMask::EMPTY,
        vars: std::iter::once(id).collect(),
        ..EffectSet::default()
    }
}

/// Finds the shortest path to a fact introduced via an `(E)` symbol that violates
/// `violates`, tracking `(vertex, substitution)` pairs as BFS states.
pub(crate) fn path_to_var_from(
    start: &str,
    start_subst: EffectSubst,
    fact: &str,
    g: &Graph,
    violates: impl Fn(&EffectSet) -> bool,
) -> Option<(Vec<String>, Span)> {
    type State = (String, EffectSubst);
    if !g.reaches_var.contains(start) {
        return None;
    }
    let root = (start.to_string(), start_subst);
    let mut seen: Vec<State> = vec![root.clone()];
    let mut came: std::collections::BTreeMap<State, (State, Span)> =
        std::collections::BTreeMap::new();
    let mut cursor = 0;
    let start_file = g.where_is[start].0;
    while cursor < seen.len() {
        let here = seen[cursor].clone();
        cursor += 1;
        let (vertex, subst) = &here;
        let foreign = g.foreign(start_file, vertex);
        let hits = |id: EffectParamId| {
            var_gives(subst.get(&id), fact)
                && violates(
                    &subst.get(&id).cloned().unwrap_or_else(|| sym_set(id)),
                )
        };
        let born = if foreign {
            g.public(vertex)
                && g.decl_spec.get(vertex).is_some_and(|spec| {
                    !spec.forbids(fact)
                        && spec.trace.as_ref().is_some_and(|trace| {
                            trace.vars.iter().any(|id| hits(*id))
                        })
                })
        } else {
            g.own.get(vertex).is_some_and(|own| {
                own.iter().any(|(e, _, cond)| {
                    *e == fact && cond.is_some_and(hits)
                })
            })
        };
        if vertex != start && born {
            let mut path = vec![vertex.clone()];
            let mut hop = here.clone();
            let mut first = came[&here].1;
            while let Some((prev, span)) = came.get(&hop) {
                path.push(prev.0.clone());
                if prev.0 == start {
                    first = *span;
                }
                hop = prev.clone();
            }
            path.reverse();
            return Some((path, first));
        }
        if foreign {
            continue;
        }
        for (callee, at, edge) in
            g.calls.get(vertex).into_iter().flatten()
        {
            if !g.reaches_var.contains(callee) {
                continue;
            }
            let next = (callee.clone(), compose_for(subst, callee, edge));
            if next == root || came.contains_key(&next) {
                continue;
            }
            came.insert(next.clone(), (here.clone(), *at));
            seen.push(next);
        }
    }
    None
}

/// Returns whether declared effect words and positive boundary allow `fact`.
pub(crate) fn allowed(spec: &ContractSpec, words: &[&str], fact: &str) -> bool {
    words.iter().any(|word| covers(word, fact))
        && match spec.trace.as_ref() {
            None => true,
            Some(_) => spec.boundary().facts().any(|known| known == fact),
        }
}

/// Returns whether a declared boundary covers a substituted `EffectSet`.
pub(crate) fn set_covered_by(
    spec: &ContractSpec,
    words: &[&str],
    fact: &str,
    set: &EffectSet,
) -> bool {
    let Some(trace) = spec.trace.as_ref() else {
        return true;
    };
    let concrete = contracts::effect_bit(fact)
        .is_some_and(|bit| set.mask.contains(bit));
    if concrete && !allowed(spec, words, fact) {
        return false;
    }
    set.vars.is_subset(&trace.vars)
}

/// Formats declared effect words and symbols as written (`()` for an empty list).
pub(crate) fn shown_declared(f: &Function, words: &[&str]) -> String {
    let mut parts: Vec<String> =
        words.iter().map(|w| (*w).to_string()).collect();
    for (name, _) in declared_effects(f) {
        if !OBSERVABLE.contains(&name.as_str())
            && !CONTRACT_WORDS.iter().any(|(w, _)| w == name)
        {
            parts.push(format!("({name})"));
        }
    }
    match parts.is_empty() {
        true => "()".to_string(),
        false => parts.join(", "),
    }
}

/// Formats the diagnostic notes showing the call path and source of an effect fact.
pub(crate) fn path_notes(
    g: &Graph,
    file: u32,
    fact: &str,
    path: &[String],
) -> (String, String) {
    let born = path.last().cloned().unwrap_or_default();
    let source = match g.foreign(file, &born) {
        true => format!(
            "`{fact}` is declared by `{}`",
            vertex_shown(&born)
        ),
        false => format!("`{fact}` comes from \
                          `{}`", vertex_shown(&born)),
    };
    (format!("path: {}", shown_path(path)), source)
}

/// Checks facts reaching `f` from `(E)` parameters across call edges.
pub(crate) fn check_var_reach(f: &Function, g: &Graph, sink: &mut Sink) {
    let name = f.name.as_str();
    if !g.where_is.contains_key(name) {
        return;
    }
    let spec = match g.decl_spec.get(name) {
        Some(spec) => spec.clone(),
        None => return,
    };
    let declared: Vec<&str> = declared_effects(f)
        .iter()
        .map(|(word, _)| word.as_str())
        .filter(|word| OBSERVABLE.contains(word))
        .collect();
    let words = contract_words_of(f);
    let own = g.own.get(name);
    let trace = g.trace.get(name);
    let file = f.name_span.file;
    let mut whole: Vec<Span> = Vec::new();
    for fact in OBSERVABLE.iter().copied() {
        if own.is_some_and(|o| {
            o.iter().any(|(e, _, condition)| {
                *e == fact && condition.is_none()
            })
        }) {
            continue;
        }
        let traced = trace.is_some_and(|t| t.contains(fact));
        if let Some(contract_word) = blamed(&words, fact) {
            if traced {
                continue;
            }
            let Some((path, at)) = path_to_var_from(
                name,
                EffectSubst::new(),
                fact,
                g,
                |_| true,
            ) else {
                continue;
            };
            let any = g.any_effect(file, name, at);
            if any && whole.contains(&at) {
                continue;
            }
            let (shown, source) = path_notes(g, file, fact, &path);
            let said =
                Diagnostic::error(codes::E6002, broken(contract_word), at)
                    .with_note(shown);
            if any {
                whole.push(at);
                sink.push(explained(said, name, g));
            } else {
                sink.push(said.with_note(source));
            }
            continue;
        }
        if spec.trace.is_none()
            || traced && !allowed(&spec, &declared, fact)
        {
            continue;
        }
        let Some((path, at)) = path_to_var_from(
            name,
            EffectSubst::new(),
            fact,
            g,
            |set| !set_covered_by(&spec, &declared, fact, set),
        ) else {
            continue;
        };
        let any = g.any_effect(file, name, at);
        if any && whole.contains(&at) {
            continue;
        }
        let (shown, _) = path_notes(g, file, fact, &path);
        let title = undeclared(fact, any);
        let said = Diagnostic::error(codes::E6001, title, at)
            .with_note(format!(
                "declared: {}",
                shown_declared(f, &declared)
            ))
            .with_note(shown);
        if any {
            whole.push(at);
            sink.push(explained(said, name, g));
        } else {
            sink.push(said);
        }
    }
}

pub(crate) fn undeclared(fact: &str, any: bool) -> String {
    if any {
        "this call may have any effect".to_string()
    } else {
        format!("effect `{fact}` is not declared")
    }
}

/// Effect-parameter `(E)` scopes for graph vertices are stored in `decl_spec`.

/// Checks that `atomic` transactions do not trigger irreversible side effects
/// through callees (`print`, `post`, `ask`, `drain`). Deferred `emit` messages
/// fire only after commit and are excluded.
pub(crate) fn check_transactions(
    program: &Program,
    g: &Graph,
    cost: &cost::Cost,
    sink: &mut Sink,
) {
    for d in &program.types {
        for m in d.methods.iter().filter(|m| m.atomic) {
            let name = format!("{}.{}", d.name, m.name);
            let mut letters = Vec::new();
            emits_in(&m.body.statements, &mut letters);
            first_where(
                &m.body.statements,
                &mut |e| {
                    if cost
                        .callback(e)
                        .is_some_and(|sig| !sig.has("pure"))
                    {
                        sink.push(
                            Diagnostic::error(
                                codes::E6007,
                                "not allowed in a transaction: a call \
                                 of a function value lacks `pure`",
                                e.span,
                            )
                            .with_note(
                                "a rollback cannot undo a trace it \
                                 did not see",
                            )
                            .with_note(
                                "mark the function `(pure)` or call it \
                                 outside the transaction",
                            ),
                        );
                    }
                    None
                },
            );
            let default_trace = defaults_in(
                &m.body.statements,
                program,
                &cost.resolution,
            )
            .into_iter()
                .find_map(|(d, site)| {
                    transaction_default_issue(d, cost)
                        .map(|what| (site, what))
                });
            if let Some((at, what)) = default_trace {
                let mut diag = Diagnostic::error(
                    codes::E6007,
                    format!("not allowed in a transaction: {what}"),
                    at,
                )
                .with_note(
                    "a rollback cannot undo a trace it did not \
                     see",
                );
                if what == "a call of a function value lacks `pure`" {
                    diag = diag.with_note(
                        "mark the function `(pure)` or call it \
                         outside the transaction",
                    );
                }
                sink.push(diag);
            }
            let file = m.name_span.file;
            let edges = || {
                g.calls
                    .get(&name)
                    .into_iter()
                    .flatten()
                    .filter(|(_, at, _)| !letters.contains(at))
            };
            let forbidden =
                ["io", "conc", "wait", "ffi", "hw", "asm", "nondet"];
            let foreign = g.boundaries(
                file,
                edges().map(|(callee, at, subst)| {
                    (callee.as_str(), *at, subst.clone())
                }),
            );
            if let Some((callee, at, _)) =
                foreign.iter().find(|(callee, _, _)| {
                    !g.declares(callee) && !g.carries(callee, "pure")
                })
            {
                sink.push(
                    Diagnostic::error(
                        codes::E6007,
                        "not allowed in a transaction: a foreign call \
                         lacks an effect declaration",
                        *at,
                    )
                    .with_note(format!(
                        "`{}` must declare \
                                        `pure` or its effects",
                        vertex_shown(callee)
                    )),
                );
                continue;
            }
            let found = edges().find_map(|(callee, at, subst)| {
                let facts = g.facts_of(file, callee, subst);
                let fact = forbidden
                    .iter()
                    .find(|fact| facts.contains(*fact))?;
                let rest = match g.foreign(file, callee) {
                    true => vec![callee.clone()],
                    false => tail(callee, subst, fact, g),
                };
                Some((rest, *at, *fact))
            });
            let Some((rest, at, fact)) = found else {
                continue;
            };
            let mut path = vec![name.to_string()];
            path.extend(rest);
            let (shown, source) = path_notes(g, file, fact, &path);
            let mut said = Diagnostic::error(
                codes::E6007,
                "not allowed in a transaction: a call leaves a trace",
                at,
            )
            .with_note(shown)
            .with_note(source);
            if fact == "io" {
                said = said.with_note(
                    "there is nothing to roll this back with; a \
                     message can be deferred to the end of the \
                     transaction with `emit`",
                );
            }
            sink.push(said);
        }
    }
}

/// Returns the call path from `callee` to the vertex producing a fact.
pub(crate) fn tail(
    callee: &str,
    subst: &EffectSubst,
    fact: &str,
    g: &Graph,
) -> Vec<String> {
    let here = vec![callee.to_string()];
    if g.own.get(callee).is_some_and(|own| {
        own.iter().any(|(e, _, cond)| {
            *e == fact
                && cond.is_none_or(|id| var_gives(subst.get(&id), fact))
        })
    }) {
        return here;
    }
    path_to(callee, fact, g)
        .or_else(|| {
            path_to_var_from(callee, subst.clone(), fact, g, |_| true)
        })
        .map(|(path, _)| path)
        .unwrap_or(here)
}

/// Returns any disallowed operation inside a field default evaluated in an `atomic` block.
pub(crate) fn transaction_default_issue(
    d: &Expr,
    cost: &cost::Cost,
) -> Option<&'static str> {
    let stmts = [Stmt::Expr(d.clone())];
    let mut issue = None;
    walk_body(&stmts, &mut |node| {
        if issue.is_some() {
            return None;
        }
        issue = match node {
            BodyNode::Stmt(Stmt::Post(_)) => Some("`post`"),
            BodyNode::Stmt(Stmt::Drain(_)) => Some("`drain`"),
            BodyNode::Expr(e)
                if matches!(e.kind, ExprKind::Ask(_)) =>
            {
                Some("`ask`")
            }
            BodyNode::Expr(e)
                if matches!(e.kind, ExprKind::Create { .. }) =>
            {
                Some("`create`")
            }
            BodyNode::Expr(e) if printing(e).is_some() => Some("an I/O call"),
            BodyNode::Expr(e) if nondeterministic(e).is_some() => {
                Some("a nondeterministic call")
            }
            BodyNode::Expr(e)
                if cost
                    .callback(e)
                    .is_some_and(|sig| !sig.has("pure")) =>
            {
                Some("a call of a function value lacks `pure`")
            }
            _ => None,
        };
        None
    });
    issue
}

/// Collects spans of `emit` statements inside an `atomic` body.
pub(crate) fn emits_in(statements: &[Stmt], out: &mut Vec<Span>) {
    walk_body(statements, &mut |node| {
        if let BodyNode::Stmt(Stmt::Emit(e)) = node {
            out.push(e.span);
        }
        None
    });
}

const SORT_KEY: &str = "a sort key";

/// Checks that `.when` predicate blocks are pure (no printing, writes, or allocation),
/// including transitive effects of called functions, because rejected values are dropped.
pub(crate) fn check_conditions(
    program: &Program,
    cost: &cost::Cost,
    panics: &[Span],
    g: &Graph,
    writes: &write_analysis::WriteAnalysis,
    resolution: &Resolution,
    functions: &HashMap<&str, Signature>,
    types: &HashMap<String, TypeInfo>,
    sink: &mut Sink,
) {
    enum ConditionKind<'a> {
        When(String, &'a InlineBlock),
        Requires(&'a Function, &'a Expr),
        Sort(String, &'a Expr, Option<fortis_tree::BindingId>),
    }

    let mut conditions: Vec<(&str, Block, ConditionKind<'_>)> = Vec::new();
    for (body_name, body) in bodies(program) {
        first_where(&body.statements, &mut |e| {
            if let ExprKind::ChainCall {
                op: ChainOp::When,
                block,
                ..
            } = &e.kind
            {
                conditions.push((
                    "`.when`",
                    block.body.clone(),
                    ConditionKind::When(body_name.clone(), block),
                ));
            }
            if let ExprKind::SearchCall {
                op: SearchOp::Sort | SearchOp::SortDescending,
                head,
                ..
            } = &e.kind
                && let SearchHead::Bind {
                    pattern: fortis_tree::Pattern::Bind { name, span, .. },
                    cond,
                    ..
                } = &**head
            {
                let local = resolution.declared_at(*span, name);
                conditions.push((
                    SORT_KEY,
                    Block {
                        id: NodeId::DUMMY,
                        span: cond.span,
                        statements: vec![Stmt::Expr((**cond).clone())],
                        tail: true,
                    },
                    ConditionKind::Sort(body_name.clone(), cond, local),
                ));
            }
            None
        });
    }
    for f in &program.functions {
        for c in &f.requires {
            took_argument(program, c, f, cost, sink);
            conditions.push((
                "`requires`",
                Block {
                    id: NodeId::DUMMY,
                    span: c.span,
                    statements: vec![Stmt::Expr(c.clone())],
                    tail: true,
                },
                ConditionKind::Requires(f, c),
            ));
        }
    }
    let refuse = |sink: &mut Sink, word: &str, at: Span, why: String| {
        let key = word == SORT_KEY;
        sink.push(
            Diagnostic::error(
                codes::E6002,
                if key {
                    format!("{word} must be pure and allocate nothing")
                } else {
                    format!("the condition of {word} must be pure")
                },
                at,
            )
            .with_note(why)
            .with_note(if key {
                "a sort key is computed again at every comparison"
            } else {
                "a condition only answers yes or no: act on the \
                 value after the check"
            }),
        );
    };
    for (word, body, kind) in &conditions {
        let own = own_effects(body, cost, panics, program);
        let found = own.iter().find(|(f, _, _)| *f != "panic");
        if let Some((fact, at, _)) = found {
            let said = format!("here it has effect `{fact}`");
            refuse(sink, word, *at, said);
            continue;
        }
        let write_hit = match kind {
            ConditionKind::When(enclosing, block) => writes.when_write(
                enclosing,
                block,
                cost,
                resolution,
                functions,
                types,
            ),
            ConditionKind::Requires(f, c) => writes.requires_write(
                f,
                c,
                cost,
                resolution,
                functions,
                types,
            ),
            ConditionKind::Sort(enclosing, key, local) => writes.key_write(
                enclosing,
                key,
                *local,
                cost,
                resolution,
                functions,
                types,
            ),
        };
        if let Some((at, callee)) = write_hit {
            let why = match callee {
                Some(name) => format!("`{name}` has effect `{WRITE}`"),
                None => format!("here it has effect `{WRITE}`"),
            };
            refuse(sink, word, at, why);
            continue;
        }
        let defaults =
            defaults_in(&body.statements, program, &cost.resolution);
        let mut receivers = HashMap::new();
        let mut record_receiver = |e: &Expr| {
            if let ExprKind::MethodCall { base, .. } = &e.kind {
                receivers.insert(
                    (e.span.file, e.span.start, e.span.end),
                    cost.ty(base),
                );
            }
        };
        first_where(&body.statements, &mut |e| {
            record_receiver(e);
            None
        });
        for (d, _) in &defaults {
            expr_where(d, &mut |e| {
                record_receiver(e);
                None
            });
        }
        let mut acts = Vec::new();
        collect_acts(&body.statements, &cost.resolution, &mut acts);
        let file = body.span.file;
        let mut calls: Vec<(String, Span, EffectSubst)> =
            call_edges(&acts, program, &receivers)
                .into_iter()
                .map(|(callee, at)| {
                    let subst = g.subst_at(at);
                    (callee, at, subst)
                })
                .collect();
        for (d, site) in &defaults {
            let mut inner = Vec::new();
            collect_acts(
                &[Stmt::Expr((*d).clone())],
                &cost.resolution,
                &mut inner,
            );
            for (callee, at) in
                call_edges(&inner, program, &receivers)
            {
                calls.push((callee, *site, g.subst_at(at)));
            }
        }
        let called = calls.iter().find_map(|(callee, at, subst)| {
            let facts = g.facts_of(file, callee, subst);
            let fact = facts.iter().find(|fact| **fact != "panic")?;
            // `io` covers other effects; name the one that is written.
            let fact = if facts.contains("io") { "io" } else { *fact };
            Some((callee, fact, *at))
        });
        if let Some((callee, fact, at)) = called {
            refuse(
                sink,
                word,
                at,
                format!(
                    "`{}` has effect `{fact}`",
                    vertex_shown(callee)
                ),
            );
        } else if let Some((callee, at, _)) = g
            .boundaries(
                file,
                calls.iter().map(|(name, at, subst)| {
                    (name.as_str(), *at, subst.clone())
                }),
            )
            .into_iter()
            .find(|(callee, _, _)| {
                !g.declares(callee) && !g.carries(callee, "pure")
            })
        {
            sink.push(lacks_contract(callee, "pure", at));
        }
    }
}

/// Checks that a `requires ...` precondition does not move ownership out of any
/// parameter (directly, via field/element access, unwrapping `~T`, or `.then`),
/// since parameters must remain intact for the function body.
pub(crate) fn took_argument(
    program: &Program,
    c: &Expr,
    f: &Function,
    cost: &cost::Cost,
    sink: &mut Sink,
) {
    let params: Vec<&str> =
        f.params.iter().map(|p| p.name.as_str()).collect();
    let takes = |e: &Expr| {
        takes_type(program, &cost.ty(e))
            && root_param(e, &params, cost).is_some()
    };
    expr_where(c, &mut |e| {
        let taken = match &e.kind {
            ExprKind::Call { args, .. }
            | ExprKind::CallValue { args, .. }
            | ExprKind::Create { args, .. } => {
                args.iter().find(|a| takes(a))
            }
            ExprKind::MethodCall {
                base,
                name,
                args,
                ..
            } => {
                if name == "has"
                    && args.len() == 1
                    && matches!(cost.ty(base).behind(), Ty::Map(..))
                {
                    None
                } else {
                    args.iter().find(|a| takes(a))
                }
            }
            ExprKind::ListLit(items) => {
                items.iter().find(|a| takes(a))
            }
            ExprKind::StructLit { fields, .. }
            | ExprKind::VariantLit { fields, .. } => {
                fields.iter().map(|(_, _, a)| a).find(|a| takes(a))
            }
            ExprKind::ChainCall {
                base,
                op: ChainOp::Then,
                ..
            } => takes(base).then_some(&**base),
            _ => None,
        };
        let Some(a) = taken else {
            return None;
        };
        let n = root_param(a, &params, cost).expect("found above");
        sink.push(
            Diagnostic::error(
                codes::E6019,
                format!("the condition of `requires` takes `{n}`"),
                a.span,
            )
            .with_note(
                "the argument goes to the call after the \
                 check and must stay whole",
            )
            .with_help(
                "inspect a property directly, such as \
                 `.len() > 0`, or move the check into the body \
                 with `.when`",
            ),
        );
        None
    });
}

/// Returns whether passing a value of `ty` transfers ownership (moving structs
/// only when they carry owned memory; scalars, references, and pointers copy).
pub(crate) fn takes_type(program: &Program, ty: &Ty) -> bool {
    match ty {
        Ty::Str | Ty::List(_) | Ty::Map(..) | Ty::Cell(_) => true,
        Ty::Optional(inner, faults) => {
            takes_type(program, inner)
                || faults.types().any(|t| takes_type(program, t))
        }
        Ty::Data(..) | Ty::Enum(_) => owns_memory(program, ty),
        _ => false,
    }
}

/// Extracts the root parameter identifier behind a place or optional unwrap.
pub(crate) fn root_param<'a>(
    e: &'a Expr,
    params: &[&str],
    cost: &cost::Cost,
) -> Option<&'a str> {
    match &e.kind {
        ExprKind::Name(n) if params.contains(&n.as_str()) => Some(n),
        ExprKind::Member { base, .. }
        | ExprKind::Index { base, .. } => root_param(base, params, cost),
        ExprKind::Try { base, .. } => root_param(base, params, cost),
        ExprKind::MethodCall { base, name, .. }
            if matches!(name.as_str(), "or" | "or_stop")
                && matches!(cost.ty(base).behind(), Ty::Optional(..)) =>
        {
            root_param(base, params, cost)
        }
        ExprKind::ChainCall {
            base,
            op: ChainOp::OrElse,
            ..
        } if matches!(cost.ty(base).behind(), Ty::Optional(..)) => {
            root_param(base, params, cost)
        }
        _ => None,
    }
}

pub(crate) fn check_reach(f: &Function, g: &Graph, sink: &mut Sink) {
    let name = f.name.as_str();
    check_module_contracts(f, g, sink);
    check_var_reach(f, g, sink);
    let (Some(trace), Some(own)) =
        (g.trace.get(name), g.own.get(name))
    else {
        return;
    };
    let mine: Vec<&str> = own.iter().filter(|(_, _, c)| c.is_none())
        .map(|(e, _, _)| *e).collect();
    let borrowed: Vec<&str> = trace
        .iter()
        .filter(|e| !mine.contains(*e))
        .copied()
        .collect();

    let contracts = contract_words_of(f);
    let file = f.name_span.file;
    let mut whole: Vec<Span> = Vec::new();
    for fact in &borrowed {
        let Some(contract_word) = blamed(&contracts, fact) else {
            continue;
        };
        let Some((path, at)) = path_to(name, fact, g) else {
            continue;
        };
        let any = g.any_effect(file, name, at);
        if any && whole.contains(&at) {
            continue;
        }
        let (shown, source) = path_notes(g, file, fact, &path);
        let said =
            Diagnostic::error(codes::E6002, broken(contract_word), at)
                .with_note(shown);
        if any {
            whole.push(at);
            sink.push(explained(said, name, g));
        } else {
            sink.push(said.with_note(source));
        }
    }

    let declared: Vec<&str> = declared_effects(f)
        .iter()
        .map(|(name, _)| name.as_str())
        .filter(|name| OBSERVABLE.contains(name))
        .collect();
    let spec = g.decl_spec.get(name).cloned().unwrap_or_default();
    for fact in &borrowed {
        if !OBSERVABLE.contains(fact)
            || spec.trace.is_none()
            || allowed(&spec, &declared, fact)
        {
            continue;
        }
        let Some((path, at)) = path_to(name, fact, g) else {
            continue;
        };
        let any = g.any_effect(file, name, at);
        if any && whole.contains(&at) {
            continue;
        }
        let (shown, _) = path_notes(g, file, fact, &path);
        let title = undeclared(fact, any);
        let said = Diagnostic::error(codes::E6001, title, at)
            .with_note(format!(
                "declared: {}",
                shown_declared(f, &declared)
            ))
            .with_note(shown);
        if any {
            whole.push(at);
            sink.push(explained(said, name, g));
        } else {
            sink.push(said);
        }
    }

    for contract_word in &contracts {
        if !CARRIED.contains(contract_word) {
            continue;
        }
        for (callee, at, _) in
            g.calls.get(name).into_iter().flatten()
        {
            if !g.foreign(f.name_span.file, callee)
                && !g.carries(callee, contract_word)
            {
                sink.push(lacks_contract(callee, contract_word, *at));
            }
        }
    }
}

pub(crate) fn lacks_contract(callee: &str, word: &str, at: Span) -> Diagnostic {
    Diagnostic::error(
        codes::E6005,
        format!("callee lacks contract `{word}`"),
        at,
    )
    .with_note(format!(
        "`{}` must declare the contract in its signature",
        vertex_shown(callee)
    ))
}

pub(crate) fn check_module_contracts(f: &Function, g: &Graph, sink: &mut Sink) {
    let words = contract_words_of(f);
    let effects = observable(declared_effects(f));
    let bounded = g.declares(&f.name);
    if words.is_empty() && !bounded {
        return;
    }
    let calls = g.calls.get(&f.name).into_iter().flatten()
        .map(|(callee, at, subst)| {
            (callee.as_str(), *at, subst.clone())
        });
    for (callee, at, _) in g.boundaries(f.name_span.file, calls) {
        let declared = &g.declared[callee];
        if declared.iter().any(|fact| {
            blamed(&words, fact).is_some()
                || bounded
                    && !effects.iter().any(|e| covers(e, fact))
        }) {
            continue;
        }
        for (word, _) in declared_effects(f) {
            if words.contains(&word.as_str())
                && !g.carries(callee, word)
                && !g.boundary_proves(callee, word)
            {
                sink.push(lacks_contract(callee, word, at));
            }
        }
        if bounded
            && !g.declares(callee)
            && !g.carries(callee, "pure")
        {
            sink.push(
                Diagnostic::error(
                    codes::E6005,
                    "callee lacks an effect \
                                   declaration",
                    at,
                )
                .with_note(format!(
                    "`{callee}` must declare `pure` or \
                                    its effects in its signature"
                )),
            );
        }
    }
}

pub(crate) fn check_write_reach(
    f: &Function,
    writes: &write_analysis::WriteAnalysis,
    sink: &mut Sink,
) {
    let contracts = contract_words_of(f);
    if let Some(contract_word) = blamed(&contracts, WRITE)
        && let Some((path, at)) = writes.callee_write(&f.name)
    {
        let born = path.last().cloned().unwrap_or_default();
        sink.push(
            Diagnostic::error(codes::E6002, broken(contract_word), at)
                .with_note(format!("path: {}", shown_path(&path)))
                .with_note(format!(
                    "`{WRITE}` comes from `{}`",
                    vertex_shown(&born)
                )),
        );
    }
}
