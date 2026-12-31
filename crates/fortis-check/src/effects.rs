use super::*;
use fortis_graph::contracts::forbidden;
use fortis_tree::Method;

impl<'a> Checker<'a> {
    /// Checks a `requires ...` precondition: must be `bool` over parameters.
    pub(crate) fn entry_condition(&mut self, c: &Expr) {
        let Some(t) = self.expr(c, Some(&Ty::Bool)) else {
            return;
        };
        if let Some(why) = requires_control_flow(c, "`requires`") {
            self.sink.push(
                Diagnostic::error(codes::E6020, why.0, why.1)
                    .with_note(
                        "a `requires` condition must be a single pure \
                         boolean expression",
                    )
                    .with_help(
                        "move exits or blocks into the function body",
                    ),
            );
            return;
        }
        if t != Ty::Bool {
            self.sink.push(
                Diagnostic::error(
                    codes::E4020,
                    format!(
                        "the condition of `requires` gives `bool`, \
                         but this is `{}`",
                        t.name()
                    ),
                    c.span,
                )
                .with_note("compare: `requires count > 0`"),
            );
        }
    }
}

/// Rejects `.or_return()`, `.or_stop(...)`, and `{ ... }` blocks inside a
/// condition-like expression.
pub(crate) fn requires_control_flow(
    c: &Expr,
    word: &str,
) -> Option<(String, Span)> {
    let mut hit: Option<(String, Span)> = None;
    expr_where(c, &mut |e| {
        hit = match &e.kind {
            ExprKind::Try { question, .. } => Some((
                if question.is_some() {
                    format!("`?` is not allowed in {word}")
                } else {
                    format!("`.or_return()` is not allowed in {word}")
                },
                e.span,
            )),
            ExprKind::MethodCall { name, .. } if name == "or_stop" => {
                Some((format!("`.or_stop()` is not allowed in {word}"), e.span))
            }
            ExprKind::Block(_)
            | ExprKind::Arena(_)
            | ExprKind::ChainCall { .. } => {
                Some((format!("blocks are not allowed in {word}"), e.span))
            }
            _ => None,
        };
        hit.as_ref().map(|(_, at)| *at)
    });
    hit
}

/// A call site inside a function body used to build the effect call graph.
pub(crate) struct InferCall {
    pub(crate) name: String,
    /// Span where the call is written, used to report effect paths by source location.
    pub(crate) at: Span,
    /// True for dotted method calls, which resolve against the receiver type's methods.
    pub(crate) on_value: bool,
}

/// Collects all calls inside statements recursively, including arguments, step
/// blocks, and arena bodies.
pub(crate) fn collect_acts(
    statements: &[Stmt],
    resolution: &Resolution,
    names: &mut Vec<InferCall>,
) {
    capture_copy_calls(statements, names);
    first_where(statements, &mut |e| {
        let (name, at, on_value) = match &e.kind {
            ExprKind::MethodCall { name, .. } => {
                (name.clone(), e.span, true)
            }
            ExprKind::Call { callee, .. } => {
                match nested_call_target(callee, e.span, resolution) {
                    Some(key) => (key, e.span, false),
                    None if resolution
                        .local_call(callee, e.span)
                        .is_some() =>
                    {
                        return None;
                    }
                    None => (callee.clone(), e.span, false),
                }
            }
            ExprKind::Create { name, .. } => {
                (name.clone(), e.span, false)
            }
            ExprKind::SearchCall { head, .. } => match &**head {
                SearchHead::Arg(arg) => match &arg.kind {
                    ExprKind::Name(name)
                        if resolution.use_at(arg.span).is_none() =>
                    {
                        (name.clone(), arg.span, false)
                    }
                    _ => return None,
                },
                _ => return None,
            },
            _ => return None,
        };
        names.push(InferCall {
            name,
            at,
            on_value,
        });
        None
    });
}

/// Collects `C.copy` calls hidden inside `capture(c.copy())` lists, which normal
/// expression traversal does not visit.
pub(crate) fn capture_copy_calls(statements: &[Stmt], names: &mut Vec<InferCall>) {
    first_where(statements, &mut |e| {
        if let ExprKind::Fn(f) = &e.kind {
            for c in &f.captures {
                if c.copy {
                    names.push(InferCall {
                        name: "copy".to_string(),
                        at: c.span,
                        on_value: true,
                    });
                }
            }
        }
        None
    });
}

/// Returns the graph vertex key for a nested function call when targeting a
/// local declaration (disambiguated by declaration location).
pub(crate) fn nested_call_target(
    callee: &str,
    at: Span,
    resolution: &Resolution,
) -> Option<String> {
    let head = Expr::call_head(callee, at);
    let id = resolution.use_at(head.span)?;
    let info = resolution.binding(id)?;
    (info.kind == fortis_tree::BindingKind::Function).then(|| {
        format!("{}@{}${}", info.name, info.span.file, info.span.start)
    })
}

/// Resolves collected calls to target graph vertex keys.
pub(crate) fn call_edges(
    found: &[InferCall],
    program: &Program,
    receivers: &HashMap<(u32, u32, u32), Ty>,
) -> Vec<(String, Span)> {
    found
        .iter()
        .flat_map(|c| {
            let to = if is_nested_vertex(&c.name) {
                vec![c.name.clone()]
            } else {
                targets(c, program, receivers)
            };
            to.into_iter().map(|to| (to, c.at))
        })
        .collect()
}

/// Returns a note explaining that `panic` may have a checked alternative returning
/// `~T` (such as `xs.at(i)` or `a.div(b)`).
pub(crate) fn panic_may_be_a_question() -> &'static str {
    "`panic` may be a question: `xs.at(i)` and `a.div(b)` return \
     `~T` instead of stopping; `m.get(k)` and `m.has(k)` ask about a key"
}

/// Returns the diagnostic wording describing a violation of `contract_word`.
pub(crate) fn broken(contract_word: &str) -> &'static str {
    match contract_word {
        "no_alloc" => "contract `no_alloc`: body allocates memory",
        "pure" => "contract `pure`: body touches the outside world",
        "idempotent" => "contract `idempotent`: call leaves a trace",
        "parallel" => "contract `parallel`: call order is observable",
        "stateless" => {
            "contract `stateless`: body reads external state"
        }
        "thread_safe" => {
            "contract `thread_safe`: two threads are unsafe"
        }
        _ => "contract `reentrant`: reentry is unsafe",
    }
}

/// Checks the local contract and effect list on a single body.
/// Transitive effects from callees are checked separately on the call graph.
pub(crate) fn check_effects(
    f: &Function,
    writes: &write_analysis::WriteAnalysis,
    program: &Program,
    cost: &cost::Cost,
    panics: &[Span],
    question_panics: &[Span],
    sink: &mut Sink,
) {
    let contracts = contract_words_of(f);
    let scope = effect_scope_around(program, f);
    let spec = ContractSpec::from_effects(
        f.effects.as_deref(),
        &scope,
    );
    let mut declared: Vec<(&'static str, Span)> = Vec::new();
    let mut vars: Vec<(&str, Span)> = Vec::new();
    let mut seen: Vec<&str> = Vec::new();
    for (name, span) in declared_effects(f) {
        if scope.iter().any(|(word, _)| word == name) {
            if seen.contains(&name.as_str()) {
                sink.error(
                    codes::E3003,
                    format!("`{name}` is already in the list"),
                    *span,
                );
                continue;
            }
            seen.push(name.as_str());
            vars.push((name.as_str(), *span));
            continue;
        }
        let contract_word =
            CONTRACT_WORDS.iter().find(|(p, _)| p == name);
        let observable = OBSERVABLE.iter().find(|e| *e == name);
        let Some(known) =
            contract_word.map(|(p, _)| *p).or(observable.copied())
        else {
            let said = Diagnostic::error(
                codes::E6001,
                format!(
                    "the word `{name}` is not allowed in the \
                    list"
                ),
                *span,
            )
            .with_note(
                "there are behaviour contracts and catalogue \
                    effects",
            );
            sink.push(if name == WRITE {
                said.with_note(
                    "`write` is a trace fact, not a catalogue \
                        effect",
                )
                .with_note(
                    "mutation permission is expressed by the \
                        signature: `MutRef<T>`, `MutSpan<T>`, \
                        `as mut`, or a `mut` method",
                )
            } else {
                said
            });
            continue;
        };
        if seen.contains(&known) {
            sink.error(
                codes::E3003,
                format!("`{name}` is already in the list"),
                *span,
            );
            continue;
        }
        seen.push(known);
        if contract_word.is_none() {
            declared.push((known, *span));
        }
    }

    let mut at_odds = false;
    for (effect, span) in &declared {
        let against = contracts.iter().find(|p| forbidden(p, effect));
        if let Some(contract_word) = against {
            at_odds = true;
            let mut d = Diagnostic::error(
                codes::E6014,
                format!("`{contract_word}` and `{effect}` contradict"),
                *span,
            )
            .with_note("one allows what the other forbids");
            if !seen.contains(contract_word) {
                d = d.with_note(format!(
                    "`{contract_word}` is not written but follows"
                ));
            }
            sink.push(d);
        }
    }
    if let Some((name, span)) = vars.first() {
        let against = declared_effects(f).iter().find_map(|(word, _)| {
            CONTRACT_WORDS
                .iter()
                .find(|(p, _)| p == word)
                .filter(|(p, _)| {
                    !contracts::contract_forbids(p).is_empty()
                })
        });
        if let Some((word, _)) = against {
            at_odds = true;
            sink.push(
                Diagnostic::error(
                    codes::E6014,
                    format!("`{word}` and `({name})` contradict"),
                    *span,
                )
                .with_note("one allows what the other forbids")
                .with_note(
                    "a contract parameter is not narrowed: its \
                     facts are known only at the call",
                ),
            );
        }
    }
    if at_odds {
        return;
    }

    let mut used = own_effects(&f.body, cost, panics, program);
    if !f.requires.is_empty()
        && !used.iter().any(|(e, _, _)| *e == "panic")
    {
        used.push(("panic", f.requires[0].span, None));
    }
    if let Some(at) = writes.own_write(&f.name) {
        used.push((WRITE, at, None));
    }

    let mut said: Vec<(&str, Span)> = Vec::new();
    for (effect, span, _) in &used {
        if let Some(contract_word) = blamed(&contracts, effect) {
            if said.contains(&(contract_word, *span)) {
                continue;
            }
            said.push((contract_word, *span));
            let broke =
                Diagnostic::error(codes::E6002, broken(contract_word), *span);
            sink.push(if any_effect_at(&used, *span) {
                broke.with_label(NO_CONTRACT).with_help(NAME_CONTRACT)
            } else {
                broke.with_note(format!(
                    "here the body has effect `{effect}`"
                ))
            });
        }
    }

    let bounded = spec.trace.is_some()
        && (!declared.is_empty()
            || !vars.is_empty()
            || contracts.is_empty());
    if !bounded {
        return;
    }
    let mut shown: Vec<String> =
        declared.iter().map(|(word, _)| word.to_string()).collect();
    for (name, _) in &vars {
        shown.push(format!("({name})"));
    }
    if shown.is_empty() && spec.trace.is_some() {
        shown.push("()".to_string());
    }
    let trace = spec.trace.as_ref().expect("bounded trace");
    let mut whole: Vec<Span> = Vec::new();
    for (effect, span, condition) in &used {
        if !OBSERVABLE.contains(effect) {
            continue;
        }
        let covered = match condition {
            Some(id) => trace.vars.contains(id),
            None => contracts::effect_bit(effect).is_some_and(|bit| {
                spec.boundary().mask.contains(bit)
            }),
        };
        if covered {
            continue;
        }
        let any = any_effect_at(&used, *span);
        if any && whole.contains(span) {
            continue;
        }
        let param = condition.and_then(|id| {
            scope.iter().find(|(_, known)| any && *known == id)
        });
        let title = match param {
            Some((name, _)) => format!("effects `({name})` are not declared"),
            None => undeclared(effect, any),
        };
        let mut said = Diagnostic::error(codes::E6001, title, *span)
            .with_note(format!("declared: {}", shown.join(", ")));
        if any {
            whole.push(*span);
            said = match param {
                Some((name, _)) => {
                    said.with_help(format!("add `{name}` to the list"))
                }
                None => said.with_label(NO_CONTRACT).with_help(NAME_CONTRACT),
            };
        } else if *effect == "panic" && question_panics.contains(span) {
            said = said.with_note(panic_may_be_a_question());
        }
        sink.push(said);
    }
}

/// Selects the most specific violated contract word to blame for `fact`,
/// preferring explicit words over `pure` (so allocation reports `no_alloc`).
pub(crate) fn blamed<'a>(contracts: &[&'a str], fact: &str) -> Option<&'a str> {
    contracts
        .iter()
        .find(|p| **p != "pure" && forbidden(p, fact))
        .or_else(|| contracts.iter().find(|p| forbidden(p, fact)))
        .copied()
}

/// Synthesizes `Function` entries for methods and constructors that declare
/// contracts, keyed by graph vertex name (such as `Point.make`, `Point.shift`).
/// Reports a `public` function or method that has no contract list.
///
/// The suggested list is the observable part of the graph trace, followed by
/// the effect parameters in scope. An empty trace suggests `(pure)`.
pub(crate) fn check_public_contracts(
    program: &Program,
    reach: &crate::reach::Graph,
    writes: &write_analysis::WriteAnalysis,
    sink: &mut Sink,
) {
    let mut scopes: HashMap<String, Vec<(String, EffectParamId)>> =
        HashMap::new();
    let mut missing: Vec<String> = Vec::new();
    for f in &program.functions {
        if f.vis.is_public() && f.name != "main" && f.effects.is_none() {
            scopes.insert(f.name.clone(), effect_scope_around(program, f));
            missing.push(f.name.clone());
        }
    }
    for d in &program.types {
        for m in &d.methods {
            if m.vis.is_public() && m.effects.is_none() {
                let key = format!("{}.{}", d.name, m.name);
                scopes.insert(key.clone(), Vec::new());
                missing.push(key);
            }
        }
    }
    let has_write = |key: &str| {
        writes.own_write(key).is_some() || writes.callee_write(key).is_some()
    };
    let reached: HashMap<&str, crate::reach::Reached> = missing
        .iter()
        .map(|key| (key.as_str(), reach.reached(key, &missing)))
        .collect();
    let is_pure = |key: &str| {
        let found = &reached[key];
        found.facts.iter().all(|fact| !OBSERVABLE.contains(fact))
            && found.params.is_empty()
            && !has_write(key)
    };
    let words_of = |key: &str, more: &[&'static str]| -> Vec<&str> {
        let found = &reached[key];
        let mut facts = found.facts.clone();
        facts.extend(more);
        // The bound `(pure)` of another file still lets the callee panic.
        if found.crossed.iter().any(|callee| is_pure(callee)) {
            facts.insert("panic");
        }
        let params = scopes[key]
            .iter()
            .filter(|(_, id)| found.params.contains(id))
            .map(|(name, _)| name.as_str());
        facts
            .iter()
            .copied()
            .filter(|fact| {
                OBSERVABLE.contains(fact)
                    && !facts.iter().any(|f| f != fact && covers(f, fact))
            })
            .chain(params)
            .collect()
    };
    let suggest = |key: &str, more: &[&'static str], extra: Option<&str>| {
        let mut list = words_of(key, more);
        if let Some(name) = extra.filter(|name| !list.contains(name)) {
            list.push(name);
        }
        if !list.is_empty() {
            format!("({})", list.join(", "))
        } else if has_write(key) {
            "()".to_string()
        } else {
            "(pure)".to_string()
        }
    };
    let report = |kind: &str,
                  key: &str,
                  at: Span,
                  params: &[Param],
                  generics: Option<&[GenericParam]>| {
        let said = Diagnostic::error(
            codes::E6030,
            format!("a public {kind} needs a contract list"),
            at,
        );
        let Some(call) = reached[key].uncontracted else {
            return said.with_help(format!("write {}", suggest(key, &[], None)));
        };
        let said = said.with_place(call, NO_CONTRACT);
        let values: Vec<String> = params
            .iter()
            .filter(|p| {
                matches!(
                    p.ty.ungrouped().kind,
                    TypeExprKind::Fn { contracts: None, .. }
                )
            })
            .map(|p| format!("`{}`", p.name))
            .collect();
        let of = match values.len() {
            0 => "that function value".to_string(),
            _ => values.join(" and "),
        };
        let Some(generics) = generics.filter(|_| !values.is_empty()) else {
            return said.with_help(format!(
                "give the type of {of} a contract, such as `(pure)`, and \
                 write {}",
                // A `(pure)` function value may still panic.
                suggest(key, &["panic"], None)
            ));
        };
        let known = generics
            .iter()
            .find(|g| g.kind == GenericParamKind::Contract)
            .map(|g| g.name.as_str());
        let name = known.unwrap_or(
            if generics.iter().any(|g| g.name == "E") { "Effects" } else { "E" },
        );
        let declare = match (known, generics.last()) {
            (Some(_), _) => String::new(),
            (None, None) => format!("declare `<({name})>`, "),
            (None, Some(last)) => format!(
                "add `({name})` after `{}` in the `<...>` list, ",
                last.name
            ),
        };
        said.with_help(format!(
            "to pass the effects on, {declare}add `({name})` to the type of \
             {of}, and write {}",
            suggest(key, &[], Some(name))
        ))
    };
    for f in &program.functions {
        if f.vis.is_public() && f.name != "main" && f.effects.is_none() {
            let generics = Some(&f.generics[..]);
            sink.push(report(
                "function", &f.name, f.name_span, &f.params, generics,
            ));
        }
    }
    for d in &program.types {
        for m in &d.methods {
            if m.vis.is_public() && m.effects.is_none() {
                let key = format!("{}.{}", d.name, m.name);
                sink.push(report("method", &key, m.name_span, &m.params, None));
            }
        }
    }
}

pub(crate) fn signed_bodies(program: &Program) -> Vec<Function> {
    let mut out = Vec::new();
    for d in &program.types {
        let signed = d.make.as_ref().filter(|m| m.effects.is_some());
        if let Some(m) = signed {
            out.push(Function {
                id: NodeId::DUMMY,
                vis: m.vis,
                name: format!("{}.make", d.name),
                effects: m.effects.clone(),
                requires: Vec::new(),
                result_name: None,
                ensures: Vec::new(),
                generics: Vec::new(),
                name_span: m.span,
                params: m.params.clone(),
                result: None,
                body: m.body.clone(),
            });
        }
        for m in d.methods.iter().filter(|m| m.effects.is_some()) {
            out.push(Function {
                id: NodeId::DUMMY,
                vis: m.vis,
                name: format!("{}.{}", d.name, m.name),
                effects: m.effects.clone(),
                requires: Vec::new(),
                result_name: None,
                ensures: Vec::new(),
                generics: Vec::new(),
                name_span: m.name_span,
                params: m.params.clone(),
                result: m.result.clone(),
                body: m.body.clone(),
            });
        }
    }
    out
}

/// Collects all nested and anonymous functions in source order so each participates
/// as a vertex in the effect call graph.
pub(crate) fn nested_functions(program: &Program) -> Vec<&Function> {
    let mut out = Vec::new();
    fortis_tree::walk::blocks(program, &mut |b| {
        for s in &b.statements {
            if let Stmt::Fn(f) = s {
                out.push(f.as_ref());
            }
        }
    });
    fortis_tree::walk::expressions(program, &mut |e| {
        if let ExprKind::Fn(f) = &e.kind {
            out.push(&f.function);
        }
    });
    out
}

/// Collects nested and anonymous functions paired with their enclosing body's
/// generic type parameters.
pub(crate) fn nested_with_generics(
    program: &Program,
) -> Vec<(&Function, Vec<String>)> {
    nested_functions(program)
        .into_iter()
        .map(|f| (f, generics_around(program, f.name_span)))
        .collect()
}

/// Returns the type parameters of the body enclosing span `at`.
pub(crate) fn generics_around(program: &Program, at: Span) -> Vec<String> {
    let names = |g: &[(String, Span)]| -> Vec<String> {
        g.iter().map(|(n, _)| n.clone()).collect()
    };
    let inside = |span: Span| {
        span.file == at.file
            && span.start <= at.start
            && at.end <= span.end
    };
    for f in &program.functions {
        if inside(f.body.span) {
            return type_names(&f.generics);
        }
    }
    for d in &program.types {
        if let Some(m) = &d.make
            && inside(m.body.span)
        {
            return names(&d.generics);
        }
        for m in &d.methods {
            if inside(m.body.span) {
                return names(&d.generics);
            }
        }
    }
    Vec::new()
}

/// Collects nested functions renamed to their unique graph vertex keys.
pub(crate) fn nested_signed(program: &Program) -> Vec<Function> {
    let mut out = Vec::new();
    for f in nested_functions(program) {
        let mut copy = f.clone();
        copy.name = nested_key(f);
        out.push(copy);
    }
    out
}

/// Formats the unique graph key for a nested function: `name@file$offset`.
pub(crate) fn nested_key(f: &Function) -> String {
    format!("{}@{}${}", f.name, f.name_span.file, f.name_span.start)
}

/// Strips the `@file$offset` suffix from a graph vertex key for user-facing messages.
pub(crate) fn vertex_shown(vertex: &str) -> &str {
    vertex.split('@').next().unwrap_or(vertex)
}

/// Returns whether a graph vertex key represents a nested function (`name@file$offset`).
pub(crate) fn is_nested_vertex(vertex: &str) -> bool {
    vertex.contains('@')
}

/// Formats a call-graph path using user-facing vertex names.
pub(crate) fn shown_path(path: &[String]) -> String {
    let shown: Vec<&str> = path.iter().map(|v| vertex_shown(v)).collect();
    shown.join(" → ")
}

/// Returns the effect list declared on `f` (empty slice if `()` or omitted).
pub(crate) fn declared_effects(f: &Function) -> &[(String, Span)] {
    f.effects.as_deref().unwrap_or(&[])
}

/// Returns the effect-parameter `(E)` scope for a body (enclosing scope for nested functions).
pub(crate) fn effect_scope_around(
    program: &Program,
    f: &Function,
) -> Vec<(String, EffectParamId)> {
    if !f.generics.is_empty() {
        return effect_scope(&f.generics, f.name_span);
    }
    let at = f.body.span;
    for outer in &program.functions {
        let body = outer.body.span;
        if body.file == at.file
            && body.start <= at.start
            && at.end <= body.end
        {
            return effect_scope(&outer.generics, outer.name_span);
        }
    }
    Vec::new()
}

/// Extracts type-parameter names from `generics`, excluding effect parameters `(E)`.
pub fn type_names(generics: &[GenericParam]) -> Vec<String> {
    type_params(generics).map(|g| g.name.clone()).collect()
}

/// Extracts `(name, span)` pairs for type parameters, excluding effect parameters `(E)`.
pub(crate) fn type_pairs(
    generics: &[GenericParam],
) -> Vec<(String, Span)> {
    type_params(generics)
        .map(|g| (g.name.clone(), g.span))
        .collect()
}

/// Filters `generics` to type parameters only, excluding effect parameters `(E)`.
pub(crate) fn type_params(
    generics: &[GenericParam],
) -> impl Iterator<Item = &GenericParam> {
    generics
        .iter()
        .filter(|g| matches!(g.kind, GenericParamKind::Type { .. }))
}

pub(crate) fn contract_words_of(f: &Function) -> Vec<&'static str> {
    let mut out: Vec<&'static str> = Vec::new();
    for (name, _) in declared_effects(f) {
        let known = CONTRACT_WORDS.iter().find(|(p, _)| p == name);
        if let Some((p, _)) = known {
            if !out.contains(p) {
                out.push(p);
            }
        }
    }
    if out.contains(&"pure") && !out.contains(&"no_alloc") {
        out.push("no_alloc");
    }
    if out.contains(&"parallel") && !out.contains(&"thread_safe") {
        out.push("thread_safe");
    }
    out
}

/// An `atomic` handler that writes and may leave empty: codegen snapshots
/// the cell state through `@fortis_alloc` for exactly those handlers.
pub fn is_atomic_snapshot(m: &Method) -> bool {
    m.atomic
        && m.writes
        && m.result
            .as_ref()
            .is_some_and(|r| r.optional_inner().is_some())
}

/// Returns the handler name span when `body` is an `atomic` handler that
/// may fail and writes state: codegen snapshots `state` through
/// `@fortis_alloc` for exactly those handlers.
fn transaction_snapshot_alloc(body: &Block, program: &Program) -> Option<Span> {
    program.types.iter().flat_map(|d| d.methods.iter().map(move |m| (d, m))).find_map(
        |(_, m)| {
            (is_atomic_snapshot(m) && m.body.span == body.span)
                .then_some(m.name_span)
        },
    )
}

/// Computes the direct effects produced by a body itself, excluding its callees:
/// allocation from cost analysis, I/O from call scanning, and external writes.
pub(crate) fn own_effects(
    body: &Block,
    cost: &cost::Cost,
    panics: &[Span],
    program: &Program,
) -> Vec<(&'static str, Span, Option<EffectParamId>)> {
    let mut used = Vec::new();
    let defaults = defaults_in(&body.statements, program, &cost.resolution);
    let mut indirect = |e: &Expr, at: Span| {
        if let Some(sig) = cost.callback(e) {
            for (word, id) in callback_facts(&sig) {
                used.push((word, at, id));
            }
        }
    };
    first_where(&body.statements, &mut |e| {
        indirect(e, e.span);
        None
    });
    for (d, site) in &defaults {
        expr_where(d, &mut |e| {
            indirect(e, *site);
            None
        });
    }
    if let Some(first) = cost::spending_in_with(&body.statements, cost)
        .iter()
        .find(|s| cost.requests_memory(s))
    {
        used.push(("alloc", first.span, None));
    }
    if let Some(at) = transaction_snapshot_alloc(body, program) {
        used.push(("alloc", at, None));
    }
    let printed = first_output(&body.statements).or_else(|| {
        defaults.iter().find_map(|(d, site)| {
            expr_where(d, &mut printing).map(|_| *site)
        })
    });
    if let Some(span) = printed {
        used.push(("io", span, None));
    }
    let surprising = first_surprising(&body.statements).or_else(|| {
        defaults.iter().find_map(|(d, site)| {
            expr_where(d, &mut nondeterministic).map(|_| *site)
        })
    });
    if let Some(span) = surprising {
        used.push(("nondet", span, None));
    }
    let aborts = first_abort(&body.statements, panics).or_else(|| {
        defaults.iter().find_map(|(d, site)| {
            expr_where(d, &mut |e| {
                panics.contains(&e.span).then_some(e.span)
            })
            .map(|_| *site)
        })
    });
    if let Some(span) = aborts {
        used.push(("panic", span, None));
    }
    let mut messages = Vec::new();
    messages_in(&body.statements, &mut messages);
    for (d, site) in &defaults {
        let mut inner = Vec::new();
        messages_in(&[Stmt::Expr((*d).clone())], &mut inner);
        for (fact, _) in inner {
            messages.push((fact, *site));
        }
    }
    for fact in ["conc", "wait", "panic"] {
        if fact == "panic"
            && used.iter().any(|(e, _, _)| *e == "panic")
        {
            continue;
        }
        let first = messages.iter().find(|(f, _)| *f == fact);
        if let Some((_, span)) = first {
            used.push((fact, *span, None));
        }
    }
    used
}

/// Computes the possible effects of invoking a function value: static boundary
/// facts plus contributions from any unsubstituted effect symbols.
pub(crate) fn callback_facts(
    sig: &FnType,
) -> Vec<(&'static str, Option<EffectParamId>)> {
    let mut out: Vec<(&'static str, Option<EffectParamId>)> =
        sig.boundary().facts().map(|word| (word, None)).collect();
    if let Some(trace) = sig.trace() {
        for id in &trace.vars {
            for word in OBSERVABLE.iter().copied() {
                if sig.forbids(word)
                    || out.iter().any(|(fact, known)| {
                        *fact == word
                            && (known.is_none() || known == &Some(*id))
                    })
                {
                    continue;
                }
                out.push((word, Some(*id)));
            }
        }
    }
    out
}

/// Scans statements (including nested blocks and arena bodies) for cell-messaging
/// effects: `post`/`emit` add `conc` and `panic`; `ask`/`drain` also add `wait`.
pub(crate) fn messages_in(
    statements: &[Stmt],
    out: &mut Vec<(&'static str, Span)>,
) {
    walk_body(statements, &mut |node| {
        let (span, waits) = match node {
            BodyNode::Stmt(Stmt::Post(e) | Stmt::Emit(e)) => {
                (e.span, false)
            }
            BodyNode::Stmt(Stmt::Drain(e)) => (e.span, true),
            BodyNode::Expr(e)
                if matches!(e.kind, ExprKind::Ask(_) | ExprKind::Create { .. }) =>
            {
                (e.span, true)
            }
            _ => return None,
        };
        out.push(("conc", span));
        if waits {
            out.push(("wait", span));
        }
        out.push(("panic", span));
        None
    });
}

/// Finds field default expressions evaluated in this body along with their construction
/// sites. Struct literals evaluate omitted defaults; `T(...)`/`create` evaluate all
/// defaults only when the type has no `make` constructor.
pub(crate) fn defaults_in<'a>(
    statements: &[Stmt],
    program: &'a Program,
    resolution: &Resolution,
) -> Vec<(&'a Expr, Span)> {
    let mut pending: Vec<Building> = Vec::new();
    first_where(statements, &mut |e| {
        built(e, e.span, Some(resolution), &mut pending);
        None
    });
    let mut out: Vec<(&'a Expr, Span)> = Vec::new();
    while let Some((ty, written, site, by_call)) = pending.pop() {
        let found = program.types.iter().find(|d| d.name == ty);
        let Some(d) = found.filter(|d| !(by_call && d.make.is_some()))
        else {
            continue;
        };
        for f in &d.fields {
            let Some(def) = &f.default else { continue };
            let again = out
                .iter()
                .any(|(x, at)| std::ptr::eq(*x, def) && *at == site);
            if written.contains(&f.name) || again {
                continue;
            }
            out.push((def, site));
            expr_where(def, &mut |e| {
                built(e, site, Some(resolution), &mut pending);
                None
            });
        }
    }
    out
}

/// Construction site tuple: `(type_name, written_fields, span, via_call)`.
pub(crate) type Building = (String, Vec<String>, Span, bool);

/// Returns whether `e` constructs a declared type and lists explicitly written fields.
pub(crate) fn built(
    e: &Expr,
    site: Span,
    resolution: Option<&Resolution>,
    out: &mut Vec<Building>,
) {
    match &e.kind {
        ExprKind::StructLit { name, fields, .. } => {
            let written =
                fields.iter().map(|(n, _, _)| n.clone()).collect();
            out.push((name.clone(), written, site, false));
        }
        ExprKind::Call { callee: name, .. } => {
            if let Some(res) = resolution
                && (res.local_call(name, e.span).is_some()
                    || nested_call_target(name, e.span, res).is_some())
            {
                return;
            }
            out.push((name.clone(), Vec::new(), site, true));
        }
        ExprKind::Create { name, .. } => {
            out.push((name.clone(), Vec::new(), site, true));
        }
        _ => {}
    }
}

/// Returns the span if `e` invokes `print` or a reading primitive.
pub(crate) fn printing(e: &Expr) -> Option<Span> {
    match &e.kind {
        ExprKind::Call { callee, .. }
            if callee == "print" || is_io_primitive(callee) =>
        {
            Some(e.span)
        }
        _ => None,
    }
}

/// Returns the span if `e` invokes a nondeterministic process-state primitive.
pub(crate) fn nondeterministic(e: &Expr) -> Option<Span> {
    match &e.kind {
        ExprKind::Call { callee, .. } if is_nondet_primitive(callee) => {
            Some(e.span)
        }
        _ => None,
    }
}

/// Shared traversal returning the first expression span for which `mark` returns `Some`.
pub fn first_where<'a>(
    statements: &'a [Stmt],
    mark: &mut dyn FnMut(&'a Expr) -> Option<Span>,
) -> Option<Span> {
    walk_body(statements, &mut |node| match node {
        BodyNode::Expr(e) => mark(e),
        BodyNode::Stmt(_) => None,
    })
}

pub fn expr_where<'a>(
    e: &'a Expr,
    mark: &mut dyn FnMut(&'a Expr) -> Option<Span>,
) -> Option<Span> {
    walk_expr(e, &mut |node| match node {
        BodyNode::Expr(e) => mark(e),
        BodyNode::Stmt(_) => None,
    })
}

/// Visits every expression `e` evaluates, including bodies of anonymous
/// functions called immediately, recursively.
pub(crate) fn walk_executed<'a>(
    e: &'a Expr,
    visit: &mut dyn FnMut(&'a Expr),
) {
    let mut bodies: Vec<&'a fortis_tree::Block> = Vec::new();
    let mut mark = |x: &'a Expr, bodies: &mut Vec<&'a fortis_tree::Block>| {
        visit(x);
        if let ExprKind::CallValue { callee, .. } = &x.kind
            && let ExprKind::Fn(f) = &callee.kind
        {
            bodies.push(&f.function.body);
        }
    };
    walk_expr(e, &mut |node| {
        if let BodyNode::Expr(x) = node {
            mark(x, &mut bodies);
        }
        None
    });
    while let Some(body) = bodies.pop() {
        first_where(&body.statements, &mut |x| {
            mark(x, &mut bodies);
            None
        });
    }
}

pub(crate) enum BodyNode<'a> {
    Stmt(&'a Stmt),
    Expr(&'a Expr),
}

pub(crate) fn walk_body<'a>(
    statements: &'a [Stmt],
    mark: &mut dyn FnMut(BodyNode<'a>) -> Option<Span>,
) -> Option<Span> {
    for s in statements {
        if let Some(span) = mark(BodyNode::Stmt(s)) {
            return Some(span);
        }
        let found = match s {
            Stmt::Let(l) => walk_expr(&l.value, mark),
            Stmt::Expr(e)
            | Stmt::Discard(e)
            | Stmt::Post(e)
            | Stmt::Drain(e)
            | Stmt::Emit(e)
            | Stmt::Assert(e)
            | Stmt::Invariant(e) => walk_expr(e, mark),
            Stmt::Assign(a) => a
                .deref
                .as_deref()
                .and_then(|p| walk_expr(p, mark))
                .or_else(|| {
                    a.path.iter().find_map(|step| match step {
                        Step::Index(at) => walk_expr(at, mark),
                        _ => None,
                    })
                })
                .or_else(|| walk_expr(&a.value, mark)),
            Stmt::Return(r) => {
                r.value.as_ref().and_then(|v| walk_expr(v, mark))
            }
            Stmt::If(i) => walk_expr(&i.cond, mark)
                .or_else(|| {
                    walk_body(&i.then_block.statements, mark)
                })
                .or_else(|| {
                    i.else_block
                        .as_ref()
                        .and_then(|b| walk_body(&b.statements, mark))
                }),
            Stmt::While(w) => walk_expr(&w.cond, mark)
                .or_else(|| walk_body(&w.body.statements, mark)),
            Stmt::Undo(b) => walk_body(&b.statements, mark),
            Stmt::For(x) => walk_expr(&x.source, mark)
                .or_else(|| walk_body(&x.body.statements, mark)),
            Stmt::Break(_) | Stmt::Continue(_) => None,
            Stmt::Fn(_) => None,
        };
        if found.is_some() {
            return found;
        }
    }
    None
}

pub(crate) fn walk_expr<'a>(
    e: &'a Expr,
    mark: &mut dyn FnMut(BodyNode<'a>) -> Option<Span>,
) -> Option<Span> {
    if let Some(span) = mark(BodyNode::Expr(e)) {
        return Some(span);
    }
    match &e.kind {
        ExprKind::Call { args, .. }
        | ExprKind::Create { args, .. }
        | ExprKind::ListLit(args) => every(args, mark),
        ExprKind::Range { start, end } => {
            walk_expr(start, mark).or_else(|| {
                end.as_ref().and_then(|e| walk_expr(e, mark))
            })
        }
        ExprKind::CallValue { callee: base, args }
        | ExprKind::MethodCall { base, args, .. } => {
            walk_expr(base, mark).or_else(|| every(args, mark))
        }
        ExprKind::Binary { left, right, .. } => {
            walk_expr(left, mark).or_else(|| walk_expr(right, mark))
        }
        ExprKind::Chain { first, rest } => walk_expr(first, mark)
            .or_else(|| {
                rest.iter().find_map(|(_, x)| walk_expr(x, mark))
            }),
        ExprKind::Unary { value, .. } | ExprKind::Fault(value) => {
            walk_expr(value, mark)
        }
        ExprKind::Index { base, at } => {
            walk_expr(base, mark).or_else(|| walk_expr(at, mark))
        }
        ExprKind::Member { base, .. } => walk_expr(base, mark),
        ExprKind::Try { base, fault, .. } => walk_expr(base, mark)
            .or_else(|| {
                fault
                    .as_ref()
                    .and_then(|fault| walk_expr(fault, mark))
            }),
        ExprKind::VariantLit { base, fields, .. } => {
            walk_expr(base, mark).or_else(|| filled(fields, mark))
        }
        ExprKind::StructLit { fields, .. } => filled(fields, mark),
        ExprKind::Str(parts) => parts.iter().find_map(|p| match p {
            StrPart::Expr(x) => walk_expr(x, mark),
            StrPart::Text(_) | StrPart::Why(_) => None,
        }),
        ExprKind::Match(m) => {
            walk_expr(&m.scrutinee, mark).or_else(|| {
                m.arms.iter().find_map(|a| {
                    let mut hit = None;
                    a.pattern.visit_exprs(&mut |e| {
                        if hit.is_none() {
                            hit = walk_expr(e, mark);
                        }
                    });
                    hit.or_else(|| walk_expr(&a.value, mark))
                })
            })
        }
        ExprKind::Arena(a) => walk_expr(&a.cap, mark)
            .or_else(|| walk_expr(&a.site, mark))
            .or_else(|| walk_body(&a.body.statements, mark)),
        ExprKind::Block(b) => walk_body(&b.statements, mark),
        ExprKind::ChainCall { base, block, .. } => {
            walk_expr(base, mark)
                .or_else(|| walk_body(&block.body.statements, mark))
        }
        ExprKind::SearchCall { base, head, .. } => {
            walk_expr(base, mark).or_else(|| match &**head {
                SearchHead::Arg(e) => walk_expr(e, mark),
                SearchHead::Pattern { pattern, .. } => {
                    let mut hit = None;
                    pattern.visit_exprs(&mut |e| {
                        if hit.is_none() {
                            hit = walk_expr(e, mark);
                        }
                    });
                    hit
                }
                SearchHead::Bind { pattern, cond, .. } => {
                    let mut hit = None;
                    pattern.visit_exprs(&mut |e| {
                        if hit.is_none() {
                            hit = walk_expr(e, mark);
                        }
                    });
                    hit.or_else(|| walk_expr(cond, mark))
                }
            })
        }
        ExprKind::Ask(inner) => walk_expr(inner, mark),
        ExprKind::Int(_)
        | ExprKind::Dec(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Char(_)
        | ExprKind::Name(_)
        | ExprKind::Empty
        | ExprKind::Fn(_) => None,
    }
}

pub(crate) fn every<'a>(
    xs: &'a [Expr],
    mark: &mut dyn FnMut(BodyNode<'a>) -> Option<Span>,
) -> Option<Span> {
    xs.iter().find_map(|x| walk_expr(x, mark))
}

pub(crate) fn filled<'a>(
    xs: &'a [(String, Span, Expr)],
    mark: &mut dyn FnMut(BodyNode<'a>) -> Option<Span>,
) -> Option<Span> {
    xs.iter().find_map(|(_, _, x)| walk_expr(x, mark))
}

pub(crate) fn first_output(statements: &[Stmt]) -> Option<Span> {
    first_where(statements, &mut printing)
}

pub(crate) fn first_surprising(statements: &[Stmt]) -> Option<Span> {
    first_where(statements, &mut nondeterministic)
}

/// Returns the first span inside `statements` that may trap directly (overflow,
/// division by zero, out-of-bounds index, missing key, or arena exhaustion).
/// Callee traps are propagated separately through the call graph.
pub(crate) fn first_abort(statements: &[Stmt], panics: &[Span]) -> Option<Span> {
    first_where(statements, &mut |e| {
        panics
            .iter()
            .find(|p| {
                p.file == e.span.file
                    && p.start <= e.span.start
                    && e.span.end <= p.end
            })
            .copied()
    })
}
