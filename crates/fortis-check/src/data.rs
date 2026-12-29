use super::*;

/// Checker metadata for a declared field-bearing type.
pub struct TypeInfo {
    /// Type kind: value struct, entity reference, or isolated cell.
    pub(crate) kind: TypeKind,
    /// Type-parameter names. Empty for non-generic types.
    pub(crate) generics: Vec<String>,
    /// Fields in declaration order: `(name, type, is_mutable)`.
    pub(crate) fields: Vec<(String, Ty, bool)>,
    /// Constructor parameter types, or `None` if no `make` constructor is declared.
    pub(crate) make: Option<Vec<Ty>>,
    /// True if the constructor contains `.or_return()`, making construction return `~C`.
    pub(crate) make_leaves: bool,
    /// Methods declared on this type, keyed by name.
    pub(crate) methods: HashMap<String, MethodSig>,
    /// Fields with default expressions, which may be omitted in struct literals.
    pub(crate) defaults: Vec<String>,
    /// Fields whose types failed to resolve (already reported). Kept present so
    /// literals and field reads do not emit false unknown-field errors.
    pub(crate) refused: Vec<String>,
}

/// Checker metadata for a method signature.
pub struct MethodSig {
    pub(crate) params: Vec<Ty>,
    pub(crate) result: Option<Ty>,
    /// True if the method mutates its receiver; governs call-site mutability checks.
    pub(crate) writes: bool,
    pub(crate) atomic: bool,
}

/// Returns whether `name` is a built-in scalar or parameterized type name.
pub(crate) fn is_builtin_type(name: &str) -> bool {
    Ty::from_name(name).is_some()
        || matches!(
            name,
            "List"
                | "Map"
                | "TreeMap"
                | "Outcome"
                | "Cell"
                | "Addr"
                | "Span"
                | "MutSpan"
                | "Ref"
                | "MutRef"
                | "Arena"
                | "Resource"
        )
}

/// Collects declared types before function signatures so functions can mention
/// types declared later in the file.
///
/// Names are registered before resolving field types so self-referential fields
/// parse cleanly and are handled by dedicated cycle checks.
pub(crate) fn collect_types(
    program: &Program,
    enums: &HashMap<String, Vec<String>>,
    sink: &mut Sink,
) -> HashMap<String, TypeInfo> {
    let named =
        program.types.iter().map(|d| (&d.name, d.name_span)).chain(
            program.enums.iter().map(|e| (&e.name, e.name_span)),
        );
    for (name, at) in named {
        if is_builtin_type(name.rsplit("::").next().unwrap_or(name)) {
            sink.push(
                Diagnostic::error(
                    codes::E3006,
                    format!("`{name}` is a built-in type"),
                    at,
                )
                .with_label("this name is reserved")
                .with_note("choose another name"),
            );
        }
    }

    let mut known: HashMap<String, TypeInfo> = HashMap::new();
    let mut names: BTreeSet<_> = program
        .enums
        .iter()
        .map(|e| (e.name_span.file, &e.name))
        .collect();
    for d in &program.types {
        if !names.insert((d.name_span.file, &d.name)) {
            sink.error(
                codes::E3002,
                format!("`{}` is already declared", d.name),
                d.name_span,
            );
            continue;
        }
        known.insert(
            d.name.clone(),
            TypeInfo {
                kind: d.kind,
                generics: d
                    .generics
                    .iter()
                    .map(|(g, _)| g.clone())
                    .collect(),
                fields: Vec::new(),
                make: None,
                make_leaves: false,
                methods: HashMap::new(),
                defaults: Vec::new(),
                refused: Vec::new(),
            },
        );
    }

    for d in &program.types {
        let own: Vec<String> =
            d.generics.iter().map(|(g, _)| g.clone()).collect();
        let mut fields: Vec<(String, Ty, bool)> = Vec::new();
        let mut refused: Vec<String> = Vec::new();
        for f in &d.fields {
            if fields.iter().any(|(name, _, _)| *name == f.name) {
                sink.error(
                    codes::E3003,
                    format!("`{}` is already declared", f.name),
                    f.name_span,
                );
                continue;
            }
            match resolve_in(&f.ty, enums, &known, &own, &[]) {
                Some(t) => fields.push((f.name.clone(), t, f.is_mut)),
                None => {
                    sink.error(
                        codes::E4002,
                        format!("unknown type `{}`", f.ty),
                        f.ty.span,
                    );
                    refused.push(f.name.clone());
                }
            }
        }

        let make = d.make.as_ref().map(|m| {
            m.params
                .iter()
                .map(|p| {
                    resolve_in(&p.ty, enums, &known, &own, &[])
                        .unwrap_or(Ty::Unit)
                })
                .collect()
        });

        let mut methods: HashMap<String, MethodSig> = HashMap::new();
        for m in &d.methods {
            if methods.contains_key(&m.name) {
                sink.error(
                    codes::E3003,
                    format!("method `{}` is already declared", m.name),
                    m.name_span,
                );
                continue;
            }
            if m.writes && d.kind == TypeKind::Struct {
                sink.push(
                    Diagnostic::error(
                        codes::E5005,
                        format!(
                            "method `{}` is marked `mut`, but `{}` \
                                 is a value",
                            m.name, d.name
                        ),
                        m.name_span,
                    )
                    .with_note(
                        "a method of a value only reads it: return a \
                         new value, or make the type an `entity`",
                    ),
                );
            }
            let params = m
                .params
                .iter()
                .map(|p| {
                    resolve_in(&p.ty, enums, &known, &own, &[])
                        .unwrap_or(Ty::Unit)
                })
                .collect();
            let result = m.result.as_ref().and_then(|name| {
                resolve_in(name, enums, &known, &own, &[])
            });
            methods.insert(
                m.name.clone(),
                MethodSig {
                    params,
                    result,
                    writes: m.writes,
                    atomic: m.atomic,
                },
            );
        }

        if let Some(info) = known.get_mut(&d.name) {
            info.fields = fields;
            info.refused = refused;
            info.make = make;
            info.make_leaves = d
                .make
                .as_ref()
                .and_then(|m| m.result.as_ref())
                .is_some_and(|r| matches!(r.kind, TypeExprKind::Optional(..)));
            info.methods = methods;
            info.defaults = d
                .fields
                .iter()
                .filter(|f| f.default.is_some())
                .map(|f| f.name.clone())
                .collect();
        }
    }
    known
}

/// Rejects by-value self-containment cycles (such as `struct Node { next as Node; }`),
/// which would have infinite size. Indirections (`~`, lists, maps, entities) break cycles.
pub(crate) fn refuse_value_rings(
    program: &Program,
    types: &HashMap<String, TypeInfo>,
    payloads: &HashMap<String, Vec<(String, Ty)>>,
    sink: &mut Sink,
) {
    let records = program.types.iter().filter_map(|d| {
        let t = types.get(&d.name)?;
        (t.kind == TypeKind::Struct).then_some(())?;
        let own = d.fields.iter().filter_map(|f| {
            let (_, ty, _) =
                t.fields.iter().find(|(n, _, _)| *n == f.name)?;
            Some((ty.clone(), f.ty.span))
        });
        Some((&d.name, own.collect::<Vec<_>>()))
    });
    let variants = program.enums.iter().map(|e| {
        let own = e.variants.iter().flat_map(|v| {
            let data = payloads.get(&format!("{}.{}", e.name, v.name));
            v.fields.iter().filter_map(move |f| {
                let found = data?.iter().find(|(n, _)| *n == f.name);
                Some((found?.1.clone(), f.ty.span))
            })
        });
        (&e.name, own.collect::<Vec<_>>())
    });
    for (name, fields) in records.chain(variants) {
        let mut walk = RingWalk::default();
        let back = fields.iter().find(|(ty, _)| {
            leads_back(ty, name, types, payloads, &mut walk)
        });
        if let Some((_, at)) = back {
            sink.push(
                Diagnostic::error(
                    codes::E4036,
                    format!(
                        "`{name}` lies in itself by value: such a \
                         value has no size"
                    ),
                    *at,
                )
                .with_label(format!("this field holds `{name}` again"))
                .with_help(
                    "keep the inner one apart from the value: behind \
                     `~` or in a list",
                ),
            );
        }
    }
}

/// Rejects infinite recursion in field default expressions.
///
/// `next as ~Node = Node {}` has finite size, but constructing `Node {}` evaluates
/// its own default infinitely. Builds a graph of field defaults and checks for cycles
/// (both branches of conditionals count; `make` calls are handled as normal recursion).
pub(crate) fn refuse_default_rings(program: &Program, sink: &mut Sink) {
    let mut nodes: Vec<(&str, &str, &Expr)> = Vec::new();
    for d in &program.types {
        for f in &d.fields {
            if let Some(def) = &f.default {
                nodes.push((&d.name, &f.name, def));
            }
        }
    }
    let edges: Vec<Vec<usize>> = nodes
        .iter()
        .map(|(_, _, def)| {
            let mut building = Vec::new();
            expr_where(def, &mut |e| {
                built(e, e.span, None, &mut building);
                None
            });
            let mut to = Vec::new();
            for (ty, written, _, by_call) in building {
                let found = program.types.iter().find(|d| d.name == ty);
                let Some(d) = found else { continue };
                if by_call && d.make.is_some() {
                    continue;
                }
                to.extend(nodes.iter().enumerate().filter_map(
                    |(i, (t, f, _))| {
                        (*t == ty && !written.iter().any(|w| w == f))
                            .then_some(i)
                    },
                ));
            }
            to
        })
        .collect();
    let mut state = vec![0u8; nodes.len()];
    let mut path: Vec<usize> = Vec::new();
    let name = |i: usize| format!("`{}.{}`", nodes[i].0, nodes[i].1);
    let mut refuse = |ring: &[usize]| {
        let (ty, field, def) = nodes[ring[0]];
        let chain: Vec<String> =
            ring.iter().chain(&ring[..1]).map(|&i| name(i)).collect();
        sink.push(
            Diagnostic::error(
                codes::E4040,
                format!(
                    "the default of `{ty}.{field}` builds itself \
                     again: the value never ends"
                ),
                def.span,
            )
            .with_note(format!("defaults: {}", chain.join(" → ")))
            .with_help(
                "write the field in the inner literal, and its \
                 default is not taken",
            ),
        );
    };
    for start in 0..nodes.len() {
        if state[start] == 0 {
            default_ring(start, &edges, &mut state, &mut path, &mut refuse);
        }
    }
}

/// Depth-first search that returns the cycle path starting from the revisited node.
pub(crate) fn default_ring(
    at: usize,
    edges: &[Vec<usize>],
    state: &mut [u8],
    path: &mut Vec<usize>,
    found: &mut dyn FnMut(&[usize]),
) {
    state[at] = 1;
    path.push(at);
    for &next in &edges[at] {
        if state[next] == 1 {
            let from = path.iter().position(|&i| i == next).unwrap_or(0);
            found(&path[from..]);
        } else if state[next] == 0 {
            default_ring(next, edges, state, path, found);
        }
    }
    path.pop();
    state[at] = 2;
}

/// State for the value-cycle walk: visited full types and active type-name stack.
#[derive(Default)]
pub(crate) struct RingWalk {
    /// Already-visited types do not need to be re-explored.
    pub(crate) seen: Vec<Ty>,
    /// Type names on the current recursion path. Guards against both unrelated
    /// cycles and growing generic instantiations like `G<G<T>>`.
    pub(crate) path: Vec<String>,
}

/// Returns whether `ty` contains `name` by value, substituting generic arguments
/// into fields (so field `T` of `Box<Node>` resolves to `Node`).
pub(crate) fn leads_back(
    ty: &Ty,
    name: &str,
    types: &HashMap<String, TypeInfo>,
    payloads: &HashMap<String, Vec<(String, Ty)>>,
    walk: &mut RingWalk,
) -> bool {
    if let Ty::Optional(inner, faults) = ty {
        if faults.is_unnamed_only() {
            return false;
        }
        return leads_back(inner, name, types, payloads, walk)
            || faults
                .types()
                .any(|t| leads_back(t, name, types, payloads, walk));
    }
    let (now, inner): (&String, Vec<Ty>) = match ty {
        Ty::Data(n, args) => {
            let Some(t) = types.get(n) else {
                return false;
            };
            if t.kind != TypeKind::Struct {
                return false;
            }
            let bound = bind_of(&t.generics, args);
            let fields = t.fields.iter();
            let held =
                fields.map(|f| Checker::substitute(&f.1, &bound));
            (n, held.collect())
        }
        Ty::Enum(n) => {
            let head = format!("{n}.");
            let data =
                payloads.iter().filter(|(k, _)| k.starts_with(&head));
            let held = data.flat_map(|(_, v)| v.iter().map(|f| &f.1));
            (n, held.cloned().collect())
        }
        _ => return false,
    };
    if now == name {
        return true;
    }
    if walk.seen.contains(ty) || walk.path.contains(now) {
        return false;
    }
    walk.seen.push(ty.clone());
    walk.path.push(now.clone());
    let found = inner
        .iter()
        .any(|t| leads_back(t, name, types, payloads, walk));
    walk.path.pop();
    found
}

/// Collects variant payloads keyed by `Enum.Variant` so variants are never
/// separated from their owning enum.
pub(crate) fn collect_payloads(
    program: &Program,
    enums: &HashMap<String, Vec<String>>,
    types: &HashMap<String, TypeInfo>,
    sink: &mut Sink,
) -> HashMap<String, Vec<(String, Ty)>> {
    let mut out = HashMap::new();
    for e in &program.enums {
        for v in &e.variants {
            let mut fields: Vec<(String, Ty)> = Vec::new();
            for f in &v.fields {
                if fields.iter().any(|(n, _)| *n == f.name) {
                    sink.error(
                        codes::E3003,
                        format!("`{}` is already declared", f.name),
                        f.name_span,
                    );
                    continue;
                }
                match resolve_ty(&f.ty, enums, types) {
                    Some(t) => fields.push((f.name.clone(), t)),
                    None => sink.error(
                        codes::E4002,
                        format!("unknown type `{}`", f.ty),
                        f.ty.span,
                    ),
                }
            }
            if !fields.is_empty() {
                out.insert(format!("{}.{}", e.name, v.name), fields);
            }
        }
    }
    out
}
