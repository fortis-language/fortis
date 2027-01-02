//! Postconditions: checks the subset allowed in `ensures` clauses and turns
//! every clause into one normalized formula.

use fortis_graph::ensures::{Contract, Formula, Origin, Path, Step, Term};
use fortis_graph::facts::valued;

use super::*;
use crate::write_analysis::may_mutate;

/// A name visible in a formula, or the reason it cannot be used.
type Named = Result<(Path, Ty), (String, Option<&'static str>)>;

/// Methods that only read, so that they are unsupported rather than impure.
const READERS: [&str; 13] = [
    "all", "at", "copy", "count", "first", "found", "get", "is_empty",
    "keys", "last", "len", "ref", "values",
];

/// The first part of a clause that no formula can state, by its shape alone.
fn outside(e: &Expr, top: bool) -> Option<Diagnostic> {
    let impure = |what: &str| {
        Some(
            Diagnostic::error(
                codes::E6002,
                format!("{what} is not allowed in `ensures`"),
                e.span,
            )
            .with_note(
                "a postcondition is pure: it calls nothing, changes \
                 nothing, and leaves nowhere",
            ),
        )
    };
    let beyond = |what: &str| {
        Some(unsupported(
            e.span,
            format!("{what} is not supported in `ensures`"),
        ))
    };
    match &e.kind {
        ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Name(_) => None,
        ExprKind::Unary { op: UnOp::Not, value } => {
            outside(value, false)
        }
        ExprKind::Unary { op: UnOp::Neg, value }
            if matches!(value.kind, ExprKind::Int(_)) =>
        {
            None
        }
        ExprKind::Unary { op: UnOp::Deref, .. } => {
            beyond("reading through a pointer")
        }
        ExprKind::Unary { op: UnOp::Addr | UnOp::AddrMut, .. } => {
            beyond("taking an address")
        }
        ExprKind::Binary { op, left, right }
            if *op == BinOp::And
                || *op == BinOp::Or
                || comparison(*op) =>
        {
            outside(left, false).or_else(|| outside(right, false))
        }
        ExprKind::Unary { .. } | ExprKind::Binary { .. } => {
            beyond("arithmetic")
        }
        ExprKind::Chain { first, rest } => outside(first, false)
            .or_else(|| {
                rest.iter().find_map(|(_, e)| outside(e, false))
            }),
        ExprKind::Member { base, path: false, .. } => {
            outside(base, false)
        }
        ExprKind::Member { .. } => {
            beyond("comparing with a variant").map(|d| {
                d.with_help("write `ensures match name { ... }`")
            })
        }
        ExprKind::MethodCall { base, name, args, .. } => {
            if name == "has" && args.len() == 1 {
                outside(base, false).or_else(|| outside(&args[0], false))
            } else if name == "len" && args.is_empty() {
                outside(base, false)
            } else if READERS.contains(&name.as_str())
                || BinOp::from_method(name).is_some()
                || Numeric::from_method(name).is_some()
            {
                beyond(&format!("method `.{name}`"))
            } else {
                impure(&format!("calling `.{name}`"))
            }
        }
        ExprKind::Match(m) if top => {
            m.arms.iter().find_map(|a| outside(&a.value, false))
        }
        ExprKind::Match(_) => beyond("a nested `match`"),
        ExprKind::Call { callee, .. } => {
            impure(&format!("calling `{callee}`"))
        }
        ExprKind::CallValue { .. } => impure("calling a function value"),
        ExprKind::Create { .. } => impure("creating a cell"),
        ExprKind::Ask(_) => impure("a message to a cell"),
        ExprKind::Try { question, .. } => impure(
            if question.is_some() {
                "`?`"
            } else {
                "`.or_return()`"
            },
        ),
        ExprKind::Block(_)
        | ExprKind::Arena(_)
        | ExprKind::ChainCall { .. }
        | ExprKind::Fn(_) => impure("a block"),
        _ => beyond("this expression"),
    }
}

fn comparison(op: BinOp) -> bool {
    matches!(
        op,
        BinOp::Eq
            | BinOp::Ne
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge
    )
}

fn unsupported(at: Span, says: impl Into<String>) -> Diagnostic {
    Diagnostic::error(codes::E6022, says.into(), at).with_note(
        "a postcondition uses `!`, `&&`, `||`, comparisons of integers, \
         fields, `.len()`, `.has()`, and one `match` on the result",
    )
}

fn step(path: &Path, step: Step, ty: &Ty) -> Path {
    let mut path = path.clone();
    path.steps.push((step, valued(Some(ty))));
    path
}

impl<'a> Checker<'a> {
    /// Checks the `ensures` clauses, records their formulas, and reserves the
    /// result name for the body.
    pub(crate) fn postconditions(&mut self, f: &Function) {
        let entry = self.names(f, false);
        let mut contract = Contract {
            requires: f
                .requires
                .iter()
                .filter_map(|c| self.formula(&entry, c).ok())
                .collect(),
            ensures: Vec::new(),
            writes: self
                .functions
                .get(f.name.as_str())
                .is_none_or(|s| {
                    s.refused
                        || s.params
                            .iter()
                            .any(|ty| self.may_write(ty, &self.caps))
                }),
        };
        let result = f.result_name.as_ref().filter(|(name, at)| {
            self.result_name_free(name, *at)
        });
        self.scopes.push(HashMap::new());
        let mut exit = self.names(f, true);
        if let (Some((name, _)), Some(ty)) = (result, &self.result) {
            let ty = ty.clone();
            let path =
                Path { origin: Origin::Result, steps: Vec::new() };
            exit.push((name.clone(), Ok((path, ty.clone()))));
            self.bind_here(name, ty, BindKind::Other);
        }
        for clause in &f.ensures {
            if let Some(formula) = self.clause(&exit, f, clause) {
                contract.ensures.push((formula, clause.span));
            }
        }
        self.scopes.pop();
        if let Some((name, _)) = result {
            self.bind_here(name, Ty::Unit, BindKind::ReturnName);
        }
        self.notes.ensures.0.insert(f.name.clone(), contract);
    }

    /// Whether a call may change something of the caller through this parameter.
    pub(crate) fn may_write(
        &self,
        ty: &Ty,
        bounds: &HashMap<String, Caps>,
    ) -> bool {
        may_mutate(ty, self.types, self.payloads, bounds)
            || reaches(ty, self.types, self.payloads, &|t| {
                matches!(
                    t,
                    Ty::Fn(_) | Ty::Cell(_) | Ty::Addr(_) | Ty::Arena
                )
            })
    }

    /// Whether a method may change something through its receiver's fields.
    /// A type variable cannot be used as a place to write through inside
    /// the declaring type's own methods.
    pub(crate) fn receiver_writes(&self, ty: &Ty) -> bool {
        let bounds: HashMap<String, Caps> = self
            .generics
            .iter()
            .map(|g| (g.clone(), Caps::NONE.with(Capability::Printable)))
            .collect();
        self.may_write(ty, &bounds)
    }

    fn result_name_free(&mut self, name: &str, at: Span) -> bool {
        if name == "state" {
            self.sink.push(
                Diagnostic::error(
                    codes::E3006,
                    "`state` is reserved: a result cannot take its name",
                    at,
                )
                .with_note("give the result another name"),
            );
            return false;
        }
        if self.lookup(name).is_none() {
            return true;
        }
        self.sink.push(
            Diagnostic::error(
                codes::E3004,
                format!("name `{name}` is already taken"),
                at,
            )
            .with_label("the result needs a name of its own"),
        );
        false
    }

    /// Reports a use of the result name in executable code.
    pub(crate) fn return_name_used(&mut self, name: &str, at: Span) {
        self.sink.push(
            Diagnostic::error(
                codes::E6023,
                format!("`{name}` names the result only in `ensures`"),
                at,
            )
            .with_note("while the body runs, no such variable exists")
            .with_help(
                "declare a variable under another name and return it",
            ),
        );
    }

    /// Reports a declaration in the body that takes the result name.
    /// Returns whether the name is the result name.
    pub(crate) fn takes_return_name(
        &mut self,
        name: &str,
        at: Span,
    ) -> bool {
        let taken = self
            .lookup(name)
            .is_some_and(|b| b.kind == BindKind::ReturnName);
        if taken {
            self.sink.push(
                Diagnostic::error(
                    codes::E3004,
                    format!("`{name}` is the name of the result"),
                    at,
                )
                .with_label("this name belongs to `ensures`")
                .with_note("choose another name for the variable"),
            );
        }
        taken
    }

    /// Parameters as a formula sees them: on entry, or after the return.
    fn names(&self, f: &Function, exit: bool) -> Vec<(String, Named)> {
        f.params
            .iter()
            .enumerate()
            .filter_map(|(i, p)| {
                let ty = self.lookup(&p.name)?.ty.clone();
                let path =
                    Path { origin: Origin::Param(i), steps: Vec::new() };
                let name = &p.name;
                let viewed = matches!(
                    ty,
                    Ty::Ref(_)
                        | Ty::MutRef(_)
                        | Ty::Span(_)
                        | Ty::MutSpan(_)
                );
                // A struct is moved even when it could be copied.
                let given = !viewed
                    && (matches!(ty, Ty::Data(..)) || !self.copyable(&ty));
                let named = if !exit {
                    Ok((path, ty))
                } else if given {
                    Err((
                        format!(
                            "`{name}` is given into ownership and is \
                             gone after the call"
                        ),
                        Some("pass it by reference: `Ref<T>`"),
                    ))
                } else if viewed && p.is_mut {
                    Err((
                        format!(
                            "`{name}` is `mut`: it can look at another \
                             place when the body ends"
                        ),
                        None,
                    ))
                } else {
                    Ok((path, ty))
                };
                Some((name.clone(), named))
            })
            .collect()
    }

    fn clause(
        &mut self,
        names: &[(String, Named)],
        f: &Function,
        clause: &EnsureClause,
    ) -> Option<Formula> {
        let e = &clause.condition;
        if let Some(said) = outside(e, true) {
            self.sink.push(said);
            return None;
        }
        if let ExprKind::Match(m) = &e.kind {
            let result = f.result_name.as_ref().map(|(name, _)| name);
            if !matches!(&m.scrutinee.kind, ExprKind::Name(n)
                if Some(n) == result)
            {
                self.sink.push(unsupported(
                    m.scrutinee.span,
                    "`match` in `ensures` looks at the result by its name",
                ));
                return None;
            }
        }
        let before = self.sink.error_count();
        let ty = self.expr(e, Some(&Ty::Bool))?;
        if self.sink.error_count() != before {
            return None;
        }
        if ty != Ty::Bool {
            self.sink.push(
                Diagnostic::error(
                    codes::E4020,
                    format!(
                        "an `ensures` clause gives `bool`, but this is \
                         `{}`",
                        ty.name()
                    ),
                    e.span,
                )
                .with_note("compare: `ensures count > 0`"),
            );
            return None;
        }
        self.formula(names, e)
            .map_err(|said| self.sink.push(said))
            .ok()
    }

    /// Normalizes a condition that has already been typed.
    fn formula(
        &self,
        names: &[(String, Named)],
        e: &Expr,
    ) -> Result<Formula, Diagnostic> {
        let compare = |op: BinOp, a: &Expr, b: &Expr| {
            for side in [a, b] {
                let ty = self.typed.get(side.id).map(Ty::behind);
                if !comparison(op) || !matches!(ty, Some(Ty::Int(_))) {
                    return Err(unsupported(
                        side.span,
                        "only integers are compared in `ensures`",
                    ));
                }
            }
            let (a, b) = (self.term(names, a)?, self.term(names, b)?);
            Ok(Formula::Compare(op, a, b))
        };
        match &e.kind {
            ExprKind::Bool(b) => Ok(Formula::Bool(*b)),
            ExprKind::Unary { op: UnOp::Not, value } => {
                Ok(not(self.formula(names, value)?))
            }
            ExprKind::Binary { op: BinOp::And, left, right } => {
                Ok(Formula::And(
                    Box::new(self.formula(names, left)?),
                    Box::new(self.formula(names, right)?),
                ))
            }
            ExprKind::Binary { op: BinOp::Or, left, right } => {
                Ok(not(Formula::And(
                    Box::new(not(self.formula(names, left)?)),
                    Box::new(not(self.formula(names, right)?)),
                )))
            }
            ExprKind::Binary { op, left, right } => {
                compare(*op, left, right)
            }
            ExprKind::Chain { first, rest } => {
                let mut left = &**first;
                let mut out: Option<Formula> = None;
                for (op, right) in rest {
                    let link = compare(*op, left, right)?;
                    out = Some(match out {
                        Some(f) => {
                            Formula::And(Box::new(f), Box::new(link))
                        }
                        None => link,
                    });
                    left = right;
                }
                out.ok_or_else(|| unsupported(e.span, "nothing is compared"))
            }
            ExprKind::MethodCall {
                base,
                name,
                args,
                ..
            } if name == "has" && args.len() == 1 => {
                let key = self.term(names, &args[0])?;
                let (path, ty) = self.path(names, base)?;
                match ty.behind() {
                    Ty::Map(..) => Ok(Formula::WithinMap(key, path)),
                    _ => Err(unsupported(
                        base.span,
                        "`has` looks into a map",
                    )),
                }
            }
            ExprKind::Match(m) => self.cases(names, m),
            _ => match self.typed.get(e.id) {
                Some(Ty::Bool) => {
                    Ok(Formula::Truth(self.term(names, e)?))
                }
                _ => Err(unsupported(e.span, "this is not a condition")),
            },
        }
    }

    fn term(
        &self,
        names: &[(String, Named)],
        e: &Expr,
    ) -> Result<Term, Diagnostic> {
        let int = |text: &str| {
            text.replace('_', "").parse().map(Term::Int).map_err(|_| {
                unsupported(e.span, "this number is not supported")
            })
        };
        match &e.kind {
            ExprKind::Int(text) => return int(text),
            ExprKind::Unary { op: UnOp::Neg, value } => {
                if let ExprKind::Int(text) = &value.kind {
                    return int(&format!("-{text}"));
                }
            }
            ExprKind::Name(name)
                if !names.iter().any(|(n, _)| n == name)
                    && self.consts.contains_key(name)
                    && matches!(
                        self.typed.get(e.id),
                        Some(Ty::Int(_) | Ty::Bool)
                    ) =>
            {
                return Ok(Term::Const(name.clone()));
            }
            _ => {}
        }
        let (path, ty) = self.path(names, e)?;
        if matches!(ty, Ty::Int(_) | Ty::Bool | Ty::Char) {
            Ok(Term::Path(path))
        } else {
            Err(unsupported(
                e.span,
                format!(
                    "a value of type `{}` is not supported in `ensures`",
                    ty.name()
                ),
            ))
        }
    }

    fn path(
        &self,
        names: &[(String, Named)],
        e: &Expr,
    ) -> Result<(Path, Ty), Diagnostic> {
        let (base, next) = match &e.kind {
            ExprKind::Name(name) => {
                let named =
                    names.iter().rev().find(|(n, _)| n == name);
                return match named {
                    Some((_, Ok((path, ty)))) => {
                        Ok((path.clone(), ty.clone()))
                    }
                    Some((_, Err((says, help)))) => {
                        let said = unsupported(e.span, says.clone());
                        Err(match help {
                            Some(help) => said.with_help(*help),
                            None => said,
                        })
                    }
                    None => Err(unsupported(
                        e.span,
                        format!("`{name}` cannot be used in `ensures`"),
                    )),
                };
            }
            ExprKind::Member { base, name, .. } => {
                (base, Step::Field(name.clone()))
            }
            ExprKind::MethodCall { base, name, args, .. }
                if name == "len" && args.is_empty() =>
            {
                (base, Step::Len)
            }
            _ => {
                return Err(unsupported(
                    e.span,
                    "this expression is not supported in `ensures`",
                ));
            }
        };
        let (path, owner) = self.path(names, base)?;
        let fits = match next {
            Step::Len => matches!(
                owner.behind(),
                Ty::List(_) | Ty::Map(..) | Ty::Str
            ),
            _ => matches!(owner.behind(), Ty::Data(..)),
        };
        let ty = self.typed.get(e.id).filter(|_| fits).ok_or_else(|| {
            unsupported(
                base.span,
                format!(
                    "reading through `{}` is not supported in `ensures`",
                    owner.name()
                ),
            )
        })?;
        Ok((step(&path, next, ty.behind()), ty.behind().clone()))
    }

    /// Turns the arms into a chain of conditions. The match is complete, so
    /// the last arm takes everything that is left.
    fn cases(
        &self,
        names: &[(String, Named)],
        m: &MatchExpr,
    ) -> Result<Formula, Diagnostic> {
        let (subject, ty) = self.path(names, &m.scrutinee)?;
        let mut out: Option<Formula> = None;
        for arm in m.arms.iter().rev() {
            let mut inner = names.to_vec();
            let mut asked = Vec::new();
            match &arm.pattern {
                Pattern::Wildcard => {}
                Pattern::Absent(_) => {
                    let present = Formula::Present(subject.clone());
                    asked.push(Formula::Not(Box::new(present)));
                    if matches!(
                        &ty,
                        Ty::Optional(_, faults)
                            if faults.has_named()
                    ) {
                        asked.push(Formula::Is(
                            subject.clone(),
                            "~".to_string(),
                        ));
                    }
                }
                Pattern::Unit(_) => {
                    asked.push(Formula::Present(subject.clone()));
                }
                Pattern::Fault { inner: fault, .. }
                    if matches!(&**fault, Pattern::Wildcard) =>
                {
                    asked.push(Formula::Not(Box::new(
                        Formula::Present(subject.clone()),
                    )));
                }
                Pattern::Fault {
                    id,
                    inner: fault,
                    ..
                } => {
                    let Some(atom) =
                        self.notes.fault_atoms.get(*id).cloned()
                    else {
                        return Err(pattern_refused(arm.span));
                    };
                    let key = format!("~{}", atom.key());
                    let is_key = if atom.mentions_var(None) {
                        format!("?{key}")
                    } else {
                        key.clone()
                    };
                    match &**fault {
                        Pattern::Wildcard => {
                            asked.push(Formula::Not(Box::new(
                                Formula::Present(subject.clone()),
                            )));
                        }
                        Pattern::Typed { name, .. } => {
                            asked.push(Formula::Is(
                                subject.clone(),
                                is_key.clone(),
                            ));
                            let path = step(
                                &subject,
                                Step::Field(key),
                                &atom,
                            );
                            inner.push((
                                name.clone(),
                                Ok((path, atom)),
                            ));
                        }
                        Pattern::Record {
                            fields, ..
                        } => {
                            asked.push(Formula::Is(
                                subject.clone(),
                                is_key.clone(),
                            ));
                            let path = step(
                                &subject,
                                Step::Field(key),
                                &atom,
                            );
                            let Ty::Data(owner, args) =
                                &atom
                            else {
                                return Err(pattern_refused(
                                    arm.span,
                                ));
                            };
                            let Some(info) =
                                self.types.get(owner)
                            else {
                                return Err(pattern_refused(
                                    arm.span,
                                ));
                            };
                            let bound = bind_of(
                                &info.generics,
                                args,
                            );
                            for field in fields {
                                let Some((_, fty, _)) = info
                                    .fields
                                    .iter()
                                    .find(|(n, _, _)| {
                                        *n == field.name
                                    })
                                else {
                                    return Err(
                                        pattern_refused(
                                            arm.span,
                                        ),
                                    );
                                };
                                let fty = Self::substitute(
                                    fty, &bound,
                                );
                                match &field.pattern {
                                    Pattern::Wildcard => {}
                                    Pattern::Bind {
                                        name, ..
                                    } => {
                                        let at = step(
                                            &path,
                                            Step::Field(
                                                field
                                                    .name
                                                    .clone(),
                                            ),
                                            &fty,
                                        );
                                        inner.push((
                                            name.clone(),
                                            Ok((at, fty)),
                                        ));
                                    }
                                    _ => {
                                        return Err(
                                            pattern_refused(
                                                arm.span,
                                            ),
                                        )
                                    }
                                }
                            }
                        }
                        Pattern::VariantWith {
                            base,
                            variant,
                            args,
                            ..
                        } => {
                            let ExprKind::Name(owner) =
                                &base.kind
                            else {
                                return Err(pattern_refused(
                                    arm.span,
                                ));
                            };
                            asked.push(Formula::Is(
                                subject.clone(),
                                is_key.clone(),
                            ));
                            let path = step(
                                &subject,
                                Step::Field(key),
                                &atom,
                            );
                            asked.push(Formula::Is(
                                path.clone(),
                                format!("{owner}::{variant}"),
                            ));
                            let fields = self
                                .payload(owner, variant);
                            for (arg, (field, fty)) in args
                                .iter()
                                .zip(
                                    fields.into_iter().flatten(),
                                )
                            {
                                match arg {
                                    Pattern::Wildcard => {}
                                    Pattern::Bind {
                                        name, ..
                                    } => {
                                        let at = step(
                                            &path,
                                            Step::Field(
                                                format!(
                                                    "{variant}.{field}"
                                                ),
                                            ),
                                            fty,
                                        );
                                        inner.push((
                                            name.clone(),
                                            Ok((
                                                at,
                                                fty.clone(),
                                            )),
                                        ));
                                    }
                                    _ => {
                                        return Err(
                                            pattern_refused(
                                                arm.span,
                                            ),
                                        )
                                    }
                                }
                            }
                        }
                        Pattern::Literal(v) => {
                            let Some((owner, variant)) =
                                patterns::member_variant(v)
                            else {
                                return Err(pattern_refused(
                                    arm.span,
                                ));
                            };
                            asked.push(Formula::Is(
                                subject.clone(),
                                is_key.clone(),
                            ));
                            let path = step(
                                &subject,
                                Step::Field(key),
                                &atom,
                            );
                            asked.push(Formula::Is(
                                path,
                                format!("{owner}::{variant}"),
                            ));
                        }
                        _ => {
                            return Err(pattern_refused(arm.span))
                        }
                    }
                }
                Pattern::Typed { id, name, .. } => {
                    let peeled =
                        self.notes.peels.get(*id).copied().unwrap_or(0);
                    let mut path = subject.clone();
                    let mut here = &ty;
                    for _ in 0..peeled {
                        asked.push(Formula::Present(path.clone()));
                        if let Ty::Optional(next, _) = here {
                            here = next;
                        }
                        path = step(&path, Step::Payload, here);
                    }
                    inner.push((name.clone(), Ok((path, here.clone()))));
                }
                Pattern::Literal(v) if matches!(ty, Ty::Enum(_)) => {
                    let Some((owner, variant)) =
                        patterns::member_variant(v)
                    else {
                        return Err(pattern_refused(arm.span));
                    };
                    asked.push(Formula::Is(
                        subject.clone(),
                        format!("{owner}::{variant}"),
                    ));
                }
                Pattern::VariantWith { base, variant, args, .. } => {
                    let ExprKind::Name(owner) = &base.kind else {
                        return Err(pattern_refused(arm.span));
                    };
                    asked.push(Formula::Is(
                        subject.clone(),
                        format!("{owner}::{variant}"),
                    ));
                    let fields = self.payload(owner, variant);
                    for (arg, (field, ty)) in
                        args.iter().zip(fields.into_iter().flatten())
                    {
                        match arg {
                            Pattern::Wildcard => {}
                            Pattern::Bind { name, .. } => {
                                let at = Step::Field(format!(
                                    "{variant}.{field}"
                                ));
                                inner.push((
                                    name.clone(),
                                    Ok((
                                        step(&subject, at, ty),
                                        ty.clone(),
                                    )),
                                ));
                            }
                            _ => return Err(pattern_refused(arm.span)),
                        }
                    }
                }
                _ => return Err(pattern_refused(arm.span)),
            }
            let answer = self.formula(&inner, &arm.value)?;
            out = Some(match out {
                None => answer,
                Some(rest) => {
                    asked.into_iter().rev().fold(answer, |yes, on| {
                        Formula::If(Box::new((on, yes, rest.clone())))
                    })
                }
            });
        }
        out.ok_or_else(|| pattern_refused(m.scrutinee.span))
    }
}

/// Negates a formula, collapsing `!!` so a flat `a || b || c` chain
/// stays one conjunction of negations.
fn not(f: Formula) -> Formula {
    match f {
        Formula::Not(inner) => *inner,
        f => Formula::Not(Box::new(f)),
    }
}

fn pattern_refused(at: Span) -> Diagnostic {
    unsupported(
        at,
        "a `match` in `ensures` takes layers of `~` or whole variants",
    )
}
