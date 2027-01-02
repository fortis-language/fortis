use super::*;

/// Span of a compound assignment from target to end of the right-hand side.
///
/// Used for trap sites and IR placement so diagnostics for `x += 1` highlight
/// the full written assignment.
pub(crate) fn compound_span(a: &AssignStmt) -> Span {
    a.whole_span()
}

/// Returns whether a binary operator can overflow or fail arithmetically.
pub(crate) fn arithmetic(op: BinOp) -> bool {
    matches!(
        op,
        BinOp::Add
            | BinOp::Sub
            | BinOp::Mul
            | BinOp::Div
            | BinOp::Rem
            | BinOp::Shl
            | BinOp::Shr
    )
}

/// How a binding was introduced, used to tailor write-permission diagnostics.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum BindKind {
    Local,
    Param,
    LoopVar,
    StepParam,
    Receiver,
    Const,
    /// Nested function: its name is a function value scoped to the enclosing block.
    Function,
    /// Captured closure variable: a read-only snapshot of an outer value.
    Capture,
    /// Name of the result, reserved for `ensures` clauses.
    ReturnName,
    Other,
    /// Rejected declaration whose error has already been reported. Kept in scope
    /// so later references do not emit spurious undeclared-name errors. Its type
    /// is never read.
    Refused,
}

#[derive(Clone)]
pub(crate) struct Binding {
    pub(crate) ty: Ty,
    pub(crate) is_mut: bool,
    pub(crate) kind: BindKind,
    /// Arm that caught this fault payload with `~c as A`, when bound that way.
    pub(crate) fault_arm: Option<NodeId>,
}

pub(crate) struct Checker<'a> {
    pub(crate) typed: &'a mut Types,
    pub(crate) resolution: &'a Resolution,
    /// Checker notes passed to later stages: single-layer `~` injections and
    /// sites where emptiness or traps can occur.
    pub(crate) notes: &'a mut Notes,
    pub(crate) sink: &'a mut Sink,
    /// Module-level constants, visible in the widest scope.
    pub(crate) consts: &'a HashMap<String, Binding>,
    pub(crate) builtins: &'a HashMap<&'static str, Builtin>,
    /// Signatures of all declared functions for call checking.
    pub(crate) functions: &'a HashMap<&'a str, Signature>,
    /// Declared enums: name mapped to variant names.
    pub(crate) enums: &'a HashMap<String, Vec<String>>,
    /// Declared field-bearing types: name mapped to fields and constructor info.
    pub(crate) types: &'a HashMap<String, TypeInfo>,
    /// Variant payloads: `Enum.Variant` mapped to payload fields.
    pub(crate) payloads: &'a Payloads,
    /// Type layouts matching the backend representation.
    pub(crate) layout: &'a Layout,
    /// Sites that may trap after type checking.
    pub(crate) panics: &'a mut Vec<Span>,
    /// Trap sites that have a checked-optional (`?`/method) alternative: arithmetic
    /// and list indexing. Deliberate stops are excluded so hints do not point elsewhere.
    pub(crate) question_panics: &'a mut Vec<Span>,
    /// Declared return type of the function currently being checked.
    pub(crate) result: Option<Ty>,
    /// Source location of the declared return type, used as the secondary label for `E4006`.
    pub(crate) result_place: Option<TypeExpr>,
    /// Nesting depth of enclosing loops. Zero means `break` and `continue` are invalid.
    pub(crate) loops: u32,
    /// Lexical scopes of enclosing loop bodies, outermost to innermost.
    pub(crate) loop_scopes: Vec<ScopeId>,
    /// Names of type parameters on the function currently being checked.
    pub(crate) generics: Vec<String>,
    /// Capability bounds declared on those type parameters (such as `<T: ordered>`).
    pub(crate) caps: HashMap<String, Caps>,
    /// Effect parameters `(E)` in scope on the current declaration.
    pub(crate) effect_scope: Vec<(String, EffectParamId)>,
    /// Whether the checker is currently inside a constructor body.

    /// Whether the checker is inside a `test` or `scenario` body, which has no return type.
    pub(crate) in_check: bool,
    /// Whether the expression being checked stands as a statement by itself.
    pub(crate) fault_statement: bool,
    /// Whether the next fault expression must create a fresh cause site.
    pub(crate) fresh_fault: bool,
    /// Top-level undo blocks (`~{ ... }`) in the current function body.
    pub(crate) top_undos: BTreeSet<(u32, u32, u32)>,
    /// Places mutated reversibly (`push~`, `put~`) in the current function.
    /// Subsequent mutations to these places in the same function must also be reversible.
    pub(crate) undoable: Vec<(PlaceKey, Span)>,
    /// Local place aliases (such as `view = log.mut_ref()`, `p = &mut log`, `v2 = view`).
    /// `E5024` tracks the canonical place rather than the alias spelling.
    pub(crate) mut_aliases: HashMap<BindingId, PlaceKey>,
    /// Canonical receiver expression for each alias binding, used to build
    /// rollback bases from the root place rather than a branch-local alias.
    pub(crate) mut_alias_bases: HashMap<BindingId, Expr>,
    /// Active reason frames from outermost to innermost: `Ok((id, span))` for an emptiness
    /// handler (`.or_else`, `~` arm, `.or_stop`, `~{ ... }`) and `Err(label)` where a value
    /// is present or pure. `{~}` reads the innermost frame.
    pub(crate) frames: Vec<Result<(NodeId, Span), &'static str>>,
    /// Frame to push when entering the next step block (used by `.or_else`).
    pub(crate) next_frame: Option<Result<(NodeId, Span), &'static str>>,
    /// Name of the type whose constructor is being checked; its struct literal is
    /// allowed only as the constructor's return expression.
    pub(crate) making: Option<String>,
    /// Whether the current expression is the direct return value of a constructor.
    /// Set by `return` and cleared when visiting the literal itself.
    pub(crate) answering: bool,
    pub(crate) in_atomic: bool,
    /// Nesting depth of enclosing arenas. Zero means not inside an arena.
    pub(crate) in_arena: u32,
    /// Body of the innermost enclosing arena. A view may be stored only in a
    /// place declared inside it.
    pub(crate) arena_body: Option<Span>,
    /// Stack of lexical scopes. Each block pushes a map on entry and pops it on
    /// exit; lookup searches from top to bottom so inner bindings shadow outer ones.
    pub(crate) scopes: Vec<HashMap<String, Binding>>,
    /// Base scope index for the current function body so outer local bindings
    /// are hidden. The flag records whether the body is an anonymous function.
    pub(crate) floors: Vec<(usize, bool)>,
    /// Active transactional `match { ... }` frames from outermost to innermost.
    pub(crate) undo_frames: Vec<UndoFrame>,
    /// Announced places where a `Text` name may be read.
    pub(crate) text_name_ok: bool,
}

/// Type-checking state of one transactional `match { ... }` frame.
pub(crate) struct UndoFrame {
    /// Fault atoms accumulated from local exits and tail faults of the block.
    pub(crate) faults: Faults,
    /// Top-level undo block spans of the enclosing body, restored on exit.
    pub(crate) saved_undos: BTreeSet<(u32, u32, u32)>,
    /// Length of `undoable` before entering the block.
    pub(crate) undoable_len: usize,
    /// Loop nesting depth at block entry, for `E5025`.
    pub(crate) loops: u32,
    /// Length of the enclosing loop-scope stack at block entry, so loop-local
    /// bindings from outside this frame are not mistaken for this frame's.
    pub(crate) loop_scopes_len: usize,
    /// Fault expressions whose types become the subject type after the block.
    pub(crate) fault_exprs: Vec<NodeId>,
    /// `in_arena` at block entry: a fault of a block opened inside the arena
    /// stays inside.
    pub(crate) arenas: u32,
}

impl<'a> Checker<'a> {
    /// Rejects displaying a value that may be absent.
    ///
    /// Displaying reads a value, and absence has no value to read until handled.
    /// Type parameters are rejected for the same reason: callers may pass `~T`.
    pub(crate) fn refuse_show(&mut self, ty: &Ty, at: Span) {
        let says = if matches!(ty, Ty::Optional(..) | Ty::Var(_)) {
            format!(
                "`{}` may be absent: a string shows a value, not an \
                 absence",
                ty.name()
            )
        } else {
            format!(
                "`{}` may hold an absence: a string shows a value, not \
                 an absence",
                ty.name()
            )
        };
        let note = match ty {
            Ty::Optional(..) => {
                "decide whether there is a value first: `.or(...)`"
            }
            Ty::Var(_) => {
                "a type parameter may stand for `~T`: show a value \
                 whose type is known"
            }
            _ => "reach the absent part first, then show the value",
        };
        self.sink.push(
            Diagnostic::error(codes::E4006, says, at).with_note(note),
        );
    }

    pub(crate) fn check_printable(&mut self, ty: &Ty, at: Span) -> bool {
        if holds_optional(ty, self.types, self.payloads) {
            self.refuse_show(ty, at);
            return false;
        }
        let tables = self.tables();
        let env = cap_env(&self.caps);
        let cap = Capability::Printable;
        if capabilities::has_capability(ty, cap, &env, &tables) {
            return true;
        }
        let mut said = Diagnostic::error(
            codes::E4006,
            format!("`{}` has no printed form", ty.name()),
            at,
        );
        if let Some(name) = capabilities::missing(ty, cap, &env, &tables) {
            said = said.with_note(format!(
                "declare the parameter as `<{name}: printable>`"
            ));
        }
        self.sink.push(said);
        false
    }

    /// Reports the error a string slot would give for `ty`; returns whether
    /// the value can be shown in a string.
    pub(crate) fn check_shown(&mut self, ty: &Ty, at: Span) -> bool {
        if matches!(ty, Ty::Arena | Ty::Span(_) | Ty::MutSpan(_)) {
            self.sink.push(
                Diagnostic::error(
                    codes::E4027,
                    format!(
                        "`{}` cannot be inserted into a string",
                        ty.name()
                    ),
                    at,
                )
                .with_note("show what you read from it"),
            );
            return false;
        }
        self.check_printable(ty, at)
    }

    /// Completes an argument mismatch between `got` and `want`. When `want`
    /// is `Text` and `got` cannot be shown in a string, reports the slot
    /// error at the argument and returns `None`.
    pub(crate) fn mismatch(
        &mut self,
        said: Diagnostic,
        arg: &Expr,
        got: &Ty,
        want: &Ty,
    ) -> Option<Diagnostic> {
        if *want != Ty::Text {
            return Some(said);
        }
        if !self.check_shown(got, arg.span) {
            return None;
        }
        let help = match &arg.kind {
            ExprKind::Name(name) => format!("write `\"{{{name}}}\"`"),
            _ => "write the value inside a string: `\"{...}\"`".to_string(),
        };
        Some(said.with_help(help))
    }

    /// Checks an expression in an argument position, announcing a `Text`
    /// argument whose parameter is `Text`.
    pub(crate) fn arg_expr(
        &mut self,
        e: &Expr,
        want: Option<&Ty>,
    ) -> Option<Ty> {
        if want == Some(&Ty::Text)
            && !matches!(&e.kind, ExprKind::Name(_) | ExprKind::Str(_))
        {
            return self.expr(e, None);
        }
        let allow = matches!(&e.kind, ExprKind::Name(_))
            && want == Some(&Ty::Text);
        let saved = self.text_name_ok;
        if allow {
            self.text_name_ok = true;
        }
        let got = self.expr(e, want);
        self.text_name_ok = saved;
        got
    }

    /// Type-checks an expression. Returns `None` if an error was already reported.
    ///
    /// `expected` flows top-down primarily to give integer literals (like `200`)
    /// and empty literals their concrete type from the surrounding place.
    pub(crate) fn expr(&mut self, e: &Expr, expected: Option<&Ty>) -> Option<Ty> {
        self.note_sites(e);
        let ty = match &e.kind {
            ExprKind::Int(text) => {
                self.int_literal(text, e.span, payload(expected))
            }
            ExprKind::Dec(text) => {
                self.dec_literal(text, e.span);
                Some(Ty::Decimal)
            }
            ExprKind::Float(text) => {
                let bits = match payload(expected) {
                    Some(Ty::Float(bits)) => *bits,
                    _ => 64,
                };
                self.float_holds(text, bits, e.span);
                Some(Ty::Float(bits))
            }
            ExprKind::Bool(_) => Some(Ty::Bool),
            ExprKind::Char(_) => Some(Ty::Char),
            ExprKind::Str(parts) => {
                for p in parts {
                    if let StrPart::Why(at) = p {
                        self.reason_shown(*at);
                        continue;
                    }
                    let StrPart::Expr(x) = p else { continue };
                    let allow = matches!(&x.kind, ExprKind::Name(_));
                    let saved = self.text_name_ok;
                    if allow {
                        self.text_name_ok = true;
                    }
                    let got = self.expr(x, None);
                    self.text_name_ok = saved;
                    let Some(t) = got else {
                        continue;
                    };
                    self.check_shown(&t, x.span);
                }
                if expected == Some(&Ty::Text) {
                    Some(Ty::Text)
                } else {
                    Some(Ty::Str)
                }
            }
            ExprKind::Name(name) => {
                if name == "_" {
                    self.wildcard_read(e.span);
                    return None;
                }
                match self.lookup(name) {
                    Some(b) if b.kind == BindKind::Refused => None,
                    Some(b) if b.kind == BindKind::ReturnName => {
                        self.return_name_used(name, e.span);
                        None
                    }
                    Some(b) if b.ty == Ty::Text && !self.text_name_ok => {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E5033,
                                "`Text` is only shown or passed on",
                                e.span,
                            )
                            .with_help(format!(
                                "write `\"{{{name}}}\"` or pass it to a \
                                 `Text` parameter"
                            )),
                        );
                        None
                    }
                    Some(b) => Some(b.ty.clone()),
                    None if self.functions.contains_key(name.as_str()) => {
                        self.function_value(name, e.span)
                    }
                    None => {
                        if self.hidden_outer(name) {
                            self.hidden_name(name, e.span);
                        } else {
                            self.undeclared(name, e.span);
                        }
                        None
                    }
                }
            }
            ExprKind::Unary { op, value } => {
                let expected = payload(expected);
                let unsigned_expected = matches!(expected,
                    Some(t) if t.is_number() && !t.is_signed_number());
                if let (UnOp::Neg, ExprKind::Int(text), false) =
                    (op, &value.kind, unsigned_expected)
                {
                    let signed = String::from("-") + text;
                    self.int_literal(&signed, e.span, expected)
                } else if matches!(op, UnOp::Addr | UnOp::AddrMut) {
                    self.addr_expr(*op, value, e.span)
                } else {
                    let t = self.expr(value, expected)?;
                    match op {
                        UnOp::Neg if t.is_signed_number() => Some(t),
                        UnOp::Neg => {
                            self.sink.error(
                                codes::E4017,
                                format!(
                                    "`-` does not apply to `{}`",
                                    t.name()
                                ),
                                e.span,
                            );
                            None
                        }
                        UnOp::Not if t == Ty::Bool => Some(Ty::Bool),
                        UnOp::Not => {
                            self.sink.error(
                                codes::E4017,
                                format!(
                                    "`!` applies to `bool`, not to \
                                     `{}`",
                                    t.name()
                                ),
                                e.span,
                            );
                            None
                        }
                        UnOp::Deref => match t {
                            Ty::Ptr(inner) | Ty::MutPtr(inner) => {
                                Some(*inner)
                            }
                            other => {
                                self.sink.error(
                                    codes::E4017,
                                    format!(
                                        "`*` applies to a pointer, \
                                         not to `{}`",
                                        other.name()
                                    ),
                                    e.span,
                                );
                                None
                            }
                        },
                        UnOp::Addr | UnOp::AddrMut => unreachable!(),
                    }
                }
            }
            ExprKind::Binary { op, left, right } => {
                self.binary(*op, left, right, e.span, expected)
            }
            ExprKind::Create { name, args } => {
                self.create(name, args, e.span)
            }
            ExprKind::Arena(a) => self.arena(a),
            ExprKind::Block(b) => self.block_value(b, expected),
            ExprKind::ChainCall {
                base,
                op,
                op_span,
                block,
            } => self.chain_call(base, *op, *op_span, block),
            ExprKind::SearchCall {
                base,
                op,
                op_span,
                head,
            } => self.search_call(
                e.id, base, *op, *op_span, e.span, head, payload(expected),
            ),
            ExprKind::Chain { first, rest } => {
                let mut prev =
                    self.expr(first, None).map(|t| t.behind().clone());
                for (op, next) in rest {
                    let t = self
                        .expr(next, prev.as_ref())
                        .map(|t| t.behind().clone());
                    self.same_type(&prev, &t, next.span);
                    if let Some(ty) = &t {
                        self.ordered(*op, ty, next.span);
                    }
                    prev = t;
                }
                Some(Ty::Bool)
            }
            ExprKind::Call {
                callee,
                generic_args,
                args,
            } => {
                if self.lookup(callee).is_some_and(|b| {
                    b.kind != BindKind::Const || !generic_args.is_empty()
                }) {
                    self.call_local(callee, generic_args, args, e.span)
                } else {
                    self.call(e.id, callee, generic_args, args, e.span, expected)
                }
            }
            ExprKind::CallValue { callee, args } => self.call_value(callee, args, e.span),
            ExprKind::Fn(f) => self.anonymous_function(f, e.span),
            ExprKind::Match(m) => self.match_expr(m, e.span, expected),
            ExprKind::StructLit {
                name,
                generic_args,
                fields,
            } => self.struct_lit(
                name,
                generic_args,
                fields,
                e.span,
                expected,
            ),
            ExprKind::MethodCall {
                base,
                name,
                name_span,
                args,
            } => {
                let post_cell = match &base.kind {
                    ExprKind::MethodCall {
                        base: cell,
                        name: method,
                        args: none,
                        ..
                    } if method == "post" && none.is_empty() => {
                        Some(cell.clone())
                    }
                    _ => None,
                };
                if let Some(cell) = post_cell {
                    let message = Expr {
                        id: e.id,
                        span: e.span,
                        kind: ExprKind::MethodCall {
                            base: cell,
                            name: name.clone(),
                            name_span: *name_span,
                            args: args.clone(),
                        },
                    };
                    self.post(&message);
                    Some(Ty::Unit)
                } else {
                    self.method_call(
                        e.id, base, name, *name_span, args, expected,
                        e.span,
                    )
                }
            }
            ExprKind::VariantLit {
                base,
                variant,
                variant_span,
                generic_args: _,
                fields,
            } => {
                self.variant_lit(base, variant, *variant_span, fields)
            }
            ExprKind::ListLit(items) => {
                self.list_lit(items, e.span, payload(expected))
            }
            ExprKind::Range { start, end } => self.range_value(
                start.as_deref(),
                end.as_deref(),
                payload(expected),
                e.span,
            ),
            ExprKind::Index { base, at } => {
                let owner = self.expr(base, None)?;
                self.item_at(owner.behind(), at, e.span, true)
            }
            ExprKind::Empty => self.empty_literal(e.span, expected),
            ExprKind::Fault(inner) => {
                self.fault_expr(e, inner, expected)
            }
            ExprKind::Member {
                base,
                name,
                name_span,
                path,
            } => {
                if matches!(&base.kind, ExprKind::Name(n) if n == "_") {
                    self.wildcard_read(e.span);
                    return None;
                }
                self.variant_path(base, name, e.span, *path)?;
                self.member(base, name, *name_span, *path)
            }
            ExprKind::Ask(inner) => self.ask(inner, e.span),
            ExprKind::Try {
                base,
                fault,
                question,
            } => self.try_expr(e, base, fault.as_deref(), *question),
        };
        let numeric_fault =
            matches!(ty.as_ref(), Some(Ty::Int(_) | Ty::Decimal));
        let float_fault = matches!(ty.as_ref(), Some(Ty::Float(_)));
        let may_panic = match &e.kind {
            ExprKind::Binary { op, .. } => {
                (numeric_fault || float_fault) && arithmetic(*op)
            }
            ExprKind::Unary {
                op: UnOp::Neg,
                value,
            } => {
                numeric_fault
                    && !matches!(value.kind, ExprKind::Int(_))
            }
            ExprKind::Index { .. } | ExprKind::Arena(_) => {
                ty.is_some()
            }
            ExprKind::MethodCall { .. } => false,
            _ => false,
        };
        let question = match &e.kind {
            ExprKind::Binary { op, .. } => {
                (numeric_fault || float_fault) && arithmetic(*op)
            }
            ExprKind::Unary {
                op: UnOp::Neg,
                value,
            } => {
                numeric_fault
                    && !matches!(value.kind, ExprKind::Int(_))
            }
            ExprKind::Index { .. } => ty.is_some(),
            _ => false,
        };
        if may_panic {
            self.panics.push(e.span);
            if question {
                self.question_panics.push(e.span);
            }
        }
        if let Some(t) = &ty {
            self.typed.insert(e.id, t.clone());
        }
        self.note_answer_sites(e);
        ty
    }

    /// Checks checked arithmetic methods (returning `~T` instead of trapping)
    /// and explicit numeric conversion methods (`to_...`).
    pub(crate) fn arith_method(
        &mut self,
        owner: &Ty,
        name: &str,
        span: Span,
        args: &[Expr],
    ) -> Option<Ty> {
        if let Some(to) = Numeric::from_method(name) {
            return self.conversion(owner, to, name, span, args);
        }
        let op = BinOp::from_method(name);
        if op.is_none() && name != "neg" {
            self.sink.push(
                Diagnostic::error(
                    codes::E4012,
                    format!(
                        "`{}` has no method `{name}`",
                        owner.name()
                    ),
                    span,
                )
                .with_note("there are: add, sub, mul, div, rem, neg, \
                            shl, shr, to_i8 ... to_i128, to_u8 ... \
                            to_u64, to_f32, to_f64, to_decimal"),
            );
            return None;
        }
        if name == "neg" && matches!(owner, Ty::Int(w) if !w.signed) {
            self.sink.error(
                codes::E4017,
                format!("`.neg` does not apply to `{}`", owner.name()),
                span,
            );
            return None;
        }
        if matches!(op, Some(BinOp::Shl | BinOp::Shr))
            && !matches!(owner, Ty::Int(_))
        {
            self.sink.error(
                codes::E4017,
                format!(
                    "`.{name}` applies only to integers, not to `{}`",
                    owner.name()
                ),
                span,
            );
            return None;
        }
        let want = usize::from(name != "neg");
        if args.len() != want {
            self.sink.error(
                codes::E4009,
                format!("`.{name}` takes {want} value(s)"),
                span,
            );
            return None;
        }
        if let [arg] = args {
            let got = self.expr(arg, Some(owner));
            self.same_type(&Some(owner.clone()), &got, arg.span);
        }
        Some(Ty::optional(owner.clone()))
    }

    /// Checks built-in methods on `~T`: `or` and `or_stop`. `with` appears only
    /// before `.then`, and `.or_return()` is handled separately.
    pub(crate) fn optional_method(
        &mut self,
        owner: &Ty,
        inner: &Ty,
        name: &str,
        span: Span,
        args: &[Expr],
    ) -> Option<Ty> {
        match name {
            "or" => {
                if *inner == Ty::Unit {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4007,
                            format!(
                                "`.or` needs a value of its own, but \
                                 `{}` has no value to offer",
                                owner.name()
                            ),
                            span,
                        )
                        .with_label("there is no value here")
                        .with_help(
                            "use `.or_else { ... }` or end it: \
                             `e~;`",
                        ),
                    );
                    return None;
                }
                let [d] = args else {
                    self.sink.error(
                        codes::E4009,
                        "`.or` takes one value".to_string(),
                        span,
                    );
                    return None;
                };
                let t = self.expr(d, Some(inner))?;
                if self.static_view(d, &t, inner) {
                    return Some(inner.clone());
                }
                if !self.takes(&t, inner, d.id, d.span) {
                    let mut said = Diagnostic::error(
                        codes::E4001,
                        format!(
                            "the replacement has type `{}`, but `{}` is \
                             needed",
                            t.name(),
                            inner.name()
                        ),
                        d.span,
                    )
                    .with_label(format!("this is `{}`", t.name()));
                    if let Ty::Ref(seen) = inner
                        && **seen == t
                    {
                        let ty = t.name();
                        said = said
                            .with_note(
                                "the answer looks at an element in place, \
                                 so the spare is a view too",
                            )
                            .with_help(format!(
                                "use a string without substitutions, \
                                 `.or(\"none\")`, look at a named spare: \
                                 `seen as Ref<{ty}> = spare.ref();` and \
                                 `.or(seen)`, or take your own first: \
                                 `.then {{ |w| w.copy() }}.or(...)`"
                            ));
                        if matches!(
                            &d.kind,
                            ExprKind::Str(parts)
                                if !parts
                                    .iter()
                                    .all(|p| matches!(p, StrPart::Text(_)))
                        ) {
                            said = said.with_note(
                                "this string is made at run time, and a \
                                 view cannot look at a value nobody \
                                 keeps",
                            );
                        }
                    }
                    self.sink.push(said);
                    return None;
                }
                Some(inner.clone())
            }
            "or_stop" => {
                let [message] = args else {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4001,
                            "`.or_stop` takes one string: the message",
                            span,
                        )
                        .with_note("`.or_stop(\"no name for {id}\")`"),
                    );
                    return None;
                };
                self.frames.push(Ok((message.id, message.span)));
                let said = self.expr(message, Some(&Ty::Str));
                self.frames.pop();
                let said = said?;
                if said != Ty::Str {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4001,
                            format!(
                                "`.or_stop` takes a string, but this is \
                                 `{}`",
                                said.name()
                            ),
                            message.span,
                        )
                        .with_note("`.or_stop(\"no name for {id}\")`"),
                    );
                    return None;
                }
                let text = |p: &StrPart| matches!(p, StrPart::Text(_));
                let literal = matches!(
                    &message.kind,
                    ExprKind::Str(parts) if parts.iter().all(text)
                );
                if !literal {
                    self.notes.lazy_stops.insert(message.id, ());
                }
                Some(inner.clone())
            }
            "with" => {
                if matches!(owner, Ty::Optional(_, faults) if faults.has_named())
                {
                    self.refuse_named_channel(owner, name, span);
                    return None;
                }
                self.block_arity(
                    span,
                    "`.with(...)` is followed by \
                     `.then { |a, b| ... }`",
                );
                None
            }
            _ => {
                self.refuse_named_step(owner, name, span, None, false);
                None
            }
        }
    }

    /// Records trap/emptiness sites that depend on the receiver type; checked
    /// methods return empty with a reason pointing at the call site.
    pub(crate) fn note_answer_sites(&mut self, e: &Expr) {
        if let ExprKind::Index { base, .. } = &e.kind {
            let owner = self.typed.get(base.id).map(behind_ref);
            if let Some(Ty::Map(_, _, _)) = owner {
                self.notes.sites.note(e.span, Reason::KeyNotFound);
            }
            return;
        }
        let ExprKind::MethodCall { base, name, .. } = &e.kind else {
            return;
        };
        let owner = self.typed.get(base.id).map(behind_ref);
        let span = matches!(owner, Some(Ty::Span(_) | Ty::MutSpan(_)));
        if name == "get" && span {
            self.notes.sites.note(e.span, Reason::IndexOutOfBounds);
        }
        const INDEX: &[Reason] = &[Reason::IndexOutOfBounds];
        const DEAD: &[Reason] = &[Reason::EscapedArena];
        const SPEND: &[Reason] =
            &[Reason::ArenaExhausted, Reason::EscapedArena];
        const WRITE: &[Reason] = &[
            Reason::IndexOutOfBounds,
            Reason::ArenaExhausted,
            Reason::EscapedArena,
        ];
        let reasons: &[Reason] = match (owner, name.as_str()) {
            (Some(Ty::List(_)), "first" | "last" | "at" | "pop") => {
                INDEX
            }
            (Some(Ty::MutSpan(_)), "set") => WRITE,
            (Some(Ty::Arena), "alloc" | "alloc_zeroed") => SPEND,
            (Some(Ty::Arena), "copy_out")
            | (Some(Ty::Span(_) | Ty::MutSpan(_)), "get") => DEAD,
            (Some(Ty::Map(_, _, _)), "get" | "remove") => {
                &[Reason::KeyNotFound]
            }
            (Some(t), "neg") if t.is_number() => {
                &[Reason::ArithmeticOverflow]
            }
            (Some(t), n) if Numeric::from_method(n).is_some() => {
                match (Self::numeric(t), Numeric::from_method(n)) {
                    (Some(from), Some(to)) if !to.holds(from) => {
                        &[Reason::ArithmeticOverflow]
                    }
                    _ => &[],
                }
            }
            (Some(t), _) if t.is_number() => BinOp::from_method(name)
                .map_or(&[], |op| arithmetic_reasons(op, Some(t))),
            _ => &[],
        };
        for reason in reasons {
            self.notes.sites.note(e.span, *reason);
        }
        let optional = matches!(owner, Some(Ty::Optional(..)));
        if name == "or_stop" && optional {
            self.notes.sites.note(e.span, Reason::ExpectationFailed);
            self.panics.push(e.span);
        }
    }

    /// Checks an integer literal against the expected type (defaulting to `int`).
    ///
    /// Also checks range: `200 as i8` is a compile-time error rather than a runtime
    /// overflow because the value is known statically.
    pub(crate) fn int_literal(
        &mut self,
        text: &str,
        span: Span,
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        let ty = match expected {
            Some(t) if t.is_number() => t.clone(),
            _ => Ty::Int(IntWidth::signed(64)),
        };
        if ty == Ty::Decimal && text.parse::<i128>().is_err() {
            self.sink.error(codes::E4003, "number is too long", span);
        }
        if let Ty::Float(bits) = &ty {
            self.float_fits(text, *bits, span);
        }
        if let Ty::Int(w) = &ty {
            match text.parse::<i128>() {
                Ok(v) if w.holds(v) => {}
                Ok(v) => {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4003,
                            format!(
                                "{v} does not fit in `{}`",
                                ty.name()
                            ),
                            span,
                        )
                        .with_note(format!(
                            "bounds of `{}`: from {} to {}",
                            ty.name(),
                            w.min(),
                            w.max()
                        )),
                    );
                }
                Err(_) => {
                    self.sink.error(
                        codes::E4003,
                        "number is too long",
                        span,
                    );
                }
            }
        }
        Some(ty)
    }
    /// Counts significant digits in a floating-point literal string.
    ///
    /// Leading zeros are not significant; trailing zeros after the decimal point
    /// are significant because the author wrote them.
    pub(crate) fn significant(text: &str) -> usize {
        let body: String =
            text.chars().filter(|c| c.is_ascii_digit()).collect();
        let trimmed = body.trim_start_matches('0');
        if trimmed.is_empty() {
            1
        } else {
            trimmed.len()
        }
    }

    /// Checks whether a floating-point literal fits exactly in the target width.
    ///
    /// `f32` preserves up to 7 significant digits and `f64` up to 15. Excess
    /// precision is rejected rather than silently rounded.
    pub(crate) fn float_fits(&mut self, text: &str, bits: u32, span: Span) {
        let digits = Self::significant(text);
        let room = if bits == 32 { 7 } else { 15 };
        if digits <= room {
            return;
        }
        self.sink.push(
            Diagnostic::error(
                codes::E4003,
                format!(
                    "the number is not exact in `f{bits}`: {digits} \
                     significant digits"
                ),
                span,
            )
            .with_note(format!(
                "`f{bits}` holds at most {room}; write it shorter or \
                 use `decimal`"
            )),
        );
    }

    /// Checks whether a floating-point literal stays finite in the target width.
    ///
    /// Floating-point arithmetic traps on non-finite results from finite inputs,
    /// so overflowing literals are rejected at compile time instead of becoming `inf`.
    pub(crate) fn float_holds(&mut self, text: &str, bits: u32, span: Span) {
        let Ok(value) = text.parse::<f64>() else {
            return;
        };
        let narrowed = if bits == 32 {
            value as f32 as f64
        } else {
            value
        };
        if narrowed.is_finite() {
            return;
        }
        self.sink.push(
            Diagnostic::error(
                codes::E4003,
                format!("the number does not fit in `f{bits}`"),
                span,
            )
            .with_note(format!(
                "`f{bits}` cannot hold this number; use a wider \
                 width or another type"
            )),
        );
    }

    /// Checks that a decimal literal is representable at compile time.
    ///
    /// Without this check, an out-of-range decimal literal would survive until
    /// runtime parsing and fail during execution.
    pub(crate) fn dec_literal(&mut self, text: &str, span: Span) {
        if Decimal::parse(text).is_some() {
            return;
        }
        self.sink.push(
            Diagnostic::error(
                codes::E4003,
                "the number is not exact",
                span,
            )
            .with_note(format!(
                "at most {} digits after the point",
                fortis_graph::decimal::MAX_SCALE
            )),
        );
    }

    /// Checks a binary operation. Both operands must have the exact same type;
    /// no implicit numeric conversions are performed.
    pub(crate) fn binary(
        &mut self,
        op: BinOp,
        left: &Expr,
        right: &Expr,
        span: Span,
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        let place = match expected {
            Some(Ty::Optional(inner, _)) => Some(&**inner),
            other => other,
        }
        .filter(|t| t.is_number());
        let lt = self.expr(left, place).map(|t| t.behind().clone());
        let rt =
            self.expr(right, lt.as_ref()).map(|t| t.behind().clone());
        self.binary_typed(op, lt, rt, span, Some((left, right)))
    }

    /// Checks a binary operation on already-typed operands.
    ///
    /// Shared with compound assignment, where the left-hand side is a place rather
    /// than an expression. `hint` formats operand text for mismatch diagnostics.
    pub(crate) fn binary_typed(
        &mut self,
        op: BinOp,
        lt: Option<Ty>,
        rt: Option<Ty>,
        span: Span,
        hint: Option<(&Expr, &Expr)>,
    ) -> Option<Ty> {
        if matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge)
            && [&lt, &rt].into_iter().flatten().any(|ty| {
                let tables = self.tables();
                capabilities::holds_fn(ty, &tables)
            })
        {
            self.sink.error(
                codes::E4019,
                "function values cannot be compared",
                span,
            );
            return None;
        }
        if matches!(op, BinOp::Rem)
            && [&lt, &rt]
                .into_iter()
                .flatten()
                .any(|ty| matches!(ty, Ty::Decimal))
        {
            self.notes.sites.note(span, Reason::ArithmeticOverflow);
        }
        if let (Some(a), Some(b)) = (&lt, &rt) {
            let note = if a != b {
                hint.and_then(|(l, r)| self.apart_note(op, l, r, b))
            } else {
                None
            };
            if let Some(note) = note {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4018,
                        format!(
                            "operands of different types: `{}` and \
                             `{}`",
                            a.name(),
                            b.name()
                        ),
                        span,
                    )
                    .with_note(note),
                );
                return None;
            }
        }
        self.same_type(&lt, &rt, span)?;
        let t = lt?;
        match op {
            BinOp::Add
            | BinOp::Sub
            | BinOp::Mul
            | BinOp::Div
            | BinOp::Rem => {
                if !t.is_number() {
                    self.sink.error(
                        codes::E4017,
                        format!(
                            "`{}` does not apply to `{}`",
                            op.name(),
                            t.name()
                        ),
                        span,
                    );
                    return None;
                }
                Some(t)
            }
            BinOp::Shl
            | BinOp::Shr
            | BinOp::BitAnd
            | BinOp::BitXor
            | BinOp::BitOr => {
                if !matches!(t, Ty::Int(_)) {
                    self.sink.error(
                        codes::E4017,
                        format!(
                            "`{}` applies only to integers, not to \
                                 `{}`",
                            op.name(),
                            t.name()
                        ),
                        span,
                    );
                    return None;
                }
                Some(t)
            }
            BinOp::And | BinOp::Or => {
                if t != Ty::Bool {
                    self.sink.error(
                        codes::E4017,
                        format!(
                            "`{}` applies to `bool`, not to `{}`",
                            op.name(),
                            t.name()
                        ),
                        span,
                    );
                    return None;
                }
                Some(Ty::Bool)
            }
            BinOp::Eq | BinOp::Ne => {
                self.require_equatable(&t, span)?;
                Some(Ty::Bool)
            }
            _ => {
                self.ordered(op, &t, span)?;
                Some(Ty::Bool)
            }
        }
    }

    /// Checks value equality for operators, patterns and list searches.
    pub(crate) fn require_equatable(&mut self, ty: &Ty, at: Span) -> Option<()> {
        let tables = self.tables();
        let env = cap_env(&self.caps);
        let cap = Capability::Equatable;
        if let Some(inner) = self.layout.no_size_behind(ty) {
            self.sink.push(no_size_compared(inner, at));
            return None;
        }
        if capabilities::has_capability(ty, cap, &env, &tables) {
            return Some(());
        }
        let said = if capabilities::holds_fn(ty, &tables) {
            Diagnostic::error(codes::E4019, "function values cannot be compared", at)
        } else if let Some(name) = capabilities::missing(ty, cap, &env, &tables) {
            Diagnostic::error(codes::E4019, format!("`{name}` cannot be compared"), at)
                .with_note(format!(
                    "declare the parameter as `<{name}: equatable>`; \
                     `ordered` gives equality too"
                ))
        } else if capabilities::grows_in(ty, &tables) {
            Diagnostic::error(
                codes::E4019,
                format!("`{}` cannot be compared: recursive type grows without bound", ty.name()),
                at,
            )
        } else {
            Diagnostic::error(codes::E4019, format!("`{}` cannot be compared", ty.name()), at)
        };
        self.sink.push(said);
        None
    }

    /// Checks that `ty` supports ordering comparisons and reports an error otherwise.
    /// Shared by pairwise and chained comparisons.
    pub(crate) fn ordered(
        &mut self,
        op: BinOp,
        t: &Ty,
        span: Span,
    ) -> Option<()> {
        if t.is_ordered() {
            return Some(());
        }
        if let Ty::Var(name) = t {
            if self
                .caps
                .get(name)
                .is_some_and(|c| c.has(Capability::Ordered))
            {
                return Some(());
            }
            self.sink.push(
                Diagnostic::error(
                    codes::E4019,
                    format!("`{name}` is not ordered"),
                    span,
                )
                .with_note(format!(
                    "declare the parameter as `<{name}: ordered>`"
                ))
                .with_note("order compares numbers, chars and \
                            strings"),
            );
            return None;
        }
        self.sink.push(
            Diagnostic::error(
                codes::E4019,
                format!(
                    "`{}` does not order `{}`",
                    op.name(),
                    t.name()
                ),
                span,
            )
            .with_note("order compares numbers, chars and strings"),
        );
        None
    }

    /// Records struct-literal fields written without a value (`next~`) so their
    /// emptiness receives the `FieldUnset` reason.
    pub(crate) fn note_unset(&mut self, written: &[(String, Span, Expr)], owner: &str) {
        for (field, field_span, value) in written {
            if matches!(value.kind, ExprKind::Empty)
                && value.span.start == field_span.start
            {
                let at = (value.span.file, value.span.start, value.span.end);
                self.notes.unset.insert(at, format!("{field} of {owner}"));
            }
        }
    }

    /// Records emptiness and trap sites for an expression in traversal order,
    /// matching the site indices used by native codegen.
    pub(crate) fn note_sites(&mut self, e: &Expr) {
        self.passed_for_change(e);
        match &e.kind {
            ExprKind::Empty if !e.id.is_dummy() => {
                let at = (e.span.file, e.span.start, e.span.end);
                match self.notes.unset.get(&at).cloned() {
                    Some(field) => {
                        let said = vec![Part::Word(format!(
                            "ended: {field}"
                        ))];
                        self.notes.sites.note_said(
                            e.span,
                            Reason::FieldUnset,
                            said,
                        );
                    }
                    None => {
                        self.notes.sites.note(e.span, Reason::Rejected);
                    }
                }
            }
            ExprKind::Binary { op, .. } => {
                let ty = self.typed.get(e.id);
                for reason in arithmetic_reasons(*op, ty) {
                    self.notes.sites.note(e.span, *reason);
                }
            }
            ExprKind::Unary { op: UnOp::Neg, .. } => {
                self.notes.sites.note(e.span, Reason::ArithmeticOverflow);
            }
            ExprKind::Call { callee, .. }
                if self.functions.contains_key(callee.as_str())
                    || self.types.contains_key(callee.as_str()) =>
            {
                let conditions = self
                    .functions
                    .get(callee.as_str())
                    .map(|s| s.requires.clone())
                    .unwrap_or_default();
                if !conditions.is_empty() {
                    let mut said = Vec::new();
                    for (i, (file, start, end)) in
                        conditions.into_iter().enumerate()
                    {
                        if i > 0 {
                            said.push(Part::Word(", ".to_string()));
                        }
                        said.push(Part::Word("requires ".to_string()));
                        said.push(Part::Source(file, start, end));
                    }
                    said.push(Part::Word(format!(" at {callee}")));
                    self.notes.sites.note_said(
                        e.span,
                        Reason::ContractUnmet,
                        said,
                    );
                }
                self.notes
                    .sites
                    .note(e.span, Reason::StackLimitExceeded);
            }
            ExprKind::MethodCall { base, name, .. }
                if !matches!(
                    name.as_str(),
                    "len" | "copy" | "ref" | "mut_ref" | "push" | "or"
                ) && !(name == "has"
                    && matches!(&base.kind, ExprKind::Name(n)
                        if self.lookup(n).is_some_and(|b| {
                            matches!(b.ty.behind(), Ty::Map(..))
                        }))) =>
            {
                self.notes
                    .sites
                    .note(e.span, Reason::StackLimitExceeded);
            }
            ExprKind::Index { .. } => {
                self.notes.sites.note(e.span, Reason::IndexOutOfBounds);
            }
            ExprKind::ChainCall {
                op: ChainOp::When,
                op_span,
                block,
                ..
            } => {
                let c = condition_span(block);
                let said = vec![
                    Part::Word("failed: ".to_string()),
                    Part::Source(c.file, c.start, c.end),
                ];
                self.notes.sites.note_said(*op_span, Reason::Rejected, said);
            }
            ExprKind::SearchCall {
                op,
                op_span,
                head,
                ..
            } => {
                if *op == SearchOp::Find {
                    let said = match &**head {
                        SearchHead::Bind {
                            pattern,
                            pattern_span,
                            cond,
                            ..
                        } => {
                            let prefix = match pattern {
                                Pattern::Bind { name, .. } => {
                                    vec![Part::Word(format!(
                                        "no {name} where "
                                    ))]
                                }
                                _ => vec![
                                    Part::Word("no ".to_string()),
                                    Part::Source(
                                        pattern_span.file,
                                        pattern_span.start,
                                        pattern_span.end,
                                    ),
                                    Part::Word(" where ".to_string()),
                                ],
                            };
                            let mut out = prefix;
                            out.push(Part::Source(
                                cond.span.file,
                                cond.span.start,
                                cond.span.end,
                            ));
                            out
                        }
                        SearchHead::Pattern { span, .. } => vec![
                            Part::Word(
                                "no element matching ".to_string(),
                            ),
                            Part::Source(span.file, span.start, span.end),
                        ],
                        SearchHead::Arg(arg) => vec![
                            Part::Word(
                                "no element for rule ".to_string(),
                            ),
                            Part::Source(
                                arg.span.file,
                                arg.span.start,
                                arg.span.end,
                            ),
                        ],
                    };
                    self.notes.sites.note_said(
                        *op_span,
                        Reason::NotFound,
                        said,
                    );
                }
                self.notes.sites.note(
                    e.span,
                    Reason::CollectionModifiedDuringIteration,
                );
            }
            _ => {}
        }
    }

    /// Checks whether `actual` fits in `expected`.
    ///
    /// The only implicit coercion is wrapping a value into `~T` by exactly one
    /// layer: `T` fits `~T` and `~T` fits `~(~T)`, while `T` does not fit `~(~T)`.
    /// Accepted injections are recorded in `notes.injections`.
    pub(crate) fn accepts(&mut self, actual: &Ty, expected: &Ty, id: NodeId) -> bool {
        fn fits(actual: &Ty, expected: &Ty) -> bool {
            match (actual, expected) {
                (Ty::Fn(got), Ty::Fn(want)) => want.accepts(got),
                (Ty::Optional(got, from), Ty::Optional(want, to)) => {
                    from == to && fits(got, want)
                }
                _ => actual == expected,
            }
        }
        if fits(actual, expected) {
            return true;
        }
        if let (Ty::Optional(got, from), Ty::Optional(want, to)) =
            (actual, expected)
            && from.is_subset_of(to)
            && fits(got, want)
        {
            self.notes.injections.insert(id, expected.clone());
            return true;
        }
        let Ty::Optional(inner, _) = expected else {
            return false;
        };
        if !fits(actual, inner) {
            return false;
        }
        self.notes.injections.insert(id, expected.clone());
        true
    }

    /// Checks whether `actual` fits in `expected`, emitting a diagnostic if not.
    ///
    /// Passing `~T` where `T` is expected reports an unhandled optional rather
    /// than a plain type mismatch. Returns `true` when no further error is needed.
    pub(crate) fn takes(&mut self, actual: &Ty, expected: &Ty, id: NodeId, at: Span) -> bool {
        self.takes_declared(actual, expected, id, at, None)
    }

    /// Checks whether a string literal without interpolations can directly satisfy
    /// a view type, since static string data never dangles.
    pub(crate) fn static_view(&mut self, e: &Expr, got: &Ty, want: &Ty) -> bool {
        let plain = matches!(&e.kind, ExprKind::Str(parts)
            if parts.iter().all(|p| matches!(p, StrPart::Text(_))));
        let view = *want == Ty::Ref(Box::new(Ty::Str));
        if !(plain && view && *got == Ty::Str) {
            return false;
        }
        self.typed.insert(e.id, want.clone());
        true
    }

    /// Same as `takes`, optionally attaching the source span of the declared type
    /// as a secondary label on `E4006`.
    pub(crate) fn takes_declared(
        &mut self,
        actual: &Ty,
        expected: &Ty,
        id: NodeId,
        at: Span,
        declared: Option<&TypeExpr>,
    ) -> bool {
        if self.accepts(actual, expected, id) {
            return true;
        }
        if layers_apart(actual, expected) > 1 {
            self.sink.push(
                Diagnostic::error(
                    codes::E4001,
                    format!(
                        "`{}` does not go into `{}`: only one `~` \
                         layer is added",
                        actual.name(),
                        expected.name()
                    ),
                    at,
                )
                .with_label(format!("this is `{}`", actual.name()))
                .with_note(
                    "put the value into the inner optional first, then \
                     that one into the outer",
                ),
            );
            return true;
        }
        let Ty::Optional(inner, _) = actual else {
            return false;
        };
        if **inner != *expected {
            return false;
        }
        let mut said = Diagnostic::error(
            codes::E4006,
            format!(
                "`{}` may be absent where `{}` is required",
                actual.name(),
                expected.name()
            ),
            at,
        )
        .with_label(format!("this is `{}`", actual.name()))
        .with_help(
            "reach the value first: `.or(...)` or `.or_return()`",
        );
        if let Some(written) = declared {
            said = said
                .with_place(written.span, declared_here(written, expected));
        }
        self.sink.push(said);
        true
    }

    /// Checks that two types match, returning `None` after reporting an error if not.
    pub(crate) fn same_type(
        &mut self,
        a: &Option<Ty>,
        b: &Option<Ty>,
        span: Span,
    ) -> Option<()> {
        let (a, b) = (a.as_ref()?, b.as_ref()?);
        if a == b {
            return Some(());
        }
        self.sink.push(
            Diagnostic::error(
                codes::E4018,
                format!(
                    "operands of different types: `{}` and `{}`",
                    a.name(),
                    b.name()
                ),
                span,
            )
            .with_note(self.how_to_match(a, b)),
        );
        None
    }

    /// Builds an actionable hint when binary operands have different types.
    ///
    /// Optionals suggest unwrapping via a chain step; numeric pairs suggest an
    /// explicit conversion method (noting whether it is lossless); other types
    /// suggest declaring both sides with the same type.
    pub(crate) fn how_to_match(&self, a: &Ty, b: &Ty) -> String {
        let narrows = |x: &Ty, y: &Ty| match x {
            Ty::Optional(inner, _) => inner.as_ref() == y,
            _ => false,
        };
        if narrows(a, b) || narrows(b, a) {
            return "the value may be missing: reach it with \
                    `.or(...)` or `.or_return()`"
                .into();
        }
        let (Some(x), Some(y)) = (Self::numeric(a), Self::numeric(b))
        else {
            return "declare both of one type".into();
        };
        let sure = |from: Numeric, to: Numeric, f: &Ty, t: &Ty| {
            (to.reaches(from) && to.holds(from)).then(|| {
                let (f, t) = (f.name(), t.name());
                format!(
                    "`.to_{t}()` turns the `{f}` one into `{t}`: it \
                     always fits"
                )
            })
        };
        sure(x, y, a, b).or_else(|| sure(y, x, b, a)).unwrap_or_else(
            || {
                "declare both of one type, or turn one with \
                 `.to_...()`: it answers `~T`"
                    .into()
            },
        )
    }

    /// Adds a syntax-based note to `E4018` when applicable.
    ///
    /// For example, `flags & mask > 0` parses as `flags & (mask > 0)` because
    /// comparison binds tighter than bitwise `&`, and a literal on the left side
    /// like `200 + a` defaults to `int` because expectation flows from left to right.
    pub(crate) fn apart_note(
        &self, op: BinOp, left: &Expr, right: &Expr, rt: &Ty,
    ) -> Option<String> {
        let bitwise = matches!(
            op,
            BinOp::BitAnd
                | BinOp::BitXor
                | BinOp::BitOr
                | BinOp::Shl
                | BinOp::Shr
        );
        let cmp = match &right.kind {
            ExprKind::Binary { op: c, .. } if c.direction().is_some()
                || matches!(c, BinOp::Eq | BinOp::Ne) => Some(*c),
            ExprKind::Chain { rest, .. } => {
                rest.first().map(|(c, _)| *c)
            }
            _ => None,
        };
        if let (true, Some(cmp)) = (bitwise, cmp) {
            let (op, cmp) = (op.name(), cmp.name());
            return Some(format!(
                "`{cmp}` binds tighter than `{op}`: put the `{op}` in \
                 parentheses, `(a {op} b) {cmp} c`"
            ));
        }
        match &left.kind {
            ExprKind::Int(text) if matches!(rt, Ty::Int(_)) => {
                let advice = if matches!(op,
                    BinOp::Add
                        | BinOp::Mul
                        | BinOp::BitAnd
                        | BinOp::BitXor
                        | BinOp::BitOr
                        | BinOp::Eq
                        | BinOp::Ne
                ) {
                    "put it on the right, or name it"
                } else {
                    "name it"
                };
                Some(format!(
                    "a literal on the left becomes `int`: \
                     {advice}, `k as {} = {text};`",
                    rt.name()
                ))
            }
            _ => None,
        }
    }

    /// Checks explicit numeric conversion methods such as `x.to_i64()`.
    /// Lossless conversions return `T`; narrowing or fallible ones return `~T`.
    pub(crate) fn conversion(
        &mut self,
        owner: &Ty,
        to: Numeric,
        name: &str,
        span: Span,
        args: &[Expr],
    ) -> Option<Ty> {
        let from = Self::numeric(owner)?;
        if !to.reaches(from) {
            let why = match from {
                Numeric::Decimal => "it is `decimal` already",
                _ => "a binary fraction does not turn into a decimal \
                      one exactly",
            };
            self.sink.push(
                Diagnostic::error(
                    codes::E4012,
                    format!(
                        "`{}` has no method `{name}`",
                        owner.name()
                    ),
                    span,
                )
                .with_note(why),
            );
            return None;
        }
        if !args.is_empty() {
            self.sink.error(
                codes::E4009,
                format!("`.{name}` takes 0 value(s)"),
                span,
            );
            return None;
        }
        let ty = match to {
            Numeric::Int { bits, signed } => {
                Ty::Int(IntWidth { bits, signed })
            }
            Numeric::Float(bits) => Ty::Float(bits),
            Numeric::Decimal => Ty::Decimal,
        };
        match to.holds(from) {
            true => Some(ty),
            false => Some(Ty::optional(ty)),
        }
    }

    /// Extracts the numeric kind (signedness and width) of an integer or float type.
    pub(crate) fn numeric(ty: &Ty) -> Option<Numeric> {
        Some(match ty {
            Ty::Int(w) => Numeric::Int {
                bits: w.bits,
                signed: w.signed,
            },
            Ty::Float(bits) => Numeric::Float(*bits),
            Ty::Decimal => Numeric::Decimal,
            _ => return None,
        })
    }

    /// Suggests the conversion method from `from` to `to`, noting whether it always fits.
    pub(crate) fn turned(from: &Ty, to: &Ty) -> Option<String> {
        let (x, y) = (Self::numeric(from)?, Self::numeric(to)?);
        if !y.reaches(x) {
            return None;
        }
        let t = to.name();
        let (into, how) = match y.holds(x) {
            true => (t.clone(), "it always fits"),
            false => (format!("~{t}"), "it may not fit"),
        };
        Some(format!("`.to_{t}()` turns it into `{into}`: {how}"))
    }

    pub(crate) fn statement(&mut self, s: &Stmt) {
        match s {
            Stmt::Let(l) => {
                let Some(declared) = resolve_in(
                    &l.ty,
                    self.enums,
                    self.types,
                    &self.generics,
                    &self.effect_scope,
                ) else {
                    self.sink.error(
                        codes::E4002,
                        format!("unknown type `{}`", l.ty),
                        l.ty.span,
                    );
                    self.expr(&l.value, None);
                    let scope =
                        self.scopes.last_mut().expect("scope exists");
                    scope.insert(
                        l.name.clone(),
                        Binding {
                            ty: Ty::Unit,
                            is_mut: false,
                            kind: BindKind::Refused,
                            fault_arm: None,
                        },
                    );
                    return;
                };
                pointer_mut_refused(
                    l.is_mut,
                    &declared,
                    &l.name,
                    l.name_span,
                    self.sink,
                );
                let made = match &l.value.kind {
                    ExprKind::MethodCall {
                        base, name, args, ..
                    } if args.is_empty()
                        && matches!(
                            name.as_str(),
                            "ref" | "mut_ref"
                        ) =>
                    {
                        let at = l.value.span;
                        let change = name == "mut_ref";
                        let t = self.make_ref(base, change, at);
                        if let Some(t) = &t {
                            self.typed.insert(l.value.id, t.clone());
                        }
                        Some(t)
                    }
                    _ => None,
                };
                let actual = match made {
                    Some(t) => t,
                    None => self.expr(&l.value, Some(&declared)),
                };
                if let Some(actual) = actual {
                    if !self.takes_declared(
                        &actual,
                        &declared,
                        l.value.id,
                        l.value.span,
                        Some(&l.ty),
                    ) {
                        let mut said = Diagnostic::error(
                            codes::E4001,
                            format!(
                                "declared type `{}`, but the value \
                                 has type `{}`",
                                declared.name(),
                                actual.name()
                            ),
                            l.value.span,
                        )
                        .with_label(format!(
                            "this is `{}`",
                            actual.name()
                        ))
                        .with_place(
                            l.ty.span,
                            declared_here(&l.ty, &declared),
                        )
                        .with_note(
                            "the language has no implicit conversions",
                        );
                        let how = Self::turned(&actual, &declared);
                        if let Some(how) = how {
                            said = said.with_note(how);
                        }
                        self.sink.push(said);
                    }
                }
                self.typed.insert(l.id, declared.clone());
                self.declare(l, declared);
            }
            Stmt::Expr(e) => {
                if matches!(e.kind, ExprKind::Block(_)) || !acts(e) {
                    if let ExprKind::Name(name) = &e.kind
                        && self
                            .lookup(name)
                            .is_some_and(|b| b.ty == Ty::Text)
                    {
                        self.expr(e, None);
                        return;
                    }
                    self.sink.error(
                        codes::E7009,
                        "the statement does nothing",
                        e.span,
                    );
                    return;
                }
                let was = self.fault_statement;
                self.fault_statement = matches!(e.kind, ExprKind::Fault(_));
                self.expr(e, None);
                self.fault_statement = was;
                self.lost_success(e, false);
            }
            Stmt::If(i) => self.if_stmt(i),
            Stmt::Fn(f) => self.nested_function(f),
            Stmt::Assign(a) => self.assignment(a),
            Stmt::Return(r) => self.return_stmt(r),
            Stmt::Discard(e) => self.end_of_value(e),
            Stmt::Post(e) => self.post(e),
            Stmt::Drain(e) => self.drain(e),
            Stmt::Emit(e) => self.emit(e),
            Stmt::Assert(e) => {
                self.notes.sites.note(e.span, Reason::AssertionFailed);
                self.panics.push(e.span);
                self.proof(e, "assert")
            }
            Stmt::Invariant(e) => self.proof(e, "invariant"),
            Stmt::While(w) => self.while_stmt(w),
            Stmt::Undo(b) => self.undo_stmt(b),
            Stmt::For(f) => self.for_stmt(f),
            Stmt::Break(span) | Stmt::Continue(span) => {
                if self.loops == 0 {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E7005,
                            "`break` and `continue` exist only \
                                           inside a loop",
                            *span,
                        )
                        .with_note("there is no enclosing loop"),
                    );
                }
            }
        }
        if let Stmt::Let(l) = s {
            self.note_alias(l);
        }
    }

    /// Records a local place alias after a `let` declaration, such as
    /// `view = log.mut_ref()`, `p = &mut log`, or `v2 = view`.
    pub(crate) fn note_alias(&mut self, l: &LetStmt) {
        let declared = resolve_in(
            &l.ty,
            self.enums,
            self.types,
            &self.generics,
            &self.effect_scope,
        );
        let alias =
            declared.as_ref().and_then(|t| self.mut_alias(&l.value, t));
        let base = declared.as_ref().and_then(|t| {
            self.alias_base_expr(&l.value, t)
        });
        if let Some(id) =
            self.resolution.declared_at(l.name_span, &l.name)
        {
            match alias {
                Some(place) => {
                    self.mut_aliases.insert(id, place);
                    if let Some(base) = base {
                        self.mut_alias_bases.insert(id, base);
                    } else {
                        self.mut_alias_bases.remove(&id);
                    }
                }
                None => {
                    self.mut_aliases.remove(&id);
                    self.mut_alias_bases.remove(&id);
                }
            }
        }
    }
}

/// Formats a label pointing at a declared type, noting aliases like `int` (`i64`)
/// when the written spelling differs from the canonical type name.
pub(crate) fn declared_here(written: &TypeExpr, declared: &Ty) -> String {
    let written = written.to_string();
    if written == declared.name() {
        return "expected due to this".to_string();
    }
    format!(
        "expected due to this: `{written}` is `{}`",
        declared.name()
    )
}

impl<'a> Checker<'a> {
    pub(crate) fn block(&mut self, statements: &[Stmt]) {
        self.scopes.push(HashMap::new());
        for s in statements {
            self.statement(s);
        }
        self.scopes.pop();
    }

    /// Looks up a name from innermost to outermost visible scope.
    pub(crate) fn lookup(&self, name: &str) -> Option<&Binding> {
        let floor = self.floors.last().copied();
        self.scopes
            .iter()
            .enumerate()
            .rev()
            .filter(|(i, _)| {
                floor.map_or(true, |(floor, _)| *i >= floor)
            })
            .find_map(|(_, s)| s.get(name))
            .or_else(|| self.consts.get(name))
    }

    /// Checks whether a name is already declared in the innermost scope (not an outer one).
    ///
    /// Repeating a name in the same scope is usually a typo, whereas shadowing an
    /// outer binding is allowed when explicitly marked with `shadow`.
    pub(crate) fn taken_here(&self, name: &str) -> bool {
        self.scopes.last().map_or(false, |s| s.contains_key(name))
    }

    /// Returns whether a name belongs to an enclosing function outside the current
    /// nested function's scope floor (so it is hidden rather than undeclared).
    pub(crate) fn hidden_outer(&self, name: &str) -> bool {
        let Some((floor, _)) = self.floors.last().copied() else {
            return false;
        };
        self.scopes[..floor]
            .iter()
            .rev()
            .any(|s| s.contains_key(name))
    }

    /// Reports an error when a nested function references an enclosing local name.
    pub(crate) fn hidden_name(&mut self, name: &str, span: Span) {
        let anonymous =
            self.floors.last().is_some_and(|(_, anonymous)| *anonymous);
        let (who, whose) = if anonymous {
            ("an anonymous function", "anonymous function's")
        } else {
            ("a nested function", "nested function's")
        };
        let text = self.floors.last().is_some_and(|(floor, _)| {
            self.scopes[..*floor].iter().rev().any(|s| {
                s.get(name).is_some_and(|b| b.ty == Ty::Text)
            })
        });
        let help = if text {
            format!(
                "build a string before the function: `\"{{{name}}}\"`"
            )
        } else if anonymous {
            format!(
                "pass the value as an argument: add `{name} as ...` \
                 to the {whose} parameters, or name it in \
                 `capture({name})`"
            )
        } else {
            format!(
                "pass the value as an argument: add `{name} as ...` \
                 to the {whose} parameters"
            )
        };
        self.sink.push(
            Diagnostic::error(
                codes::E3001,
                format!(
                    "{who} cannot use `{name}` from the \
                     enclosing function"
                ),
                span,
            )
            .with_label("this name belongs to the enclosing function")
            .with_help(help),
        );
    }
}

impl<'a> Checker<'a> {
    /// Inserts a binding into the current scope after checking for same-scope
    /// duplicates and unannounced shadowing of outer bindings.
    pub(crate) fn declare(&mut self, l: &LetStmt, declared: Ty) {
        if self.takes_return_name(&l.name, l.name_span) {
            return;
        }
        if self.lookup(&l.name).is_some() && !l.is_shadow {
            let here = self.taken_here(&l.name);
            let (says, label) = if here {
                (
                    format!(
                        "name `{}` is already taken in this scope",
                        l.name
                    ),
                    "this name is already in this scope",
                )
            } else {
                (
                    format!("name `{}` shadows an outer one", l.name),
                    "this name hides an outer one",
                )
            };
            self.sink.push(
                Diagnostic::error(codes::E3004, says, l.name_span)
                    .with_label(label)
                    .with_note(
                        "if the shadowing is deliberate, write \
                         `shadow`",
                    ),
            );
        }
        if l.is_shadow && self.lookup(&l.name).is_none() {
            self.sink.push(
                Diagnostic::error(
                    codes::E3005,
                    format!("`shadow` with a free name `{}`", l.name),
                    l.name_span,
                )
                .with_label("there is nothing to shadow")
                .with_note("nothing to shadow — remove `shadow`"),
            );
        }
        let scope =
            self.scopes.last_mut().expect("scope always exists");
        scope.insert(
            l.name.clone(),
            Binding {
                ty: declared,
                is_mut: l.is_mut,
                kind: BindKind::Local,
                fault_arm: None,
            },
        );
    }
}

impl<'a> Checker<'a> {
    /// Checks an `if` statement: the condition must be `bool`, and each branch gets its own scope.
    pub(crate) fn if_stmt(&mut self, i: &IfStmt) {
        self.condition(&i.cond);
        self.branch(&i.then_block.statements);
        if let Some(b) = &i.else_block {
            self.branch(&b.statements);
        }
    }

    /// Checks that a condition expression has type `bool`, offering a type-specific
    /// suggestion when another type is given.
    pub(crate) fn condition(&mut self, cond: &Expr) {
        let Some(t) = self.expr(cond, None) else {
            return;
        };
        if t == Ty::Bool {
            return;
        }
        self.sink.push(
            Diagnostic::error(
                codes::E4020,
                format!(
                    "the condition must be `bool`, but this is `{}`",
                    t.name()
                ),
                cond.span,
            )
            .with_note(match t {
                Ty::Int(_) | Ty::Float(_) | Ty::Decimal => {
                    "the language has no truthiness: write `!= 0`"
                }
                Ty::Str => {
                    "the language has no truthiness: compare \
                    the length"
                }
                Ty::Optional(..) => {
                    "ask the optional with a step: `name.then \
                    { |_v| true }.or(false)`; in a header, put the \
                    whole question in parentheses"
                }
                _ => {
                    "the language has no truthiness: write the \
                    comparison"
                }
            }),
        );
    }
}

impl<'a> Checker<'a> {
    /// Reports a success value of `e?` that the statement `e;` throws away,
    /// also when `e?` is the value of a `match` arm.
    fn lost_success(&mut self, e: &Expr, bare_arm: bool) {
        match &e.kind {
            ExprKind::Match(m) => {
                for arm in &m.arms {
                    self.lost_success(&arm.value, true);
                }
            }
            ExprKind::Block(b) if b.tail => {
                if let Some(Stmt::Expr(value)) = b.statements.last() {
                    self.lost_success(value, false);
                }
            }
            ExprKind::Try {
                question: Some(question),
                fault,
                ..
            } => {
                let Some(t) =
                    self.typed.get(e.id).filter(|t| **t != Ty::Unit)
                else {
                    return;
                };
                let help = if bare_arm {
                    "to discard the success value, write the arm as \
                     `{ e?~; }`"
                } else if fault.is_none() {
                    "write `e?~;` to discard the success value"
                } else {
                    "discard the success value with `~;`"
                };
                self.sink.push(
                    Diagnostic::error(
                        codes::E7010,
                        "the success value is thrown away",
                        *question,
                    )
                    .with_label(format!(
                        "this success has type `{}`",
                        t.name()
                    ))
                    .with_help(help),
                );
            }
            _ => {}
        }
    }

    /// Checks a reset statement (`expr~;`).
    ///
    /// A mutable `~T` place becomes empty while remaining readable and requires
    /// `mut` like any write. An immutable binding or non-optional value is released.
    /// Fields and elements without optionality cannot be cleared individually.
    pub(crate) fn end_of_value(&mut self, e: &Expr) {
        let ty = self.expr(e, None);
        if ty == Some(Ty::Unit) {
            let mut said = Diagnostic::error(
                codes::E7009,
                "`~` throws away nothing: the statement gives no \
                 answer",
                e.span,
            );
            if let ExprKind::MethodCall { name, .. } = &e.kind {
                if matches!(name.as_str(), "push" | "put") {
                    said = said.with_help(format!(
                        "to undo the `{name}` on an absence, write \
                         `{name}~(...)`"
                    ));
                }
            }
            self.sink.push(said.with_note("remove the `~`"));
            return;
        }
        let Some((deref, name, name_span, path)) = fortis_tree::as_place_or_deref(e) else {
            return;
        };
        let Some(ty) = ty else {
            return;
        };
        let optional = match &ty {
            Ty::Optional(_, faults) => Some(faults),
            Ty::MutRef(inner) if path.is_empty() && deref.is_none() => {
                match inner.as_ref() {
                    Ty::Optional(_, faults) => Some(faults),
                    _ => None,
                }
            }
            _ => None,
        };
        let resets_optional = optional
            .is_some_and(|faults| faults.has_unnamed());
        if !resets_optional {
            if deref.is_some() || !path.is_empty() {
                let mut said = Diagnostic::error(
                    codes::E4039,
                    format!(
                        "`{}` has no absence: this part cannot be \
                         ended",
                        ty.name()
                    ),
                    e.span,
                )
                .with_label("only a `~T` place can stay empty");
                if deref.is_some() {
                    said = said.with_note(
                        "write a value through the pointer to replace it",
                    );
                } else {
                    said = said.with_note(format!(
                        "to end the whole value, write `{name}~;`"
                    ));
                }
                self.sink.push(said);
            }
            return;
        }
        if deref.is_none() && path.is_empty() {
            let open = self.lookup(&name).is_some_and(|b| {
                b.is_mut || matches!(b.ty, Ty::MutRef(_))
            });
            if !open {
                return;
            }
        }
        self.notes.resets.insert(e.id, ());
        let write = AssignStmt {
            id: NodeId::DUMMY,
            start: name_span,
            root_id: if deref.is_none() && path.is_empty() { e.id } else { NodeId::DUMMY },
            name,
            name_span,
            deref: deref.map(Box::new),
            path,
            op: None,
            ends: Vec::new(),
            value: Expr::new(ExprKind::Empty, e.span),
        };
        self.assignment(&write);
        self.notes.sites.note_said(
            e.span,
            Reason::LetGo,
            vec![
                Part::Word("released: ".to_string()),
                Part::Source(e.span.file, e.span.start, e.span.end),
            ],
        );
    }

    pub(crate) fn deref_assignment(&mut self, a: &AssignStmt, ptr: &Expr) {
        let Some(ptr_ty) = self.expr(ptr, None) else {
            self.expr(&a.value, None);
            return;
        };
        let declared = match ptr_ty {
            Ty::MutPtr(inner) => *inner,
            Ty::Ptr(inner) => {
                self.sink.push(
                    Diagnostic::error(
                        codes::E5005,
                        format!(
                            "cannot write through read-only pointer \
                             `*{}`",
                            inner.name()
                        ),
                        a.name_span,
                    )
                    .with_note(format!(
                        "use `*mut {}` and `&mut` to write through \
                         a pointer",
                        inner.name()
                    )),
                );
                self.expr(&a.value, None);
                return;
            }
            other => {
                self.sink.error(
                    codes::E4017,
                    format!(
                        "`*` applies to a pointer, not to `{}`",
                        other.name()
                    ),
                    a.name_span,
                );
                self.expr(&a.value, None);
                return;
            }
        };
        let view = matches!(declared, Ty::Span(_) | Ty::MutSpan(_));
        if view && matches!(a.path.first(), Some(Step::Index(_))) {
            self.sink.push(
                Diagnostic::error(
                    codes::E4025,
                    format!(
                        "indexing takes from a list or a map, but \
                         this is `{}`",
                        declared.name()
                    ),
                    a.name_span,
                )
                .with_note(
                    "a view is written with `.set(i, v)` and read \
                     with `.get(i)`",
                ),
            );
            return;
        }
        let root_ty = declared.clone();
        let Some(target) = self.walk_path(
            declared,
            &a.path,
            a.root_id,
            a.name_span,
            root_ty,
            &a.ends,
            a.op.is_some(),
        ) else {
            self.expr(&a.value, None);
            return;
        };
        if let Some(op) = a.op {
            self.compound_value(a, op, &target);
        } else if let Some(actual) = self.expr(&a.value, Some(&target)) {
            if !self.takes(&actual, &target, a.value.id, a.value.span) {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4001,
                        format!(
                            "place has type `{}`, but `{}` is \
                             assigned",
                            target.name(),
                            actual.name()
                        ),
                        a.value.span,
                    )
                    .with_note(
                        "the language has no implicit conversions",
                    ),
                );
            }
            self.escapes_arena(
                &actual,
                self.place_root_binding(ptr),
                a.value.span,
            );
        }
        for step in &a.path {
            if let Step::Index(_) = step {
                self.notes
                    .sites
                    .note(a.name_span, Reason::IndexOutOfBounds);
            }
        }
    }

    /// Checks the right-hand side and result type of a compound assignment.
    ///
    /// `x += y` reads the target place, applies the operation, and writes the result
    /// back, so the result type must match the target using the same binary rules.
    pub(crate) fn compound_value(
        &mut self,
        a: &AssignStmt,
        op: BinOp,
        target: &Ty,
    ) {
        let Some(actual) = self.expr(&a.value, Some(target)) else {
            return;
        };
        let at = compound_span(a);
        let Some(result) = self.binary_typed(
            op,
            Some(target.clone()),
            Some(actual.clone()),
            at,
            None,
        ) else {
            return;
        };
        self.typed.insert(a.id, result.clone());
        for reason in arithmetic_reasons(op, Some(target)) {
            self.notes.sites.note(at, *reason);
        }
        if arithmetic(op)
            && matches!(target, Ty::Int(_) | Ty::Decimal | Ty::Float(_))
        {
            self.panics.push(at);
        }
        if !self.takes(&result, target, a.id, at) {
            self.sink.push(
                Diagnostic::error(
                    codes::E4001,
                    format!(
                        "`{}` gives `{}`, but the place is `{}`",
                        op.name(),
                        result.name(),
                        target.name()
                    ),
                    at,
                )
                .with_note("the language has no implicit conversions"),
            );
        }
    }

    pub(crate) fn assignment(&mut self, a: &AssignStmt) {
        if !self.undoable.is_empty()
            && let Some(place) = self.place_key_assign(a)
        {
            self.changed_after_undoable(&place, a.name_span);
        }
        if let Some(ptr) = &a.deref {
            self.deref_assignment(a, ptr);
            return;
        }
        if a.name == "state" && a.path.is_empty() {
            self.sink.push(
                Diagnostic::error(
                    codes::E3010,
                    "`state` cannot be assigned whole",
                    a.name_span,
                )
                .with_label(
                    "this is the called object, not a variable",
                )
                .with_note("write to fields: `state::field = ...`"),
            );
            return;
        }
        let Some(binding) = self.lookup(&a.name) else {
            if self.hidden_outer(&a.name) {
                self.hidden_name(&a.name, a.name_span);
            } else {
                self.undeclared(&a.name, a.name_span);
            }
            return;
        };
        let (declared, is_mut, kind) =
            (binding.ty.clone(), binding.is_mut, binding.kind);
        let root_ty = declared.clone();
        if kind == BindKind::ReturnName {
            self.return_name_used(&a.name, a.name_span);
            self.expr(&a.value, None);
            return;
        }
        if let Ty::Ref(_) = declared {
            self.sink.push(
                Diagnostic::error(
                    codes::E5005,
                    format!(
                        "`{}` cannot be written: a `Ref` only reads",
                        a.name
                    ),
                    a.name_span,
                )
                .with_note(
                    "to change through it, make a `MutRef<T>` with \
                     `.mut_ref()`",
                ),
            );
            self.expr(&a.value, None);
            return;
        }
        let is_mut = is_mut || matches!(declared, Ty::MutRef(_));
        let declared = declared.behind().clone();
        if kind == BindKind::Refused {
            self.expr(&a.value, None);
            return;
        }
        if let (Ty::Cell(cell) | Ty::Addr(cell), false) =
            (&declared, a.path.is_empty())
        {
            self.sink.push(
                Diagnostic::error(
                    codes::E5007,
                    format!("`{cell}` is changed by its cell"),
                    a.name_span,
                )
                .with_note("from outside send a message: \
                            `c.post().handler()`"),
            );
            return;
        }
        if a.path.is_empty() && holds_cell(&declared) {
            self.sink.push(
                Diagnostic::error(
                    codes::E5005,
                    format!(
                        "cell owner `{}` cannot be reassigned",
                        a.name
                    ),
                    a.name_span,
                )
                .with_note(
                    "move it into a new local declaration instead",
                ),
            );
            self.expr(&a.value, None);
            return;
        }
        if a.path.is_empty() && holds_ptr(&declared) {
            self.sink.push(
                Diagnostic::error(
                    codes::E5005,
                    format!(
                        "pointer `{}` cannot be reassigned in this \
                         version",
                        a.name
                    ),
                    a.name_span,
                )
                .with_note(
                    "write through `*p = ...` or declare a new \
                     pointer",
                ),
            );
            self.expr(&a.value, None);
            return;
        }
        let view = matches!(declared, Ty::Span(_) | Ty::MutSpan(_));
        if view && matches!(a.path.first(), Some(Step::Index(_))) {
            self.sink.push(
                Diagnostic::error(
                    codes::E4025,
                    format!(
                        "indexing takes from a list or a map, but \
                         this is `{}`",
                        declared.name()
                    ),
                    a.name_span,
                )
                .with_note(
                    "a view is written with `.set(i, v)` and read \
                     with `.get(i)`",
                ),
            );
            return;
        }
        if !is_mut {
            let (why, note) = match kind {
                BindKind::Const => (
                    "a constant does not change",
                    "copy it into a mutable local",
                ),
                BindKind::LoopVar => (
                    "a loop variable is immutable",
                    "the walk is defined by its source: keep the \
                     running value in a mutable local",
                ),
                BindKind::StepParam => (
                    "a step parameter is a value",
                    "keep the running value in a mutable local",
                ),
                BindKind::Receiver => (
                    "the method is not marked `mut`",
                    "if it must change, write `mut state.name(...)`",
                ),
                BindKind::Other
                | BindKind::Refused
                | BindKind::ReturnName => (
                    "the binding is not mutable",
                    "copy it into a mutable local",
                ),
                BindKind::Local | BindKind::Param => (
                    "declared without `mut`",
                    "if it must change, write `as mut`",
                ),
                BindKind::Function => (
                    "a nested function does not change",
                    "drop the assignment",
                ),
                BindKind::Capture => (
                    "a captured name is read-only",
                    "capture a copy and change the outer value \
                     instead",
                ),
            };
            self.sink.push(
                Diagnostic::error(
                    codes::E5005,
                    format!("`{}` cannot be written: {why}", a.name),
                    a.name_span,
                )
                .with_note(note),
            );
        }
        let Some(target) = self.walk_path(
            declared,
            &a.path,
            a.root_id,
            a.name_span,
            root_ty,
            &a.ends,
            a.op.is_some(),
        ) else {
            return;
        };
        if let Some(op) = a.op {
            self.compound_value(a, op, &target);
        } else if let Some(actual) = self.expr(&a.value, Some(&target)) {
            if !self.takes(&actual, &target, a.value.id, a.value.span) {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4001,
                        format!(
                            "`{}` is declared as `{}`, but `{}` is \
                                 assigned",
                            a.name,
                            target.name(),
                            actual.name()
                        ),
                        a.value.span,
                    )
                    .with_note(
                        "the language has no implicit \
                        conversions",
                    ),
                );
            }
            self.escapes_arena(
                &actual,
                self.resolution.use_at(a.name_span),
                a.value.span,
            );
        }
        for step in &a.path {
            if let Step::Index(_) = step {
                self.notes
                    .sites
                    .note(a.name_span, Reason::IndexOutOfBounds);
            }
        }
    }

    /// Checks a `while` loop. Its condition must be `bool`, like an `if` statement.
    pub(crate) fn while_stmt(&mut self, w: &WhileStmt) {
        self.prearm_loop_places(Some(&w.cond), &w.body);
        self.condition(&w.cond);
        self.loops += 1;
        let scope = self.resolution.scope_at(w.body.span);
        if let Some(id) = scope {
            self.loop_scopes.push(id);
        }
        self.branch(&w.body.statements);
        if scope.is_some() {
            self.loop_scopes.pop();
        }
        self.loops -= 1;
    }

    pub(crate) fn two_names_only_map(&mut self, span: Span, ty: &Ty) {
        let (said, note) = if matches!(ty, Ty::MutRef(_)) {
            (
                format!(
                    "two names need a read-only view, but this is `{}`",
                    ty.name()
                ),
                "take a read-only view with `.ref()` and walk it: \
                 `view as Ref<Map<K, V>> = m.ref(); \
                 for key, value in view`",
            )
        } else {
            (
                format!(
                    "two names are only for a map, but this is `{}`",
                    ty.name()
                ),
                "a map is walked through a read-only reference: \
                 `view as Ref<Map<K, V>> = m.ref(); \
                 for key, value in view`",
            )
        };
        self.sink.push(
            Diagnostic::error(codes::E4021, said, span).with_note(note),
        );
    }

    /// Checks the source of a `for` loop or an action and gives the
    /// element and, for a map with two names, the value type.
    pub(crate) fn walk_source(
        &mut self,
        expr: &Expr,
        pair: bool,
        search: Option<SearchOp>,
    ) -> (Option<Ty>, Option<Ty>, Option<Ty>) {
        let source = self.expr(expr, None);
        self.walk_source_from(source, expr, pair, search)
    }

    pub(crate) fn walk_source_from(
        &mut self,
        source: Option<Ty>,
        expr: &Expr,
        pair: bool,
        search: Option<SearchOp>,
    ) -> (Option<Ty>, Option<Ty>, Option<Ty>) {
        let mut item = None;
        let mut value = None;
        match source.clone() {
            Some(Ty::Range(w)) if !pair => item = Some(Ty::Int(w)),
            Some(Ty::List(t)) if !pair => item = Some(*t),
            Some(source @ (Ty::Ref(_) | Ty::MutRef(_)))
                if !pair && matches!(source.behind(), Ty::List(_)) =>
            {
                let Ty::List(t) = source.behind().clone() else {
                    unreachable!("checked just above")
                };
                item = Some(self.through(&source, *t));
            }
            Some(source @ (Ty::Ref(_) | Ty::MutRef(_)))
                if matches!(source.behind(), Ty::Map(_, _, _)) =>
            {
                let Ty::Map(key, val, _) = source.behind().clone() else {
                    unreachable!("checked just above")
                };
                if pair && matches!(source, Ty::MutRef(_)) {
                    self.two_names_only_map(expr.span, &source);
                } else {
                    item = Some(self.through(
                        &Ty::Ref(key.clone()),
                        *key,
                    ));
                    if pair {
                        value = Some(self.through(
                            &Ty::Ref(val.clone()),
                            *val,
                        ));
                    }
                }
            }
            Some(other)
                if pair && !matches!(other, Ty::Map(_, _, _)) =>
            {
                self.two_names_only_map(expr.span, &other);
            }
            Some(other) => {
                if let Some(op) = search
                    && !matches!(other, Ty::Map(_, _, _))
                {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4012,
                            format!(
                                "`{}` has no search `{}`",
                                other.name(),
                                op.name()
                            ),
                            expr.span,
                        )
                        .with_note("a search walks a list"),
                    );
                } else {
                    let note = if matches!(other, Ty::Map(_, _, _)) {
                        "a map is walked through a reference: \
                         `view as Ref<...> = m.ref(); for key in view`"
                    } else {
                        "a range is written `a..b`, or `a..` up to \
                         the edge of the type"
                    };
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4021,
                            format!(
                                "a range or a list can be walked, but \
                                 this is `{}`",
                                other.name()
                            ),
                            expr.span,
                        )
                        .with_note(note),
                    );
                }
            }
            None => {}
        }
        (source, item, value)
    }

    /// Checks a `for` loop.
    ///
    /// The source must be a range, a list, or a reference to a list or map.
    /// The loop variable takes the exact element or bound type (not `int` by default).
    pub(crate) fn for_stmt(&mut self, f: &ForStmt) {
        let pair = f.value.is_some();
        let (source, item, value) = self.walk_source(&f.source, pair, None);
        let element_place = self.place_key_expr(&f.source).map(|mut p| {
            p.steps.push(PlaceStep::DynIndex(f.id.0));
            p
        });
        if let Some(place) = &element_place {
            for (name, span) in std::iter::once((
                &f.name,
                f.name_span,
            ))
            .chain(
                f.value
                    .as_ref()
                    .map(|v| (&v.name, v.span)),
            ) {
                if name != "_"
                    && let Some(id) =
                        self.resolution.declared_at(span, name)
                {
                    self.mut_aliases.insert(id, place.clone());
                }
            }
        }
        self.prearm_loop_places(None, &f.body);
        if !matches!(source, Some(Ty::Range(_)) | None) {
            self.notes.sites.note(
                f.name_span.to(f.source.span),
                Reason::CollectionModifiedDuringIteration,
            );
        }
        for (name, span) in std::iter::once((&f.name, f.name_span))
            .chain(f.value.as_ref().map(|v| (&v.name, v.span)))
            .filter(|(name, _)| **name != "_")
        {
            let duplicate = f.value.as_ref().is_some_and(|v| {
                v.name != "_" && v.name == f.name && span == v.span
            });
            if duplicate || self.lookup(name).is_some() {
                let (said, label, note) = if duplicate {
                    (
                        format!("name `{name}` is used twice in one loop"),
                        "the second binder repeats the first",
                        "choose another name",
                    )
                } else {
                    (
                        format!("name `{name}` shadows an outer one"),
                        "this name hides an outer one",
                        "choose another name: a loop variable cannot use \
                         `shadow`",
                    )
                };
                self.sink.push(
                    Diagnostic::error(codes::E3004, said, span)
                        .with_label(label)
                        .with_note(note),
                );
            }
        }
        self.scopes.push(HashMap::new());
        let value_binding =
            f.value.as_ref().map(|v| (&v.name, v.id, &value));
        for (name, id, ty) in
            std::iter::once((&f.name, f.id, &item)).chain(value_binding)
        {
            if name == "_" {
                continue;
            }
            let (ty, kind) = match ty {
                Some(ty) => {
                    self.typed.insert(id, ty.clone());
                    (ty.clone(), BindKind::LoopVar)
                }
                None => (Ty::Unit, BindKind::Refused),
            };
            self.scopes
                .last_mut()
                .expect("scope exists")
                .insert(
                    name.clone(),
                    Binding { ty, is_mut: false, kind, fault_arm: None },
                );
        }
        self.loops += 1;
        let scope = self.resolution.scope_at(f.body.span);
        if let Some(id) = scope {
            self.loop_scopes.push(id);
        }
        self.block(&f.body.statements);
        if scope.is_some() {
            self.loop_scopes.pop();
        }
        self.loops -= 1;
        self.scopes.pop();
    }

    /// Checks a range expression (`a..b` or `a..`).
    ///
    /// Both bounds must be integers of the same type, which also becomes the loop
    /// variable type. Non-literal bounds are checked first so they supply the
    /// expected width to literal bounds (making `0..n` with `n as u8` use `u8`).
    pub(crate) fn range_value(
        &mut self,
        start: Option<&Expr>,
        end: Option<&Expr>,
        expected: Option<&Ty>,
        span: Span,
    ) -> Option<Ty> {
        let want = match expected {
            Some(Ty::Range(w)) => Some(Ty::Int(*w)),
            _ => None,
        };
        let (a, b) = match (start, end) {
            (None, Some(end)) => {
                let b = self.expr(end, want.as_ref())?;
                (None, Some(b))
            }
            (None, None) => {
                self.sink.push(
                    Diagnostic::error(
                        codes::E2001,
                        "a range needs an end",
                        span,
                    )
                    .with_note("write `a..b`, `a..` or `..b`"),
                );
                return None;
            }
            (Some(start), None) => {
                (Some(self.expr(start, want.as_ref())?), None)
            }
            (Some(start), Some(end))
                if Self::leans_on_place(start) == 1
                    && Self::leans_on_place(end) == 0 =>
            {
                let b = self.expr(end, want.as_ref())?;
                (Some(self.expr(start, Some(&b))?), Some(b))
            }
            (Some(start), Some(end)) => {
                let a = self.expr(start, want.as_ref())?;
                let b = self.expr(end, Some(&a))?;
                (Some(a), Some(b))
            }
        };
        let bound = a.as_ref().or(b.as_ref())
            .expect("a range has at least one bound");
        let Ty::Int(wa) = bound else {
            let other = if a.is_some() {
                b.as_ref().unwrap_or(bound)
            } else {
                bound
            };
            self.range_refused(bound, other, span);
            None?
        };
        let wa = *wa;
        if let Some(other) = a
            .as_ref()
            .into_iter()
            .chain(b.as_ref())
            .find(|t| **t != Ty::Int(wa))
        {
            self.range_refused(&Ty::Int(wa), other, span);
        }
        Some(Ty::Range(wa))
    }

    /// Reports invalid range bounds (non-integer or mismatched integer types).
    pub(crate) fn range_refused(
        &mut self,
        a: &Ty,
        b: &Ty,
        span: Span,
    ) {
        let both_int = matches!((a, b), (Ty::Int(_), Ty::Int(_)));
        let said = if both_int {
            format!(
                "range bounds of different types: `{}` and `{}`",
                a.name(),
                b.name()
            )
        } else {
            format!(
                "range bounds must be integers, but these are `{}` \
                     and `{}`",
                a.name(),
                b.name()
            )
        };
        let mut d = Diagnostic::error(codes::E4022, said, span);
        if both_int {
            d = d.with_note(
                "the language has no implicit conversions",
            );
        }
        self.sink.push(d);
    }
}

/// Formats a place expression as a field path (for example, `obj::log`).
/// Returns `None` for indexed or computed expressions.
pub(crate) fn place_words(e: &Expr) -> Option<String> {
    let (name, _, steps) = fortis_tree::as_place(e)?;
    let mut out = name;
    for step in steps {
        match step {
            Step::Field(f, _) => {
                out.push_str("::");
                out.push_str(&f);
            }
            Step::Index(_) => return None,
        }
    }
    Some(out)
}

/// Returns the diagnostic hint for `E4028` (missing return value).
/// If the last statement is an expression statement, suggests removing the trailing `;`.
pub(crate) fn missing_return_note(statements: &[Stmt]) -> &'static str {
    match statements.last() {
        Some(Stmt::Expr(_)) => {
            "the last line ends in `;`: remove it to return the value"
        }
        _ => {
            "end the body with the value or add `return` in every \
             branch"
        }
    }
}

/// Whether a declared result needs an explicit return on every path.
///
/// `() ~ Δ` succeeds with `return;` or by reaching the end of the body.
pub(crate) fn needs_return(result: Option<&Ty>) -> bool {
    match result {
        Some(Ty::Optional(inner, _)) if **inner == Ty::Unit => false,
        Some(_) => true,
        None => false,
    }
}

/// Returns whether the statement `e;` does something besides computing a value.
///
/// A `match` acts when any of its arms does; a block written only as `{ value }`
/// acts when that value does.
fn acts(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Match(m) => m.arms.iter().any(|a| acts(&a.value)),
        ExprKind::Block(b) => match &b.statements[..] {
            [Stmt::Expr(value)] if b.tail => acts(value),
            _ => true,
        },
        ExprKind::Call { .. }
        | ExprKind::CallValue { .. }
        | ExprKind::MethodCall { .. }
        | ExprKind::Arena(_)
        | ExprKind::Try { .. }
        | ExprKind::ChainCall { .. }
        | ExprKind::Fault(_)
        | ExprKind::Ask(_)
        | ExprKind::SearchCall { .. } => true,
        _ => false,
    }
}

pub(crate) fn always_returns(statements: &[Stmt]) -> bool {
    statements.iter().any(|s| match s {
        Stmt::Return(_) => true,
        Stmt::If(i) => match &i.else_block {
            Some(b) => {
                always_returns(&i.then_block.statements)
                    && always_returns(&b.statements)
            }
            None => false,
        },
        Stmt::Expr(e) | Stmt::Discard(e) => match &e.kind {
            ExprKind::Arena(a) => always_returns(&a.body.statements),
            ExprKind::Match(m) => m.arms.iter().all(|a| match &a.value.kind {
                ExprKind::Block(b) => always_returns(&b.statements),
                _ => false,
            }),
            _ => false,
        },
        _ => false,
    })
}

/// Returns whether an expression definitely exits on every path.
pub(crate) fn expr_always_leaves(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Block(b) => always_leaves(&b.statements),
        ExprKind::Arena(a) => always_leaves(&a.body.statements),
        ExprKind::Match(m) => {
            m.arms.iter().all(|a| expr_always_leaves(&a.value))
        }
        _ => false,
    }
}

/// Returns whether a block definitely exits on every path (`return`, `break`,
/// `continue`, or an `if`/`match` whose arms all exit). Such blocks satisfy any
/// match-arm type.
pub(crate) fn always_leaves(statements: &[Stmt]) -> bool {
    statements.iter().any(|s| match s {
        Stmt::Return(_) | Stmt::Break(_) | Stmt::Continue(_) => true,
        Stmt::If(i) => match &i.else_block {
            Some(b) => {
                always_leaves(&i.then_block.statements)
                    && always_leaves(&b.statements)
            }
            None => false,
        },
        Stmt::Expr(e) | Stmt::Discard(e) => match &e.kind {
            ExprKind::Arena(a) => always_leaves(&a.body.statements),
            ExprKind::Match(m) => m.arms.iter().all(|a| match &a.value.kind {
                ExprKind::Block(b) => always_leaves(&b.statements),
                _ => false,
            }),
            _ => false,
        },
        _ => false,
    })
}

impl<'a> Checker<'a> {
    /// Checks a struct-literal field written without a value (`next~`).
    ///
    /// The empty value gets its `~T` type top-down from the field declaration
    /// (alongside integer literals, the other place where types flow top-down).
    pub(crate) fn empty_literal(
        &mut self,
        span: Span,
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        match expected {
            Some(Ty::Optional(_, faults)) => {
                if !faults.has_unnamed() {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4039,
                            format!(
                                "`{}` has no unnamed absence: this \
                                 field cannot start empty",
                                expected
                                    .map(|t| t.name())
                                    .unwrap_or_default()
                            ),
                            span,
                        )
                        .with_label(
                            "only a `~T` field can be named so",
                        )
                        .with_help(
                            "name the fault and leave with it: \
                             `return ~E { ... };`",
                        ),
                    );
                    return None;
                }
                expected.cloned()
            }
            Some(other) => {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4039,
                        format!(
                            "`{}` has no absence: this field cannot \
                             start empty",
                            other.name()
                        ),
                        span,
                    )
                    .with_label("only a `~T` field can be named so"),
                );
                None
            }
            None => None,
        }
    }

    /// Returns the fault atom that a literal inside `~E` should take its
    /// generic arguments from.
    fn fault_literal_atom(
        &self,
        inner: &Expr,
        faults: &Faults,
    ) -> Option<Ty> {
        let base = match &inner.kind {
            ExprKind::StructLit { name, .. } => name.as_str(),
            ExprKind::VariantLit { base, .. } => match &base.kind {
                ExprKind::Name(name) => name.as_str(),
                _ => return None,
            },
            _ => return None,
        };
        let mut found = faults.types().filter(|t| match t {
            Ty::Data(name, _) | Ty::Enum(name) => name == base,
            _ => false,
        });
        let only = found.next()?.clone();
        found.next().is_none().then_some(only)
    }

    /// Returns the arm of `~c as A` when `inner` is a direct name of a caught
    /// fault payload in the same body.
    fn passed_fault_arm(&self, inner: &Expr) -> Option<NodeId> {
        let ExprKind::Name(name) = &inner.kind else {
            return None;
        };
        let bytes: usize = name.chars().map(char::len_utf8).sum();
        if inner.span.end.saturating_sub(inner.span.start)
            != bytes as u32
        {
            return None;
        }
        self.lookup(name)?.fault_arm
    }

    /// Prints the name a named fault carries into `{~}`.
    fn fault_show_name(&self, inner: &Expr, actual: &Ty) -> String {
        let variant = match &inner.kind {
            ExprKind::VariantLit {
                base, variant, ..
            } => match &base.kind {
                ExprKind::Name(en) => {
                    Some(format!("{en}::{variant}"))
                }
                _ => None,
            },
            ExprKind::Member {
                base,
                name,
                path: true,
                ..
            } => match &base.kind {
                ExprKind::Name(en) => Some(format!("{en}::{name}")),
                _ => None,
            },
            _ => None,
        };
        variant.unwrap_or_else(|| match actual {
            Ty::Data(name, _) => name.clone(),
            Ty::Enum(name) => name.clone(),
            other => other.name(),
        })
    }

    /// Checks `~E`: a named fault of the expected fault channel.
    pub(crate) fn fault_expr(
        &mut self,
        e: &Expr,
        inner: &Expr,
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        let literal_want = expected.and_then(|t| match t {
            Ty::Optional(_, faults) => {
                self.fault_literal_atom(inner, faults)
            }
            _ => None,
        });
        let actual =
            self.expr(inner, literal_want.as_ref())?;
        let atom_ok = match &actual {
            Ty::Enum(_) => true,
            Ty::Data(name, _) => self.types.get(name).is_some_and(
                |info| info.kind == TypeKind::Struct,
            ),
            _ => false,
        };
        if !atom_ok {
            self.sink.push(
                Diagnostic::error(
                    codes::E4001,
                    format!(
                        "a fault is a `struct` or an `enum`, this is \
                         `{}`",
                        actual.name()
                    ),
                    inner.span,
                )
                .with_label("this is not a fault type"),
            );
            return None;
        }
        let passed = if self.fresh_fault {
            None
        } else {
            self.passed_fault_arm(inner)
        };
        let Some(want) = expected else {
            let mut said = Diagnostic::error(
                codes::E4001,
                format!(
                    "a fault needs a place of type `T ~ {}`",
                    actual.name()
                ),
                e.span,
            )
            .with_label("there is no fault channel here");
            said = if self.fault_statement {
                said.with_help(
                    "leave with it: `return ~E { ... };`",
                )
            } else {
                said.with_help(format!(
                    "give the place type `T ~ {}`",
                    actual.name()
                ))
            };
            self.sink.push(said);
            return None;
        };
        let Ty::Optional(payload, faults) = want else {
            let mut said = Diagnostic::error(
                codes::E4001,
                format!(
                    "a fault needs a place of type `T ~ {}`",
                    actual.name()
                ),
                e.span,
            )
            .with_label("there is no fault channel here");
            said = if self.fault_statement {
                said.with_help(
                    "leave with it: `return ~E { ... };`",
                )
            } else {
                said.with_help(format!(
                    "give the place type `T ~ {}`",
                    actual.name()
                ))
            };
            self.sink.push(said);
            return None;
        };
        if !faults.types().any(|atom| atom == &actual) {
            let added = faults.union(&Faults::from_atoms([
                FaultAtom::Type(actual.clone()),
            ]));
            let full =
                Ty::Optional(payload.clone(), added).name();
            self.sink.push(
                Diagnostic::error(
                    codes::E4001,
                    format!(
                        "`{}` has no fault `{}`",
                        want.name(),
                        actual.name()
                    ),
                    e.span,
                )
                .with_label(format!(
                    "this fault is `{}`",
                    actual.name()
                ))
                .with_help(format!("add it: `{full}`")),
            );
            return None;
        }
        if let Some(arm) = passed {
            self.notes.passed_faults.insert(e.id, arm);
            self.notes.shown.insert(arm, ());
        } else {
            let name = self.fault_show_name(inner, &actual);
            self.notes.sites.note_fault(e.span, name);
        }
        Some(want.clone())
    }

    /// Checks a fault value inside a transactional `match` frame.
    ///
    /// Unlike `fault_expr` it does not require an expected optional type: the
    /// atom is added to the frame's fault set and the expression type is
    /// filled in with the final subject type when the block closes.
    pub(crate) fn local_fault_value(
        &mut self,
        e: &Expr,
        inner: &Expr,
        frame_idx: usize,
    ) -> Option<Ty> {
        let hint = match self.undo_frames.get(frame_idx) {
            Some(frame) => self.fault_literal_atom(inner, &frame.faults),
            None => None,
        };
        let actual = self.expr(inner, hint.as_ref())?;
        let atom_ok = match &actual {
            Ty::Enum(_) => true,
            Ty::Data(name, _) => self.types.get(name).is_some_and(
                |info| info.kind == TypeKind::Struct,
            ),
            _ => false,
        };
        if !atom_ok {
            self.sink.push(
                Diagnostic::error(
                    codes::E4001,
                    format!(
                        "a fault is a `struct` or an `enum`, this is \
                         `{}`",
                        actual.name()
                    ),
                    inner.span,
                )
                .with_label("this is not a fault type"),
            );
            return None;
        }
        let passed = if self.fresh_fault {
            None
        } else {
            self.passed_fault_arm(inner)
        };
        if let Some(arm) = passed {
            self.notes.passed_faults.insert(e.id, arm);
            self.notes.shown.insert(arm, ());
        } else {
            let name = self.fault_show_name(inner, &actual);
            self.notes.sites.note_fault(e.span, name);
        }
        let added = Faults::from_atoms([
            FaultAtom::Type(actual.clone()),
        ]);
        if let Some(frame) = self.undo_frames.get_mut(frame_idx) {
            frame.faults = frame.faults.union(&added);
            frame.fault_exprs.push(e.id);
        }
        self.fault_leaves_arena(&actual, e.span);
        self.typed.insert(
            e.id,
            Ty::Optional(Box::new(Ty::Unit), added),
        );
        Some(actual)
    }

    /// Refuses a step or member on an optional value that needs its inner value.
    pub(crate) fn refuse_named_step(
        &mut self,
        owner: &Ty,
        step: &str,
        span: Span,
        value: Option<&str>,
        field: bool,
    ) {
        let Ty::Optional(_, faults) = owner else {
            return;
        };
        let failed: Vec<String> =
            faults.types().map(Ty::name).collect();
        let may = if failed.is_empty() {
            "may be absent"
        } else {
            "may be a fault"
        };
        let mut said = Diagnostic::error(
            codes::E4006,
            format!(
                "`{}` {may}: `{step}` belongs to its value",
                owner.name()
            ),
            span,
        )
        .with_label(format!("`{step}` needs a plain value"));
        if let Some(name) = value {
            if failed.is_empty() {
                said = said.with_note(format!(
                    "`{name}` may be absent"
                ));
            } else {
                said = said.with_note(format!(
                    "`{name}` may fail with {}",
                    failed.join(", ")
                ));
            }
        }
        let can_leave = matches!(
            &self.result,
            Some(Ty::Optional(_, to)) if faults.is_subset_of(to)
        );
        let help = match (can_leave, value) {
            (true, Some(name)) if field => format!(
                "pass the fault on with `?` before `::`: \
                 `{name}?::{step}`"
            ),
            (true, Some(name)) => format!(
                "pass the fault on with `?` before the dot: \
                 `{name}?.{step}`"
            ),
            (true, None) if field => {
                "pass the fault on with `?` before `::`".to_string()
            }
            (true, None) => "pass the fault on with `?` before the dot"
                .to_string(),
            (false, _) => "handle it here with `match`, `.or(...)` \
                 or `.or_else { ... }`"
                .to_string(),
        };
        self.sink.push(said.with_help(help));
    }

    /// Refuses a step that outputs an unnamed `~U` because its input carries
    /// named faults.
    pub(crate) fn refuse_named_channel(
        &mut self,
        owner: &Ty,
        step: &str,
        span: Span,
    ) {
        self.sink.push(
            Diagnostic::error(
                codes::E4006,
                format!(
                    "`{}` carries named faults, and `{step}` keeps \
                     only an unnamed one",
                    owner.name()
                ),
                span,
            )
            .with_label("this step loses the fault")
            .with_help(
                "handle the fault first with `match` or `.or(...)`",
            ),
        );
    }
}

impl<'a> Checker<'a> {
    /// Checks `e?`, `e? ~E`, and `.or_return()`.
    ///
    /// On success the expression gives the inner value of the receiver. On a
    /// fault it leaves the enclosing function, passing the original fault or
    /// computing the replacement first.
    pub(crate) fn try_expr(
        &mut self,
        e: &Expr,
        base: &Expr,
        fault: Option<&Expr>,
        question: Option<Span>,
    ) -> Option<Ty> {
        let t = self.expr(base, None)?;
        if self.taken_behind(&t, base) {
            return None;
        }
        let or_return = question.is_none();
        let span = e.span;
        let Ty::Optional(inner, from) = &t else {
            let said = if or_return {
                format!(
                    "`.or_return()` handles a value that may be \
                     absent, but `{}` is always there",
                    t.name()
                )
            } else {
                format!(
                    "`?` handles a value that may be absent, but \
                     `{}` is always there",
                    t.name()
                )
            };
            self.sink.push(
                Diagnostic::error(codes::E4007, said, span)
                    .with_note(
                        "there is nothing to handle: use the value",
                    ),
            );
            return None;
        };
        let inner = (**inner).clone();
        let from = from.clone();
        if fault.is_none() {
            for atom in from.types() {
                self.fault_leaves_arena(atom, span);
            }
        }
        let local = !self.undo_frames.is_empty();
        if let Some(replacement) = fault {
            if local {
                self.frames
                    .push(Ok((replacement.id, replacement.span)));
                let was_fresh = self.fresh_fault;
                self.fresh_fault = true;
                let frame_idx = self.undo_frames.len() - 1;
                let got = match &replacement.kind {
                    ExprKind::Fault(inner) => self
                        .local_fault_value(
                            replacement,
                            inner,
                            frame_idx,
                        )
                        .is_some(),
                    _ => false,
                };
                self.fresh_fault = was_fresh;
                self.frames.pop();
                if !got {
                    return None;
                }
                return Some(inner);
            }
            let want = self.result.clone();
            let Some(want @ Ty::Optional(..)) = want else {
                let has = match &self.result {
                    Some(t) => format!("returns `{}`", t.name()),
                    None => "returns nothing".to_string(),
                };
                self.sink.push(
                    Diagnostic::error(
                        codes::E4006,
                        format!(
                            "`? ~...` leaves with a fault, but the \
                             function {has}"
                        ),
                        span,
                    )
                    .with_note(
                        "a fault leaves a function that returns \
                         `T ~ E`; here handle it with `match`, \
                         `.or(...)` or `.or_else { ... }`",
                    ),
                );
                return None;
            };
            self.frames.push(Ok((replacement.id, replacement.span)));
            let was_fresh = self.fresh_fault;
            self.fresh_fault = true;
            let got = self.expr(replacement, Some(&want));
            self.fresh_fault = was_fresh;
            self.frames.pop();
            got?;
            if let ExprKind::Fault(value) = &replacement.kind
                && let Some(atom) = self.typed.get(value.id).cloned()
            {
                self.fault_leaves_arena(&atom, replacement.span);
            }
            return Some(inner);
        }
        if local {
            let _ = or_return;
            let frame = self
                .undo_frames
                .last_mut()
                .expect("frame exists");
            frame.faults = frame.faults.union(&from);
            return Some(inner);
        }
        let Some(Ty::Optional(_, to)) = &self.result else {
            let has = match &self.result {
                Some(t) => format!("returns `{}`", t.name()),
                None => "returns nothing".to_string(),
            };
            if or_return {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4006,
                        format!(
                            "`.or_return()` leaves with an empty \
                             value, but the function {has}"
                        ),
                        span,
                    )
                    .with_note(
                        "an empty value leaves a function that \
                         returns `~T`; here handle it: `.or(...)`",
                    ),
                );
            } else {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4006,
                        format!(
                            "`?` leaves with a fault, but the \
                             function {has}"
                        ),
                        span,
                    )
                    .with_note(
                        "a fault leaves a function that returns \
                         `T ~ E`; here handle it with `match`, \
                         `.or(...)` or `.or_else { ... }`",
                    ),
                );
            }
            return None;
        };
        let to = to.clone();
        if !from.is_subset_of(&to) {
            let mut missing: Vec<String> = from
                .types()
                .filter(|a| !to.types().any(|b| b == *a))
                .map(Ty::name)
                .collect();
            if from.has_unnamed() && !to.has_unnamed() {
                missing.push("~".to_string());
            }
            let want = &self.result;
            let caller = if or_return { "`.or_return()`" } else { "`?`" };
            self.sink.push(
                Diagnostic::error(
                    codes::E4006,
                    format!(
                        "{caller} may leave with `{}`, but the \
                         function returns `{}`",
                        t.name(),
                        want.as_ref()
                            .map(|t| t.name())
                            .unwrap_or_default()
                    ),
                    span,
                )
                .with_label("a fault does not leave here")
                .with_note(format!(
                    "missing faults: {}",
                    missing.join(", ")
                ))
                .with_help(
                    "declare them in the result of the function, \
                     or handle them here",
                ),
            );
            return None;
        }
        Some(inner)
    }
}

/// Refuses `==` on pointers to a type without size.
pub(crate) fn no_size_compared(ty: &Ty, at: Span) -> Diagnostic {
    Diagnostic::error(
        codes::E4019,
        format!("pointers to `{}` cannot be compared", ty.name()),
        at,
    )
    .with_note(
        "a value of this type takes no bytes, so two places may share one \
         address",
    )
}
