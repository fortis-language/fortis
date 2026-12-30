use std::collections::HashSet;

use super::*;
use fortis_tree::NodeId;

/// One reversible list push found while planning a frame.
struct PushEvent {
    id: NodeId,
    place: PlaceKey,
    base: Expr,
    at: Span,
    whole: Span,
    order: usize,
}

/// One reversible map put found while planning a frame.
struct PutEvent {
    id: NodeId,
    base: Expr,
    at: Span,
    whole: Span,
    order: usize,
}

#[derive(Default)]
struct EpochEvents {
    pushes: Vec<PushEvent>,
    puts: Vec<PutEvent>,
    nested: Vec<(PlaceKey, usize)>,
    next_order: usize,
}

impl EpochEvents {
    fn tick(&mut self) -> usize {
        let order = self.next_order;
        self.next_order += 1;
        order
    }
}

/// Precomputed actions and tracking slots of one frame body.
pub(super) struct FramePlan {
    pub(super) slots: Vec<(usize, usize, PlaceKey, CutSlot)>,
    pub(super) bases: HashMap<PlaceKey, Expr>,
}

/// One contiguous group of `push~` calls on the same place within a frame epoch,
/// split whenever an overlapping mutation intervenes.
struct CutGroup {
    place: PlaceKey,
    base: Expr,
    at: Span,
    whole: Span,
    pushes: Vec<NodeId>,
}

fn fallback_place_key(
    meta: &LowerMeta<'_>,
    call_id: NodeId,
    base: &Expr,
) -> PlaceKey {
    match fortis_tree::as_place(base) {
        Some((_, at, steps)) => {
            let mut out = PlaceKey::root(
                meta.resolution.use_at(at).unwrap_or(BindingId(0)),
            );
            for step in steps {
                match step {
                    Step::Field(name, _) => {
                        out.steps.push(PlaceStep::Field(name));
                    }
                    Step::Index(at) => {
                        out.steps.push(match const_index_text(&at) {
                            Some(text) => PlaceStep::ConstIndex(text),
                            None => PlaceStep::DynIndex(at.id.0),
                        });
                    }
                }
            }
            out
        }
        None => PlaceKey {
            root: BindingId(0),
            steps: vec![PlaceStep::DynIndex(call_id.0)],
        },
    }
}

fn collect_nested_pushes_expr(
    meta: &LowerMeta<'_>,
    e: &Expr,
    out: &mut EpochEvents,
) {
    if let ExprKind::MethodCall {
        base,
        name,
        args,
        ..
    } = &e.kind
    {
        if name == "push~" {
            let place = meta.place_at(e.id).cloned().unwrap_or_else(|| {
                fallback_place_key(meta, e.id, base)
            });
            let order = out.tick();
            out.nested.push((place, order));
        }
        collect_nested_pushes_expr(meta, base, out);
        for arg in args {
            collect_nested_pushes_expr(meta, arg, out);
        }
        return;
    }
    match &e.kind {
        ExprKind::Str(parts) => {
            for part in parts {
                if let StrPart::Expr(x) = part {
                    collect_nested_pushes_expr(meta, x, out);
                }
            }
        }
        ExprKind::Unary { value, .. }
        | ExprKind::Ask(value)
        | ExprKind::Fault(value) => {
            collect_nested_pushes_expr(meta, value, out)
        }
        ExprKind::Member { base, .. } => {
            collect_nested_pushes_expr(meta, base, out)
        }
        ExprKind::Binary { left, right, .. } => {
            collect_nested_pushes_expr(meta, left, out);
            collect_nested_pushes_expr(meta, right, out);
        }
        ExprKind::Within { at, list } => {
            collect_nested_pushes_expr(meta, at, out);
            collect_nested_pushes_expr(meta, list, out);
        }
        ExprKind::Index { base, at } => {
            collect_nested_pushes_expr(meta, base, out);
            collect_nested_pushes_expr(meta, at, out);
        }
        ExprKind::Chain { first, rest } => {
            collect_nested_pushes_expr(meta, first, out);
            for (_, x) in rest {
                collect_nested_pushes_expr(meta, x, out);
            }
        }
        ExprKind::Call { args, .. }
        | ExprKind::Create { args, .. }
        | ExprKind::ListLit(args) => {
            for x in args {
                collect_nested_pushes_expr(meta, x, out);
            }
        }
        ExprKind::Range { start, end } => {
            collect_nested_pushes_expr(meta, start, out);
            if let Some(end) = end {
                collect_nested_pushes_expr(meta, end, out);
            }
        }
        ExprKind::CallValue { callee, args } => {
            collect_nested_pushes_expr(meta, callee, out);
            for x in args {
                collect_nested_pushes_expr(meta, x, out);
            }
        }
        ExprKind::Try { base, fault, .. } => {
            collect_nested_pushes_expr(meta, base, out);
            if let Some(fault) = fault {
                collect_nested_pushes_expr(meta, fault, out);
            }
        }
        ExprKind::VariantLit { base, fields, .. } => {
            collect_nested_pushes_expr(meta, base, out);
            for (_, _, x) in fields {
                collect_nested_pushes_expr(meta, x, out);
            }
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, _, x) in fields {
                collect_nested_pushes_expr(meta, x, out);
            }
        }
        ExprKind::Arena(a) => {
            collect_nested_pushes_expr(meta, &a.cap, out);
            collect_nested_pushes_expr(meta, &a.site, out);
            collect_nested_pushes_stmts(meta, &a.body.statements, out);
        }
        ExprKind::Block(b) => {
            collect_nested_pushes_stmts(meta, &b.statements, out)
        }
        ExprKind::ChainCall { base, block, .. } => {
            collect_nested_pushes_expr(meta, base, out);
            collect_nested_pushes_stmts(meta, &block.body.statements, out);
        }
        ExprKind::SearchCall { base, head, .. } => {
            collect_nested_pushes_expr(meta, base, out);
            match &**head {
                SearchHead::Arg(x) => {
                    collect_nested_pushes_expr(meta, x, out)
                }
                SearchHead::Pattern { .. } => {}
                SearchHead::Bind { cond, .. } => {
                    collect_nested_pushes_expr(meta, cond, out)
                }
            }
        }
        ExprKind::Match(m) => {
            collect_nested_pushes_expr(meta, &m.scrutinee, out);
            for arm in &m.arms {
                collect_nested_pushes_expr(meta, &arm.value, out);
            }
        }
        ExprKind::Fn(_)
        | ExprKind::Int(_)
        | ExprKind::Dec(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Char(_)
        | ExprKind::Name(_)
        | ExprKind::Empty => {}
        ExprKind::MethodCall { .. } => unreachable!("handled above"),
    }
}

fn collect_nested_pushes_stmts(
    meta: &LowerMeta<'_>,
    stmts: &[Stmt],
    out: &mut EpochEvents,
) {
    for s in stmts {
        match s {
            Stmt::Let(l) => collect_nested_pushes_expr(meta, &l.value, out),
            Stmt::Expr(e)
            | Stmt::Discard(e)
            | Stmt::Drain(e)
            | Stmt::Emit(e)
            | Stmt::Post(e)
            | Stmt::Assert(e)
            | Stmt::Invariant(e) => {
                collect_nested_pushes_expr(meta, e, out)
            }
            Stmt::If(i) => {
                collect_nested_pushes_expr(meta, &i.cond, out);
                collect_nested_pushes_stmts(
                    meta,
                    &i.then_block.statements,
                    out,
                );
                if let Some(b) = &i.else_block {
                    collect_nested_pushes_stmts(meta, &b.statements, out);
                }
            }
            Stmt::While(w) => {
                collect_nested_pushes_expr(meta, &w.cond, out);
                collect_nested_pushes_stmts(meta, &w.body.statements, out);
            }
            Stmt::For(f) => {
                collect_nested_pushes_expr(meta, &f.source, out);
                collect_nested_pushes_stmts(meta, &f.body.statements, out);
            }
            Stmt::Assign(a) => {
                if let Some(ptr) = &a.deref {
                    collect_nested_pushes_expr(meta, ptr, out);
                }
                for step in &a.path {
                    if let Step::Index(e) = step {
                        collect_nested_pushes_expr(meta, e, out);
                    }
                }
                collect_nested_pushes_expr(meta, &a.value, out);
            }
            Stmt::Return(r) => {
                if let Some(e) = &r.value {
                    collect_nested_pushes_expr(meta, e, out);
                }
            }
            Stmt::Undo(_) => {}
            Stmt::Fn(_) | Stmt::Break(_) | Stmt::Continue(_) => {}
        }
    }
}

fn scan_expr(meta: &LowerMeta<'_>, e: &Expr, out: &mut EpochEvents) {
    if let ExprKind::MethodCall {
        base,
        name,
        name_span,
        args,
    } = &e.kind
    {
        if name == "push~" {
            let place = meta
                .place_at(e.id)
                .cloned()
                .unwrap_or_else(|| fallback_place_key(meta, e.id, base));
            let base_expr = meta
                .place_base_at(e.id)
                .cloned()
                .unwrap_or_else(|| (**base).clone());
            let order = out.tick();
            out.pushes.push(PushEvent {
                id: e.id,
                place,
                base: base_expr,
                at: *name_span,
                whole: e.span,
                order,
            });
        } else if name == "put~" {
            scan_expr(meta, base, out);
            for arg in args {
                scan_expr(meta, arg, out);
            }
            let base_expr = meta
                .place_base_at(e.id)
                .cloned()
                .unwrap_or_else(|| (**base).clone());
            let order = out.tick();
            out.puts.push(PutEvent {
                id: e.id,
                base: base_expr,
                at: *name_span,
                whole: e.span,
                order,
            });
            return;
        }
        scan_expr(meta, base, out);
        for arg in args {
            scan_expr(meta, arg, out);
        }
        return;
    }
    match &e.kind {
        ExprKind::Str(parts) => {
            for part in parts {
                if let StrPart::Expr(x) = part {
                    scan_expr(meta, x, out);
                }
            }
        }
        ExprKind::Unary { value, .. }
        | ExprKind::Ask(value)
        | ExprKind::Fault(value) => scan_expr(meta, value, out),
        ExprKind::Member { base, .. } => scan_expr(meta, base, out),
        ExprKind::Binary { left, right, .. } => {
            scan_expr(meta, left, out);
            scan_expr(meta, right, out);
        }
        ExprKind::Within { at, list } => {
            scan_expr(meta, at, out);
            scan_expr(meta, list, out);
        }
        ExprKind::Index { base, at } => {
            scan_expr(meta, base, out);
            scan_expr(meta, at, out);
        }
        ExprKind::Chain { first, rest } => {
            scan_expr(meta, first, out);
            for (_, x) in rest {
                scan_expr(meta, x, out);
            }
        }
        ExprKind::Call { args, .. }
        | ExprKind::Create { args, .. }
        | ExprKind::ListLit(args) => {
            for x in args {
                scan_expr(meta, x, out);
            }
        }
        ExprKind::Range { start, end } => {
            scan_expr(meta, start, out);
            if let Some(end) = end {
                scan_expr(meta, end, out);
            }
        }
        ExprKind::CallValue { callee, args } => {
            scan_expr(meta, callee, out);
            for x in args {
                scan_expr(meta, x, out);
            }
        }
        ExprKind::Try { base, fault, .. } => {
            scan_expr(meta, base, out);
            if let Some(fault) = fault {
                scan_expr(meta, fault, out);
            }
        }
        ExprKind::VariantLit { base, fields, .. } => {
            scan_expr(meta, base, out);
            for (_, _, x) in fields {
                scan_expr(meta, x, out);
            }
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, _, x) in fields {
                scan_expr(meta, x, out);
            }
        }
        ExprKind::Arena(a) => {
            scan_expr(meta, &a.cap, out);
            scan_expr(meta, &a.site, out);
            scan_stmts(meta, &a.body.statements, out);
        }
        ExprKind::Block(b) => scan_stmts(meta, &b.statements, out),
        ExprKind::ChainCall { base, block, .. } => {
            scan_expr(meta, base, out);
            scan_stmts(meta, &block.body.statements, out);
        }
        ExprKind::SearchCall { base, head, .. } => {
            scan_expr(meta, base, out);
            match &**head {
                SearchHead::Arg(x) => scan_expr(meta, x, out),
                SearchHead::Pattern { .. } => {}
                SearchHead::Bind { cond, .. } => {
                    scan_expr(meta, cond, out)
                }
            }
        }
        ExprKind::Match(m) => {
            if let ExprKind::Block(b) = &m.scrutinee.kind {
                collect_nested_pushes_stmts(
                    meta,
                    &b.statements,
                    out,
                );
            } else {
                scan_expr(meta, &m.scrutinee, out);
            }
            for arm in &m.arms {
                scan_expr(meta, &arm.value, out);
            }
        }
        ExprKind::Fn(_)
        | ExprKind::Int(_)
        | ExprKind::Dec(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Char(_)
        | ExprKind::Name(_)
        | ExprKind::Empty => {}
        ExprKind::MethodCall { .. } => unreachable!("handled above"),
    }
}

fn scan_stmts(meta: &LowerMeta<'_>, stmts: &[Stmt], out: &mut EpochEvents) {
    for s in stmts {
        match s {
            Stmt::Let(l) => scan_expr(meta, &l.value, out),
            Stmt::Expr(e)
            | Stmt::Discard(e)
            | Stmt::Drain(e)
            | Stmt::Emit(e)
            | Stmt::Post(e)
            | Stmt::Assert(e)
            | Stmt::Invariant(e) => scan_expr(meta, e, out),
            Stmt::If(i) => {
                scan_expr(meta, &i.cond, out);
                scan_stmts(meta, &i.then_block.statements, out);
                if let Some(b) = &i.else_block {
                    scan_stmts(meta, &b.statements, out);
                }
            }
            Stmt::While(w) => {
                scan_expr(meta, &w.cond, out);
                scan_stmts(meta, &w.body.statements, out);
            }
            Stmt::For(f) => {
                scan_expr(meta, &f.source, out);
                scan_stmts(meta, &f.body.statements, out);
            }
            Stmt::Assign(a) => {
                if let Some(ptr) = &a.deref {
                    scan_expr(meta, ptr, out);
                }
                for step in &a.path {
                    if let Step::Index(e) = step {
                        scan_expr(meta, e, out);
                    }
                }
                scan_expr(meta, &a.value, out);
            }
            Stmt::Return(r) => {
                if let Some(e) = &r.value {
                    scan_expr(meta, e, out);
                }
            }
            Stmt::Undo(_) | Stmt::Fn(_) | Stmt::Break(_) | Stmt::Continue(_) => {}
        }
    }
}

impl<'a> Lower<'a> {
    /// Preallocates bindings caching dynamic index values for one rollback action.
    fn preseed_place_parts(
        &mut self,
        e: &Expr,
        place: &PlaceKey,
    ) -> HashMap<u32, BindingId> {
        let mut saved = HashMap::new();
        self.preseed_walk(e, place, &mut saved);
        saved
    }

    /// Returns (or allocates) the shared cache binding for an index node.
    pub(super) fn ensure_index_binding(
        &mut self,
        node: NodeId,
    ) -> BindingId {
        if let Some(&id) = self.index_values.get(&node.0) {
            return id;
        }
        let id = self.minted();
        if let Some(ty) = self.meta.types.get(node).cloned() {
            let ty = match self.active_bound() {
                Some(bound) => substituted(&ty, bound),
                None => ty,
            };
            self.set_binding_ty(id, ty.erased_effects());
        }
        self.index_values.insert(node.0, id);
        id
    }

    /// Preallocates shared index cache bindings for every rollback base in a
    /// body so alias definitions lowered before their frame still record the
    /// evaluated index values.
    pub(super) fn prepare_index_cache(&mut self, span: Option<Span>) {
        if self.index_ready {
            return;
        }
        self.index_ready = true;
        let mut nodes = Vec::new();
        for (call, base) in self.meta.place_bases.iter() {
            if let Some(span) = span
                && !(base.span.file == span.file
                    && base.span.start >= span.start
                    && base.span.start <= span.end)
            {
                continue;
            }
            if let Some(place) = self.meta.place_at(call) {
                for step in &place.steps {
                    if let PlaceStep::DynIndex(id) = step {
                        nodes.push(NodeId(*id));
                    }
                }
            }
        }
        for node in nodes {
            self.ensure_index_binding(node);
        }
    }

    fn preseed_walk(
        &mut self,
        e: &Expr,
        place: &PlaceKey,
        saved: &mut HashMap<u32, BindingId>,
    ) {
        match &e.kind {
            ExprKind::Member { base, .. }
                if !(matches!(base.kind, ExprKind::Name(_))
                    && self.resolution.use_at(base.span).is_none()) =>
            {
                self.preseed_walk(base, place, saved);
            }
            ExprKind::Index { base, at } => {
                self.preseed_walk(base, place, saved);
                let dynamic = place.steps.iter().any(|step| {
                    matches!(step, PlaceStep::DynIndex(id) if *id == at.id.0)
                });
                if dynamic {
                    let id =
                        self.ensure_index_binding(NodeId(at.id.0));
                    saved.insert(at.id.0, id);
                }
            }
            _ => {}
        }
    }

    /// Plans all rollback actions and tracking slots for one frame body.
    ///
    /// `top_level_undos` in `stmts` open new epochs. Nested `match` first
    /// blocks, closures, and compensation bodies are not part of this frame.
    pub(super) fn plan_frame(
        &mut self,
        stmts: &[Stmt],
        inherited_bases: &HashMap<PlaceKey, Expr>,
        entry_span: Option<Span>,
    ) -> FramePlan {
        let mut epochs = vec![EpochEvents::default()];
        let mut undos: Vec<(NodeId, TreeBlock, Span)> = Vec::new();
        for s in stmts {
            if let Stmt::Undo(b) = s {
                undos.push((b.id, b.clone(), b.span));
                epochs.push(EpochEvents::default());
                continue;
            }
            let mut events = std::mem::take(epochs.last_mut().expect("epoch"));
            scan_stmts(&self.meta, std::slice::from_ref(s), &mut events);
            *epochs.last_mut().expect("epoch") = events;
        }
        let mut bases: HashMap<PlaceKey, Expr> = HashMap::new();
        if let Some(span) = entry_span {
            for (place, base) in inherited_bases {
                if self.meta.resolution.binding(place.root).is_some_and(|b| {
                    b.span.file == span.file && b.span.start < span.start
                }) {
                    bases.insert(place.clone(), base.clone());
                }
            }
        }
        for epoch in &epochs {
            for push in &epoch.pushes {
                bases
                    .entry(push.place.clone())
                    .or_insert_with(|| push.base.clone());
            }
        }
        let mut first_own: HashMap<PlaceKey, usize> = HashMap::new();
        for (e, epoch) in epochs.iter().enumerate() {
            for push in &epoch.pushes {
                first_own.entry(push.place.clone()).or_insert(e);
            }
        }
        let mut slots: Vec<(usize, usize, PlaceKey, CutSlot)> = Vec::new();
        let total = epochs.len();
        enum Planned {
            Cut(usize),
            Back(usize),
        }
        for e in 0..total {
            enum Timeline {
                Push(usize),
                Put(usize),
                Nested(usize),
            }
            let mut timeline: Vec<(usize, Timeline)> = Vec::new();
            for (i, push) in epochs[e].pushes.iter().enumerate() {
                timeline.push((push.order, Timeline::Push(i)));
            }
            for (i, put) in epochs[e].puts.iter().enumerate() {
                timeline.push((put.order, Timeline::Put(i)));
            }
            for (i, (_, order)) in epochs[e].nested.iter().enumerate() {
                timeline.push((*order, Timeline::Nested(i)));
            }
            timeline.sort_by_key(|(order, _)| *order);
            // Segments split rollback ordering at put~; nested slot planning
            // is scoped to one segment so loops stay in a single segment and
            // unwind deeper child places before parent places.
            let mut event_segments: Vec<usize> =
                Vec::with_capacity(timeline.len());
            let mut segment_own: Vec<HashSet<PlaceKey>> =
                vec![HashSet::new()];
            let mut segment = 0usize;
            for (_, event) in &timeline {
                match event {
                    Timeline::Push(i) => {
                        let place = &epochs[e].pushes[*i].place;
                        event_segments.push(segment);
                        segment_own[segment].insert(place.clone());
                    }
                    Timeline::Nested(_) => {
                        event_segments.push(segment);
                    }
                    Timeline::Put(_) => {
                        event_segments.push(segment);
                        segment += 1;
                        segment_own.push(HashSet::new());
                    }
                }
            }
            let mut groups: Vec<CutGroup> = Vec::new();
            let mut backs: Vec<usize> = Vec::new();
            let mut actions: Vec<((usize, u8, usize, usize), Planned)> =
                Vec::new();
            let mut open_group: Option<usize> = None;
            let mut crossed: HashSet<PlaceKey> = HashSet::new();
            let mut cur_segment = 0usize;
            for ((order, event), segment) in
                timeline.into_iter().zip(event_segments)
            {
                if segment != cur_segment {
                    cur_segment = segment;
                    open_group = None;
                    crossed.clear();
                }
                match event {
                    Timeline::Nested(i) => {
                        open_group = None;
                        let (nested, norder) = &epochs[e].nested[i];
                        for (place, &first) in &first_own {
                            if first >= e
                                || segment_own[cur_segment]
                                    .contains(place)
                                || !place.overlaps(nested)
                                || !crossed.insert(place.clone())
                            {
                                continue;
                            }
                            let base = bases
                                .get(place)
                                .cloned()
                                .unwrap_or_else(|| {
                                    panic!(
                                        "a cross-epoch slot has a base"
                                    )
                                });
                            let idx = groups.len();
                            let depth = place.steps.len();
                            groups.push(CutGroup {
                                place: place.clone(),
                                at: base.span,
                                whole: base.span,
                                base,
                                pushes: Vec::new(),
                            });
                            actions.push((
                                (cur_segment, 0, depth, *norder),
                                Planned::Cut(idx),
                            ));
                        }
                    }
                    Timeline::Push(i) => {
                        let push = &epochs[e].pushes[i];
                        let cont = open_group.filter(|&g| {
                            groups[g].place == push.place
                        });
                        if let Some(g) = cont {
                            groups[g].pushes.push(push.id);
                        } else {
                            let g = groups.len();
                            let depth = push.place.steps.len();
                            groups.push(CutGroup {
                                place: push.place.clone(),
                                base: push.base.clone(),
                                at: push.at,
                                whole: push.whole,
                                pushes: vec![push.id],
                            });
                            open_group = Some(g);
                            actions.push((
                                (cur_segment, 0, depth, order),
                                Planned::Cut(g),
                            ));
                        }
                    }
                    Timeline::Put(i) => {
                        let b = backs.len();
                        backs.push(i);
                        actions.push((
                            (cur_segment, 1, 0, order),
                            Planned::Back(b),
                        ));
                        open_group = None;
                    }
                }
            }
            actions.sort_by_key(|(key, _)| *key);
            for ((segment, _, _, _), action) in actions {
                match action {
                    Planned::Cut(g) => {
                        let group = &groups[g];
                        let place = group.place.clone();
                        let base = bases
                            .get(&place)
                            .cloned()
                            .unwrap_or_else(|| group.base.clone());
                        let (at, whole) = (group.at, group.whole);
                        let mark = self.armed.len() + 1;
                        let flag = self.minted();
                        let len = self.minted();
                        let int64 = Ty::Int(IntWidth::signed(64));
                        self.set_binding_ty(flag, int64.clone());
                        self.set_binding_ty(len, int64);
                        let saved =
                            self.preseed_place_parts(&base, &place);
                        let action_index = self.armed.len();
                        self.armed.push(Armed::Cut {
                            base,
                            saved,
                            flag,
                            len,
                            mark,
                            at,
                            whole,
                        });
                        let slot = CutSlot {
                            flag,
                            len,
                            mark,
                            action_index,
                            segment,
                        };
                        for &push in &group.pushes {
                            self.push_plan
                                .insert(push, slot.clone());
                        }
                        slots.push((e, segment, place, slot));
                    }
                    Planned::Back(b) => {
                        let put = &epochs[e].puts[backs[b]];
                        let old_ty =
                            self.meta.undo_old.get(put.id).map(|t| {
                                let ty = match self.active_bound() {
                                    Some(bound) => {
                                        substituted(t, bound)
                                    }
                                    None => t.clone(),
                                };
                                ty.erased_effects()
                            });
                        let flag = self.minted();
                        let index = self.minted();
                        let old = self.minted();
                        let int64 = Ty::Int(IntWidth::signed(64));
                        self.set_binding_ty(flag, int64.clone());
                        self.set_binding_ty(index, int64);
                        if let Some(ty) = &old_ty {
                            self.set_binding_ty(old, ty.clone());
                        }
                        let place = self
                            .meta
                            .place_at(put.id)
                            .cloned()
                            .unwrap_or_else(|| {
                                fallback_place_key(
                                    &self.meta,
                                    put.id,
                                    &put.base,
                                )
                            });
                        let base = bases
                            .get(&place)
                            .cloned()
                            .unwrap_or_else(|| put.base.clone());
                        let saved =
                            self.preseed_place_parts(&base, &place);
                        let action_index = self.armed.len();
                        self.armed.push(Armed::Back {
                            base,
                            saved,
                            flag,
                            index,
                            old,
                            old_ty: old_ty.clone(),
                            at: put.at,
                            whole: put.whole,
                        });
                        self.put_plan.insert(
                            put.id,
                            PutSlot {
                                flag,
                                index,
                                old,
                                old_ty,
                                action_index,
                                segment,
                            },
                        );
                    }
                }
            }
            if e < undos.len() {
                let (id, block, span) = &undos[e];
                let action_index = self.armed.len();
                self.armed.push(Armed::Undo {
                    block: block.clone(),
                    span: *span,
                });
                self.undo_plan.insert(
                    *id,
                    UndoSlot { action_index },
                );
            }
        }
        FramePlan { slots, bases }
    }

    fn expr_root_binding(&self, e: &Expr) -> Option<BindingId> {
        match &e.kind {
            ExprKind::Name(_) => self.resolution.use_at(e.span),
            ExprKind::Member { base, .. }
            | ExprKind::Index { base, .. } => {
                self.expr_root_binding(base)
            }
            ExprKind::Unary {
                op: UnOp::Deref,
                value,
            } => self.expr_root_binding(value),
            _ => None,
        }
    }

    /// Clears armed flags of rollback slots whose root binding is declared
    /// inside a loop body, so a previous iteration's slot never replays
    /// against a fresh collection.
    pub(super) fn reset_loop_slots(&mut self, span: Span) {
        let flags: Vec<BindingId> = self
            .armed
            .iter()
            .filter_map(|action| match action {
                Armed::Cut { base, flag, .. }
                | Armed::Back { base, flag, .. } => {
                    let root = self.expr_root_binding(base)?;
                    let inside = self.resolution.binding(root).is_some_and(
                        |b| {
                            b.span.file == span.file
                                && b.span.start >= span.start
                                && b.span.start <= span.end
                        },
                    );
                    inside.then_some(*flag)
                }
                Armed::Undo { .. } => None,
            })
            .collect();
        if flags.is_empty() {
            return;
        }
        let block = self.here();
        let at = Span::new(span.file, span.start, span.start);
        let int64 = Ty::Int(IntWidth::signed(64));
        for flag in flags {
            self.write_constant_typed(
                block,
                flag,
                ARMED,
                "0",
                at,
                Some(&int64),
            );
        }
    }

    /// Creates the root function frame and initializes its slots in block 0.
    pub(super) fn start_body(&mut self, body: &TreeBlock) {
        self.prepare_index_cache(Some(body.span));
        self.start_statements(&body.statements);
    }

    /// Creates the root frame for a body given as statements.
    pub(super) fn start_statements(&mut self, stmts: &[Stmt]) {
        if !self.index_ready {
            self.prepare_index_cache(None);
        }
        let plan = self.plan_frame(stmts, &HashMap::new(), None);
        let end = self.armed.len();
        self.emit_frame_init(BlockId(0), 0, end);
        self.frames.push(Frame {
            key: None,
            local: false,
            armed_from: 0,
            armed_end: end,
            subject: None,
            subject_ty: None,
            walks: 0,
            cells: 0,
            epoch: 0,
            segment: 0,
            slots: plan.slots,
            bases: plan.bases,
            live: Vec::new(),
            ok: None,
            fail: None,
        });
    }

    pub(super) fn local_frame(&self) -> Option<Frame> {
        self.frames.last().filter(|f| f.local).cloned()
    }

    pub(super) fn record_success_exit(&mut self, span: Span) {
        let frames: Vec<NodeId> = self
            .frames
            .iter()
            .filter(|f| f.local)
            .filter_map(|f| f.key)
            .collect();
        self.record_exit_frames(frames, span);
    }

    pub(super) fn record_exit_frames(
        &mut self,
        frames: Vec<NodeId>,
        span: Span,
    ) {
        if frames.is_empty() {
            return;
        }
        let block = self.here();
        if let Some(meta) = &mut self.mir_meta {
            meta.success_exits.push(crate::lower::meta::ExitPoint {
                block,
                frames,
                span,
            });
        }
    }

    /// Exits the innermost local frame through its fault dispatch.
    pub(super) fn local_fail_edge(
        &mut self,
        value: Option<Reg>,
        at: Span,
    ) -> Result<(), Untranslated> {
        let Some(frame) = self.local_frame() else {
            return Err(Untranslated(at));
        };
        let (Some(subject), Some(subject_ty)) =
            (frame.subject, frame.subject_ty.clone())
        else {
            return Err(Untranslated(at));
        };
        let Some(value) = value else {
            return Err(Untranslated(at));
        };
        self.set_reg_ty(value, subject_ty);
        self.lay(Instr::Store {
            binding: subject,
            name: "subject".to_string(),
            value,
            span: at,
        });
        self.leave_walks(frame.walks)?;
        self.run_armed_range(
            frame.armed_from,
            Some((subject, at)),
        )?;
        self.close_cells(frame.cells);
        let depth = frame.cells.min(self.cell_frames.len());
        let snapshot = self.cell_frames[..depth].to_vec();
        let block = self.here();
        if let Some(top) = self.frames.last_mut() {
            top.live.push((block, snapshot));
        }
        self.seal_with(End::Goto(
            frame.fail.ok_or(Untranslated(at))?,
        ));
        Ok(())
    }

    /// Exits the innermost local frame through its success dispatch.
    pub(super) fn local_success_edge(
        &mut self,
        success: Reg,
        at: Span,
    ) -> Result<(), Untranslated> {
        let Some(frame) = self.local_frame() else {
            return Err(Untranslated(at));
        };
        let (Some(subject), Some(subject_ty)) =
            (frame.subject, frame.subject_ty.clone())
        else {
            return Err(Untranslated(at));
        };
        let wrapped = self.wrap_n(success, 1, at, &subject_ty);
        self.set_reg_ty(wrapped, subject_ty);
        self.lay(Instr::Store {
            binding: subject,
            name: "subject".to_string(),
            value: wrapped,
            span: at,
        });
        let actions: Vec<Armed> = self.armed
            [frame.armed_from..frame.armed_end.min(self.armed.len())]
            .to_vec();
        for action in actions {
            if let Armed::Back {
                old,
                old_ty: Some(ty),
                at,
                ..
            } = action
            {
                let op = self.empty_op(at);
                let empty = self.fresh();
                self.lay(Instr::Set {
                    dest: empty,
                    op,
                    span: at,
                });
                self.set_reg_ty(empty, ty);
                self.lay(Instr::Store {
                    binding: old,
                    name: "old".to_string(),
                    value: empty,
                    span: at,
                });
            }
        }
        self.close_cells(frame.cells);
        let depth = frame.cells.min(self.cell_frames.len());
        let snapshot = self.cell_frames[..depth].to_vec();
        let block = self.here();
        if let Some(top) = self.frames.last_mut() {
            top.live.push((block, snapshot));
        }
        self.seal_with(End::Goto(
            frame.ok.ok_or(Untranslated(at))?,
        ));
        Ok(())
    }

    /// Emits zero/empty initialization for the actions of a frame segment
    /// into `block` before the body entry.
    pub(super) fn emit_frame_init(
        &mut self,
        block: BlockId,
        from: usize,
        to: usize,
    ) {
        let actions: Vec<Armed> =
            self.armed[from..to].to_vec();
        let int64 = Ty::Int(IntWidth::signed(64));
        for action in &actions {
            match action {
                Armed::Undo { .. } => {}
                Armed::Cut {
                    flag,
                    len,
                    at,
                    ..
                } => {
                    self.write_constant_typed(
                        block, *flag, ARMED, "0", *at,
                        Some(&int64),
                    );
                    self.write_constant_typed(
                        block, *len, "len", "0", *at,
                        Some(&int64),
                    );
                }
                Armed::Back {
                    flag,
                    index,
                    old,
                    old_ty,
                    at,
                    ..
                } => {
                    self.write_constant_typed(
                        block, *flag, ARMED, "0", *at,
                        Some(&int64),
                    );
                    self.write_constant_typed(
                        block, *index, "index", "0", *at,
                        Some(&int64),
                    );
                    self.write_constant_typed(
                        block,
                        *old,
                        "old",
                        "empty",
                        *at,
                        old_ty.as_ref(),
                    );
                }
            }
        }
    }
}
