use std::collections::{BTreeMap, BTreeSet, HashMap};

use fortis_check::{CheckArtifact, IntWidth, SiteTable, Ty, check_artifact};
use fortis_diagnostics::{Sink, SourceFile, Span};
use fortis_graph::{
    Block, BlockId, End, Freed, Graph, Instr, Op, Reg, RegionId, TypedContext,
    UNPLACED, Where, bodiless_from, freeing_all, lower_body_typed,
    materialize_drops, reachable, verify_graph,
};
use fortis_lexer::Lexer;
use fortis_trap::Reason;
use fortis_tree::BindingId;

fn sp() -> Span {
    Span::new(0, 0, 0)
}

fn int_ty() -> Ty {
    Ty::Int(IntWidth::signed(64))
}

fn base_graph(blocks: Vec<Block>) -> Graph {
    Graph {
        kind: "function",
        name: "f".to_string(),
        blocks,
        regions: vec![None],
        stepped: Vec::new(),
        minted_from: 100,
        condition_calls: HashMap::new(),
        params: Vec::new(),
        result: None,
        reg_types: Vec::new(),
        binding_types: BTreeMap::new(),
        site_ids: BTreeMap::new(),
    }
}

fn lower_typed(src: &str, fn_name: &str) -> (Graph, CheckArtifact, BTreeSet<BindingId>) {
    let file = SourceFile::new(0, "verify.ft", src);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = fortis_parser::parse(tokens, &mut sink);
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
    let checked = check_artifact(&program, &mut sink);
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
    let func = program
        .functions
        .iter()
        .find(|f| f.name == fn_name)
        .expect("function present");
    let sigs = fortis_check::signatures(&program);
    let (_, param_tys, result_ty) = sigs
        .into_iter()
        .find(|(n, _, _)| n == fn_name)
        .expect("signature present");
    let params: Vec<(BindingId, String, Ty)> = func
        .params
        .iter()
        .zip(param_tys.iter())
        .map(|(p, t)| {
            let id = checked
                .resolution
                .declared_at(p.name_span, &p.name)
                .expect("param binding");
            (id, p.name.clone(), t.clone())
        })
        .collect();
    let owning: BTreeSet<BindingId> = params
        .iter()
        .filter(|(_, _, t)| fortis_check::owns_memory(&program, t))
        .map(|(id, _, _)| *id)
        .collect();
    let bound = HashMap::new();
    let nodes = fortis_check::NodesBySpan::new(&program);
    let ctx = TypedContext {
        nodes: &nodes,
        params: &params,
        result: result_ty.as_ref(),
        meta: checked.lower_meta(),
        bound: &bound,
        program: Some(&program),
        field_type: fortis_check::Layout::program_field_type,
    };
    let (graph, _) = lower_body_typed(
        "function",
        fn_name,
        &func.body,
        None,
        &ctx,
    )
    .expect("lower_body_typed");
    (graph, checked, owning)
}

#[test]
fn cfg_checks_reject_malformed_graphs() {
    let empty = base_graph(Vec::new());
    assert!(verify_graph(&empty, None, None, false).is_err());

    let mut bad_root = base_graph(vec![Block {
        instrs: Vec::new(),
        end: End::Stop,
        region: RegionId(0),
    }]);
    bad_root.regions = vec![Some(RegionId(0))];
    assert!(verify_graph(&bad_root, None, None, false).is_err());

    let mut bad_parent = base_graph(vec![Block {
        instrs: Vec::new(),
        end: End::Stop,
        region: RegionId(0),
    }]);
    bad_parent.regions = vec![None, Some(RegionId(1))];
    assert!(verify_graph(&bad_parent, None, None, false).is_err());

    let bad_region = base_graph(vec![Block {
        instrs: Vec::new(),
        end: End::Stop,
        region: RegionId(2),
    }]);
    assert!(verify_graph(&bad_region, None, None, false).is_err());

    let bad_goto = base_graph(vec![Block {
        instrs: Vec::new(),
        end: End::Goto(BlockId(5)),
        region: RegionId(0),
    }]);
    assert!(verify_graph(&bad_goto, None, None, false).is_err());

    let bad_branch = base_graph(vec![Block {
        instrs: vec![Instr::Set {
            dest: Reg(0),
            op: Op::Const("true".into()),
            span: sp(),
        }],
        end: End::Branch {
            cond: Reg(0),
            then: BlockId(0),
            other: BlockId(3),
        },
        region: RegionId(0),
    }]);
    assert!(verify_graph(&bad_branch, None, None, false).is_err());
}

#[test]
fn ssa_and_dominator_checks() {
    let dup = base_graph(vec![Block {
        instrs: vec![
            Instr::Set {
                dest: Reg(0),
                op: Op::Const("1".into()),
                span: sp(),
            },
            Instr::Set {
                dest: Reg(0),
                op: Op::Const("2".into()),
                span: sp(),
            },
        ],
        end: End::Stop,
        region: RegionId(0),
    }]);
    assert!(verify_graph(&dup, None, None, false).is_err());

    let undef = base_graph(vec![Block {
        instrs: Vec::new(),
        end: End::Return(Some(Reg(9))),
        region: RegionId(0),
    }]);
    assert!(verify_graph(&undef, None, None, false).is_err());

    let non_dom = base_graph(vec![
        Block {
            instrs: vec![Instr::Set {
                dest: Reg(0),
                op: Op::Const("true".into()),
                span: sp(),
            }],
            end: End::Branch {
                cond: Reg(0),
                then: BlockId(1),
                other: BlockId(2),
            },
            region: RegionId(0),
        },
        Block {
            instrs: vec![Instr::Set {
                dest: Reg(1),
                op: Op::Const("7".into()),
                span: sp(),
            }],
            end: End::Goto(BlockId(2)),
            region: RegionId(0),
        },
        Block {
            instrs: Vec::new(),
            end: End::Return(Some(Reg(1))),
            region: RegionId(0),
        },
    ]);
    assert!(verify_graph(&non_dom, None, None, false).is_err());
}

#[test]
fn typing_and_erasure_checks() {
    let mut bad_cond = base_graph(vec![Block {
        instrs: vec![Instr::Set {
            dest: Reg(0),
            op: Op::Const("1".into()),
            span: sp(),
        }],
        end: End::Branch {
            cond: Reg(0),
            then: BlockId(0),
            other: BlockId(0),
        },
        region: RegionId(0),
    }]);
    bad_cond.reg_types = vec![Some(int_ty())];
    assert!(verify_graph(&bad_cond, None, None, false).is_err());

    let mut bad_assert = base_graph(vec![Block {
        instrs: vec![
            Instr::Set {
                dest: Reg(0),
                op: Op::Const("1".into()),
                span: sp(),
            },
            Instr::Set {
                dest: Reg(1),
                op: Op::Assert(Reg(0)),
                span: sp(),
            },
        ],
        end: End::Stop,
        region: RegionId(0),
    }]);
    bad_assert.reg_types = vec![Some(int_ty()), Some(Ty::Bool)];
    assert!(verify_graph(&bad_assert, None, None, false).is_err());

    let mut good_wrap = base_graph(vec![Block {
        instrs: vec![
            Instr::Set {
                dest: Reg(0),
                op: Op::Const("1".into()),
                span: sp(),
            },
            Instr::Set {
                dest: Reg(1),
                op: Op::WrapMaybe { value: Reg(0) },
                span: sp(),
            },
            Instr::Set {
                dest: Reg(2),
                op: Op::Present(Reg(1)),
                span: sp(),
            },
            Instr::Set {
                dest: Reg(3),
                op: Op::Inside(Reg(1)),
                span: sp(),
            },
        ],
        end: End::Return(Some(Reg(3))),
        region: RegionId(0),
    }]);
    good_wrap.result = Some(int_ty());
    good_wrap.reg_types = vec![
        Some(int_ty()),
        Some(Ty::optional(int_ty())),
        Some(Ty::Bool),
        Some(int_ty()),
    ];
    assert!(verify_graph(&good_wrap, None, None, false).is_ok());

    let mut bad_wrap = good_wrap.clone();
    bad_wrap.reg_types[1] = Some(Ty::optional(Ty::Bool));
    assert!(verify_graph(&bad_wrap, None, None, false).is_err());

    let mut unerased = good_wrap.clone();
    unerased.reg_types[0] = Some(Ty::Var("T".into()));
    assert!(verify_graph(&unerased, None, None, false).is_err());

    let mut bad_store = base_graph(vec![Block {
        instrs: vec![
            Instr::Set {
                dest: Reg(0),
                op: Op::Const("1".into()),
                span: sp(),
            },
            Instr::Store {
                binding: BindingId(1),
                name: "x".into(),
                value: Reg(0),
                span: sp(),
            },
        ],
        end: End::Stop,
        region: RegionId(0),
    }]);
    bad_store.reg_types = vec![Some(int_ty())];
    bad_store.binding_types.insert(BindingId(1), Ty::Bool);
    assert!(verify_graph(&bad_store, None, None, false).is_err());

    let mut bad_ret = base_graph(vec![Block {
        instrs: vec![Instr::Set {
            dest: Reg(0),
            op: Op::Const("1".into()),
            span: sp(),
        }],
        end: End::Return(Some(Reg(0))),
        region: RegionId(0),
    }]);
    bad_ret.reg_types = vec![Some(int_ty())];
    bad_ret.result = Some(Ty::Bool);
    assert!(verify_graph(&bad_ret, None, None, false).is_err());
}

#[test]
fn site_table_bounds_checked() {
    let mut table = SiteTable::default();
    let valid = table.note(sp(), Reason::Rejected);

    let mut g = base_graph(vec![Block {
        instrs: vec![
            Instr::Set {
                dest: Reg(0),
                op: Op::EmptyMaybe { site: valid },
                span: sp(),
            },
            Instr::Set {
                dest: Reg(1),
                op: Op::EmptyMaybe { site: UNPLACED },
                span: sp(),
            },
        ],
        end: End::Stop,
        region: RegionId(0),
    }]);
    g.site_ids.insert((0, 0), valid);
    assert!(verify_graph(&g, None, Some(&table), false).is_ok());

    let mut bad_empty = g.clone();
    bad_empty.blocks[0].instrs[0] = Instr::Set {
        dest: Reg(0),
        op: Op::EmptyMaybe { site: 99 },
        span: sp(),
    };
    assert!(verify_graph(&bad_empty, None, Some(&table), false).is_err());

    let mut bad_map = g.clone();
    bad_map.site_ids.insert((0, 1), 42);
    assert!(verify_graph(&bad_map, None, Some(&table), false).is_err());
}

#[test]
fn ownership_flow_catches_double_drop_uaf_leak_and_conflict() {
    let b = BindingId(1);
    let owning = BTreeSet::from([b]);

    let double_drop = base_graph(vec![Block {
        instrs: vec![
            Instr::Set {
                dest: Reg(0),
                op: Op::Const("1".into()),
                span: sp(),
            },
            Instr::Store {
                binding: b,
                name: "s".into(),
                value: Reg(0),
                span: sp(),
            },
            Instr::Drop { binding: b, span: sp() },
            Instr::Drop { binding: b, span: sp() },
        ],
        end: End::Stop,
        region: RegionId(0),
    }]);
    assert!(verify_graph(&double_drop, Some(&owning), None, true).is_err());

    let uaf = base_graph(vec![Block {
        instrs: vec![
            Instr::Set {
                dest: Reg(0),
                op: Op::Const("1".into()),
                span: sp(),
            },
            Instr::Store {
                binding: b,
                name: "s".into(),
                value: Reg(0),
                span: sp(),
            },
            Instr::Drop { binding: b, span: sp() },
            Instr::Set {
                dest: Reg(1),
                op: Op::Load {
                    binding: b,
                    name: "s".into(),
                },
                span: sp(),
            },
        ],
        end: End::Stop,
        region: RegionId(0),
    }]);
    assert!(verify_graph(&uaf, Some(&owning), None, true).is_err());

    let leak = base_graph(vec![Block {
        instrs: vec![
            Instr::Set {
                dest: Reg(0),
                op: Op::Const("1".into()),
                span: sp(),
            },
            Instr::Store {
                binding: b,
                name: "s".into(),
                value: Reg(0),
                span: sp(),
            },
        ],
        end: End::Return(None),
        region: RegionId(0),
    }]);
    assert!(verify_graph(&leak, Some(&owning), None, true).is_err());

    let conflict = base_graph(vec![
        Block {
            instrs: vec![
                Instr::Set {
                    dest: Reg(0),
                    op: Op::Const("true".into()),
                    span: sp(),
                },
                Instr::Set {
                    dest: Reg(1),
                    op: Op::Const("1".into()),
                    span: sp(),
                },
                Instr::Store {
                    binding: b,
                    name: "s".into(),
                    value: Reg(1),
                    span: sp(),
                },
            ],
            end: End::Branch {
                cond: Reg(0),
                then: BlockId(1),
                other: BlockId(2),
            },
            region: RegionId(0),
        },
        Block {
            instrs: vec![Instr::Drop { binding: b, span: sp() }],
            end: End::Goto(BlockId(2)),
            region: RegionId(0),
        },
        Block {
            instrs: Vec::new(),
            end: End::Stop,
            region: RegionId(0),
        },
    ]);
    assert!(verify_graph(&conflict, Some(&owning), None, true).is_err());

    // Uninitialized on one arm and Dead on the other merges cleanly.
    let cond_dead = base_graph(vec![
        Block {
            instrs: vec![Instr::Set {
                dest: Reg(0),
                op: Op::Const("true".into()),
                span: sp(),
            }],
            end: End::Branch {
                cond: Reg(0),
                then: BlockId(1),
                other: BlockId(2),
            },
            region: RegionId(0),
        },
        Block {
            instrs: vec![
                Instr::Set {
                    dest: Reg(1),
                    op: Op::Const("1".into()),
                    span: sp(),
                },
                Instr::Store {
                    binding: b,
                    name: "s".into(),
                    value: Reg(1),
                    span: sp(),
                },
                Instr::Drop { binding: b, span: sp() },
            ],
            end: End::Goto(BlockId(2)),
            region: RegionId(0),
        },
        Block {
            instrs: Vec::new(),
            end: End::Stop,
            region: RegionId(0),
        },
    ]);
    assert!(verify_graph(&cond_dead, Some(&owning), None, true).is_ok());

    // Returning an owning load transfers ownership without leak.
    let returned = base_graph(vec![Block {
        instrs: vec![
            Instr::Set {
                dest: Reg(0),
                op: Op::Const("1".into()),
                span: sp(),
            },
            Instr::Store {
                binding: b,
                name: "s".into(),
                value: Reg(0),
                span: sp(),
            },
            Instr::Set {
                dest: Reg(1),
                op: Op::Load {
                    binding: b,
                    name: "s".into(),
                },
                span: sp(),
            },
        ],
        end: End::Return(Some(Reg(1))),
        region: RegionId(0),
    }]);
    assert!(verify_graph(&returned, Some(&owning), None, true).is_ok());
}

#[test]
fn materialize_drops_entry_after_and_edge_trampoline() {
    let p = BindingId(1);
    let x = BindingId(2);
    let mut g = base_graph(vec![
        Block {
            instrs: vec![
                Instr::Set {
                    dest: Reg(0),
                    op: Op::Const("true".into()),
                    span: sp(),
                },
                Instr::Set {
                    dest: Reg(1),
                    op: Op::Const("1".into()),
                    span: sp(),
                },
                Instr::Store {
                    binding: x,
                    name: "x".into(),
                    value: Reg(1),
                    span: sp(),
                },
            ],
            end: End::Branch {
                cond: Reg(0),
                then: BlockId(1),
                other: BlockId(2),
            },
            region: RegionId(0),
        },
        Block {
            instrs: Vec::new(),
            end: End::Return(None),
            region: RegionId(0),
        },
        Block {
            instrs: Vec::new(),
            end: End::Return(None),
            region: RegionId(0),
        },
    ]);
    g.params.push((p, "p".into(), Ty::Str));
    g.site_ids.insert((0, 0), 7);
    g.site_ids.insert((0, 1), 8);

    let freed = vec![
        Freed { binding: p, at: Where::Entry },
        Freed { binding: x, at: Where::OnEdge(BlockId(0), BlockId(1)) },
        Freed { binding: x, at: Where::OnEdge(BlockId(0), BlockId(2)) },
    ];
    materialize_drops(&mut g, &freed);

    assert_eq!(g.blocks.len(), 5);
    assert!(matches!(g.blocks[0].instrs[0], Instr::Drop { binding, .. } if binding == p));
    assert_eq!(g.site_ids.get(&(0, 1)), Some(&7));
    assert_eq!(g.site_ids.get(&(0, 2)), Some(&8));
    assert_eq!(
        g.blocks[0].end,
        End::Branch {
            cond: Reg(0),
            then: BlockId(3),
            other: BlockId(4),
        }
    );
    assert_eq!(g.blocks[3].end, End::Goto(BlockId(1)));
    assert_eq!(g.blocks[4].end, End::Goto(BlockId(2)));

    let owning = BTreeSet::from([p, x]);
    assert!(verify_graph(&g, Some(&owning), None, true).is_ok());
}

#[test]
fn bodiless_from_tracks_direct_fn_value_and_message_reachability() {
    let main_g = base_graph(vec![Block {
        instrs: vec![
            Instr::Set {
                dest: Reg(0),
                op: Op::Call {
                    callee: "fortis_read_line".into(),
                    args: Vec::new(),
                },
                span: sp(),
            },
            Instr::Set {
                dest: Reg(1),
                op: Op::Call {
                    callee: "helper".into(),
                    args: Vec::new(),
                },
                span: sp(),
            },
        ],
        end: End::Stop,
        region: RegionId(0),
    }]);
    let helper_g = base_graph(vec![Block {
        instrs: vec![Instr::Set {
            dest: Reg(0),
            op: Op::FnValue {
                name: "missing_fn".into(),
                captured: Vec::new(),
            },
            span: sp(),
        }],
        end: End::Stop,
        region: RegionId(0),
    }]);
    let graphs = HashMap::from([("main", &main_g), ("helper", &helper_g)]);

    assert_eq!(
        bodiless_from(
            "main",
            |name| graphs.get(name).copied(),
            |_, _, _| None,
            &[],
        ),
        Some("missing_fn".to_string())
    );
    assert_eq!(
        bodiless_from(
            "main",
            |name| graphs.get(name).copied(),
            |_, _, _| None,
            &["missing_fn"],
        ),
        None
    );

    let msg_g = base_graph(vec![Block {
        instrs: vec![
            Instr::Set {
                dest: Reg(0),
                op: Op::Const("1".into()),
                span: sp(),
            },
            Instr::Set {
                dest: Reg(1),
                op: Op::Message {
                    letter: fortis_graph::Letter::Ask,
                    base: Reg(0),
                    name: "ping".into(),
                    args: Vec::new(),
                },
                span: sp(),
            },
        ],
        end: End::Stop,
        region: RegionId(0),
    }]);
    let graphs2 = HashMap::from([("main", &msg_g)]);
    assert_eq!(
        bodiless_from(
            "main",
            |name| graphs2.get(name).copied(),
            |caller, dest, _| {
                (caller == "main" && dest == 1).then(|| "Worker.ping".to_string())
            },
            &[],
        ),
        Some("Worker.ping".to_string())
    );
}

#[test]
fn typed_lowering_emits_wrap_and_empty_maybe_and_verifies() {
    let src = "
        wrap(flag as bool, x as ~int) as ~int {
            y as ~int = x.when { |v| v > 0 };
            if flag {
                return 7;
            }
            return y;
        }
        main() {}
    ";
    let (mut g, checked, owning) = lower_typed(src, "wrap");
    assert_eq!(g.params.len(), 2);
    assert_eq!(g.result, Some(Ty::optional(int_ty())));
    assert!(!g.reg_types.is_empty());

    let has_wrap = g.blocks.iter().any(|b| {
        b.instrs.iter().any(|i| {
            matches!(i, Instr::Set { op: Op::WrapMaybe { .. }, .. })
        })
    });
    let has_empty = g.blocks.iter().any(|b| {
        b.instrs.iter().any(|i| {
            matches!(i, Instr::Set { op: Op::EmptyMaybe { .. }, .. })
        })
    });
    assert!(has_wrap, "expected Op::WrapMaybe in lowered graph");
    assert!(has_empty, "expected Op::EmptyMaybe in lowered graph");

    let reach = reachable(&g);
    let owning_vec: Vec<_> = owning.iter().copied().collect();
    let freed = freeing_all(&g, &reach, &owning_vec, &BTreeSet::new(), &BTreeSet::new());
    materialize_drops(&mut g, &freed);
    verify_graph(&g, Some(&owning), Some(&checked.sites), true).expect("verify typed wrap");
}

#[test]
fn typed_lowering_erases_generic_and_verifies_unused_owning_param() {
    let src = "
        ignore_text(s as string) as int {
            return 42;
        }
        main() {}
    ";
    let (mut g, checked, owning) = lower_typed(src, "ignore_text");
    assert_eq!(owning.len(), 1);
    let reach = reachable(&g);
    let owning_vec: Vec<_> = owning.iter().copied().collect();
    let freed = freeing_all(&g, &reach, &owning_vec, &BTreeSet::new(), &BTreeSet::new());
    assert!(freed.iter().any(|f| f.at == Where::Entry));
    materialize_drops(&mut g, &freed);
    verify_graph(&g, Some(&owning), Some(&checked.sites), true).expect("verify unused param");
}

#[test]
fn typed_lowering_verifies_undo_push_put_and_rollback() {
    let src = "
        mutate_both(
            log as MutRef<List<int>>,
            m as MutRef<Map<string, int>>,
            xs as List<int>,
        ) as ~int {
            ~{ fortis_print(\"rollback\"); }
            log.push~(1);
            m.put~(\"a\", 2);
            v as int = xs.first().or_return();
            return v;
        }
        main() {}
    ";
    let (mut g, checked, owning) = lower_typed(src, "mutate_both");
    let has_empty_maybe = g.blocks.iter().any(|b| {
        b.instrs.iter().any(|i| {
            matches!(i, Instr::Set { op: Op::EmptyMaybe { .. }, .. })
        })
    });
    assert!(has_empty_maybe, "expected Op::EmptyMaybe for put~ old slot");
    let reach = reachable(&g);
    let owning_vec: Vec<_> = owning.iter().copied().collect();
    let freed = freeing_all(&g, &reach, &owning_vec, &BTreeSet::new(), &BTreeSet::new());
    materialize_drops(&mut g, &freed);
    verify_graph(&g, Some(&owning), Some(&checked.sites), true)
        .expect("verify typed push~/put~/rollback");
}

#[test]
fn typed_lowering_verifies_search_find_into_fresh_binding() {
    let src = "
        find_it(xs as List<int>) as ~int {
            found as ~int = xs.find(2);
            return found;
        }
        main() {}
    ";
    let (mut g, checked, owning) = lower_typed(src, "find_it");
    let has_empty_maybe = g.blocks.iter().any(|b| {
        b.instrs.iter().any(|i| {
            matches!(i, Instr::Set { op: Op::EmptyMaybe { .. }, .. })
        })
    });
    assert!(has_empty_maybe, "expected Op::EmptyMaybe for find init");
    let reach = reachable(&g);
    let owning_vec: Vec<_> = owning.iter().copied().collect();
    let freed = freeing_all(&g, &reach, &owning_vec, &BTreeSet::new(), &BTreeSet::new());
    materialize_drops(&mut g, &freed);
    verify_graph(&g, Some(&owning), Some(&checked.sites), true)
        .expect("verify typed SearchOp::Find");
}

#[test]
fn typed_lowering_verifies_predicate_search_find() {
    let src = "
        is_pos(n as int) as bool {
            return n > 0;
        }
        find_pos(xs as List<int>) as ~int {
            found as ~int = xs.find(is_pos);
            return found;
        }
        main() {}
    ";
    let (mut g, checked, owning) = lower_typed(src, "find_pos");
    let has_empty_maybe = g.blocks.iter().any(|b| {
        b.instrs.iter().any(|i| {
            matches!(i, Instr::Set { op: Op::EmptyMaybe { .. }, .. })
        })
    });
    assert!(has_empty_maybe, "expected Op::EmptyMaybe for predicate find init");
    let reach = reachable(&g);
    let owning_vec: Vec<_> = owning.iter().copied().collect();
    let freed = freeing_all(&g, &reach, &owning_vec, &BTreeSet::new(), &BTreeSet::new());
    materialize_drops(&mut g, &freed);
    verify_graph(&g, Some(&owning), Some(&checked.sites), true)
        .expect("verify typed predicate SearchOp::Find");
}

#[test]
fn ownership_flow_rejects_conflict_load_store_uninit_drop_and_stale_return() {
    let b = BindingId(1);
    let owning = BTreeSet::from([b]);

    let make_conflict_prefix = |tail: Vec<Instr>, end: End| {
        base_graph(vec![
            Block {
                instrs: vec![
                    Instr::Set {
                        dest: Reg(0),
                        op: Op::Const("true".into()),
                        span: sp(),
                    },
                    Instr::Set {
                        dest: Reg(1),
                        op: Op::Const("1".into()),
                        span: sp(),
                    },
                    Instr::Store {
                        binding: b,
                        name: "s".into(),
                        value: Reg(1),
                        span: sp(),
                    },
                ],
                end: End::Branch {
                    cond: Reg(0),
                    then: BlockId(1),
                    other: BlockId(2),
                },
                region: RegionId(0),
            },
            Block {
                instrs: vec![Instr::Drop { binding: b, span: sp() }],
                end: End::Goto(BlockId(2)),
                region: RegionId(0),
            },
            Block {
                instrs: tail,
                end,
                region: RegionId(0),
            },
        ])
    };

    // Conflict before Load.
    let conflict_load = make_conflict_prefix(
        vec![Instr::Set {
            dest: Reg(2),
            op: Op::Load {
                binding: b,
                name: "s".into(),
            },
            span: sp(),
        }],
        End::Stop,
    );
    assert!(verify_graph(&conflict_load, Some(&owning), None, true).is_err());

    // Conflict before Store.
    let conflict_store = make_conflict_prefix(
        vec![
            Instr::Set {
                dest: Reg(2),
                op: Op::Const("2".into()),
                span: sp(),
            },
            Instr::Store {
                binding: b,
                name: "s".into(),
                value: Reg(2),
                span: sp(),
            },
            Instr::Drop { binding: b, span: sp() },
        ],
        End::Stop,
    );
    assert!(verify_graph(&conflict_store, Some(&owning), None, true).is_err());

    // Drop on Uninitialized.
    let uninit_drop = base_graph(vec![Block {
        instrs: vec![Instr::Drop { binding: b, span: sp() }],
        end: End::Stop,
        region: RegionId(0),
    }]);
    assert!(verify_graph(&uninit_drop, Some(&owning), None, true).is_err());

    // return-after-drop: r1 = Load b; Drop b; Return(Some(r1)).
    let ret_after_drop = base_graph(vec![Block {
        instrs: vec![
            Instr::Set {
                dest: Reg(0),
                op: Op::Const("1".into()),
                span: sp(),
            },
            Instr::Store {
                binding: b,
                name: "s".into(),
                value: Reg(0),
                span: sp(),
            },
            Instr::Set {
                dest: Reg(1),
                op: Op::Load {
                    binding: b,
                    name: "s".into(),
                },
                span: sp(),
            },
            Instr::Drop { binding: b, span: sp() },
        ],
        end: End::Return(Some(Reg(1))),
        region: RegionId(0),
    }]);
    assert!(verify_graph(&ret_after_drop, Some(&owning), None, true).is_err());

    // overwrite-after-load: r1 = Load b; Store b = 2; Return(Some(r1)).
    let overwrite_after_load = base_graph(vec![Block {
        instrs: vec![
            Instr::Set {
                dest: Reg(0),
                op: Op::Const("1".into()),
                span: sp(),
            },
            Instr::Store {
                binding: b,
                name: "s".into(),
                value: Reg(0),
                span: sp(),
            },
            Instr::Set {
                dest: Reg(1),
                op: Op::Load {
                    binding: b,
                    name: "s".into(),
                },
                span: sp(),
            },
            Instr::Set {
                dest: Reg(2),
                op: Op::Const("2".into()),
                span: sp(),
            },
            Instr::Store {
                binding: b,
                name: "s".into(),
                value: Reg(2),
                span: sp(),
            },
        ],
        end: End::Return(Some(Reg(1))),
        region: RegionId(0),
    }]);
    assert!(verify_graph(&overwrite_after_load, Some(&owning), None, true).is_err());

    // return-after-overwrite-then-drop:
    // Store b = r0; r1 = Load b; Store b = r2; Drop b; Return(Some(r1)).
    let overwrite_drop_return = base_graph(vec![Block {
        instrs: vec![
            Instr::Set {
                dest: Reg(0),
                op: Op::Const("1".into()),
                span: sp(),
            },
            Instr::Store {
                binding: b,
                name: "s".into(),
                value: Reg(0),
                span: sp(),
            },
            Instr::Set {
                dest: Reg(1),
                op: Op::Load {
                    binding: b,
                    name: "s".into(),
                },
                span: sp(),
            },
            Instr::Set {
                dest: Reg(2),
                op: Op::Const("2".into()),
                span: sp(),
            },
            Instr::Store {
                binding: b,
                name: "s".into(),
                value: Reg(2),
                span: sp(),
            },
            Instr::Drop { binding: b, span: sp() },
        ],
        end: End::Return(Some(Reg(1))),
        region: RegionId(0),
    }]);
    let err = verify_graph(&overwrite_drop_return, Some(&owning), None, true)
        .expect_err("expected return after overwrite error");
    assert!(
        err.message.contains("return after overwrite"),
        "unexpected error: {}",
        err.message
    );
}

#[test]
fn owner_dropped_before_fault_view_is_refused() {
    let owner = BindingId(1);
    let owning = BTreeSet::from([owner]);
    let view = Ty::Data("ViewErr".into(), Vec::new());
    let result = Ty::Optional(
        Box::new(int_ty()),
        fortis_graph::Faults::from_atoms([
            fortis_graph::FaultAtom::Type(view.clone()),
        ]),
    );
    let mut g = base_graph(vec![Block {
        instrs: vec![
            Instr::Set {
                dest: Reg(0),
                op: Op::Const("\"alpha\"".into()),
                span: sp(),
            },
            Instr::Store {
                binding: owner,
                name: "owner".into(),
                value: Reg(0),
                span: sp(),
            },
            Instr::Set {
                dest: Reg(1),
                op: Op::Load { binding: owner, name: "owner".into() },
                span: sp(),
            },
            Instr::Set {
                dest: Reg(2),
                op: Op::MethodCall {
                    base: Reg(1),
                    name: "ref".into(),
                    args: Vec::new(),
                },
                span: sp(),
            },
            Instr::Set {
                dest: Reg(3),
                op: Op::Record {
                    name: "ViewErr".into(),
                    fields: vec![("text".into(), Reg(2))],
                },
                span: sp(),
            },
            Instr::Set {
                dest: Reg(4),
                op: Op::Fault { value: Reg(3), cause: None, site: 0 },
                span: sp(),
            },
            Instr::Drop { binding: owner, span: sp() },
        ],
        end: End::Return(Some(Reg(4))),
        region: RegionId(0),
    }]);
    g.reg_types = vec![
        Some(Ty::Str),
        Some(Ty::Str),
        Some(Ty::Ref(Box::new(Ty::Str))),
        Some(view),
        Some(result),
    ];
    let err = verify_graph(&g, Some(&owning), None, true)
        .expect_err("early drop before fault view must be refused");
    assert!(
        err.message.contains("after drop"),
        "unexpected error: {}",
        err.message
    );
}

#[test]
fn erasure_checked_on_params_and_result_even_without_body_types() {
    let mut bad_param = base_graph(vec![Block {
        instrs: Vec::new(),
        end: End::Stop,
        region: RegionId(0),
    }]);
    bad_param.params.push((BindingId(1), "x".into(), Ty::Var("T".into())));
    assert!(bad_param.reg_types.is_empty());
    assert!(bad_param.binding_types.is_empty());
    assert!(verify_graph(&bad_param, None, None, false).is_err());

    let mut bad_result = base_graph(vec![Block {
        instrs: Vec::new(),
        end: End::Stop,
        region: RegionId(0),
    }]);
    bad_result.result = Some(Ty::optional(Ty::Var("U".into())));
    assert!(bad_result.reg_types.is_empty());
    assert!(bad_result.binding_types.is_empty());
    assert!(verify_graph(&bad_result, None, None, false).is_err());
}

/// A name that exists only in `ensures` never reaches MIR, in any position.
#[test]
fn verify_rejects_names_of_postconditions() {
    let name = BindingId((1 << 31) + 1);
    assert!(name.is_proof());
    let end = |instrs| {
        base_graph(vec![Block { region: RegionId(0), instrs, end: End::Stop }])
    };
    let set = |op| Instr::Set { dest: Reg(0), op, span: sp() };
    let load = Op::Load { binding: name, name: "out".to_string() };
    let one = Op::Const("1".to_string());
    let store = Instr::Store {
        binding: name,
        name: "out".to_string(),
        value: Reg(0),
        span: sp(),
    };
    let mut graphs = vec![
        end(vec![set(load)]),
        end(vec![set(one), store]),
        end(vec![Instr::Drop { binding: name, span: sp() }]),
    ];
    let mut param = end(Vec::new());
    param.params.push((name, "out".to_string(), int_ty()));
    let mut typed = end(Vec::new());
    typed.binding_types.insert(name, int_ty());
    graphs.extend([param, typed]);
    for graph in graphs {
        let said = verify_graph(&graph, None, None, false).unwrap_err();
        assert!(said.message.contains("only in `ensures`"), "{said}");
    }
    assert!(verify_graph(&end(Vec::new()), None, None, false).is_ok());
}

#[test]
fn typed_lowering_emits_named_fault_ops_and_verifies() {
    let src = "
        struct Short { missing as int; }
        struct Other { n as int; }
        work() as int ~ Short | Other {
            r as int ~ Short = ~Short { missing = 1 };
            w as int ~ Short | Other = r;
            return match w {
                v as int => v,
                ~Short { missing, .. } => missing,
                ~Other { n, .. } => n,
            };
        }
        main() {}
    ";
    let (mut g, checked, owning) = lower_typed(src, "work");
    let mut has_fault = false;
    let mut has_widen = false;
    let mut has_part = false;
    let mut has_is_fault = false;
    for instr in g.blocks.iter().flat_map(|b| &b.instrs) {
        let Instr::Set { op, .. } = instr else { continue };
        match op {
            Op::Fault { site, .. } => {
                assert_ne!(*site, UNPLACED);
                has_fault = true;
            }
            Op::Widen { .. } => has_widen = true,
            Op::FaultPart { .. } => has_part = true,
            Op::IsFault { .. } => has_is_fault = true,
            _ => {}
        }
    }
    assert!(has_fault, "expected Op::Fault in lowered graph");
    assert!(has_widen, "expected Op::Widen in lowered graph");
    assert!(has_part, "expected Op::FaultPart in lowered graph");
    assert!(has_is_fault, "expected Op::IsFault in lowered graph");

    let reach = reachable(&g);
    let owning_vec: Vec<_> = owning.iter().copied().collect();
    let freed = freeing_all(&g, &reach, &owning_vec, &BTreeSet::new(), &BTreeSet::new());
    materialize_drops(&mut g, &freed);
    verify_graph(&g, Some(&owning), Some(&checked.sites), true)
        .expect("verify named fault graph");
}
