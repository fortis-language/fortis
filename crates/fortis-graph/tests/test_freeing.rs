use std::collections::BTreeSet;

use fortis_diagnostics::{Sink, SourceFile};
use fortis_lexer::Lexer;
use fortis_tree::BindingId;

use fortis_graph::{
    BlockId, Freed, Graph, Instr, Op, Where, freeing, reachable, views_of,
};

/// Empty view set used by tests that introduce no non-owning views.
const NONE: std::collections::BTreeSet<BindingId> =
    std::collections::BTreeSet::new();

fn graph_of(src: &str) -> Graph {
    graph_and_first_param(src).0
}

/// Returns the graph for the first function and the binding ID of its first
/// parameter (resolved via name resolution since unused parameters do not appear
/// in the graph).
fn graph_and_first_param(src: &str) -> (Graph, Option<BindingId>) {
    let file = SourceFile::new(0, "freeing", src);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = fortis_parser::parse(tokens, &mut sink);
    assert!(sink.diagnostics().is_empty(), "{:?}", sink.diagnostics());
    let checked = fortis_check::check_artifact(&program, &mut Sink::new());
    let resolution = &checked.resolution;
    let f = &program.functions[0];
    let param = f
        .params
        .first()
        .and_then(|p| resolution.declared_at(p.name_span, &p.name));
    let graph = fortis_graph::lower(f, checked.lower_meta())
        .expect("перевод этой программы есть");
    (graph, param)
}

/// Finds a binding ID by name across both stores and loads.
fn named(graph: &Graph, name: &str) -> BindingId {
    for block in &graph.blocks {
        for i in &block.instrs {
            let found = match i {
                Instr::Store {
                    binding, name: n, ..
                } if n == name => Some(*binding),
                Instr::Set {
                    op: Op::Load { binding, name: n },
                    ..
                } if n == name => Some(*binding),
                _ => None,
            };
            if let Some(id) = found {
                return id;
            }
        }
    }
    panic!("имени `{name}` в графе нет");
}

/// Computes free points for the named binding in `src`.
fn places(src: &str, name: &str) -> (Graph, Vec<Where>) {
    let graph = graph_of(src);
    let reach = reachable(&graph);
    let id = named(&graph, name);
    let empty = std::collections::BTreeSet::new();
    let out = freeing(&graph, &reach, id, &NONE, &empty)
        .into_iter()
        .map(|f| f.at)
        .collect();
    (graph, out)
}

#[test]
fn a_name_is_freed_after_its_value_is_used() {
    let (graph, out) = places(
        "main() {
             row as int = 7;
             twice(row)~;
             fortis_print(\"готово\");
         }",
        "row",
    );
    assert_eq!(out.len(), 1, "{out:?}");
    let Where::After(BlockId(no), at) = out[0] else {
        panic!("место внутри блока: {out:?}");
    };
    let i = &graph.blocks[no as usize].instrs[at];
    assert!(
        matches!(
            i,
            Instr::Set {
                op: Op::Call { callee, .. },
                ..
            } if callee == "twice"
        ),
        "{i:?}"
    );
}

#[test]
fn a_name_read_into_a_call_lives_through_the_call() {
    let (graph, out) = places(
        "main() {
             a as int = 1;
             take(a)~;
             fortis_print(\"готово\");
         }",
        "a",
    );
    assert_eq!(out.len(), 1, "{out:?}");
    let Where::After(BlockId(no), at) = out[0] else {
        panic!("место внутри блока: {out:?}");
    };
    let i = &graph.blocks[no as usize].instrs[at];
    assert!(
        matches!(
            i,
            Instr::Set {
                op: Op::Call { callee, .. },
                ..
            } if callee == "take"
        ),
        "{i:?}"
    );
}

#[test]
fn a_given_read_is_not_a_freeing_place() {
    let graph = graph_of(
        "main() {
             a as int = 1;
             a~;
         }",
    );
    let reach = reachable(&graph);
    let id = named(&graph, "a");
    let given = std::collections::BTreeSet::from([(BlockId(0), 2)]);
    let out = freeing(&graph, &reach, id, &NONE, &given);
    assert!(out.is_empty(), "{out:?}");
}

#[test]
fn a_reference_keeps_its_place_alive() {
    let (graph, out) = places(
        "main() {
             a as mut int = 1;
             v as Ref<int> = a.ref();
             f(v)~;
             fortis_print(\"готово\");
         }",
        "a",
    );
    assert_eq!(out.len(), 1, "{out:?}");
    let Where::After(BlockId(no), at) = out[0] else {
        panic!("место внутри блока: {out:?}");
    };
    let i = &graph.blocks[no as usize].instrs[at];
    assert!(
        matches!(
            i,
            Instr::Set {
                op: Op::Call { callee, .. },
                ..
            } if callee == "f"
        ),
        "{i:?}"
    );
}

#[test]
fn an_unread_parameter_is_freed_on_entry() {
    let (graph, param) = graph_and_first_param(
        "ignore(_xs as List<int>) {
             fortis_print(\"готово\");
         }",
    );
    let id = param.expect("parked разрешён");
    let reach = reachable(&graph);
    let empty = std::collections::BTreeSet::new();
    let out: Vec<Where> = freeing(&graph, &reach, id, &NONE, &empty)
        .into_iter()
        .map(|f| f.at)
        .collect();
    assert_eq!(out, vec![Where::Entry]);
}

#[test]
fn an_overwritten_value_is_freed_before_the_write() {
    let (graph, out) = places(
        "main() {
             a as mut List<int> = [1];
             fortis_print(\"{a.len()}\");
             a = [2];
             fortis_print(\"{a.len()}\");
         }",
        "a",
    );
    assert_eq!(out.len(), 2, "{out:?}");
    let block = &graph.blocks[0].instrs;
    let writes: Vec<usize> = block
        .iter()
        .enumerate()
        .filter(|(_, i)| matches!(i, Instr::Store { .. }))
        .map(|(at, _)| at)
        .collect();
    let Where::After(BlockId(0), first) = out[0] else {
        panic!("место внутри блока: {out:?}");
    };
    assert!(writes[0] < first && first < writes[1], "{out:?}");
    assert!(
        matches!(
            &block[first],
            Instr::Set {
                op: Op::MethodCall { name, .. },
                ..
            } if name == "len"
        ),
        "{:?}",
        block[first]
    );
    let Where::After(BlockId(0), second) = out[1] else {
        panic!("место внутри блока: {out:?}");
    };
    assert!(second > writes[1], "{out:?}");
}

#[test]
fn a_value_given_before_the_write_is_not_freed_again() {
    let graph = graph_of(
        "main() {
             a as mut List<int> = [1];
             b as List<int> = a;
             a = [2];
             fortis_print(\"{a.len()}\");
             fortis_print(\"{b.len()}\");
         }",
    );
    let reach = reachable(&graph);
    let a = named(&graph, "a");
    let given: std::collections::BTreeSet<(BlockId, usize)> = graph
        .blocks[0]
        .instrs
        .iter()
        .enumerate()
        .filter(|(_, i)| {
            matches!(i, Instr::Set { op: Op::Load { binding, .. }, .. }
                if *binding == a)
        })
        .map(|(at, _)| (BlockId(0), at))
        .take(1)
        .collect();
    let out = freeing(&graph, &reach, a, &NONE, &given);
    assert_eq!(out.len(), 1, "{out:?}");
}

#[test]
fn a_name_born_in_a_loop_is_freed_inside_it() {
    let (graph, out) = places(
        "main() {
             i as mut int = 0;
             while i < 3 {
                 row as int = i;
                 twice(row)~;
                 i = i + 1;
             }
             fortis_print(\"готово\");
         }",
        "row",
    );
    assert_eq!(out.len(), 1, "{out:?}");
    let Where::After(block, _) = out[0] else {
        panic!("место внутри блока: {out:?}");
    };
    assert!(
        graph.after(block).iter().any(|to| to.0 <= block.0),
        "освобождение в теле цикла, а не после него"
    );
}

#[test]
fn a_name_needed_on_one_path_only_is_freed_on_the_other_edge() {
    let (_, out) = places(
        "main() {
             bound as int = 3;
             i as mut int = 0;
             while i < bound { i = i + 1; }
             fortis_print(\"готово\");
         }",
        "bound",
    );
    assert_eq!(out.len(), 1, "{out:?}");
    assert!(
        matches!(out[0], Where::OnEdge(_, _)),
        "ожидалось ребро: {out:?}"
    );
}

#[test]
fn a_name_the_two_branches_end_differently_is_freed_in_both() {
    let (_, out) = places(
        "pick(flag as bool, left as int) as int {
             if flag { return left; }
             return 0;
         }
         main() { fortis_print(\"{pick(true, 1)}\"); }",
        "left",
    );
    assert_eq!(out.len(), 2, "{out:?}");
    assert!(out.iter().any(|w| matches!(w, Where::After(_, _))));
    assert!(out.iter().any(|w| matches!(w, Where::OnEdge(_, _))));
}

#[test]
fn a_name_never_read_is_freed_where_it_was_written() {
    let (graph, out) = places(
        "main() {
             spare as int = 1;
             fortis_print(\"готово\");
         }",
        "spare",
    );
    assert_eq!(out.len(), 1, "{out:?}");
    let Where::After(BlockId(no), at) = out[0] else {
        panic!("место внутри блока: {out:?}");
    };
    let i = &graph.blocks[no as usize].instrs[at];
    assert!(
        matches!(i, Instr::Store { name, .. } if name == "spare"),
        "{i:?}"
    );
}
#[test]
fn a_returned_name_is_not_freed_here() {
    let graph = graph_of(
        "give() as List<int> {
             xs as List<int> = [1, 2];
             return xs;
         }",
    );
    let xs = named(&graph, "xs");
    let reach = reachable(&graph);
    let empty = std::collections::BTreeSet::new();
    assert!(!freeing(&graph, &reach, xs, &NONE, &empty).is_empty());
    assert_eq!(
        fortis_graph::freeing_all(&graph, &reach, &[xs], &NONE, &empty),
        Vec::new()
    );
    assert_eq!(fortis_graph::returned_reads(&graph).len(), 1);
}

#[test]
fn a_value_overwritten_before_return_is_freed() {
    let graph = graph_of(
        "give() as List<int> {
             xs as mut List<int> = [1];
             xs = [2];
             return xs;
         }",
    );
    let xs = named(&graph, "xs");
    let reach = reachable(&graph);
    let empty = std::collections::BTreeSet::new();
    let freed =
        fortis_graph::freeing_all(&graph, &reach, &[xs], &NONE, &empty);
    assert_eq!(freed.len(), 1);
}

#[test]
fn a_name_that_stays_is_still_freed() {
    let graph = graph_of(
        "hold() {
             xs as List<int> = [1, 2];
             xs~;
         }",
    );
    let xs = named(&graph, "xs");
    let reach = reachable(&graph);
    let empty = std::collections::BTreeSet::new();
    assert!(fortis_graph::returned_reads(&graph).is_empty());
    assert!(
        !fortis_graph::freeing_all(&graph, &reach, &[xs], &NONE, &empty)
            .is_empty()
    );
}

#[test]
fn a_nested_then_placeholder_does_not_hide_owner_skip_edge() {
    let graph = graph_of(
        "main() {
             result as ~List<u8> = give();
             result.then { |data|
                 first as ~u8 = data.at(0);
                 sub as ~int = first.then { |a| data.len() + a };
             };
         }",
    );
    let reach = reachable(&graph);
    let result = named(&graph, "result");
    let data = named(&graph, "data");
    let first = named(&graph, "first");
    let mut looking = std::collections::BTreeSet::from([data]);
    for block in &graph.blocks {
        for instr in &block.instrs {
            if let Instr::Store { binding, name, .. } = instr {
                if name == "branch" && graph.is_minted(*binding) {
                    looking.insert(*binding);
                }
            }
        }
    }
    let empty = std::collections::BTreeSet::new();
    let freed = fortis_graph::freeing_all(
        &graph, &reach, &[result], &looking, &empty,
    );
    let (from, skip) = graph
        .blocks
        .iter()
        .enumerate()
        .find_map(|(no, block)| {
            let fortis_graph::End::Branch { other, .. } = block.end
            else {
                return None;
            };
            let reads_first = block.instrs.iter().any(|i| {
                matches!(
                    i,
                    Instr::Set {
                        op: Op::Load { binding, .. },
                        ..
                    } if *binding == first
                )
            });
            reads_first.then_some((BlockId(no as u32), other))
        })
        .expect("развилка first.then в графе есть");
    assert!(
        freed.contains(&fortis_graph::Freed {
            binding: result,
            at: Where::OnEdge(from, skip),
        }),
        "{freed:?}"
    );
}

#[test]
fn a_field_ref_keeps_its_owner_alive_through_the_call() {
    for (setup, base, names) in [
        ("", "s", &["ra"][..]),
        ("r as MutRef<S> = s.mut_ref();", "r", &["r", "ra"]),
    ] {
        let source = format!(
            "main(s as S) {{
                 {setup}
                 ra as MutRef<List<int>> = {base}::a.mut_ref();
                 use_ref(ra);
             }}"
        );
        let file = SourceFile::new(0, "freeing", &source);
        let mut sink = Sink::new();
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        let program = fortis_parser::parse(tokens, &mut sink);
        assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
        let checked = fortis_check::check_artifact(&program, &mut Sink::new());
        let resolution = &checked.resolution;
        let graph = fortis_graph::lower(&program.functions[0], checked.lower_meta())
            .unwrap();
        let binding = |name| {
            resolution.bindings.iter()
                .find(|b| b.name == name).unwrap().id
        };
        let owner = binding("s");
        let looking = BTreeSet::new();
        let given = BTreeSet::new();
        assert_eq!(
            views_of(&graph, owner, &looking, &given),
            names.iter().map(|name| binding(*name)).collect(),
        );
        let out = freeing(
            &graph, &reachable(&graph), owner, &looking, &given,
        );
        let instrs = &graph.blocks[0].instrs;
        assert!(matches!(
            instrs.last(),
            Some(Instr::Set { op: Op::Call { callee, .. }, .. })
                if callee == "use_ref"
        ));
        assert_eq!(out, [Freed {
            binding: owner,
            at: Where::After(BlockId(0), instrs.len() - 1),
        }]);
    }
}
