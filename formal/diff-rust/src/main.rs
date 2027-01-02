use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::ffi::{OsStr, OsString};
use std::fmt::Write as _;
use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Instant;

use fortis_check::{
    CONTRACT_WORDS, ContractSpec, Decimal, EffectMask, EffectParamId, EffectScope, EffectSet,
    EffectSubst, Layout, OBSERVABLE, Size, Ty, WRITE, effect_scope, grown, tag_bytes,
};
use fortis_diagnostics::{Code, Diagnostic, Severity, Sink, SourceFile, Span, codes};
use fortis_graph::{
    Block, BlockId, End, Freed, Graph, Instr, MapKind, Op, Reach, Reg, RegionId, Where, ends_on_edge,
    freeing, last_needed, leaves, placeholders, reachable, returned_reads,
};
use fortis_lexer::Lexer;
use fortis_trap::{Cause, Channel, Reason};
use fortis_tree::{BindingId, ExprKind, Function, Param, Program, Stmt, TypeKind};

use fortis_graph::owning;

#[cfg(test)]
use fortis_graph::lower;

type Failure = Box<dyn Error + Send + Sync>;
type LeanCommand<'a> = (&'a Path, &'a [OsString]);

fn list(s: &str, separator: char) -> impl Iterator<Item = &str> {
    s.split(separator).filter(move |_| s != "-")
}

fn csv(items: impl IntoIterator<Item = impl ToString>) -> String {
    let items: Vec<_> = items.into_iter().map(|item| item.to_string()).collect();
    if items.is_empty() { "-".into() } else { items.join(",") }
}

fn flag(s: &str) -> bool {
    match s {
        "0" => false,
        "1" => true,
        _ => panic!("invalid flag: {s}"),
    }
}

fn param(index: u32) -> EffectParamId {
    EffectParamId { file: 0, start: 0, index }
}

fn parse_param(token: &str) -> EffectParamId {
    let parts: Vec<_> = token.split('.').collect();
    match parts.as_slice() {
        [index] => param(index.parse().unwrap()),
        [file, start, index] => EffectParamId {
            file: file.parse().unwrap(),
            start: start.parse().unwrap(),
            index: index.parse().unwrap(),
        },
        _ => panic!("invalid parameter identity: {token}"),
    }
}

fn show_param(id: &EffectParamId) -> String {
    if id.file == 0 && id.start == 0 {
        id.index.to_string()
    } else {
        format!("{}.{}.{}", id.file, id.start, id.index)
    }
}

fn spec(has_list: &str, items: &str, scope: &EffectScope) -> ContractSpec {
    let effects: Vec<_> = list(items, ',')
        .map(|word| (word.to_owned(), Span::new(0, 0, 0)))
        .collect();
    ContractSpec::from_effects(flag(has_list).then_some(effects.as_slice()), scope)
}

fn mask_bits(scope: &EffectScope) -> [EffectMask; 21] {
    std::array::from_fn(|index| {
        if let Some(effect) = OBSERVABLE.get(index) {
            spec("1", effect, scope).trace.unwrap().mask
        } else {
            spec("1", "-", scope).boundary().mask
        }
    })
}

fn encode_mask(mask: EffectMask, bits: &[EffectMask]) -> u32 {
    bits.iter().enumerate().map(|(i, bit)| u32::from(mask.contains(*bit)) << i).sum()
}

fn boundary(spec: &ContractSpec, bits: &[EffectMask]) -> String {
    let set = spec.boundary();
    format!(
        "{} {} {}",
        encode_mask(set.mask, bits),
        csv(set.vars.iter().map(show_param)),
        u8::from(set.settled),
    )
}

fn contract_reply(query: &str, scope: &EffectScope, bits: &[EffectMask]) -> String {
    let scoped_spec = |has, words: &str| {
        if let Some((words, entries)) = words.split_once('|') {
            let scope: Vec<_> = list(entries, ',').map(|entry| {
                let (name, id) = entry.split_once('=').unwrap();
                (name.to_owned(), parse_param(id))
            }).collect();
            spec(has, words, &scope)
        } else {
            spec(has, words, scope)
        }
    };
    let fields: Vec<_> = query.split_ascii_whitespace().collect();
    match fields.as_slice() {
        ["C", "BOUND", has, items] => boundary(&scoped_spec(has, items), bits),
        ["C", "PERMITS", has, items, effect] => {
            u8::from(scoped_spec(has, items).permits(effect)).to_string()
        }
        ["C", "ACCEPTS", h1, items1, h2, items2] => {
            u8::from(scoped_spec(h1, items1).accepts(&scoped_spec(h2, items2))).to_string()
        }
        ["C", "COMMON", h1, items1, h2, items2] => {
            let common = scoped_spec(h1, items1).common(&scoped_spec(h2, items2));
            format!(
                "{} {} {}",
                csv(common.words()),
                u8::from(common.trace.is_some()),
                boundary(&common, bits),
            )
        }
        ["C", "SUBST", has, items, pairs] => {
            let subst: EffectSubst = list(pairs, ';')
                .map(|pair| {
                    let fields: Vec<_> = pair.split(':').collect();
                    let [index, mask, vars, settled] = fields.as_slice() else {
                        panic!("invalid substitution: {pair}");
                    };
                    let mask: u32 = mask.parse().unwrap();
                    assert!(mask < (1 << bits.len()));
                    let mask = bits.iter().enumerate()
                        .filter(|(i, _)| mask & (1 << i) != 0)
                        .fold(EffectMask::EMPTY, |mask, (_, bit)| mask.union(*bit));
                    let vars = list(vars, ',').map(parse_param).collect();
                    let set = EffectSet { mask, vars, settled: flag(settled), guarantees: 0 };
                    (parse_param(index), set)
                })
                .collect();
            boundary(&scoped_spec(has, items).substituted(&subst), bits)
        }
        _ => panic!("invalid contract query: {query}"),
    }
}

fn parse_graph(body: &str) -> (Graph, BTreeSet<BindingId>) {
    let mut fields = body.split(" | ");
    let header: Vec<_> = fields.next().unwrap().split_ascii_whitespace().collect();
    let [count, regions] = header.as_slice() else {
        panic!("invalid graph header: {body}");
    };
    let count: u32 = count.parse().unwrap();
    assert!(count > 0);
    let regions: Vec<_> = regions.split(',').enumerate().map(|(i, parent)| {
        if i == 0 {
            assert_eq!(parent, "-");
            None
        } else {
            let parent: u32 = parent.parse().unwrap();
            assert!((parent as usize) < i);
            Some(RegionId(parent))
        }
    }).collect();

    let mut bindings = BTreeSet::new();
    let mut next_reg = 1;
    let blocks: Vec<_> = fields.map(|block| {
        let parts: Vec<_> = block.split(':').collect();
        let [region, succs, instrs] = parts.as_slice() else {
            panic!("invalid block: {block}");
        };
        let region = RegionId(region.parse().unwrap());
        assert!((region.0 as usize) < regions.len());
        let succs: Vec<_> = list(succs, ',').map(|succ| {
            let succ: u32 = succ.parse().unwrap();
            assert!(succ < count);
            BlockId(succ)
        }).collect();
        let end = match succs.as_slice() {
            [] => End::Stop,
            [to] => End::Goto(*to),
            [then, other] => End::Branch { cond: Reg(0), then: *then, other: *other },
            _ => panic!("too many successors: {block}"),
        };
        let instrs = list(instrs, ',').map(|token| {
            let span = Span::new(0, 0, 0);
            let op = if token == "O" {
                Op::Const("0".into())
            } else {
                let (kind, id) = token.split_at(1);
                let binding = BindingId(id.parse().unwrap());
                let name = format!("b{}", binding.0);
                bindings.insert(binding);
                match kind {
                    "S" => return Instr::Store { binding, name, value: Reg(0), span },
                    "L" => Op::Load { binding, name },
                    _ => panic!("invalid instruction: {token}"),
                }
            };
            let dest = Reg(next_reg);
            next_reg += 1;
            Instr::Set { dest, op, span }
        }).collect();
        Block { region, end, instrs }
    }).collect();
    assert_eq!(blocks.len(), count as usize);
    let graph = Graph {
        kind: "function",
        name: "diff".into(),
        blocks,
        regions,
        stepped: Vec::new(),
        minted_from: u32::MAX,
        condition_calls: Default::default(),
        params: Vec::new(),
        result: None,
        reg_types: Vec::new(),
        binding_types: Default::default(),
        site_ids: Default::default(),
    };
    (graph, bindings)
}

fn graph_reply(query: &str) -> String {
    let (graph, bindings) = parse_graph(query.strip_prefix("G RUN ").unwrap());
    let reach = reachable(&graph);
    show_graph(&graph, &reach, &bindings)
}

fn show_graph(graph: &Graph, reach: &Reach, bindings: &BTreeSet<BindingId>) -> String {
    let live = |sets: &[BTreeSet<BindingId>]| {
        sets.iter().map(|set| csv(set.iter().map(|id| id.0))).collect::<Vec<_>>().join(";")
    };
    let mut last = Vec::new();
    for &id in bindings {
        let mut points = last_needed(graph, reach, &BTreeSet::from([id]));
        points.sort_unstable();
        last.extend(points.into_iter().map(|(block, index)| format!("{}@{}:{index}", id.0, block.0)));
    }
    let mut edges = Vec::new();
    for from in 0..graph.blocks.len() as u32 {
        let mut ends = ends_on_edge(graph, reach, BlockId(from));
        ends.sort_unstable_by_key(|(to, _)| *to);
        edges.extend(ends.into_iter().map(|(to, ids)| {
            format!("{from}->{}:{}", to.0, csv(ids.iter().map(|id| id.0)))
        }));
    }
    let escapes = leaves(graph, reach).into_iter().map(|l| {
        format!("{}:{}->{}", l.binding.0, l.from.0, l.to.0)
    });
    format!(
        "IN {} | OUT {} | LAST {} | EDGE {} | LEAVES {}",
        live(&reach.into), live(&reach.out), csv(last), csv(edges), csv(escapes),
    )
}

fn freeing_reply(query: &str) -> String {
    let (header, body) = query.split_once(" | ").unwrap();
    let fields: Vec<_> = header.split_ascii_whitespace().collect();
    let ["F", "RUN", owner, given] = fields.as_slice() else {
        panic!("invalid freeing header: {query}");
    };
    let owner = BindingId(owner.parse().unwrap());
    let given = list(given, ',').map(|point| {
        let (block, index) = point.split_once(':').unwrap();
        (BlockId(block.parse().unwrap()), index.parse().unwrap())
    }).collect();
    let (graph, _) = parse_graph(body);
    let reach = reachable(&graph);
    show_freeing(freeing(&graph, &reach, owner, &BTreeSet::new(), &given), owner)
}

fn show_freeing(points: Vec<Freed>, owner: BindingId) -> String {
    csv(points.into_iter().map(|point| {
        assert_eq!(point.binding, owner);
        match point.at {
            Where::Entry => "E".into(),
            Where::After(block, index) => format!("A{}:{index}", block.0),
            Where::OnEdge(from, to) => format!("O{}->{}", from.0, to.0),
        }
    }))
}

fn parse_decimal(units: &str, scale: &str) -> Decimal {
    let units: i128 = units.parse().unwrap();
    let scale: u32 = scale.parse().unwrap();
    if scale == 0 {
        return Decimal::from_int(units);
    }
    let sign = if units < 0 { "-" } else { "" };
    let digits = units.unsigned_abs().to_string();
    let width = scale as usize + 1;
    let digits = format!("{digits:0>width$}");
    let (whole, fraction) = digits.split_at(digits.len() - scale as usize);
    let decimal = Decimal::parse(&format!("{sign}{whole}.{fraction}")).unwrap();
    assert_eq!(decimal.parts(), (units, scale));
    decimal
}

fn decimal_reply(query: &str) -> String {
    let fields: Vec<_> = query.split_ascii_whitespace().collect();
    match fields.as_slice() {
        ["D", "OP", op, u1, s1, u2, s2] => {
            let (a, b) = (parse_decimal(u1, s1), parse_decimal(u2, s2));
            let result = match *op {
                "add" => a.add(b),
                "sub" => a.sub(b),
                "mul" => a.mul(b),
                "rem" => a.rem(b),
                "div" => a.div(b),
                _ => panic!("invalid decimal operation: {op}"),
            };
            result.map_or_else(|| "NONE".into(), |value| {
                let (units, scale) = value.parts();
                format!("SOME {units} {scale}")
            })
        }
        ["D", "EQ", u1, s1, u2, s2] => {
            let (a, b) = (parse_decimal(u1, s1), parse_decimal(u2, s2));
            if a == b { "1" } else { "0" }.into()
        }
        ["D", "CMP", u1, s1, u2, s2] => {
            let (a, b) = (parse_decimal(u1, s1), parse_decimal(u2, s2));
            match a.partial_cmp(&b) {
                Some(Ordering::Less) => "LT",
                Some(Ordering::Equal) => "EQ",
                Some(Ordering::Greater) => "GT",
                None => panic!("decimal comparison is total"),
            }.into()
        }
        ["D", "KEYEQ", u1, s1, u2, s2] => {
            let (a, b) = (parse_decimal(u1, s1), parse_decimal(u2, s2));
            if a.key_eq(b) { "1" } else { "0" }.into()
        }
        ["D", "KEYCMP", u1, s1, u2, s2] => {
            let (a, b) = (parse_decimal(u1, s1), parse_decimal(u2, s2));
            match a.key_cmp(b) {
                Ordering::Less => "LT",
                Ordering::Equal => "EQ",
                Ordering::Greater => "GT",
            }.into()
        }
        ["D", "CANON", u, s] => {
            let (units, scale) = parse_decimal(u, s).canon().parts();
            format!("{units} {scale}")
        }
        ["D", bits @ ("F64" | "F32"), u, s] => {
            let width = if *bits == "F64" { 64 } else { 32 };
            let (units, scale) = parse_decimal(u, s).parts();
            let value = fortis_runtime::fortis_decimal_to_f64(
                units as u64,
                (units >> 64) as i64,
                scale,
                width,
            );
            if width == 64 {
                value.to_bits().to_string()
            } else {
                (value as f32).to_bits().to_string()
            }
        }
        ["D", "I128_F64", v] => {
            let n: i128 = v.parse().unwrap();
            (n as f64).to_bits().to_string()
        }
        ["D", "I128_F32", v] => {
            let n: i128 = v.parse().unwrap();
            (n as f32).to_bits().to_string()
        }
        _ => panic!("invalid decimal query: {query}"),
    }
}

fn trap_reply(query: &str) -> String {
    let fields: Vec<_> = query.split_ascii_whitespace().collect();
    let result = match fields.as_slice() {
        ["T", "FROM_CODE", code] => Reason::from_code(code.parse().unwrap()).map(|reason| {
            let channel = match reason.channel() {
                Channel::Cause => "Cause",
                Channel::Trap => "Trap",
                Channel::Both => "Both",
            };
            format!("SOME {} {} {channel}", reason.id(), reason.name())
        }),
        ["T", "CAUSE", code, site, sites] => {
            let code = code.parse().unwrap();
            let site = site.parse().unwrap();
            Reason::from_code(code).and_then(|reason| Cause::new(reason, site)).map(|cause| {
                let cause = list(sites, ',').fold(cause, |cause, site| {
                    cause.received_at(site.parse().unwrap())
                });
                let received = cause.received().map_or_else(|| "-".into(), |site| site.to_string());
                format!("SOME {} {} {received} {}", cause.code(), cause.site(), cause.reason().unwrap().id())
            })
        }
        _ => panic!("invalid trap query: {query}"),
    };
    result.unwrap_or_else(|| "NONE".into())
}

fn contract_cases() -> Vec<String> {
    let words: Vec<_> = CONTRACT_WORDS.iter().map(|&(word, _)| word)
        .chain(["no_capture"]).collect();
    let mut sample = vec!["0 -".into(), "1 -".into()];
    sample.extend(words.iter().copied().chain(["E0", "E1"]).chain(OBSERVABLE)
        .map(|word| format!("1 {word}")));
    sample.extend(["E0,E1", "pure,io", "ffi,no_alloc,E0", "parallel,thread_safe",
        "io,no_capture", "no_alloc,no_capture"]
        .map(|items| format!("1 {items}")));

    let mut cases = Vec::new();
    for a in &sample {
        cases.push(format!("C BOUND {a}"));
        for fact in OBSERVABLE.into_iter().chain([WRITE]) {
            cases.push(format!("C PERMITS {a} {fact}"));
        }
        for b in &sample {
            cases.push(format!("C ACCEPTS {a} {b}"));
            cases.push(format!("C COMMON {a} {b}"));
        }
    }
    for (i, a) in words.iter().enumerate() {
        for b in &words[i + 1..] {
            cases.push(format!("C BOUND 1 {a},{b}"));
        }
    }
    for effect in OBSERVABLE {
        for item in ["no_alloc", "stateless", "thread_safe", "pure", "E0", "E1"] {
            cases.push(format!("C BOUND 1 {effect},{item}"));
        }
    }
    let bit = |name| 1u32 << OBSERVABLE.iter().position(|&word| word == name).unwrap();
    let alloc = bit("alloc");
    let io = bit("io");
    let ffi_no_alloc = bit("ffi") | io | bit("fs") | bit("net") | bit("panic");
    let write = 1u32 << OBSERVABLE.len();
    cases.extend([
        "C SUBST 0 - -".into(),
        "C SUBST 1 - -".into(),
        "C SUBST 1 E0,E1 -".into(),
        "C SUBST 1 E0,E1 1:0:-:1".into(),
        "C SUBST 1 io,E0 0:0:-:1".into(),
        "C SUBST 1 ffi,no_alloc,E0 0:0:-:1".into(),
        format!("C SUBST 1 E0 0:{alloc}:1:1"),
        format!("C SUBST 1 E0 0:{alloc}:1:1;1:{io}:-:1"),
        format!("C SUBST 1 E0 0:{io}:-:0"),
        format!("C SUBST 1 E0 0:{io}:-:1"),
        format!("C SUBST 1 E0 0:{write}:-:1"),
        format!("C SUBST 1 E0 0:{}:-:0", ffi_no_alloc | write),
        format!("C SUBST 1 E0,E1 0:{alloc}:1:1;1:{io}:-:0"),
        "C BOUND 1 E,F,G|E=2.5.0,F=2.5.1,G=2.5.2".into(),
        "C BOUND 1 E0|-".into(),
        "C PERMITS 1 E|E=2.5.0 write".into(),
        "C ACCEPTS 1 E|E=2.5.0 1 F|F=2.5.0".into(),
        "C ACCEPTS 1 E|E=2.5.0 1 E|E=2.6.0".into(),
        "C SUBST 1 E|E=2.5.2 2.5.2:0:3.5.2,2.5.3:1".into(),
    ]);
    cases
}

fn graph_cases() -> Vec<String> {
    let mut cases = Vec::new();
    let mut add = |regions, blocks: &[&str]| {
        cases.push(format!("G RUN {} {regions} | {}", blocks.len(), blocks.join(" | ")));
    };
    add("-", &["0:-:-"]);

    for instrs in ["-", "L0", "S0,L0", "L0,S0", "S1,L0,L1", "L1,S2", "O,L2", "S0,S1"] {
        add("-", &["0:1:O,S0,S1", &format!("0:2:{instrs}"), "0:-:L0,L1"]);
    }

    for left in ["L0", "S0", "S0,L0", "L1,S0"] {
        for right in ["L1", "S1,L0"] {
            add("-,0,0", &[
                "0:2,1:O,S0,S1", &format!("1:3:{left}"), &format!("2:3:{right}"), "0:-:L0",
            ]);
        }
    }

    for body in ["-", "S0", "L1", "S0,L0", "S1,L1", "L0,S2"] {
        add("-,0", &[
            "0:1:O,S0,S1", "0:2,3:L0", &format!("1:1:{body}"), "0:-:L1",
        ]);
    }
    for body in ["L0", "S0,L1", "L2,S1", "S2,L2"] {
        add("-,0,1", &[
            "0:1:O,S0,S1,S2", "0:2,5:L0", "1:3,4:L1", &format!("2:2:{body}"),
            "1:1:L2", "0:-:L1",
        ]);
    }

    for dead in ["L1", "S0,L1", "S2,L2", "L10,L2"] {
        add("-,0", &["0:1:O,S0", "0:-:L0", &format!("1:1:{dead}")]);
    }

    add("-,0,1,2,3", &["0:1:O", "4:2:S0", "3:3:L0", "2:4:L0", "1:5:L0", "0:-:L0"]);
    add("-,0,1,2,3", &["0:1:O", "4:2:S0,S0,S1", "3:3:L0", "2:-:L1,L0"]);
    add("-,0,0,0", &["0:1:O", "1:2,3:S0", "2:-:L0", "3:-:L0"]);
    add("-,0,0,0", &["0:1:O", "1:3,2:S0", "3:-:L0", "2:-:L0"]);
    add("-,0,0,1,2", &["0:1:O", "3:2:S10,S2", "4:3:L2,L10", "2:-:L10"]);
    add("-,0,0,1", &["0:1:O", "3:2:S0", "2:3:L0,S1", "1:-:L0,L1"]);
    cases
}

fn freeing_cases(graphs: &[String]) -> Vec<String> {
    let focused = [
        "1 - | 0:-:L0,S0",
        "1 - | 0:-:S0,S0",
        "1 - | 0:-:S0,L0,S0",
        "1 - | 0:-:S0,L0,S0,L0",
        "1 - | 0:-:L0,O,S1,S0,L0",
        "3 - | 0:1:S0 | 0:1,2:L0 | 0:-:-",
        "2 - | 0:1,1:S0 | 0:-:L0",
    ];
    let mut cases = Vec::new();
    for body in graphs.iter().map(|query| query.strip_prefix("G RUN ").unwrap()).chain(focused) {
        let (graph, mut owners) = parse_graph(body);
        owners.insert(BindingId(99));
        let mut given = BTreeSet::from(["-".to_owned()]);
        let mut loads = Vec::new();
        for (block, blk) in graph.blocks.iter().enumerate() {
            for (index, instr) in blk.instrs.iter().enumerate() {
                let point = format!("{block}:{index}");
                match instr {
                    Instr::Set { op: Op::Load { .. }, .. } => {
                        given.insert(point.clone());
                        loads.push(point);
                    }
                    Instr::Store { .. } => { given.insert(point); }
                    _ => {}
                }
            }
        }
        given.insert(csv(loads));
        for owner in owners {
            for points in &given {
                cases.push(format!("F RUN {} {points} | {body}", owner.0));
            }
        }
    }
    cases
}

fn decimal_cases() -> Vec<String> {
    let mut cases = Vec::new();
    let mut add_pair = |(u1, s1), (u2, s2)| {
        let operands = format!("{u1} {s1} {u2} {s2}");
        for op in ["add", "sub", "mul", "rem", "div"] {
            cases.push(format!("D OP {op} {operands}"));
        }
        cases.push(format!("D EQ {operands}"));
        cases.push(format!("D CMP {operands}"));
        cases.push(format!("D KEYEQ {operands}"));
        cases.push(format!("D KEYCMP {operands}"));
        cases.push(format!("D CANON {u1} {s1}"));
        cases.push(format!("D CANON {u2} {s2}"));
    };

    for scale in 0..=28 {
        add_pair((17, scale), (-3, 28 - scale));
        add_pair((-9, 0), (2, scale));
    }
    for (a, b) in [
        ((0, 0), (0, 28)),
        ((0, 2), (1999, 2)),
        ((1999, 2), (0, 0)),
        ((1, 0), (-1, 0)),
        ((10, 2), (20, 2)),
        ((10, 2), (1, 1)),
        ((1999, 2), (20, 2)),
        ((1000, 2), (300, 2)),
        ((5, 1), (-5, 1)),
        ((15, 1), (-15, 1)),
        ((5, 0), (2, 0)),
        ((-5, 0), (2, 0)),
        ((3, 0), (2, 0)),
        ((-3, 0), (2, 0)),
        ((3, 0), (-2, 0)),
        ((-3, 0), (-2, 0)),
        ((1, 20), (2, 20)),
        ((i128::MAX, 0), (1, 0)),
        ((i128::MAX, 0), (-1, 0)),
        ((i128::MIN, 0), (1, 0)),
        ((i128::MIN, 0), (-1, 0)),
        ((i128::MIN + 1, 0), (-1, 0)),
        ((1, 0), (i128::MIN, 0)),
        ((1, 28), (i128::MIN, 28)),
        ((i128::MIN, 28), (i128::MIN + 1, 28)),
        ((i128::MAX, 0), (1, 28)),
        ((1, 28), (i128::MIN, 0)),
        // The aligned dividend does not fit, the quotient does.
        ((1986301369863010000, 20), (3, 0)),
        ((-1986301369863010000, 20), (3, 0)),
        ((33333333333333333333, 28), (3, 0)),
        ((i128::MAX, 28), (7, 0)),
        ((i128::MIN, 28), (1, 0)),
        ((i128::MIN, 28), (-1, 0)),
        ((i128::MAX, 28), (i128::MAX, 0)),
        ((i128::MAX, 28), (i128::MAX, 28)),
        ((i128::MAX, 0), (i128::MAX, 28)),
        ((i128::MIN, 28), (i128::MAX, 0)),
        ((10i128.pow(37), 9), (3, 28)),
    ] {
        add_pair(a, b);
    }

    let twice_factor = 2 * 10i128.pow(28);
    for units in [1, -1, 3, -3, 5, -5] {
        for divisor in [twice_factor - 1, twice_factor, twice_factor + 1, -twice_factor] {
            add_pair((units, 20), (divisor, 20));
        }
    }
    for (units, scale) in [
        (0i128, 0u32), (1, 0), (-1, 0), (1, 28), (-1, 28),
        (3908098321120974922, 6), (-3908098321120974922, 6),
        (i128::MAX, 0), (i128::MIN, 0), (i128::MAX, 28), (i128::MIN, 28),
        (9007199254740993, 0), (166153499473114502559719956244594689, 0),
        (123456789012345678901234567890, 28),
        (167772170000000000001, 13), (167772189999999999999, 13),
    ] {
        cases.push(format!("D F64 {units} {scale}"));
        cases.push(format!("D F32 {units} {scale}"));
    }
    for n in [
        0i128, 1, -1, 9007199254740991, 9007199254740992, 9007199254740993,
        9007199791611905, 166153499473114502559719956244594689,
        i128::MAX, i128::MIN,
    ] {
        cases.push(format!("D I128_F64 {n}"));
        cases.push(format!("D I128_F32 {n}"));
    }
    let mut state: u128 = 0x9E3779B97F4A7C15F39CC0605CEDC835;
    for _ in 0..32 {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let n = state as i128;
        cases.push(format!("D I128_F64 {n}"));
        cases.push(format!("D I128_F32 {n}"));
        let mag = (state >> 64) as u64;
        cases.push(format!("D F64 {mag} 0"));
        cases.push(format!("D F64 -{mag} 28"));
        cases.push(format!("D F32 {mag} 0"));
        cases.push(format!("D F32 -{mag} 28"));
    }
    cases
}

fn trap_cases() -> Vec<String> {
    let mut cases: Vec<_> = (1000..=1025).chain([0, u16::MAX])
        .map(|code| format!("T FROM_CODE {code}"))
        .collect();
    for reason in Reason::ALL {
        let code = reason.code();
        for site in [0, 1, 65534, 65535, 65536, 16_777_214, 16_777_215] {
            for received in [
                "-", "0", "7", "65534", "65535", "16777214", "16777215",
                "16777214,7,99", "16777215,12,34", "0,0",
            ] {
                cases.push(format!("T CAUSE {code} {site} {received}"));
            }
        }
    }
    for code in [0, 1013, 1025, u16::MAX] {
        cases.push(format!("T CAUSE {code} 0 -"));
    }
    cases
}

fn fortis_type_for_size(token: &str) -> &'static str {
    match token {
        "1" => "bool",
        "2" => "i16",
        "4" => "i32",
        "8" => "int",
        "16" => "i128",
        "20" => "decimal",
        "D" => "string",
        _ => panic!("unsupported layout size token: {token}"),
    }
}

fn show_size(size: Size) -> String {
    match size {
        Size::Fixed(n) => n.to_string(),
        Size::Dynamic => "D".into(),
        Size::Unknown => "U".into(),
    }
}

fn show_rec_size(size: Size) -> String {
    match size {
        Size::Fixed(bytes) => format!("fixed {bytes}"),
        Size::Dynamic => "dynamic".into(),
        Size::Unknown => "unknown".into(),
    }
}

fn layout_desc(
    program: &Program, layout: &Layout, ty: &Ty, active: &mut Vec<Ty>,
) -> String {
    if active.iter().any(|previous| grown(previous, ty)) {
        return "X".into();
    }
    active.push(ty.clone());
    let mut fields = |fields: Vec<(String, Ty)>| {
        let mut wire = fields.len().to_string();
        for (_, field) in fields {
            wire.push(' ');
            wire.push_str(&layout_desc(program, layout, &field, active));
        }
        wire
    };
    let wire = match ty {
        Ty::Unit => "U".into(),
        Ty::Bool => "B".into(),
        Ty::Char => "C".into(),
        Ty::Int(width)
            if matches!(width.bits, 8 | 16 | 32 | 64) || width.bits == 128 && width.signed =>
        {
            format!("I {}", width.bits / 8)
        }
        Ty::Float(bits) if matches!(bits, 32 | 64) => format!("F {}", bits / 8),
        Ty::Decimal => "D".into(),
        Ty::Resource => "R".into(),
        Ty::Cause => "K".into(),
        Ty::Str | Ty::Text | Ty::Span(_) | Ty::MutSpan(_) => "Y".into(),
        Ty::List(_) | Ty::Map(_, _, _) | Ty::Cell(_) | Ty::Addr(_) | Ty::Ref(_) | Ty::MutRef(_)
        | Ty::Ptr(_) | Ty::MutPtr(_) => "H".into(),
        Ty::Fn(_) => "S 2 H H".into(),
        Ty::Optional(inner, faults) if faults.is_unnamed_only() => {
            format!("O {}", layout_desc(program, layout, inner, active))
        }
        Ty::Optional(inner, faults) => {
            let atoms: Vec<&Ty> = faults.types().collect();
            if atoms.len() >= 256 {
                "X".into()
            } else {
                let mut wire = format!("E {}", atoms.len() + 1);
                wire.push_str(" 1 ");
                wire.push_str(&layout_desc(program, layout, inner, active));
                for atom in atoms {
                    wire.push_str(" 2 K ");
                    wire.push_str(&layout_desc(program, layout, atom, active));
                }
                wire
            }
        }
        Ty::Data(name, args) => match program.types.iter().find(|decl| &decl.name == name) {
            Some(decl) if args.len() == decl.generics.len() => match decl.kind {
                TypeKind::Entity | TypeKind::Cell => "H".into(),
                _ => layout.field_types(ty).map_or_else(|| "X".into(), |fs| format!("S {}", fields(fs))),
            },
            _ => "X".into(),
        },
        Ty::Enum(name) => match program.enums.iter().find(|decl| &decl.name == name) {
            Some(decl) => {
                let mut wire = format!("E {}", decl.variants.len());
                for variant in &decl.variants {
                    let Some(fs) = layout.variant_types(name, &variant.name) else {
                        active.pop();
                        return "X".into();
                    };
                    wire.push(' ');
                    wire.push_str(&fields(fs));
                }
                wire
            }
            None => "X".into(),
        },
        _ => "X".into(),
    };
    active.pop();
    wire
}

fn layout_rec_cases_for_ty(program: &Program, layout: &Layout, ty: &Ty) -> Vec<(String, String)> {
    let desc = layout_desc(program, layout, ty, &mut Vec::new());
    let size = show_rec_size(layout.size_of(ty));
    let mut cases = vec![(format!("LR MEAS {desc}"), size)];
    if let Some(fields) = layout.field_types(ty) {
        let mut wire = format!("LR OFFSETS {}", fields.len());
        for (_, field) in &fields {
            wire.push(' ');
            wire.push_str(&layout_desc(program, layout, field, &mut Vec::new()));
        }
        let offsets = layout.offsets(ty).filter(|places| places.len() == fields.len());
        let offsets = offsets.map_or_else(|| "none".into(), |places| {
            let mut reply = "some".to_owned();
            for place in places {
                write!(reply, " {}", place.at).unwrap();
            }
            reply
        });
        cases.push((wire, offsets));
    }
    cases
}

fn layout_reply(query: &str) -> String {
    let fields: Vec<_> = query.split_ascii_whitespace().collect();
    match fields.as_slice() {
        ["L", "TAG", variants] => {
            let v: usize = variants.parse().unwrap();
            tag_bytes(v).to_string()
        }
        ["L", "OPT", token] => {
            let ty_name = fortis_type_for_size(token);
            let src = "main() {}";
            let file = SourceFile::new(0, "layout", src);
            let mut sink = Sink::new();
            let tokens = Lexer::new(&file, &mut sink).tokenize();
            let program = fortis_parser::parse(tokens, &mut sink);
            assert!(sink.diagnostics().is_empty());
            let layout = Layout::new(&program);
            let inner = layout.resolve(ty_name).unwrap();
            show_size(layout.size_of(&Ty::optional(inner)))
        }
        ["L", "OFFSETS", sizes] => {
            let field_tokens: Vec<_> = list(sizes, ',').collect();
            let mut body = String::new();
            for (i, token) in field_tokens.iter().enumerate() {
                body.push_str(&format!("    f{i} as {};\n", fortis_type_for_size(token)));
            }
            let src = format!("entity S {{\n{body}}}\nmain() {{}}");
            let file = SourceFile::new(0, "layout", &src);
            let mut sink = Sink::new();
            let tokens = Lexer::new(&file, &mut sink).tokenize();
            let program = fortis_parser::parse(tokens, &mut sink);
            assert!(sink.diagnostics().is_empty(), "{:?}", sink.diagnostics());
            let layout = Layout::new(&program);
            let ty = layout.resolve("S").unwrap();
            let places = layout.offsets(&ty).unwrap();
            let mut rendered = Vec::with_capacity(field_tokens.len());
            for i in 0..field_tokens.len() {
                if let Some(p) = places.get(i) {
                    rendered.push(p.at.to_string());
                } else {
                    rendered.push("-".into());
                }
            }
            csv(rendered)
        }
        _ => panic!("invalid layout query: {query}"),
    }
}

fn layout_cases() -> Vec<String> {
    let mut cases = Vec::new();
    for v in [0usize, 1, 2, 3, 128, 255, 256, 257, 1000, 65_535, 65_536, 65_537, 100_000] {
        cases.push(format!("L TAG {v}"));
    }
    for token in ["1", "2", "4", "8", "16", "20", "D"] {
        cases.push(format!("L OPT {token}"));
    }
    for fields in [
        "-",
        "1",
        "8",
        "D",
        "8,1,8",
        "1,2,4,8,16,20",
        "8,D,8",
        "D,1,8",
        "1,2,D,4,8",
        "20,20,16,1",
    ] {
        cases.push(format!("L OFFSETS {fields}"));
    }
    cases
}

fn with_lean<T>(
    (exe, extra_args): LeanCommand<'_>,
    run: impl FnOnce(&mut dyn FnMut(&str) -> Result<String, Failure>) -> Result<T, Failure>,
) -> Result<T, Failure> {
    let mut child = Command::new(exe)
        .args(extra_args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .map_err(|err| format!("cannot start {}: {err}", exe.display()))?;
    let result = (|| {
        let mut input = child.stdin.take().unwrap();
        let mut output = BufReader::new(child.stdout.take().unwrap());
        let result = run(&mut |query| {
            writeln!(input, "{query}")?;
            input.flush()?;
            let mut actual = String::new();
            if output.read_line(&mut actual)? == 0 {
                return Err("Lean closed stdout before answering".into());
            }
            Ok(actual)
        })?;
        drop(input);
        if !output.fill_buf()?.is_empty() {
            return Err("unexpected stdout after the last response".into());
        }
        let status = child.wait()?;
        if !status.success() {
            return Err(format!("{} exited with {status}", exe.display()).into());
        }
        Ok(result)
    })();
    if result.is_err() {
        let _ = child.kill();
        let _ = child.wait();
    }
    result
}

#[derive(Default)]
struct FrontEndCases {
    cases: Vec<(String, String, String)>,
}

impl FrontEndCases {
    fn api(&mut self, query: String, actual: bool) {
        self.cases.push((query, u8::from(actual).to_string(), String::new()));
    }

    fn snippet(
        &mut self,
        query: String,
        src: &str,
        allowed: &[Code],
        observe: impl FnOnce(&Program, &[&Diagnostic]) -> Result<String, Failure>,
    ) -> Result<(), Failure> {
        self.snippet_with_module(query, src, None, allowed, observe)
    }

    fn snippet_with_module(
        &mut self,
        query: String,
        src: &str,
        module: Option<&str>,
        allowed: &[Code],
        observe: impl FnOnce(&Program, &[&Diagnostic]) -> Result<String, Failure>,
    ) -> Result<(), Failure> {
        let mut sink = Sink::new();
        let (files, program) = load_sources(src, module, &mut sink)?;
        let source = module.map_or_else(|| src.to_owned(), |module| format!("<entry>\n{src}\n<module>\n{module}"));
        if sink.has_errors() {
            return Err(format!("{query}: invalid differential input\n{source}\n{}",
                fortis_diagnostics::render_files(&files, sink.diagnostics())).into());
        }
        fortis_check::check(&program, &mut sink);
        let errors: Vec<_> = sink.diagnostics().iter()
            .filter(|d| matches!(d.severity, Severity::Error)).collect();
        let diagnostics = fortis_diagnostics::render_files(&files, sink.diagnostics());
        if errors.iter().any(|d| !allowed.contains(&d.code)) {
            return Err(format!("{query}: unexpected checker error\n{source}\n{diagnostics}").into());
        }
        let value = observe(&program, &errors).map_err(|err| format!("{query}: {err}\n{source}\n{diagnostics}"))?;
        self.cases.push((query, value, format!("{source}\n{diagnostics}")));
        Ok(())
    }

    fn acceptance(&mut self, query: String, src: &str, allowed: &[Code]) -> Result<(), Failure> {
        self.snippet(query, src, allowed, |_, errors| Ok(digit(errors.is_empty())))
    }

    fn lost(&mut self, model: &str, src: &str) -> Result<(), Failure> {
        self.snippet(format!("LC LOST {model}"), src, &[codes::E7010],
            |_, errors| Ok(errors.len().to_string()))
    }

    fn arena(&mut self, capacity: usize, model: &str, src: &str) -> Result<(), Failure> {
        self.snippet(format!("A {capacity} {model}"), src, &[codes::E5009],
            |_, errors| Ok(digit(!errors.is_empty())))
    }
}

fn digit(value: bool) -> String {
    u8::from(value).to_string()
}

fn capability_cases(cases: &mut FrontEndCases) -> Result<(), Failure> {
    let atoms = [("int", "int"), ("bool", "bool"), ("char", "char"),
        ("str", "string"), ("float", "float"), ("decimal", "decimal")];
    for (wire, spelling) in atoms {
        cases.api(format!("CAP ORD {wire}"), Ty::from_name(spelling).unwrap().is_ordered());
    }
    for (wire, ty) in [
        ("unit", Ty::Unit), ("arena", Ty::Arena), ("resource", Ty::Resource),
        ("list:int", Ty::List(Box::new(Ty::from_name("int").unwrap()))),
        ("ref:str", Ty::Ref(Box::new(Ty::Str))),
        ("opt:str", Ty::optional(Ty::Str)),
    ] {
        cases.api(format!("CAP ORD {wire}"), ty.is_ordered());
    }

    let structural = [
        ("list:int", "List<int>"), ("list:str", "List<string>"),
        ("list:list:int", "List<List<int>>"), ("map:int:str", "Map<int, string>"),
        ("map:int:opt:str", "Map<int, ~string>"), ("opt:int", "~int"),
        ("opt:str", "~string"), ("opt:list:int", "~List<int>"),
    ];
    let caps = ["ordered", "equatable", "copyable", "printable"];
    let cap_errors = [codes::E4019, codes::E5016, codes::E4006];
    for (record, field, wire) in [
        ("Good", "int", "fallible:1:int:record:1:int"),
        ("Bad", "(int) as int", "fallible:1:int:record:1:fn:0:1:int:int"),
    ] {
        cases.acceptance(format!("CAP PRED equatable {wire} -"), &format!("
            struct {record} {{ value as {field}; }}
            same(x as int ~ {record}, y as int ~ {record}) as bool (pure) {{ return x == y; }}
            main() {{}}
        "), &cap_errors)?;
        cases.acceptance(format!("CAP HAS copyable {wire} -"), &format!("
            struct {record} {{ value as {field}; }}
            need<T: copyable>(x as T) {{}}
            probe(x as int ~ {record}) {{ need(x); }}
            main() {{}}
        "), &cap_errors)?;
    }
    cases.snippet("CAP REF opt:fn:0:1:int:int".into(), "
        probe(x as Ref<~((int) as int)>) {}
        main() {}
    ", &[codes::E5019], |_, errors| {
        Ok(if errors.iter().any(|error| error.message.contains("reference to a function value")) {
            "function"
        } else { "none" }.into())
    })?;
    cases.snippet("CAP REF list:fn:0:1:cell:int".into(), "
        cell Worker { n as int = 0; }
        probe(x as Ref<List<(Cell<Worker>) as int>>) {}
        main() {}
    ", &[codes::E5019], |_, errors| {
        Ok(if errors.iter().any(|error| error.message.contains("reference to cell owner")) {
            "cell"
        } else { "none" }.into())
    })?;
    for cap in caps {
        let bound = format!("need<T: {cap}>(x as T) {{}}");
        for (wire, spelling) in atoms.into_iter().chain(structural) {
            let src = format!("{bound} probe(x as {spelling}) {{ need(x); }} main() {{}}");
            cases.acceptance(format!("CAP HAS {cap} {wire} -"), &src, &cap_errors)?;
            let predicate = match cap {
                "equatable" => format!("probe(x as {spelling}, y as {spelling}) as bool {{ x == y }}"),
                "printable" => format!("use std::io; probe(x as {spelling}) {{ io::print(\"{{x}}\"); }}"),
                "copyable" => format!("{bound} probe(x as {spelling}) {{ need(x); }}"),
                _ => continue,
            };
            cases.acceptance(format!("CAP PRED {cap} {wire} -"),
                &format!("{predicate} main() {{}}"), &cap_errors)?;
        }
        for given in ["-", "ordered", "equatable", "copyable", "printable"] {
            let parameter = if given == "-" { "T".into() } else { format!("T: {given}") };
            for (wire, spelling) in [("T", "T"), ("list:T", "List<T>"), ("opt:T", "~T")] {
                let src = format!("{bound} probe<{parameter}>(x as {spelling}) {{ need(x); }} main() {{}}");
                cases.acceptance(format!("CAP HAS {cap} {wire} {given}"), &src, &cap_errors)?;
            }
        }
    }

    for (wire, spelling) in atoms.into_iter().chain(structural).chain([
        ("ref:str", "Ref<string>"), ("ptr:int", "*int"), ("cell", "Cell<Worker>"),
    ]) {
        for reference in ["Ref", "MutRef"] {
            let src = format!("cell Worker {{ n as int = 0; }} probe(x as {reference}<{spelling}>) {{}} main() {{}}");
            cases.snippet(format!("CAP REF {wire}"), &src, &[codes::E5018, codes::E5019], |_, errors| {
                for error in errors {
                    let message = &error.message;
                    for (fragment, issue) in [("would keep it", "kept"), ("reference to a pointer", "pointer"),
                        ("reference to cell owner", "cell"), ("copied by reading", "copied")] {
                        if message.contains(fragment) {
                            return Ok(issue.into());
                        }
                    }
                }
                if errors.is_empty() { Ok("none".into()) } else { Err("unrecognized reference issue".into()) }
            })?;
        }
    }
    for (wire, spelling) in atoms.into_iter().chain(structural).chain([
        ("ref:str", "Ref<string>"), ("ptr:int", "*int"), ("cell", "Cell<Worker>"),
        ("span:int", "Span<int>"), ("arena", "Arena"), ("resource", "Resource"),
    ]) {
        for pointer in ["*", "*mut "] {
            let src = format!("cell Worker {{ n as int = 0; }} probe(x as {pointer}{spelling}) {{}} main() {{}}");
            cases.acceptance(format!("CAP PTR {wire}"), &src, &[codes::E5018, codes::E5019])?;
        }
    }

    for (t, ty) in [("int", Ty::from_name("int").unwrap()), ("str", Ty::Str), ("bool", Ty::Bool)] {
        for (u, other) in [("int", Ty::from_name("int").unwrap()), ("str", Ty::Str), ("bool", Ty::Bool)] {
            let bindings = [("T".into(), ty.clone()), ("U".into(), other.clone())].into_iter().collect();
            for (tag, kind) in [("map", MapKind::Hash), ("treemap", MapKind::Tree)] {
                let template = Ty::Map(Box::new(Ty::Var("T".into())), Box::new(Ty::optional(
                    Ty::List(Box::new(Ty::Var("U".into()))))), kind);
                let actual = fortis_check::substituted(&template, &bindings);
                for (candidate, inner) in [(u, other.clone()), ("decimal", Ty::Decimal)] {
                    let expected = Ty::Map(Box::new(ty.clone()),
                        Box::new(Ty::optional(Ty::List(Box::new(inner)))), kind);
                    cases.api(format!("CAP SUBST {tag}:T:opt:list:U {t} {u} {tag}:{t}:opt:list:{candidate}"),
                        actual == expected);
                }
            }
        }
    }
    cases.acceptance("CAP PRED printable mutspan:int -".into(),
        include_str!("../../../probes/arena_methods/12_span_not_formattable/main.ft"),
        &[codes::E4027])
}

fn moves_cases(cases: &mut FrontEndCases) -> Result<(), Failure> {
    const PAIR: &str = "struct Pair { a as mut string; b as mut string; }
        struct Outer { p as mut Pair; }
        pair() as Pair { Pair { a = \"a\", b = \"b\" } }
        outer() as Outer { Outer { p = pair() } }";
    let moved = [
        ("-", ""), ("0,0", "_a as string = x::p::a;"),
        ("0,1", "_b as string = x::p::b;"), ("0", "_p as Pair = x::p;"),
        ("root", "_x as Outer = x;"),
        ("0,0;0,1", "_a as string = x::p::a; _b as string = x::p::b;"),
    ];
    let writes = [
        ("-", ""), ("0,0", "x::p::a = \"new\";"), ("0,1", "x::p::b = \"new\";"),
        ("0", "x::p = pair();"), ("root", "x = outer();"),
    ];
    let reads = [("0,0", "x::p::a"), ("0,1", "x::p::b"), ("0", "x::p"), ("root", "x")];
    for (left, yes) in moved {
        for (right, no) in moved {
            for (write, assign) in writes {
                for (read, place) in reads {
                    let src = format!("use std::io; {PAIR} probe(c as bool) {{ x as mut Outer = outer();
                        if c {{ {yes} }} else {{ {no} }} {assign} io::print(\"{{{place}}}\"); }} main() {{}}");
                    cases.acceptance(format!("M FLOW {left} {right} {write} 0 {read}"), &src, &[codes::E5001])?;
                }
            }
        }
    }
    for (path, give) in [("-", ""), ("0", "_items as List<int> = data::items;"),
        ("root", "_data as Bucket = data;")] {
        let src = format!("use std::io; struct Bucket {{ items as mut List<int>; }}
            main() {{ data as mut Bucket = Bucket {{ items = [1, 2] }}; {give}
            data::items[0] = 5; io::print(\"{{data::items}}\"); }}");
        cases.acceptance(format!("M FLOW {path} - 0 1 0"), &src, &[codes::E5001])?;
    }

    const BOX: &str = "struct Box { n as mut int; }
        struct Duo { a as mut Box; b as mut Box; }
        box() as Box { Box { n = 1 } }";
    for (change, ty, method) in [(0, "Ref", "ref"), (1, "MutRef", "mut_ref")] {
        for (loan, loan_wire) in [("a", "f:0"), ("b", "f:1")] {
            for (touched, touch_wire) in [("a", "f:0"), ("b", "f:1")] {
                for (action, touch, extra) in [
                    ("read", format!("io::print(\"{{p::{touched}::n}}\");"), ",f:0"),
                    ("write", format!("p::{touched}::n = 5;"), ",f:0"),
                    ("replace", format!("p::{touched} = box();"), ""),
                ] {
                    let src = format!("use std::io; {BOX} main() {{
                        p as mut Duo = Duo {{ a = box(), b = box() }};
                        view as {ty}<Box> = p::{loan}.{method}(); {touch} io::print(\"{{view::n}}\");
                    }}");
                    cases.acceptance(format!("M LOAN {change} {loan_wire} {touch_wire}{extra} {action}"),
                        &src, &[codes::E5020])?;
                }
            }
        }
        for (loan, loan_wire) in [("0", "n:0"), ("1", "n:1"), ("i", "x")] {
            for (touched, touch_wire) in [("0", "n:0"), ("1", "n:1"), ("i", "x")] {
                let src = format!("use std::io; {BOX} probe(i as int) {{
                    xs as mut List<Box> = [box(), box()];
                    view as {ty}<Box> = xs[{loan}].{method}();
                    xs[{touched}] = box(); io::print(\"{{view::n}}\");
                }} main() {{}}");
                cases.acceptance(format!("M LOAN {change} {loan_wire} {touch_wire} replace"),
                    &src, &[codes::E5020])?;
            }
        }
    }
    cases.acceptance("M LOAN 1 - f:0 read".into(),
        include_str!("../../../examples/ref_lent.ft"), &[codes::E5020])?;
    let fault_loan = "
use std::io;
struct Box { n as mut int; }
struct View { at as Ref<Box>; }
hold(v as Ref<Box>) as int ~ View { return ~View { at = v }; }
main() {
    owner as mut Box = Box { n = 1 };
    v as Ref<Box> = owner.ref();
    f as int ~ View = hold(v);
    owner::n = 5;
    n as int = match f { x as int => x, ~View { at } => at::n };
    io::print(\"{n}\");
}
";
    cases.acceptance("M LOAN 0 - f:0 write".into(), fault_loan, &[codes::E5020])?;
    let leave_r = "
struct ViewErr { text as Ref<string>; }
fail(line as Ref<string>) as int ~ ViewErr {
    return ~ViewErr { text = line };
}
main() { }
";
    let leave_o = "
struct ViewErr { text as Ref<string>; }
fail() as int ~ ViewErr {
    k as string = \"local\";
    line as Ref<string> = k.ref();
    return ~ViewErr { text = line };
}
main() { }
";
    let leave_ro = "
struct ViewErr { first as Ref<string>; second as Ref<string>; }
fail(line as Ref<string>) as int ~ ViewErr {
    k as string = \"local\";
    view as Ref<string> = k.ref();
    return ~ViewErr { first = line, second = view };
}
main() { }
";
    for (roots, src) in [("r", leave_r), ("o", leave_o), ("r,o", leave_ro)] {
        cases.acceptance(format!("M LEAVE {roots}"), src, &[codes::E5030])?;
    }
    Ok(())
}

fn lost_cost_cases(cases: &mut FrontEndCases) -> Result<(), Failure> {
    const OPTIONAL: &str = "value() as ~int { return 1; }
        nested() as ~(~int) { return value(); }";
    for (ty, call) in [("I", "value()"), ("U", "buf.set(0, 1)"), ("II", "nested()")] {
        for repetitions in 1..=3 {
            let model = vec![format!("E:{ty}:0:0:-"); repetitions].join(" ");
            let body = format!("{call}; ").repeat(repetitions);
            let src = if ty == "U" {
                format!("main() {{ arena(Resource::bytes(8), \"t\") {{ |a|
                    buf as MutSpan<int> = a.alloc_zeroed(1); {body}
                }}; }}")
            } else {
                format!("{OPTIONAL} main() {{ {body} }}")
            };
            cases.lost(&model, &src)?;
        }
    }
    for (defn, model) in [
        ("probe() as ~int { value() }", "E:I:1:0:-"),
        ("probe() { x as ~int = arena(Resource::bytes(8), \"t\") { |a| value() }; x~; }", "E:I:1:0:-"),
        ("probe() as ~int { value().or_return(); return 0; }", "E:i:0:1:- O:-"),
        ("probe() { value().or_stop(\"value\"); }", "E:i:0:1:-"),
        ("probe() { x as ~int = value(); x~; }", "L:0:I:- O:0"),
    ] {
        let src = format!("{OPTIONAL} {defn} main() {{}}");
        cases.lost(model, &src)?;
    }
    for (inside, model) in [
        ("", ""), ("seen as int = x.or(0); io::print(\"{seen}\");", " L:1:i:0 O:1"),
        ("x~;", " O:0"), ("elsewhere as ~int = value(); elsewhere~;", " L:1:I:- O:1"),
    ] {
        for (rhs, reads) in [("value()", "-"), ("x.or(0)", "0")] {
            for repeats in 1..=3 {
                let src = format!("use std::io; {OPTIONAL} main() {{ x as mut ~int = value(); {inside} {} x~; }}",
                    format!("x = {rhs}; ").repeat(repeats));
                let writes = format!(" W:0:I:0:0:{reads}").repeat(repeats);
                cases.lost(&format!("L:0:I:-{model}{writes} O:0"), &src)?;
            }
        }
    }
    for (params, body, model) in [
        ("n as int", "_x as int = n;", "scalar"),
        ("s as string", "_n as int = s.len();", "str"),
        ("xs as Ref<List<int>>", "_n as int = xs.len();", "list"),
        ("xs as Ref<~List<int>>", "xs.then { |ys| _n as int = ys.len(); }~;", "opt-list"),
        ("xs as List<int>", "_ys as List<int> = xs.copy();", "list copy"),
        ("", "_xs as List<int> = [1, 2];", "alloc"),
        ("xs as List<int>", "_ys as List<int> = xs.copy(); _zs as List<int> = [1];", "list copy alloc"),
    ] {
        let src = format!("probe({params}) (no_alloc) {{ {body} }} main() {{}}");
        cases.snippet(format!("LC COST {model}"), &src, &[codes::E6001, codes::E6002], |_, errors| {
            if errors.iter().all(|d| d.message.contains("contract `no_alloc`")) {
                Ok(digit(errors.is_empty()))
            } else {
                Err("unexpected contract violation".into())
            }
        })?;
    }
    use fortis_check::SpendKind;
    for (params, body, model) in [
        ("x as int", "_y as int = x;", "scalar"),
        ("x as string", "_y as string = x;", "str"),
        ("x as List<int>", "_y as List<int> = x;", "list"),
        ("x as ~List<int>", "_y as ~List<int> = x;", "opt-list"),
        ("x as List<int>", "_y as List<int> = x.copy();", "list copy"),
        ("", "_x as List<int> = [1];", "alloc"),
    ] {
        let src = format!("probe({params}) {{ {body} }} main() {{}}");
        cases.snippet(format!("LC SPEND {model}"), &src, &[], |program, _| {
            let spends = fortis_check::spending(program);
            Ok(csv([SpendKind::Allocation, SpendKind::Copy, SpendKind::Indirection]
                .map(|kind| spends.iter().filter(|spend| spend.kind == kind).count())))
        })?;
    }
    cases.lost("E:I:0:0:- O:-",
        include_str!("../../../probes/01_absence_thrown_away.ft"))?;
    cases.acceptance("LC COST list copy".into(),
        include_str!("../../../probes/41_no_alloc_rejects_copy.ft"),
        &[codes::E6001, codes::E6002])?;
    Ok(())
}

fn arena_cases(cases: &mut FrontEndCases) -> Result<(), Failure> {
    let put = |n| format!("_v{n} as MutSpan<u8> = a.alloc_zeroed({n});");
    let check = |cases: &mut FrontEndCases, capacity, body: &str, model: &str| {
        let src = format!("probe(c as bool) {{ arena(Resource::bytes({capacity}), \"t\") {{ |a| {body} }}; }} main() {{}}");
        cases.arena(capacity, model, &src)
    };
    for (cond, tag) in [("true", "1"), ("false", "0"), ("c", "dyn")] {
        for (yes, no) in [(1, 8), (8, 1), (4, 4), (16, 3), (3, 16)] {
            let body = format!("if {cond} {{ {} }} else {{ {} }} {}", put(yes), put(no), put(2));
            let model = format!("[ alloc:{yes} [ alloc:{no} if:{tag}:0 alloc:2");
            for cap in [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 15, 16, 17, 18, 19] {
                check(cases, cap, &body, &model)?;
            }
        }
    }
    for (body, model) in [
        (format!("{} while true {{ {} return; }} {}", put(2), put(4), put(8)),
            "alloc:2 [ alloc:4 exit:0 while:0 alloc:8"),
        (format!("{} while c {{ {} break; }} {}", put(2), put(4), put(8)),
            "alloc:2 [ alloc:4 while:0 alloc:8"),
        (format!("{} if c {{ return; }} else {{ {} }} {}", put(2), put(4), put(8)),
            "alloc:2 [ exit:0 [ alloc:4 if:dyn:0 alloc:8"),
        (format!("{} arena(Resource::bytes(64), \"inner\") {{ |b| _inner as Span<int> = b.alloc(1); return; }}; {}",
            put(2), put(8)), "alloc:2 exit:0 alloc:8"),
        (format!("{} arena(Resource::bytes(64), \"inner\") {{ |b| _inner as Span<int> = b.alloc(1); {} }}; {}",
            put(2), put(4), put(8)), "alloc:2 alloc:4 alloc:8"),
    ] {
        for cap in [0, 1, 2, 3, 9, 10, 11, 13, 14, 15] {
            check(cases, cap, &body, model)?;
        }
    }
    for cap in [1, 2, 3, 9, 10, 11] {
        let src = format!("probe(c as bool) as ~int {{
            arena(Resource::bytes({cap}), \"t\") {{ |a| {} ~{{ {} }} }};
            return 0;
        }} main() {{}}", put(2), put(8));
        cases.snippet(format!("A {cap} alloc:2 [ alloc:8 undo"), &src,
            &[codes::E5009, codes::E5023], |_, errors| {
                if !errors.iter().any(|d| d.code == codes::E5023) {
                    return Err("expected the arena-local undo placement error".into());
                }
                Ok(digit(errors.iter().any(|d| d.code == codes::E5009)))
            })?;
        let src = format!("probe(c as bool) as ~int {{
            ~{{ arena(Resource::bytes({cap}), \"t\") {{ |a| {} }}; }}
            return 0;
        }} main() {{}}", put(8));
        cases.arena(cap, "alloc:8", &src)?;
    }
    cases.arena(16, "alloc:5000",
        include_str!("../../../probes/arena_methods/07_exhausted/main.ft"))?;
    cases.arena(64, "alloc:8 alloc:32", include_str!("../../../examples/arena_basics.ft"))?;
    Ok(())
}

fn checker_codes(_: &Program, errors: &[&Diagnostic]) -> Result<String, Failure> {
    let mut codes: Vec<_> = errors.iter().map(|d| d.code.to_string()).collect();
    codes.sort_unstable();
    Ok(csv(codes))
}

fn layout_rec_cases(cases: &mut FrontEndCases) -> Result<(), Failure> {
    let mut src = "
        struct Inner { n as i16; d as decimal; }
        struct Outer { first as bool; inner as Inner; after as ~Inner; }
        struct Tail { a as int; text as string; z as char; }
        struct Box<T> { value as T; }
        struct Loop { next as ~Loop; }
        enum Payload { empty, data(item as Outer), marker(ch as char) }
        enum Cycle { end, next(tail as ~Cycle) }
        main() {}
        struct Double0 { value as i128; }
    ".to_owned();
    for n in 1..=60 {
        let prev = n - 1;
        writeln!(src, "struct Double{n} {{ left as Double{prev}; right as Double{prev}; }}")?;
    }
    let file = SourceFile::new(0, "<recursive layout>", &src);
    let mut sink = Sink::new();
    let program = fortis_parser::parse(Lexer::new(&file, &mut sink).tokenize(), &mut sink);
    if sink.has_errors() {
        return Err(fortis_diagnostics::render_files(&[file], sink.diagnostics()).into());
    }
    let layout = Layout::new(&program);
    let mut types = vec![Ty::Unit, Ty::Resource, Ty::Cause];
    for name in [
        "bool", "char", "i8", "u16", "i32", "int", "i128", "f32", "f64", "decimal",
        "string", "List<int>", "Ref<Inner>", "Inner", "Outer", "Tail", "Box<Box<int>>",
        "Box<~Inner>", "Loop", "Payload", "Cycle", "~Payload",
    ] {
        types.push(layout.resolve(name).ok_or_else(|| format!("unresolved layout fixture: {name}"))?);
    }
    for ty in types {
        for (query, expected) in layout_rec_cases_for_ty(&program, &layout, &ty) {
            cases.cases.push((query, expected, format!("{ty:?}")));
        }
    }
    for n in [59, 60] {
        let name = format!("Double{n}");
        let ty = layout.resolve(&name).ok_or_else(|| format!("unresolved layout fixture: {name}"))?;
        let expected = show_rec_size(layout.size_of(&ty));
        cases.cases.push((format!("LR MEAS DOUBLE {n} I 16"), expected, name));
    }
    Ok(())
}

fn write_proof_cases(cases: &mut FrontEndCases) -> Result<(), Failure> {
    let writes = &[codes::E6002];
    let short = &[codes::E5004];
    cases.acceptance("WP WRITE 0 -;1:-:p.0 -;2:-:p.0 p.0".into(), "
        struct Box { n as mut int; }
        top(b as MutRef<Box>) (pure) { mid(b); }
        mid(b as MutRef<Box>) { leaf(b); }
        leaf(b as MutRef<Box>) { b::n = b::n + 1; }
        main() {}
    ", writes)?;
    for (direct, statement) in [("-", ""), ("p.0", "b::n = 1;")] {
        cases.acceptance(format!("WP WRITE 0 -;1:-:p.0,o.0 {direct};0:-:p.0,o.0"),
            &format!("
                struct Box {{ n as mut int; }}
                first(b as MutRef<Box>, n as int) (pure) {{
                    if n > 0 {{ second(b, n - 1); }}
                }}
                second(b as MutRef<Box>, n as int) {{
                    if n <= 0 {{ {statement} return; }}
                    first(b, n - 1);
                }}
                main() {{}}
            "), writes)?;
    }
    cases.acceptance("WP WRITE 0 o.0;1:-:o.0 p.0".into(), "
        struct Box { n as mut int; }
        leaf(b as MutRef<Box>) { b::n = b::n + 1; }
        local(ext as MutRef<Box>) (pure) {
            b as mut Box = Box { n = ext::n };
            b::n = 1;
            view as MutRef<Box> = b.mut_ref();
            leaf(view);
        }
        main() {}
    ", writes)?;
    cases.acceptance("WP WRITE 0 -;1:p.0:- r".into(), "
        take_last(xs as MutRef<List<int>>) as ~int (pure) { return xs.pop(); }
        main() {}
    ", writes)?;
    for (ty, write) in [("*mut int", "*p = 1;"), ("MutSpan<int>", "p.set(0, 1)~;")] {
        cases.acceptance("WP WRITE 0 p.0".into(), &format!("
            change(p as {ty}) (pure) {{ {write} }}
            main() {{}}
        "), writes)?;
    }
    write_boundary_cases(cases)?;
    cases.acceptance("WP INV 1 -,0,1 s:2".into(), "
        scenario inner {
            if true {
                n as int = 1;
                invariant n == 1;
            }
        }
    ", short)?;
    cases.acceptance("WP INV 1 -,0 s:1".into(), "
        scenario root {
            n as int = 1;
            invariant n == 1;
        }
    ", short)?;
    cases.acceptance("WP INV 1 -,0 g".into(), "
        public const LIMIT as int = 1;
        scenario global { invariant LIMIT == 1; }
    ", short)?;
    cases.acceptance("WP INV 1 -,0,1 s:1,t".into(), "
        scenario temporary {
            value as ~int = 1;
            invariant match value { n as int => n == 1, ~ => false };
        }
    ", short)?;
    for (scope, condition) in [(1, false), (2, true)] {
        let invariant = "invariant accepts(capture(x) (n as int) as bool { n == x });";
        let body = format!("x as int = 1; {invariant}");
        let body = if condition { format!("if true {{ {body} }}") } else { body };
        cases.acceptance(format!("WP INV 1 -,0,1 s:{scope}"), &format!("
            public accepts(f as (int) as bool) as bool (pure) {{ return true; }}
            scenario captured {{ {body} }}
        "), short)?;
    }
    Ok(())
}

/// `WP CALL place signature subst call body`: one call from a `(pure)`
/// client. The model gets both the declared signature and the callee's body.
fn write_boundary_cases(cases: &mut FrontEndCases) -> Result<(), Failure> {
    const WRITE: u32 = 1 << 20;
    let writes = &[codes::E6002];
    let node = "public struct Node { public n as mut int; }";
    // The callee's body, and what it does to its first parameter.
    let bodies = [("return cb(v);", "-"), ("v::n = 2; return cb(v);", "p.0")];
    for (body, direct) in bodies {
        let edit = format!("
            public edit<(E)>(v as MutRef<Node>, cb as (MutRef<Node>) as int (E)) as int (E) {{ {body} }}
        ");
        let own = format!("
            public own<(E)>(n as mut Node, cb as (MutRef<Node>) as int (E)) as int (E) {{
                v as MutRef<Node> = n.mut_ref();
                {body}
            }}
        ");
        for (effect, mask) in [("pure", 0), ("panic", WRITE), ("", WRITE)] {
            let head = format!("read(v as MutRef<Node>) as int ({effect}) {{ return v::n; }} main() {{}}");
            let local = format!("{head}
                f() (pure) {{ a as mut Node = Node {{ n = 1 }}; v as MutRef<Node> = a.mut_ref(); edit(v, read)~; }}");
            let param = format!("{head} f(v as MutRef<Node>) (pure) {{ edit(v, read)~; }}");
            let given = format!("{head} f() (pure) {{ a as mut Node = Node {{ n = 1 }}; own(a, read)~; }}");
            for (client, module, signature, origin) in [
                (&local, &edit, "0;0;0;0", "o.0"),
                (&param, &edit, "0;0;0;0", "p.0"),
                (&given, &own, "-;0;0;0", "o.0"),
            ] {
                cases.snippet_with_module(
                    format!("WP CALL foreign {signature} 0={mask} 0:-:{origin} {direct}"),
                    client, Some(&format!("{node} {module}")), writes,
                    |_, errors| Ok(digit(errors.is_empty())),
                )?;
            }
        }
        // The same call inside one module is judged by the body.
        cases.acceptance(format!("WP CALL local 0;0;0;0 0=0 0:-:p.0 {direct}"), &format!("
            {node} {edit}
            read(v as MutRef<Node>) as int (pure) {{ return v::n; }}
            f(v as MutRef<Node>) (pure) {{ edit(v, read)~; }}
            main() {{}}
        "), writes)?;
    }
    // Without a signature there is nothing to call: the client is refused.
    cases.acceptance("WP CALL foreign - - 0:-:p.0 -".into(), "
        struct Node { n as mut int; }
        f(v as MutRef<Node>) (pure) { lost(v); }
        main() {}
    ", &[codes::E3001])?;
    // A mutable view inside a parameter type is a written parameter.
    let types = "
        public struct Hold { public r as MutSpan<int>; }
        public struct Deep { public h as ~Hold; }
        public enum Slot { full(r as MutSpan<int>), free }
    ";
    for (ty, written) in [
        ("MutSpan<int>", true), ("~MutSpan<int>", true), ("~(~MutSpan<int>)", true),
        ("Hold", true), ("Deep", true), ("Slot", true), ("Ref<List<Hold>>", true),
        ("int", false), ("~(~int)", false), ("Ref<List<int>>", false),
    ] {
        let signature = if written { "0;0;0;-" } else { "-;0;0;-" };
        cases.snippet_with_module(
            format!("WP CALL foreign {signature} - 0:-:p.0 -"),
            &format!("f(x as {ty}) as int (pure) {{ return look(x); }} main() {{}}"),
            Some(&format!("{types} public look(x as {ty}) as int (pure) {{ return 1; }}")),
            writes,
            |_, errors| Ok(digit(errors.is_empty())),
        )?;
    }
    Ok(())
}

fn freeing_views_cases(cases: &mut FrontEndCases) -> Result<(), Failure> {
    for (owner, views, given, body) in [
        (0, "1:0,2:0", "-", "3 - | 0:1:S0,S1,S2 | 0:1,2:L2 | 0:-:-"),
        (0, "1:0", "-", "1 - | 0:-:S0,S1,L1,S0"),
        (0, "1:0", "0:2", "1 - | 0:-:S0,S1,L1"),
    ] {
        let query = format!("FV RUN {owner} {given} {views} | {body}");
        let expected = local_reply(&query)?.trim_end().to_owned();
        cases.cases.push((query, expected, String::new()));
    }
    for (method, reference) in [("ref", "Ref"), ("mut_ref", "MutRef")] {
        let src = format!("
            struct Box {{ values as mut List<int>; }}
            borrow() {{
                owner as mut Box = Box {{ values = [1] }};
                first as {reference}<Box> = owner.{method}();
                second as {reference}<List<int>> = first::values.{method}();
            }}
            main() {{}}
        ");
        let file = SourceFile::new(0, "<views>", &src);
        let mut sink = Sink::new();
        let program = fortis_parser::parse(Lexer::new(&file, &mut sink).tokenize(), &mut sink);
        let checked = fortis_check::check_artifact(&program, &mut sink);
        if sink.has_errors() {
            return Err(fortis_diagnostics::render_files(&[file], sink.diagnostics()).into());
        }
        let resolution = &checked.resolution;
        let graph = fortis_graph::lower(&program.functions[0], checked.lower_meta())
            .map_err(|_| "cannot lower view fixture")?;
        let binding = |name| resolution.bindings.iter().find(|b| b.name == name).unwrap().id;
        let owner = binding("owner");
        let looking = BTreeSet::new();
        let given = BTreeSet::new();
        let views = fortis_graph::views_of(&graph, owner, &looking, &given);
        assert_eq!(views, BTreeSet::from([binding("first"), binding("second")]));
        let body = graph_wire(&graph, &well_formed(&graph)?, None);
        let query = freeing_views_query(owner, &views, "-", &body);
        let expected = show_freeing(freeing(&graph, &reachable(&graph), owner, &looking, &given), owner);
        assert_eq!(local_reply(&query)?.trim_end(), expected, "{src}");
        cases.cases.push((query, expected, src));
    }
    Ok(())
}

fn freeing_reg_cases(cases: &mut FrontEndCases) -> Result<(), Failure> {
    let list_basics = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/list_basics.ft");
    let mut sink = Sink::new();
    let (sources, program) = load_program(&list_basics, &mut sink)?;
    let resolution = fortis_check::check(&program, &mut sink);
    if sink.has_errors() {
        return Err(fortis_diagnostics::render_files(&sources, sink.diagnostics()).into());
    }
    let checked = fortis_check::check_artifact(&program, &mut Sink::new());
    let nodes = fortis_check::NodesBySpan::new(&program);
    let held = fortis_check::held_places(&program, &checked.types);
    let main_fn = program.functions.iter().find(|f| f.name == "main").unwrap();
    let graph = fortis_graph::lower(main_fn, checked.lower_meta())
        .map_err(|_| "cannot lower list_basics::main")?;
    let successors = well_formed(&graph)?;
    let params = fortis_check::owning_params_of(&program, &main_fn.params, &resolution);
    let mut looking = owning::looking_names(&graph, &held, &params, &resolution);
    looking.extend(owning::ref_bindings(&graph, &|span| {
                    matches!(nodes.get(&checked.types, span), Some(fortis_check::Ty::Ref(_) | fortis_check::Ty::MutRef(_)))
                }));
    let owners = owning::owning_names(&graph, &held, &params, &looking);
    let mut given = owning::given_reads(&graph, &held, &looking);
    given.extend(returned_reads(&graph));
    given.extend(placeholders(&graph));
    let reach = reachable(&graph);
    let reg_body = reg_graph_wire(&graph, &successors);
    let points = csv(given.iter().map(|(b, i)| format!("{}:{i}", b.0)));
    for owner in owners {
        let views = fortis_graph::views_of(&graph, owner, &looking, &given);
        let expected = show_freeing(freeing(&graph, &reach, owner, &looking, &given), owner);
        let query = freeing_reg_query(owner, &views, &points, &reg_body);
        cases.cases.push((query, expected, format!("list_basics.ft owner {}", owner.0)));
    }
    let interp_src = "use std::io;\nmain() {\n    g as string = \"hello\";\n    io::print(\"{g} {g.len()}\");\n}\n";
    let mut sink = Sink::new();
    let (files, program) = load_sources(interp_src, None, &mut sink)?;
    let checked = fortis_check::check_artifact(&program, &mut sink);
    if sink.has_errors() {
        return Err(fortis_diagnostics::render_files(&files, sink.diagnostics()).into());
    }
    let resolution = &checked.resolution;
    let graph = fortis_graph::lower(&program.functions[0], checked.lower_meta())
        .map_err(|_| "cannot lower reg-interp")?;
    let successors = well_formed(&graph)?;
    let owner = resolution.bindings.iter().find(|b| b.name == "g").unwrap().id;
    let looking = BTreeSet::new();
    let given = BTreeSet::new();
    let views = fortis_graph::views_of(&graph, owner, &looking, &given);
    let expected = show_freeing(freeing(&graph, &reachable(&graph), owner, &looking, &given), owner);
    let query = freeing_reg_query(owner, &views, "-", &reg_graph_wire(&graph, &successors));
    cases.cases.push((query, expected, interp_src.into()));
    Ok(())
}

fn user_contracts_cases(cases: &mut FrontEndCases) -> Result<(), Failure> {
    for (query, expected) in [
        ("UC EVAL 0=10,1=2 | OP gt OP add V 0 V 1 I 10", "bool 1"),
        ("UC EVAL 0=3,1=3 | OP eq V 0 V 1", "bool 1"),
        ("UC EVAL 0=3,1=4 | OP ne V 0 V 1", "bool 1"),
        ("UC EVAL 0=5 | LET 0 I 9 OP eq V 0 I 9", "bool 1"),
        ("UC EVAL - | IF B 0 I 1 I 2", "int 2"),
        ("UC EVAL 0=0 | OP and OP ne V 0 I 0 OP gt V 0 I 1", "bool 0"),
        ("UC SAFEDIV 0", "bool 0"),
        ("UC SAFEDIV 5", "bool 1"),
        ("UC SAFEDIV -3", "bool 1"),
    ] {
        cases.cases.push((query.into(), expected.into(), "UserContracts eval".into()));
    }
    let show_opt_i64 = |v: Option<i64>| match v {
        Some(n) => format!("int {n}"),
        None => "none".into(),
    };
    for (a, b) in [
        (7i64, 2i64),
        (-7, 2),
        (7, -2),
        (-7, -2),
        (i64::MAX, 1),
        (i64::MIN, -1),
        (i64::MIN, 1),
        (10, 0),
    ] {
        cases.cases.push((
            format!("UC EVAL - | OP add64 I {a} I {b}"),
            show_opt_i64(a.checked_add(b)),
            "i64 checked_add".into(),
        ));
        cases.cases.push((
            format!("UC EVAL - | OP sub64 I {a} I {b}"),
            show_opt_i64(a.checked_sub(b)),
            "i64 checked_sub".into(),
        ));
        cases.cases.push((
            format!("UC EVAL - | OP mul64 I {a} I {b}"),
            show_opt_i64(a.checked_mul(b)),
            "i64 checked_mul".into(),
        ));
        cases.cases.push((
            format!("UC EVAL - | OP tdiv64 I {a} I {b}"),
            show_opt_i64(a.checked_div(b)),
            "i64 checked_div".into(),
        ));
        let rem = if b == 0 { None } else { Some(a.wrapping_rem(b)) };
        cases.cases.push((
            format!("UC EVAL - | OP tmod64 I {a} I {b}"),
            show_opt_i64(rem),
            "i64 tmod".into(),
        ));
    }
    for a in [0i64, 5, -5, i64::MAX, i64::MIN] {
        cases.cases.push((
            format!("UC EVAL - | NEG64 I {a}"),
            show_opt_i64(a.checked_neg()),
            "i64 checked_neg".into(),
        ));
    }
    for n in [8i64, 6, 7, 3, -4, -3, i64::MIN] {
        cases.cases.push((
            format!("UC EVEN {n}"),
            format!("bool {}", u8::from(n % 2 == 0)),
            "evenReq".into(),
        ));
    }
    guard_removal_cases(cases)?;
    ensures_cases(cases)?;
    learned_fact_cases(cases)?;
    map_remove_fact_cases(cases)?;
    for_map_fact_cases(cases)
}

/// Compares the compiler's decision to drop a `requires` guard with the model:
/// the guard goes exactly when both variants of the call give the same outcome.
fn guard_removal_cases(cases: &mut FrontEndCases) -> Result<(), Failure> {
    for (clause, wire) in [
        ("d != 0", "OP ne V 0 I 0"),
        ("3 / d > 0", "OP gt OP tdiv64 I 3 V 0 I 0"),
        ("d % 2 == 0", "OP eq OP tmod64 V 0 I 2 I 0"),
        ("d != 0 && 3 / d > 0", "OP and OP ne V 0 I 0 OP gt OP tdiv64 I 3 V 0 I 0"),
    ] {
        for d in [0i64, 1, 2, -1, 5] {
            let src = format!(
                "use std::io;\naccept(d as int) as ~int requires {clause} {{ d }}\n\
                 main() {{ io::print(\"{{accept({d}).or(0)}}\"); }}\n"
            );
            let mut sink = Sink::new();
            let (files, program) = load_sources(&src, None, &mut sink)?;
            let checked = fortis_check::check_artifact(&program, &mut sink);
            if sink.has_errors() {
                return Err(fortis_diagnostics::render_files(&files, sink.diagnostics()).into());
            }
            let nodes = fortis_check::NodesBySpan::new(&program);
            let bound = std::collections::HashMap::new();
            let ctx = fortis_graph::TypedContext {
                params: &[],
                result: None,
                meta: checked.lower_meta(),
                bound: &bound,
                program: Some(&program),
                field_type: Layout::program_field_type,
                nodes: &nodes,
            };
            let main = program.functions.iter().find(|f| f.name == "main").ok_or("no main")?;
            let (graph, _, meta) =
                fortis_graph::lower_body_for_analysis("function", "main", &main.body, None, &ctx)
                    .map_err(|_| "cannot lower guard removal")?;
            let facts = fortis_graph::facts::analyze(&graph, &meta, &|_| None);
            let guards: Vec<_> = graph
                .blocks
                .iter()
                .enumerate()
                .flat_map(|(b, block)| {
                    block.instrs.iter().enumerate().filter_map(move |(i, instr)| {
                        match instr {
                            Instr::Set { op: Op::Require(_), .. } => {
                                Some((BlockId(b as u32), i))
                            }
                            _ => None,
                        }
                    })
                })
                .collect();
            let [guard] = guards[..] else {
                return Err("expected one guard".into());
            };
            let removed = facts.instrs.get(&guard)
                == Some(&fortis_graph::facts::CheckDisposition::Static);
            let vars = BTreeMap::from([("d".to_owned(), Some(0))]);
            let accept = program.functions.iter().find(|f| f.name == "accept").ok_or("no accept")?;
            let condition = translate_user_expr(&accept.requires[0], &vars, &BTreeMap::new())
                .ok_or("clause outside the fragment")?;
            let outcome = match condition.eval_in(&[(0, UserVal::Int(d))]) {
                Some(UserVal::Bool(true)) => "done",
                Some(UserVal::Bool(false)) => "unmet",
                _ => "fault",
            };
            if removed != (outcome == "done") {
                return Err(format!("guard `{clause}` at {d}: {removed:?}, but {outcome}").into());
            }
            cases.cases.push((
                format!("UC GUARD 0={d} | {wire}"),
                format!("{outcome} done"),
                "requires guard removal".into(),
            ));
        }
    }
    Ok(())
}

/// A checked program with the postconditions the compiler proves.
struct Ensured {
    program: Program,
    checked: fortis_check::CheckArtifact,
    /// Whether every clause is proved on every exit.
    proved: bool,
}

impl Ensured {
    fn new(src: &str) -> Result<Self, Failure> {
        let mut sink = Sink::new();
        let (files, program) = load_sources(src, None, &mut sink)?;
        let checked = fortis_check::check_artifact(&program, &mut sink);
        if sink.has_errors() {
            return Err(fortis_diagnostics::render_files(&files, sink.diagnostics()).into());
        }
        let mut this = Self { program, checked, proved: true };
        for (name, contract) in this.checked.ensures.0.clone() {
            let (graph, meta) = this.body(&name)?;
            let open = fortis_graph::ensures::unproved(
                &graph, &meta, &|_| None, &this.checked.contracts, &contract,
            );
            if open.is_empty() {
                this.checked.contracts.0.insert(name, contract);
            } else {
                this.proved = false;
            }
        }
        Ok(this)
    }

    fn body(&self, name: &str) -> Result<(Graph, fortis_graph::MirMeta), Failure> {
        let nodes = fortis_check::NodesBySpan::new(&self.program);
        let bound = std::collections::HashMap::new();
        let function = self.program.functions.iter().find(|f| f.name == name).ok_or("no function")?;
        let (_, tys, result) = fortis_check::signatures(&self.program)
            .into_iter().find(|(n, ..)| n == name).ok_or("no signature")?;
        let params: Vec<_> = function.params.iter().zip(tys).filter_map(|(p, ty)| {
            Some((self.checked.resolution.declared_at(p.name_span, &p.name)?, p.name.clone(), ty))
        }).collect();
        let ctx = fortis_graph::TypedContext {
            params: &params,
            result: result.as_ref(),
            meta: self.checked.lower_meta(),
            bound: &bound,
            program: Some(&self.program),
            field_type: Layout::program_field_type,
            nodes: &nodes,
        };
        let (graph, _, meta) =
            fortis_graph::lower_body_for_analysis("function", name, &function.body, None, &ctx)
                .map_err(|_| "cannot lower a function with postconditions")?;
        Ok((graph, meta))
    }

    /// Whether R3 removes each runtime guard of `name`, in program order.
    fn guards(&self, name: &str) -> Result<Vec<bool>, Failure> {
        let (graph, meta) = self.body(name)?;
        let facts = fortis_graph::facts::analyze_with(
            &graph, &meta, &|_| None, &self.checked.contracts,
        );
        Ok(facts.instrs.values()
            .map(|d| *d == fortis_graph::facts::CheckDisposition::Static).collect())
    }

    /// Lines printed in the VM and the call outcome classification.
    fn run(&self) -> Result<RunOutcome, Failure> {
        let consts = fortis_interp::prepare_consts(
            &self.program, &self.checked, fortis_interp::CONST_BUDGET,
        ).map_err(|_| "cannot prepare constants")?;
        let mut lines = Vec::new();
        let ended =
            fortis_interp::run_prepared(&self.program, &self.checked, &consts, &mut lines);
        Ok(match ended {
            Ok(_) => RunOutcome::Normal(lines),
            Err(fortis_interp::Escape::Fault(f))
                if f.reason() == Some(fortis_trap::Reason::ContractUnmet) =>
            {
                RunOutcome::Unmet
            }
            Err(_) => RunOutcome::Fault,
        })
    }
}

#[derive(Debug, PartialEq, Eq)]
enum RunOutcome {
    Normal(Vec<String>),
    Unmet,
    Fault,
}

impl RunOutcome {
    fn ended(&self) -> bool {
        matches!(self, Self::Normal(_))
    }
}

/// A function with postconditions and its model. The caller `show` prints the
/// outcome and the places in the notation of `UC CALL`.
struct EnsuresCase {
    /// Header and body of `f`; `@` stands for the clause.
    function: &'static str,
    /// Body of `show` up to the call that declares `out`.
    before: &'static str,
    /// Prints the result.
    result: &'static str,
    /// Values of the places after the call.
    places: &'static str,
    requires: &'static str,
    exits: &'static str,
    /// Clause, its arms in the model, and whether the compiler proves it.
    clauses: &'static [(&'static str, &'static str, bool)],
    /// Argument of `show` and the environment of the model.
    inputs: &'static [(&'static str, &'static str)],
}

const PLAIN: &str = r#"io::print("val int {out}");"#;
const OPTIONAL: &str = r#"match out {
        v as int => { io::print("some val int {v}"); },
        ~ => { io::print("empty {~}"); },
    };"#;
const LAYERS: &str = r#"match out {
        v as int => { io::print("some some val int {v}"); },
        _w as ~int => { io::print("some empty"); },
        ~ => { io::print("empty {~}"); },
    };"#;
/// `k` is present in `show(true)` and absent in `show(false)`.
const MAYBE: &str = "five as ~int = 5; k as ~int = five.when { |_v| has };";

const ENSURES: &[EnsuresCase] = &[
    EnsuresCase {
        function: "struct Short { missing as int; }
f(n as int) out as () ~ Short | ~
    @
{
    if n == 0 { return; }
    if n == 1 { return ~; }
    ~{ }
    return ~Short { missing = 2 };
}
show(n as int) {",
        before: "out as () ~ Short | ~ = f(n);",
        result: r#"text as string = match f(n) {
            () => "some unit",
            ~Short { missing, .. } => "named 0 int {missing}",
            ~ => "empty",
        };
        io::print("{text}");"#,
        places: "int {n}",
        requires: "-",
        exits: "G OP eq V 0 I 0 R SOME UNIT ; G OP eq V 0 I 1 R EMPTY ; G B 1 R FAULT 0 1 I 2",
        clauses: &[("match out { () => true, ~Short { missing, .. } => missing > 0, ~_ => true }",
            "UNIT B 1 FAULT 0 0=9 OP gt V 9 I 0 ANYFAULT B 1", true)],
        inputs: &[("0", "0=0"), ("1", "0=1"), ("2", "0=2")],
    },
    EnsuresCase {
        function: "f(k as int, d as int) out as ~int requires k > 0
    @
{
    return d.when { |v| v == 0 };
}
show(k as int, d as int) {",
        before: "out as ~int = f(k, d);",
        result: OPTIONAL,
        places: "int {k},int {d}",
        requires: "OP gt V 0 I 0",
        exits: "G OP eq V 1 I 0 R SOME VAL V 1 ; G B 1 R EMPTY",
        clauses: &[
            ("match out { v as int => v == 0 && k > 0, ~ => d != 0 }",
                "T 1 9 OP and OP eq V 9 I 0 OP gt V 0 I 0 A OP ne V 1 I 0", true),
            ("match out { v as int => v != 0, ~ => true }", "T 1 9 OP ne V 9 I 0 A B 1", false),
            ("match out { _v as int => true, ~ => d > 0 }", "T 1 9 B 1 A OP gt V 1 I 0", false),
        ],
        inputs: &[
            ("1, 0", "0=1,1=0"), ("2, 5", "0=2,1=5"), ("1, -5", "0=1,1=-5"),
            ("0, 0", "0=0,1=0"), ("-1, 5", "0=-1,1=5"),
        ],
    },
    EnsuresCase {
        function: "f(d as int) out as int
    @
{
    if d > 0 { return d; }
    1
}
show(d as int) {",
        before: "out as int = f(d);",
        result: PLAIN,
        places: "int {d}",
        requires: "-",
        exits: "G OP gt V 0 I 0 R VAL V 0 ; G B 1 R VAL I 1",
        clauses: &[
            ("out > 0", "T 0 9 OP gt V 9 I 0", true),
            ("out >= d", "T 0 9 OP ge V 9 V 0", true),
            ("out != 7", "T 0 9 OP ne V 9 I 7", false),
            ("out == d", "T 0 9 OP eq V 9 V 0", false),
        ],
        inputs: &[("-3", "0=-3"), ("0", "0=0"), ("7", "0=7")],
    },
    EnsuresCase {
        function: "struct P { n as mut int; }
f(p as MutRef<P>, k as ~int) out as ~int
    @
{
    ~{ p::n = 1; }
    ~{ p::n = 2; }
    p::n = 7;
    v as int = k.or_return();
    v
}
show(has as bool) {",
        before: "p as mut P = P { n = 0 }; r as MutRef<P> = p.mut_ref(); out as ~int = f(r, k);",
        result: OPTIONAL,
        places: "int {p::n},bool {has}",
        requires: "-",
        exits: "G V 1 W 0 I 7 U 0 I 2 U 0 I 1 R SOME VAL I 5 ; G B 1 W 0 I 7 U 0 I 2 U 0 I 1 R EMPTY",
        clauses: &[
            ("match out { _v as int => p::n == 7, ~ => p::n == 1 }",
                "T 1 9 OP eq V 0 I 7 A OP eq V 0 I 1", true),
            ("p::n > 0", "ANY OP gt V 0 I 0", true),
            ("p::n == 7", "ANY OP eq V 0 I 7", false),
            ("match out { _v as int => true, ~ => p::n == 2 }", "T 1 9 B 1 A OP eq V 0 I 2", false),
        ],
        inputs: &[("true", "0=0,1=true"), ("false", "0=0,1=false")],
    },
    EnsuresCase {
        function: "f(xs as MutRef<List<int>>, k as ~int) out as ~int
    @
{
    xs.push~(5);
    v as int = k.or_return();
    v
}
show(has as bool, one as bool) {",
        before: "xs as mut List<int> = []; if one { xs.push(1); }
    r as MutRef<List<int>> = xs.mut_ref(); out as ~int = f(r, k);",
        result: OPTIONAL,
        places: "int {xs.len()},bool {has}",
        requires: "-",
        exits: "G V 1 W 0 OP add64 V 0 I 1 U 0 OP sub64 V 0 I 1 R SOME VAL I 5 ; \
                G B 1 W 0 OP add64 V 0 I 1 U 0 OP sub64 V 0 I 1 R EMPTY",
        clauses: &[
            ("match out { _v as int => 0 < xs.len(), ~ => true }", "T 1 9 OP lt I 0 V 0 A B 1", true),
            ("xs.len() > 0", "ANY OP gt V 0 I 0", false),
        ],
        inputs: &[
            ("true, false", "0=0,1=true"), ("false, false", "0=0,1=false"),
            ("true, true", "0=1,1=true"), ("false, true", "0=1,1=false"),
        ],
    },
    EnsuresCase {
        function: "f(m as MutRef<Map<int, int>>, k as ~int) out as ~int
    @
{
    m.put~(4, 5);
    v as int = k.or_return();
    v
}
show(has as bool, one as bool) {",
        before: "m as mut Map<int, int> = Map(); if one { m.put(4, 1); }
    r as MutRef<Map<int, int>> = m.mut_ref(); out as ~int = f(r, k); there as mut bool = false; if m.has(4) { there = true; }",
        result: OPTIONAL,
        places: "bool {there},bool {has}",
        requires: "-",
        exits: "G V 1 W 3 V 0 W 0 B 1 U 0 V 3 R SOME VAL I 5 ; \
                G B 1 W 3 V 0 W 0 B 1 U 0 V 3 R EMPTY",
        clauses: &[
            ("match out { _v as int => m.has(4), ~ => true }", "T 1 9 V 0 A B 1", true),
            ("m.has(4)", "ANY V 0", false),
        ],
        inputs: &[
            ("true, false", "0=false,1=true"), ("false, false", "0=false,1=false"),
            ("true, true", "0=true,1=true"), ("false, true", "0=true,1=false"),
        ],
    },
    EnsuresCase {
        function: "struct P { n as mut int; }
f(p as MutRef<P>, k as int) out as ~(~int) requires k < 9
    @
{
    ~{ p::n = 1; }
    p::n = 7;
    if k > 1 { some as ~int = k; return some; }
    if k == 1 { no as ~int = k.when { |_v| false }; return no; }
    xs as List<~int> = [];
    return xs.first();
}
show(k as int) {",
        before: "p as mut P = P { n = 0 }; r as MutRef<P> = p.mut_ref(); out as ~(~int) = f(r, k);",
        result: LAYERS,
        places: "int {p::n},int {k}",
        requires: "OP lt V 1 I 9",
        exits: "G OP gt V 1 I 1 W 0 I 7 U 0 I 1 R SOME SOME VAL V 1 ; \
                G OP eq V 1 I 1 W 0 I 7 U 0 I 1 R SOME EMPTY ; \
                G B 1 W 0 I 7 U 0 I 1 R EMPTY",
        clauses: &[
            ("match out { _v as int => k > 1, _w as ~int => k == 1, ~ => k < 1 }",
                "T 2 9 OP gt V 1 I 1 T 1 9 OP eq V 1 I 1 A OP lt V 1 I 1", true),
            // An empty inner layer is no absence: nothing is rolled back.
            ("match out { _v as int => p::n == 7, _w as ~int => p::n == 7, ~ => p::n == 1 }",
                "T 2 9 OP eq V 0 I 7 T 1 9 OP eq V 0 I 7 A OP eq V 0 I 1", true),
            ("match out { _v as int => true, _w as ~int => false, ~ => true }",
                "T 2 9 B 1 T 1 9 B 0 A B 1", false),
            ("match out { _v as int => true, _w as ~int => true, ~ => p::n == 7 }",
                "T 2 9 B 1 T 1 9 B 1 A OP eq V 0 I 7", false),
        ],
        inputs: &[("3", "0=0,1=3"), ("1", "0=0,1=1"), ("0", "0=0,1=0"), ("9", "0=0,1=9")],
    },
    EnsuresCase {
        function: "f(d as int) out as int requires 10 / d > 0
    @
{
    return 1;
}
show(d as int) {",
        before: "out as int = f(d);",
        result: PLAIN,
        places: "int {d}",
        requires: "OP gt OP tdiv64 I 10 V 0 I 0",
        exits: "G B 1 R VAL I 1",
        clauses: &[("out > 0", "T 0 9 OP gt V 9 I 0", true)],
        inputs: &[("0", "0=0"), ("1", "0=1")],
    },
];

/// Runs functions with postconditions in the VM and asks the model for the same
/// outcome, places, and answer of the clause. A proved clause is true after every
/// return, a refused one is false after some return, and erasing changes nothing.
fn ensures_cases(cases: &mut FrontEndCases) -> Result<(), Failure> {
    for case in ENSURES {
        for (clause, wire, proved) in case.clauses {
            let asked = clause
                .replace("0 < xs.len()", "xs.len() > 0")
                .replace("m.has(4)", "there");
            let source = |contract: &str, calls: &str| {
                let has = if case.before.contains("r, k)") && case.places.contains("{has}") {
                    MAYBE
                } else {
                    ""
                };
                format!(
                    "use std::io;\n{}\n    {has}\n    {}\n    {}\n    io::print(\"{}\");\n    \
                     held as bool = {asked};\n    io::print(\"{{held}}\");\n}}\nmain() {{ {calls}}}\n",
                    case.function.replace('@', contract), case.before, case.result, case.places,
                )
            };
            let mut all_calls = String::new();
            for (args, _) in case.inputs {
                write!(all_calls, "show({args}); ")?;
            }
            let written = source(&format!("ensures {clause}"), &all_calls);
            let with = Ensured::new(&written)?;
            if with.proved != *proved {
                return Err(format!("`{clause}`: proved = {}\n{written}", with.proved).into());
            }
            let mut always = true;
            for (args, env) in case.inputs {
                let calls = format!("show({args});");
                let with_src = source(&format!("ensures {clause}"), &calls);
                let bare_src = source("", &calls).replace(") out as ", ") as ");
                let with_outcome = Ensured::new(&with_src)?.run()?;
                let bare_outcome = Ensured::new(&bare_src)?.run()?;
                if *proved && with_outcome != bare_outcome {
                    return Err(format!("the clause changes the run\n{with_src}").into());
                }
                let query = format!(
                    "UC CALL {env} | {} | {} | {wire}",
                    case.requires, case.exits
                );
                match bare_outcome {
                    RunOutcome::Unmet => {
                        cases.cases.push((query, "unmet".into(), written.clone()));
                    }
                    RunOutcome::Fault => {
                        cases.cases.push((query, "fault".into(), written.clone()));
                    }
                    RunOutcome::Normal(lines) => {
                        let [outcome, places, held] = lines.as_slice() else {
                            return Err(format!("unexpected output {lines:?}\n{with_src}").into());
                        };
                        let outcome = match outcome.as_str().split_once("empty R") {
                            Some(("", _)) => "empty",
                            _ => outcome.as_str(),
                        };
                        let held = held.as_str() == "true";
                        always &= held;
                        cases.cases.push((
                            query,
                            format!(
                                "{outcome} / {} / {}",
                                places.as_str().replace("true", "1").replace("false", "0"),
                                u8::from(held)
                            ),
                            with_src,
                        ));
                    }
                }
            }
            if always != *proved {
                return Err(format!("`{clause}` holds on every return: {always}\n{written}").into());
            }
        }
    }
    Ok(())
}

/// Compares the life of a learned fact with the model: R3 uses it until the place
/// it reads is written, and dividing by the place traps where it became false.
fn learned_fact_cases(cases: &mut FrontEndCases) -> Result<(), Failure> {
    for (writes, wire) in [
        ("", "-"),
        ("a::m = z;", "1=0"),
        // R3 tells apart only the fields of one record. A write to another record may
        // reach `a.n` too, so the wire also writes the old value of `a.n` back.
        ("b::m = z;", "3=0,0=3"),
        ("a::m = z; b::m = z;", "1=0,3=0,0=3"),
        ("b::n = z;", "2=0,0=3"),
        ("a::n = z;", "0=0"),
        ("a::n = z; a::m = z;", "0=0,1=0"),
        ("b::n = z; a::n = z + 5;", "2=0,0=3,0=5"),
    ] {
        let src = format!(
            "use std::io;
struct P {{ n as mut int; m as mut int; }}
set(p as MutRef<P>) ensures p::n != 0 {{
    if p::n == 0 {{ p::n = 3; }}
}}
caller(z as int) as int {{
    a as mut P = P {{ n = z, m = 1 }};
    b as mut P = P {{ n = 1, m = 1 }};
    r as MutRef<P> = a.mut_ref();
    set(r);
    {writes}
    return 6 / a::n;
}}
main() {{ io::print(\"{{caller(0)}}\"); }}
"
        );
        let checked = Ensured::new(&src)?;
        // The division is the last guard; the others belong to the writes.
        let guards = checked.guards("caller")?;
        let (Some(&used), true) = (guards.last(), checked.proved) else {
            return Err(format!("no guard or no proof\n{src}").into());
        };
        let ended = checked.run()?.ended();
        cases.cases.push((
            format!("UC FACT 0=3,1=1,2=1,3=1 | ANY OP ne V 0 I 0 | {wire}"),
            format!("{} {}", u8::from(used), u8::from(ended)),
            src,
        ));
    }
    Ok(())
}

/// A learned `m.has(4)` fact is lost after `remove`, even when another key
/// was removed and the membership itself still holds.
fn map_remove_fact_cases(cases: &mut FrontEndCases) -> Result<(), Failure> {
    for (writes, wire) in [
        ("", "-"),
        ("m.remove(4)~;", "0=0"),
        ("m.remove(5)~;", "0=1"),
        ("n = n + 1;", "1=2"),
    ] {
        let src = format!(
            "use std::io;
slot(m as MutRef<Map<int, int>>) ensures m.has(4) {{
    m.put(4, 5);
}}
caller(n as mut int) as int {{
    m as mut Map<int, int> = Map();
    r as MutRef<Map<int, int>> = m.mut_ref();
    slot(r);
    {writes}
    return m[4];
}}
main() {{ io::print(\"{{caller(0)}}\"); }}
"
        );
        let checked = Ensured::new(&src)?;
        if !checked.proved {
            return Err(format!("the clause is not proved\n{src}").into());
        }
        let guards = checked.guards("caller")?;
        let [used] = guards[..] else {
            return Err(format!("expected one guard, found {guards:?}\n{src}").into());
        };
        let ended = checked.run()?.ended();
        let env = if wire == "1=2" { "0=1,1=1" } else { "0=1" };
        cases.cases.push((
            format!("UC FACT {env} | ANY OP ne V 0 I 0 | {wire}"),
            format!("{} {}", u8::from(used), u8::from(ended)),
            src,
        ));
    }
    Ok(())
}

/// Walking a map with `for k[, v] in view` records `WithinMap(k, view)` for a
/// scalar key; any write drops it, and owning keys stay conservative.
fn for_map_fact_cases(cases: &mut FrontEndCases) -> Result<(), Failure> {
    for (binders, key_ty, key_lit, write, wire, expected) in [
        ("k", "int", "1", false, "-", "1 1"),
        ("k, v", "int", "1", false, "-", "1 1"),
        ("k", "int", "1", true, "0=1", "0 1"),
        ("k, v", "int", "1", true, "0=1", "0 1"),
        ("k", "string", "\"a\"", false, "0=1", "0 1"),
    ] {
        let value = if binders.contains(',') { " + v" } else { "" };
        let write_stmt = if write { "other.put(0, 0);" } else { "" };
        let source = format!(
            "use std::io;
walk(view as Ref<Map<{key_ty}, int>>) as int {{
    other as mut Map<int, int> = Map();
    total as mut int = 0;
    for {binders} in view {{
        {write_stmt}
        total = total + view[k]{value};
    }}
    return total;
}}
main() {{
    m as mut Map<{key_ty}, int> = Map();
    m.put({key_lit}, 10);
    view as Ref<Map<{key_ty}, int>> = m.ref();
    io::print(\"{{walk(view)}}\");
}}
"
        );
        let checked = Ensured::new(&source)?;
        if !checked.proved {
            return Err(format!("unexpected unproved state\n{source}").into());
        }
        let guards = checked.guards("walk")?;
        let [used] = guards[..] else {
            return Err(format!("expected one guard, found {guards:?}\n{source}").into());
        };
        let ended = checked.run()?.ended();
        let got = format!("{} {}", u8::from(used), u8::from(ended));
        if got != expected {
            return Err(format!("for map fact: got {got}, expected {expected}\n{source}").into());
        }
        cases.cases.push((
            format!("UC FACT 0=1 | ANY OP ne V 0 I 0 | {wire}"),
            expected.into(),
            source,
        ));
    }
    Ok(())
}

fn machine_layout_cases(cases: &mut FrontEndCases) -> Result<(), Failure> {
    let src = "
        struct Inner { flag as bool; n as i16; d as decimal; }
        struct Pair { a as i64; b as i8; c as f64; }
        struct Nested { p as Pair; inner as Inner; opt as ~Inner; ptr as List<int>; }
        enum Denied { bad }
        struct Answer { result as int ~ Denied; tail as i8; }
        main() {}
    ";
    let file = SourceFile::new(0, "<machine layout>", src);
    let mut sink = Sink::new();
    let program = fortis_parser::parse(Lexer::new(&file, &mut sink).tokenize(), &mut sink);
    if sink.has_errors() {
        return Err(fortis_diagnostics::render_files(&[file], sink.diagnostics()).into());
    }
    let layout = Layout::new(&program);
    let shapes = "R/bool,i16,dec;R/i64,i8,f64;R/rec:1,rec:0,opt(rec:0),handle;R/fallible:8,i8";
    for (fortis_ty, ml_kind) in [
        ("bool", "bool"),
        ("i8", "i8"),
        ("u16", "u16"),
        ("i32", "i32"),
        ("int", "i64"),
        ("i128", "i128"),
        ("f32", "f32"),
        ("f64", "f64"),
        ("decimal", "dec"),
        ("List<int>", "handle"),
        ("~bool", "opt(bool)"),
        ("~decimal", "opt(dec)"),
        ("~(~int)", "opt(opt(i64))"),
        ("Inner", "rec:0"),
        ("Pair", "rec:1"),
        ("Nested", "rec:2"),
        ("~Inner", "opt(rec:0)"),
    ] {
        let ty = layout.resolve(fortis_ty).ok_or_else(|| format!("missing {fortis_ty}"))?;
        let Size::Fixed(total) = layout.size_of(&ty) else {
            return Err(format!("expected fixed size for {fortis_ty}").into());
        };
        cases.cases.push((
            format!("ML SIZE {shapes} {ml_kind}"),
            total.to_string(),
            format!("Layout vs MachineLayout size {fortis_ty}"),
        ));
    }
    for (name, id) in [("Inner", 0usize), ("Pair", 1), ("Nested", 2), ("Answer", 3)] {
        let ty = layout.resolve(name).ok_or_else(|| format!("missing {name}"))?;
        let Size::Fixed(total) = layout.size_of(&ty) else {
            return Err(format!("expected fixed size for {name}").into());
        };
        let offsets = layout.offsets(&ty).ok_or_else(|| format!("missing offsets for {name}"))?;
        let off_vals: Vec<u64> = offsets.into_iter().map(|p| p.at).collect();
        cases.cases.push((
            format!("ML RECORD {shapes} {id}"),
            format!("{total} {}", csv(off_vals)),
            format!("Layout vs MachineLayout record {name}"),
        ));
    }
    Ok(())
}

fn match_result(program: &Program, errors: &[&Diagnostic]) -> Result<String, Failure> {
    let exhaustive = !errors.iter().any(|d| d.code == codes::E7001);
    let mut arm_spans: Vec<Span> = Vec::new();
    for f in &program.functions {
        if f.name == "probe" {
            for stmt in &f.body.statements {
                let expr = match stmt {
                    Stmt::Return(r) => r.value.as_ref(),
                    Stmt::Expr(e) => Some(e),
                    _ => None,
                };
                if let Some(expr) = expr
                    && let ExprKind::Match(m) = &expr.kind
                {
                    arm_spans = m.arms.iter().map(|a| a.span).collect();
                }
            }
        }
    }
    let first_dead = errors
        .iter()
        .filter(|d| d.code == codes::E7002)
        .filter_map(|d| d.span().and_then(|sp| arm_spans.iter().position(|a| *a == sp)))
        .min();
    let dead_str = first_dead.map_or_else(|| "-".into(), |i| i.to_string());
    Ok(format!("{} {dead_str}", digit(exhaustive)))
}

fn match_cases(cases: &mut FrontEndCases) -> Result<(), Failure> {
    let match_codes = &[codes::E7001, codes::E7002];

    for (arms_wire, arms_src) in [
        ("unit 0=rec(_) empty", "() => 1, ~Short { missing, .. } => missing, ~ => 0"),
        ("unit 0=rec(_)", "() => 1, ~Short { missing, .. } => missing"),
        ("unit fault empty", "() => 1, ~_ => 2, ~ => 0"),
        ("unit 0=rec(i:1) 0=rec(i:1) fault", "() => 1, ~Short { missing = 1 } => 2, ~Short { missing = 1 } => 3, ~_ => 0"),
    ] {
        let src = format!("
            struct Short {{ missing as int; }}
            probe(r as () ~ Short | ~) as int {{ return match r {{ {arms_src} }}; }}
            main() {{}}
        ");
        cases.snippet(format!("MC FALLIBLE 1 1 rec(inf);- {arms_wire}"),
            &src, match_codes, match_result)?;
    }
    for n in [2, 3, 4] {
        let src = format!("
            use std::io;
            const THREE as int = 1 + 2;
            probe(n as int) as int {{ return match n {{ THREE => 1, _ => 0 }}; }}
            main() {{ io::print(\"{{probe({n})}}\"); }}
        ");
        let (lines, ended) = program_lines(&src)?;
        if ended.is_err() || lines.len() != 1 {
            return Err(format!("constant pattern: {ended:?} {lines:?}").into());
        }
        cases.cases.push((format!("MC VALUE {n} 3"), lines.join(""), src));
    }

    for (arms_wire, arms_src) in [
        ("true false", "true => 1, false => 2"),
        ("true", "true => 1"),
        ("false", "false => 2"),
        ("_", "_ => 0"),
        ("true true false", "true => 1, true => 2, false => 3"),
        ("_ true", "_ => 0, true => 1"),
    ] {
        let src = format!("probe(b as bool) as int {{ return match b {{ {arms_src} }}; }} main() {{}}");
        cases.snippet(format!("MC CHECK bool {arms_wire}"), &src, match_codes, match_result)?;
    }

    let prelude = "
        struct Pair { x as bool; y as int; }
        enum Inner { x, y }
        enum BoolE { a(b as bool), b }
        enum RecE { a(p as Pair), b }
        enum MultiE { a(a as bool, b as bool), b }
        enum WrapE { w(i as Inner), empty }
    ";
    for (ty_lang, ty_wire, arms_wire, arms_src) in [
        ("BoolE", "enum(bool;-)", "v:0(true) v:0(false) v:1",
            "BoolE::a(true) => 1, BoolE::a(false) => 2, BoolE::b => 3"),
        ("BoolE", "enum(bool;-)", "v:0(true) v:1",
            "BoolE::a(true) => 1, BoolE::b => 3"),
        ("BoolE", "enum(bool;-)", "v:0(true) v:0(true) v:0(false) v:1",
            "BoolE::a(true) => 1, BoolE::a(true) => 2, BoolE::a(false) => 3, BoolE::b => 4"),
        ("BoolE", "enum(bool;-)", "v:0(_) v:0(true) v:1",
            "BoolE::a(_) => 1, BoolE::a(true) => 2, BoolE::b => 3"),
        ("BoolE", "enum(bool;-)", "v:0(_) v:1 v:1",
            "BoolE::a(_) => 1, BoolE::b => 2, BoolE::b => 3"),
        ("RecE", "enum(rec(bool,inf);-)", "v:0(rec(_,_)) v:1",
            "RecE::a(Pair { x, y }) => 1, RecE::b => 2"),
        ("RecE", "enum(rec(bool,inf);-)", "v:0(rec(true,_)) v:0(rec(false,_)) v:1",
            "RecE::a(Pair { x = true, y = _ }) => 1, RecE::a(Pair { x = false, y = _ }) => 2, RecE::b => 3"),
        ("RecE", "enum(rec(bool,inf);-)", "v:0(rec(true,_)) v:1",
            "RecE::a(Pair { x = true, y = _ }) => 1, RecE::b => 2"),
        ("MultiE", "enum(bool,bool;-)", "v:0(true,true) v:0(true,false) v:0(false,_) v:1",
            "MultiE::a(true, true) => 1, MultiE::a(true, false) => 2, MultiE::a(false, _) => 3, MultiE::b => 4"),
        ("MultiE", "enum(bool,bool;-)", "v:0(true,true) v:0(false,_) v:1",
            "MultiE::a(true, true) => 1, MultiE::a(false, _) => 3, MultiE::b => 4"),
        ("WrapE", "enum(enum(-;-);-)", "v:0(v:0) v:0(v:1) v:1",
            "WrapE::w(Inner::x) => 1, WrapE::w(Inner::y) => 2, WrapE::empty => 3"),
        ("WrapE", "enum(enum(-;-);-)", "v:0(v:0) v:1",
            "WrapE::w(Inner::x) => 1, WrapE::empty => 3"),
    ] {
        let src = format!(
            "{prelude}\nprobe(e as {ty_lang}) as int {{ return match e {{ {arms_src} }}; }} main() {{}}"
        );
        cases.snippet(format!("MC CHECK {ty_wire} {arms_wire}"), &src, match_codes, match_result)?;
    }

    let consts = "const MAX as int = 10;\nconst OTHER as int = 20;\n";
    for (arms_wire, arms_src) in [
        ("c:0 _", "MAX => 1, _ => 0"),
        ("c:0 c:0 _", "MAX => 1, MAX => 2, _ => 0"),
        ("c:0 c:1 _", "MAX => 1, OTHER => 2, _ => 0"),
        ("i:1 i:1 _", "1 => 1, 1 => 2, _ => 0"),
        ("i:-5 i:-5 _", "-5 => 1, -5 => 2, _ => 0"),
        ("r:0..5 r:0..5 _", "0..5 => 1, 0..5 => 2, _ => 0"),
        ("r:0..5 _", "0..5 => 1, _ => 0"),
        ("r:0..5", "0..5 => 1"),
        ("c:0", "MAX => 1"),
    ] {
        let src = format!(
            "{consts}probe(n as int) as int {{ return match n {{ {arms_src} }}; }} main() {{}}"
        );
        cases.snippet(format!("MC CHECK inf {arms_wire}"), &src, match_codes, match_result)?;
    }
    Ok(())
}

fn unique_checker_codes(_: &Program, errors: &[&Diagnostic]) -> Result<String, Failure> {
    let mut codes: Vec<_> = errors.iter().map(|d| d.code.to_string()).collect();
    codes.sort_unstable();
    codes.dedup();
    Ok(csv(codes))
}

fn cells_cases(cases: &mut FrontEndCases) -> Result<(), Failure> {
    let cell_codes = &[
        codes::E4012, codes::E5005, codes::E5010, codes::E5013, codes::E5015,
        codes::E5018, codes::E5019, codes::E6001, codes::E6003, codes::E6006,
        codes::E6007, codes::E6009, codes::E6010, codes::E6012, codes::E6013,
    ];

    let base_cell = "use std::io;
    cell Worker {
        n as mut int = 0;
        mut state.hit(x as int) { state::n = state::n + x; }
        state.get() as int { return state::n; }
    }";
    for (query, src) in [
        (
            "CELL BOUNDARY local plain",
            format!("{base_cell}\nmain() {{ c as Cell<Worker> = create Worker(); c.post().hit(1); }}"),
        ),
        (
            "CELL BOUNDARY move plain",
            format!("{base_cell}\nmain() {{ c as Cell<Worker> = create Worker(); d as Cell<Worker> = c; d.post().hit(1); }}"),
        ),
        (
            "CELL BOUNDARY escape plain",
            format!("{base_cell}\nmain() {{ c as Cell<Worker> = create Worker(); xs as List<Cell<Worker>> = [c]; io::print(\"{{xs.len()}}\"); }}"),
        ),
        (
            "CELL BOUNDARY ref plain",
            format!("{base_cell}\nmain() {{ c as Cell<Worker> = create Worker(); r as Ref<Cell<Worker>> = c.ref(); io::print(\"{{0}}\"); }}"),
        ),
        (
            "CELL BOUNDARY field plain",
            format!("{base_cell}\nmain() {{ c as Cell<Worker> = create Worker(); io::print(\"{{c::n}}\"); }}"),
        ),
        (
            "CELL BOUNDARY local addr",
            "cell Peer { state.ping() {} }
             cell Worker { state.relay(a as Addr<Peer>) { a.post().ping(); } }
             main() { p as Cell<Peer> = create Peer(); w as Cell<Worker> = create Worker(); w.post().relay(&p); }".into(),
        ),
        (
            "CELL BOUNDARY local nocap",
            "use std::io;
             cell Worker { state.run(f as (int) as int (no_capture)) { io::print(\"{f(1)}\"); } }
             main() { w as Cell<Worker> = create Worker(); w.post().run((x as int) as int { x + 1 }); }".into(),
        ),
        (
            "CELL BOUNDARY local ref",
            "cell Worker { state.bad(r as Ref<int>) {} } main() {}".into(),
        ),
        (
            "CELL BOUNDARY local view",
            "cell Worker { state.bad(v as Span<int>) {} } main() {}".into(),
        ),
        (
            "CELL BOUNDARY local cap",
            "cell Worker { state.bad(f as (int) as int) {} } main() {}".into(),
        ),
        (
            "CELL BOUNDARY local movedfield",
            "cell Worker { xs as List<int> = [1]; state.take() as List<int> { return state::xs; } } main() {}".into(),
        ),
    ] {
        cases.snippet(query.into(), &src, cell_codes, unique_checker_codes)?;
    }

    for (query, src) in [
        (
            "CELL MESSAGE owner post void 0 1 1 1 1",
            format!("{base_cell}\nrun_ok() (conc, panic, wait, alloc) {{ c as Cell<Worker> = create Worker(); c.post().hit(1); }} main() {{}}"),
        ),
        (
            "CELL MESSAGE addr post void 0 1 1 0 0",
            format!("{base_cell}\nrun_ok(a as Addr<Worker>) (conc, panic) {{ a.post().hit(1); }} main() {{}}"),
        ),
        (
            "CELL MESSAGE addr post void 0 0 0 0 0",
            format!("{base_cell}\nrun_bad(a as Addr<Worker>) () {{ a.post().hit(1); }} main() {{}}"),
        ),
        (
            "CELL MESSAGE addr post void 0 0 0 0 0",
            format!("{base_cell}\nrun_bad(a as Addr<Worker>) () {{ match true {{ true => {{ a.post().hit(1); }}, false => {{}} }}; }} main() {{}}"),
        ),
        (
            "CELL MESSAGE owner drain void 0 1 1 1 0",
            format!("{base_cell}\nrun_ok() (conc, panic, wait, alloc) {{ c as Cell<Worker> = create Worker(); c.drain(); }} main() {{}}"),
        ),
        (
            "CELL MESSAGE addr drain void 0 1 1 1 0",
            format!("{base_cell}\nrun_bad(a as Addr<Worker>) (conc, panic, wait) {{ a.drain(); }} main() {{}}"),
        ),
        (
            "CELL MESSAGE addr ask answer 0 1 1 1 1",
            format!("{base_cell}\nrun_ok(a as Addr<Worker>) as int (conc, panic, wait, alloc) {{ return a.ask().get(); }} main() {{}}"),
        ),
        (
            "CELL MESSAGE addr ask answer 0 1 1 0 1",
            format!("{base_cell}\nrun_bad(a as Addr<Worker>) as int (conc, panic, alloc) {{ return a.ask().get(); }} main() {{}}"),
        ),
        (
            "CELL MESSAGE addr ask answer 0 1 1 1 0",
            format!("{base_cell}\nrun_bad(a as Addr<Worker>) as int (conc, panic, wait) {{ return a.ask().get(); }} main() {{}}"),
        ),
        (
            "CELL MESSAGE addr ask void 0 1 1 1 1",
            format!("{base_cell}\nrun_bad(a as Addr<Worker>) as int (conc, panic, wait, alloc) {{ return a.ask().hit(1); }} main() {{}}"),
        ),
        (
            "CELL MESSAGE addr post answer 0 1 1 0 0",
            format!("{base_cell}\nrun_bad(a as Addr<Worker>) (conc, panic) {{ a.post().get(); }} main() {{}}"),
        ),
        (
            "CELL MESSAGE addr post missing 0 1 1 0 0",
            format!("{base_cell}\nrun_bad(a as Addr<Worker>) (conc, panic) {{ a.post().nope(); }} main() {{}}"),
        ),
        (
            "CELL MESSAGE addr emit void 0 1 1 0 0",
            format!("{base_cell}\nrun_bad(a as Addr<Worker>) (conc, panic) {{ emit a.hit(1); }} main() {{}}"),
        ),
        (
            "CELL MESSAGE addr emit void 0 1 1 0 1",
            format!("{base_cell}\nrun_bad(a as Addr<Worker>) (conc, panic, alloc) {{ emit a.hit(1); }} main() {{}}"),
        ),
    ] {
        cases.snippet(query.into(), &src, cell_codes, unique_checker_codes)?;
    }

    let log_cell = "use std::io;
    cell Log {
        n as mut int = 0;
        mut state.hit() { state::n = state::n + 1; }
        state.say() { io::print(\"ok\"); }
    }";
    for (query, src) in [
        (
            "CELL ATOMIC 0 0 0 0 0 0 0",
            "struct S { n as int = 0; atomic state.bad() {} } main() {}".into(),
        ),
        (
            "CELL ATOMIC 1 1 0 0 0 0 0",
            format!("{base_cell}\ncell Caller {{ atomic state.t(a as Addr<Worker>) as ~int {{ return a.ask().get(); }} }} main() {{}}"),
        ),
        (
            "CELL ATOMIC 1 0 1 0 0 0 0",
            format!("{log_cell}\ncell Caller {{ atomic state.t(a as Addr<Log>) as ~int {{ a.post().hit(); return 1; }} }} main() {{}}"),
        ),
        (
            "CELL ATOMIC 1 0 1 0 0 0 0",
            format!("{log_cell}\ncell Caller {{ atomic state.t(a as Addr<Log>) as ~int {{ match true {{ true => {{ a.post().hit(); }}, false => {{}} }}; return 1; }} }} main() {{}}"),
        ),
        (
            "CELL ATOMIC 1 0 0 0 0 0 1",
            format!("{log_cell}\ncell Caller {{ atomic state.t(a as Addr<Log>) as ~int {{ emit a.say(); return 1; }} }} main() {{}}"),
        ),
        (
            "CELL ATOMIC 1 0 0 0 0 0 1",
            format!("{log_cell}\ncell Caller {{ atomic state.t(a as Addr<Log>) as ~int {{ match true {{ true => {{ emit a.say(); }}, false => {{}} }}; return 1; }} }} main() {{}}"),
        ),
        (
            "CELL ATOMIC 1 0 0 0 1 0 0",
            "use std::io;
             cell Caller { atomic state.t() as ~int { io::print(\"{1}\"); return 1; } } main() {}".into(),
        ),
    ] {
        cases.snippet(query.into(), &src, cell_codes, unique_checker_codes)?;
    }
    for (tag, payload, exit) in [
        ("commit", "4", "return 4;"),
        ("empty", "-", "return ~;"),
        ("fault", "7", "return ~Denied { code = 7 };"),
        ("trap", "1002", "return 1 / zero;"),
    ] {
        let src = format!("
            use std::io;
            struct Denied {{ code as int; }}
            cell Mail {{
                n as mut int = 0;
                mut state.add(x as int) {{ state::n = state::n + x; }}
                state.read() as int {{ return state::n; }}
            }}
            cell Counter {{
                n as mut int = 0;
                atomic mut state.turn(mail as Addr<Mail>, zero as int) as int ~ Denied | ~ {{
                    old as int = state::n;
                    state::n = 1;
                    ~{{ state::n = old; }}
                    emit mail.add(3);
                    {exit}
                }}
                state.read() as int {{ return state::n; }}
            }}
            main() {{
                mail as Cell<Mail> = create Mail();
                counter as Cell<Counter> = create Counter();
                result as int ~ Denied | ~ = counter.ask().turn(&mail, 0);
                text as string = match result {{
                    x as int => \"commit {{x}}\",
                    ~e as Denied => \"fault {{e::code}}\",
                    ~ => \"empty\",
                }};
                io::print(\"{{text}}\");
                io::print(\"{{counter.ask().read()}}\");
                io::print(\"{{mail.ask().read()}}\");
            }}
        ");
        let (lines, ended) = program_lines(&src)?;
        let answer = match ended {
            Ok(_) => lines.join(" "),
            Err(fortis_interp::Escape::Fault(fault)) if lines.is_empty() => {
                let reason = fault.reason().ok_or("atomic turn stopped without a trap code")?;
                format!("trap {}", reason.code())
            }
            _ => return Err(format!("atomic turn: {ended:?} {lines:?}").into()),
        };
        cases.cases.push((format!("CELL TURN 0 1 3 {tag} {payload}"), answer, src));
    }
    Ok(())
}

fn const_spec_cases(cases: &mut FrontEndCases) -> Result<(), Failure> {
    let requires = "ok() as ~int (pure) { return 1; }\n\
                    f() as ~int (pure) requires LIMIT > 0 { return 1; }";
    let requires_const = "const ANSWER as ~int = match true { true => ok(), false => f() };";
    let method = "struct Box {
                      value as int;
                      state.get() as int (pure) { if false { return LIMIT; } return state::value; }
                  }
                  read(box as Box) as int (pure) { return box.get(); }";
    let method_const = "const ANSWER as int = read(Box { value = 1 });";
    let limit = "const LIMIT as int = 7;";
    for (model, source) in [
        ("1 0 0 0", "const BASE as int = 3; const ANSWER as int = BASE; main() {}".into()),
        ("0 1 0 0", "const ANSWER as int = BASE; const BASE as int = 3; main() {}".into()),
        ("0 0 0 0", "const ANSWER as int = ANSWER; main() {}".into()),
        ("0 - 1 0", "read() as int { return 1; } const ANSWER as int = read(); main() {}".into()),
        ("1 0 0 0", format!("{requires}\n{limit}\n{requires_const}\nmain() {{}}")),
        ("0 1 0 0", format!("{requires}\n{requires_const}\n{limit}\nmain() {{}}")),
        ("1 0 0 0", format!("{method}\n{limit}\n{method_const}\nmain() {{}}")),
        ("0 1 0 0", format!("{method}\n{method_const}\n{limit}\nmain() {{}}")),
    ] {
        cases.snippet(format!("CS CONST {model}"), &source, &[codes::E9007, codes::E9008], checker_codes)?;
    }

    for field_default in [false, true] {
        for (prior, next) in [(254, 254), (255, 255), (256, 256), (256, 0)] {
            let mut source = String::new();
            writeln!(source, "use std::io;")?;
            for index in 0..prior.max(next + 1) {
                writeln!(source, "value{index}<T>(x as T) as int {{ return 1; }}")?;
            }
            if field_default {
                writeln!(source, "struct Box {{ value as int = value{next}(1); }}")?;
            }
            writeln!(source, "main() {{")?;
            for index in 0..prior {
                writeln!(source, "    io::print(\"{{value{index}(1)}}\");")?;
            }
            if !field_default {
                writeln!(source, "    io::print(\"{{value{next}(1)}}\");")?;
            }
            writeln!(source, "}}")?;
            cases.snippet(format!("CS STEP {prior} {prior} {next}"), &source, &[codes::E4043], checker_codes)?;
        }
    }

    for (vis, modifier) in [("private", "private "), ("unspecified", ""), ("public", "public ")] {
        let decl = format!(
            "public struct Box {{ {modifier}value as int = 9; }}\n\
             public fresh() as Box (pure) {{ return Box {{}}; }}"
        );
        let main = "use std::io;\nmain() { io::print(\"{fresh()::value}\"); }";
        let scenario = "scenario client { assert fresh()::value == 9; }";
        let entry_scenario = format!("{decl}\n{scenario}\nmain() {{}}");
        let imported_scenario = format!("{decl}\n{scenario}");
        let same = format!("{decl}\n{main}");
        for (site, entry, module) in [
            ("same", same.as_str(), None),
            ("entry-scenario", entry_scenario.as_str(), None),
            ("imported-scenario", "main() {}", Some(imported_scenario.as_str())),
            ("external", main, Some(decl.as_str())),
        ] {
            cases.snippet_with_module(
                format!("CS VIS field {vis} {site}"), entry, module, &[codes::E8003], checker_codes,
            )?;
        }
        let capture = format!("{modifier}const SECRET as int = 9;
            scenario client {{
                f as () as int = capture(SECRET) () as int {{ SECRET }};
                assert f() == 9;
            }}
            main() {{}}");
        cases.snippet(
            format!("CS VIS name {vis} entry-scenario"), &capture, &[codes::E8003],
            |program, errors| {
                let start = capture.find("capture(SECRET)").unwrap() + "capture(".len();
                if errors.iter().any(|d| d.span() != Some(Span::new(0, start as u32, (start + "SECRET".len()) as u32))) {
                    return Err("visibility diagnostic should point to the capture".into());
                }
                checker_codes(program, errors)
            },
        )?;
    }
    Ok(())
}

static NEXT_TEMP: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// Loads a program through the real module loader so the embedded standard
/// library is linked. The optional module is parsed as an extra imported file.
fn load_sources(
    src: &str,
    module: Option<&str>,
    sink: &mut Sink,
) -> Result<(Vec<SourceFile>, Program), Failure> {
    let id = NEXT_TEMP.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("fortis-diff-{}-{id}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).map_err(|err| format!("cannot create temp dir: {err}"))?;
    let entry = dir.join("entry.ft");
    fs::write(&entry, src).map_err(|err| format!("cannot write temp entry: {err}"))?;
    let (mut files, loaded) = fortis::load_path(&entry, sink);
    let _ = fs::remove_dir_all(&dir);
    let mut program = loaded.map_err(|_| "cannot assemble the program")?;
    if let Some(module) = module {
        let file_id = files.len() as u32;
        let file = SourceFile::new(file_id, "<module>", module);
        let tokens = Lexer::new(&file, sink).tokenize();
        let mut part = fortis_parser::parse(tokens, sink);
        files.push(file);
        program.functions.append(&mut part.functions);
        program.types.append(&mut part.types);
        program.enums.append(&mut part.enums);
        program.consts.append(&mut part.consts);
        program.tests.append(&mut part.tests);
        program.imported_files.push(file_id);
        fortis_tree::reassign_ids(&mut program);
    }
    Ok((files, program))
}

fn program_lines(
    src: &str,
) -> Result<(Vec<String>, Result<fortis_interp::Ended, fortis_interp::Escape>), Failure> {
    let mut sink = Sink::new();
    let (files, program) = load_sources(src, None, &mut sink)?;
    let checked = fortis_check::check_artifact(&program, &mut sink);
    if sink.has_errors() {
        return Err(
            fortis_diagnostics::render_files(&files, sink.diagnostics()).into(),
        );
    }
    let consts = fortis_interp::prepare_consts(
        &program,
        &checked,
        fortis_interp::CONST_BUDGET,
    )
    .map_err(|_| "cannot prepare the constants of the program")?;
    let mut lines = Vec::new();
    let ended = fortis_interp::run_prepared(
        &program,
        &checked,
        &consts,
        &mut lines,
    );
    Ok((lines, ended))
}

fn rollback_lines(src: &str) -> Result<Vec<String>, Failure> {
    let (lines, ended) = program_lines(src)?;
    if !matches!(ended, Ok(_)) {
        return Err(format!(
            "rollback frame program did not finish normally: {ended:?}\n{src}"
        )
        .into());
    }
    Ok(lines)
}

/// Answers and swaps of one sort. `answer` sees the places of a question and
/// the items as they stand.
fn sort_events<T: Copy>(
    mut items: Vec<T>,
    mut answer: impl FnMut(&[T], usize, usize) -> bool,
) -> (String, Vec<T>) {
    let mut state = fortis_runtime::sort::SortState::new(items.len());
    let mut events = Vec::new();
    let mut before = false;
    loop {
        let question = state.next(before, |a, m, b| {
            events.push(format!("{a}/{m}/{b}"));
            items[a..b].rotate_left(m - a);
        });
        let Some((x, y)) = question else { break };
        events.push(format!("{x}?{y}"));
        before = answer(&items, x, y);
    }
    let events = if events.is_empty() { "-".into() } else { events.join(";") };
    (events, items)
}

fn xorshift(state: &mut u64) -> u64 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    *state
}

fn sort_cases(cases: &mut FrontEndCases) -> Result<(), Failure> {
    let mut lists: Vec<Vec<i64>> = vec![vec![]];
    let mut from = 0;
    for _ in 0..5 {
        let to = lists.len();
        for at in from..to {
            for key in 0..3 {
                let mut list = lists[at].clone();
                list.push(key);
                lists.push(list);
            }
        }
        from = to;
    }
    let mut seed = 0x9e37_79b9_7f4a_7c15;
    for len in [6, 7, 8, 9, 13, 16, 17, 31, 32, 33, 64, 100, 127, 150] {
        for keys in [2, 5, 1000] {
            lists.push((0..len).map(|_| (xorshift(&mut seed) % keys) as i64 - 1).collect());
        }
        lists.push((0..len).collect());
        lists.push((0..len).rev().collect());
    }
    for keys in &lists {
        for order in ["asc", "desc"] {
            let items: Vec<_> = keys.iter().copied().zip(0usize..).collect();
            let mut expected = items.clone();
            expected.sort_by(|x, y| {
                let by_key = x.0.cmp(&y.0);
                if order == "asc" { by_key } else { by_key.reverse() }
            });
            let (events, sorted) = sort_events(items, |items, x, y| {
                let (x, y) = (items[x].0, items[y].0);
                if order == "asc" { x < y } else { x > y }
            });
            let query = format!("SO KEYS {order} {}", csv(keys));
            if sorted != expected {
                return Err(format!("{query}: not a stable sort: {sorted:?}").into());
            }
            let answer = format!("{events} {}", csv(sorted.iter().map(|item| item.1)));
            cases.cases.push((query, answer, String::new()));
        }
    }
    // Answers that no order gives: the questions and swaps must still agree.
    for len in 0..70usize {
        for round in 0..12 {
            let bits: Vec<bool> = (0..len * 12)
                .map(|_| match round {
                    0 => true,
                    1 => false,
                    _ => xorshift(&mut seed) & 1 == 1,
                })
                .collect();
            let mut left = bits.iter().copied();
            let (events, items) =
                sort_events((0..len).collect(), |_, _, _| left.next().unwrap_or(false));
            let bits: String = bits.iter().map(|&bit| if bit { '1' } else { '0' }).collect();
            let bits = if bits.is_empty() { "-".into() } else { bits };
            cases.cases.push((
                format!("SO ANSWERS {len} {bits}"),
                format!("{events} {}", csv(items)),
                String::new(),
            ));
        }
    }
    // Values with equal keys show in the result whether the program is stable.
    for len in 1..=40u64 {
        let keys: Vec<_> = (0..len).map(|_| (xorshift(&mut seed) % 60) as i64 - 20).collect();
        for (order, action) in [("asc", "sort"), ("desc", "sort_descending")] {
            let list = keys.iter().map(i64::to_string).collect::<Vec<_>>().join(", ");
            let src = format!(
                "use std::io;\nkey(x as int) as int (pure) {{\n    return x % 4;\n}}\n\
                 main() {{\n    xs as mut List<int> = [{list}];\n    \
                 xs.{action}[x](key(x));\n    io::print(\"{{xs}}\");\n}}\n"
            );
            let (mut lines, ended) = program_lines(&src)?;
            let last = lines.pop();
            let (Ok(_), Some(sorted)) = (&ended, last) else {
                return Err(format!("sort program stopped: {ended:?}\n{src}").into());
            };
            let sorted = sorted.trim_matches(['[', ']']).replace(' ', "");
            cases.cases.push((
                format!("SO PROGRAM {order} {}", csv(&keys)),
                sorted,
                src,
            ));
        }
    }
    Ok(())
}

const ACTION_FUNCTIONS: &str = "\
use std::io;
a(x as int) as bool (io, panic) {
    io::print(\"a{x}\");
    return x % 2 == 1;
}
b(x as int) as bool (io, panic) {
    io::print(\"b{x}\");
    return 12 / (x - 3) < 5;
}
c(x as int) as int (io, panic) {
    io::print(\"c{x}\");
    return x * 3 - 4;
}
d(x as int) as int (io, panic) {
    io::print(\"d{x}\");
    return 60 / (x - 1);
}
e(x as int) as int (io, panic) {
    io::print(\"e{x}\");
    return x % 2 * 4611686018427387904;
}
";

/// Runs chains of list actions whose conditions write lines and may stop the
/// program, and records the lines with the result or the stop code.
fn action_cases(cases: &mut FrontEndCases) -> Result<(), Failure> {
    let src = "
        use std::io;
        mark(seen as MutRef<List<int>>, x as int) as int {
            seen.push(x);
            return x * 10;
        }
        main() {
            xs as List<int> = [1, 2];
            first as mut List<int> = [];
            first_view as MutRef<List<int>> = first.mut_ref();
            fused as List<int> = xs.map[x](mark(first_view, x)).map[x](x + first_view.len());
            io::print(\"{fused}\");
            second as mut List<int> = [];
            second_view as MutRef<List<int>> = second.mut_ref();
            stage as List<int> = xs.map[x](mark(second_view, x));
            staged as List<int> = stage.map[x](x + second_view.len());
            io::print(\"{staged}\");
        }
    ";
    let (lines, ended) = program_lines(src)?;
    if ended.is_err() || lines.len() != 2 {
        return Err(format!("stateful actions: {ended:?} {lines:?}").into());
    }
    let answer = lines.iter().map(|line| line.trim_matches(['[', ']']).replace(' ', ""))
        .collect::<Vec<_>>().join(" ");
    cases.cases.push(("AC STATE 1,2".into(), answer, src.into()));

    let mut chains = vec![String::new()];
    for first in ['a', 'b', 'c', 'd'] {
        chains.push(first.into());
        for second in ['a', 'b', 'c', 'd'] {
            chains.push([first, second].iter().collect());
        }
    }
    chains.extend(["acb", "cda", "bdc"].map(String::from));
    let parts = std::thread::scope(|scope| {
        let threads: Vec<_> = chains
            .chunks(chains.len().div_ceil(4))
            .map(|part| scope.spawn(move || chain_cases(part)))
            .collect();
        threads.into_iter().map(|thread| thread.join().expect("action cases")).collect::<Vec<_>>()
    });
    for part in parts {
        cases.cases.extend(part?);
    }
    Ok(())
}

fn chain_cases(chains: &[String]) -> Result<Vec<(String, String, String)>, Failure> {
    let action = |name: char| if matches!(name, 'a' | 'b') { "keep" } else { "map" };
    let mut cases = Vec::new();
    let lists: [&[i64]; 7] =
        [&[], &[4], &[2, 5, 7], &[1, 2, 3], &[5, 4, -2, 9], &[7, 3, 5, 1], &[-1, -3, 8, 6, 11]];
    for stages in chains {
        for (last, functions) in [
            ("find", "ab"), ("any", "ab"), ("count", "ab"),
            ("keep", "ab"), ("map", "cd"), ("sum", "cde"),
        ] {
            for how in functions.chars() {
                for items in lists {
                    let list = items.iter().map(i64::to_string).collect::<Vec<_>>().join(", ");
                    let mut chain = String::from("xs");
                    for stage in stages.chars() {
                        write!(chain, ".{}[x]({stage}(x))", action(stage))?;
                    }
                    write!(chain, ".{last}[x]({how}(x))")?;
                    let got = match last {
                        "find" => format!(
                            "    got as ~int = {chain};\n    text as string = match got {{\n        \
                             v as int => \"{{v}}\",\n        ~ => \"none\",\n    }};\n    io::print(\"{{text}}\");"
                        ),
                        "keep" | "map" => {
                            format!("    got as List<int> = {chain};\n    io::print(\"{{got}}\");")
                        }
                        "any" => format!("    got as bool = {chain};\n    io::print(\"{{got}}\");"),
                        _ => format!("    got as int = {chain};\n    io::print(\"{{got}}\");"),
                    };
                    let src = format!(
                        "{ACTION_FUNCTIONS}main() {{\n    xs as List<int> = [{list}];\n{got}\n}}\n"
                    );
                    let query = format!(
                        "AC {} {last} {how} {}",
                        if stages.is_empty() { "-" } else { stages },
                        csv(items)
                    );
                    let (mut lines, ended) = program_lines(&src)?;
                    let result = match &ended {
                        Ok(_) => {
                            let text = lines.pop().ok_or("the program wrote no result")?;
                            match text.trim_matches(['[', ']']).replace(' ', "") {
                                text if text.is_empty() => "-".into(),
                                text => text,
                            }
                        }
                        Err(fortis_interp::Escape::Fault(fault)) => match fault.reason() {
                            Some(reason) => format!("stop{}", reason.code()),
                            None => return Err(format!("{query}: {ended:?}\n{src}").into()),
                        },
                        Err(_) => return Err(format!("{query}: {ended:?}\n{src}").into()),
                    };
                    cases.push((query, format!("{} {result}", csv(lines)), src));
                }
            }
        }
    }
    Ok(cases)
}

fn rollback_frame_expected(
    lines: &[String],
    probe_lists: &str,
    probe_maps: &str,
) -> Result<String, Failure> {
    let mut obs: Vec<String> = Vec::new();
    let mut lens: BTreeMap<u32, String> = BTreeMap::new();
    let mut values: BTreeMap<(u32, u32), String> = BTreeMap::new();
    let mut mark = "-".to_string();
    for line in lines {
        let fields: Vec<_> = line.split_ascii_whitespace().collect();
        match fields.as_slice() {
            ["OBS", n] => obs.push((*n).to_string()),
            ["LEN", id, n] => {
                let id: u32 = id.parse().map_err(|_| "bad LEN id")?;
                lens.insert(id, (*n).to_string());
            }
            ["MVAL", id, k, v] => {
                let id: u32 = id.parse().map_err(|_| "bad MVAL id")?;
                let k: u32 = k.parse().map_err(|_| "bad MVAL key")?;
                values.insert((id, k), (*v).to_string());
            }
            ["MARK", word] => mark = (*word).to_string(),
            _ => {
                return Err(format!(
                    "unexpected rollback frame output line: {line}"
                )
                .into());
            }
        }
    }
    let obs_out = if obs.is_empty() { "-".into() } else { obs.join(",") };
    let lists_out = if probe_lists == "-" {
        "-".into()
    } else {
        let mut out = Vec::new();
        for tok in probe_lists.split(',') {
            let id: u32 = tok.parse().map_err(|_| "bad probe list")?;
            out.push(lens.get(&id).cloned().ok_or("missing LEN line")?);
        }
        out.join(",")
    };
    let maps_out = if probe_maps == "-" {
        "-".into()
    } else {
        let mut out = Vec::new();
        for tok in probe_maps.split(',') {
            let (id, k) = tok.split_once(':').ok_or("bad probe map")?;
            let id: u32 = id.parse().map_err(|_| "bad probe map id")?;
            let k: u32 = k.parse().map_err(|_| "bad probe map key")?;
            out.push(
                values
                    .get(&(id, k))
                    .cloned()
                    .ok_or("missing MVAL line")?,
            );
        }
        out.join(",")
    };
    Ok(format!("{obs_out} | {lists_out} | {maps_out} | {mark}"))
}

#[allow(clippy::too_many_arguments)]
fn rb_case(
    cases: &mut FrontEndCases,
    script: &str,
    init: &str,
    probe_lists: &str,
    probe_maps: &str,
    src: &str,
) -> Result<(), Failure> {
    let lines = rollback_lines(src)?;
    let expected = rollback_frame_expected(&lines, probe_lists, probe_maps)?;
    let query = format!(
        "RB FRAMES {script} {init} {probe_lists} {probe_maps}"
    );
    cases.cases.push((query, expected, src.to_string()));
    Ok(())
}

fn rollback_frames_cases(cases: &mut FrontEndCases) -> Result<usize, Failure> {
    let before = cases.cases.len();
    for (aborted, exit) in [(false, "return 1;"), (true, "return ~;")] {
        let src = format!("use std::io;
            run(xs as MutRef<List<int>>, m as MutRef<Map<int, int>>) as ~int {{
                xs.push~(1);
                m.put~(1, 10);
                xs.push~(2);
                m.put~(1, 11);
                m.put~(2, 20);
                {exit}
            }}
            main() {{
                xs as mut List<int> = [0];
                m as mut Map<int, int> = Map();
                m.put(1, 5);
                xv as MutRef<List<int>> = xs.mut_ref();
                mv as MutRef<Map<int, int>> = m.mut_ref();
                _result as ~int = run(xv, mv);
                io::print(\"{{xs}}\");
                io::print(\"{{m.get(1).or(-999)}}\");
                io::print(\"{{m.get(2).or(-999)}}\");
            }}
        ");
        let lines = rollback_lines(&src)?;
        let [xs, first, second] = lines.as_slice() else {
            return Err(format!("unexpected rollback output: {lines:?}\n{src}").into());
        };
        let value = |v: &str| if v == "-999" { "-".to_string() } else { v.to_string() };
        let expected = format!("{} | {},{}", xs.trim_matches(['[', ']']).replace(' ', ""),
            value(first), value(second));
        cases.cases.push((format!(
            "RB RUN {} L:0=0;M:1:1=5 0 1:1,1:2 push:0:1 put:1:1:10 push:0:2 put:1:1:11 put:1:2:20",
            digit(aborted)
        ), expected, src));
    }
    for key in [1, 3] {
        for removes in [false, true] {
            for (write, value, inserts) in [
                ("view[KEY] = next(view, KEY, REMOVES);", 7, true),
                ("view[KEY] += next(view, KEY, REMOVES);", 12, false),
            ] {
                let src = format!("use std::io;
                    next(m as MutRef<Map<int, int>>, key as int, removes as bool) as int {{
                        if removes {{
                            m.remove(key)~;
                        }}
                        return 7;
                    }}
                    main() {{
                        m as mut Map<int, int> = Map();
                        m.put(1, 5);
                        m.put(2, 6);
                        view as MutRef<Map<int, int>> = m.mut_ref();
                        {}
                        io::print(\"{{m.get(1).or(-999)}}\");
                        io::print(\"{{m.get(2).or(-999)}}\");
                        io::print(\"{{m.get(3).or(-999)}}\");
                    }}
                ", write.replace("KEY", &key.to_string())
                    .replace("REMOVES", &removes.to_string()));
                let (lines, ended) = program_lines(&src)?;
                let expected = match ended {
                    Ok(_) => lines
                        .iter()
                        .map(|v| if v == "-999" { "-" } else { v.as_str() })
                        .collect::<Vec<_>>()
                        .join(","),
                    Err(fortis_interp::Escape::Fault(fault)) => {
                        let reason = fault.reason().ok_or("a fault without a reason")?;
                        format!("stop{}", reason.code())
                    }
                    Err(_) => return Err(format!("{ended:?}\n{src}").into()),
                };
                cases.cases.push((
                    format!("RB WRITE M:1:1=5;M:1:2=6 {} {key} {value} {} 1:1,1:2,1:3",
                        digit(removes), digit(inserts)),
                    expected,
                    src,
                ));
            }
        }
    }
    let mixed_epochs = "use std::io;
struct E { n as int; }
probe(xs as MutRef<List<int>>, m as MutRef<Map<int, int>>) as int ~ E {
    xs.push~(1);
    ~{ io::print(\"OBS {xs.len()}\"); }
    r as int = match {
        xs.push~(2);
        m.put~(1, 20);
        ~{ io::print(\"OBS {xs.len()}\"); }
        xs.push~(3);
        m.put~(2, 30);
        ~E { n = 1 }?;
    } {
        ~e as E => e::n,
    };
    xs.push~(4);
    m.put~(1, 40);
    return ~E { n = r };
}
main() {
    xs as mut List<int> = [0];
    m as mut Map<int, int> = Map();
    m.put(1, 5);
    xv as MutRef<List<int>> = xs.mut_ref();
    mv as MutRef<Map<int, int>> = m.mut_ref();
    _result as int ~ E = probe(xv, mv);
    io::print(\"LEN 0 {xs.len()}\");
    io::print(\"MVAL 1 1 {m.get(1).or(-999)}\");
    if m.has(2) { io::print(\"MVAL 1 2 {m.get(2).or(-999)}\"); }
    else { io::print(\"MVAL 1 2 -\"); }
}
";
    rb_case(cases,
        "E:0,P:0:1,O:0,E:0,P:0:2,M:1:1:20,O:0,P:0:3,M:1:2:30,X,P:0:4,M:1:1:40,F",
        "L:0=0;M:1:1=5", "0", "1:1,1:2", mixed_epochs)?;
    let root_list = "use std::io;
struct E { n as int; }
probe(xs as MutRef<List<int>>) as int ~ E {
    xs.push~(10);
    ~{ io::print(\"OBS {xs.len()}\"); }
    return ~E { n = 1 };
}
main() {
    xs as mut List<int> = [0];
    v as MutRef<List<int>> = xs.mut_ref();
    _r as int ~ E = probe(v);
    io::print(\"LEN 0 {xs.len()}\");
    io::print(\"MARK fault\");
}
";
    rb_case(
        cases,
        "E:0,P:0:10,O:0,T:fault,F",
        "L:0=0",
        "0",
        "-",
        root_list,
    )?;
    let local_abort = "use std::io;
struct E { n as int; }
probe(xs as MutRef<List<int>>) as int {
    r as int = match {
        xs.push~(1);
        ~{ io::print(\"OBS {xs.len()}\"); }
        ~E { n = 2 }?;
    } {
        ~e as E => { io::print(\"MARK caught\"); 7 },
    };
    return r;
}
main() {
    xs as mut List<int> = [0];
    v as MutRef<List<int>> = xs.mut_ref();
    _r as int = probe(v);
    io::print(\"LEN 0 {xs.len()}\");
}
";
    rb_case(
        cases,
        "E,E:0,P:0:1,O:0,X,T:caught",
        "L:0=0",
        "0",
        "-",
        local_abort,
    )?;
    let inner_commit_outer_abort = "use std::io;
struct E { n as int; }
probe(xs as MutRef<List<int>>) as int ~ E {
    xs.push~(1);
    ~{ io::print(\"OBS {xs.len()}\"); }
    r as int = match {
        xs.push~(2);
        if xs.len() == 999 {
            ~E { n = 8 }?;
        }
        5
    } {
        v as int => v,
        ~e as E => e::n,
    };
    return ~E { n = r };
}
main() {
    xs as mut List<int> = [0];
    v as MutRef<List<int>> = xs.mut_ref();
    _r as int ~ E = probe(v);
    io::print(\"LEN 0 {xs.len()}\");
    io::print(\"MARK fault\");
}
";
    rb_case(
        cases,
        "E:0,P:0:1,O:0,E,P:0:2,K,T:fault,F",
        "L:0=0",
        "0",
        "-",
        inner_commit_outer_abort,
    )?;
    let missed_arming = "use std::io;
struct E { n as int; }
probe(xs as MutRef<List<int>>) as int ~ E {
    r as int = match {
        xs.push~(5);
        if xs.len() == 999 {
            ~E { n = 8 }?;
        }
        5
    } {
        v as int => v,
        ~e as E => e::n,
    };
    return ~E { n = r };
}
main() {
    xs as mut List<int> = [0];
    v as MutRef<List<int>> = xs.mut_ref();
    _r as int ~ E = probe(v);
    io::print(\"LEN 0 {xs.len()}\");
    io::print(\"MARK fault\");
}
";
    rb_case(
        cases,
        "E,E:0,P:0:5,K,T:fault,F",
        "L:0=0",
        "0",
        "-",
        missed_arming,
    )?;
    let epochs_local = "use std::io;
struct E { n as int; }
probe(xs as MutRef<List<int>>) as int {
    r as int = match {
        xs.push~(1);
        ~{ io::print(\"OBS {xs.len()}\"); }
        xs.push~(2);
        ~{ io::print(\"OBS {xs.len()}\"); }
        ~E { n = 0 }?;
    } {
        ~e as E => { io::print(\"MARK caught\"); 0 },
    };
    return r;
}
main() {
    xs as mut List<int> = [0];
    v as MutRef<List<int>> = xs.mut_ref();
    _r as int = probe(v);
    io::print(\"LEN 0 {xs.len()}\");
}
";
    rb_case(
        cases,
        "E,E:0,P:0:1,O:0,P:0:2,O:0,X,T:caught",
        "L:0=0",
        "0",
        "-",
        epochs_local,
    )?;
    let repeated_push = "use std::io;
struct E { n as int; }
probe(xs as MutRef<List<int>>) as int ~ E {
    xs.push~(1);
    xs.push~(2);
    ~{ io::print(\"OBS {xs.len()}\"); }
    return ~E { n = 1 };
}
main() {
    xs as mut List<int> = [0];
    v as MutRef<List<int>> = xs.mut_ref();
    _r as int ~ E = probe(v);
    io::print(\"LEN 0 {xs.len()}\");
    io::print(\"MARK fault\");
}
";
    rb_case(
        cases,
        "E:0,P:0:1,P:0:2,O:0,T:fault,F",
        "L:0=0",
        "0",
        "-",
        repeated_push,
    )?;
    let witness = "use std::io;
struct E { n as int; }
probe(xs as MutRef<List<int>>) as int ~ E {
    r as int = match {
        xs.push~(10);
        ~{ io::print(\"OBS {xs.len()}\"); }
        if xs.len() == 999 {
            ~E { n = 8 }?;
        }
        a as int = match {
            xs.push~(20);
            ~{ io::print(\"OBS {xs.len()}\"); }
            if xs.len() == 999 {
                ~E { n = 8 }?;
            }
            b as int = match {
                xs.push~(30);
                ~{ io::print(\"OBS {xs.len()}\"); }
                if xs.len() == 999 {
                    ~E { n = 8 }?;
                }
                return ~E { n = 77 };
            } {
                ~e as E => e::n,
            };
            b
        } {
            v as int => v,
            ~e as E => e::n,
        };
        a
    } {
        v as int => v,
        ~e as E => e::n,
    };
    return r;
}
main() {
    xs as mut List<int> = [];
    v as MutRef<List<int>> = xs.mut_ref();
    _r as int ~ E = probe(v);
    io::print(\"LEN 0 {xs.len()}\");
    io::print(\"MARK fault\");
}
";
    rb_case(
        cases,
        "E,E:0,P:0:10,O:0,E,P:0:20,O:0,E,P:0:30,O:0,T:fault,F",
        "-",
        "0",
        "-",
        witness,
    )?;
    let map_root = "use std::io;
struct E { n as int; }
probe(m as MutRef<Map<int, int>>) as int ~ E {
    m.put~(1, 10);
    m.put~(2, 20);
    return ~E { n = 1 };
}
main() {
    m as mut Map<int, int> = Map();
    m.put(1, 5);
    v as MutRef<Map<int, int>> = m.mut_ref();
    _r as int ~ E = probe(v);
    g1 as int = m.get(1).or(-999);
    if g1 == -999 {
        io::print(\"MVAL 0 1 -\");
    } else {
        io::print(\"MVAL 0 1 {g1}\");
    }
    g2 as int = m.get(2).or(-999);
    if g2 == -999 {
        io::print(\"MVAL 0 2 -\");
    } else {
        io::print(\"MVAL 0 2 {g2}\");
    }
    io::print(\"MARK fault\");
}
";
    rb_case(
        cases,
        "E,M:0:1:10,M:0:2:20,T:fault,F",
        "M:0:1=5",
        "-",
        "0:1,0:2",
        map_root,
    )?;
    let map_commit = "use std::io;
struct E { n as int; }
probe(m as MutRef<Map<int, int>>) as int ~ E {
    r as int = match {
        m.put~(1, 10);
        if m.len() == 999 {
            ~E { n = 8 }?;
        }
        1
    } {
        v as int => v,
        ~e as E => e::n,
    };
    return ~E { n = r };
}
main() {
    m as mut Map<int, int> = Map();
    m.put(1, 5);
    v as MutRef<Map<int, int>> = m.mut_ref();
    _r as int ~ E = probe(v);
    g1 as int = m.get(1).or(-999);
    if g1 == -999 {
        io::print(\"MVAL 0 1 -\");
    } else {
        io::print(\"MVAL 0 1 {g1}\");
    }
    io::print(\"MARK fault\");
}
";
    rb_case(
        cases,
        "E,E,M:0:1:10,K,T:fault,F",
        "M:0:1=5",
        "-",
        "0:1",
        map_commit,
    )?;
    let map_abort = "use std::io;
struct E { n as int; }
probe(m as MutRef<Map<int, int>>) as int {
    r as int = match {
        m.put~(1, 10);
        ~E { n = 1 }?;
    } {
        ~e as E => { io::print(\"MARK caught\"); 2 },
    };
    return r;
}
main() {
    m as mut Map<int, int> = Map();
    m.put(1, 5);
    v as MutRef<Map<int, int>> = m.mut_ref();
    _r as int = probe(v);
    g1 as int = m.get(1).or(-999);
    if g1 == -999 {
        io::print(\"MVAL 0 1 -\");
    } else {
        io::print(\"MVAL 0 1 {g1}\");
    }
}
";
    rb_case(
        cases,
        "E,E,M:0:1:10,X,T:caught",
        "M:0:1=5",
        "-",
        "0:1",
        map_abort,
    )?;
    let unnamed = "use std::io;
probe(xs as MutRef<List<int>>) as ~int {
    xs.push~(3);
    ~{ io::print(\"OBS {xs.len()}\"); }
    return ~;
}
main() {
    xs as mut List<int> = [0];
    v as MutRef<List<int>> = xs.mut_ref();
    _r as ~int = probe(v);
    io::print(\"LEN 0 {xs.len()}\");
    io::print(\"MARK fault\");
}
";
    rb_case(
        cases,
        "E:0,P:0:3,O:0,T:fault,F",
        "L:0=0",
        "0",
        "-",
        unnamed,
    )?;
    let reentry = "use std::io;
struct E { n as int; }
probe(xs as MutRef<List<int>>, fail as bool) as int ~ E {
    r as int = match {
        xs.push~(1);
        ~{ io::print(\"OBS {xs.len()}\"); }
        if fail {
            ~E { n = 2 }?;
        }
        5
    } {
        v as int => v,
        ~e as E => e::n,
    };
    if fail {
        return ~E { n = 1 };
    }
    return r;
}
main() {
    xs as mut List<int> = [0];
    v as MutRef<List<int>> = xs.mut_ref();
    _r1 as int ~ E = probe(v, true);
    io::print(\"MARK caught\");
    _r2 as int ~ E = probe(v, false);
    io::print(\"LEN 0 {xs.len()}\");
    io::print(\"MARK reentry\");
}
";
    rb_case(
        cases,
        "E,E:0,P:0:1,O:0,X,T:caught,E:0,P:0:1,K,T:reentry",
        "L:0=0",
        "0",
        "-",
        reentry,
    )?;
    let unarmed_outer = "use std::io;
struct E { n as int; }
probe(xs as MutRef<List<int>>) as int ~ E {
    r as int = match {
        xs.push~(1);
        if xs.len() == 99 { ~?; }
        1
    } {
        x as int => x,
        ~ => 0,
    };
    m as int = match {
        xs.push~(5);
        if xs.len() == 99 { ~?; }
        1
    } {
        x as int => x,
        ~ => 0,
    };
    xs.push~(6);
    return ~E { n = r + m };
}
main() {
    xs as mut List<int> = [];
    v as MutRef<List<int>> = xs.mut_ref();
    _r as int ~ E = probe(v);
    io::print(\"LEN 0 {xs.len()}\");
    io::print(\"MARK fault\");
}
";
    rb_case(
        cases,
        "E:0,E,P:0:1,K,E,P:0:5,K,P:0:6,T:fault,F",
        "-",
        "0",
        "-",
        unarmed_outer,
    )?;
    let conditional_outer = "use std::io;
struct E { n as int; }
probe(xs as MutRef<List<int>>, cond as bool) as int ~ E {
    if cond {
        xs.push~(0);
    }
    r as int = match {
        xs.push~(1);
        if xs.len() == 99 { ~?; }
        1
    } {
        x as int => x,
        ~ => 0,
    };
    return ~E { n = r };
}
main() {
    xs as mut List<int> = [];
    v as MutRef<List<int>> = xs.mut_ref();
    _r as int ~ E = probe(v, COND);
    io::print(\"LEN 0 {xs.len()}\");
    io::print(\"MARK fault\");
}
";
    rb_case(
        cases,
        "E:0,P:0:0,E,P:0:1,K,T:fault,F",
        "-",
        "0",
        "-",
        &conditional_outer.replace("COND", "true"),
    )?;
    rb_case(
        cases,
        "E:0,E,P:0:1,K,T:fault,F",
        "-",
        "0",
        "-",
        &conditional_outer.replace("COND", "false"),
    )?;
    let nested_in_compensation = "use std::io;
struct E { n as int; }
probe(xs as MutRef<List<int>>) as int ~ E {
    ~{
        q as int = match {
            xs.push~(1);
            ~{ io::print(\"OBS {xs.len()}\"); }
            xs.push~(2);
            ~E { n = 3 }?;
        } {
            ~e as E => e::n,
        };
        if q != 3 { io::print(\"MARK bad\"); }
    }
    return ~E { n = 1 };
}
main() {
    xs as mut List<int> = [0];
    v as MutRef<List<int>> = xs.mut_ref();
    _r as int ~ E = probe(v);
    io::print(\"LEN 0 {xs.len()}\");
    io::print(\"MARK fault\");
}
";
    rb_case(
        cases,
        "E:0,P:0:1,O:0,P:0:2,X,T:fault,F",
        "L:0=0",
        "0",
        "-",
        nested_in_compensation,
    )?;
    let indexed_places = "use std::io;
struct E { n as int; }
probe(xs as MutRef<List<List<int>>>) as int ~ E {
    xs[0].push~(5);
    xs[1].push~(6);
    ~{ io::print(\"OBS {xs[0].len()}\"); }
    return ~E { n = 1 };
}
main() {
    xs as mut List<List<int>> = [[1], [2]];
    v as MutRef<List<List<int>>> = xs.mut_ref();
    _r as int ~ E = probe(v);
    io::print(\"LEN 0 {xs[0].len()}\");
    io::print(\"LEN 1 {xs[1].len()}\");
    io::print(\"MARK fault\");
}
";
    rb_case(
        cases,
        "E:0:1,P:0:5,P:1:6,O:0,T:fault,F",
        "L:0=1;L:1=2",
        "0,1",
        "-",
        indexed_places,
    )?;
    let shadowed_names = "use std::io;
struct E { n as int; }
probe(ys as MutRef<List<int>>) as int ~ E {
    r as int = match {
        shadow ys as mut List<int> = [7];
        ys.push~(1);
        ~{ io::print(\"OBS {ys.len()}\"); }
        ~?;
    } {
        ~ => 0,
    };
    ys.push~(5);
    return ~E { n = r };
}
main() {
    ys as mut List<int> = [0];
    v as MutRef<List<int>> = ys.mut_ref();
    _r as int ~ E = probe(v);
    io::print(\"LEN 1 {ys.len()}\");
    io::print(\"MARK fault\");
}
";
    rb_case(
        cases,
        "E:1,E:0,P:0:1,O:0,X,P:1:5,T:fault,F",
        "L:0=7;L:1=0",
        "1",
        "-",
        shadowed_names,
    )?;
    let multi_epoch_depth = "use std::io;
struct E { n as int; }
probe(xs as MutRef<List<int>>) as int ~ E {
    xs.push~(1);
    ~{ io::print(\"OBS {xs.len()}\"); }
    xs.push~(2);
    ~{ io::print(\"OBS {xs.len()}\"); }
    a as int = match {
        xs.push~(3);
        ~{ io::print(\"OBS {xs.len()}\"); }
        if xs.len() == 999 {
            ~E { n = 0 }?;
        }
        b as int = match {
            xs.push~(4);
            ~{ io::print(\"OBS {xs.len()}\"); }
            if xs.len() == 999 {
                ~E { n = 0 }?;
            }
            return ~E { n = 0 };
        } {
            ~e as E => e::n,
        };
        b
    } {
        v as int => v,
        ~e as E => e::n,
    };
    return ~E { n = a };
}
main() {
    xs as mut List<int> = [0];
    v as MutRef<List<int>> = xs.mut_ref();
    _r as int ~ E = probe(v);
    io::print(\"LEN 0 {xs.len()}\");
    io::print(\"MARK fault\");
}
";
    rb_case(
        cases,
        "E:0,P:0:1,O:0,P:0:2,O:0,E,P:0:3,O:0,E,P:0:4,O:0,T:fault,F",
        "L:0=0",
        "0",
        "-",
        multi_epoch_depth,
    )?;
    Ok(cases.cases.len() - before)
}

unsafe extern "C" {
    fn fortis_tree_find(
        tree: *const std::ffi::c_void,
        key: *const u8,
        stride: u64,
        cmp: unsafe extern "C" fn(*const u8, *const u8) -> i32,
    ) -> i64;
    fn fortis_tree_at(tree: *const std::ffi::c_void, rank: u64, stride: u64) -> *mut u8;
    fn fortis_tree_insert(tree: *mut std::ffi::c_void, rank: u64, stride: u64) -> *mut u8;
    fn fortis_tree_remove(tree: *mut std::ffi::c_void, rank: u64, stride: u64);
    fn fortis_tree_free(tree: *mut std::ffi::c_void);
}

#[repr(C)]
struct RawTree {
    len: u64,
    root: *mut std::ffi::c_void,
}

unsafe extern "C" fn cmp_tree_key(a: *const u8, b: *const u8) -> i32 {
    let a = unsafe { a.cast::<i64>().read_unaligned() };
    let b = unsafe { b.cast::<i64>().read_unaligned() };
    match a.cmp(&b) {
        Ordering::Less => -1,
        Ordering::Equal => 0,
        Ordering::Greater => 1,
    }
}

fn fortis_literal(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\0' => out.push_str("\\0"),
            ' '..='~' => out.push(c),
            other => {
                write!(out, "\\u{{{:x}}}", other as u32).unwrap();
            }
        }
    }
    out.push('"');
    out
}

fn program_reply(src: &str, what: &str) -> Result<Vec<String>, Failure> {
    let (lines, ended) = program_lines(src)?;
    if !matches!(ended, Ok(_)) {
        return Err(format!("{what} did not finish normally: {ended:?}\n{src}").into());
    }
    Ok(lines)
}

fn byte_lines_reply(lines: &[String]) -> String {
    if lines.is_empty() {
        return "-".into();
    }
    lines.iter().map(|line| {
        csv(line.as_bytes().iter().map(|&b| u32::from(b)))
    }).collect::<Vec<_>>().join(";")
}

fn prs_reply(query: &str) -> Result<String, Failure> {
    if query != "PRS RUN" {
        return Err(format!("invalid parse query: {query}").into());
    }
    let texts = [
        "", "+", "-", "0", "-0", "42", "-42", "+000101", "aF", "0x10", "1_2",
        " 1", "1\0", "9223372036854775807", "-9223372036854775808",
        "9223372036854775808", "-9223372036854775809",
        "18446744073709551615", "18446744073709551616", "z", "é",
    ];
    let radices = [10usize, 16, 2, 36, 1, 37];
    let mut src = String::from(
        "use std::parse;\n\
         si(v as ~int) as string { return match v { x as int => \"{x}\", ~ => \"none\" }; }\n\
         su(v as ~u64) as string { return match v { x as u64 => \"{x}\", ~ => \"none\" }; }\n\
         main() {\n",
    );
    let mut n = 0;
    for text in texts {
        let lit = fortis_literal(text);
        for &radix in &radices {
            writeln!(src, "    ri{n} as ~int = parse::int({lit}, {radix});").unwrap();
            writeln!(src, "    ru{n} as ~u64 = parse::u64({lit}, {radix});").unwrap();
            writeln!(src, "    std::io::print(\"I {{si(ri{n})}} U {{su(ru{n})}}\");").unwrap();
            n += 1;
        }
    }
    src.push_str("}\n");
    let lines = program_reply(&src, "parse program")?;
    Ok(lines.join(";"))
}

fn txt_reply(query: &str) -> Result<String, Failure> {
    if query != "TXT RUN" {
        return Err(format!("invalid text query: {query}").into());
    }
    let inputs = [
        "  Hello World  ",
        "\t A\u{a0}B \u{2003}",
        "",
        "\u{e9}\u{e9} \u{e9}",
        "   ",
        "abc",
        "a\u{2003}b",
        " \u{2028} x \u{2029} ",
    ];
    let mut src = String::from(
        "use std::text;\n\
         opt_n(v as ~int) as string { return match v { x as int => \"s{x}\", ~ => \"n\" }; }\n\
         opt_s(v as ~string) as string { return match v { x as string => \"s{x}\", ~ => \"n\" }; }\n\
         probe(t as Ref<string>) {\n\
             std::io::print(\"len {text::byte_len(t)}\");\n\
             std::io::print(\"trim {text::trim(t)}\");\n\
             std::io::print(\"l {text::trim_start(t)}\");\n\
             std::io::print(\"r {text::trim_end(t)}\");\n\
             std::io::print(\"find {opt_n(text::find(t, \" \"))} {opt_n(text::find(t, \"a\"))} {opt_n(text::find(t, \"\"))}\");\n\
             std::io::print(\"ends {text::starts_with(t, \"a\")} {text::ends_with(t, \" \")}\");\n\
             std::io::print(\"slice {opt_s(text::slice(t, 0, text::byte_len(t)))} {opt_s(text::slice(t, 1, 1))}\");\n\
             std::io::print(\"strip {opt_s(text::strip_prefix(t, \"a\"))} {opt_s(text::strip_suffix(t, \" \"))}\");\n\
             s1 as List<string> = text::split(t, \" \");\n\
             j1 as Ref<List<string>> = s1.ref();\n\
             std::io::print(\"split {text::join(j1, \",\")}\");\n\
             s2 as List<string> = text::split(t, \"a\");\n\
             j2 as Ref<List<string>> = s2.ref();\n\
             std::io::print(\"split0 {text::join(j2, \"|\")}\");\n\
             s3 as List<string> = text::split(t, \"\");\n\
             j3 as Ref<List<string>> = s3.ref();\n\
             std::io::print(\"join0 {text::join(j3, \",\")}\");\n\
             std::io::print(\"rep {text::replace(t, \"a\", \"xy\")}\");\n\
             std::io::print(\"rep0 {text::replace(t, \"\", \"_\")}\");\n\
         }\n\
         main() {\n",
    );
    for (i, text) in inputs.iter().enumerate() {
        writeln!(src, "    a{i} as string = {};", fortis_literal(text)).unwrap();
        writeln!(src, "    r{i} as Ref<string> = a{i}.ref();").unwrap();
        writeln!(src, "    probe(r{i});").unwrap();
    }
    src.push_str("}\n");
    let lines = program_reply(&src, "text program")?;
    Ok(byte_lines_reply(&lines))
}

fn pool_reply(query: &str) -> Result<String, Failure> {
    let fields: Vec<_> = query.split_ascii_whitespace().collect();
    if let ["POOL", "BITS", place, generation] = fields.as_slice() {
        let place: u64 = place.parse().map_err(|_| "invalid place")?;
        let generation: u64 = generation.parse().map_err(|_| "invalid generation")?;
        let bits = (place << 32) | generation;
        let high = bits >> 32;
        let low = bits & 4294967295;
        return Ok(format!("{bits} {high} {low}"));
    }
    if query != "POOL RUN" {
        return Err(format!("invalid pool query: {query}").into());
    }
    let src = "use std::pool;\n\
        struct Node { value as mut int; }\n\
        show(n as Ref<Node>) as int { return n::value; }\n\
        look(store as Ref<pool::Pool<Node>>, h as pool::Handle<Node>) as int {\n\
            return pool::inspect(store, h, show).or(-1);\n\
        }\n\
        main() {\n\
            p as mut pool::Pool<Node> = pool::Pool();\n\
            h1 as pool::Handle<Node> = p.insert(Node { value = 10 }).or_stop(\"i1\");\n\
            h2 as pool::Handle<Node> = p.insert(Node { value = 20 }).or_stop(\"i2\");\n\
            std::io::print(\"len {p.len()}\");\n\
            std::io::print(\"has1 {p.has(h1.duplicate())} {p.has(h2.duplicate())}\");\n\
            view1 as Ref<pool::Pool<Node>> = p.ref();\n\
            std::io::print(\"v1 {look(view1, h1.duplicate())}\");\n\
            std::io::print(\"v2 {look(view1, h2.duplicate())}\");\n\
            changed as bool = p.with_mut(h2.duplicate(), (n as MutRef<Node>) { n::value = 25; }).or(false);\n\
            std::io::print(\"edit {changed}\");\n\
            view2 as Ref<pool::Pool<Node>> = p.ref();\n\
            std::io::print(\"v2b {look(view2, h2.duplicate())}\");\n\
            removed as bool = p.remove(h1.duplicate()).or(false);\n\
            std::io::print(\"rm1 {removed}\");\n\
            std::io::print(\"len1 {p.len()}\");\n\
            std::io::print(\"has2 {p.has(h1.duplicate())} {p.has(h2.duplicate())}\");\n\
            view3 as Ref<pool::Pool<Node>> = p.ref();\n\
            std::io::print(\"old {look(view3, h1.duplicate())}\");\n\
            h3 as pool::Handle<Node> = p.insert(Node { value = 30 }).or_stop(\"i3\");\n\
            std::io::print(\"ins3 {h3 == h1} {h3 == h2}\");\n\
            view4 as Ref<pool::Pool<Node>> = p.ref();\n\
            std::io::print(\"v3 {look(view4, h3.duplicate())}\");\n\
            r2 as bool = p.remove(h2.duplicate()).or(false);\n\
            r3 as bool = p.remove(h3.duplicate()).or(false);\n\
            std::io::print(\"rm2 {r2} {r3}\");\n\
            std::io::print(\"len0 {p.len()}\");\n\
            q as mut pool::Pool<Node> = pool::Pool();\n\
            hq as pool::Handle<Node> = q.insert(Node { value = 99 }).or_stop(\"iq\");\n\
            std::io::print(\"qhas {q.has(h1.duplicate())} {q.has(h3.duplicate())}\");\n\
            std::io::print(\"qlen {q.len()}\");\n\
            qview as Ref<pool::Pool<Node>> = q.ref();\n\
            std::io::print(\"qv {look(qview, hq.duplicate())}\");\n\
        }\n";
    let lines = program_reply(src, "pool program")?;
    Ok(lines.join(";"))
}

fn parse_nat_list(s: &str) -> Result<Vec<u32>, Failure> {
    if s == "-" {
        return Ok(Vec::new());
    }
    s.split(',').map(|tok| {
        tok.parse::<u32>().map_err(|_| format!("invalid integer: {tok}").into())
    }).collect()
}

fn parse_bytes(s: &str) -> Result<Vec<u8>, Failure> {
    let numbers = parse_nat_list(s)?;
    numbers.into_iter().map(|n| {
        u8::try_from(n).map_err(|_| format!("byte out of range: {n}").into())
    }).collect()
}

fn line_reply(query: &str) -> Result<String, Failure> {
    let fields: Vec<_> = query.split_ascii_whitespace().collect();
    match fields.as_slice() {
        ["LN", "PUT", bytes] => {
            let bytes = parse_bytes(bytes)?;
            let mut sent: Vec<Vec<u8>> = Vec::new();
            let mut out = |data: &[u8]| {
                sent.push(data.to_vec());
                Ok(())
            };
            let mut room = std::mem::MaybeUninit::uninit();
            let line = fortis_trap::line::Line::open(
                &mut room,
                fortis_trap::line::Kind::Debug,
                b"",
                &mut out,
            )?.ok_or("line refused")?;
            line.put(&bytes, &mut out)?;
            line.close(&mut out)?;
            let mut all: Vec<u8> = sent.concat();
            if !all.starts_with(b": ") || all.last() != Some(&b'\n') {
                return Err(format!("unexpected escaped line: {all:?}").into());
            }
            all.drain(..2);
            all.pop();
            Ok(csv(all.into_iter().map(u32::from)))
        }
        ["LN", "WRITE", lengths] => {
            let lengths = parse_nat_list(lengths)?;
            let pieces: Vec<Vec<u8>> = lengths.iter().map(|n| vec![b'a'; *n as usize]).collect();
            let mut chunks: Vec<usize> = Vec::new();
            let mut out = |data: &[u8]| {
                chunks.push(data.len());
                Ok(())
            };
            let mut room = std::mem::MaybeUninit::uninit();
            let line = fortis_trap::line::Line::open(
                &mut room,
                fortis_trap::line::Kind::Write,
                b"",
                &mut out,
            )?.ok_or("line refused")?;
            for piece in &pieces {
                line.put(piece, &mut out)?;
            }
            line.close(&mut out)?;
            Ok(if chunks.is_empty() {
                "-".into()
            } else {
                chunks.iter().map(usize::to_string).collect::<Vec<_>>().join(",")
            })
        }
        _ => Err(format!("invalid line query: {query}").into()),
    }
}

const RING_VALUE_SNIPPETS: &[&str] = &[
    "struct Node { next as Node ~ Node; }\nmain() { }\n",
    "struct Box<T> { value as T; }\nstruct A { b as Box<Box<B>>; }\n\
     struct B { c as Box<Box<C>>; }\nstruct C { a as Box<Box<A>>; }\nmain() { }\n",
    "struct Box<T> { value as T; }\nstruct A { b as Box<Box<B>>; }\n\
     struct B { v as int; }\nmain() { }\n",
    "struct Box<T> { value as T; }\n\
     entity Node { next as ~Box<Box<Node>>; }\nmain() { }\n",
    "struct Link<T> { next as mut ~T; }\n\
     struct Node { value as int; link as mut Link<Node>; }\nmain() { }\n",
];

const RING_GROW_SNIPPETS: &[&str] = &[
    "entity N<T> { next as ~N<List<T>>; }\nmain() { }\n",
    "entity N<T> { next as ~N<T>; }\nmain() { }\n",
    "entity Swap<A, B> { next as ~Swap<B, List<A>>; }\nmain() { }\n",
    "struct Box<T> { value as T; }\nentity A<T> { b as ~Box<T>; }\nmain() { }\n",
    "entity A<T> { b as ~B<T>; }\nentity B<T> { a as ~A<T>; }\nmain() { }\n",
];

fn ring_has_code(src: &str, wanted: Code) -> Result<bool, Failure> {
    let mut sink = Sink::new();
    let (_files, program) = load_sources(src, None, &mut sink)?;
    if sink.has_errors() {
        return Err(format!("ring snippet parse failed: {:?}\n{src}", sink.diagnostics()).into());
    }
    fortis_check::check(&program, &mut sink);
    Ok(sink.diagnostics().iter().any(|d| {
        matches!(d.severity, Severity::Error) && d.code == wanted
    }))
}

fn ring_reply(query: &str) -> Result<String, Failure> {
    let fields: Vec<_> = query.split_ascii_whitespace().collect();
    match fields.as_slice() {
        ["RING", "V", idx] => {
            let idx: usize = idx.parse().map_err(|_| "invalid ring index")?;
            let src = *RING_VALUE_SNIPPETS.get(idx).ok_or("ring index out of range")?;
            Ok(u8::from(ring_has_code(src, codes::E4036)?).to_string())
        }
        ["RING", "G", idx] => {
            let idx: usize = idx.parse().map_err(|_| "invalid ring index")?;
            let src = *RING_GROW_SNIPPETS.get(idx).ok_or("ring index out of range")?;
            Ok(u8::from(ring_has_code(src, codes::E4043)?).to_string())
        }
        _ => Err(format!("invalid ring query: {query}").into()),
    }
}

fn tree_reply(query: &str) -> Result<String, Failure> {
    let fields: Vec<_> = query.split_ascii_whitespace().collect();
    if fields.first().copied() != Some("TREE") {
        return Err(format!("invalid tree query: {query}").into());
    }
    let raw = fortis_runtime::fortis_alloc(16).cast::<RawTree>();
    unsafe {
        raw.write(RawTree { len: 0, root: std::ptr::null_mut() });
    }
    let tree = raw.cast::<std::ffi::c_void>();
    let result = (|| -> Result<String, Failure> {
        let mut observed: Vec<String> = Vec::new();
        for token in &fields[1..] {
            let parts: Vec<_> = token.split(':').collect();
            match parts.as_slice() {
                ["I", rank, value] => {
                    let rank: u64 = rank.parse().map_err(|_| "invalid insert rank")?;
                    let key: i64 = value.parse().map_err(|_| "invalid insert key")?;
                    let at = unsafe { fortis_tree_insert(tree, rank, 16) };
                    if at.is_null() {
                        return Err("fortis_tree_insert returned null".into());
                    }
                    unsafe { at.cast::<i64>().write_unaligned(key) };
                    observed.push("I ok".into());
                }
                ["R", rank] => {
                    let rank: u64 = rank.parse().map_err(|_| "invalid remove rank")?;
                    let len = unsafe { (*raw).len };
                    if rank >= len {
                        observed.push("R none".into());
                    } else {
                        unsafe { fortis_tree_remove(tree, rank, 16) };
                        observed.push("R ok".into());
                    }
                }
                ["A", rank] => {
                    let rank: u64 = rank.parse().map_err(|_| "invalid at rank")?;
                    let at = unsafe { fortis_tree_at(tree, rank, 16) };
                    if at.is_null() {
                        observed.push("A none".into());
                    } else {
                        let value = unsafe { at.cast::<i64>().read_unaligned() };
                        observed.push(format!("A {value}"));
                    }
                }
                ["F", value] => {
                    let key: i64 = value.parse().map_err(|_| "invalid find key")?;
                    let found = unsafe {
                        fortis_tree_find(tree, (&key as *const i64).cast(), 16, cmp_tree_key)
                    };
                    if found >= 0 {
                        observed.push(format!("F {found} 1"));
                    } else {
                        let rank = !found;
                        observed.push(format!("F {rank} 0"));
                    }
                }
                _ => return Err(format!("invalid tree operation: {token}").into()),
            }
        }
        let len = unsafe { (*raw).len };
        let mut values = Vec::new();
        for rank in 0..len {
            let at = unsafe { fortis_tree_at(tree, rank, 16) };
            if at.is_null() {
                return Err("fortis_tree_at returned null inside length".into());
            }
            values.push(unsafe { at.cast::<i64>().read_unaligned() }.to_string());
        }
        observed.push(format!(
            "V {}",
            if values.is_empty() { "-".into() } else { values.join(",") }
        ));
        Ok(observed.join(";"))
    })();
    unsafe { fortis_tree_free(tree) };
    result
}

fn tree_queries() -> Vec<String> {
    let mut queries = Vec::new();
    let mut append = |ops: &[String]| {
        queries.push(format!("TREE {}", ops.join(" ")));
    };
    for n in [0usize, 1, 2, 7, 8, 15, 16, 17, 31, 64, 150] {
        let mut ops = Vec::new();
        let mut keys: Vec<i64> = Vec::new();
        for i in 0..n {
            let key = if i == 0 { 1_000_000 } else { keys[i - 1] + 1000 };
            keys.push(key);
            ops.push(format!("I:{i}:{key}"));
        }
        if n > 0 {
            for r in [0usize, n / 2, n - 1, n] {
                ops.push(format!("A:{}", r.min(n - 1)));
            }
            for k in [keys[0], keys[n / 2], keys[n - 1]] {
                ops.push(format!("F:{k}"));
            }
            ops.push(format!("F:{}", keys[0] - 1));
            ops.push(format!("F:{}", keys[n - 1] + 1));
        } else {
            ops.push("A:0".into());
            ops.push("F:0".into());
        }
        append(&ops);
    }
    let mut seed = 0x1234_5678_9ABC_DEF0u64;
    let mut random = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for steps in [20usize, 60, 120, 180] {
        let mut ops = Vec::new();
        let mut keys: Vec<i64> = Vec::new();
        for _ in 0..steps {
            let r = random();
            let action = r % 10;
            if keys.is_empty() || action < 4 {
                let len = keys.len();
                let mut rank = match random() % 4 {
                    0 => 0,
                    1 => len,
                    2 => (random() as usize) % (len + 1),
                    _ => len,
                };
                let key = if len == 0 {
                    1_000_000
                } else if rank == 0 {
                    keys[0] - 1000
                } else if rank == len {
                    keys[len - 1] + 1000
                } else {
                    let (a, b) = (keys[rank - 1], keys[rank]);
                    if b - a > 1 {
                        a + (b - a) / 2
                    } else {
                        rank = len;
                        keys[len - 1] + 1000
                    }
                };
                if key <= 0 {
                    rank = len;
                    let key = if len == 0 { 1_000_000 } else { keys[len - 1] + 1000 };
                    keys.push(key);
                    ops.push(format!("I:{rank}:{key}"));
                } else {
                    keys.insert(rank, key);
                    ops.push(format!("I:{rank}:{key}"));
                }
            } else if action < 7 {
                let rank = (random() as usize) % keys.len();
                keys.remove(rank);
                ops.push(format!("R:{rank}"));
            } else if action == 7 {
                let rank = (random() as usize) % (keys.len() + 1);
                ops.push(format!("A:{rank}"));
            } else {
                let key = if random() % 2 == 0 {
                    keys[(random() as usize) % keys.len()]
                } else {
                    keys[(random() as usize) % keys.len()] + 1
                };
                ops.push(format!("F:{key}"));
            }
        }
        append(&ops);
    }
    queries
}

fn synthetic_status(lean: bool, total: usize) -> (&'static str, usize) {
    if lean {
        ("ok", total)
    } else {
        ("Rust self-check", 0)
    }
}

fn synthetic(lean: Option<LeanCommand<'_>>) -> Result<(), Failure> {
    let scope = [("E0".into(), param(0)), ("E1".into(), param(1))];
    let bits = mask_bits(&scope);
    for (index, bit) in bits.iter().enumerate() {
        assert_eq!(encode_mask(*bit, &bits), 1 << index);
    }
    let contract = |query: &str| contract_reply(query, &scope, &bits);
    assert_eq!(contract("C BOUND 0 -"), "2097151 - 0");
    assert_eq!(contract("C BOUND 1 -"), "1048576 - 0");
    assert_eq!(contract("C SUBST 1 E0,E1 1:0:-:1"), "0 0 1");
    assert_eq!(
        graph_reply("G RUN 4 -,0 | 0:1,2:O | 1:3:S0 | 0:3:- | 0:-:L0"),
        "IN 0;-;0;0 | OUT 0;0;0;- | LAST 0@3:0 | EDGE 0->1:0 | LEAVES 0:1->0",
    );
    assert_eq!(freeing_reply("F RUN 99 - | 1 - | 0:-:S0,L0"), "E");
    assert_eq!(freeing_reply("F RUN 0 - | 1 - | 0:-:L0,S0"), "A0:0,A0:1");
    assert_eq!(freeing_reply("F RUN 0 - | 1 - | 0:-:S0,L0,S0,L0"), "A0:1,A0:3");
    assert_eq!(freeing_reply("F RUN 0 0:1 | 1 - | 0:-:S0,L0,S0,L0"), "A0:3");
    assert_eq!(freeing_reply("F RUN 0 0:1 | 1 - | 0:-:S0,L0"), "-");
    assert_eq!(freeing_reply("F RUN 0 0:0 | 1 - | 0:-:S0,S0"), "A0:1");
    assert_eq!(freeing_reply("F RUN 0 - | 3 - | 0:1:S0 | 0:1,2:L0 | 0:-:-"), "O1->2");
    assert_eq!(freeing_reply("F RUN 0 1:0 | 3 - | 0:1:S0 | 0:1,2:L0 | 0:-:-"), "-");
    assert_eq!(decimal_reply("D OP add 10 2 20 2"), "SOME 30 2");
    assert_eq!(decimal_reply("D OP div -1 20 20000000000000000000000000000 20"), "SOME -1 28");
    assert_eq!(decimal_reply("D EQ 10 2 1 1"), "1");
    assert_eq!(decimal_reply("D CMP 1000 2 300 2"), "GT");
    assert_eq!(decimal_reply("D KEYEQ 10 2 1 1"), "1");
    assert_eq!(decimal_reply("D KEYEQ 1 0 15 1"), "0");
    assert_eq!(decimal_reply("D KEYEQ 170141183460469231731687303715884105727 0 15 1"), "0");
    assert_eq!(decimal_reply("D CANON 10 2"), "1 1");
    assert_eq!(decimal_reply("D CANON 0 7"), "0 0");
    assert_eq!(trap_reply("T FROM_CODE 1013"), "NONE");
    assert_eq!(trap_reply("T CAUSE 1015 0 7"), "NONE");
    assert_eq!(
        trap_reply("T CAUSE 1004 16777215 7,99"),
        "SOME 1004 16777215 7 R1004"
    );
    assert_eq!(
        trap_reply("T CAUSE 1004 16777214 16777214"),
        "SOME 1004 16777214 16777214 R1004"
    );
    assert_eq!(
        trap_reply("T CAUSE 1004 1 16777215,12"),
        "SOME 1004 1 12 R1004"
    );
    assert_eq!(layout_reply("L TAG 256"), "1");
    assert_eq!(layout_reply("L TAG 257"), "2");
    assert_eq!(layout_reply("L OPT 1"), "9");
    assert_eq!(layout_reply("L OPT 20"), "21");
    assert_eq!(layout_reply("L OPT D"), "D");
    assert_eq!(layout_reply("L OFFSETS 8,D,8"), "0,8,-");

    let contracts = contract_cases();
    let graphs = graph_cases();
    let freeings = freeing_cases(&graphs);
    let freeing_count = freeings.len();
    let decimals = decimal_cases();
    let traps = trap_cases();
    let layouts = layout_cases();
    let (contract_count, graph_count) = (contracts.len(), graphs.len());
    let (decimal_count, trap_count, layout_count) = (decimals.len(), traps.len(), layouts.len());
    let mut cases: Vec<_> = contracts.into_iter().map(|query| {
        let answer = contract(&query);
        (query, answer)
    }).chain(graphs.into_iter().map(|query| {
        let answer = graph_reply(&query);
        (query, answer)
    })).chain(freeings.into_iter().map(|query| {
        let answer = freeing_reply(&query);
        (query, answer)
    })).chain(decimals.into_iter().map(|query| {
        let answer = decimal_reply(&query);
        (query, answer)
    })).chain(traps.into_iter().map(|query| {
        let answer = trap_reply(&query);
        (query, answer)
    })).chain(layouts.into_iter().map(|query| {
        let answer = layout_reply(&query);
        (query, answer)
    })).collect();
    let mut model_queries: Vec<String> = vec![
        "PRS RUN".into(), "TXT RUN".into(), "POOL RUN".into(),
        "LN PUT -".into(), "LN PUT 65".into(), "LN PUT 0,10,13,9,92".into(),
        "LN PUT 127,133,159,160".into(), "LN PUT 195,169".into(),
        "LN PUT 226,128,168".into(), "LN PUT 240,159,152,128".into(),
        "LN PUT 194,128".into(), "LN PUT 128,191,0".into(),
        "LN WRITE -".into(), "LN WRITE 4095".into(), "LN WRITE 4096".into(),
        "LN WRITE 4097".into(), "LN WRITE 1,2,4093,1,4096".into(),
        "LN WRITE 10000".into(),
    ];
    for place in [0u64, 1, 2_147_483_648, 4_294_967_295] {
        for generation in [0u64, 1, 2_147_483_648, 4_294_967_295] {
            model_queries.push(format!("POOL BITS {place} {generation}"));
        }
    }
    for i in 0..RING_VALUE_SNIPPETS.len() {
        model_queries.push(format!("RING V {i}"));
    }
    for i in 0..RING_GROW_SNIPPETS.len() {
        model_queries.push(format!("RING G {i}"));
    }
    model_queries.extend(tree_queries());
    for query in model_queries {
        let head = query.split_ascii_whitespace().next();
        let answer = match head {
            Some("PRS") => prs_reply(&query)?,
            Some("TXT") => txt_reply(&query)?,
            Some("POOL") => pool_reply(&query)?,
            Some("LN") => line_reply(&query)?,
            Some("RING") => ring_reply(&query)?,
            Some("TREE") => tree_reply(&query)?,
            _ => return Err(format!("unknown model query: {query}").into()),
        };
        cases.push((query, answer));
    }
    let mut front_end = FrontEndCases::default();
    let mut counts = [0; 15];
    for (count, generate) in counts.iter_mut().zip([
        capability_cases, moves_cases, lost_cost_cases, arena_cases, const_spec_cases,
        layout_rec_cases, write_proof_cases, freeing_views_cases,
        freeing_reg_cases, user_contracts_cases, machine_layout_cases, match_cases,
        cells_cases, sort_cases, action_cases,
    ]) {
        let before = front_end.cases.len();
        generate(&mut front_end)?;
        *count = front_end.cases.len() - before;
    }
    let rb_count = rollback_frames_cases(&mut front_end)?;
    if let Some(lean) = lean {
        check_generated_certificate(lean)?;
        with_lean(lean, |reply| {
            for (i, (query, expected)) in cases.iter().enumerate() {
                let actual = reply(query).map_err(|err| format!("case {}: {query}: {err}", i + 1))?;
                let expected = format!("{expected}\n");
                if actual != expected {
                    return Err(format!("case {}: {query}\nexpected {expected:?}\nreceived {actual:?}", i + 1).into());
                }
            }
            let mut mismatches = 0;
            for (query, expected, context) in &front_end.cases {
                let actual = reply(query).map_err(|err| format!("{query}: {err}"))?;
                let expected = format!("{expected}\n");
                if actual != expected {
                    mismatches += 1;
                    eprintln!("{query}\nRust {expected:?}\nLean {actual:?}\n{context}");
                }
            }
            if mismatches > 0 {
                return Err(format!("{mismatches} mismatches in the extended protocol").into());
            }
            Ok(())
        })?;
    }
    let (status, compared) = synthetic_status(lean.is_some(), cases.len() + front_end.cases.len());
    println!(
        "{status}: {contract_count} contract cases, {graph_count} graph cases, {freeing_count} freeing cases, \
         {decimal_count} decimal cases, {trap_count} trap cases, \
         {layout_count} layout cases ({} total, {compared} compared with Lean)",
        cases.len(),
    );
    println!("CAP={} M={} LC={} A={} CS={} LR={} WP={} FV={} FR={} UC={} ML={} MC={} CELL={} SO={} AC={} RB={} ({} extended cases, {} total)",
        counts[0], counts[1], counts[2], counts[3], counts[4], counts[5], counts[6], counts[7],
        counts[8], counts[9], counts[10], counts[11], counts[12], counts[13], counts[14], rb_count,
        front_end.cases.len(), cases.len() + front_end.cases.len());
    Ok(())
}

#[derive(Default)]
struct Counts {
    files: usize,
    valid: usize,
    skipped_invalid: usize,
    bodies: usize,
    functions: usize,
    functions_well_formed: usize,
    graphs_well_formed: usize,
    graphs_partial: usize,
    bodies_untranslated: usize,
    bindings_outside_fragment: usize,
    contracts_outside_fragment: usize,
    layouts_outside_fragment: usize,
    queries: [usize; 12],
    requests: [usize; 12],
    matches: usize,
    mismatches: usize,
}

type Reply<'a> = dyn FnMut(&str) -> Result<String, Failure> + 'a;

struct Verification<'a> {
    reply: &'a mut Reply<'a>,
    counts: Counts,
    cached: BTreeMap<String, String>,
    has_lean: bool,
}

impl Verification<'_> {
    fn compare(&mut self, at: &str, query: &str, expected: String) -> Result<(), Failure> {
        let category = match query.split_ascii_whitespace().nth(1) {
            Some("RUN") if query.starts_with("G ") => 0,
            Some("RUN") if query.starts_with("FV ") => 10,
            Some("RUN") if query.starts_with("FR ") => 11,
            Some("RUN") if query.starts_with("GR ") => 0,
            Some("RUN") => 1,
            Some("BOUND") => 2,
            Some("PERMITS") => 3,
            Some("ACCEPTS") => 4,
            Some("TAG") => 5,
            Some("OPT") => 6,
            Some("OFFSETS") if query.starts_with("LR ") => 9,
            Some("OFFSETS") => 7,
            Some("MEAS") => 8,
            _ => unreachable!(),
        };
        let receive = |reply: &mut Reply<'_>| {
            reply(query).map_err(|err| -> Failure { format!("{at}: {query}: {err}").into() })
        };
        let fresh;
        let actual = if category < 2 || category >= 10 {
            self.counts.requests[category] += 1;
            fresh = receive(self.reply)?;
            &fresh
        } else {
            match self.cached.entry(query.to_owned()) {
                std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
                std::collections::btree_map::Entry::Vacant(entry) => {
                    self.counts.requests[category] += 1;
                    entry.insert(receive(self.reply)?)
                }
            }
        };
        self.counts.queries[category] += 1;
        let expected = format!("{expected}\n");
        if actual == &expected {
            self.counts.matches += 1;
        } else {
            self.counts.mismatches += 1;
            eprintln!(
                "{at}: differential mismatch\nquery {query}\nRust {expected:?}\nmodel {actual:?}"
            );
        }
        Ok(())
    }

    fn contract(
        &mut self,
        at: &str,
        effects: Option<&[(String, Span)]>,
        scope: &EffectScope,
    ) -> Result<(), Failure> {
        let Some(effects) = effects else {
            return Ok(());
        };
        let spec = ContractSpec::from_effects(Some(effects), scope);
        let words = csv(effects.iter().map(|(word, _)| word));
        let scope = csv(scope.iter().map(|(name, id)| format!("{name}={}", show_param(id))));
        let words = format!("{words}|{scope}");
        let bits = mask_bits(&[]);
        self.compare(at, &format!("C BOUND 1 {words}"), boundary(&spec, &bits))?;
        self.compare(
            at,
            &format!("C ACCEPTS 1 {words} 1 {words}"),
            u8::from(spec.accepts(&spec)).to_string(),
        )?;
        for effect in OBSERVABLE.into_iter().chain([WRITE]) {
            self.compare(
                at,
                &format!("C PERMITS 1 {words} {effect}"),
                u8::from(spec.permits(effect)).to_string(),
            )?;
        }
        Ok(())
    }

    fn graph(
        &mut self,
        at: &str,
        graph: &Graph,
        mut parameters: BTreeSet<BindingId>,
    ) -> Result<(), Failure> {
        let successors = well_formed(graph).map_err(|err| format!("{at}: WellFormed: {err}"))?;
        self.counts.graphs_well_formed += 1;
        self.counts.functions_well_formed += usize::from(graph.kind == "function");
        let bindings: BTreeSet<_> = graph
            .blocks
            .iter()
            .flat_map(|block| &block.instrs)
            .filter_map(|instr| binding_touch(instr).map(|(_, binding)| binding))
            .collect();
        parameters.extend(&bindings);
        if !graph_in_fragment(graph, &successors) {
            self.counts.graphs_partial += 1;
            self.counts.bindings_outside_fragment += parameters.len();
            return Ok(());
        }

        let reach = reachable(graph);
        let body = graph_wire(graph, &successors, None);
        let foreign = reads_foreign_registers(graph, &successors);
        if foreign && !self.has_lean {
            self.counts.graphs_partial += 1;
            self.counts.bindings_outside_fragment += parameters.len();
            return Ok(());
        }
        let query = if foreign {
            format!("GR RUN | {}", reg_graph_wire(graph, &successors))
        } else {
            format!("G RUN {body}")
        };
        self.compare(at, &query, show_graph(graph, &reach, &bindings))?;

        let mut given = returned_reads(graph);
        given.extend(placeholders(graph));
        let points = csv(given
            .iter()
            .map(|(block, index)| format!("{}:{index}", block.0)));
        let (erased, _) = parse_graph(&body);
        let erased_reach = reachable(&erased);
        let looking = BTreeSet::new();
        let mut reg_body = None;
        let mut partial = false;
        for owner in parameters {
            let views = fortis_graph::views_of(graph, owner, &looking, &given);
            let actual = freeing(graph, &reach, owner, &looking, &given);
            let query = if foreign
                || actual != erased_freeing(&erased, &erased_reach, owner, &views, &given)
            {
                if !self.has_lean {
                    self.counts.bindings_outside_fragment += 1;
                    partial = true;
                    continue;
                }
                let reg_body = reg_body.get_or_insert_with(|| reg_graph_wire(graph, &successors));
                freeing_reg_query(owner, &views, &points, reg_body)
            } else if views.is_empty() {
                let owner_body = graph_wire(graph, &successors, Some(owner));
                format!("F RUN {} {points} | {owner_body}", owner.0)
            } else {
                freeing_views_query(owner, &views, &points, &body)
            };
            self.compare(
                &format!("{at}, binding {}", owner.0),
                &query,
                show_freeing(actual, owner),
            )?;
        }
        self.counts.graphs_partial += usize::from(partial);
        Ok(())
    }
}

fn binding_touch(instr: &Instr) -> Option<(char, BindingId)> {
    match instr {
        Instr::Set {
            op: Op::Load { binding, .. },
            ..
        } => Some(('L', *binding)),
        Instr::Store { binding, .. } => Some(('S', *binding)),
        Instr::Set { .. } | Instr::Drop { .. } => None,
    }
}

fn freeing_registers(graph: &Graph, instr: &Instr) -> (Option<Reg>, Vec<Reg>, Vec<Reg>) {
    use fortis_tree::UnOp::{Addr, AddrMut, Deref};
    let is_ref = |r: &Reg| {
        graph
            .reg_types
            .get(r.0 as usize)
            .and_then(Option::as_ref)
            .is_some_and(|t| matches!(t, fortis_graph::Ty::Ref(_) | fortis_graph::Ty::MutRef(_)))
    };
    match instr {
        Instr::Set { dest, op, .. } => {
            let carrier = graph
                .reg_types
                .get(dest.0 as usize)
                .and_then(Option::as_ref)
                .is_some_and(|t| {
                    matches!(
                        t,
                        fortis_graph::Ty::Optional(..)
                            | fortis_graph::Ty::Data(..)
                            | fortis_graph::Ty::Enum(_)
                    )
                });
            let views = match op {
                Op::Field { base, .. }
                | Op::Index { base, .. }
                | Op::Inside(base)
                | Op::FaultPart { value: base, .. }
                | Op::Widen { value: base }
                | Op::Fault { value: base, .. } => vec![*base],
                Op::Unary { op: Addr | AddrMut | Deref, value } => vec![*value],
                Op::MethodCall { base, name, args }
                    if matches!(name.as_str(), "or" | "or_stop" | "when" | "get" | "first" | "last" | "at") =>
                {
                    let mut views = vec![*base];
                    if name == "or" {
                        views.extend(args);
                    }
                    views
                }
                Op::Record { fields, .. } | Op::Variant { fields, .. } if carrier => {
                    fields.iter().map(|(_, r)| *r).filter(is_ref).collect()
                }
                Op::Call { args, .. } if carrier => {
                    args.iter().copied().filter(is_ref).collect()
                }
                _ => Vec::new(),
            };
            (Some(*dest), op.operands(), views)
        }
        Instr::Store { value, .. } => (None, vec![*value], Vec::new()),
        Instr::Drop { .. } => (None, Vec::new(), Vec::new()),
    }
}

/// The register read by the branch or the return that ends the block.
fn end_register(block: &Block) -> Option<Reg> {
    match &block.end {
        End::Branch { cond, .. } => Some(*cond),
        End::Return(value) => *value,
        _ => None,
    }
}

/// Does a block need a binding through a register made in another block?
fn reads_foreign_registers(graph: &Graph, successors: &[Vec<BlockId>]) -> bool {
    let (erased, bindings) = parse_graph(&graph_wire(graph, successors, None));
    show_graph(graph, &reachable(graph), &bindings)
        != show_graph(&erased, &reachable(&erased), &bindings)
}

fn reg_graph_wire(graph: &Graph, successors: &[Vec<BlockId>]) -> String {
    let regions = csv(graph.regions.iter().map(|parent| {
        parent.map_or_else(|| "-".into(), |id| id.0.to_string())
    }));
    let mut wire = format!("{} {regions}", graph.blocks.len());
    let registers = |regs: Vec<Reg>| {
        if regs.is_empty() {
            "-".into()
        } else {
            regs.iter().map(|r| r.0.to_string()).collect::<Vec<_>>().join(".")
        }
    };
    for (block, succs) in graph.blocks.iter().zip(successors) {
        let instrs = csv(block.instrs.iter().map(|instr| {
            let simple = binding_touch(instr)
                .map_or_else(|| "O".into(), |(kind, id)| format!("{kind}{}", id.0));
            let (dest, operands, views) = freeing_registers(graph, instr);
            let dest = dest.map_or_else(|| "-".into(), |r| r.0.to_string());
            format!("{simple}~{dest}~{}~{}", registers(operands), registers(views))
        }));
        let succs = csv(succs.iter().map(|id| id.0));
        let ends = registers(end_register(block).into_iter().collect());
        write!(wire, " | {}:{succs}:{instrs}:{ends}", block.region.0).unwrap();
    }
    wire
}

fn freeing_reg_query(owner: BindingId, views: &BTreeSet<BindingId>, given: &str, body: &str) -> String {
    let vm = csv(views.iter().map(|view| format!("{}:{}", view.0, owner.0)));
    format!("FR RUN {} {given} {vm} | {body}", owner.0)
}

fn graph_in_fragment(graph: &Graph, successors: &[Vec<BlockId>]) -> bool {
    !graph.blocks.is_empty()
        && graph.regions.first() == Some(&None)
        && !graph.regions.iter().skip(1).any(Option::is_none)
        && successors.iter().all(|succs| succs.len() <= 2)
}

fn graph_wire(graph: &Graph, successors: &[Vec<BlockId>], owner: Option<BindingId>) -> String {
    let regions = csv(graph
        .regions
        .iter()
        .map(|parent| parent.map_or_else(|| "-".into(), |id| id.0.to_string())));
    let mut wire = format!("{} {regions}", graph.blocks.len());
    for (block, succs) in graph.blocks.iter().zip(successors) {
        let instrs = csv(block.instrs.iter().map(|instr| {
            binding_touch(instr)
                .filter(|&(_, id)| owner.is_none_or(|owner| owner == id))
                .map_or_else(|| "O".into(), |(kind, id)| format!("{kind}{}", id.0))
        }));
        let succs = csv(succs.iter().map(|id| id.0));
        wire.push_str(&format!(" | {}:{succs}:{instrs}", block.region.0));
    }
    wire
}

fn well_formed(graph: &Graph) -> Result<Vec<Vec<BlockId>>, Failure> {
    for (index, parent) in graph.regions.iter().enumerate() {
        if let Some(parent) = parent
            && parent.0 as usize >= index
        {
            return Err(format!(
                "region {index} has parent {}, expected parent < {index} ({} regions)",
                parent.0,
                graph.regions.len()
            )
            .into());
        }
    }
    let mut successors = Vec::new();
    for (index, block) in graph.blocks.iter().enumerate() {
        if block.region.0 as usize >= graph.regions.len() {
            return Err(format!(
                "block {index} has region {}, outside 0..{}",
                block.region.0,
                graph.regions.len()
            )
            .into());
        }
        let after = graph.after(BlockId(index as u32));
        if let Some(to) = after.iter().find(|id| id.0 as usize >= graph.blocks.len()) {
            return Err(format!(
                "block {index} targets block {}, outside 0..{}",
                to.0,
                graph.blocks.len()
            )
            .into());
        }
        successors.push(after);
    }
    Ok(successors)
}

fn freeing_views_query(
    owner: BindingId, views: &BTreeSet<BindingId>, given: &str, body: &str,
) -> String {
    let pairs = csv(views.iter().map(|view| format!("{}:{}", view.0, owner.0)));
    format!("FV RUN {} {given} {pairs} | {body}", owner.0)
}

fn erased_freeing(
    erased: &Graph,
    reach: &Reach,
    owner: BindingId,
    views: &BTreeSet<BindingId>,
    given: &BTreeSet<(BlockId, usize)>,
) -> Vec<Freed> {
    if views.is_empty() {
        return freeing(erased, reach, owner, views, given);
    }
    let mut graph = erased.clone();
    let seed = BlockId(graph.blocks.len() as u32);
    let span = Span::new(0, 0, 0);
    let reg = Reg(u32::MAX);
    let mut instrs = vec![Instr::Set {
        dest: reg, op: Op::Load { binding: owner, name: String::new() }, span,
    }];
    instrs.extend(views.iter().map(|&binding| Instr::Store {
        binding, name: String::new(), value: reg, span,
    }));
    graph.blocks.push(Block { region: RegionId(0), end: End::Stop, instrs });
    assert_eq!(&fortis_graph::views_of(&graph, owner, views, given), views);
    let mut points = freeing(&graph, &reachable(&graph), owner, views, given);
    points.retain(|point| !matches!(point.at, Where::After(block, _) if block == seed));
    if erased.blocks.iter().all(|block| block.instrs.iter().all(|instr| {
        binding_touch(instr).is_none_or(|(_, id)| id != owner && !views.contains(&id))
    })) {
        points.push(Freed { binding: owner, at: Where::Entry });
    }
    points
}

fn verify_layout(
    verification: &mut Verification<'_>,
    files: &[SourceFile],
    program: &Program,
) -> Result<(), Failure> {
    let layout = Layout::new(program);
    if verification.has_lean {
        verify_layout_rec(verification, files, program, &layout)?;
    }
    let optional = |at: &str, ty: &Ty, verification: &mut Verification<'_>| {
        let mut ty = ty;
        while let Ty::Optional(inner, faults) = ty {
            if faults.is_unnamed_only() {
                let size = show_size(layout.size_of(inner));
                verification.compare(at, &format!("L OPT {size}"), show_size(layout.size_of(ty)))?;
            }
            ty = inner;
        }
        Ok::<_, Failure>(())
    };
    for decl in &program.enums {
        let at = location(files, decl.name_span, &format!("enum {}", decl.name));
        let count = decl.variants.len();
        verification.compare(&at, &format!("L TAG {count}"), tag_bytes(count).to_string())?;
        for field in decl.variants.iter().flat_map(|variant| &variant.fields) {
            if let Some(ty) = layout.resolve_expr(&field.ty) {
                optional(&at, &ty, verification)?;
            }
        }
    }
    for decl in program
        .types
        .iter()
        .filter(|decl| decl.kind != TypeKind::Cell)
    {
        let at = location(
            files,
            decl.name_span,
            &format!("{} {}", decl.kind.word(), decl.name),
        );
        let args = decl
            .generics
            .iter()
            .map(|(name, _)| Ty::Var(name.clone()))
            .collect();
        let ty = Ty::Data(decl.name.clone(), args);
        let (Some(fields), Some(offsets)) = (layout.field_types(&ty), layout.offsets(&ty)) else {
            verification.counts.layouts_outside_fragment += 1;
            continue;
        };
        let sizes = csv(fields.iter().map(|(_, ty)| show_size(layout.size_of(ty))));
        let offsets = csv((0..fields.len()).map(|index| {
            offsets
                .get(index)
                .map_or_else(|| "-".into(), |place| place.at.to_string())
        }));
        verification.compare(&at, &format!("L OFFSETS {sizes}"), offsets)?;
        for (_, ty) in &fields {
            optional(&at, ty, verification)?;
        }
    }
    for f in &program.functions {
        let at = location(files, f.name_span, &format!("function {}", f.name));
        for ty in f.params.iter().map(|param| &param.ty).chain(&f.result) {
            if let Some(ty) = layout.resolve_expr(ty) {
                optional(&at, &ty, verification)?;
            }
        }
    }
    let mut locals = Vec::new();
    fortis_tree::walk::blocks(program, &mut |block| {
        locals.extend(block.statements.iter().filter_map(|stmt| match stmt {
            Stmt::Let(local) if local.ty.optional_inner().is_some() => Some(local),
            _ => None,
        }));
    });
    for local in locals {
        if let Some(ty) = layout.resolve_expr(&local.ty) {
            let at = location(files, local.name_span, &format!("binding {}", local.name));
            optional(&at, &ty, verification)?;
        }
    }
    Ok(())
}

fn verify_layout_rec(
    verification: &mut Verification<'_>,
    files: &[SourceFile],
    program: &Program,
    layout: &Layout,
) -> Result<(), Failure> {
    let mut seen = BTreeSet::new();
    let mut measure = |span: Span, ty: &Ty| -> Result<(), Failure> {
        if seen.insert(format!("{ty:?}")) {
            let at = location(files, span, &format!("layout of {ty:?}"));
            for (query, expected) in layout_rec_cases_for_ty(program, layout, ty) {
                verification.compare(&at, &query, expected)?;
            }
        }
        Ok(())
    };
    for decl in &program.types {
        let ty = Ty::Data(decl.name.clone(), decl.generics.iter()
            .map(|(name, _)| Ty::Var(name.clone())).collect());
        measure(decl.name_span, &ty)?;
        if let Some(fields) = layout.field_types(&ty) {
            for (_, field) in fields {
                measure(decl.name_span, &field)?;
            }
        }
    }
    for decl in &program.enums {
        measure(decl.name_span, &Ty::Enum(decl.name.clone()))?;
        for variant in &decl.variants {
            if let Some(fields) = layout.variant_types(&decl.name, &variant.name) {
                for (_, field) in fields {
                    measure(decl.name_span, &field)?;
                }
            }
        }
    }
    for f in &program.functions {
        for ty in f.params.iter().map(|param| &param.ty).chain(&f.result) {
            if let Some(ty) = layout.resolve_expr(ty) {
                measure(f.name_span, &ty)?;
            }
        }
    }
    for decl in &program.types {
        for (params, result) in layout.constructor_types(&decl.name).into_iter()
            .map(|(params, result)| (params, Some(result)))
            .chain(decl.methods.iter().filter_map(|method| layout.method_types(&decl.name, &method.name)))
        {
            for ty in params.iter().chain(&result) {
                measure(decl.name_span, ty)?;
            }
        }
    }
    for decl in &program.consts {
        if let Some(ty) = layout.resolve_expr(&decl.ty) {
            measure(decl.name_span, &ty)?;
        }
    }
    let checked = fortis_check::check_artifact(program, &mut Sink::new());
    let spans = fortis_check::node_spans(program);
    for types in [&checked.types, &checked.injections] {
        for (id, ty) in types.iter() {
            if let Some(&span) = spans.get(id) {
                measure(span, ty)?;
            }
        }
    }
    for (id, (_, args)) in checked.instances.iter() {
        if let Some(&span) = spans.get(id) {
            for (_, ty) in args {
                measure(span, ty)?;
            }
        }
    }
    for (id, (params, result)) in checked.nested.iter() {
        if let Some(&span) = spans.get(id) {
            for ty in params.iter().chain(result) {
                measure(span, ty)?;
            }
        }
    }
    Ok(())
}

fn location(files: &[SourceFile], span: Span, name: &str) -> String {
    let file = &files[span.file as usize];
    let (line, column) = file.line_col(span.start);
    format!("{}:{line}:{column}: {name}", file.name)
}

fn verify_program(
    verification: &mut Verification<'_>,
    files: &[SourceFile],
    program: &Program,
    checked: &fortis_check::CheckArtifact,
) -> Result<(), Failure> {
    let resolution = &checked.resolution;
    visit_bodies(program, |kind: &'static str,
                     name: &str,
                     span: Span,
                     body: &fortis_tree::Block,
                     params: &[Param],
                     effects,
                     scope: &EffectScope|
     -> Result<(), Failure> {
        let at = location(files, span, &format!("{kind} {name}"));
        verification.counts.bodies += 1;
        verification.counts.functions += usize::from(kind == "function");
        verification.contract(&at, effects, scope)?;
        match fortis_graph::lower_body(kind, name, body, checked.lower_meta()) {
            Ok(graph) => {
                let params = params
                    .iter()
                    .filter_map(|p| resolution.declared_at(p.name_span, &p.name));
                verification.graph(&at, &graph, params.collect())?;
            }
            Err(fortis_graph::Untranslated(span)) => {
                verification.counts.bodies_untranslated += 1;
                eprintln!(
                    "{}: {kind} {name}: graph lowering returned Untranslated",
                    location(files, span, "lowering stopped")
                );
            }
        }
        Ok(())
    })?;
    verify_layout(verification, files, program)
}

fn visit_bodies(
    program: &Program,
    mut visit: impl FnMut(
        &'static str, &str, Span, &fortis_tree::Block, &[Param], Option<&[(String, Span)]>, &EffectScope,
    ) -> Result<(), Failure>,
) -> Result<(), Failure> {
    let functions = &program.functions;
    let mut nested = Vec::<&Function>::new();
    fortis_tree::walk::blocks(program, &mut |block| {
        for stmt in &block.statements {
            if let Stmt::Fn(function) = stmt {
                nested.push(function);
            }
        }
    });
    fortis_tree::walk::expressions(program, &mut |expr| {
        if let ExprKind::Fn(function) = &expr.kind {
            nested.push(&function.function);
        }
    });
    for f in functions.iter().chain(nested) {
        let outer = functions.iter().find(|outer| {
            let span = outer.body.span;
            span.file == f.body.span.file
                && span.start <= f.body.span.start
                && f.body.span.end <= span.end
        });
        let owner = if f.generics.is_empty() {
            outer.unwrap_or(f)
        } else {
            f
        };
        let scope = effect_scope(&owner.generics, owner.name_span);
        visit(
            "function",
            &f.name,
            f.name_span,
            &f.body,
            &f.params,
            f.effects.as_deref(),
            &scope,
        )?;
    }
    for decl in &program.types {
        if let Some(make) = &decl.make {
            visit(
                "constructor",
                &decl.name,
                make.span,
                &make.body,
                &make.params,
                make.effects.as_deref(),
                &[],
            )?;
        }
        for method in &decl.methods {
            let name = format!("{}.{}", decl.name, method.name);
            visit(
                "method",
                &name,
                method.name_span,
                &method.body,
                &method.params,
                method.effects.as_deref(),
                &[],
            )?;
        }
    }
    for test in &program.tests {
        visit(
            test.kind.word(),
            &test.name,
            test.name_span,
            &test.body,
            &[],
            None,
            &[],
        )?;
    }
    Ok(())
}

const CERTIFICATE_HEADER: &str = r#"import Formal
import Formal.Proofs.FreeingReg

/-!
Lean 4 kernel certificate generated from `fortis-check` + `fortis-graph`.
Scope:
- Selected bodies lowered within the `G RUN` fragment (`WellFormed`,
  liveness `IsFixpoint`, and `leaves_empty_sound` when `leaves = []`).
- For owners in the `F RUN` and `FV RUN` fragments, computed freeing points, their
  binding identity, and edge liveness.
- Declared contract boundary computations (`contract_i_boundary`) and
  reflexivity checks (`contract_i_accepts_refl`); body satisfaction of
  contracts, AST -> Graph lowering, and LLVM codegen
  remain outside this certificate.
-/

set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 0

open Formal.Graph

private theorem checkedGraph (g : Graph)
    (blocks : g.blocks.toList.all (fun block =>
      decide (block.region < g.regions.size) &&
        block.succs.all (fun s => decide (s < g.blocks.size))) = true)
    (parents : (List.range g.regions.size).all (fun r =>
      (g.regions[r]?.join).all (fun p => decide (p < r))) = true) :
    WellFormed g := by
  have validBlock (i : Nat) (hi : i < g.blocks.size) :=
    Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp blocks _ (Array.mem_toList_iff.mpr (Array.getElem_mem hi)))
  constructor
  · intro i hi s hs
    exact of_decide_eq_true (List.all_eq_true.mp (validBlock i hi).2 s hs)
  · intro i hi
    exact of_decide_eq_true (validBlock i hi).1
  · intro r hr p hp
    have h := List.all_eq_true.mp parents r (List.mem_range.mpr hr)
    simp [getElem?_pos g.regions r hr, hp] at h
    exact h

"#;

fn lean_list(items: impl IntoIterator<Item = impl ToString>) -> String {
    let items: Vec<_> = items.into_iter().map(|item| item.to_string()).collect();
    format!("[{}]", items.join(", "))
}

fn lean_effect_set(set: &EffectSet, bits: &[EffectMask]) -> String {
    let vars = lean_list(set.vars.iter().map(|id| format!("⟨{}, {}, {}⟩", id.file, id.start, id.index)));
    format!("⟨BitVec.ofNat 21 {}, {vars}, {}⟩", encode_mask(set.mask, bits), set.settled)
}

fn write_certificate_contract(
    out: &mut String, index: usize, spec: &ContractSpec, bits: &[EffectMask],
) -> Result<(), Failure> {
    let explicit_words = spec.words();
    let words = lean_list(CONTRACT_WORDS.iter().map(|(word, _)| *word)
        .filter(|word| explicit_words.contains(word))
        .map(|word| format!(".{word}")));
    let trace = spec.trace.as_ref().map_or_else(
        || "none".into(), |trace| format!("some {}", lean_effect_set(trace, bits)),
    );
    writeln!(out, "def contract_{index} : Formal.Contracts.ContractSpec :=")?;
    writeln!(out, "  ⟨{words}, {}, {trace}⟩\n", spec.no_capture)?;
    writeln!(out, "-- Spec reflexivity check (body compliance is verified by fortis-check).")?;
    writeln!(out, "theorem contract_{index}_accepts_refl : contract_{index}.accepts contract_{index} = true :=")?;
    writeln!(out, "  Formal.Proofs.Contracts.accepts_refl contract_{index}\n")?;
    writeln!(out, "theorem contract_{index}_boundary : contract_{index}.boundary =\n  {} := rfl\n",
        lean_effect_set(&spec.boundary(), bits))?;
    Ok(())
}

fn write_certificate_plain_graph(
    out: &mut String, name: &str, graph: &Graph, successors: &[Vec<BlockId>],
) -> Result<(), Failure> {
    writeln!(out, "def {name} : Formal.Graph.Graph where\n  blocks := #[")?;
    for (index, (block, succs)) in graph.blocks.iter().zip(successors).enumerate() {
        let instrs = lean_list(block.instrs.iter().map(|instr| match binding_touch(instr) {
            Some(('L', id)) => format!(".load {}", id.0),
            Some(('S', id)) => format!(".store {}", id.0),
            _ => ".other".into(),
        }));
        let succs = lean_list(succs.iter().map(|id| id.0));
        let comma = if index + 1 == graph.blocks.len() { "" } else { "," };
        writeln!(out, "    ⟨{}, {succs}, {instrs}, []⟩{comma}", block.region.0)?;
    }
    let regions = lean_list(graph.regions.iter().map(|parent| {
        parent.map_or_else(|| "none".into(), |id| format!("some {}", id.0))
    }));
    writeln!(out, "  ]\n  regions := #{regions}\n")?;
    Ok(())
}

fn write_certificate_graph(
    out: &mut String, index: usize, graph: &Graph, successors: &[Vec<BlockId>],
) -> Result<bool, Failure> {
    let name = format!("graph_{index}");
    let foreign = reads_foreign_registers(graph, successors);
    if foreign {
        write_certificate_reg_graph(out, &format!("reg_{name}"), graph, successors)?;
        writeln!(out, "def {name} : Formal.Graph.Graph := Formal.FreeingReg.eraseRegs reg_{name}\n")?;
    } else {
        write_certificate_plain_graph(out, &name, graph, successors)?;
    }
    writeln!(out, "theorem {name}_wf : Formal.Graph.WellFormed {name} :=")?;
    writeln!(out, "  checkedGraph {name} (by decide +kernel) (by decide +kernel)\n")?;
    writeln!(out, "theorem {name}_reach_fixpoint : IsFixpoint {name} (reachable {name}) :=")?;
    writeln!(out, "  Formal.Graph.reachable_is_fixpoint {name} {name}_wf\n")?;
    let no_escapes = leaves(graph, &reachable(graph)).is_empty();
    if no_escapes {
        writeln!(out, "theorem {name}_no_escapes\n    (storeBlk : BlockId) (hs : storeBlk < {name}.blocks.size)")?;
        writeln!(out, "    (atIdx : Nat) (hat : atIdx < {name}.blocks[storeBlk].instrs.length)")?;
        writeln!(out, "    (b : BindingId) (hstore : {name}.blocks[storeBlk].instrs[atIdx] = SimpleInstr.store b)")?;
        writeln!(out, "    (useBlk : BlockId) (hu : useBlk < {name}.blocks.size)")?;
        writeln!(out, "    (hneed : storeReaches {name} (reachable {name}) storeBlk atIdx b useBlk = true) :")?;
        writeln!(out, "    outlives {name} {name}.blocks[storeBlk].region {name}.blocks[useBlk].region = true :=")?;
        writeln!(out, "  Formal.Graph.leaves_empty_sound {name} (reachable {name}) (by decide +kernel)")?;
        writeln!(out, "    storeBlk hs atIdx hat b hstore useBlk hu hneed\n")?;
    }
    Ok(no_escapes)
}

fn check_generated_certificate((exe, args): LeanCommand<'_>) -> Result<(), Failure> {
    let [prefix @ .., run, script] = args else { return Ok(()); };
    if run != "--run" || Path::new(script).file_name() != Some(OsStr::new("Diff.lean")) {
        return Ok(());
    }
    let (graph, _) = parse_graph("2 - | 0:1:S0 | 0:-:L0");
    let successors = [vec![BlockId(1)], vec![]];
    let mut certificate = CERTIFICATE_HEADER.to_string();
    if !write_certificate_graph(&mut certificate, 0, &graph, &successors)? {
        return Err("certificate regression graph must have no escaping stores".into());
    }
    let mut lean = Command::new(exe).args(prefix).arg("--stdin")
        .stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn()?;
    lean.stdin.take().unwrap().write_all(certificate.as_bytes())?;
    let output = lean.wait_with_output()?;
    if output.status.success() { return Ok(()); }
    Err(format!("generated certificate did not typecheck\n{}{}",
        String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr)).into())
}

fn write_certificate_freeing(
    out: &mut String,
    index: usize,
    graph: &Graph,
    successors: &[Vec<BlockId>],
    owners: &[BindingId],
    looking: &BTreeSet<BindingId>,
    given: &BTreeSet<(BlockId, usize)>,
    reply: &mut Option<&mut Reply<'_>>,
) -> Result<(usize, usize), Failure> {
    if owners.is_empty() {
        return Ok((0, 0));
    }
    let name = format!("graph_{index}");
    let reach = reachable(graph);
    let body = graph_wire(graph, successors, None);
    let (erased, _) = parse_graph(&body);
    let erased_reach = reachable(&erased);
    let reg_name = format!("reg_graph_{index}");
    let mut reg_body = None;
    let foreign = reads_foreign_registers(graph, successors);
    let mut reg_written = foreign;
    let given_wire = csv(given.iter().map(|(block, at)| format!("{}:{at}", block.0)));
    let given_lean = lean_list(given.iter().map(|(block, at)| format!("({}, {at})", block.0)));
    let (mut certified, mut skipped) = (0, 0);
    for &owner in owners {
        let views = fortis_graph::views_of(graph, owner, looking, given);
        let points = freeing(graph, &reach, owner, looking, given);
        let erased_points = erased_freeing(&erased, &erased_reach, owner, &views, given);
        let register_aware = foreign || points != erased_points;
        if (register_aware || !views.is_empty()) && let Some(compare) = reply.as_deref_mut() {
            let query = if register_aware {
                let reg_body = reg_body.get_or_insert_with(|| reg_graph_wire(graph, successors));
                freeing_reg_query(owner, &views, &given_wire, reg_body)
            } else {
                freeing_views_query(owner, &views, &given_wire, &body)
            };
            let expected = format!("{}\n", show_freeing(points.clone(), owner));
            let actual = compare(&query)?;
            if actual != expected {
                eprintln!("{}: {query}\nRust {expected:?}\nLean {actual:?}", graph.name);
                writeln!(out, "-- Binding {}: freeing differs from the Lean model.", owner.0)?;
                skipped += 1;
                continue;
            }
        }
        let owner = owner.0;
        let given = &given_lean;
        let points = lean_list(points.iter().map(|point| {
            let place = match point.at {
                Where::Entry => ".entry".into(),
                Where::After(block, index) => format!(".after {} {index}", block.0),
                Where::OnEdge(from, to) => format!(".onEdge {} {}", from.0, to.0),
            };
            format!("⟨{}, {place}⟩", point.binding.0)
        }));
        if register_aware || !views.is_empty() {
            let views = lean_list(views.iter().map(|view| format!("({}, {owner})", view.0)));
            let (frees, model_graph) = if register_aware {
                if !reg_written {
                    write_certificate_reg_graph(out, &reg_name, graph, successors)?;
                    reg_written = true;
                }
                (format!("freeing_reg_{index}_{owner}"), &reg_name)
            } else {
                (format!("freeing_{index}_{owner}"), &name)
            };
            write_certificate_freeing_views(
                out, model_graph, &frees, owner, given, &points, &views, register_aware,
            )?;
            certified += 1;
            continue;
        }
        let frees = format!("freeing_{index}_{owner}");
        writeln!(out, "def {frees} : List Formal.Freeing.Freed :=")?;
        writeln!(out, "  Formal.Freeing.freeing {name} (reachable {name}) {owner} {given}\n")?;
        writeln!(out, "theorem {frees}_points : {frees} = {points} := by decide +kernel\n")?;
        writeln!(out, "theorem {frees}_same_binding (f : Formal.Freeing.Freed) (h : f ∈ {frees}) :")?;
        writeln!(out, "    f.binding = {owner} :=")?;
        writeln!(out, "  Formal.Proofs.Freeing.freeing_all_same_binding (g := {name})")?;
        writeln!(out, "    (r := reachable {name}) (givenPts := {given}) h\n")?;
        writeln!(out, "theorem {frees}_edge_dead (fromBlk toBlk : BlockId)")?;
        writeln!(out, "    (h : ⟨{owner}, .onEdge fromBlk toBlk⟩ ∈ {frees}) :")?;
        writeln!(out, "    {owner} ∈ (reachable {name}).out.getD fromBlk [] ∧")?;
        writeln!(out, "    {owner} ∉ (reachable {name}).into.getD toBlk [] :=")?;
        writeln!(out, "  Formal.Proofs.Freeing.freeing_onEdge_dead_in_target (g := {name})")?;
        writeln!(out, "    (r := reachable {name}) (givenPts := {given}) h\n")?;
        certified += 1;
    }
    Ok((certified, skipped))
}

fn write_certificate_reg_graph(
    out: &mut String, name: &str, graph: &Graph, successors: &[Vec<BlockId>],
) -> Result<(), Failure> {
    writeln!(out, "def {name} : Formal.FreeingReg.RegGraph where\n  blocks := #[")?;
    for (index, (block, succs)) in graph.blocks.iter().zip(successors).enumerate() {
        let succs = lean_list(succs.iter().map(|id| id.0));
        writeln!(out, "    ⟨{}, {succs}, [", block.region.0)?;
        for (index, instr) in block.instrs.iter().enumerate() {
            let simple = match binding_touch(instr) {
                Some(('L', id)) => format!(".load {}", id.0),
                Some(('S', id)) => format!(".store {}", id.0),
                _ => ".other".into(),
            };
            let (dest, operands, views) = freeing_registers(graph, instr);
            let dest = dest.map_or_else(|| "none".into(), |r| format!("some {}", r.0));
            let operands = lean_list(operands.iter().map(|r| r.0));
            let views = lean_list(views.iter().map(|r| r.0));
            let comma = if index + 1 == block.instrs.len() { "" } else { "," };
            writeln!(out, "      ⟨{simple}, {dest}, {operands}, {views}⟩{comma}")?;
        }
        let comma = if index + 1 == graph.blocks.len() { "" } else { "," };
        let ends = lean_list(end_register(block).map(|r| r.0));
        writeln!(out, "    ], {ends}⟩{comma}")?;
    }
    let regions = lean_list(graph.regions.iter().map(|parent| {
        parent.map_or_else(|| "none".into(), |id| format!("some {}", id.0))
    }));
    writeln!(out, "  ]\n  regions := #{regions}\n")?;
    Ok(())
}

fn write_certificate_freeing_views(
    out: &mut String, graph: &str, frees: &str, owner: u32, given: &str, points: &str, views: &str,
    register_aware: bool,
) -> Result<(), Failure> {
    let (module, function, reach) = if register_aware {
        ("FreeingReg", "freeingReg", format!("reachable (Formal.FreeingReg.eraseRegs {graph})"))
    } else {
        ("FreeingViews", "freeingWithViews", format!("reachable {graph}"))
    };
    let vm = format!("{frees}_views");
    writeln!(out, "def {vm} : Formal.FreeingViews.ViewMap := {views}\n")?;
    writeln!(out, "def {frees} : List Formal.Freeing.Freed :=")?;
    writeln!(out, "  Formal.{module}.{function} {graph} ({reach}) {vm} {owner} {given}\n")?;
    writeln!(out, "theorem {frees}_points : {frees} = {points} := by decide +kernel\n")?;
    writeln!(out, "theorem {frees}_same_binding (f : Formal.Freeing.Freed) (h : f ∈ {frees}) :")?;
    writeln!(out, "    f.binding = {owner} :=")?;
    writeln!(out, "  Formal.Proofs.{module}.{function}_all_same_binding h\n")?;
    writeln!(out, "theorem {frees}_edge_dead (fromBlk toBlk : BlockId)")?;
    writeln!(out, "    (h : ⟨{owner}, .onEdge fromBlk toBlk⟩ ∈ {frees}) :")?;
    let bindings = format!("Formal.FreeingViews.allBindingsWithViews {vm} {owner}");
    writeln!(out, "    (∃ b ∈ {bindings}, b ∈ ({reach}).out.getD fromBlk []) ∧")?;
    writeln!(out, "    (∀ b ∈ {bindings}, b ∉ ({reach}).into.getD toBlk []) :=")?;
    writeln!(out, "  Formal.Proofs.{module}.{function}_onEdge_dead_owner_and_views h\n")?;
    Ok(())
}

fn emit_certificate(
    entry: &Path, output: &Path, include_imports: bool, mut reply: Option<&mut Reply<'_>>,
) -> Result<u8, Failure> {
    let mut sink = Sink::new();
    let (sources, program) = load_program(entry, &mut sink)?;
    let resolution = (!sink.has_errors()).then(|| fortis_check::check(&program, &mut sink));
    if sink.has_errors() {
        eprintln!("{}", fortis_diagnostics::render_files(&sources, sink.diagnostics()));
        return Ok(2);
    }
    let resolution = resolution.unwrap();
    let checked = fortis_check::check_artifact(&program, &mut Sink::new());
    let nodes = fortis_check::NodesBySpan::new(&program);
    let held = fortis_check::held_places(&program, &checked.types);
    let mut out = CERTIFICATE_HEADER.to_owned();
    let bits = mask_bits(&[]);
    let (mut bodies, mut graphs, mut no_escapes, mut escaped) = (0, 0, 0, 0);
    let (mut outside_fragment, mut untranslated, mut contracts, mut imported_skipped) = (0, 0, 0, 0);
    let (mut freeing_owners, mut freeing_skipped) = (0, 0);
    visit_bodies(&program, |kind, name, span, body, params, effects, scope| {
        if !matches!(kind, "function" | "constructor" | "method") {
            return Ok(());
        }
        if !include_imports && span.file != 0 {
            imported_skipped += 1;
            return Ok(());
        }
        let index = bodies;
        bodies += 1;
        let source = &sources[span.file as usize];
        let (line, column) = source.line_col(span.start);
        writeln!(&mut out, "-- {kind} {name}, {:?}, line {line}, column {column}", source.name)?;
        if let Some(effects) = effects {
            let spec = ContractSpec::from_effects(Some(effects), scope);
            write_certificate_contract(&mut out, index, &spec, &bits)?;
            contracts += 1;
        }
        match fortis_graph::lower_body(kind, name, body, checked.lower_meta()) {
            Ok(graph) => {
                let succs = well_formed(&graph)?;
                if graph_in_fragment(&graph, &succs) {
                    graphs += 1;
                    if write_certificate_graph(&mut out, index, &graph, &succs)? {
                        no_escapes += 1;
                    } else {
                        escaped += 1;
                        writeln!(&mut out, "-- Graph has non-empty `leaves`; no_escapes omitted.\n")?;
                    }
                    let params = fortis_check::owning_params_of(&program, params, &resolution);
                    let mut looking = owning::looking_names(&graph, &held, &params, &resolution);
                    looking.extend(owning::ref_bindings(&graph, &|span| {
                    matches!(nodes.get(&checked.types, span), Some(fortis_check::Ty::Ref(_) | fortis_check::Ty::MutRef(_)))
                }));
                    let owners = owning::owning_names(&graph, &held, &params, &looking);
                    let mut given = owning::given_reads(&graph, &held, &looking);
                    given.extend(returned_reads(&graph));
                    given.extend(placeholders(&graph));
                    let (cert, skip) = write_certificate_freeing(
                        &mut out, index, &graph, &succs, &owners, &looking, &given, &mut reply,
                    )?;
                    freeing_owners += cert;
                    freeing_skipped += skip;
                } else {
                    outside_fragment += 1;
                    writeln!(&mut out, "-- Graph outside the G RUN fragment.\n")?;
                }
            }
            Err(_) => {
                untranslated += 1;
                writeln!(&mut out, "-- Body could not be lowered.\n")?;
            }
        }
        Ok(())
    })?;
    fs::write(output, out).map_err(|err| format!("{}: {err}", output.display()))?;
    let status = if escaped == 0 && outside_fragment == 0 && untranslated == 0 && freeing_skipped == 0 {
        if include_imports { "complete-program" } else { "complete-entry" }
    } else {
        "partial"
    };
    println!(
        "certificate ({status}): bodies={bodies} graphs={graphs} no_escapes={no_escapes} escaped={escaped} outside_fragment={outside_fragment} untranslated={untranslated} imported_skipped={imported_skipped} contracts={contracts} freeing_owners={freeing_owners} freeing_skipped={freeing_skipped}"
    );
    Ok(0)
}

fn collect_lang(dir: &Path, files: &mut BTreeSet<PathBuf>) -> Result<(), Failure> {
    for entry in fs::read_dir(dir).map_err(|err| format!("{}: {err}", dir.display()))? {
        let entry = entry?;
        let kind = entry.file_type()?;
        let path = entry.path();
        if kind.is_dir() {
            collect_lang(&path, files)?;
        } else if kind.is_file() && path.extension() == Some(OsStr::new("ft")) {
            files.insert(path);
        }
    }
    Ok(())
}

fn load_program(entry: &Path, sink: &mut Sink) -> Result<(Vec<SourceFile>, Program), Failure> {
    let (sources, program) = fortis::load_path(&std::path::absolute(entry)?, sink);
    Ok((sources, program.unwrap_or_default()))
}

fn verify_files(
    files: &BTreeSet<PathBuf>,
    single: bool,
    has_lean: bool,
    reply: &mut Reply<'_>,
) -> Result<(Counts, bool), Failure> {
    let mut verification = Verification {
        reply,
        counts: Counts::default(),
        cached: BTreeMap::new(),
        has_lean,
    };
    for path in files {
        verification.counts.files += 1;
        let mut sink = Sink::new();
        let (sources, program) = load_program(path, &mut sink)?;
        let checked = (!sink.has_errors())
            .then(|| fortis_check::check_artifact_with_arena(&program, &mut sink));
        if sink.has_errors() {
            verification.counts.skipped_invalid += 1;
            if single {
                eprintln!(
                    "{}: failed fortis check ({} errors)\n{}",
                    path.display(),
                    sink.error_count(),
                    fortis_diagnostics::render_files(&sources, sink.diagnostics())
                );
                return Ok((verification.counts, true));
            }
            continue;
        }
        verification.counts.valid += 1;
        verify_program(&mut verification, &sources, &program, &checked.unwrap())?;
    }
    Ok((verification.counts, false))
}

fn local_reply(query: &str) -> Result<String, Failure> {
    let fields: Vec<_> = query.split_ascii_whitespace().collect();
    let answer = match fields.as_slice() {
        ["C", ..] => contract_reply(
            query,
            &[("E0".into(), param(0)), ("E1".into(), param(1))],
            &mask_bits(&[]),
        ),
        ["G", ..] => graph_reply(query),
        ["F", ..] => freeing_reply(query),
        ["FV", "RUN", owner, given, views, ..] => {
            let owner = BindingId(owner.parse()?);
            let given = list(given, ',').map(|point| {
                let (block, index) = point.split_once(':').unwrap();
                (BlockId(block.parse().unwrap()), index.parse().unwrap())
            }).collect();
            let views = list(views, ',').filter_map(|pair| {
                let (view, source) = pair.split_once(':').unwrap();
                (source.parse::<u32>().unwrap() == owner.0).then(|| BindingId(view.parse().unwrap()))
            }).collect();
            let (graph, _) = parse_graph(query.split_once(" | ").unwrap().1);
            show_freeing(erased_freeing(&graph, &reachable(&graph), owner, &views, &given), owner)
        }
        ["L", "TAG", variants] => match variants.parse::<usize>()? {
            0..=1 => "0",
            2..=256 => "1",
            257..=65536 => "2",
            _ => "4",
        }
        .into(),
        ["L", "OPT", size] => match *size {
            "U" | "D" => (*size).into(),
            bytes => bytes
                .parse::<u64>()?
                .max(8)
                .checked_add(1)
                .map_or_else(|| "U".into(), |n| n.to_string()),
        },
        ["L", "OFFSETS", sizes] => {
            let mut offset = Some(0u64);
            csv(list(sizes, ',').map(|size| {
                let at = offset.map_or_else(|| "-".into(), |n| n.to_string());
                offset = offset.and_then(|n| n.checked_add(size.parse().ok()?));
                at
            }))
        }
        _ => return Err(format!("unsupported local query: {query}").into()),
    };
    Ok(format!("{answer}\n"))
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum UserBinOp {
    Add64, Sub64, Mul64, Tdiv64, Tmod64, Eq, Ne, Lt, Le, Gt, Ge, And, Or,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum UserExpr {
    IntLit(i64),
    BoolLit(bool),
    Var(usize),
    Neg64(Box<UserExpr>),
    Not(Box<UserExpr>),
    Bin(UserBinOp, Box<UserExpr>, Box<UserExpr>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum UserVal {
    Int(i64),
    Bool(bool),
}

impl UserExpr {
    fn from_val(v: UserVal) -> Self {
        match v {
            UserVal::Int(n) => Self::IntLit(n),
            UserVal::Bool(b) => Self::BoolLit(b),
        }
    }

    fn is_closed(&self) -> bool {
        match self {
            Self::IntLit(_) | Self::BoolLit(_) => true,
            Self::Var(_) => false,
            Self::Neg64(e) | Self::Not(e) => e.is_closed(),
            Self::Bin(_, l, r) => l.is_closed() && r.is_closed(),
        }
    }

    fn eval_in(&self, env: &[(usize, UserVal)]) -> Option<UserVal> {
        match self {
            Self::IntLit(n) => Some(UserVal::Int(*n)),
            Self::BoolLit(b) => Some(UserVal::Bool(*b)),
            Self::Var(x) => env.iter().find(|(k, _)| k == x).map(|(_, v)| *v),
            Self::Neg64(e) => match e.eval_in(env)? {
                UserVal::Int(n) => n.checked_neg().map(UserVal::Int),
                UserVal::Bool(_) => None,
            },
            Self::Not(e) => match e.eval_in(env)? {
                UserVal::Bool(b) => Some(UserVal::Bool(!b)),
                UserVal::Int(_) => None,
            },
            Self::Bin(op, l, r) => match op {
                UserBinOp::And => match l.eval_in(env)? {
                    UserVal::Bool(false) => Some(UserVal::Bool(false)),
                    UserVal::Bool(true) => match r.eval_in(env)? {
                        UserVal::Bool(b) => Some(UserVal::Bool(b)),
                        _ => None,
                    },
                    _ => None,
                },
                UserBinOp::Or => match l.eval_in(env)? {
                    UserVal::Bool(true) => Some(UserVal::Bool(true)),
                    UserVal::Bool(false) => match r.eval_in(env)? {
                        UserVal::Bool(b) => Some(UserVal::Bool(b)),
                        _ => None,
                    },
                    _ => None,
                },
                UserBinOp::Eq | UserBinOp::Ne => {
                    let eq = match (l.eval_in(env)?, r.eval_in(env)?) {
                        (UserVal::Int(a), UserVal::Int(b)) => a == b,
                        (UserVal::Bool(a), UserVal::Bool(b)) => a == b,
                        _ => return None,
                    };
                    Some(UserVal::Bool(if matches!(op, UserBinOp::Eq) { eq } else { !eq }))
                }
                _ => match (l.eval_in(env)?, r.eval_in(env)?) {
                    (UserVal::Int(a), UserVal::Int(b)) => match op {
                        UserBinOp::Add64 => a.checked_add(b).map(UserVal::Int),
                        UserBinOp::Sub64 => a.checked_sub(b).map(UserVal::Int),
                        UserBinOp::Mul64 => a.checked_mul(b).map(UserVal::Int),
                        UserBinOp::Tdiv64 => a.checked_div(b).map(UserVal::Int),
                        UserBinOp::Tmod64 => (b != 0).then(|| UserVal::Int(a.wrapping_rem(b))),
                        UserBinOp::Lt => Some(UserVal::Bool(a < b)),
                        UserBinOp::Le => Some(UserVal::Bool(a <= b)),
                        UserBinOp::Gt => Some(UserVal::Bool(a > b)),
                        UserBinOp::Ge => Some(UserVal::Bool(a >= b)),
                        _ => unreachable!(),
                    },
                    _ => None,
                },
            },
        }
    }

    fn subst_vars(&self, params: &[usize], args: &[UserExpr]) -> UserExpr {
        match self {
            Self::IntLit(n) => Self::IntLit(*n),
            Self::BoolLit(b) => Self::BoolLit(*b),
            Self::Var(x) => params
                .iter()
                .position(|p| p == x)
                .and_then(|i| args.get(i))
                .cloned()
                .unwrap_or(Self::Var(*x)),
            Self::Neg64(e) => Self::Neg64(Box::new(e.subst_vars(params, args))),
            Self::Not(e) => Self::Not(Box::new(e.subst_vars(params, args))),
            Self::Bin(op, l, r) => Self::Bin(
                op.clone(),
                Box::new(l.subst_vars(params, args)),
                Box::new(r.subst_vars(params, args)),
            ),
        }
    }

    fn to_lean(&self) -> String {
        match self {
            Self::IntLit(n) => {
                if *n < 0 {
                    format!("(.intLit ({n}))")
                } else {
                    format!("(.intLit {n})")
                }
            }
            Self::BoolLit(b) => format!("(.boolLit {b})"),
            Self::Var(x) => format!("(.var {x})"),
            Self::Neg64(e) => format!("(.neg64 {})", e.to_lean()),
            Self::Not(e) => format!("(.not {})", e.to_lean()),
            Self::Bin(op, l, r) => {
                let op_name = match op {
                    UserBinOp::Add64 => ".add64",
                    UserBinOp::Sub64 => ".sub64",
                    UserBinOp::Mul64 => ".mul64",
                    UserBinOp::Tdiv64 => ".tdiv64",
                    UserBinOp::Tmod64 => ".tmod64",
                    UserBinOp::Eq => ".eq",
                    UserBinOp::Ne => ".ne",
                    UserBinOp::Lt => ".lt",
                    UserBinOp::Le => ".le",
                    UserBinOp::Gt => ".gt",
                    UserBinOp::Ge => ".ge",
                    UserBinOp::And => ".and",
                    UserBinOp::Or => ".or",
                };
                format!("(.binOp {op_name} {} {})", l.to_lean(), r.to_lean())
            }
        }
    }
}

fn is_vc_scalar(ty: &fortis_tree::TypeExpr) -> bool {
    matches!(ty.plain_name(), Some("int" | "bool"))
}

fn is_vc_scalar_list(ty: &fortis_tree::TypeExpr) -> bool {
    match &ty.kind {
        fortis_tree::TypeExprKind::Named { name, args, .. } if name == "List" && args.len() == 1 => {
            is_vc_scalar(&args[0])
        }
        _ => false,
    }
}

fn ty_may_alias(ty: &fortis_tree::TypeExpr) -> bool {
    use fortis_tree::TypeExprKind;
    match &ty.kind {
        TypeExprKind::Ptr { mutable, inner } => *mutable || ty_may_alias(inner),
        TypeExprKind::Named { name, args, .. } => {
            name == "MutRef" || args.iter().any(ty_may_alias)
        }
        TypeExprKind::Optional(inner, faults) => {
            ty_may_alias(inner)
                || faults
                    .iter()
                    .filter_map(fortis_tree::FaultExpr::ty)
                    .any(ty_may_alias)
        }
        TypeExprKind::Group(inner) => ty_may_alias(inner),
        TypeExprKind::Fn { .. } => false,
    }
}

/// Translates the checked 64-bit scalar fragment (`int` = `i64`, `bool`,
/// checked `+`/`-`/`*`/`/`/`%`/unary `-`, comparisons, and boolean connectives)
/// matching `Formal.UserContracts` and `fortis-interp` overflow/truncation rules.
fn translate_user_expr(
    e: &fortis_tree::Expr,
    vars: &BTreeMap<String, Option<usize>>,
    consts: &BTreeMap<String, UserVal>,
) -> Option<UserExpr> {
    use fortis_tree::{BinOp, ExprKind, UnOp};
    match &e.kind {
        ExprKind::Int(raw) => {
            let clean: String = raw.chars().filter(|&c| c != '_').collect();
            Some(UserExpr::IntLit(clean.parse::<i64>().ok()?))
        }
        ExprKind::Bool(b) => Some(UserExpr::BoolLit(*b)),
        ExprKind::Name(n) => match vars.get(n) {
            Some(Some(id)) => Some(UserExpr::Var(*id)),
            Some(None) => None,
            None => consts.get(n).copied().map(UserExpr::from_val),
        },
        ExprKind::Unary { op: UnOp::Not, value } => {
            Some(UserExpr::Not(Box::new(translate_user_expr(value, vars, consts)?)))
        }
        ExprKind::Unary { op: UnOp::Neg, value } => {
            if let ExprKind::Int(raw) = &value.kind {
                let clean: String = raw.chars().filter(|&c| c != '_').collect();
                if let Ok(v) = format!("-{clean}").parse::<i64>() {
                    return Some(UserExpr::IntLit(v));
                }
            }
            Some(UserExpr::Neg64(Box::new(translate_user_expr(value, vars, consts)?)))
        }
        ExprKind::Binary { op, left, right } => {
            let mapped = match op {
                BinOp::Add => UserBinOp::Add64,
                BinOp::Sub => UserBinOp::Sub64,
                BinOp::Mul => UserBinOp::Mul64,
                BinOp::Div => UserBinOp::Tdiv64,
                BinOp::Rem => UserBinOp::Tmod64,
                BinOp::Eq => UserBinOp::Eq,
                BinOp::Ne => UserBinOp::Ne,
                BinOp::Lt => UserBinOp::Lt,
                BinOp::Le => UserBinOp::Le,
                BinOp::Gt => UserBinOp::Gt,
                BinOp::Ge => UserBinOp::Ge,
                BinOp::And => UserBinOp::And,
                BinOp::Or => UserBinOp::Or,
                _ => return None,
            };
            Some(UserExpr::Bin(
                mapped,
                Box::new(translate_user_expr(left, vars, consts)?),
                Box::new(translate_user_expr(right, vars, consts)?),
            ))
        }
        _ => None,
    }
}

enum ProofPlan {
    Closed(Vec<(usize, UserVal)>),
    FiniteCasesSingleVar {
        param_idx: usize,
        arg_var: usize,
        assumption: UserExpr,
        other_args: Vec<(usize, UserVal)>,
    },
    GuardedSingleVar { param_idx: usize, arg_var: usize, is_gt_zero: bool, is_lt_zero: bool },
    ExactSingleVar { param_idx: usize, arg_var: usize },
}

fn extract_var_disjunction(e: &UserExpr, target: usize, out: &mut Vec<UserVal>) -> bool {
    match e {
        UserExpr::Bin(UserBinOp::Eq, l, r) => match (l.as_ref(), r.as_ref()) {
            (UserExpr::Var(x), rhs) if *x == target && rhs.is_closed() => {
                if let Some(v) = rhs.eval_in(&[]) {
                    out.push(v);
                    return true;
                }
                false
            }
            _ => false,
        },
        UserExpr::Bin(UserBinOp::Or, l, r) => {
            extract_var_disjunction(l, target, out) && extract_var_disjunction(r, target, out)
        }
        _ => false,
    }
}

fn classify_vc_proof(
    assumptions: &[UserExpr],
    params: &[usize],
    args: &[UserExpr],
    reqs: &[UserExpr],
) -> Option<ProofPlan> {
    if params.len() != args.len() {
        return None;
    }
    if args.iter().all(UserExpr::is_closed) {
        let mut env = Vec::new();
        for (&p, arg) in params.iter().zip(args) {
            env.push((p, arg.eval_in(&[])?));
        }
        if reqs.iter().all(|r| r.eval_in(&env) == Some(UserVal::Bool(true))) {
            return Some(ProofPlan::Closed(env));
        }
        return None;
    }
    let var_positions: Vec<(usize, usize)> = args
        .iter()
        .enumerate()
        .filter_map(|(i, a)| match a {
            UserExpr::Var(v) => Some((i, *v)),
            _ => None,
        })
        .collect();
    if var_positions.len() == 1
        && args.iter().enumerate().all(|(i, a)| i == var_positions[0].0 || a.is_closed())
    {
        let (param_idx, arg_var) = var_positions[0];
        let mut other_args = Vec::new();
        let mut others_ok = true;
        for (i, (&p, a)) in params.iter().zip(args).enumerate() {
            if i != param_idx {
                if let Some(v) = a.eval_in(&[]) {
                    other_args.push((p, v));
                } else {
                    others_ok = false;
                    break;
                }
            }
        }
        if others_ok {
            for ass in assumptions {
                let mut vals = Vec::new();
                if extract_var_disjunction(ass, arg_var, &mut vals) && !vals.is_empty() {
                    let all_ok = vals.iter().all(|&v| {
                        let mut env = Vec::with_capacity(params.len());
                        for (i, &p) in params.iter().enumerate() {
                            if i == param_idx {
                                env.push((p, v));
                            } else {
                                let (_, ov) = other_args.iter().find(|(op, _)| *op == p).unwrap();
                                env.push((p, *ov));
                            }
                        }
                        reqs.iter().all(|r| r.eval_in(&env) == Some(UserVal::Bool(true)))
                    });
                    if all_ok {
                        return Some(ProofPlan::FiniteCasesSingleVar {
                            param_idx,
                            arg_var,
                            assumption: ass.clone(),
                            other_args,
                        });
                    }
                }
            }
        }
    }
    if reqs.len() == 1 {
        let req = &reqs[0];
        let substituted = req.subst_vars(params, args);
        if let Some((param_idx, &UserExpr::Var(arg_var))) = args
            .iter()
            .enumerate()
            .find(|(idx, a)| matches!(a, UserExpr::Var(_)) && req_only_uses(req, params[*idx]))
        {
            if assumptions.contains(&substituted) {
                return Some(ProofPlan::ExactSingleVar { param_idx, arg_var });
            }
            let is_ne_zero = *req
                == UserExpr::Bin(
                    UserBinOp::Ne,
                    Box::new(UserExpr::Var(params[param_idx])),
                    Box::new(UserExpr::IntLit(0)),
                );
            if is_ne_zero {
                let gt_zero = UserExpr::Bin(
                    UserBinOp::Gt,
                    Box::new(UserExpr::Var(arg_var)),
                    Box::new(UserExpr::IntLit(0)),
                );
                let lt_zero = UserExpr::Bin(
                    UserBinOp::Lt,
                    Box::new(UserExpr::Var(arg_var)),
                    Box::new(UserExpr::IntLit(0)),
                );
                if assumptions.contains(&gt_zero) {
                    return Some(ProofPlan::GuardedSingleVar {
                        param_idx,
                        arg_var,
                        is_gt_zero: true,
                        is_lt_zero: false,
                    });
                }
                if assumptions.contains(&lt_zero) {
                    return Some(ProofPlan::GuardedSingleVar {
                        param_idx,
                        arg_var,
                        is_gt_zero: false,
                        is_lt_zero: true,
                    });
                }
            }
        }
    }
    None
}

fn req_only_uses(e: &UserExpr, target: usize) -> bool {
    match e {
        UserExpr::IntLit(_) | UserExpr::BoolLit(_) => true,
        UserExpr::Var(x) => *x == target,
        UserExpr::Neg64(inner) | UserExpr::Not(inner) => req_only_uses(inner, target),
        UserExpr::Bin(_, l, r) => req_only_uses(l, target) && req_only_uses(r, target),
    }
}

fn expr_uses_var(e: &UserExpr, target: usize) -> bool {
    match e {
        UserExpr::IntLit(_) | UserExpr::BoolLit(_) => false,
        UserExpr::Var(x) => *x == target,
        UserExpr::Neg64(inner) | UserExpr::Not(inner) => expr_uses_var(inner, target),
        UserExpr::Bin(_, l, r) => expr_uses_var(l, target) || expr_uses_var(r, target),
    }
}

const CONTRACTS_VC_HEADER: &str = r#"import Formal

/-!
Contour B user-contract verification conditions generated from `fortis-check`.
Scope:
- Entry-file calls (including functions, nested/anonymous functions, consts,
  type defaults/make/methods, and tests) to functions declaring `requires ...`
  within the checked 64-bit scalar fragment (`int` = `i64`, `bool`, checked
  `+`/`-`/`*`/`/`/`%`/unary `-`, comparisons `==`/`!=`/`<`/`<=`/`>`/`>=`,
  boolean connectives `!`/`&&`/`||`, `let`-equalities, immutable scalar
  list-literal `for` loops, and pure `if` branch guards).
- Non-scalar types and calls without a static proof are reported honestly in
  the summary and never admitted with `sorry`.
-/

set_option warningAsError true

open Formal.UserContracts Formal.Proofs.UserContracts

private theorem envLookup_bindValues_idx :
    ∀ (params : List VarId) (vals : List Val) (env : Env) (i : Nat),
      params.Nodup →
      bindValues params vals = some env →
      i < params.length →
      ∀ (p : VarId) (v : Val),
        params[i]? = some p → vals[i]? = some v →
        envLookup env p = some v
  | [], _, _, _, _, _, hi, _, _, _, _ => by cases hi
  | p0 :: ps, [], _, _, _, hbind, _, _, _, _, _ => by simp [bindValues] at hbind
  | p0 :: ps, v0 :: vs, env, 0, _, hbind, _, p, v, hp, hv => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hv
    subst hp; subst hv
    unfold bindValues at hbind
    cases hr : bindValues ps vs with
    | none => simp [hr] at hbind
    | some rest =>
      simp [hr] at hbind
      rw [← hbind]
      exact envLookup_bind_same rest p0 v0
  | p0 :: ps, v0 :: vs, env, i + 1, hnd, hbind, hi, p, v, hp, hv => by
    simp only [List.getElem?_cons_succ] at hp hv
    have hnd' := List.nodup_cons.mp hnd
    unfold bindValues at hbind
    cases hr : bindValues ps vs with
    | none => simp [hr] at hbind
    | some rest =>
      simp [hr] at hbind
      rw [← hbind]
      have hmem : p ∈ ps := List.mem_of_getElem? hp
      have hne : p ≠ p0 := fun heq => hnd'.1 (heq ▸ hmem)
      rw [envLookup_bind_ne rest v0 hne]
      exact envLookup_bindValues_idx ps vs rest i hnd'.2 hr (Nat.lt_of_succ_lt_succ hi) p v hp hv

private theorem evalArgs_var_idx :
    ∀ (env : Env) (args : List PureExpr) (vals : List Val) (i : Nat) (x : VarId),
      evalArgs env args = some vals →
      args[i]? = some (.var x) →
      ∃ v : Val, vals[i]? = some v ∧ envLookup env x = some v
  | _, [], _, _, _, _, ha => by simp at ha
  | env, a :: rest, vals, 0, x, heval, ha => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
    subst ha
    unfold evalArgs at heval
    cases hv : eval env (.var x) with
    | none => simp [hv] at heval
    | some v =>
      cases hrest : evalArgs env rest with
      | none => simp [hv, hrest] at heval
      | some vs =>
        simp [hv, hrest] at heval
        rw [← heval]
        exact ⟨v, rfl, hv⟩
  | env, a :: rest, vals, i + 1, x, heval, ha => by
    simp only [List.getElem?_cons_succ] at ha
    unfold evalArgs at heval
    cases hv : eval env a with
    | none => simp [hv] at heval
    | some v =>
      cases hrest : evalArgs env rest with
      | none => simp [hv, hrest] at heval
      | some vs =>
        simp [hv, hrest] at heval
        rw [← heval]
        exact evalArgs_var_idx env rest vs i x hrest ha

private theorem envLookup_of_eq_int {env : Env} {x : VarId} {c : Int}
    (h : holds env (.binOp .eq (.var x) (.intLit c))) :
    envLookup env x = some (.int c) := by
  unfold holds at h
  simp only [eval, evalBin] at h
  cases hx : envLookup env x with
  | none => simp [hx] at h
  | some v =>
    cases v with
    | bool b => simp [hx, valEq] at h
    | int n =>
      simp only [hx, Option.bind_some, valEq, Option.map_some, Option.some.injEq,
        Val.bool.injEq, decide_eq_true_eq] at h
      subst h
      rfl

private theorem envLookup_of_eq_bool {env : Env} {x : VarId} {b : Bool}
    (h : holds env (.binOp .eq (.var x) (.boolLit b))) :
    envLookup env x = some (.bool b) := by
  unfold holds at h
  simp only [eval, evalBin] at h
  cases hx : envLookup env x with
  | none => simp [hx] at h
  | some v =>
    cases v with
    | int n => simp [hx, valEq] at h
    | bool b' =>
      simp only [hx, Option.bind_some, valEq, Option.map_some, Option.some.injEq,
        Val.bool.injEq, decide_eq_true_eq] at h
      subst h
      rfl

private theorem holds_or_elim {env : Env} {a b : PureExpr}
    (h : holds env (.binOp .or a b)) :
    holds env a ∨ holds env b :=
  match (eval_or_true_iff env a b).mp h with
  | Or.inl ha => Or.inl ha
  | Or.inr ⟨_, hb⟩ => Or.inr hb

"#;

struct VcEmitter<'a> {
    sources: &'a [SourceFile],
    consts: BTreeMap<String, UserVal>,
    callees: BTreeMap<String, Option<(Vec<usize>, Vec<UserExpr>)>>,
    out: String,
    next_var: usize,
    calls: usize,
    proved: usize,
    unproved: usize,
    outside_fragment: usize,
}

fn emit_finite_cases_proof(
    out: &mut String,
    idx: usize,
    hyp: &str,
    expr: &UserExpr,
    arg_var: usize,
    params: &[usize],
    param_idx: usize,
    other_args: &[(usize, UserVal)],
    indent: &str,
) -> Result<(), Failure> {
    match expr {
        UserExpr::Bin(UserBinOp::Or, l, r) => {
            let hl = format!("{hyp}l");
            let hr = format!("{hyp}r");
            writeln!(out, "{indent}rcases holds_or_elim {hyp} with {hl} | {hr}")?;
            writeln!(out, "{indent}·")?;
            emit_finite_cases_proof(
                out,
                idx,
                &hl,
                l,
                arg_var,
                params,
                param_idx,
                other_args,
                &format!("{indent}  "),
            )?;
            writeln!(out, "{indent}·")?;
            emit_finite_cases_proof(
                out,
                idx,
                &hr,
                r,
                arg_var,
                params,
                param_idx,
                other_args,
                &format!("{indent}  "),
            )?;
        }
        UserExpr::Bin(UserBinOp::Eq, _, rhs) => {
            let val = rhs.eval_in(&[]).expect("closed finite case value");
            let lemma = match val {
                UserVal::Int(_) => "envLookup_of_eq_int",
                UserVal::Bool(_) => "envLookup_of_eq_bool",
            };
            let mut env_vals = Vec::with_capacity(params.len());
            for (i, &p) in params.iter().enumerate() {
                if i == param_idx {
                    env_vals.push((p, val));
                } else {
                    let (_, ov) = other_args.iter().find(|(op, _)| *op == p).unwrap();
                    env_vals.push((p, *ov));
                }
            }
            let val_list = lean_list(env_vals.iter().map(|(_, v)| match v {
                UserVal::Int(n) => {
                    if *n < 0 {
                        format!("Val.int ({n})")
                    } else {
                        format!("Val.int {n}")
                    }
                }
                UserVal::Bool(b) => format!("Val.bool {b}"),
            }));
            let env_list = lean_list(env_vals.iter().map(|(p, v)| match v {
                UserVal::Int(n) => {
                    if *n < 0 {
                        format!("({p}, Val.int ({n}))")
                    } else {
                        format!("({p}, Val.int {n})")
                    }
                }
                UserVal::Bool(b) => format!("({p}, Val.bool {b})"),
            }));
            writeln!(out, "{indent}have hlk := {lemma} {hyp}")?;
            writeln!(
                out,
                "{indent}have hargs : evalArgs env call_{idx}_args = some {val_list} := by"
            )?;
            writeln!(
                out,
                "{indent}  simp only [call_{idx}_args, evalArgs, eval, hlk]; rfl"
            )?;
            writeln!(out, "{indent}unfold bindArgs at hbind")?;
            writeln!(out, "{indent}rw [hargs] at hbind")?;
            writeln!(out, "{indent}change some {env_list} = some calleeEnv at hbind")?;
            writeln!(out, "{indent}cases hbind")?;
            writeln!(out, "{indent}unfold call_{idx}_requires")?;
            writeln!(out, "{indent}repeat (apply (allHold_cons _ _ _).mpr; refine ⟨rfl, ?_⟩)")?;
            writeln!(out, "{indent}exact allHold_nil _")?;
        }
        _ => unreachable!("finite cases proof only receives Eq/Or tree"),
    }
    Ok(())
}

impl VcEmitter<'_> {
    fn walk_params_body(
        &mut self,
        params: &[fortis_tree::Param],
        requires: &[fortis_tree::Expr],
        body: &fortis_tree::Block,
    ) -> Result<(), Failure> {
        let mut vars = BTreeMap::new();
        let mut list_lits = BTreeMap::new();
        let mut has_alias = false;
        for p in params {
            if ty_may_alias(&p.ty) {
                has_alias = true;
            }
            if is_vc_scalar(&p.ty) {
                let id = self.next_var;
                self.next_var += 1;
                vars.insert(p.name.clone(), Some(id));
            } else {
                vars.insert(p.name.clone(), None);
            }
        }
        for req in requires {
            let mut req_ass = Vec::new();
            let mut req_alias = has_alias;
            self.walk_expr(req, &vars, &mut req_ass, &mut req_alias)?;
        }
        let mut assumptions: Vec<UserExpr> = requires
            .iter()
            .filter_map(|r| translate_user_expr(r, &vars, &self.consts))
            .collect();
        self.walk_block(body, &mut vars, &mut list_lits, &mut assumptions, &mut has_alias)?;
        Ok(())
    }

    /// Walks a block in evaluation order. Returns `true` if any statement or
    /// subexpression may have mutated state or introduced aliasing.
    fn walk_block(
        &mut self,
        block: &fortis_tree::Block,
        vars: &mut BTreeMap<String, Option<usize>>,
        list_lits: &mut BTreeMap<String, Vec<UserVal>>,
        assumptions: &mut Vec<UserExpr>,
        has_alias: &mut bool,
    ) -> Result<bool, Failure> {
        let mut mutated = false;
        for stmt in &block.statements {
            if self.walk_stmt(stmt, vars, list_lits, assumptions, has_alias)? {
                mutated = true;
            }
        }
        Ok(mutated)
    }

    fn walk_stmt(
        &mut self,
        stmt: &fortis_tree::Stmt,
        vars: &mut BTreeMap<String, Option<usize>>,
        list_lits: &mut BTreeMap<String, Vec<UserVal>>,
        assumptions: &mut Vec<UserExpr>,
        has_alias: &mut bool,
    ) -> Result<bool, Failure> {
        use fortis_tree::{ExprKind, Step, Stmt};
        let mut mutated = false;
        match stmt {
            Stmt::Let(l) => {
                mutated |= self.walk_expr(&l.value, vars, assumptions, has_alias)?;
                if ty_may_alias(&l.ty) {
                    *has_alias = true;
                    assumptions.clear();
                    list_lits.clear();
                    mutated = true;
                }
                if is_vc_scalar(&l.ty) {
                    let rhs_opt = translate_user_expr(&l.value, vars, &self.consts);
                    let id = self.next_var;
                    self.next_var += 1;
                    vars.insert(l.name.clone(), Some(id));
                    list_lits.remove(&l.name);
                    if let Some(rhs) = rhs_opt {
                        let rhs_norm = if rhs.is_closed() {
                            rhs.eval_in(&[]).map(UserExpr::from_val)
                        } else {
                            Some(rhs)
                        };
                        if let Some(rhs_e) = rhs_norm {
                            assumptions.push(UserExpr::Bin(
                                UserBinOp::Eq,
                                Box::new(UserExpr::Var(id)),
                                Box::new(rhs_e),
                            ));
                        }
                    }
                } else {
                    vars.insert(l.name.clone(), None);
                    list_lits.remove(&l.name);
                    if !l.is_mut
                        && !*has_alias
                        && is_vc_scalar_list(&l.ty)
                        && let ExprKind::ListLit(elems) = &l.value.kind
                    {
                        let vals: Option<Vec<UserVal>> = elems
                            .iter()
                            .map(|el| {
                                let ue = translate_user_expr(el, vars, &self.consts)?;
                                if ue.is_closed() { ue.eval_in(&[]) } else { None }
                            })
                            .collect();
                        if let Some(vals) = vals {
                            list_lits.insert(l.name.clone(), vals);
                        }
                    }
                }
            }
            Stmt::Assign(a) => {
                if let Some(deref) = &a.deref {
                    self.walk_expr(deref, vars, assumptions, has_alias)?;
                }
                for step in &a.path {
                    if let Step::Index(idx) = step {
                        self.walk_expr(idx, vars, assumptions, has_alias)?;
                    }
                }
                self.walk_expr(&a.value, vars, assumptions, has_alias)?;
                mutated = true;
                if a.deref.is_some() || *has_alias {
                    assumptions.clear();
                    list_lits.clear();
                } else {
                    list_lits.remove(&a.name);
                    if let Some(Some(id)) = vars.get(&a.name) {
                        assumptions.retain(|e| !expr_uses_var(e, *id));
                    }
                }
            }
            Stmt::Expr(e) | Stmt::Discard(e) | Stmt::Post(e) | Stmt::Drain(e)
            | Stmt::Emit(e) | Stmt::Assert(e) | Stmt::Invariant(e) => {
                mutated |= self.walk_expr(e, vars, assumptions, has_alias)?;
            }
            Stmt::Return(r) => {
                if let Some(e) = &r.value {
                    mutated |= self.walk_expr(e, vars, assumptions, has_alias)?;
                }
            }
            Stmt::Fn(f) => {
                self.walk_params_body(&f.params, &f.requires, &f.body)?;
            }
            Stmt::If(i) => {
                mutated |= self.walk_expr(&i.cond, vars, assumptions, has_alias)?;
                let cond_pure = translate_user_expr(&i.cond, vars, &self.consts);
                let mut then_ass = assumptions.clone();
                if let Some(c) = &cond_pure {
                    then_ass.push(c.clone());
                }
                let mut then_vars = vars.clone();
                let mut then_lits = list_lits.clone();
                let mut then_alias = *has_alias;
                let then_mut = self.walk_block(
                    &i.then_block,
                    &mut then_vars,
                    &mut then_lits,
                    &mut then_ass,
                    &mut then_alias,
                )?;
                let mut else_mut = false;
                let mut else_alias = *has_alias;
                if let Some(else_block) = &i.else_block {
                    let mut else_ass = assumptions.clone();
                    if let Some(c) = cond_pure {
                        else_ass.push(UserExpr::Not(Box::new(c)));
                    }
                    let mut else_vars = vars.clone();
                    let mut else_lits = list_lits.clone();
                    else_mut = self.walk_block(
                        else_block,
                        &mut else_vars,
                        &mut else_lits,
                        &mut else_ass,
                        &mut else_alias,
                    )?;
                }
                if then_alias || else_alias {
                    *has_alias = true;
                    list_lits.clear();
                }
                if then_mut || else_mut {
                    assumptions.clear();
                    mutated = true;
                }
            }
            Stmt::While(w) => {
                assumptions.clear();
                mutated |= self.walk_expr(&w.cond, vars, assumptions, has_alias)?;
                let mut body_ass = assumptions.clone();
                if let Some(c) = translate_user_expr(&w.cond, vars, &self.consts) {
                    body_ass.push(c);
                }
                let mut body_vars = vars.clone();
                let mut body_lits = list_lits.clone();
                mutated |= self.walk_block(
                    &w.body,
                    &mut body_vars,
                    &mut body_lits,
                    &mut body_ass,
                    has_alias,
                )?;
                assumptions.clear();
            }
            Stmt::For(f) => {
                mutated |= self.walk_expr(&f.source, vars, assumptions, has_alias)?;
                let known_vals: Option<Vec<UserVal>> = match &f.source.kind {
                    ExprKind::Name(n) => list_lits.get(n).cloned(),
                    ExprKind::ListLit(elems) => elems
                        .iter()
                        .map(|el| {
                            let ue = translate_user_expr(el, vars, &self.consts)?;
                            if ue.is_closed() { ue.eval_in(&[]) } else { None }
                        })
                        .collect(),
                    _ => None,
                };
                assumptions.clear();
                let mut body_vars = vars.clone();
                let mut body_lits = list_lits.clone();
                body_lits.remove(&f.name);
                if let Some(v) = &f.value {
                    body_lits.remove(&v.name);
                    body_vars.insert(v.name.clone(), None);
                }
                let mut body_ass = Vec::new();
                if let Some(vals) = known_vals {
                    let loop_id = self.next_var;
                    self.next_var += 1;
                    body_vars.insert(f.name.clone(), Some(loop_id));
                    let mut disj: Option<UserExpr> = None;
                    for v in vals {
                        let eq = UserExpr::Bin(
                            UserBinOp::Eq,
                            Box::new(UserExpr::Var(loop_id)),
                            Box::new(UserExpr::from_val(v)),
                        );
                        disj = Some(match disj {
                            None => eq,
                            Some(acc) => UserExpr::Bin(UserBinOp::Or, Box::new(acc), Box::new(eq)),
                        });
                    }
                    if let Some(d) = disj {
                        body_ass.push(d);
                    }
                } else {
                    body_vars.insert(f.name.clone(), None);
                }
                mutated |= self.walk_block(
                    &f.body,
                    &mut body_vars,
                    &mut body_lits,
                    &mut body_ass,
                    has_alias,
                )?;
                assumptions.clear();
            }
            Stmt::Undo(b) => {
                let mut body_vars = vars.clone();
                let mut body_lits = BTreeMap::new();
                let mut body_ass = Vec::new();
                let mut body_alias = *has_alias;
                mutated |= self.walk_block(
                    b,
                    &mut body_vars,
                    &mut body_lits,
                    &mut body_ass,
                    &mut body_alias,
                )?;
                if body_alias {
                    *has_alias = true;
                    list_lits.clear();
                }
            }
            Stmt::Break(_) | Stmt::Continue(_) => {}
        }
        Ok(mutated)
    }

    fn walk_expr(
        &mut self,
        e: &fortis_tree::Expr,
        vars: &BTreeMap<String, Option<usize>>,
        assumptions: &mut Vec<UserExpr>,
        has_alias: &mut bool,
    ) -> Result<bool, Failure> {
        use fortis_tree::{ExprKind, SearchHead, StrPart, UnOp};
        let mut mutated = false;
        match &e.kind {
            ExprKind::Int(_)
            | ExprKind::Dec(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Char(_)
            | ExprKind::Name(_)
            | ExprKind::Empty => {}
            ExprKind::Call { callee, args, .. } => {
                for arg in args {
                    mutated |= self.walk_expr(arg, vars, assumptions, has_alias)?;
                }
                if let Some(spec_opt) = self.callees.get(callee).cloned() {
                    let idx = self.calls;
                    self.calls += 1;
                    let (line, col) = self.sources[e.span.file as usize].line_col(e.span.start);
                    let Some((params, reqs)) = spec_opt else {
                        self.outside_fragment += 1;
                        writeln!(
                            self.out,
                            "-- call_{idx} ({callee}, line {line}, col {col}): callee requires outside overflow-free PureExpr fragment\n"
                        )?;
                        if *has_alias {
                            assumptions.clear();
                            mutated = true;
                        }
                        return Ok(mutated);
                    };
                    let mut arg_exprs = Vec::with_capacity(args.len());
                    for arg in args {
                        let Some(ae) = translate_user_expr(arg, vars, &self.consts) else {
                            self.outside_fragment += 1;
                            writeln!(
                                self.out,
                                "-- call_{idx} ({callee}, line {line}, col {col}): call argument outside checked i64 PureExpr fragment\n"
                            )?;
                            if *has_alias {
                                assumptions.clear();
                                mutated = true;
                            }
                            return Ok(mutated);
                        };
                        arg_exprs.push(ae);
                    }
                    let Some(plan) = classify_vc_proof(assumptions, &params, &arg_exprs, &reqs) else {
                        self.unproved += 1;
                        writeln!(
                            self.out,
                            "-- call_{idx} ({callee}, line {line}, col {col}): unproved requires obligation\n"
                        )?;
                        if *has_alias {
                            assumptions.clear();
                            mutated = true;
                        }
                        return Ok(mutated);
                    };
                    self.proved += 1;
                    let ass_list = lean_list(assumptions.iter().map(UserExpr::to_lean));
                    let param_list = lean_list(params.iter());
                    let arg_list = lean_list(arg_exprs.iter().map(UserExpr::to_lean));
                    let req_list = lean_list(reqs.iter().map(UserExpr::to_lean));
                    writeln!(self.out, "-- call_{idx}: {callee}, line {line}, column {col}")?;
                    writeln!(self.out, "def call_{idx}_assumptions : List PureExpr := {ass_list}")?;
                    writeln!(self.out, "def call_{idx}_params : List VarId := {param_list}")?;
                    writeln!(self.out, "def call_{idx}_args : List PureExpr := {arg_list}")?;
                    writeln!(self.out, "def call_{idx}_requires : List PureExpr := {req_list}\n")?;
                    writeln!(
                        self.out,
                        "theorem call_{idx}_vc : callVC call_{idx}_assumptions call_{idx}_params call_{idx}_args call_{idx}_requires := by"
                    )?;
                    writeln!(
                        self.out,
                        "  apply (callVC_iff_obligations call_{idx}_assumptions ⟨call_{idx}_params, call_{idx}_requires⟩ call_{idx}_args).mpr"
                    )?;
                    match plan {
                        ProofPlan::Closed(env_vals) => {
                            let env_list = lean_list(env_vals.iter().map(|(p, v)| match v {
                                UserVal::Int(n) => {
                                    if *n < 0 {
                                        format!("({p}, Val.int ({n}))")
                                    } else {
                                        format!("({p}, Val.int {n})")
                                    }
                                }
                                UserVal::Bool(b) => format!("({p}, Val.bool {b})"),
                            }));
                            writeln!(self.out, "  intro env _ calleeEnv hbind")?;
                            writeln!(self.out, "  change some {env_list} = some calleeEnv at hbind")?;
                            writeln!(self.out, "  cases hbind")?;
                            writeln!(self.out, "  unfold call_{idx}_requires")?;
                            writeln!(self.out, "  repeat (apply (allHold_cons _ _ _).mpr; refine ⟨rfl, ?_⟩)")?;
                            writeln!(self.out, "  exact allHold_nil _\n")?;
                        }
                        ProofPlan::FiniteCasesSingleVar {
                            param_idx,
                            arg_var,
                            assumption,
                            other_args,
                        } => {
                            let ass_lean = assumption.to_lean();
                            writeln!(self.out, "  intro env hass calleeEnv hbind")?;
                            writeln!(
                                self.out,
                                "  have hfin : holds env {ass_lean} := hass _ (by simp [call_{idx}_assumptions])"
                            )?;
                            emit_finite_cases_proof(
                                &mut self.out,
                                idx,
                                "hfin",
                                &assumption,
                                arg_var,
                                &params,
                                param_idx,
                                &other_args,
                                "  ",
                            )?;
                            writeln!(self.out)?;
                        }
                        ProofPlan::ExactSingleVar { param_idx, arg_var } => {
                            let req_sub = reqs[0].subst_vars(&params, &arg_exprs).to_lean();
                            let p_id = params[param_idx];
                            writeln!(self.out, "  intro env hass calleeEnv hbind p hp")?;
                            writeln!(self.out, "  simp only [call_{idx}_requires, List.mem_cons, List.not_mem_nil, or_false] at hp")?;
                            writeln!(self.out, "  subst hp")?;
                            writeln!(self.out, "  have hguard : holds env {req_sub} := hass _ (by simp [call_{idx}_assumptions])")?;
                            writeln!(self.out, "  unfold bindArgs at hbind")?;
                            writeln!(self.out, "  cases hev : evalArgs env call_{idx}_args with")?;
                            writeln!(self.out, "  | none => simp [hev] at hbind")?;
                            writeln!(self.out, "  | some vals =>")?;
                            writeln!(self.out, "    simp only [hev, Option.bind_some] at hbind")?;
                            writeln!(self.out, "    obtain ⟨v, hvi, hvx⟩ := evalArgs_var_idx env call_{idx}_args vals {param_idx} {arg_var} hev rfl")?;
                            writeln!(self.out, "    have hvp : envLookup calleeEnv {p_id} = some v :=")?;
                            writeln!(self.out, "      envLookup_bindValues_idx call_{idx}_params vals calleeEnv {param_idx} (by decide) hbind (by decide) {p_id} v rfl hvi")?;
                            writeln!(self.out, "    unfold holds at hguard ⊢")?;
                            writeln!(self.out, "    simp only [eval, hvx, hvp] at hguard ⊢")?;
                            writeln!(self.out, "    exact hguard\n")?;
                        }
                        ProofPlan::GuardedSingleVar { param_idx, arg_var, is_gt_zero, is_lt_zero } => {
                            let op = if is_gt_zero { ".gt" } else if is_lt_zero { ".lt" } else { ".ne" };
                            let hne_proof = if is_gt_zero {
                                "Int.ne_of_gt hguard"
                            } else if is_lt_zero {
                                "Int.ne_of_lt hguard"
                            } else {
                                "hguard"
                            };
                            let p_id = params[param_idx];
                            writeln!(self.out, "  intro env hass calleeEnv hbind p hp")?;
                            writeln!(self.out, "  simp only [call_{idx}_requires, List.mem_cons, List.not_mem_nil, or_false] at hp")?;
                            writeln!(self.out, "  subst hp")?;
                            writeln!(
                                self.out,
                                "  have hguard : holds env (.binOp {op} (.var {arg_var}) (.intLit 0)) := hass _ (by simp [call_{idx}_assumptions])"
                            )?;
                            writeln!(self.out, "  unfold bindArgs at hbind")?;
                            writeln!(self.out, "  cases hev : evalArgs env call_{idx}_args with")?;
                            writeln!(self.out, "  | none => simp [hev] at hbind")?;
                            writeln!(self.out, "  | some vals =>")?;
                            writeln!(self.out, "    simp only [hev, Option.bind_some] at hbind")?;
                            writeln!(self.out, "    obtain ⟨v, hvi, hvx⟩ := evalArgs_var_idx env call_{idx}_args vals {param_idx} {arg_var} hev rfl")?;
                            writeln!(self.out, "    have hvp : envLookup calleeEnv {p_id} = some v :=")?;
                            writeln!(self.out, "      envLookup_bindValues_idx call_{idx}_params vals calleeEnv {param_idx} (by decide) hbind (by decide) {p_id} v rfl hvi")?;
                            writeln!(self.out, "    cases v with")?;
                            writeln!(self.out, "    | bool b => simp [holds, eval, hvx, evalBin, evalIntBin, asInt] at hguard")?;
                            writeln!(self.out, "    | int d =>")?;
                            writeln!(self.out, "      simp only [holds, eval, hvx, evalBin, evalIntBin, asInt, Option.bind_some, Option.map_some, Option.some.injEq, Val.bool.injEq, decide_eq_true_eq] at hguard")?;
                            writeln!(self.out, "      have hne : d ≠ 0 := {hne_proof}")?;
                            writeln!(self.out, "      exact safeDivReq_iff.mpr ⟨d, hvp, hne⟩\n")?;
                        }
                    }
                }
                if *has_alias {
                    assumptions.clear();
                    mutated = true;
                }
            }
            ExprKind::Unary { op, value } => {
                mutated |= self.walk_expr(value, vars, assumptions, has_alias)?;
                if matches!(op, UnOp::AddrMut) {
                    *has_alias = true;
                    assumptions.clear();
                    mutated = true;
                }
            }
            ExprKind::Ask(value)
            | ExprKind::Fault(value)
            | ExprKind::Member { base: value, .. } => {
                mutated |= self.walk_expr(value, vars, assumptions, has_alias)?;
            }
            ExprKind::Try { base, fault, .. } => {
                mutated |= self.walk_expr(base, vars, assumptions, has_alias)?;
                if let Some(fault) = fault {
                    mutated |= self.walk_expr(fault, vars, assumptions, has_alias)?;
                }
            }
            ExprKind::Binary { left, right, .. } => {
                mutated |= self.walk_expr(left, vars, assumptions, has_alias)?;
                mutated |= self.walk_expr(right, vars, assumptions, has_alias)?;
            }
            ExprKind::Chain { first, rest } => {
                mutated |= self.walk_expr(first, vars, assumptions, has_alias)?;
                for (_, x) in rest {
                    mutated |= self.walk_expr(x, vars, assumptions, has_alias)?;
                }
            }
            ExprKind::MethodCall { base, name, args, .. } => {
                mutated |= self.walk_expr(base, vars, assumptions, has_alias)?;
                for a in args {
                    mutated |= self.walk_expr(a, vars, assumptions, has_alias)?;
                }
                if name == "mut_ref" {
                    *has_alias = true;
                    assumptions.clear();
                    mutated = true;
                } else if *has_alias {
                    assumptions.clear();
                    mutated = true;
                }
            }
            ExprKind::CallValue { callee, args } => {
                mutated |= self.walk_expr(callee, vars, assumptions, has_alias)?;
                for a in args {
                    mutated |= self.walk_expr(a, vars, assumptions, has_alias)?;
                }
                if *has_alias {
                    assumptions.clear();
                    mutated = true;
                }
            }
            ExprKind::Create { args, .. } | ExprKind::ListLit(args) => {
                for a in args {
                    mutated |= self.walk_expr(a, vars, assumptions, has_alias)?;
                }
            }
            ExprKind::Index { base, at } => {
                mutated |= self.walk_expr(base, vars, assumptions, has_alias)?;
                mutated |= self.walk_expr(at, vars, assumptions, has_alias)?;
            }
            ExprKind::Range { start, end } => {
                if let Some(start) = start {
                    mutated |= self.walk_expr(start, vars, assumptions, has_alias)?;
                }
                if let Some(end) = end {
                    mutated |= self.walk_expr(end, vars, assumptions, has_alias)?;
                }
            }
            ExprKind::StructLit { fields, .. } => {
                for (_, _, x) in fields {
                    mutated |= self.walk_expr(x, vars, assumptions, has_alias)?;
                }
            }
            ExprKind::VariantLit { base, fields, .. } => {
                mutated |= self.walk_expr(base, vars, assumptions, has_alias)?;
                for (_, _, x) in fields {
                    mutated |= self.walk_expr(x, vars, assumptions, has_alias)?;
                }
            }
            ExprKind::Str(parts) => {
                for p in parts {
                    if let StrPart::Expr(x) = p {
                        mutated |= self.walk_expr(x, vars, assumptions, has_alias)?;
                    }
                }
            }
            ExprKind::SearchCall { base, head, .. } => {
                mutated |= self.walk_expr(base, vars, assumptions, has_alias)?;
                match head.as_ref() {
                    SearchHead::Arg(arg) => {
                        mutated |= self.walk_expr(arg, vars, assumptions, has_alias)?;
                    }
                    SearchHead::Pattern { pattern, .. } => {
                        let mut pat_ass = Vec::new();
                        let mut pat_alias = *has_alias;
                        let pat_mut = self.walk_pattern(pattern, vars, &mut pat_ass, &mut pat_alias)?;
                        if pat_alias {
                            *has_alias = true;
                        }
                        if pat_mut {
                            assumptions.clear();
                            mutated = true;
                        }
                    }
                    SearchHead::Bind { pattern, cond, .. } => {
                        let mut bind_ass = Vec::new();
                        let mut bind_alias = *has_alias;
                        let mut bind_mut =
                            self.walk_pattern(pattern, vars, &mut bind_ass, &mut bind_alias)?;
                        let mut bind_vars = vars.clone();
                        for (name, _) in pattern.bindings() {
                            bind_vars.insert(name, None);
                        }
                        bind_mut |=
                            self.walk_expr(cond, &bind_vars, &mut bind_ass, &mut bind_alias)?;
                        if bind_alias {
                            *has_alias = true;
                        }
                        if bind_mut {
                            assumptions.clear();
                            mutated = true;
                        }
                    }
                }
            }
            ExprKind::Match(m) => {
                mutated |= self.walk_expr(&m.scrutinee, vars, assumptions, has_alias)?;
                let mut any_arm_mut = false;
                let mut any_arm_alias = *has_alias;
                for arm in &m.arms {
                    mutated |= self.walk_pattern(&arm.pattern, vars, assumptions, has_alias)?;
                    any_arm_alias |= *has_alias;
                    let mut arm_vars = vars.clone();
                    for (name, _) in arm.pattern.bindings() {
                        arm_vars.insert(name, None);
                    }
                    let mut arm_ass = assumptions.clone();
                    let mut arm_alias = *has_alias;
                    any_arm_mut |=
                        self.walk_expr(&arm.value, &arm_vars, &mut arm_ass, &mut arm_alias)?;
                    any_arm_alias |= arm_alias;
                }
                if any_arm_alias {
                    *has_alias = true;
                }
                if any_arm_mut {
                    assumptions.clear();
                    mutated = true;
                }
            }
            ExprKind::Block(b) => {
                let mut local_vars = vars.clone();
                let mut local_lits = BTreeMap::new();
                if self.walk_block(b, &mut local_vars, &mut local_lits, assumptions, has_alias)? {
                    mutated = true;
                }
            }
            ExprKind::ChainCall { base, block, .. } => {
                mutated |= self.walk_expr(base, vars, assumptions, has_alias)?;
                let mut local_vars = vars.clone();
                for (name, _) in &block.params {
                    local_vars.insert(name.clone(), None);
                }
                let mut local_lits = BTreeMap::new();
                let mut local_ass = assumptions.clone();
                let mut local_alias = *has_alias;
                if self.walk_block(
                    &block.body,
                    &mut local_vars,
                    &mut local_lits,
                    &mut local_ass,
                    &mut local_alias,
                )? {
                    assumptions.clear();
                    mutated = true;
                }
                if local_alias {
                    *has_alias = true;
                }
            }
            ExprKind::Arena(a) => {
                mutated |= self.walk_expr(&a.cap, vars, assumptions, has_alias)?;
                mutated |= self.walk_expr(&a.site, vars, assumptions, has_alias)?;
                let mut local_vars = vars.clone();
                local_vars.insert(a.binding.clone(), None);
                let mut local_lits = BTreeMap::new();
                if self.walk_block(&a.body, &mut local_vars, &mut local_lits, assumptions, has_alias)? {
                    mutated = true;
                }
            }
            ExprKind::Fn(anon) => {
                self.walk_params_body(&anon.function.params, &anon.function.requires, &anon.function.body)?;
            }
        }
        Ok(mutated)
    }

    fn walk_pattern(
        &mut self,
        pat: &fortis_tree::Pattern,
        vars: &BTreeMap<String, Option<usize>>,
        assumptions: &mut Vec<UserExpr>,
        has_alias: &mut bool,
    ) -> Result<bool, Failure> {
        use fortis_tree::Pattern;
        let mut mutated = false;
        match pat {
            Pattern::Literal(e) => {
                mutated |= self.walk_expr(e, vars, assumptions, has_alias)?;
            }
            Pattern::Range { start, end, .. } => {
                mutated |= self.walk_expr(start, vars, assumptions, has_alias)?;
                if let Some(end) = end {
                    mutated |= self.walk_expr(end, vars, assumptions, has_alias)?;
                }
            }
            Pattern::Record { fields, .. } => {
                for field in fields {
                    mutated |= self.walk_pattern(&field.pattern, vars, assumptions, has_alias)?;
                }
            }
            Pattern::VariantWith { base, args, .. } => {
                mutated |= self.walk_expr(base, vars, assumptions, has_alias)?;
                for arg in args {
                    mutated |= self.walk_pattern(arg, vars, assumptions, has_alias)?;
                }
            }
            Pattern::Fault { inner, .. } => {
                mutated |= self.walk_pattern(inner, vars, assumptions, has_alias)?;
            }
            Pattern::Wildcard
            | Pattern::Bind { .. }
            | Pattern::Unit(_)
            | Pattern::Absent(_)
            | Pattern::Typed { .. } => {}
        }
        Ok(mutated)
    }
}

fn prove_contracts(entry: &Path, output: &Path) -> Result<u8, Failure> {
    let mut sink = Sink::new();
    let (sources, program) = load_program(entry, &mut sink)?;
    let _resolution = (!sink.has_errors()).then(|| fortis_check::check(&program, &mut sink));
    if sink.has_errors() {
        eprintln!("{}", fortis_diagnostics::render_files(&sources, sink.diagnostics()));
        return Ok(2);
    }
    let mut consts = BTreeMap::new();
    let empty_vars = BTreeMap::new();
    for c in &program.consts {
        if is_vc_scalar(&c.ty)
            && let Some(ue) = translate_user_expr(&c.value, &empty_vars, &consts)
            && ue.is_closed()
            && let Some(val) = ue.eval_in(&[])
        {
            consts.insert(c.name.clone(), val);
        }
    }
    let mut callees = BTreeMap::new();
    for f in &program.functions {
        if f.requires.is_empty() {
            continue;
        }
        let all_scalar = f.params.iter().all(|p| is_vc_scalar(&p.ty));
        let translated = if all_scalar {
            let mut pvars = BTreeMap::new();
            let mut pids = Vec::with_capacity(f.params.len());
            for (i, p) in f.params.iter().enumerate() {
                pvars.insert(p.name.clone(), Some(i));
                pids.push(i);
            }
            f.requires
                .iter()
                .map(|r| translate_user_expr(r, &pvars, &consts))
                .collect::<Option<Vec<UserExpr>>>()
                .map(|reqs| (pids, reqs))
        } else {
            None
        };
        callees.insert(f.name.clone(), translated);
    }
    let mut emitter = VcEmitter {
        sources: &sources,
        consts,
        callees,
        out: CONTRACTS_VC_HEADER.to_owned(),
        next_var: 0,
        calls: 0,
        proved: 0,
        unproved: 0,
        outside_fragment: 0,
    };
    let mut imported_skipped = 0usize;
    for f in &program.functions {
        if f.name_span.file != 0 {
            imported_skipped += 1;
            continue;
        }
        emitter.walk_params_body(&f.params, &f.requires, &f.body)?;
    }
    for c in &program.consts {
        if c.name_span.file != 0 {
            imported_skipped += 1;
            continue;
        }
        let vars = BTreeMap::new();
        let mut ass = Vec::new();
        let mut has_alias = false;
        emitter.walk_expr(&c.value, &vars, &mut ass, &mut has_alias)?;
    }
    for t in &program.types {
        if t.name_span.file != 0 {
            imported_skipped += 1;
            continue;
        }
        for field in &t.fields {
            if let Some(default) = &field.default {
                let vars = BTreeMap::new();
                let mut ass = Vec::new();
                let mut has_alias = false;
                emitter.walk_expr(default, &vars, &mut ass, &mut has_alias)?;
            }
        }
        if let Some(make) = &t.make {
            emitter.walk_params_body(&make.params, &[], &make.body)?;
        }
        for method in &t.methods {
            emitter.walk_params_body(&method.params, &[], &method.body)?;
        }
    }
    for e in &program.enums {
        if e.name_span.file != 0 {
            imported_skipped += 1;
            continue;
        }
        for variant in &e.variants {
            for field in &variant.fields {
                if let Some(default) = &field.default {
                    let vars = BTreeMap::new();
                    let mut ass = Vec::new();
                    let mut has_alias = false;
                    emitter.walk_expr(default, &vars, &mut ass, &mut has_alias)?;
                }
            }
        }
    }
    for test in &program.tests {
        if test.name_span.file != 0 {
            imported_skipped += 1;
            continue;
        }
        let mut vars = BTreeMap::new();
        let mut list_lits = BTreeMap::new();
        let mut ass = Vec::new();
        let mut has_alias = false;
        emitter.walk_block(&test.body, &mut vars, &mut list_lits, &mut ass, &mut has_alias)?;
    }
    fs::write(output, &emitter.out).map_err(|err| format!("{}: {err}", output.display()))?;
    let status = if emitter.unproved > 0 || emitter.outside_fragment > 0 {
        "partial"
    } else if imported_skipped > 0 {
        "complete-entry"
    } else {
        "complete-program"
    };
    println!(
        "contracts-vc ({status}): calls={} proved={} unproved={} outside_fragment={} imported_skipped={imported_skipped}",
        emitter.calls, emitter.proved, emitter.unproved, emitter.outside_fragment
    );
    Ok(0)
}

fn run() -> Result<u8, Failure> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let usage = "usage: diff-rust [--verify-file <path.ft> | --verify-corpus <dir> ... | --emit-cert [--include-imports] <file.ft> <out.lean> | --prove-contracts <file.ft> <out.lean>] \
                 [--lean-exe <command> [args...]]";
    let (mode, lean) = match args.iter().position(|arg| arg == "--lean-exe") {
        Some(index) => {
            let [exe, extra @ ..] = &args[index + 1..] else {
                return Err(usage.into());
            };
            if exe.is_empty() {
                return Err(usage.into());
            }
            (&args[..index], Some((Path::new(exe), extra)))
        }
        None => (args.as_slice(), None),
    };
    if let [flag, input, output] = mode
        && flag == "--prove-contracts"
    {
        let entry = Path::new(input);
        let output = Path::new(output);
        return on_verification_stack(|| prove_contracts(entry, output));
    }
    if let [flag, rest @ ..] = mode
        && flag == "--emit-cert" {
        let (input, output, include_imports) = match rest {
            [input, output] if input != "--include-imports" => (input, output, false),
            [option, input, output] if option == "--include-imports" => (input, output, true),
            _ => return Err(usage.into()),
        };
        let entry = Path::new(input);
        let output = Path::new(output);
        return on_verification_stack(|| match lean {
            Some(lean) => with_lean(lean, |reply| emit_certificate(entry, output, include_imports, Some(reply))),
            None => emit_certificate(entry, output, include_imports, None),
        });
    }
    let mut files = BTreeSet::new();
    let single = match mode {
        [] => {
            on_verification_stack(|| synthetic(lean))?;
            return Ok(0);
        }
        [flag, path] if flag == "--verify-file" => {
            files.insert(PathBuf::from(path));
            true
        }
        [flag, first, rest @ ..] if flag == "--verify-corpus" => {
            for dir in std::iter::once(first).chain(rest) {
                collect_lang(&std::path::absolute(dir)?, &mut files)?;
            }
            false
        }
        _ => return Err(usage.into()),
    };
    let started = Instant::now();
    let (counts, invalid) = on_verification_stack(|| {
        if let Some(lean) = lean {
            with_lean(lean, |reply| verify_files(&files, single, true, reply))
        } else {
            verify_files(&files, single, false, &mut local_reply)
        }
    })?;
    if invalid {
        return Ok(2);
    }
    let [g, f, bound, permits, accepts, tag, opt, offsets, lr_meas, lr_offsets, fv, fr] = counts.queries;
    let mode = if lean.is_some() {
        "Lean 4"
    } else {
        "Rust self-check"
    };
    let status = if counts.mismatches == 0 {
        "ok"
    } else {
        "failed"
    };
    println!("{status}: {mode}, {:.3}s", started.elapsed().as_secs_f64());
    println!(
        "files={} valid={} skipped_invalid={}",
        counts.files, counts.valid, counts.skipped_invalid
    );
    println!(
        "bodies={} functions={} functions_well_formed={} graphs_well_formed={} graphs_partial={} bodies_untranslated={} \
        bindings_outside_fragment={} contracts_outside_fragment={} layouts_outside_fragment={}",
        counts.bodies,
        counts.functions,
        counts.functions_well_formed,
        counts.graphs_well_formed,
        counts.graphs_partial,
        counts.bodies_untranslated,
        counts.bindings_outside_fragment,
        counts.contracts_outside_fragment,
        counts.layouts_outside_fragment
    );
    println!(
        "G_RUN={g} F_RUN={f} C_BOUND={bound} C_PERMITS={permits} C_ACCEPTS={accepts} \
        L_TAG={tag} L_OPT={opt} L_OFFSETS={offsets} LR_MEAS={lr_meas} LR_OFFSETS={lr_offsets} FV_RUN={fv} FR_RUN={fr} matches={} mismatches={}",
        counts.matches, counts.mismatches
    );
    let [g, f, bound, permits, accepts, tag, opt, offsets, lr_meas, lr_offsets, fv, fr] = counts.requests;
    println!("requests: G_RUN={g} F_RUN={f} C_BOUND={bound} C_PERMITS={permits} C_ACCEPTS={accepts} \
        L_TAG={tag} L_OPT={opt} L_OFFSETS={offsets} LR_MEAS={lr_meas} LR_OFFSETS={lr_offsets} FV_RUN={fv} FR_RUN={fr}");
    Ok(u8::from(counts.mismatches > 0))
}

fn on_verification_stack<T: Send>(
    run: impl FnOnce() -> Result<T, Failure> + Send,
) -> Result<T, Failure> {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .name("verify-fortis".into())
            .stack_size(64 * 1024 * 1024)
            .spawn_scoped(scope, run)?
            .join()
            .map_err(|_| "verification thread panicked")?
    })
}

fn main() -> std::process::ExitCode {
    match run() {
        Ok(status) => status.into(),
        Err(err) => {
            eprintln!("diff-rust: {err}");
            std::process::ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::synthetic_status;

    #[test]
    fn synthetic_status_separates_self_check_from_lean_comparison() {
        assert_eq!(synthetic_status(true, 5), ("ok", 5));
        assert_eq!(synthetic_status(false, 5), ("Rust self-check", 0));
    }
}
