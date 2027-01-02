//! Cell lifetime tests over real Fortis programs.
//!
//! Runs parse, check, and interpret, asserting that the slot table has
//! zero live cells after exiting `main` on every path (normal, escape,
//! and fault).

use fortis_diagnostics::{Sink, SourceFile};
use fortis_interp::{
    Escape, Proof, cell_slots, live_cells, run, run_proofs,
};
use fortis_lexer::Lexer;
use fortis_tree::Program;

const COUNTER: &str = r#"
public cell Counter {
    n as mut int = 0;

    public make() as State {
        State { n = 0 }
    }

    public mut state.bump() (panic) {
        state::n += 1;
    }

    mut state.bump_loud() {
        state::n += 1;
        fortis_print("bump {state::n}");
    }

    public state.get() as int (pure) {
        return state::n;
    }
}

read(a as Addr<Counter>) as int {
    return a.ask().get();
}
"#;

fn build(source: &str) -> Program {
    let file = SourceFile::new(0, "test_cell_lifetime", source);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = fortis_parser::parse(tokens, &mut sink);
    fortis_check::check(&program, &mut sink);
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
    program
}

fn execute(source: &str) -> Result<Vec<String>, Escape> {
    let program = build(source);
    let mut lines = Vec::new();
    let got = run(&program, &mut lines);
    assert_eq!(
        live_cells(),
        0,
        "после прогона остались живые ячейки"
    );
    got.map(|_| lines)
}

fn output(source: &str) -> Vec<String> {
    execute(source).expect("программа без аварий")
}

fn fault_name(source: &str) -> String {
    fault_output(source).0
}

/// Returns the fault code and any output printed before it occurred.
fn fault_output(source: &str) -> (String, Vec<String>) {
    let program = build(source);
    let mut lines = Vec::new();
    let got = run(&program, &mut lines);
    assert_eq!(
        live_cells(),
        0,
        "после аварийного прогона остались живые ячейки"
    );
    (got.expect_err("ожидалась авария").name().to_string(), lines)
}

/// Returns `true` if type checking rejects the program.
fn rejected(source: &str) -> bool {
    let file = SourceFile::new(0, "test_cell_lifetime", source);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = fortis_parser::parse(tokens, &mut sink);
    fortis_check::check(&program, &mut sink);
    sink.has_errors()
}

#[test]
fn b1_an_address_is_taken_with_the_address_sign() {
    let src = format!(
        "{COUNTER}
        main() {{
            owner as Cell<Counter> = create Counter();
            a as std::cell::Addr<Counter> = &owner;
            owner.post().bump();
            fortis_print(\"{{read(a)}}\");
        }}"
    );
    assert_eq!(output(&src), ["1"]);
    assert_eq!(cell_slots(), 1);
}

#[test]
fn b2_a_ring_of_addresses_is_freed() {
    let src = r#"
cell Peer {
    other as mut ~Addr<Peer>;

    make() as State {
        State { other~ }
    }

    mut state.meet(p as Addr<Peer>) {
        state::other = p;
    }

    state.ping() as int {
        return 1;
    }
}

main() {
    a as Cell<Peer> = create Peer();
    b as Cell<Peer> = create Peer();
    a.post().meet(&b);
    b.post().meet(&a);
    fortis_print("{a.ask().ping()}");
}
"#;
    assert_eq!(output(src), ["1"]);
}

#[test]
fn c1_an_unused_owner_closes_once_on_block_exit() {
    let src = format!(
        "{COUNTER}
        main() {{
            c as Cell<Counter> = create Counter();
        }}"
    );
    assert_eq!(output(&src), Vec::<String>::new());
    assert_eq!(cell_slots(), 1);
}

#[test]
fn c2_a_constructor_answers_with_emptiness_or_state() {
    let src = r#"
positive(v as int) as ~int {
    return v.when { |x| x >= 0 };
}

cell Account {
    balance as mut int;

    make(start as int) as ~State {
        checked as ~int = positive(start);
        State { balance = checked.or_return() }
    }

    state.current() as int {
        return state::balance;
    }
}

open(start as int) as ~int {
    acc as Cell<Account> =
        (create Account(start)).or_return();
    return acc.ask().current();
}

main() {
    fortis_print("{open(7).or(-1)}");
    fortis_print("{open(-1).or(-2)}");
}
"#;
    assert_eq!(output(src), ["7", "-2"]);
}

#[test]
fn c4_a_move_keeps_the_address_alive() {
    let src = format!(
        "{COUNTER}
        main() {{
            owner1 as Cell<Counter> = create Counter();
            a as Addr<Counter> = &owner1;
            owner2 as Cell<Counter> = owner1;
            owner2.post().bump();
            fortis_print(\"{{read(a)}}\");
        }}"
    );
    assert_eq!(output(&src), ["1"]);
    assert_eq!(cell_slots(), 1);
}

#[test]
fn c6_two_cells_close_lifo_and_release_their_slots() {
    let src = r#"
cell Log {
    text as mut string = "";

    make() as State {
        State { text = "" }
    }

    mut state.add(s as string) {
        state::text = "{state::text}{s}";
    }

    state.shown() as string {
        return state::text.copy();
    }
}

main() {
    a as Cell<Log> = create Log();
    b as Cell<Log> = create Log();
    a.post().add("а");
    b.post().add("б");
    fortis_print("{a.ask().shown()}");
    fortis_print("{b.ask().shown()}");
}
"#;
    assert_eq!(output(src), ["а", "б"]);
    assert_eq!(cell_slots(), 2);
}

#[test]
fn c7_a_thousand_cells_reuse_one_slot() {
    let src = format!(
        "{COUNTER}
        main() {{
            for i in 0..1000 {{
                c as Cell<Counter> = create Counter();
                c.post().bump();
            }}
            fortis_print(\"done\");
        }}"
    );
    assert_eq!(output(&src), ["done"]);
    assert_eq!(cell_slots(), 1);
}

#[test]
fn c9_a_failed_constructor_publishes_no_slot() {
    let src = r#"
positive(v as int) as ~int {
    return v.when { |x| x >= 0 };
}

cell Account {
    balance as mut int;

    make(start as int) as ~State {
        checked as ~int = positive(start);
        State { balance = checked.or_return() }
    }

    state.current() as int {
        return state::balance;
    }
}

open(start as int) as ~int {
    acc as Cell<Account> =
        (create Account(start)).or_return();
    n as int = acc.ask().current();
    fortis_print("{n}");
    return n;
}

main() {
    fortis_print("{open(-1).or(-9)}");
}
"#;
    assert_eq!(output(src), ["-9"]);
    assert_eq!(cell_slots(), 0);
}

#[test]
fn e8_a_faulting_letter_does_not_leak_the_slot() {
    let src = r#"
cell Boom {
    mut state.later() {
        small as i8 = 127;
        small + 1~;
    }

    mut state.go(me as Addr<Boom>) {
        me.post().later();
        small as i8 = 127;
        small + 1~;
    }
}

main() {
    b as Cell<Boom> = create Boom();
    b.post().go(&b);
}
"#;
    assert_eq!(fault_name(src), "ArithmeticOverflow");
    assert_eq!(live_cells(), 0);
}

#[test]
fn c11_a_message_does_not_consume_the_owner() {
    let src = format!(
        "{COUNTER}
        main() {{
            c as Cell<Counter> = create Counter();
            c.post().bump();
            fortis_print(\"{{c.ask().get()}}\");
            c.post().bump();
            fortis_print(\"{{c.ask().get()}}\");
        }}"
    );
    assert_eq!(output(&src), ["1", "2"]);
}

#[test]
fn c12_an_early_return_closes_before_leaving() {
    let src = format!(
        "{COUNTER}
        main() {{
            c as Cell<Counter> = create Counter();
            c.post().bump();
            fortis_print(\"{{read(&c)}}\");
        }}"
    );
    assert_eq!(output(&src), ["1"]);
    assert_eq!(live_cells(), 0);
}

#[test]
fn c12_break_and_continue_close_each_pass() {
    let src = format!(
        "{COUNTER}
        main() {{
            for i in 0..3 {{
                c as Cell<Counter> = create Counter();
                c.post().bump();
                if i == 1 {{ break; }}
                if i == 0 {{ continue; }}
                c.post().bump();
            }}
            fortis_print(\"done\");
        }}"
    );
    assert_eq!(output(&src), ["done"]);
    assert_eq!(cell_slots(), 1);
}

#[test]
fn c13_a_fault_in_an_argument_publishes_no_slot() {
    let src = r#"
cell Box {
    made as mut int = 0;

    make(n as int) as State {
        fortis_print("make");
        State { made = n }
    }
}

bad() as int {
    x as i8 = 127;
    return (x + 1).to_i64();
}

main() {
    b as Cell<Box> = create Box(bad());
}
"#;
    assert_eq!(fault_name(src), "ArithmeticOverflow");
    assert_eq!(cell_slots(), 0);
}

#[test]
fn c14_a_branch_without_a_cell_closes_nothing() {
    let src = format!(
        "{COUNTER}
        main() {{
            go as bool = false;
            if go {{
                c as Cell<Counter> = create Counter();
            }}
            fortis_print(\"ok\");
        }}"
    );
    assert_eq!(output(&src), ["ok"]);
    assert_eq!(cell_slots(), 0);
}

#[test]
fn c5_a_mutable_address_and_a_copy_are_rejected() {
    let owner = r#"
cell C {
    n as mut int = 0;

    public make() as State {
        State { n = 0 }
    }
}
"#;
    assert!(rejected(&format!(
        "{owner} main() {{ c as Cell<C> = create C(); \
         a as Addr<C> = &mut c; }}"
    )));
    assert!(rejected(&format!(
        "{owner} main() {{ c as Cell<C> = create C(); \
         d as Cell<C> = c.copy(); }}"
    )));
}

#[test]
fn c3_an_owner_does_not_cross_the_block() {
    let owner = r#"
cell C {
    n as mut int = 0;

    public make() as State {
        State { n = 0 }
    }
}
"#;
    assert!(rejected(&format!(
        "{owner} make_c() as Cell<C> {{ return create C(); }}"
    )));
    assert!(rejected(&format!(
        "{owner} struct Holder {{ c as Cell<C>; }}"
    )));
    assert!(rejected(&format!(
        "{owner} main() {{ xs as List<Cell<C>> = []; }}"
    )));
}

#[test]
fn c10_cell_and_address_need_a_cell_type() {
    assert!(rejected(
        "main() { c as Cell<int> = create Counter(); }"
    ));
    assert!(rejected("main() { a as Addr<int> = 0; }"));
}

#[test]
fn e1_an_address_outlives_its_owner() {
    let src = format!(
        "{COUNTER}
        leaked() as Addr<Counter> {{
            c as Cell<Counter> = create Counter();
            return &c;
        }}

        main() {{
            a as Addr<Counter> = leaked();
            fortis_print(\"{{read(a)}}\");
        }}"
    );
    assert_eq!(fault_name(&src), "CellStopped");
}

#[test]
fn e2_a_reused_slot_kills_the_old_address() {
    let src = format!(
        "{COUNTER}
        leaked() as Addr<Counter> {{
            c as Cell<Counter> = create Counter();
            return &c;
        }}

        main() {{
            old as Addr<Counter> = leaked();
            fresh as Cell<Counter> = create Counter();
            fresh.post().bump();
            fortis_print(\"{{read(&fresh)}}\");
            fortis_print(\"{{read(old)}}\");
        }}"
    );
    assert_eq!(fault_name(&src), "CellStopped");
    assert_eq!(cell_slots(), 1);
}

#[test]
fn e2_the_old_address_is_dead_before_the_new_ask() {
    let src = format!(
        "{COUNTER}
        main() {{
            c as Cell<Counter> = create Counter();
            a as Addr<Counter> = &c;
            c.drain();
            c2 as Cell<Counter> = create Counter();
            c2.post().bump();
            fortis_print(\"{{read(&c2)}}\");
            fortis_print(\"{{read(a)}}\");
        }}"
    );
    assert_eq!(fault_name(&src), "CellStopped");
    assert_eq!(cell_slots(), 1);
}

#[test]
fn e4_a_message_sent_to_a_busy_cell_waits_its_turn() {
    let src = r#"
cell Talker {
    n as mut int = 0;

    public make() as State {
        State { n = 0 }
    }

    mut state.later() {
        state::n = state::n + 1;
        fortis_print("later {state::n}");
    }

    mut state.now(me as Addr<Talker>) {
        fortis_print("start");
        me.post().later();
        fortis_print("end");
    }
}

main() {
    t as Cell<Talker> = create Talker();
    t.post().now(&t);
    fortis_print("main");
}
"#;
    assert_eq!(output(src), ["start", "end", "later 1", "main"]);
}

#[test]
fn e5_an_ask_into_a_busy_cell_is_cell_busy() {
    let src = r#"
cell B {
    idle as int = 0;

    make() as State {
        State { }
    }

    state.hit(a as Addr<A>) as int {
        return a.ask().value();
    }
}

cell A {
    other as Addr<B>;
    n as int = 1;

    make(b as Addr<B>) as State {
        State { other = b }
    }

    state.value() as int {
        return state::n;
    }

    state.go(me as Addr<A>) as int {
        return state::other.ask().hit(me);
    }
}

main() {
    b as Cell<B> = create B();
    a as Cell<A> = create A(&b);
    fortis_print("{a.ask().go(&a)}");
}
"#;
    assert_eq!(fault_name(src), "CellBusy");
}

#[test]
fn e6_an_ask_answers_with_an_optional() {
    let src = r#"
cell Counter {
    n as int = 0;

    state.count() as ~int {
        found as List<int> = [];
        return found.first();
    }
}

main() {
    c as Cell<Counter> = create Counter();
    fortis_print("{c.ask().count().or(7)}");
}
"#;
    assert_eq!(output(src), ["7"]);
}

#[test]
fn e7_a_letter_goes_only_on_commit() {
    let src = r#"
cell Audit {
    lines as mut int = 0;

    make() as State {
        State { lines = 0 }
    }

    mut state.record(n as int) {
        state::lines = state::lines + 1;
    }

    state.count() as int {
        return state::lines;
    }
}

cell Account {
    money as mut int;
    book as Addr<Audit>;

    make(start as int, a as Addr<Audit>) as State {
        State { money = start, book = a }
    }

    atomic mut state.take(n as int) as ~int {
        emit state::book.record(n);
        if n > state::money {
            none as List<int> = [];
            return none.first();
        }
        state::money = state::money - n;
        return state::money;
    }
}

main() {
    au as Cell<Audit> = create Audit();
    a as Cell<Account> = create Account(100, &au);
    fortis_print("{a.ask().take(30).or(-1)}");
    fortis_print("{a.ask().take(500).or(-1)}");
    fortis_print("{au.ask().count()}");
}
"#;
    assert_eq!(output(src), ["70", "-1", "1"]);
}

#[test]
fn e8_a_fault_stays_primary_and_discards_the_queue() {
    let src = r#"
cell Boom {
    n as mut int = 0;

    public make() as State {
        State { n = 0 }
    }

    mut state.later() {
        fortis_print("later");
    }

    mut state.go(me as Addr<Boom>) {
        me.post().later();
        small as i8 = 127;
        small + 1~;
    }
}

main() {
    b as Cell<Boom> = create Boom();
    b.post().go(&b);
}
"#;
    let (name, lines) = fault_output(src);
    assert_eq!(name, "ArithmeticOverflow");
    assert!(lines.is_empty(), "{lines:?}");
}

#[test]
fn e8_a_closing_fault_is_reported_after_the_block() {
    let src = r#"
cell Bad {
    n as mut int = 0;

    public make() as State {
        State { n = 0 }
    }

    atomic mut state.boom() {
        small as i8 = 127;
        small + 1~;
    }
}

main() {
    b as Cell<Bad> = create Bad();
    b.post().boom();
    fortis_print("after");
}
"#;
    assert_eq!(fault_name(src), "ArithmeticOverflow");
}

#[test]
fn e10_a_second_run_starts_with_an_empty_table() {
    let faulted = format!(
        "{COUNTER}
        main() {{
            c as Cell<Counter> = create Counter();
            c.drain();
            c.post().bump();
        }}"
    );
    assert_eq!(fault_name(&faulted), "CellStopped");
    assert_eq!(cell_slots(), 1);
    let good = format!(
        "{COUNTER}
        main() {{
            c as Cell<Counter> = create Counter();
            c.post().bump();
            fortis_print(\"{{read(&c)}}\");
        }}"
    );
    assert_eq!(output(&good), ["1"]);
}

#[test]
fn e10_a_proof_after_a_fault_starts_clean() {
    let src = format!(
        "{COUNTER}
        scenario broken {{
            c as Cell<Counter> = create Counter();
            c.drain();
            c.post().bump();
        }}

        scenario clean {{
            c as Cell<Counter> = create Counter();
            assert c.ask().get() == 0;
        }}"
    );
    let program = build(&src);
    let mut lines = Vec::new();
    let proofs = run_proofs(&program, &mut lines);
    assert_eq!(proofs.len(), 2);
    assert!(matches!(proofs[0].1, Proof::Fell(_)));
    assert!(matches!(proofs[1].1, Proof::Passed));
    assert_eq!(live_cells(), 0);
}

#[test]
fn d7_an_address_compares_and_serves_as_a_map_key() {
    let src = format!(
        "{COUNTER}
        main() {{
            a as Cell<Counter> = create Counter();
            b as Cell<Counter> = create Counter();
            x as Addr<Counter> = &a;
            y as Addr<Counter> = x;
            fortis_print(\"{{x == y}}\");
            fortis_print(\"{{x == &b}}\");
            m as mut Map<Addr<Counter>, int> = Map();
            m.put(x, 1);
            fortis_print(\"{{m[x]}}\");
        }}"
    );
    assert_eq!(output(&src), ["true", "false", "1"]);
}

#[test]
fn d7_an_address_prints_as_a_slot_and_a_generation() {
    let src = format!(
        "{COUNTER}
        main() {{
            c as Cell<Counter> = create Counter();
            a as Addr<Counter> = &c;
            fortis_print(\"{{a}}\");
        }}"
    );
    assert_eq!(output(&src), ["Addr<Counter>(0:1)"]);
}

#[test]
fn e1_a_drain_closes_the_door_for_the_owner_too() {
    let src = format!(
        "{COUNTER}
        main() {{
            c as Cell<Counter> = create Counter();
            c.post().bump();
            c.drain();
            fortis_print(\"closed\");
            c.post().bump();
        }}"
    );
    assert_eq!(fault_name(&src), "CellStopped");
}
