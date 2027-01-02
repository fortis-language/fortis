//! Typed MIR-VM interpreter for Fortis.
//!
//! Executes lowered, checked MIR graphs directly according to the language
//! rules, sharing value representations and runtime helpers with the
//! constant evaluator and proof runner.

use std::cell::{Cell, RefCell};
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};

mod arena_sizes;
pub mod cell_table;
use cell_table::{CellAddr, CellError, CellTable};
mod fast_hash;
mod const_data;
mod const_eval;
mod vm;
pub use vm::{MirBody, MirUnit, lowered};
pub use const_data::{ConstValues, Frozen};
pub use const_eval::{
    CONST_BUDGET, ConstStop, const_values, prepare_consts, unmet_requires,
};

use fortis_check::{CheckArtifact, IntWidth, Ty};
use fortis_diagnostics::{Span, codes};
use fortis_trap::{Cause, Reason};
use fortis_tree::text_show::{CHAR_QUOTE, Depth, STRING_QUOTE, quoted};
use fortis_tree::{
    BinOp, Numeric, Program, TypeExpr, TypeExprKind, UnOp,
};

pub use fortis_check::Decimal;

/// Optional value `~T`: either present or empty with a cause.
///
/// Emptiness always carries a cause created by the operation that
/// produced it. Equality compares presence only: two empty values are
/// equal regardless of their causes.
#[derive(Debug, Clone)]
pub enum Opt {
    Some(Box<Value>),
    Empty(Cause),
    /// A named fault: which one, its payload and cause.
    Fault {
        fault: Rc<str>,
        value: Box<Value>,
        cause: Cause,
    },
}

impl Value {
    /// Takes the inner `Opt` from `~T`, leaving emptiness in its place.
    ///
    /// `Value` uses an iterative `Drop` implementation, so moving its
    /// payload requires replacement. Returns `None` if `self` is not `~T`.
    pub(crate) fn take_opt(&mut self) -> Option<Opt> {
        let Value::Opt(inside) = self else {
            return None;
        };
        let stand_in = Cause::new(Reason::LetGo, UNPLACED)
            .expect("an absence reason can be a value");
        Some(std::mem::replace(inside, Opt::Empty(stand_in)))
    }
}

impl PartialEq for Opt {
    fn eq(&self, other: &Opt) -> bool {
        match (self, other) {
            (Opt::Some(a), Opt::Some(b)) => a == b,
            (Opt::Empty(_), Opt::Empty(_)) => true,
            (
                Opt::Fault {
                    fault: af,
                    value: av,
                    ..
                },
                Opt::Fault {
                    fault: bf,
                    value: bv,
                    ..
                },
            ) => af == bf && av == bv,
            _ => false,
        }
    }
}

/// Runtime value representation.
///
/// Integers carry their bit width alongside the value because width
/// determines overflow behavior at each operation without querying the
/// type checker.
#[derive(Debug, Clone, PartialEq)]
pub enum Value {
    Bool(bool),
    Int(i128, IntWidth),
    /// Floating-point value paired with its bit width (`32` or `64`).
    ///
    /// Arithmetic runs in `f64`, and the stored width rounds results back to
    /// `f32` precision where declared so `f32` preserves its exact semantics.
    Float(f64, u32),
    Dec(Decimal),
    Char(char),
    /// Immutable string shared via `Rc` rather than copied.
    ///
    /// Reading a binding or passing an argument incurs no allocation; new
    /// storage is allocated only when an operation (such as interpolation)
    /// constructs a new string.
    Str(Rc<String>),
    /// Text shown in place, rendered when the literal is made.
    Text {
        said: Rc<String>,
        at: Span,
    },
    Function {
        target: usize,
        environment: Option<Rc<[Value]>>,
    },
    /// Enum variant value: enum name, variant name, and optional payload.
    ///
    /// Payload data is stored inline rather than behind an indirection
    /// because variants are value types.
    Variant {
        enum_name: String,
        variant: String,
        fields: Vec<(String, Value)>,
    },
    /// Reference-counted list with interior mutability.
    ///
    /// Wrapped in `Rc` so assignment (`b as List<int> = a`) transfers the
    /// handle without hidden O(n) copying; deep/shallow copies are explicit.
    /// An optional element type name is preserved even when empty so a
    /// subsequent `push` knows the element type.
    List(Rc<RefCell<Vec<Value>>>, Option<String>),
    /// Ordered map storing key-value pairs in insertion order.
    ///
    /// Backed by a `Vec` rather than a hash table so iteration order is
    /// deterministic and identical across all platforms. Optional key and
    /// value type names are kept for empty maps.
    Map(Rc<RefCell<Vec<(Value, Value)>>>, Option<(String, String)>, bool),
    /// Struct (record) value whose fields are stored inline in declaration order.
    ///
    /// Field order matches declaration order because names are already
    /// validated, enabling direct printing and comparison without map lookups.
    Struct {
        type_name: String,
        fields: Vec<(String, Value)>,
    },
    /// Reference to an entity instance; assignment copies the handle, not the fields.
    ///
    /// `Rc` provides shared ownership and `RefCell` provides mutation
    /// through any alias pointing to the same entity.
    Entity {
        type_name: String,
        fields: Rc<RefCell<Vec<(String, Value)>>>,
    },
    /// Optional value or emptiness.
    ///
    /// Emptiness is a distinct variant rather than a sentinel value, so it
    /// can never be confused with a number or string.
    Opt(Opt),
    /// Emptiness cause exposed to `.or_else { |why| ... }` blocks.
    Cause(Cause),
    /// Integer range with `i128` bounds and an inclusive-end flag.
    ///
    /// Bounds travel as `i128` with the loop variable width stored
    /// separately. Storing inclusivity as a boolean instead of adding `1`
    /// to the end avoids overflowing `i128::MAX` on single-value ranges.
    Range {
        next: i128,
        end: i128,
        through: bool,
        width: IntWidth,
    },
    /// Capacity in bytes. Kept distinct from plain integers so a byte budget
    /// cannot silently masquerade as an arbitrary number.
    Resource(i128),
    /// Arena backing storage, alive for the duration of the arena body.
    Arena(Rc<RefCell<Store>>),
    /// Non-owning view (`Span`/`MutSpan`) into arena storage.
    ///
    /// The backing store is held via `Rc`; the arena itself owns it and
    /// invalidates it when the arena body finishes.
    Span {
        store: Rc<RefCell<Store>>,
        from: usize,
        len: usize,
        writable: bool,
    },
    /// Isolated cell handle representing its single owner.
    ///
    /// State lives in the slot table; this value stores only the slot index
    /// and generation. The owner closes the cell in LIFO order at block exit.
    Cell {
        type_name: String,
        addr: CellAddr,
    },
    /// Copyable, non-owning cell address (`&c`).
    ///
    /// Holds only `(slot, generation)` with no ownership or borrow. Accessing
    /// it after the owner closes yields `R1009` instead of dangling memory.
    Addr {
        type_name: String,
        addr: CellAddr,
    },
    /// Cell state handle bound to `state` inside a message handler.
    ///
    /// Fields reside in the slot table so mutations are visible to all
    /// references to that cell.
    Machine {
        type_name: String,
        addr: CellAddr,
    },
    /// Pinned storage cell backing a binding that has been referenced via
    /// `Ref<T>` or `MutRef<T>`.
    Pinned(Rc<RefCell<Value>>),
    /// Reference (`Ref<T>` / `MutRef<T>`): pinned root plus path to a field or element.
    Ref(Rc<RefCell<Value>>, Rc<Vec<Place>>),
    /// Raw pointer (`*T` / `*mut T`): pinned root plus path to a field or element.
    ///
    /// Shares the backing cell representation with `Ref` but neither owns
    /// nor extends lifetime. Write permission is checked statically before
    /// execution and is not stored at runtime.
    Ptr {
        at: Rc<RefCell<Value>>,
        path: Rc<Vec<Place>>,
    },
    /// Unit value returned by calls with no result, kept distinct from
    /// ordinary values.
    Unit,
}

/// Sink for program output, abstracted as a trait so tests can capture
/// output without redirecting process stdout.
pub trait Output {
    fn line(&mut self, text: &str);
    /// Writes text without a trailing newline (used by `write`).
    fn text(&mut self, text: &str) {
        self.line(text);
    }
    /// Writes text without a trailing newline to stderr (used by
    /// `write_error`).
    fn err(&mut self, _text: &str) {}
}

/// Output sink writing directly to standard output.
pub struct Stdout;

impl Stdout {
    /// Flushes program output and stops with `I1003` if it cannot be written.
    pub fn finish() {
        if fortis_trap::flush_stdout().is_err()
            || fortis_trap::flush_stderr().is_err()
        {
            fortis_trap::halt_bytes("print failed", 0);
        }
    }
}

fn put_stdout(bytes: &[u8]) {
    if fortis_trap::write_stdout(bytes).is_err() {
        fortis_trap::halt_bytes("print failed", bytes.len());
    }
}

impl Output for Stdout {
    fn line(&mut self, text: &str) {
        put_stdout(text.as_bytes());
        put_stdout(b"\n");
    }
    fn text(&mut self, text: &str) {
        put_stdout(text.as_bytes());
    }
    fn err(&mut self, text: &str) {
        if fortis_trap::write_stderr(text.as_bytes()).is_err() {
            fortis_trap::halt_bytes("print failed", text.len());
        }
    }
}

impl Output for Vec<String> {
    fn line(&mut self, text: &str) {
        self.push(text.to_string());
    }
}

/// Runs `main`, returning a fault if execution traps.
///
/// Callers are responsible for ensuring `main` exists: a file containing
/// only tests is valid and is executed via `fortis test` rather than `run`.
pub fn run(program: &Program, out: &mut dyn Output) -> Outcome<Ended> {
    let mut sink = fortis_diagnostics::Sink::new();
    let checked = fortis_check::check_artifact(program, &mut sink);
    let strict_verify = !sink.has_errors();
    let values = if strict_verify {
        prepare_consts(program, &checked, CONST_BUDGET)
            .map_err(|why| const_eval::preparation_fault(why, out))?
    } else {
        vm::prepare_consts_with_verify(program, &checked, CONST_BUDGET, false)
            .map_err(|why| const_eval::preparation_fault(why, out))?
    };
    vm::run_prepared_inner(program, &checked, &values, out, strict_verify, None)
}

/// Produces a `CheckArtifact` for callers executing without a full build
/// pipeline (such as tests and example runners).
pub fn checked(program: &Program) -> CheckArtifact {
    fortis_check::check_artifact(
        program,
        &mut fortis_diagnostics::Sink::new(),
    )
}

/// Runs `main` using constants evaluated during preparation.
pub fn run_prepared(
    program: &Program,
    checked: &CheckArtifact,
    constants: &ConstValues,
    out: &mut dyn Output,
) -> Outcome<Ended> {
    vm::run_prepared(program, checked, constants, out)
}

/// Runs `main` and returns the caller frames collected on a fault.
pub fn run_prepared_traced(
    program: &Program,
    checked: &CheckArtifact,
    constants: &ConstValues,
    out: &mut dyn Output,
    trace: &mut Vec<(String, Span)>,
) -> Outcome<Ended> {
    vm::run_prepared_traced(program, checked, constants, out, trace)
}

/// Normal program completion marker. Faults propagate through `Escape`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Ended {
    Fine,
}

/// Live cell state: type name, fields, and busy flag.
///
/// Stored in the slot table rather than in `Value` so all handles with
/// the same address observe one state. The message queue lives alongside
/// it in `CellTable`.
#[derive(Debug)]
pub(crate) struct CellState {
    pub(crate) type_name: String,
    pub(crate) fields: Vec<(String, Value)>,
    pub(crate) post: Mailbox,
}

thread_local! {
    /// Cell counts observed at the end of the most recent VM run.
    static CELL_STATS: Cell<(usize, usize)> = const { Cell::new((0, 0)) };
}

pub(crate) fn record_cell_stats(live: usize, slots: usize) {
    CELL_STATS.with(|s| s.set((live, slots)));
}

/// Returns the number of currently live cells from the most recent run.
pub fn live_cells() -> usize {
    CELL_STATS.with(|s| s.get().0)
}

/// Returns the total number of table slots (live, free, and retired) from the most recent run.
pub fn cell_slots() -> usize {
    CELL_STATS.with(|s| s.get().1)
}
pub(crate) fn cell_handle(v: &Value) -> Option<(String, CellAddr)> {
    match v {
        Value::Cell { type_name, addr }
        | Value::Addr { type_name, addr }
        | Value::Machine { type_name, addr } => {
            Some((type_name.clone(), *addr))
        }
        _ => None,
    }
}

/// Creates the `state` handle pointing into the slot table for a handler.
pub(crate) fn machine_of(v: &Value) -> Value {
    let (type_name, addr) = cell_handle(v)
        .expect("checker ensured the receiver is a cell");
    Value::Machine { type_name, addr }
}

/// Arena backing storage: contiguous slots and remaining byte budget.
///
/// Modeled as a `Vec<Value>` to capture single-region allocation,
/// capacity exhaustion, and bulk invalidation on exit.
#[derive(Debug, PartialEq)]
pub struct Store {
    pub(crate) slots: Vec<Value>,
    pub(crate) costs: Vec<i128>,
    pub(crate) types: Vec<Ty>,
    /// Whether the arena is still alive; `false` once its body exits.
    pub(crate) alive: bool,
    pub(crate) left: i128,
    /// Label span used to identify the arena in exhaustion diagnostics.
    pub(crate) label: Span,
}

pub(crate) const UNPLACED: u32 = fortis_trap::UNPLACED;

/// Determines the cause of non-operational emptiness: place reset
pub(crate) fn absent(reason: Reason) -> Value {
    let cause = Cause::new(reason, UNPLACED)
        .expect("an absence reason can be a value");
    Value::Opt(Opt::Empty(cause))
}

/// Fallible arithmetic method: behaves like the operator but converts
/// any fault into emptiness with the same reason.
pub(crate) fn arith_method(
    owner: Value,
    name: &str,
    mut values: Vec<Value>,
    span: Span,
    sites: &fortis_check::SiteTable,
) -> Outcome<Value> {
    if let Some(to) = Numeric::from_method(name) {
        return Ok(convert(owner, to, span, sites));
    }
    let got = match BinOp::from_method(name) {
        Some(op) => binary(op, owner, values.remove(0)),
        None => unary(UnOp::Neg, owner),
    };
    match got {
        Ok(v) => Ok(Value::Opt(Opt::Some(Box::new(v)))),
        Err(Escape::Fault(fault)) => match fault.reason() {
            Some(
                reason @ (Reason::ArithmeticOverflow
                | Reason::DivisionByZero),
            ) => Ok(absent_at_sites(reason, span, sites)),
            _ => Err(Escape::Fault(fault)),
        },
        Err(other) => Err(other),
    }
}
thread_local! {
    /// Injected stdin buffer used instead of process stdin when set.
    static INPUT: RefCell<Option<std::io::Cursor<Vec<u8>>>> =
        const { RefCell::new(None) };
}

/// Supplies canned input for stdin reads during this run.
///
/// Prevents in-process tests from blocking on shared process stdin.
pub fn set_input(text: &str) {
    let given = std::io::Cursor::new(text.as_bytes().to_vec());
    INPUT.with(|input| *input.borrow_mut() = Some(given));
}

pub(crate) fn read_stdin_line(limit: u64) -> Result<String, Reason> {
    INPUT.with(|given| match &mut *given.borrow_mut() {
        Some(text) => fortis_trap::read_line_from(text, limit),
        None => {
            if fortis_trap::stdin_unreadable() {
                fortis_trap::halt("read failed");
            }
            let mut input = std::io::stdin().lock();
            fortis_trap::read_line_from(&mut input, limit)
        }
    })
}

pub(crate) fn read_stdin_byte() -> Result<u8, Reason> {
    INPUT.with(|given| match &mut *given.borrow_mut() {
        Some(text) => fortis_trap::read_byte_from(text),
        None => {
            if fortis_trap::stdin_unreadable() {
                fortis_trap::halt("read failed");
            }
            let mut input = std::io::stdin().lock();
            fortis_trap::read_byte_from(&mut input)
        }
    })
}

pub(crate) fn read_stdin_char() -> Result<char, Reason> {
    INPUT.with(|given| match &mut *given.borrow_mut() {
        Some(text) => fortis_trap::read_char_from(text),
        None => {
            if fortis_trap::stdin_unreadable() {
                fortis_trap::halt("read failed");
            }
            let mut input = std::io::stdin().lock();
            fortis_trap::read_char_from(&mut input)
        }
    })
}

/// Executes a built-in primitive matching native runtime behavior.
pub(crate) fn call_primitive_with_sites(
    name: &str,
    args: &[Value],
    at: Span,
    out: &mut dyn Output,
    sites: Option<&fortis_check::SiteTable>,
) -> Outcome<Value> {
    let make_absent = |reason: Reason| match sites {
        Some(table) => absent_at_sites(reason, at, table),
        None => absent(reason),
    };
    match name {
        "fortis_read_line" => {
            let Value::Resource(limit) = &args[0] else {
                unreachable!("checker asked for a Resource")
            };
            let limit = (*limit).max(0) as u64;
            let read = read_stdin_line(limit);
            let line = match read {
                Ok(text) => {
                    let text = Value::Str(Rc::new(text));
                    Value::Opt(Opt::Some(Box::new(text)))
                }
                Err(Reason::EndOfInput) => {
                    return Ok(make_absent(Reason::EndOfInput));
                }
                Err(why) => make_absent(why),
            };
            Ok(Value::Opt(Opt::Some(Box::new(line))))
        }
        "fortis_utf8_byte_len" => {
            let read = behind_with_cells(&args[0], None)?;
            let Value::Str(text) = &read else {
                unreachable!("checker asked for a string")
            };
            Ok(Value::Int(
                text.len() as i128,
                IntWidth::signed(64),
            ))
        }
        "fortis_utf8_byte_at" => {
            let read = behind_with_cells(&args[0], None)?;
            let Value::Str(text) = &read else {
                unreachable!("checker asked for a string")
            };
            let Value::Int(index, _) = &args[1] else {
                unreachable!("checker asked for an integer")
            };
            let Some(byte) = usize::try_from(*index)
                .ok()
                .and_then(|i| text.as_bytes().get(i))
            else {
                return Ok(make_absent(Reason::IndexOutOfBounds));
            };
            let byte = Value::Int(
                i128::from(*byte),
                IntWidth::unsigned(8),
            );
            Ok(Value::Opt(Opt::Some(Box::new(byte))))
        }
        "fortis_utf8_char_at" => {
            let read = behind_with_cells(&args[0], None)?;
            let Value::Str(text) = &read else {
                unreachable!("checker asked for a string")
            };
            let Value::Int(index, _) = &args[1] else {
                unreachable!("checker asked for an integer")
            };
            let Some(index) = i64::try_from(*index).ok() else {
                return Ok(make_absent(Reason::IndexOutOfBounds));
            };
            let Some(c) = fortis_trap::utf8_char_at(text, index)
            else {
                return Ok(make_absent(Reason::IndexOutOfBounds));
            };
            Ok(Value::Opt(Opt::Some(Box::new(Value::Char(c)))))
        }
        "fortis_utf8_from_bytes" => {
            let read = behind_with_cells(&args[0], None)?;
            let Value::List(items, _) = &read else {
                unreachable!("checker asked for a list of bytes")
            };
            let bytes: Vec<u8> = items
                .borrow()
                .iter()
                .map(|v| match v {
                    Value::Int(n, _) => *n as u8,
                    _ => unreachable!("checker asked for bytes"),
                })
                .collect();
            let text = match std::str::from_utf8(&bytes) {
                Ok(text) => text.to_string(),
                Err(_) => {
                    return Ok(make_absent(Reason::NotUtf8));
                }
            };
            let text = Value::Str(Rc::new(text));
            Ok(Value::Opt(Opt::Some(Box::new(text))))
        }
        "fortis_ieee_div_f64" => {
            let Value::Float(a, _) = &args[0] else {
                unreachable!("checker asked for a float")
            };
            let Value::Float(b, _) = &args[1] else {
                unreachable!("checker asked for a float")
            };
            Ok(Value::Float(a / b, 64))
        }
        "fortis_ieee_sqrt_f64" => {
            let Value::Float(x, _) = &args[0] else {
                unreachable!("checker asked for a float")
            };
            Ok(Value::Float(x.sqrt(), 64))
        }
        "fortis_parse_f64" => {
            let read = behind_with_cells(&args[0], None)?;
            let Value::Str(text) = &read else {
                unreachable!("checker asked for a string")
            };
            match fortis_trap::parse_f64_str(text) {
                Ok(v) => {
                    let number = Value::Float(v, 64);
                    Ok(Value::Opt(Opt::Some(Box::new(number))))
                }
                Err(why) => Ok(make_absent(why)),
            }
        }
        "fortis_stdin_byte" => {
            let read = read_stdin_byte();
            match read {
                Ok(byte) => {
                    let byte = Value::Int(
                        i128::from(byte),
                        IntWidth::unsigned(8),
                    );
                    Ok(Value::Opt(Opt::Some(Box::new(byte))))
                }
                Err(why) => Ok(make_absent(why)),
            }
        }
        "fortis_stdin_char" => {
            let read = read_stdin_char();
            match read {
                Ok(c) => {
                    let inner =
                        Value::Opt(Opt::Some(Box::new(Value::Char(c))));
                    Ok(Value::Opt(Opt::Some(Box::new(inner))))
                }
                Err(Reason::EndOfInput) => {
                    Ok(make_absent(Reason::EndOfInput))
                }
                Err(why) => {
                    let inner = make_absent(why);
                    Ok(Value::Opt(Opt::Some(Box::new(inner))))
                }
            }
        }
        "fortis_print" => {
            let Value::Text { said, .. } = &args[0] else {
                unreachable!("checker asked for text")
            };
            out.line(said);
            Ok(Value::Unit)
        }
        "fortis_write" => {
            let Value::Text { said, .. } = &args[0] else {
                unreachable!("checker asked for text")
            };
            out.text(said);
            Ok(Value::Unit)
        }
        "fortis_print_error" | "fortis_write_error" => {
            use fortis_trap::line::Kind;
            let Value::Text { said, .. } = &args[0] else {
                unreachable!("checker asked for text")
            };
            let kind = if name == "fortis_print_error" {
                Kind::Print
            } else {
                Kind::Write
            };
            stderr_line(out, kind, "", said)?;
            Ok(Value::Unit)
        }
        "fortis_debug" => {
            let Value::Text { said, at } = &args[0] else {
                unreachable!("checker asked for text")
            };
            let place = sites
                .and_then(|table| table.place_of(*at))
                .unwrap_or_else(|| "unknown place".to_string());
            stderr_line(out, fortis_trap::line::Kind::Debug, &place, said)?;
            Ok(Value::Unit)
        }
        "fortis_log" => {
            use fortis_trap::line::Kind;
            let Value::Int(level, _) = &args[0] else {
                unreachable!("checker asked for an integer level")
            };
            let Value::Text { said, .. } = &args[1] else {
                unreachable!("checker asked for text")
            };
            let kind = match *level {
                0 => Kind::Error,
                1 => Kind::Warn,
                _ => Kind::Info,
            };
            stderr_line(out, kind, "", said)?;
            Ok(Value::Unit)
        }
        "fortis_resource_bytes" => {
            let Value::Resource(limit) = &args[0] else {
                unreachable!("checker asked for a Resource")
            };
            Ok(Value::Int((*limit).max(0), IntWidth::signed(64)))
        }
        "fortis_pool_next_id" => {
            static NEXT: AtomicU64 = AtomicU64::new(1);
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            Ok(Value::Int(i128::from(id), IntWidth::unsigned(64)))
        }
        "fortis_stale_handle" => Ok(make_absent(Reason::StaleHandle)),
        other => unreachable!("checker skipped `{other}`"),
    }
}
fn stderr_line(
    out: &mut dyn Output,
    kind: fortis_trap::line::Kind,
    place: &str,
    text: &str,
) -> Outcome<()> {
    use fortis_trap::line::Line;
    let mut bytes = Vec::new();
    let mut sink = |chunk: &[u8]| -> std::io::Result<()> {
        bytes.extend_from_slice(chunk);
        Ok(())
    };
    let mut buf = std::mem::MaybeUninit::<Line>::uninit();
    let opened = Line::open(&mut buf, kind, place.as_bytes(), &mut sink);
    let Ok(opened) = opened else {
        return Ok(());
    };
    let Some(line) = opened else {
        return Ok(());
    };
    if line.put(text.as_bytes(), &mut sink).is_err()
        || line.close(&mut sink).is_err()
    {
        return Ok(());
    }
    let said =
        String::from_utf8(bytes).expect("line text is valid UTF-8");
    out.err(&said);
    Ok(())
}

pub(crate) fn show(v: &Value) -> String {
    show_with_depth(v, Depth::Top)
}

pub(crate) fn show_with_sites(
    v: &Value,
    sites: &fortis_check::SiteTable,
    cells: &CellTable<CellState, Letter>,
) -> Outcome<String> {
    show_from(v, Depth::Top, Some(sites), Some(cells))
}
/// Text of a constant. The type of a constant never contains itself, so the limit
/// of nesting is out of reach.
pub(crate) fn show_with_depth(v: &Value, depth: Depth) -> String {
    show_from(v, depth, None, None).expect("a constant is not nested too deep")
}

/// Level of a block held by a value of `level` blocks: an entity, a list, or a
/// map that is entered. Fields laid out in place stay on the level of their value.
fn entered(level: u32) -> Outcome<u32> {
    if level >= fortis_trap::MAX_NESTING {
        return Err(Fault::StackLimitExceeded.into());
    }
    Ok(level + 1)
}

fn show_from(
    v: &Value,
    depth: Depth,
    sites: Option<&fortis_check::SiteTable>,
    cells: Option<&CellTable<CellState, Letter>>,
) -> Outcome<String> {
    let mut out = String::new();
    let mut todo = vec![Shown::Value(v.clone(), depth, 0)];
    while let Some(step) = todo.pop() {
        match step {
            Shown::Text(t) => out.push_str(&t),
            Shown::Value(v, depth, level) => {
                show_one(&v, depth, level, &mut out, &mut todo, sites, cells)?
            }
        }
    }
    Ok(out)
}

/// Work item for iterative formatting: a preformatted fragment, or a value with
/// the number of blocks it is inside of.
///
/// Items are pushed in reverse order onto a LIFO stack so output appears
/// in natural left-to-right order.
enum Shown {
    Value(Value, Depth, u32),
    Text(String),
}

/// Formats one work item, pushing child fragments for composite values.
///
/// Cycle tracking is unnecessary because objects are single-owner and
/// cannot form cycles.
fn show_one(
    v: &Value,
    depth: Depth,
    level: u32,
    out: &mut String,
    todo: &mut Vec<Shown>,
    sites: Option<&fortis_check::SiteTable>,
    cells: Option<&CellTable<CellState, Letter>>,
) -> Outcome<()> {
    match v {
        Value::Bool(b) => out.push_str(&b.to_string()),
        Value::Int(v, _) => out.push_str(&v.to_string()),
        Value::Float(v, _) => out.push_str(&v.to_string()),
        Value::Dec(d) => out.push_str(&d.to_string()),
        Value::Char(c) if depth == Depth::Inside => {
            quoted(out, std::iter::once(*c), CHAR_QUOTE);
        }
        Value::Str(s) if depth == Depth::Inside => {
            quoted(out, s.chars(), STRING_QUOTE);
        }
        Value::Char(c) => out.push(*c),
        Value::Str(s) => out.push_str(s),
        Value::Text { said, .. } => out.push_str(said),
        Value::Resource(n) => out.push_str(&format!("bytes({n})")),
        Value::Cell { type_name, .. }
        | Value::Machine { type_name, .. } => {
            out.push_str(&format!("cell {type_name}"))
        }
        Value::Addr { type_name, addr } => {
            out.push_str(&format!("Addr<{type_name}>({addr})"))
        }
        Value::Arena(_) => out.push_str("arena"),
        Value::Span { .. } => out.push_str("view"),
        Value::Range {
            next, end, through, ..
        } => {
            if *through {
                out.push_str(&format!("{next}.."));
            } else {
                out.push_str(&format!("{next}..{end}"));
            }
        }
        Value::Variant {
            enum_name,
            variant,
            fields,
        } if fields.is_empty() => {
            out.push_str(&format!("{enum_name}::{variant}"));
        }
        Value::Variant {
            enum_name,
            variant,
            fields,
        } => {
            out.push_str(&format!("{enum_name}::{variant} {{ "));
            todo.push(Shown::Text(" }".to_string()));
            show_fields(fields, level, todo);
        }
        Value::Opt(Opt::Empty(_) | Opt::Fault { .. }) => {
            out.push_str("empty")
        }
        Value::Cause(cause) => match sites {
            Some(table) => out.push_str(&table.show(*cause)),
            None => out.push_str(&fortis_check::SiteTable::default().show(*cause)),
        },
        Value::Opt(Opt::Some(v)) => {
            todo.push(Shown::Value((**v).clone(), depth, level));
        }
        Value::Map(pairs, _, sorted) => {
            let level = entered(level)?;
            let name = if *sorted { "TreeMap" } else { "Map" };
            let taken = pairs.borrow().clone();
            if taken.is_empty() {
                out.push_str(&format!("{name} {{}}"));
            } else {
                out.push_str(&format!("{name} {{ "));
                todo.push(Shown::Text(" }".to_string()));
            }
            for (i, (k, v)) in taken.into_iter().enumerate().rev() {
                todo.push(Shown::Value(v, Depth::Inside, level));
                todo.push(Shown::Text(" = ".to_string()));
                todo.push(Shown::Value(k, Depth::Inside, level));
                if i > 0 {
                    todo.push(Shown::Text(", ".to_string()));
                }
            }
        }
        Value::List(items, _) => {
            let level = entered(level)?;
            let taken = items.borrow().clone();
            out.push('[');
            todo.push(Shown::Text("]".to_string()));
            for (i, x) in taken.into_iter().enumerate().rev() {
                todo.push(Shown::Value(x, Depth::Inside, level));
                if i > 0 {
                    todo.push(Shown::Text(", ".to_string()));
                }
            }
        }
        Value::Struct { type_name, fields } => {
            out.push_str(&format!("{type_name} {{ "));
            todo.push(Shown::Text(" }".to_string()));
            show_fields(fields, level, todo);
        }
        Value::Entity { type_name, fields } => {
            let level = entered(level)?;
            let taken = fields.borrow().clone();
            out.push_str(&format!("{type_name} {{ "));
            todo.push(Shown::Text(" }".to_string()));
            show_fields(&taken, level, todo);
        }
        Value::Function { .. } => {
            out.push_str("<function>")
        }
        Value::Unit => {}
        Value::Pinned(_) | Value::Ref(..) => {
            let shown = behind_with_cells(v, cells).unwrap_or(Value::Unit);
            todo.push(Shown::Value(shown, depth, level))
        }
        Value::Ptr { .. } => {
            let shown = pointed_with_cells(v, cells).unwrap_or(Value::Unit);
            todo.push(Shown::Value(shown, depth, level))
        }
    }
    Ok(())
}

/// Pushes comma-separated fields (`x = 1, y = 2`) onto the worklist.
fn show_fields(fields: &[(String, Value)], level: u32, todo: &mut Vec<Shown>) {
    for (i, (name, value)) in fields.iter().enumerate().rev() {
        todo.push(Shown::Value(value.clone(), Depth::Inside, level));
        let sep = if i > 0 { ", " } else { "" };
        todo.push(Shown::Text(format!("{sep}{name} = ")));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fortis_diagnostics::{Sink, SourceFile};
    use fortis_lexer::Lexer;

    pub(super) fn build(src: &str) -> Program {
        let file = SourceFile::new(0, "проба", src);
        let mut sink = Sink::new();
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        let program = fortis_parser::parse(tokens, &mut sink);
        fortis_check::check(&program, &mut sink);
        assert!(
            !sink.has_errors(),
            "не собралось: {:?}",
            sink.diagnostics()
        );
        program
    }

    pub(super) fn output(src: &str) -> Vec<String> {
        let program = build(src);
        let mut out: Vec<String> = Vec::new();
        run(&program, &mut out).expect("без аварий");
        out
    }

    #[test]
    fn hello_prints() {
        assert_eq!(
            output("main() { fortis_print(\"Привет\"); }"),
            vec!["Привет"]
        );
    }

    #[test]
    fn statements_run_in_order() {
        assert_eq!(
            output("main() { fortis_print(\"раз\"); fortis_print(\"два\"); }"),
            vec!["раз", "два"]
        );
    }

    #[test]
    fn fault_equality_ignores_the_cause() {
        let fault = |name: &str, n, site| {
            Value::Opt(Opt::Fault {
                fault: std::rc::Rc::from(name),
                value: Box::new(Value::Int(n, IntWidth::signed(64))),
                cause: fortis_trap::Cause::named(site),
            })
        };
        assert_eq!(fault("A", 7, 1), fault("A", 7, 2));
        assert_ne!(fault("A", 7, 1), fault("B", 7, 1));
        assert_ne!(fault("A", 7, 1), fault("A", 8, 1));
    }
}

/// Rounds a floating-point result down to its declared bit width.
///
/// Intermediate math uses `f64`, while `f32` results are narrowed back
/// to 32-bit IEEE precision so declared `f32` values match machine behavior.
pub(crate) fn narrow(value: f64, bits: u32) -> f64 {
    if bits == 32 {
        value as f32 as f64
    } else {
        value
    }
}

/// Rounds an integer to the target float in one step.
fn int_to_float(value: i128, bits: u32) -> f64 {
    if bits == 32 {
        (value as f32) as f64
    } else {
        value as f64
    }
}

/// Rounds a decimal to the target float through its exact decimal text, as the
/// runtime does.
fn decimal_to_f64(units: i128, scale: u32, bits: u32) -> f64 {
    let text = format!("{units}e-{scale}");
    if bits == 32 {
        f64::from(text.parse::<f32>().unwrap())
    } else {
        text.parse::<f64>().unwrap()
    }
}

/// Applies the declared type to numeric values and collection slots.
///
/// Overflow cannot occur here because type checking already verified
/// that literals fit. This confirms integer widths and converts
/// representations where required (for example `a as decimal = 1`).
///
/// For composite declarations such as `List<i8>`, recursion applies the
/// declared width to each element slot.
pub(crate) fn retag(value: Value, ty: &TypeExpr, program: &Program) -> Value {
    let mut value = value;
    if let TypeExprKind::Optional(inner, faults) =
        &ty.ungrouped().kind
    {
        return match value.take_opt() {
            Some(Opt::Some(held)) => Value::Opt(Opt::Some(Box::new(
                retag(*held, inner, program),
            ))),
            Some(Opt::Fault {
                fault,
                value: held,
                cause,
            }) => {
                let layout = fortis_check::Layout::new(program);
                let atom = faults
                    .iter()
                    .filter_map(fortis_tree::FaultExpr::ty)
                    .find(|t| {
                        layout
                            .resolve_expr(t)
                            .is_some_and(|ty| {
                                ty.key() == fault.as_ref()
                            })
                    });
                let payload = match atom {
                    Some(t) => retag(*held, t, program),
                    None => *held,
                };
                Value::Opt(Opt::Fault {
                    fault,
                    value: Box::new(payload),
                    cause,
                })
            }
            Some(Opt::Empty(cause)) => {
                Value::Opt(Opt::Empty(cause))
            }
            None => value,
        };
    }
    if let Some([inner]) = container_args(ty, "List") {
        if let Value::List(items, old_type) = &value {
            let spelling = inner.to_string();
            if old_type.as_deref() == Some(&spelling) {
                return value;
            }
            let (items, old_type) =
                (Rc::clone(items), old_type.clone());
            let laid: Vec<Value> = items
                .borrow()
                .iter()
                .map(|v| retag(v.clone(), inner, program))
                .collect();
            *items.borrow_mut() = laid;
            let item_type = if concrete_type(inner, program) {
                Some(spelling)
            } else {
                old_type.or(Some(spelling))
            };
            return Value::List(items, item_type);
        }
        return value;
    }
    let map = container_args(ty, "Map")
        .map(|args| (args, false))
        .or_else(|| container_args(ty, "TreeMap").map(|args| (args, true)));
    if let Some(([k, v], sorted)) = map {
        if let Value::Map(pairs, old_types, old_sorted) = &value {
            let key_type = k.to_string();
            let value_type = format!(" {v}");
            if *old_sorted == sorted
                && old_types.as_ref().is_some_and(|(old_k, old_v)| {
                    old_k == &key_type && old_v == &value_type
                })
            {
                return value;
            }
            let laid: Vec<(Value, Value)> = pairs
                .borrow()
                .iter()
                .map(|(a, b)| {
                    (retag(a.clone(), k, program), retag(b.clone(), v, program))
                })
                .collect();
            *pairs.borrow_mut() = laid;
            let types = match old_types.clone() {
                Some((old_k, old_v)) => (
                    if concrete_type(k, program) { key_type } else { old_k },
                    old_v,
                ),
                None => (key_type, value_type),
            };
            return Value::Map(pairs.clone(), Some(types), sorted);
        }
        return value;
    }
    match (&mut value, Ty::from_builtin(ty)) {
        (Value::Int(v, _), Some(Ty::Int(w))) => Value::Int(*v, w),
        (Value::Int(v, _), Some(Ty::Decimal)) => {
            Value::Dec(Decimal::from_int(*v))
        }
        (Value::Int(v, _), Some(Ty::Float(bits))) => {
            Value::Float(int_to_float(*v, bits), bits)
        }
        (Value::Float(v, _), Some(Ty::Float(bits))) => {
            Value::Float(narrow(*v, bits), bits)
        }
        (Value::Struct { type_name, fields }, _) => {
            let type_name = std::mem::take(type_name);
            let fields = std::mem::take(fields);
            if let Some(decl) = plain_record(ty, program) {
                let fields = fields
                    .into_iter()
                    .map(|(name, value)| {
                        let value = match decl.fields.iter().find(|f| f.name == name) {
                            Some(f) => retag(value, &f.ty, program),
                            None => value,
                        };
                        (name, value)
                    })
                    .collect();
                return Value::Struct { type_name, fields };
            }
            let layout = fortis_check::Layout::new(program);
            let types = layout
                .resolve_expr(ty)
                .and_then(|ty| layout.field_types(&ty))
                .unwrap_or_default();
            let fields = fields
                .into_iter()
                .map(|(name, value)| {
                    let value = match types
                        .iter()
                        .find(|(field, _)| field == &name)
                    {
                        Some((_, ty)) => {
                            retag_spelling(value, &ty.name(), program)
                        }
                        None => value,
                    };
                    (name, value)
                })
                .collect();
            Value::Struct { type_name, fields }
        }
        (Value::Entity { fields, .. }, _) => {
            let cells = Rc::clone(fields);
            if let Some(decl) = plain_record(ty, program) {
                for (name, slot) in cells.borrow_mut().iter_mut() {
                    if matches!(slot, Value::Int(..) | Value::Float(..))
                        && let Some(f) = decl.fields.iter().find(|f| f.name == *name)
                    {
                        let old = std::mem::replace(slot, Value::Unit);
                        *slot = retag(old, &f.ty, program);
                    }
                }
                return value;
            }
            let layout = fortis_check::Layout::new(program);
            let types = layout
                .resolve_expr(ty)
                .and_then(|ty| layout.field_types(&ty))
                .unwrap_or_default();
            for (name, slot) in cells.borrow_mut().iter_mut() {
                let scalar =
                    matches!(slot, Value::Int(..) | Value::Float(..));
                let ty = types.iter().find(|(f, _)| f == name);
                let Some((_, ty)) = ty.filter(|_| scalar) else {
                    continue;
                };
                let old = std::mem::replace(slot, Value::Unit);
                *slot = retag_spelling(old, &ty.name(), program);
            }
            value
        }
        _ => value,
    }
}

pub(crate) fn retag_spelling(value: Value, spelling: &str, program: &Program) -> Value {
    match fortis_tree::parse_canonical(spelling) {
        Some(ty) => retag(value, &ty, program),
        None => value,
    }
}

/// The declaration `ty` names when it has no type parameters to substitute, so
/// its field types can be used as written.
fn plain_record<'a>(
    ty: &TypeExpr,
    program: &'a Program,
) -> Option<&'a fortis_tree::TypeDecl> {
    let name = ty.plain_name()?;
    program
        .types
        .iter()
        .find(|d| d.name == name && d.generics.is_empty())
}

fn concrete_type(ty: &TypeExpr, program: &Program) -> bool {
    Ty::from_builtin(ty).is_some()
        || ty.plain_name().is_some_and(|name| {
            program.types.iter().any(|d| d.name == name)
        })
        || container_args(ty, "List")
            .is_some_and(|[inner]| concrete_type(inner, program))
}

fn container_args<'a, const N: usize>(
    ty: &'a TypeExpr,
    outer: &str,
) -> Option<&'a [TypeExpr; N]> {
    let TypeExprKind::Named { name, args, .. } = &ty.ungrouped().kind else {
        return None;
    };
    if name != outer {
        return None;
    }
    args.as_slice().try_into().ok()
}
/// Converts a numeric value to `to`. Returns the value directly if the
/// conversion is always lossless, or `~T` (empty on overflow) otherwise.
fn convert(
    owner: Value,
    to: Numeric,
    span: Span,
    sites: &fortis_check::SiteTable,
) -> Value {
    let from = match owner {
        Value::Int(_, w) => Numeric::Int {
            bits: w.bits,
            signed: w.signed,
        },
        Value::Float(_, bits) => Numeric::Float(bits),
        _ => Numeric::Decimal,
    };
    match (to.holds(from), converted(owner, to)) {
        (true, Some(v)) => v,
        (false, Some(v)) => Value::Opt(Opt::Some(Box::new(v))),
        (false, None) => absent_at_sites(Reason::ArithmeticOverflow, span, sites),
        (true, None) => unreachable!("a sure conversion failed"),
    }
}

/// Attempts a numeric conversion, returning `None` on overflow. Floats
/// and decimals truncate toward zero; integers convert to nearest float.
fn converted(owner: Value, to: Numeric) -> Option<Value> {
    match to {
        Numeric::Int { bits, signed } => {
            let n = match owner {
                Value::Int(v, _) => v,
                Value::Float(v, _) => {
                    let cut = v.trunc();
                    let edge = 2f64.powi(127);
                    if !(cut >= -edge && cut < edge) {
                        return None;
                    }
                    cut as i128
                }
                Value::Dec(d) => {
                    let (units, scale) = d.parts();
                    units / 10i128.pow(scale)
                }
                _ => unreachable!("checker saw a number"),
            };
            let fits = match (signed, bits) {
                (true, 128) => true,
                (true, _) => {
                    let half = 1i128 << (bits - 1);
                    -half <= n && n < half
                }
                (false, _) => 0 <= n && n < 1i128 << bits,
            };
            fits.then_some(Value::Int(n, IntWidth { bits, signed }))
        }
        Numeric::Float(bits) => {
            let v = match owner {
                Value::Int(v, _) => int_to_float(v, bits),
                Value::Float(v, _) => v,
                Value::Dec(d) => {
                    let (units, scale) = d.parts();
                    decimal_to_f64(units, scale, bits)
                }
                _ => unreachable!("checker saw a number"),
            };
            let r = narrow(v, bits);
            (!(v.is_finite() && r.is_infinite()))
                .then_some(Value::Float(r, bits))
        }
        Numeric::Decimal => match owner {
            Value::Int(v, _) => Some(Value::Dec(Decimal::from_int(v))),
            _ => unreachable!("checker allows only integers"),
        },
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Internal {
    /// AST or runtime environment lost a resolved local binding.
    UnresolvedBinding,
    /// Evaluation step budget for compile-time constants was exhausted.
    ConstBudgetExhausted,
}

impl Internal {
    pub const fn name(self) -> &'static str {
        match self {
            Internal::UnresolvedBinding => "UnresolvedBinding",
            Internal::ConstBudgetExhausted => {
                "ConstBudgetExhausted"
            }
        }
    }

    pub const fn code(self) -> &'static str {
        match self {
            Internal::UnresolvedBinding => codes::I1001.text(),
            Internal::ConstBudgetExhausted => codes::E9002.text(),
        }
    }
}

/// Diagnostic details attached alongside a fault reason.
///
/// Kept outside `Cause` so causes remain 8 bytes while fault reports can
/// still display indices, lengths, and messages.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Detail {
    #[default]
    None,
    Pair(i128, i128),
    /// Literal message span from `.or_stop("...")`, referencing source text
    /// directly without copying.
    Literal(Span),
    /// Label span of the arena that ran out of capacity.
    Arena(Span),
    /// Dynamic message from `.or_stop(...)`, stored as an index into the
    /// interned message table (`said`).
    Said(u32),
}

thread_local! {
    static SAID: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
}

pub(crate) fn said_index(text: &str) -> u32 {
    SAID.with(|s| {
        let mut s = s.borrow_mut();
        s.push(text.to_string());
        (s.len() - 1) as u32
    })
}

/// Looks up a dynamic `.or_stop` message by table index.
pub fn said(index: u32) -> String {
    SAID.with(|s| s.borrow().get(index as usize).cloned().unwrap_or_default())
}

/// Runtime fault indicating an unrecoverable program error.
///
/// Wraps either a language `Reason` or an `Internal` error. Location and
/// diagnostic details are stored alongside the cause but excluded from
/// equality comparisons.
#[derive(Debug, Clone, Copy)]
pub struct Fault {
    reason: Option<Reason>,
    internal: Option<Internal>,
    site: Option<Span>,
    detail: Detail,
    /// Interned text describing why an optional was empty when `.or_stop`
    /// triggered.
    because: Option<u32>,
}

impl PartialEq for Fault {
    fn eq(&self, other: &Fault) -> bool {
        self.reason == other.reason && self.internal == other.internal
    }
}

impl Eq for Fault {}

/// Named fault constants for tests, each backed by a language `Reason`
/// or an `Internal` error.
#[allow(non_upper_case_globals)]
impl Fault {
    pub const UnresolvedBinding: Fault =
        Fault::inside(Internal::UnresolvedBinding);
    pub const ArithmeticOverflow: Fault =
        Fault::named(Reason::ArithmeticOverflow);
    pub const DivisionByZero: Fault =
        Fault::named(Reason::DivisionByZero);
    pub const StackLimitExceeded: Fault =
        Fault::named(Reason::StackLimitExceeded);
    pub const IndexOutOfBounds: Fault =
        Fault::named(Reason::IndexOutOfBounds);
    pub const KeyNotFound: Fault = Fault::named(Reason::KeyNotFound);
    pub const ArenaExhausted: Fault =
        Fault::named(Reason::ArenaExhausted);
    pub const ArenaSizeUnknown: Fault =
        Fault::named(Reason::ArenaSizeUnknown);
    pub const EscapedArena: Fault = Fault::named(Reason::EscapedArena);
    pub const CellBusy: Fault = Fault::named(Reason::CellBusy);
    pub const CellStopped: Fault = Fault::named(Reason::CellStopped);
    pub const ExpectationFailed: Fault =
        Fault::named(Reason::ExpectationFailed);
    pub const ContractUnmet: Fault =
        Fault::named(Reason::ContractUnmet);
    pub const ConstBudgetExhausted: Fault =
        Fault::inside(Internal::ConstBudgetExhausted);
    pub const CollectionModifiedDuringIteration: Fault =
        Fault::named(Reason::CollectionModifiedDuringIteration);

    /// All possible fault kinds, used by invariant tests to ensure no reason
    /// variant is omitted.
    pub const ALL: &[Fault] = &[
        Fault::UnresolvedBinding,
        Fault::ArithmeticOverflow,
        Fault::DivisionByZero,
        Fault::StackLimitExceeded,
        Fault::IndexOutOfBounds,
        Fault::KeyNotFound,
        Fault::ArenaExhausted,
        Fault::ArenaSizeUnknown,
        Fault::EscapedArena,
        Fault::CellBusy,
        Fault::CellStopped,
        Fault::ConstBudgetExhausted,
        Fault::CollectionModifiedDuringIteration,
        Fault::ExpectationFailed,
        Fault::ContractUnmet,
    ];

    /// Converts a trapping `Reason` into a `Fault`. Returns `None` for
    /// value-only reasons (`R1012`–`R1014`).
    pub fn from_reason(reason: Reason) -> Option<Fault> {
        if !reason.channel().is_trap() {
            return None;
        }
        Some(Fault::named(reason))
    }

    const fn named(reason: Reason) -> Fault {
        Fault {
            reason: Some(reason),
            internal: None,
            site: None,
            detail: Detail::None,
            because: None,
        }
    }

    const fn inside(internal: Internal) -> Fault {
        Fault {
            reason: None,
            internal: Some(internal),
            site: None,
            detail: Detail::None,
            because: None,
        }
    }

    pub fn reason(&self) -> Option<Reason> {
        self.reason
    }

    pub fn internal(&self) -> Option<Internal> {
        self.internal
    }

    /// Source span where the fault occurred, attached at the nearest
    /// enclosing expression boundary.
    pub fn site(&self) -> Option<Span> {
        self.site
    }

    pub fn detail(&self) -> Detail {
        self.detail
    }

    /// Sets `site` if not already set so the innermost expression span wins
    /// (for example `xs[i]` over an enclosing call).
    pub fn located(self, span: Span) -> Fault {
        if self.site.is_some() {
            return self;
        }
        Fault {
            site: Some(span),
            ..self
        }
    }

    pub fn with_detail(self, detail: Detail) -> Fault {
        Fault { detail, ..self }
    }

    pub(crate) fn because_with(
        self,
        cause: Cause,
        sites: &fortis_check::SiteTable,
    ) -> Fault {
        let said = said_index(&sites.show(cause));
        Fault {
            because: Some(said),
            ..self
        }
    }

    /// Returns the formatted emptiness cause for an `.or_stop` fault.
    pub fn because_said(&self) -> Option<String> {
        self.because.map(said)
    }

    /// Diagnostic code string: `R...` for language reasons, `I...` for internal errors.
    pub fn code(&self) -> &'static str {
        if let Some(internal) = self.internal {
            return internal.code();
        }
        match self.reason {
            Some(reason) => reason.id(),
            None => codes::I1004.text(),
        }
    }

    pub fn name(&self) -> &'static str {
        if let Some(internal) = self.internal {
            return internal.name();
        }
        match self.reason {
            Some(reason) => reason.name(),
            None => "UnknownFault",
        }
    }
}

/// Non-local control transfer unwinding out of expression evaluation:
/// either a fault, a broken assertion, or a block-level exit.
#[derive(Debug, Clone, PartialEq)]
pub enum Escape {
    Fault(Fault),
    /// Failed `assert` condition.
    ///
    /// Reported as a test failure under `fortis test` and as an
    /// `AssertionFailed` fault under `run`.
    Broken(Span),
    /// Control-flow exit (`return`, `break`, `continue`) escaping out of an
    /// expression such as an arena body.
    ///
    /// Converted back into a normal `Flow` at the nearest enclosing block.
    Left(Flow),
}

impl From<Fault> for Escape {
    fn from(f: Fault) -> Escape {
        Escape::Fault(f)
    }
}

impl Escape {
    /// Attaches `span` to an inner `Fault` if unset. Broken assertions and
    /// control-flow exits pass through unchanged.
    pub(crate) fn located(self, span: Span) -> Escape {
        match self {
            Escape::Fault(fault) => {
                Escape::Fault(fault.located(span))
            }
            other => other,
        }
    }

    /// Returns a human-readable name for reporting.
    pub fn name(&self) -> String {
        match self {
            Escape::Fault(f) => f.name().to_string(),
            Escape::Broken(_) => "mismatch".to_string(),
            Escape::Left(_) => "exit from the body".to_string(),
        }
    }
}

pub(crate) type Outcome<T> = Result<T, Escape>;

#[cfg(test)]
mod fault_tests {
    use super::*;
    use fortis_trap::Channel;

    #[test]
    fn every_fault_has_reason() {
        for fault in Fault::ALL {
            match fault.reason() {
                Some(reason) => {
                    assert!(fault.internal().is_none());
                    assert!(
                        reason.channel().is_trap(),
                        "{reason:?} не бывает аварией"
                    );
                    assert_eq!(fault.code(), reason.id());
                    assert_eq!(fault.name(), reason.name());
                }
                None => {
                    assert!(fault.internal().is_some());
                    let code = fault.code();
                    assert!(
                        code.starts_with('I') || code.starts_with('E'),
                        "{code}"
                    );
                }
            }
        }
    }

    #[test]
    fn a_cause_only_reason_never_becomes_a_fault() {
        for reason in Reason::ALL {
            let made = Fault::from_reason(*reason);
            assert_eq!(
                made.is_some(),
                reason.channel().is_trap(),
                "{reason:?}"
            );
            assert_eq!(
                made.is_none(),
                reason.channel() == Channel::Cause,
                "{reason:?}"
            );
        }
    }

    #[test]
    fn a_fault_keeps_the_innermost_expression() {
        let src = "main() { x as i8 = 127; x + 1~; }";
        let program = super::tests::build(src);
        let mut out: Vec<String> = Vec::new();
        let why = run(&program, &mut out).expect_err("переполнение");
        let Escape::Fault(fault) = why else {
            panic!("не авария: {why:?}");
        };
        assert_eq!(fault.reason(), Some(Reason::ArithmeticOverflow));
        let site = fault.site().expect("место названо");
        assert_eq!(
            &src[site.start as usize..site.end as usize],
            "x + 1"
        );
    }
}

pub(crate) fn unary(op: UnOp, value: Value) -> Outcome<Value> {
    match (op, value) {
        (UnOp::Neg, Value::Int(v, w)) => {
            let r =
                v.checked_neg().ok_or(Fault::ArithmeticOverflow)?;
            fit(r, w)
        }
        (UnOp::Neg, Value::Float(v, bits)) => {
            Ok(Value::Float(-v, bits))
        }
        (UnOp::Neg, Value::Dec(d)) => Ok(Value::Dec(
            Decimal::from_int(0)
                .sub(d)
                .ok_or(Fault::ArithmeticOverflow)?,
        )),
        (UnOp::Not, Value::Bool(b)) => Ok(Value::Bool(!b)),
        (UnOp::Deref, value @ Value::Ptr { .. }) => Ok(pointed_with_cells(&value, None)?),
        _ => unreachable!("checker would not allow this operation"),
    }
}
pub(crate) fn binary(op: BinOp, left: Value, right: Value) -> Outcome<Value> {
    binary_checked(op, left, right, false)
}

fn binary_checked(op: BinOp, left: Value, right: Value, nonzero: bool) -> Outcome<Value> {
    use BinOp::*;
    let (left, right) = match (left, right) {
        (Value::Dec(a), Value::Int(b, _)) => {
            (Value::Dec(a), Value::Dec(Decimal::from_int(b)))
        }
        (Value::Int(a, _), Value::Dec(b)) => {
            (Value::Dec(Decimal::from_int(a)), Value::Dec(b))
        }
        (Value::Float(a, bits), Value::Int(b, _)) => (
            Value::Float(a, bits),
            Value::Float(int_to_float(b, bits), bits),
        ),
        (Value::Int(a, _), Value::Float(b, bits)) => (
            Value::Float(int_to_float(a, bits), bits),
            Value::Float(b, bits),
        ),
        pair => pair,
    };
    if is_comparison(op) {
        return Ok(Value::Bool(compare(op, &left, &right)?));
    }
    match (left, right) {
        (Value::Int(a, w), Value::Int(b, _)) => int_op(op, a, b, w, nonzero),
        (Value::Float(a, bits), Value::Float(b, _)) => {
            float_op(op, a, b, bits)
        }
        (Value::Dec(a), Value::Dec(b)) => {
            let r = match op {
                Add => a.add(b),
                Sub => a.sub(b),
                Mul => a.mul(b),
                Div => {
                    if b.is_zero() {
                        return Err(Fault::DivisionByZero.into());
                    }
                    a.div(b)
                }
                Rem => {
                    if b.is_zero() {
                        return Err(Fault::DivisionByZero.into());
                    }
                    a.rem(b)
                }
                _ => unreachable!("checker would not allow it"),
            };
            Ok(Value::Dec(r.ok_or(Fault::ArithmeticOverflow)?))
        }
        (Value::Bool(a), Value::Bool(b)) => {
            Ok(Value::Bool(match op {
                And => a && b,
                Or => a || b,
                _ => unreachable!("checker would not allow it"),
            }))
        }
        _ => unreachable!("checker would not allow these operands"),
    }
}

/// Strict integer arithmetic.
///
/// Evaluates in `i128` and checks the result against the declared width,
/// trapping on overflow instead of wrapping.
fn int_op(op: BinOp, a: i128, b: i128, w: IntWidth, nonzero: bool) -> Outcome<Value> {
    use BinOp::*;
    let r = match op {
        Add => a.checked_add(b),
        Sub => a.checked_sub(b),
        Mul => a.checked_mul(b),
        Div | Rem => {
            if !nonzero && b == 0 {
                return Err(Fault::DivisionByZero.into());
            }
            if op == Div {
                a.checked_div(b)
            } else {
                Some(a.wrapping_rem(b))
            }
        }
        Shl | Shr => {
            if b < 0 || b >= w.bits as i128 {
                return Err(Fault::ArithmeticOverflow.into());
            }
            if op == Shl {
                a.checked_shl(b as u32).filter(|r| r >> b == a)
            } else {
                a.checked_shr(b as u32)
            }
        }
        BitAnd => Some(a & b),
        BitXor => Some(a ^ b),
        BitOr => Some(a | b),
        _ => unreachable!("checker would not allow it"),
    };
    fit(r.ok_or(Fault::ArithmeticOverflow)?, w)
}

/// Strict floating-point arithmetic.
///
/// Traps if finite operands produce a non-finite result, keeping float
/// overflow consistent with integer overflow rather than silently
/// producing `inf`. Non-finite inputs already present pass through
/// without trapping on subsequent operations.
///
/// Division by zero raises its own distinct fault, as with integers.
fn float_op(op: BinOp, a: f64, b: f64, bits: u32) -> Outcome<Value> {
    use BinOp::*;
    if matches!(op, Div | Rem) && b == 0.0 {
        return Err(Fault::DivisionByZero.into());
    }
    let r = match op {
        Add => a + b,
        Sub => a - b,
        Mul => a * b,
        Div => a / b,
        Rem => a % b,
        _ => unreachable!("checker would not allow it"),
    };
    let r = narrow(r, bits);
    if !r.is_finite() && a.is_finite() && b.is_finite() {
        return Err(Fault::ArithmeticOverflow.into());
    }
    Ok(Value::Float(r, bits))
}

/// Checks whether `value` fits in integer width `w`.
fn fit(value: i128, w: IntWidth) -> Outcome<Value> {
    if w.holds(value) {
        Ok(Value::Int(value, w))
    } else {
        Err(Fault::ArithmeticOverflow.into())
    }
}

/// Value equality comparing numeric magnitude rather than stored width.
///
/// Type checking already forbids comparing integers of mismatched width,
/// and ignoring width avoids mismatches inside nested collections.
/// Composite values are compared structurally.
pub fn same(left: &Value, right: &Value) -> bool {
    checked_same(left, right).unwrap_or(false)
}

/// Equality of whole values, which stops at the first difference.
///
/// Parts are compared depth first, from left to right; lengths, variants, and
/// absence come before what they hold, and the entries of a map go in the order
/// of the left one. A value nested deeper than the limit is a fault, and only if
/// the comparison gets that far. The explicit stack keeps the machine stack small.
pub fn checked_same(left: &Value, right: &Value) -> Outcome<bool> {
    checked_same_with(left, right, false)
}

/// Map-key equality: decimal scale overflow means "not equal" instead of a
/// trap, because both keys can never denote the same value through it.
fn key_same(left: &Value, right: &Value) -> Outcome<bool> {
    checked_same_with(left, right, true)
}

fn checked_same_with(
    left: &Value,
    right: &Value,
    keys: bool,
) -> Outcome<bool> {
    let mut todo = vec![Pair::Values(left.clone(), right.clone(), 0)];
    while let Some(pair) = todo.pop() {
        let same = match pair {
            Pair::Values(a, b, level) => same_one(&a, &b, level, &mut todo, keys)?,
            Pair::Entries(entries) => entries.next(&mut todo)?,
        };
        if !same {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Work item of a comparison: two values with the number of blocks they are
/// inside of, or the entries of two maps that are still to be compared.
enum Pair {
    Values(Value, Value, u32),
    Entries(Entries),
}

struct Entries {
    left: std::iter::Enumerate<std::vec::IntoIter<(Value, Value)>>,
    right: Vec<(Value, Value)>,
    sorted: bool,
    level: u32,
}

impl Entries {
    /// Finds the pair of the next entry, and queues its value before the rest.
    fn next(mut self, todo: &mut Vec<Pair>) -> Outcome<bool> {
        let Some((i, (key, value))) = self.left.next() else {
            return Ok(true);
        };
        let found = if self.sorted {
            key_same(&key, &self.right[i].0)?.then_some(i)
        } else {
            pair_index(&self.right, &key)?
        };
        let Some(found) = found else {
            return Ok(false);
        };
        let pair = Pair::Values(value, self.right[found].1.clone(), self.level);
        todo.push(Pair::Entries(self));
        todo.push(pair);
        Ok(true)
    }
}

fn decimal_same(a: Decimal, b: Decimal, _keys: bool) -> Outcome<bool> {
    Ok(a.key_eq(b))
}

/// Compares a single pair of values, pushing composite children onto the
/// worklist. Objects are compared structurally without cycle tracking
/// because single ownership prevents cycles.
fn same_one(
    left: &Value,
    right: &Value,
    level: u32,
    todo: &mut Vec<Pair>,
    keys: bool,
) -> Outcome<bool> {
    Ok(match (left, right) {
        (Value::Int(a, _), Value::Int(b, _)) => a == b,
        (Value::Int(a, _), Value::Dec(b))
        | (Value::Dec(b), Value::Int(a, _)) => {
            decimal_same(Decimal::from_int(*a), *b, keys)?
        }
        (Value::Int(a, _), Value::Float(b, bits))
        | (Value::Float(b, bits), Value::Int(a, _)) => {
            int_to_float(*a, *bits) == *b
        }
        (Value::List(a, _), Value::List(b, _)) => {
            let level = entered(level)?;
            let (x, y) = (a.borrow().clone(), b.borrow().clone());
            if x.len() != y.len() {
                return Ok(false);
            }
            for (x, y) in x.into_iter().zip(y).rev() {
                todo.push(Pair::Values(x, y, level));
            }
            true
        }
        (Value::Map(a, _, sa), Value::Map(b, _, sb)) => {
            let level = entered(level)?;
            let (x, y) = (a.borrow().clone(), b.borrow().clone());
            if x.len() != y.len() {
                return Ok(false);
            }
            todo.push(Pair::Entries(Entries {
                left: x.into_iter().enumerate(),
                right: y,
                sorted: *sa && *sb,
                level,
            }));
            true
        }
        (
            Value::Entity {
                type_name: an,
                fields: af,
            },
            Value::Entity {
                type_name: bn,
                fields: bf,
            },
        ) => {
            let level = entered(level)?;
            if an != bn {
                return Ok(false);
            }
            let (x, y) = (af.borrow().clone(), bf.borrow().clone());
            same_fields(&x, &y, level, todo)
        }
        (
            Value::Cell { addr: a, .. },
            Value::Cell { addr: b, .. },
        )
        | (
            Value::Addr { addr: a, .. },
            Value::Addr { addr: b, .. },
        )
        | (
            Value::Machine { addr: a, .. },
            Value::Machine { addr: b, .. },
        ) => a == b,
        (
            Value::Struct {
                type_name: an,
                fields: af,
            },
            Value::Struct {
                type_name: bn,
                fields: bf,
            },
        ) => an == bn && same_fields(af, bf, level, todo),
        (
            Value::Variant {
                enum_name: ae,
                variant: av,
                fields: af,
            },
            Value::Variant {
                enum_name: be,
                variant: bv,
                fields: bf,
            },
        ) => ae == be && av == bv && same_fields(af, bf, level, todo),
        (Value::Opt(Opt::Some(a)), Value::Opt(Opt::Some(b))) => {
            todo.push(Pair::Values((**a).clone(), (**b).clone(), level));
            true
        }
        (Value::Opt(Opt::Empty(_)), Value::Opt(Opt::Empty(_))) => true,
        (
            Value::Opt(Opt::Fault {
                fault: af,
                value: av,
                ..
            }),
            Value::Opt(Opt::Fault {
                fault: bf,
                value: bv,
                ..
            }),
        ) => {
            if af != bf {
                return Ok(false);
            }
            todo.push(Pair::Values((**av).clone(), (**bv).clone(), level));
            true
        }
        (Value::Opt(_), Value::Opt(_)) => false,
        (Value::Bool(a), Value::Bool(b)) => a == b,
        (Value::Char(a), Value::Char(b)) => a == b,
        (Value::Str(a), Value::Str(b)) => a == b,
        (Value::Dec(a), Value::Dec(b)) => decimal_same(*a, *b, keys)?,
        (Value::Float(a, _), Value::Float(b, _)) => a == b,
        (Value::Resource(a), Value::Resource(b)) => a == b,
        (Value::Unit, Value::Unit) => true,
        (
            Value::Range {
                next: an,
                end: ae,
                through: at,
                ..
            },
            Value::Range {
                next: bn,
                end: be,
                through: bt,
                ..
            },
        ) => an == bn && ae == be && at == bt,
        (
            Value::Ptr {
                at: aat,
                path: apath,
                ..
            },
            Value::Ptr {
                at: bat,
                path: bpath,
                ..
            },
        ) => Rc::ptr_eq(aat, bat) && apath == bpath,
        (
            Value::Span {
                store: a,
                from: af,
                len: al,
                ..
            },
            Value::Span {
                store: b,
                from: bf,
                len: bl,
                ..
            },
        ) => {
            if !Rc::ptr_eq(a, b) || al != bl {
                false
            } else if af == bf {
                true
            } else if *al > 0 {
                false
            } else {
                let s = a.borrow();
                let (lo, hi) = if af < bf { (*af, *bf) } else { (*bf, *af) };
                s.types[lo..hi].iter().all(|ty| {
                    matches!(ty, Ty::Str)
                        || matches!(
                            ty,
                            Ty::Optional(inner, faults)
                                if faults.is_unnamed_only() && matches!(**inner, Ty::Str)
                        )
                })
            }
        }
        _ => false,
    })
}

/// Matches field names immediately and queues field value pairs for comparison.
fn same_fields(
    a: &[(String, Value)],
    b: &[(String, Value)],
    level: u32,
    todo: &mut Vec<Pair>,
) -> bool {
    if a.len() != b.len()
        || a.iter().zip(b).any(|((an, _), (bn, _))| an != bn)
    {
        return false;
    }
    for ((_, av), (_, bv)) in a.iter().zip(b).rev() {
        todo.push(Pair::Values(av.clone(), bv.clone(), level));
    }
    true
}

/// Finds a map key by equality without masking decimal comparison errors.
pub(crate) fn pair_index(
    items: &[(Value, Value)],
    key: &Value,
) -> Outcome<Option<usize>> {
    for (index, (candidate, _)) in items.iter().enumerate() {
        if key_same(candidate, key)? {
            return Ok(Some(index));
        }
    }
    Ok(None)
}

/// Total order of `TreeMap` keys.
pub(crate) fn key_order(
    left: &Value,
    right: &Value,
) -> std::cmp::Ordering {
    match (left, right) {
        (Value::Int(a, _), Value::Int(b, _)) => a.cmp(b),
        (Value::Int(a, _), Value::Dec(b)) => {
            Decimal::from_int(*a).key_cmp(*b)
        }
        (Value::Dec(a), Value::Int(b, _)) => {
            a.key_cmp(Decimal::from_int(*b))
        }
        (Value::Dec(a), Value::Dec(b)) => a.key_cmp(*b),
        (Value::Char(a), Value::Char(b)) => a.cmp(b),
        (Value::Str(a), Value::Str(b)) => a.cmp(b),
        _ => unreachable!("TreeMap keys share one ordered type"),
    }
}

/// Position of `key` in a map, or the insertion place for a sorted map.
pub(crate) fn slot(
    items: &[(Value, Value)],
    key: &Value,
    sorted: bool,
) -> Outcome<Result<usize, usize>> {
    if !sorted {
        return Ok(match pair_index(items, key)? {
            Some(i) => Ok(i),
            None => Err(items.len()),
        });
    }
    let (mut low, mut high) = (0usize, items.len());
    while low < high {
        let mid = low + (high - low) / 2;
        match key_order(&items[mid].0, key) {
            std::cmp::Ordering::Less => low = mid + 1,
            std::cmp::Ordering::Greater => high = mid,
            std::cmp::Ordering::Equal => return Ok(Ok(mid)),
        }
    }
    Ok(Err(low))
}

fn is_comparison(op: BinOp) -> bool {
    use BinOp::*;
    matches!(op, Eq | Ne | Lt | Le | Gt | Ge)
}

/// Orders two values, distinguishing unordered results from errors.
///
/// `Ok(None)` means no ordering exists by language rules (such as `NaN`),
/// whereas `Err` means comparing failed (for example, decimals whose
/// scales cannot fit in a common mantissa).
///
/// Although strict float arithmetic prevents producing new `NaN` values,
/// the unordered branch remains as a safeguard.
fn order(
    left: &Value,
    right: &Value,
) -> Outcome<Option<std::cmp::Ordering>> {
    Ok(match (left, right) {
        (Value::Int(a, _), Value::Int(b, _)) => a.partial_cmp(b),
        (Value::Float(a, _), Value::Float(b, _)) => a.partial_cmp(b),
        (Value::Dec(a), Value::Dec(b)) => Some(a.key_cmp(*b)),
        (Value::Char(a), Value::Char(b)) => a.partial_cmp(b),
        (Value::Str(a), Value::Str(b)) => a.partial_cmp(b),
        (Value::Bool(a), Value::Bool(b)) => a.partial_cmp(b),
        _ => None,
    })
}

/// Evaluates a relational comparison operator.
fn compare(op: BinOp, left: &Value, right: &Value) -> Outcome<bool> {
    use BinOp::*;
    match op {
        Eq => return checked_same(left, right),
        Ne => return Ok(!checked_same(left, right)?),
        _ => {}
    }
    let Some(ord) = order(left, right)? else {
        return Ok(false);
    };
    use std::cmp::Ordering::*;
    Ok(match op {
        Lt => ord == Less,
        Le => ord != Greater,
        Gt => ord == Greater,
        Ge => ord != Less,
        _ => unreachable!("only comparisons reach here"),
    })
}

#[cfg(test)]
mod value_tests {
    use super::tests::{build, output};
    use super::*;

    /// Runs a program to a fault on a thread with an enlarged stack so the
    /// language call-depth limit fires before the test runner stack limit.
    fn fault(src: &str) -> Fault {
        const ROOM: usize = 64 * 1024 * 1024;
        let program = build(src);
        std::thread::scope(|s| {
            std::thread::Builder::new()
                .stack_size(ROOM)
                .spawn_scoped(s, || {
                    let mut out: Vec<String> = Vec::new();
                    match run(&program, &mut out)
                        .expect_err("ожидалась авария")
                    {
                        Escape::Fault(f) => f,
                        other => panic!(
                            "ожидалась авария, а получено {other:?}"
                        ),
                    }
                })
                .expect("поток прогона")
                .join()
                .expect("прогон не паникует")
        })
    }
    #[test]
    fn arithmetic_and_substitution() {
        assert_eq!(
            output(
                "main() { a as int = 2; b as int = 3;
                    fortis_print(\"{a + b * 4}\"); }"
            ),
            vec!["14"]
        );
    }

    #[test]
    fn a_number_equals_itself_at_any_width() {
        assert_eq!(
            output(
                "main() { a as i8 = 1;
                             fortis_print(\"{a == 1} {a != 1}\"); }"
            ),
            vec!["true false"]
        );
        assert_eq!(
            output(
                "main() { a as i8 = 1;
                             shown as string = match a { 1 => \"один\",
                                             _ => \"другое\" }; fortis_print(\"{shown}\"); }"
            ),
            vec!["один"]
        );
        assert_eq!(
            output(
                "main() { xs as List<i8> = [1, 2];
                             ys as List<i8> = [1, 2];
                             fortis_print(\"{xs == ys}\"); }"
            ),
            vec!["true"]
        );
    }

    #[test]
    fn width_reaches_places_and_fields() {
        assert_eq!(
            fault(
                "main() { xs as List<i8> = [127];
                            fortis_print(\"{xs[0] + 1}\"); }"
            ),
            Fault::ArithmeticOverflow
        );
        assert_eq!(
            fault(
                "struct P { n as i8; }
                   main() { p as P = P { n = 127 };
                            fortis_print(\"{p::n + 1}\"); }"
            ),
            Fault::ArithmeticOverflow
        );
    }

    #[test]
    fn a_whole_number_in_a_fractional_place_becomes_fractional() {
        assert_eq!(
            output(
                "main() { f as float = 1;
                             fortis_print(\"{f + 0.5}\"); }"
            ),
            vec!["1.5"]
        );
    }

    #[test]
    fn a_decimal_and_a_whole_number_compare() {
        assert_eq!(
            output(
                "main() { a as decimal = 1;
                             fortis_print(\"{a == 1} {a < 2} {a >= 1}\"); }"
            ),
            vec!["true true true"]
        );
    }

    #[test]
    fn a_distant_scale_compares_by_sign() {
        assert_eq!(
            output(
                "main() {
                 big as decimal =
                     170141183460469231731687303715884105727d;
                 small as decimal = 0.1d;
                 fortis_print(\"{big < small} {big > small}\");
                 }"
            ),
            vec!["false true"]
        );
    }

    #[test]
    fn a_decimal_remainder_takes_the_sign_of_the_dividend() {
        assert_eq!(
            output(
                "main() { fortis_print(\"{5.0d % 2.0d} {-7.5d % 2.0d}\"); }"
            ),
            vec!["1.00 -1.50"]
        );
        assert_eq!(
            fault("main() { fortis_print(\"{5.0d % 0.0d}\"); }"),
            Fault::DivisionByZero
        );
    }

    #[test]
    fn the_lowest_number_is_reachable() {
        assert_eq!(
            output(
                "main() { a as i128 =
                        -170141183460469231731687303715884105728;
                    fortis_print(\"{a}\"); }"
            ),
            vec!["-170141183460469231731687303715884105728"]
        );
    }

    #[test]
    fn division_rounds_away_from_zero_on_both_sides() {
        assert_eq!(
            output(
                "main() { fortis_print(\"{-2.0d / 3.0d} {2.0d / 3.0d}\"); }"
            ),
            vec!["-0.666666667 0.666666667"]
        );
        assert_eq!(
            output("main() { fortis_print(\"{2.0d / -3.0d}\"); }"),
            vec!["-0.666666667"]
        );
    }

    #[test]
    fn a_narrow_float_counts_narrowly() {
        assert_eq!(
            output(
                "main() { a as f32 = 0.1;
                             b as f64 = 0.1;
                             fortis_print(\"{a + a + a}\");
                             fortis_print(\"{b + b + b}\"); }"
            ),
            vec!["0.30000001192092896", "0.30000000000000004"]
        );
        assert_eq!(
            output(
                "main() { d as f32 = 16777217.0; fortis_print(\"{d}\"); }"
            ),
            vec!["16777216"]
        );
    }

    #[test]
    fn a_left_shift_loses_no_bits() {
        assert_eq!(
            fault("main() { a as i128 = 1; fortis_print(\"{a << 127}\"); }"),
            Fault::ArithmeticOverflow
        );
        assert_eq!(
            fault("main() { a as i128 = 2; fortis_print(\"{a << 127}\"); }"),
            Fault::ArithmeticOverflow
        );
        assert_eq!(
            output("main() { a as int = 1; fortis_print(\"{a << 10}\"); }"),
            vec!["1024"]
        );
    }

    #[test]
    fn overflow_is_a_fault_not_a_wrap() {
        assert_eq!(
            fault(
                "main() { a as i8 = 127; b as i8 = a + 1;
                   fortis_print(\"{b}\"); }"
            ),
            Fault::ArithmeticOverflow
        );
        assert_eq!(
            fault(
                "main() { a as u8 = 0; b as u8 = a - 1;
                   fortis_print(\"{b}\"); }"
            ),
            Fault::ArithmeticOverflow
        );
    }

    #[test]
    fn division_by_zero_is_a_fault() {
        assert_eq!(
            fault(
                "main() { a as int = 1; b as int = 0;
                   fortis_print(\"{a / b}\"); }"
            ),
            Fault::DivisionByZero
        );
    }

    #[test]
    fn width_travels_with_the_value() {
        assert_eq!(
            output(
                "main() { a as i32 = 127; b as i32 = a + 1;
                    fortis_print(\"{b}\"); }"
            ),
            vec!["128"]
        );
    }

    #[test]
    fn decimal_is_exact() {
        assert_eq!(
            output(
                "main() { a as decimal = 0.10d;
                    b as decimal = 0.20d; fortis_print(\"{a + b}\"); }"
            ),
            vec!["0.30"]
        );
        assert_eq!(
            output("main() { a as decimal = 1; fortis_print(\"{a}\"); }"),
            vec!["1.00"]
        );
        assert_eq!(
            output(
                "main() { p as decimal = 19.99d;
                    fortis_print(\"{p * 3}\"); }"
            ),
            vec!["59.97"]
        );
    }

    #[test]
    fn comparison_chain_evaluates_the_middle_once() {
        assert_eq!(
            output(
                "main() { i as int = 5; n as int = 9;
                    fortis_print(\"{0 <= i < n}\"); }"
            ),
            vec!["true"]
        );
        assert_eq!(
            output(
                "main() { i as int = 9; n as int = 9;
                    fortis_print(\"{0 <= i < n}\"); }"
            ),
            vec!["false"]
        );
    }

    #[test]
    fn logic_short_circuits() {
        assert_eq!(
            output(
                "main() { a as int = 0;
                    fortis_print(\"{false && 1 / a > 0}\"); }"
            ),
            vec!["false"]
        );
    }

    #[test]
    fn shift_beyond_the_width_is_a_fault() {
        assert_eq!(
            fault(
                "main() { a as i8 = 1; b as i8 = a << 8;
                   fortis_print(\"{b}\"); }"
            ),
            Fault::ArithmeticOverflow
        );
    }

    #[test]
    fn float_overflow_is_a_fault_not_infinity() {
        assert_eq!(
            fault(
                "main() { a as f32 = 100000000000000000000.0;
                          fortis_print(\"{a * a}\"); }"
            ),
            Fault::ArithmeticOverflow
        );
        assert_eq!(
            output(
                "main() { a as f64 = 100000000000000000000.0;
                          fortis_print(\"{a * a}\"); }"
            ),
            vec!["10000000000000000000000000000000000000000"]
        );
        assert_eq!(
            fault(
                "main() { a as f64 = 100000000000000000000.0;
                          b as f64 = a * a;
                          c as f64 = b * b;
                          d as f64 = c * c;
                          fortis_print(\"{d * d}\"); }"
            ),
            Fault::ArithmeticOverflow
        );
    }

    #[test]
    fn float_division_by_zero_is_a_fault() {
        assert_eq!(
            fault(
                "main() { z as float = 0.0;
                          fortis_print(\"{1.0 / z}\"); }"
            ),
            Fault::DivisionByZero
        );
        assert_eq!(
            fault(
                "main() { z as float = 0.0;
                          fortis_print(\"{0.0 / z}\"); }"
            ),
            Fault::DivisionByZero
        );
        assert_eq!(
            fault(
                "main() { z as float = 0.0;
                          fortis_print(\"{1.0 % z}\"); }"
            ),
            Fault::DivisionByZero
        );
    }

    #[test]
    fn a_non_finite_argument_travels_without_a_fault() {
        let got = float_op(BinOp::Add, f64::NAN, 1.0, 64);
        assert!(
            matches!(got, Ok(Value::Float(v, 64)) if v.is_nan()),
            "не-число обязано пройти насквозь: {got:?}"
        );
        let got = float_op(BinOp::Mul, f64::INFINITY, 2.0, 64);
        assert!(
            matches!(
                got,
                Ok(Value::Float(v, 64)) if v == f64::INFINITY
            ),
            "бесконечность обязана пройти насквозь: {got:?}"
        );
        let nan = Value::Float(f64::NAN, 64);
        let one = Value::Float(1.0, 64);
        assert_eq!(compare(BinOp::Lt, &nan, &one), Ok(false));
        assert_eq!(compare(BinOp::Ge, &nan, &one), Ok(false));
        assert_eq!(compare(BinOp::Eq, &nan, &nan), Ok(false));
    }

    #[test]
    fn an_integer_literal_uses_the_float_operand_type() {
        assert_eq!(
            output(
                "main() { a as float = 1.5;
                          fortis_print(\"{a + 1}\"); }"
            ),
            vec!["2.5"]
        );
        assert_eq!(
            output(
                "main() { a as mut float = 1.5;
                          a = 1; fortis_print(\"{a + 1}\"); }"
            ),
            vec!["2"]
        );
    }
}

/// Outcome of executing a statement block, distinguishing normal
/// completion from early exits (`break`, `continue`, `return`).
#[derive(Debug, Clone, PartialEq)]
pub enum Flow {
    /// Block completed normally.
    Normal,
    /// `break`: exits the innermost loop.
    Break,
    /// `continue`: advances the innermost loop to its next iteration.
    Continue,
    /// `return`: exits the enclosing function with an optional value.
    Return(Option<Value>),
}

#[cfg(test)]
mod branch_tests {
    use super::tests::output;

    #[test]
    fn one_branch_runs_not_both() {
        assert_eq!(
            output(
                "main() { a as int = 1;
                    if a > 0 { fortis_print(\"плюс\"); } else {
                    fortis_print(\"минус\"); } }"
            ),
            vec!["плюс"]
        );
    }

    #[test]
    fn else_if_chains() {
        let src = "main() { a as int = 5;
                   if a < 0 { fortis_print(\"мало\"); }
                   else if a < 10 { fortis_print(\"средне\"); }
                   else { fortis_print(\"много\"); } }";
        assert_eq!(output(src), vec!["средне"]);
    }
}
pub(crate) fn make_range(start: &Value, end: Option<&Value>) -> Value {
    let Value::Int(a, width) = start else {
        unreachable!("checker ensured the bounds are integers");
    };
    let (end, through) = match end {
        Some(Value::Int(b, _)) => (*b, false),
        Some(_) => {
            unreachable!("checker ensured the bounds are integers")
        }
        None => (width.max(), true),
    };
    Value::Range {
        next: *a,
        end,
        through,
        width: *width,
    }
}

#[cfg(test)]
mod loop_tests {
    use super::tests::output;

    #[test]
    fn an_open_range_reaches_the_largest_number() {
        assert_eq!(
            output(
                "main() {
                        a as i128 =
                            170141183460469231731687303715884105726;
                        for i in a.. {
                            fortis_print(\"{i}\");
                        }
                    }"
            ),
            vec![
                "170141183460469231731687303715884105726",
                "170141183460469231731687303715884105727"
            ]
        );
    }

    #[test]
    fn while_checks_before_the_first_pass() {
        assert_eq!(
            output(
                "main() { n as mut int = 0; while n > 0 {
                    fortis_print(\"раз\"); }
                    fortis_print(\"конец {n}\"); }"
            ),
            vec!["конец 0"]
        );
    }

    #[test]
    fn a_range_leaves_its_right_end_out() {
        assert_eq!(
            output(
                "main() { n as mut int = 0;
                    for i in 0..3 { n = n + 1; }
                    fortis_print(\"{n}\"); }"
            ),
            vec!["3"]
        );
    }

    #[test]
    fn backwards_range_is_empty_not_reversed() {
        assert_eq!(
            output(
                "main() { n as mut int = 0;
                    for i in 10..0 { n = n + 1; }
                    fortis_print(\"{n}\"); }"
            ),
            vec!["0"]
        );
    }

    #[test]
    fn break_and_continue_reach_the_nearest_loop() {
        assert_eq!(
            output(
                "main() { for i in 0..10 {
                    if i == 1 { continue; } if i > 2 { break; }
                    fortis_print(\"{i}\"); } }"
            ),
            vec!["0", "2"]
        );
    }

    #[test]
    fn an_open_range_stops_at_the_top_of_the_width() {
        assert_eq!(
            output(
                "main() { low as u8 = 253;
                    for b in low.. { fortis_print(\"{b}\"); } }"
            ),
            vec!["253", "254", "255"]
        );
    }

    #[test]
    fn a_range_is_printed_as_written() {
        assert_eq!(
            output(
                "main() { r as Range<int> = 2..5; low as u8 = 7;
                    fortis_print(\"{r} {low..}\"); }"
            ),
            vec!["2..5 7.."]
        );
    }

    #[test]
    fn assignment_writes_where_the_name_lives() {
        assert_eq!(
            output(
                "main() { total as mut int = 0;
                    for i in 1..4 { total = total + i; }
                    fortis_print(\"{total}\"); }"
            ),
            vec!["6"]
        );
    }
}
#[cfg(test)]
mod function_tests {
    use super::tests::output;

    #[test]
    fn arguments_arrive_in_the_frame() {
        assert_eq!(
            output(
                "main() { fortis_print(\"{add(20, 22)}\"); }
                    add(a as int, b as int) as int { return a + b; }"
            ),
            vec!["42"]
        );
    }

    #[test]
    fn names_of_the_caller_are_not_visible() {
        assert_eq!(
            output(
                "main() { a as int = 1; fortis_print(\"{twice(5)} {a}\"); }
                    twice(a as int) as int { return a + a; }"
            ),
            vec!["10 1"]
        );
    }

    #[test]
    fn argument_is_preserved_across_recursive_call() {
        assert_eq!(
            output(
                "countdown(n as int) {
                    if n > 0 { countdown(n - 1); }
                    fortis_print(\"{n}\");
                }
                main() { countdown(3); }"
            ),
            vec!["0", "1", "2", "3"]
        );
    }

    #[test]
    fn return_leaves_the_function_not_just_the_block() {
        assert_eq!(
            output(
                "main() { fortis_print(\"{first_even()}\"); }
                    first_even() as int {
                        for i in 1..10 { if i % 2 == 0 { return
                        i; } }
                        return 0; }"
            ),
            vec!["2"]
        );
    }

    #[test]
    fn result_keeps_the_declared_width() {
        assert_eq!(
            output(
                "main() { fortis_print(\"{small(1)}\"); }
                    small(x as i8) as i8 { return x + 1; }"
            ),
            vec!["2"]
        );
    }

    #[test]
    fn function_without_result_gives_nothing() {
        assert_eq!(
            output(
                "main() { greet(\"мир\"); }
                    greet(who as string) { fortis_print(\"привет, {who}\");
                    }"
            ),
            vec!["привет, мир"]
        );
    }
}
#[cfg(test)]
mod match_tests {
    use super::tests::output;

    #[test]
    fn first_matching_arm_wins() {
        assert_eq!(
            output(
                "main() { n as int = 3;
                    s as string = match n {
                    1 => \"раз\", 3 => \"три\", _ => \"и\" };
                    fortis_print(\"{s}\"); }"
            ),
            vec!["три"]
        );
    }

    #[test]
    fn wildcard_catches_the_rest() {
        assert_eq!(
            output(
                "main() { n as int = 99;
                    s as string = match n {
                    1 => \"раз\", _ => \"иначе\" };
                    fortis_print(\"{s}\"); }"
            ),
            vec!["иначе"]
        );
    }

    #[test]
    fn no_fallthrough_between_arms() {
        assert_eq!(
            output(
                "main() { n as int = 1;
                    s as string = match n {
                    1 => \"раз\", 2 => \"два\", _ => \"и\" };
                    fortis_print(\"{s}\"); }"
            ),
            vec!["раз"]
        );
    }

    #[test]
    fn subject_is_evaluated_once() {
        assert_eq!(
            output(
                "main() { s as string = match two() {
                    2 => \"два\", _ => \"и\" };
                    fortis_print(\"{s}\"); }
                    two() as int { return 2; }"
            ),
            vec!["два"]
        );
    }

    #[test]
    fn a_decimal_subject_recognizes_an_integer_literal() {
        assert_eq!(
            output(
                "main() { x as decimal = 1.0d;
                    y as int = match x {
                        1 => 7, 1.0d => 8, _ => 0 };
                    fortis_print(\"{y}\"); }"
            ),
            vec!["7"]
        );
    }
}

/// Maximum call-frame nesting depth enforced identically across debug,
/// release, and all target platforms.
pub const MAX_CALL_DEPTH: u32 = 120;

#[cfg(test)]
mod recursion_tests {
    use super::tests::{build, output};
    use super::*;

    /// Runs a program to a fault on a thread with an enlarged stack so the
    /// language call-depth limit fires before the test runner stack limit.
    fn fault(src: &str) -> Fault {
        const ROOM: usize = 64 * 1024 * 1024;
        let program = build(src);
        std::thread::scope(|s| {
            std::thread::Builder::new()
                .stack_size(ROOM)
                .spawn_scoped(s, || {
                    let mut out: Vec<String> = Vec::new();
                    match run(&program, &mut out)
                        .expect_err("ожидалась авария")
                    {
                        Escape::Fault(f) => f,
                        other => panic!(
                            "ожидалась авария, а получено {other:?}"
                        ),
                    }
                })
                .expect("поток прогона")
                .join()
                .expect("прогон не паникует")
        })
    }

    #[test]
    fn recursion_works_because_frames_are_separate() {
        assert_eq!(
            output(
                "main() { fortis_print(\"{factorial(5)}\"); }
                    factorial(n as int) as int {
                        if n <= 1 { return 1; }
                        return n * factorial(n - 1); }"
            ),
            vec!["120"]
        );
    }

    #[test]
    fn endless_recursion_stops_with_a_fault() {
        assert_eq!(
            fault(
                "main() { fortis_print(\"{deeper(1)}\"); }
                   deeper(n as int) as int { return deeper(n + 1); }"
            ),
            Fault::StackLimitExceeded
        );
    }

    #[test]
    fn mutual_recursion_counts_too() {
        assert_eq!(
            fault(
                "main() { fortis_print(\"{ping(1)}\"); }
                   ping(n as int) as int { return pong(n + 1); }
                   pong(n as int) as int { return ping(n + 1); }"
            ),
            Fault::StackLimitExceeded
        );
    }

    #[test]
    fn depth_goes_back_down_after_a_call() {
        assert_eq!(
            output(
                "main() { n as mut int = 0;
                    for i in 0..300 { n = n + one(); }
                    fortis_print(\"{n}\"); }
                    one() as int { return 1; }"
            ),
            vec!["300"]
        );
    }
}

#[cfg(test)]
mod optional_tests {
    use super::tests::output;

    #[test]
    fn empty_and_a_value_are_different() {
        assert_eq!(
            output(
                "main() { a_from as List<int> = []; a as ~int =
                 a_from.first(); b as ~int = 7;
                    x as int = a.or(-1); y as int = b.or(-1);
                    fortis_print(\"{x} {y}\"); }"
            ),
            vec!["-1 7"]
        );
    }

    #[test]
    fn a_value_of_zero_is_not_empty() {
        assert_eq!(
            output(
                "main() { a as ~int = 0; n as int = a.or(-1);
                    fortis_print(\"{n}\"); }"
            ),
            vec!["0"]
        );
    }

    #[test]
    fn nesting_keeps_the_layers_apart() {
        assert_eq!(
            output(
                "main() { a_from as List<int> = []; a as ~int =
                 a_from.first(); b as ~(~int) = a;
                    n as int = b.then { |inner| inner.or(-1) }
                        .or(-2);
                    fortis_print(\"{n}\"); }"
            ),
            vec!["-1"]
        );
    }

    #[test]
    fn generic_substitution_wraps_instead_of_unwrapping() {
        assert_eq!(
            output(
                "keep<T>(v as T) as ~T { return v; }
                 main() { a_from as List<int> = []; a as ~int =
                 a_from.first(); b as ~(~int) = keep(a);
                     n as int = b.then { |inner| inner.or(-1) }
                         .or(-2);
                     fortis_print(\"{n}\"); }"
            ),
            vec!["-1"]
        );
    }

    #[test]
    fn all_names_the_first_absence_and_keeps_the_source() {
        let lines = output(
            "main() { xs as List<int> = [];
                 a as ~int = xs.first();
                 b_from as List<int> = []; b as ~int = b_from.first();
                 items as List<~int> = [a, b];
                 all as ~List<int> = items.all();
                 none as List<int> = [];
                 n as List<int> =
                     all.or_else { fortis_print(\"{~}\"); none };
                 fortis_print(\"{items.len()} {n.len()}\"); }",
        );
        assert!(
            lines[0].starts_with("R1004 IndexOutOfBounds"),
            "{:?}",
            lines
        );
        assert_eq!(lines[1], "2 0");
    }

    #[test]
    fn found_drops_empties_and_keeps_the_source() {
        assert_eq!(
            output(
                "main() { a as ~int = 1; b_from as List<int> = []; b
                 as ~int = b_from.first();
                     c as ~int = 3;
                     items as List<~int> = [a, b, c];
                     found as List<int> = items.found();
                     fortis_print(\"{items.len()} {found}\"); }"
            ),
            vec!["3 [1, 3]"]
        );
    }

    #[test]
    fn or_is_eager_and_or_else_is_lazy() {
        assert_eq!(
            output(
                "side() as int { fortis_print(\"side\"); return 5; }
                 main() {
                     a_from as List<int> = []; a as ~int =
                     a_from.first();
                     b as int = a.or(side());
                     fortis_print(\"{b}\");
                     c as ~int = 1;
                     d as int = c.or_else { side() };
                     fortis_print(\"{d}\");
                     e as ~int = 2;
                     f as int = e.or(side());
                     fortis_print(\"{f}\");
                 }"
            ),
            vec!["side", "5", "1", "side", "2"]
        );
    }

    #[test]
    fn with_evaluates_other_even_when_the_first_is_empty() {
        assert_eq!(
            output(
                "other() as ~int { fortis_print(\"other\"); return 7; }
                 main() { a_from as List<int> = []; a as ~int =
                 a_from.first();
                     pair as ~int = a.with(other()).then {
                         |x, y| x + y };
                     n as int = pair.or(0);
                     fortis_print(\"{n}\"); }"
            ),
            vec!["other", "0"]
        );
    }

    #[test]
    fn with_takes_the_first_cause() {
        let lines = output(
            "main() { xs as List<int> = [];
                 a as ~int = xs.first();
                 b_from as List<int> = []; b as ~int = b_from.first();
                 pair as ~int = a.with(b).then { |x, y| x + y };
                 n as int = pair.or_else { fortis_print(\"{~}\"); 0 };
                 fortis_print(\"{n}\"); }",
        );
        assert!(
            lines[0].starts_with("R1004 IndexOutOfBounds"),
            "{:?}",
            lines
        );
        assert_eq!(lines[1], "0");
    }

    #[test]
    fn decimals_compare_by_value_not_by_scale() {
        assert_eq!(
            output(
                "main() { a as decimal = 1.50d; b as decimal = 1.6d;
                    fortis_print(\"{a < b} {a == 1.5d}\"); }"
            ),
            vec!["true true"]
        );
    }
}
pub(crate) fn absent_at_sites(
    reason: Reason,
    at: Span,
    sites: &fortis_check::SiteTable,
) -> Value {
    let site = sites.index_of(at, reason).unwrap_or(UNPLACED);
    let cause = Cause::new(reason, site)
        .expect("an absence reason can be a value");
    Value::Opt(Opt::Empty(cause))
}
pub(crate) fn field_of_with_cells(
    owner: &Value,
    name: &str,
    cells: Option<&CellTable<CellState, Letter>>,
) -> Value {
    let found = match owner {
        Value::Struct { fields, .. } => fields
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, v)| v.clone()),
        Value::Entity { fields, .. } => fields
            .borrow()
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, v)| v.clone()),
        Value::Machine { addr, .. } => cells.and_then(|table| {
            table.resolve(*addr).ok().and_then(|s| {
                s.fields
                    .iter()
                    .find(|(n, _)| n == name)
                    .map(|(_, v)| v.clone())
            })
        }),
        Value::Variant { fields, .. } => {
            let field = name.split_once('.').map_or(name, |(_, f)| f);
            fields
                .iter()
                .find(|(n, _)| n == field)
                .map(|(_, v)| v.clone())
        }
        Value::Span { len, .. } if name == "len" => {
            Some(Value::Int(*len as i128, IntWidth::signed(64)))
        }
        _ => None,
    };
    found.expect("checker found this field")
}
#[derive(Debug, Clone, PartialEq)]
pub enum Place {
    Field(String),
    Index(Value),
    /// Steps inside a present `~T` optional value.
    Inside,
    /// Steps into the payload of a named fault.
    Fault,
    /// Steps into a named field of an enum variant payload.
    Payload(String),
}

/// Validates a list index and converts it to `usize`. Negative indices
/// are rejected rather than wrapping from the end.
pub(crate) fn slot_of(at: i128, len: usize) -> Option<usize> {
    if at < 0 || at >= len as i128 {
        return None;
    }
    Some(at as usize)
}

/// Descends a place path to its final step and writes `value`.
///
/// Each `RefCell` borrow lasts for only a single step: values are cloned
/// out, updated recursively, and written back with two brief borrows so
/// re-entrant paths into the same object cannot trigger a borrow panic.
pub(crate) fn descend_with_cells(
    program: &Program,
    owner: &mut Value,
    path: &[Place],
    value: Value,
    inserts: bool,
    mut cells: Option<&mut CellTable<CellState, Letter>>,
) -> Outcome<()> {
    let (first, rest) = path.split_first().expect("path is not empty");
    match (owner, first) {
        (Value::Map(pairs, types, sorted), Place::Index(key)) => {
            let key = match types {
                Some((k, _)) => retag_spelling(key.clone(), k, program),
                None => key.clone(),
            };
            if rest.is_empty() {
                if inserts {
                    put_pair(program, pairs, types.as_ref(), key, value, *sorted)?;
                } else {
                    let value = match types {
                        Some((_, v)) => retag_spelling(value, v, program),
                        None => value,
                    };
                    let Ok(i) = slot(&pairs.borrow(), &key, *sorted)? else {
                        return Err(Fault::KeyNotFound.into());
                    };
                    pairs.borrow_mut()[i].1 = value;
                }
            } else {
                let taken = {
                    let seen = pairs.borrow();
                    let Ok(i) = slot(&seen, &key, *sorted)? else {
                        return Err(Fault::KeyNotFound.into());
                    };
                    seen[i].1.clone()
                };
                let mut inner = taken;
                descend_with_cells(program, &mut inner, rest, value, inserts, cells)?;
                let Ok(i) = slot(&pairs.borrow(), &key, *sorted)? else {
                    return Err(Fault::KeyNotFound.into());
                };
                pairs.borrow_mut()[i].1 = inner;
            }
        }
        (Value::List(items, _), Place::Index(Value::Int(at, _))) => {
            let (i, was) = {
                let seen = items.borrow();
                let Some(i) = slot_of(*at, seen.len()) else {
                    return Err(Fault::IndexOutOfBounds
                        .with_detail(Detail::Pair(
                            *at,
                            seen.len() as i128,
                        ))
                        .into());
                };
                (i, seen[i].clone())
            };
            if rest.is_empty() {
                let fixed = keep_type(program, &was, value);
                items.borrow_mut()[i] = fixed;
            } else {
                let mut inner = was;
                descend_with_cells(program, &mut inner, rest, value, inserts, cells)?;
                let mut back = items.borrow_mut();
                if i < back.len() {
                    back[i] = inner;
                }
            }
        }
        (
            Value::Struct {
                type_name, fields, ..
            },
            Place::Field(name),
        ) => {
            if rest.is_empty() {
                set_field(program, type_name, fields, name, value);
            } else {
                let slot = fields
                    .iter_mut()
                    .find(|(n, _)| n == name)
                    .map(|(_, v)| v)
                    .expect("checker found this field");
                descend_with_cells(program, slot, rest, value, inserts, cells)?;
            }
        }
        (
            Value::Entity {
                type_name, fields, ..
            },
            Place::Field(name),
        ) => {
            if rest.is_empty() {
                let mut taken = fields.borrow().clone();
                set_field(program, type_name, &mut taken, name, value);
                *fields.borrow_mut() = taken;
            } else {
                let mut inner = {
                    let seen = fields.borrow();
                    seen.iter()
                        .find(|(n, _)| n == name)
                        .map(|(_, v)| v.clone())
                        .expect("checker found this field")
                };
                descend_with_cells(program, &mut inner, rest, value, inserts, cells)?;
                let mut back = fields.borrow_mut();
                if let Some(slot) =
                    back.iter_mut().find(|(n, _)| n == name)
                {
                    slot.1 = inner;
                }
            }
        }
        (
            Value::Machine {
                type_name, addr, ..
            },
            Place::Field(name),
        ) => {
            let mut taken = cells
                .as_deref()
                .and_then(|table| table.resolve(*addr).ok().map(|s| s.fields.clone()))
                .expect("checker ensured the cell is alive");
            if rest.is_empty() {
                set_field(program, type_name, &mut taken, name, value);
            } else {
                let slot = taken
                    .iter_mut()
                    .find(|(n, _)| n == name)
                    .map(|(_, v)| v)
                    .expect("checker found this field");
                descend_with_cells(
                    program,
                    slot,
                    rest,
                    value,
                    inserts,
                    cells.as_deref_mut(),
                )?;
            }
            if let Some(table) = cells
                && let Ok(state) = table.resolve_mut(*addr)
            {
                state.fields = taken;
            }
        }
        (Value::Opt(Opt::Some(inner)), Place::Inside) => {
            if rest.is_empty() {
                **inner = value;
            } else {
                descend_with_cells(program, inner, rest, value, inserts, cells)?;
            }
        }
        (
            Value::Opt(Opt::Fault { value: inner, .. }),
            Place::Fault,
        ) => {
            if rest.is_empty() {
                **inner = value;
            } else {
                descend_with_cells(program, inner, rest, value, inserts, cells)?;
            }
        }
        (Value::Variant { fields, .. }, Place::Payload(name)) => {
            let slot = fields
                .iter_mut()
                .find(|(n, _)| n == name)
                .map(|(_, v)| v)
                .expect("checker found this field");
            if rest.is_empty() {
                *slot = value;
            } else {
                descend_with_cells(program, slot, rest, value, inserts, cells)?;
            }
        }
        _ => {
            unreachable!("checker matched the path with what it walks")
        }
    }
    Ok(())
}
pub(crate) fn keep_type(program: &Program, slot: &Value, value: Value) -> Value {
    match slot {
        Value::Int(_, w) => retag_spelling(value, &w.name(), program),
        Value::Float(_, bits) => {
            retag_spelling(value, &format!("f{bits}"), program)
        }
        Value::Dec(_) => retag_spelling(value, "decimal", program),
        Value::List(_, Some(inner)) => {
            retag_spelling(value, &format!("List<{inner}>"), program)
        }
        Value::Map(_, Some((key, val)), sorted) => {
            let name = if *sorted { "TreeMap" } else { "Map" };
            retag_spelling(value, &format!("{name}<{key}, \
                                            {val}>"), program)
        }
        _ => value,
    }
}
fn set_field(
    program: &Program,
    owner: &str,
    fields: &mut Vec<(String, Value)>,
    name: &str,
    value: Value,
) {
    let declared = program
        .types
        .iter()
        .find(|d| d.name == owner)
        .and_then(|d| d.fields.iter().find(|f| f.name == name))
        .map(|f| f.ty.clone());
    for (field, slot) in fields.iter_mut() {
        if field == name {
            *slot = match &declared {
                Some(ty) => retag(value, ty, program),
                None => keep_type(program, slot, value),
            };
            return;
        }
    }
    unreachable!("checker found this field");
}

#[cfg(test)]
mod data_tests {
    use super::tests::output;

    #[test]
    fn a_value_is_copied() {
        assert_eq!(
            output(
                "struct Point { x as mut int; y as int; }
                  main() { p as Point = Point { x = 1, y = 2 };
                           q as mut Point = p.copy();
                           q::x = 9;
                           fortis_print(\"{p::x} {q::x}\"); }"
            ),
            vec!["1 9"]
        );
    }

    #[test]
    fn an_object_is_given_away() {
        assert_eq!(
            output(
                "entity Box { value as mut int; }
                  main() { a as mut Box = Box { value = 1 };
                           c as mut Box = a;
                           c::value = 9;
                           fortis_print(\"{c::value}\"); }"
            ),
            vec!["9"]
        );
    }

    #[test]
    fn an_object_goes_into_a_call_and_comes_back() {
        assert_eq!(
            output(
                "entity Box { value as mut int; }
                  bump(b as mut Box) as Box {
                      b::value = b::value + 1;
                      return b;
                  }
                  main() { a as Box = Box { value = 1 };
                           c as Box = bump(a);
                           fortis_print(\"{c::value}\"); }"
            ),
            vec!["2"]
        );
    }

    #[test]
    fn a_value_does_not_survive_a_call() {
        assert_eq!(
            output(
                "struct Point { x as mut int; }
                  bump(p as mut Point) { p::x = p::x + 1; }
                  main() { a as Point = Point { x = 1 };
                           bump(a.copy());
                           fortis_print(\"{a::x}\"); }"
            ),
            vec!["1"]
        );
    }

    #[test]
    fn printing_looks_like_writing() {
        assert_eq!(
            output(
                "struct Point { x as int; y as int; }
                  main() {
                      p as Point = Point { x = 1, y = 2 };
                      fortis_print(\"{p}\");
                  }"
            ),
            vec!["Point { x = 1, y = 2 }"]
        );
    }

    #[test]
    fn a_write_goes_up_through_values() {
        assert_eq!(
            output(
                "struct Inner { n as mut int; }
                    struct Outer { inner as mut Inner; }
                    main() { o as mut Outer = Outer { inner = Inner {
                    n = 1 } };
                             copy as Outer = o.copy();
                             o::inner::n = 9;
                             fortis_print(\"{o::inner::n} {copy::inner::n}\");
                             }"
            ),
            vec!["9 1"]
        );
    }

    #[test]
    fn an_object_inside_a_value_is_written_in_place() {
        assert_eq!(
            output(
                "entity Shared { n as mut int; }
                    struct Holder { link as mut Shared; }
                    main() { s as Shared = Shared { n = 1 };
                             h as mut Holder = Holder { link = s };
                             h::link::n = 9;
                             fortis_print(\"{h::link::n}\"); }"
            ),
            vec!["9"]
        );
    }
}

/// Iterative `Drop` implementation preventing stack overflow.
///
/// Deeply nested chains of owned entities would overflow the call stack
/// under recursive drop. Uniquely owned children are moved onto an
/// explicit worklist and dropped in a loop; shared handles simply decrement
/// their reference count.
impl Drop for Value {
    fn drop(&mut self) {
        let mut rest = Vec::new();
        self.give_children(&mut rest);
        while let Some(mut next) = rest.pop() {
            next.give_children(&mut rest);
        }
    }
}

impl Value {
    /// Moves uniquely owned child values onto `rest` for iterative dropping.
    fn give_children(&mut self, rest: &mut Vec<Value>) {
        match self {
            Value::Opt(Opt::Some(inner)) => {
                let taken =
                    std::mem::replace(&mut **inner, Value::Unit);
                rest.push(taken);
            }
            Value::Opt(Opt::Fault { value: inner, .. }) => {
                let taken =
                    std::mem::replace(&mut **inner, Value::Unit);
                rest.push(taken);
            }
            Value::Struct { fields, .. }
            | Value::Variant { fields, .. } => {
                let taken = std::mem::take(fields);
                rest.extend(taken.into_iter().map(|(_, v)| v));
            }
            Value::Entity { fields, .. } => {
                if Rc::strong_count(fields) == 1 {
                    if let Ok(mut own) = fields.try_borrow_mut() {
                        let taken = std::mem::take(&mut *own);
                        rest.extend(taken.into_iter().map(|(_, v)| v));
                    }
                }
            }
            Value::List(items, _) => {
                if Rc::strong_count(items) == 1 {
                    if let Ok(mut own) = items.try_borrow_mut() {
                        rest.append(&mut own);
                    }
                }
            }
            Value::Map(pairs, _, _) => {
                if Rc::strong_count(pairs) == 1 {
                    if let Ok(mut own) = pairs.try_borrow_mut() {
                        for (k, v) in std::mem::take(&mut *own) {
                            rest.push(k);
                            rest.push(v);
                        }
                    }
                }
            }
            Value::Function { environment: Some(captured), .. } => {
                if let Some(own) = Rc::get_mut(captured) {
                    rest.extend(
                        own.iter_mut()
                            .map(|v| std::mem::replace(v, Value::Unit)),
                    );
                }
            }
            _ => {}
        }
    }
}

#[cfg(test)]
mod deep_tests {
    use super::tests::output;
    use super::*;

    #[test]
    fn a_deep_fault_payload_is_dropped_iteratively() {
        let mut value = Value::Unit;
        for _ in 0..100_000 {
            value = Value::Opt(Opt::Fault {
                fault: std::rc::Rc::from("Deep"),
                value: Box::new(value),
                cause: fortis_trap::Cause::named(0),
            });
        }
        drop(value);
    }

    #[test]
    fn a_long_chain_of_captured_functions_is_freed() {
        assert_eq!(
            output(
                "wrap(f as () as int, n as int) as (() as int) {
                     return capture(f, n) () as int { n };
                 }
                 main() {
                     f as mut () as int = () as int { 0 };
                     for _ in 0..100_000 {
                         f = wrap(f, 7);
                     }
                     fortis_print(\"{f()}\");
                     f = () as int { 1 };
                     fortis_print(\"{f()}\");
                 }"
            ),
            ["7", "1"]
        );
    }

    /// Generates a linked-entity chain of length `n` to exercise iterative
    /// traversal under the default test-thread stack.
    fn long_list(n: usize, then: &str) -> String {
        format!(
            "entity N {{ v as int; next as mut ~N; }}
             empty_chain() as ~N {{ return ~; }}
             build(n as int) as ~N {{
                 head as mut ~N = empty_chain();
                 for i in 0..n {{
                     node as mut N = N {{ v = 1, next~ }};
                     node::next = head;
                     head = node;
                 }}
                 return head;
             }}
             main() {{ a as ~N = build({n}); {then} }}"
        )
    }

    #[test]
    fn a_long_chain_is_freed() {
        let freed = long_list(50_000, "fortis_print(\"готово\");");
        assert_eq!(output(&freed), ["готово"]);
    }

    #[test]
    fn a_long_chain_is_compared_and_printed() {
        let same = long_list(
            20_000,
            "b as ~N = build(20000); fortis_print(\"{a == b}\");",
        );
        assert_eq!(output(&same), ["true"]);
        let shown = output(&long_plain(20_000));
        assert!(shown[0].starts_with(
            "N { v = 1, next = [N { v = 1, next = ["
        ));
        assert_eq!(shown[0].matches("N {").count(), 20_000);
    }

    /// Generates a nested non-optional chain of length `n` using lists to
    /// exercise iterative printing.
    fn long_plain(n: usize) -> String {
        format!(
            "entity N {{ v as int; next as mut List<N>; }}
             build(n as int) as N {{
                 node as mut N = N {{ v = 1, next = [] }};
                 for i in 0..n - 1 {{
                     node = N {{ v = 1, next = [node] }};
                 }}
                 return node;
             }}
             main() {{ a as N = build({n}); fortis_print(\"{{a}}\"); }}"
        )
    }
}

/// Returns `true` if the value type defines a method named `name`.
pub(crate) fn own_method(program: &Program, owner: &Value, name: &str) -> bool {
    let Value::Struct { type_name, .. } = owner else {
        return false;
    };
    program
        .types
        .iter()
        .find(|d| d.name == *type_name)
        .is_some_and(|d| d.methods.iter().any(|m| m.name == name))
}

/// Explicit deep value copy (`.copy()`).
///
/// Copies inline structs, variants, and `~T` payloads. Lists and maps
/// inside copied values are rejected by type checking (`E5016`); entity
/// handles are left intact.
pub(crate) fn copy_whole(value: &Value) -> Value {
    match value {
        Value::Struct { type_name, fields } => Value::Struct {
            type_name: type_name.clone(),
            fields: fields
                .iter()
                .map(|(n, v)| (n.clone(), copy_whole(v)))
                .collect(),
        },
        Value::Variant {
            enum_name,
            variant,
            fields,
        } => Value::Variant {
            enum_name: enum_name.clone(),
            variant: variant.clone(),
            fields: fields
                .iter()
                .map(|(n, v)| (n.clone(), copy_whole(v)))
                .collect(),
        },
        Value::Opt(Opt::Some(inner)) => {
            Value::Opt(Opt::Some(Box::new(copy_whole(inner))))
        }
        Value::Opt(Opt::Fault {
            fault,
            value: inner,
            cause,
        }) => Value::Opt(Opt::Fault {
            fault: Rc::clone(fault),
            value: Box::new(copy_whole(inner)),
            cause: *cause,
        }),
        Value::List(items, item_type) => Value::List(
            Rc::new(RefCell::new(items.borrow().clone())),
            item_type.clone(),
        ),
        Value::Map(pairs, types, sorted) => Value::Map(
            Rc::new(RefCell::new(pairs.borrow().clone())),
            types.clone(),
            *sorted,
        ),
        other => other.clone(),
    }
}

/// Constructs a type instance.
///
/// Types without `make` initialize directly from field defaults. Types
/// with `make` run the constructor body and return the constructed value
#[cfg(test)]
mod method_tests {
    use super::Fault;
    use super::arena_tests::fault_of;
    use super::tests::output;

    #[test]
    fn a_constructor_fills_the_fields() {
        assert_eq!(
            output(
                "entity Box { value as int;
                                 make(value as int) as State {
                                 State { value = value } }
                                 state.shown() as int {
                                 return state::value; } }
                    main() { b as Box = Box(7);
                    fortis_print(\"{b.shown()}\"); }"
            ),
            vec!["7"]
        );
    }

    #[test]
    fn a_default_is_computed_at_every_build() {
        assert_eq!(
            output(
                "entity Counter { n as mut int = 0;
                                     make() as State { State { } }
                                     mut state.bump() { state::n =
                                     state::n + 1; }
                                     state.shown() as int {
                                     return state::n; } }
                    main() { a as mut Counter = Counter();
                             b as Counter = Counter();
                             a.bump();
                             fortis_print(\"{a.shown()} {b.shown()}\"); }"
            ),
            vec!["1 0"]
        );
    }

    #[test]
    fn a_method_of_a_value_sees_a_copy() {
        assert_eq!(
            output(
                "struct Money { amount as int;
                                   state.doubled() as int {
                                   return state::amount * 2; } }
                    main() { m as Money = Money { amount = 21 };
                             fortis_print(\"{m.doubled()} {m::amount}\"); }"
            ),
            vec!["42 21"]
        );
    }

    #[test]
    fn a_method_through_a_mut_ref_changes_the_original() {
        assert_eq!(
            output(
                "entity Box { value as mut int;
                                 make(value as int) as State {
                                 State { value = value } }
                                 mut state.bump() { state::value =
                                 state::value + 1; } }
                    main() { a as mut Box = Box(1);
                             edit as MutRef<Box> = a.mut_ref();
                             edit.bump();
                             fortis_print(\"{a::value}\"); }"
            ),
            vec!["2"]
        );
    }

    #[test]
    fn a_constructor_fills_the_object_itself() {
        assert_eq!(
            output(
                "struct S {
                     n as mut i8;

                     make() as State {
                         State { n = 7 }
                     }
                 }

                 main() {
                     s as S = S();
                     fortis_print(\"{s::n}\");
                 }"
            ),
            vec!["7"]
        );
    }

    #[test]
    fn a_field_keeps_the_width_its_declaration_gave() {
        assert_eq!(
            fault_of(
                "struct S {
                     n as mut i8;

                     make() as State {
                         State { n = 127 }
                     }
                 }

                 main() {
                     s as S = S();
                     s::n + 1~;
                 }"
            ),
            Fault::ArithmeticOverflow
        );
    }

    #[test]
    fn a_variant_payload_keeps_its_declared_width() {
        assert_eq!(
            fault_of(
                "enum E { n(x as i8) }

                 main() {
                     e as E = E::n { x = 127 };
                     got as i8 = match e {
                         E::n(x) => x + 1,
                     };
                     got~;
                 }"
            ),
            Fault::ArithmeticOverflow
        );
    }

    #[test]
    fn through_an_empty_value() {
        assert_eq!(
            output(
                "struct P {
                     x as int;
                     state.add(n as int) as int { return state::x + n; }
                 }
                 loud() as int { fortis_print(\"считал\"); return 1; }
                 main() {
                     p_from as List<P> = []; p as ~P = p_from.first();
                     q as ~P = P { x = 4 };
                     rp as Ref<~P> = p.ref();
                     rq as Ref<~P> = q.ref();
                     px as int = rp.then { |v| v::x }.or(0);
                     pc as int = rp.then { |v| v.add(loud()) }.or(0);
                     qx as int = rq.then { |v| v::x }.or(0);
                     qc as int = rq.then { |v| v.add(loud()) }.or(0);
                     fortis_print(\"{px} {pc} {qx} {qc}\");
                 }"
            ),
            vec!["считал", "0 0 4 5"]
        );
    }
}

#[cfg(test)]
mod variant_tests {
    use super::tests::output;

    const ANSWER: &str = "enum Answer { yes, no, later(days as int) }
                          ";

    #[test]
    fn data_travel_with_the_variant() {
        assert_eq!(
            output(&format!(
                "{ANSWER}main() {{
                a as Answer = Answer::later {{ days = 3 }};
                s as string = match a {{
                    Answer::yes => \"да\",
                    Answer::no => \"нет\",
                    Answer::later(days) => \"через {{days}}\",
                }};
                fortis_print(\"{{s}}\"); }}"
            )),
            vec!["через 3"]
        );
    }

    #[test]
    fn printing_looks_like_writing() {
        assert_eq!(
            output(&format!(
                "{ANSWER}main() {{
                fortis_print(\"{{Answer::yes}}\");
                a as Answer = Answer::later {{ days = 3 }};
                fortis_print(\"{{a}}\"); }}"
            )),
            vec!["Answer::yes", "Answer::later { days = 3 }"]
        );
    }
}

/// Built-in list methods.
///
/// Implemented directly in the interpreter. `.copy()` performs a shallow
/// copy (new list, same elements) to avoid hidden recursive copying cost.
pub(crate) fn list_method_with_sites(
    program: &Program,
    owner: &Value,
    name: &str,
    mut args: Vec<Value>,
    at: Span,
    sites: Option<&fortis_check::SiteTable>,
) -> Outcome<Value> {
    let Value::List(items, item_type) = owner else {
        unreachable!("checker saw a list");
    };
    Ok(match name {
        "len" => Value::Int(
            items.borrow().len() as i128,
            IntWidth::signed(64),
        ),
        "is_empty" => Value::Bool(items.borrow().is_empty()),
        "pop" => match items.borrow_mut().pop() {
            Some(value) => {
                Value::Opt(Opt::Some(Box::new(value)))
            }
            None => match sites {
                Some(table) => {
                    absent_at_sites(Reason::IndexOutOfBounds, at, table)
                }
                None => absent(Reason::IndexOutOfBounds),
            },
        },
        "push" => {
            let value = args.remove(0);
            let value = match item_type {
                Some(ty) => retag_spelling(value, ty, program),
                None => value,
            };
            items.borrow_mut().push(value);
            Value::Unit
        }
        "copy" => Value::List(
            Rc::new(RefCell::new(items.borrow().clone())),
            item_type.clone(),
        ),
        "first" | "last" | "at" => {
            let taken = items.borrow();
            let index = match name {
                "first" => 0,
                "last" => taken.len() as i128 - 1,
                _ => {
                    let Value::Int(at, _) = args[0] else {
                        unreachable!("place is an integer");
                    };
                    at
                }
            };
            match slot_of(index, taken.len()) {
                Some(i) => {
                    Value::Opt(Opt::Some(Box::new(taken[i].clone())))
                }
                None => match sites {
                    Some(table) => {
                        absent_at_sites(Reason::IndexOutOfBounds, at, table)
                    }
                    None => absent(Reason::IndexOutOfBounds),
                },
            }
        }
        "all" | "found" => {
            let inner = item_type.as_deref().and_then(|t| {
                fortis_tree::parse_canonical(t)?
                    .optional_inner()
                    .map(ToString::to_string)
            });
            let mut kept = Vec::new();
            for item in items.borrow().iter() {
                match item {
                    Value::Opt(Opt::Some(v)) => {
                        kept.push((**v).clone())
                    }
                    Value::Opt(Opt::Empty(cause)) if name == "all" => {
                        return Ok(Value::Opt(Opt::Empty(*cause)));
                    }
                    _ => {}
                }
            }
            let list = Value::List(Rc::new(RefCell::new(kept)), inner);
            if name == "all" {
                Value::Opt(Opt::Some(Box::new(list)))
            } else {
                list
            }
        }
        other => unreachable!("checker missed method `{other}`"),
    })
}
#[cfg(test)]
mod list_tests {
    use super::tests::{build, output};
    use super::*;

    #[test]
    fn a_list_prints_as_it_is_written() {
        assert_eq!(
            output(
                "main() { a as List<int> = [1, 2, 3];
                    fortis_print(\"{a}\"); }"
            ),
            vec!["[1, 2, 3]"]
        );
    }

    #[test]
    fn pop_shortens_the_list_and_returns_the_last() {
        assert_eq!(
            output(
                "main() { a as mut List<int> = [1, 2, 3];
                     fortis_print(\"{a.pop().or(0)}\");
                     fortis_print(\"{a.pop().or(0)}\");
                     fortis_print(\"{a.pop().or(0)}\");
                     fortis_print(\"{a.pop().or(-1)}\");
                     fortis_print(\"{a.len()}\"); }"
            ),
            vec!["3", "2", "1", "-1", "0"]
        );
    }

    #[test]
    fn assignment_does_not_copy_the_list() {
        assert_eq!(
            output(
                "main() { a as mut List<int> = [1];
                             b as mut List<int> = a;
                             b.push(2);
                             fortis_print(\"{b}\"); }"
            ),
            vec!["[1, 2]"]
        );
    }

    #[test]
    fn a_walk_asks_for_the_copy_by_word() {
        assert_eq!(
            output(
                "main() { a as mut List<int> = [1, 2];
                             for n in a.copy() { a.push(n); }
                             fortis_print(\"{a}\"); }"
            ),
            vec!["[1, 2, 1, 2]"]
        );
    }

    #[test]
    fn a_growing_list_names_its_fault() {
        let program = build(
            "grow(xs as MutRef<List<int>>) as bool {
                 xs.push(3);
                 return true;
             }
             main() { a as mut List<int> = [1, 2];
                      v as MutRef<List<int>> = a.mut_ref();
                      fortis_print(\"{v.count[x](grow(v) && x > 0)}\"); }",
        );
        let mut lines: Vec<String> = Vec::new();
        assert_eq!(
            run(&program, &mut lines).expect_err("ожидалась авария"),
            Escape::Fault(Fault::CollectionModifiedDuringIteration)
        );
    }

    #[test]
    fn a_walk_sees_a_write_to_the_element() {
        assert_eq!(
            output(
                "main() { a as mut List<int> = [1, 2];
                             for n in a {
                                 fortis_print(\"{n}\");
                                 if n == 1 { a[1] = 9; } } }"
            ),
            vec!["1", "9"]
        );
    }

    #[test]
    fn a_copy_is_a_second_list() {
        assert_eq!(
            output(
                "main() { a as mut List<int> = [1];
                             b as mut List<int> = a.copy();
                             b.push(2);
                             fortis_print(\"{a} {b}\"); }"
            ),
            vec!["[1] [1, 2]"]
        );
    }

    #[test]
    fn a_nested_copy_is_written_by_a_walk() {
        assert_eq!(
            output(
                "main() { outer as List<List<int>> = [[1], [2]];
                             twin as mut List<List<int>> = [];
                             for i in 0..outer.len() {
                                 twin.push(outer[i].copy());
                             }
                             twin[0].push(5);
                             fortis_print(\"{outer} {twin}\"); }"
            ),
            vec!["[[1], [2]] [[1, 5], [2]]"]
        );
    }

    #[test]
    fn a_list_grows_by_one() {
        assert_eq!(
            output(
                "main() { a as mut List<int> = [];
                             a.push(7);
                             fortis_print(\"{a.len()} {a.is_empty()}\"); }"
            ),
            vec!["1 false"]
        );
    }
}

/// Bounds-checked list element lookup by index, avoiding Rust panics if
/// a reference path outlives the list length.
pub(crate) fn at_list(items: &Rc<RefCell<Vec<Value>>>, at: i128)
    -> Outcome<Value>
{
    let xs = items.borrow();
    let Some(i) = slot_of(at, xs.len()) else {
        return Err(Fault::IndexOutOfBounds.into());
    };
    Ok(xs[i].clone())
}

/// Reads through a `Pinned` cell or `Ref` handle to obtain the stored value.
pub(crate) fn behind_with_cells(
    v: &Value,
    cells: Option<&CellTable<CellState, Letter>>,
) -> Outcome<Value> {
    match v {
        Value::Pinned(at) => Ok(at.borrow().clone()),
        Value::Ref(at, path) => read_at_with_cells(&at.borrow(), path, cells),
        other => Ok(other.clone()),
    }
}

/// Dereferences a raw pointer (`*p`). Pointers are not auto-dereferenced
pub(crate) fn pointed_with_cells(
    v: &Value,
    cells: Option<&CellTable<CellState, Letter>>,
) -> Outcome<Value> {
    match v {
        Value::Ptr { at, path, .. } => read_at_with_cells(&at.borrow(), path, cells),
        other => Ok(other.clone()),
    }
}

pub(crate) fn read_at_with_cells(
    owner: &Value,
    path: &[Place],
    cells: Option<&CellTable<CellState, Letter>>,
) -> Outcome<Value> {
    let mut here = owner.clone();
    for step in path {
        here = match (step, &here) {
            (Place::Field(name), _) => field_of_with_cells(&here, name, cells),
            (Place::Index(Value::Int(i, _)), Value::List(xs, _)) => {
                at_list(xs, *i)?
            }
            (Place::Inside, Value::Opt(Opt::Some(v))) => (**v).clone(),
            (
                Place::Fault,
                Value::Opt(Opt::Fault {
                    value: v, ..
                }),
            ) => (**v).clone(),
            (Place::Payload(name), Value::Variant { fields, .. }) => {
                fields
                    .iter()
                    .find(|(n, _)| n == name)
                    .map(|(_, v)| v.clone())
                    .expect("checker found this field")
            }
            (Place::Index(key), Value::Map(pairs, _, sorted)) => {
                let at = match slot(&pairs.borrow(), key, *sorted)? {
                    Ok(i) => i,
                    Err(_) => return Err(Fault::KeyNotFound.into()),
                };
                pairs.borrow()[at].1.clone()
            }
            _ => unreachable!("checker walked this path"),
        };
    }
    Ok(here)
}

pub(crate) fn reach_with_cells(
    owner: &Value,
    path: &[Place],
    cells: Option<&CellTable<CellState, Letter>>,
) -> Outcome<()> {
    let mut here = owner.clone();
    for step in path {
        if let (Place::Index(Value::Int(i, _)), Value::List(xs, _)) =
            (step, &here)
        {
            let len = xs.borrow().len();
            if slot_of(*i, len).is_none() {
                return Err(Fault::IndexOutOfBounds
                    .with_detail(Detail::Pair(*i, len as i128))
                    .into());
            }
        }
        if let (Place::Index(key), Value::Map(pairs, _, sorted)) =
            (step, &here)
        {
            if matches!(slot(&pairs.borrow(), key, *sorted)?, Err(_)) {
                return Err(Fault::KeyNotFound.into());
            }
        }
        here = read_at_with_cells(&here, std::slice::from_ref(step), cells)?;
    }
    Ok(())
}

/// Writes `value` through a pinned cell or reference path using brief
/// clone-and-replace borrows as in `descend`. An empty path overwrites the root.
pub(crate) fn write_at_with_cells(
    program: &Program,
    at: &Rc<RefCell<Value>>,
    path: &[Place],
    value: Value,
    inserts: bool,
    cells: Option<&mut CellTable<CellState, Letter>>,
) -> Outcome<()> {
    if path.is_empty() {
        let fixed = keep_type(program, &at.borrow(), value);
        *at.borrow_mut() = fixed;
        return Ok(());
    }
    let mut inner = at.borrow().clone();
    descend_with_cells(program, &mut inner, path, value, inserts, cells)?;
    *at.borrow_mut() = inner;
    Ok(())
}
#[cfg(test)]
mod ref_tests {
    use super::tests::output;

    const P: &str = "struct P { x as mut int; }
        bump(w as MutRef<P>) { w::x = w::x + 1; }
        ";

    fn run(body: &str) -> Vec<String> {
        output(&[P, body].concat())
    }

    #[test]
    fn a_mut_ref_changes_the_place_of_the_caller() {
        assert_eq!(
            run("main() {
                     p as mut P = P { x = 1 };
                     edit as MutRef<P> = p.mut_ref();
                     bump(edit);
                     fortis_print(\"{p::x}\");
                 }"),
            vec!["2"]
        );
    }

    #[test]
    fn a_reference_to_an_element_changes_the_element() {
        assert_eq!(
            run("main() {
                     ps as mut List<P> = [P { x = 1 }, P { x = 5 }];
                     second as MutRef<P> = ps[1].mut_ref();
                     bump(second);
                     fortis_print(\"{ps[0]::x} {ps[1]::x}\");
                 }"),
            vec!["1 6"]
        );
    }

    #[test]
    fn a_walk_through_a_mut_ref_changes_every_element() {
        assert_eq!(
            run("main() {
                     ps as mut List<P> = [P { x = 1 }, P { x = 5 }];
                     all as MutRef<List<P>> = ps.mut_ref();
                     for p in all {
                         bump(p);
                     }
                     all.push(P { x = 9 });
                     fortis_print(\"{ps}\");
                 }"),
            vec!["[P { x = 2 }, P { x = 6 }, P { x = 9 }]"]
        );
    }

    #[test]
    fn a_walk_through_a_map_reference_gives_keys_in_order() {
        assert_eq!(
            run("main() {
                     m as mut Map<string, int> = Map();
                     m.put(\"b\", 2);
                     m.put(\"a\", 1);
                     view as Ref<Map<string, int>> = m.ref();
                     for key in view {
                         fortis_print(\"{key} {view.get(key).or(0)}\");
                     }
                     s as string = \"a\";
                     r as Ref<string> = s.ref();
                     fortis_print(\"{m.get(r).or(0)}\");
                 }"),
            vec!["b 2", "a 1", "1"]
        );
    }

    #[test]
    fn a_whole_write_through_a_mut_ref_replaces_the_value() {
        assert_eq!(
            run("main() {
                     p as mut P = P { x = 1 };
                     edit as MutRef<P> = p.mut_ref();
                     edit = P { x = 7 };
                     fortis_print(\"{p::x}\");
                 }"),
            vec!["7"]
        );
    }

    #[test]
    fn a_step_through_a_mut_ref_changes_what_is_inside() {
        assert_eq!(
            run("main() {
                     found as mut ~P = P { x = 1 };
                     edit as MutRef<~P> = found.mut_ref();
                     edit.then { |p|
                         bump(p);
                     }~;
                     z as P = P { x = 0 };
                     fortis_print(\"{found.or(z)::x}\");
                 }"),
            vec!["2"]
        );
    }

    #[test]
    fn a_match_through_a_mut_ref_changes_the_data() {
        assert_eq!(
            run("enum Held { one(p as P), nothing, }
                 seven(w as MutRef<P>) as int {
                     w::x = 7;
                     return w::x;
                 }
                 main() {
                     h as mut Held = Held::one { p = P { x = 1 } };
                     edit as MutRef<Held> = h.mut_ref();
                     n as int = match edit {
                         Held::one(p) => seven(p),
                         Held::nothing => 0,
                     };
                     fortis_print(\"{n} {h}\");
                 }"),
            vec!["7 Held::one { p = P { x = 7 } }"]
        );
    }
}

#[cfg(test)]
mod index_tests {
    #[test]
    fn a_place_is_counted_before_a_value() {
        assert_eq!(
            output(
                "at() as int { fortis_print(\"место\"); return 0; }
                 what() as int { fortis_print(\"значение\"); return 7; }
                 main() {
                     items as mut List<int> = [1];
                     items[at()] = what();
                     fortis_print(\"{items[0]}\");
                 }"
            ),
            vec!["место", "значение", "7"]
        );
    }

    use super::tests::{build, output};
    use super::*;

    fn fault(src: &str) -> Fault {
        let program = build(src);
        let mut out: Vec<String> = Vec::new();
        match run(&program, &mut out).expect_err("ожидалась авария")
        {
            Escape::Fault(f) => f,
            other => panic!("ожидалась авария, а получено {other:?}"),
        }
    }

    #[test]
    fn a_place_is_read_and_written() {
        assert_eq!(
            output(
                "main() { nums as mut List<int> = [10, 20, 30];
                             nums[1] = 25;
                             nums[0] = nums[0] + 5;
                             fortis_print(\"{nums}\"); }"
            ),
            vec!["[15, 25, 30]"]
        );
    }

    #[test]
    fn a_place_past_the_end_is_a_fault() {
        assert_eq!(
            fault(
                "main() { nums as List<int> = [1, 2];
                            fortis_print(\"{nums[5]}\"); }"
            ),
            Fault::IndexOutOfBounds
        );
        assert_eq!(
            fault(
                "main() { nums as mut List<int> = [1];
                            nums[9] = 0; }"
            ),
            Fault::IndexOutOfBounds
        );
    }

    #[test]
    fn a_stale_list_path_is_a_fault_not_a_panic() {
        let xs = Rc::new(RefCell::new(vec![Value::Int(
            1,
            IntWidth::signed(64),
        )]));
        let seen = read_at_with_cells(
            &Value::List(Rc::clone(&xs), None),
            &[Place::Index(Value::Int(4, IntWidth::signed(64)))],
            None,
        );
        assert!(matches!(
            seen,
            Err(Escape::Fault(f)) if f == Fault::IndexOutOfBounds
        ));
    }

    #[test]
    fn there_are_no_places_from_the_end() {
        assert_eq!(
            fault(
                "main() { nums as List<int> = [1, 2];
                            fortis_print(\"{nums[0 - 1]}\"); }"
            ),
            Fault::IndexOutOfBounds
        );
    }

    #[test]
    fn bounds_answer_yes_and_no() {
        assert_eq!(
            output(
                "main() { nums as List<int> = [1, 2];
                             if 0 <= 1 < nums.len() { fortis_print(\"да\"); }
                             if 0 <= 9 < nums.len() { fortis_print(\"нет\"); }
                             else { fortis_print(\"за краем\"); } }"
            ),
            vec!["да", "за краем"]
        );
    }

    #[test]
    fn the_strict_end_is_a_sign() {
        assert_eq!(
            fault(
                "main() { none as List<int> = [];
                   fortis_print(\"{none[0]}\"); }"
            ),
            Fault::IndexOutOfBounds
        );
    }

    #[test]
    fn a_soft_read_never_faults() {
        assert_eq!(
            output(
                "main() { none as List<int> = [];
                             fortis_print(\"{none.first().or(42)}\");
                             fortis_print(\"{none.at(3).or(-1)}\"); }"
            ),
            vec!["42", "-1"]
        );
    }

    #[test]
    fn an_integer_map_key_remains_a_key_on_write() {
        assert_eq!(
            output(
                "main() { m as mut Map<int, int> = Map();
                          m[0] = 7; m[0] = 8;
                          fortis_print(\"{m.len()} {m[0]}\"); }"
            ),
            vec!["1 8"]
        );
    }

    #[test]
    fn empty_collections_keep_their_element_width() {
        for src in [
            "main() { xs as mut List<i8> = [];
                      xs.push(127); xs[0] + 1~; }",
            "main() { xs as mut List<i8> = []; xs = [];
                      xs.push(127); xs[0] + 1~; }",
            "main() { xs as mut List<i8> = [];
                      ys as mut List<i8> = xs.copy();
                      ys.push(127); ys[0] + 1~; }",
            "main() { m as mut Map<int, i8> = Map();
                      m.put(0, 127); m[0] + 1~; }",
            "main() { m as mut Map<int, i8> = Map();
                      m[0] = 127; m[0] + 1~; }",
            "main() { m as mut Map<int, i8> = Map();
                      m = Map(); m[0] = 127;
                      m[0] + 1~; }",
        ] {
            assert_eq!(fault(src), Fault::ArithmeticOverflow);
        }
    }

    #[test]
    fn a_map_copy_is_a_second_map() {
        assert_eq!(
            output(
                "main() { m as mut Map<int, int> = Map();
                             m.put(1, 1);
                             n as mut Map<int, int> = m.copy();
                             n.put(2, 2);
                             fortis_print(\"{m} {n}\"); }"
            ),
            vec!["Map { 1 = 1 } Map { 1 = 1, 2 = 2 }"]
        );
    }

    #[test]
    fn an_empty_map_is_shown_without_inner_spaces() {
        assert_eq!(
            output(
                "main() { m as Map<int, int> = Map();
                             fortis_print(\"[{m}]\"); }"
            ),
            vec!["[Map {}]"]
        );
    }
}

/// Built-in map methods backed by linear scan over the insertion-ordered
/// pair list for deterministic behavior.
pub(crate) fn map_method(
    program: &Program,
    owner: &Value,
    name: &str,
    mut args: Vec<Value>,
    span: Span,
    sites: &fortis_check::SiteTable,
) -> Outcome<Value> {
    let Value::Map(pairs, types, sorted) = owner else {
        unreachable!("checker ensured this is a map");
    };
    Ok(match name {
        "len" => Value::Int(
            pairs.borrow().len() as i128,
            IntWidth::signed(64),
        ),
        "is_empty" => Value::Bool(pairs.borrow().is_empty()),
        "put" => {
            let value = args.remove(1);
            let key = args.remove(0);
            put_pair(program, pairs, types.as_ref(), key, value, *sorted)?;
            Value::Unit
        }
        "get" => {
            let key = behind_with_cells(&args.remove(0), None)?;
            let key = match types {
                Some((k, _)) => retag_spelling(key, k, program),
                None => key,
            };
            let taken = pairs.borrow();
            match slot(&taken, &key, *sorted)? {
                Ok(i) => {
                    Value::Opt(Opt::Some(Box::new(taken[i].1.clone())))
                }
                Err(_) => absent_at_sites(Reason::KeyNotFound, span, sites),
            }
        }
        "keys" => {
            let taken: Vec<Value> = pairs
                .borrow()
                .iter()
                .map(|(k, _)| k.clone())
                .collect();
            Value::List(
                Rc::new(RefCell::new(taken)),
                types.as_ref().map(|(k, _)| k.clone()),
            )
        }
        "copy" => Value::Map(
            Rc::new(RefCell::new(pairs.borrow().clone())),
            types.clone(),
            *sorted,
        ),
        other => unreachable!("checker missed method `{other}`"),
    })
}

/// Inserts or updates a key-value pair in place so updating an existing
/// key preserves insertion order.
pub(crate) fn put_pair(
    program: &Program,
    pairs: &Rc<RefCell<Vec<(Value, Value)>>>,
    types: Option<&(String, String)>,
    key: Value,
    value: Value,
    sorted: bool,
) -> Outcome<()> {
    let (key, value) = match types {
        Some((k, v)) => {
            (retag_spelling(key, k, program), retag_spelling(value, v, program))
        }
        None => (key, value),
    };
    let index = { slot(&pairs.borrow(), &key, sorted)? };
    let mut taken = pairs.borrow_mut();
    match index {
        Ok(i) => taken[i].1 = value,
        Err(i) if sorted => taken.insert(i, (key, value)),
        Err(_) => taken.push((key, value)),
    }
    Ok(())
}

#[cfg(test)]
mod generic_tests {
    use super::tests::output;

    #[test]
    fn one_body_runs_for_every_type() {
        assert_eq!(
            output(
                "identity<T>(value as T) as T { return value; }
                    main() { a as int = identity(1);
                             b as string = identity(\"раз\");
                             fortis_print(\"{a} {b}\"); }"
            ),
            vec!["1 раз"]
        );
    }

    #[test]
    fn a_generic_builds_a_list_of_anything() {
        assert_eq!(
            output(
                "pair<T>(a as T, b as T) as List<T> {
                        result as mut List<T> = [];
                        result.push(a);
                        result.push(b);
                        return result; }
                    main() {
                        nums as List<int> = pair(1, 2);
                        words as List<string> =
                            pair(\"a\", \"b\");
                        fortis_print(\"{nums} {words}\"); }"
            ),
            vec![r#"[1, 2] ["a", "b"]"#]
        );
    }
}

/// Validates that an arena view index fits in `usize` and is within `len`,
/// avoiding silent truncation on `at as usize`.
pub(crate) fn fits(at: i128, len: usize) -> Option<usize> {
    let i = usize::try_from(at).ok()?;
    if i >= len {
        return None;
    }
    Some(i)
}

/// Built-in arena and view (`Span`/`MutSpan`) methods. Exhaustion faults
/// report the arena label span.
pub(crate) fn arena_method_with_layout(
    program: &Program,
    owner: Value,
    name: &str,
    args: Vec<Value>,
    element: Option<Ty>,
    layout: Option<&fortis_check::Layout>,
    span: Span,
    sites: &fortis_check::SiteTable,
) -> Outcome<Value> {
    let label = match &owner {
        Value::Arena(store) | Value::Span { store, .. } => {
            store.borrow().label
        }
        _ => unreachable!("checker found an arena method"),
    };
    let got = arena_call(program, owner, name, args, element, layout, span, sites);
    got.map_err(|e| match e {
        Escape::Fault(f) if f == Fault::ArenaExhausted => {
            Escape::Fault(f.with_detail(Detail::Arena(label)))
        }
        other => other,
    })
}
fn arena_call(
    program: &Program,
    owner: Value,
    name: &str,
    args: Vec<Value>,
    element: Option<Ty>,
    layout: Option<&fortis_check::Layout>,
    span: Span,
    sites: &fortis_check::SiteTable,
) -> Outcome<Value> {
    let cost_of = |ty: &Ty, value: &Value| {
        let layout = layout.expect("MIR-VM passes layout explicitly");
        arena_sizes::cost_with_layout(layout, ty, value)
    };
    let read = std::iter::once(&owner).chain(args.iter());
    for v in read {
        let alive = match v {
            Value::Arena(store) | Value::Span { store, .. } => {
                store.borrow().alive
            }
            _ => true,
        };
        if !alive {
            return Err(Fault::EscapedArena.into());
        }
    }
    match (&owner, name) {
        (Value::Arena(store), "alloc") => {
            let value = args.into_iter().next().expect("checker");
            let ty = element.ok_or(Fault::ArenaSizeUnknown)?;
            let value = retag_spelling(value, &ty.name(), program);
            let cost = cost_of(&ty, &value)?;
            let mut s = store.borrow_mut();
            if s.left < cost {
                return Err(Fault::ArenaExhausted.into());
            }
            let from = s.slots.len();
            if s.slots.try_reserve(1).is_err()
                || s.costs.try_reserve(1).is_err()
                || s.types.try_reserve(1).is_err()
            {
                fortis_trap::halt("out of memory");
            }
            s.left -= cost;
            s.slots.push(value);
            s.costs.push(cost);
            s.types.push(ty);
            drop(s);
            Ok(Value::Span {
                store: Rc::clone(store),
                from,
                len: 1,
                writable: false,
            })
        }
        (Value::Arena(store), "alloc_zeroed") => {
            let Value::Int(count, _) = args[0] else {
                unreachable!("checked integer count")
            };
            let count = usize::try_from(count)
                .map_err(|_| Fault::ArenaExhausted)?;
            let ty = element.ok_or(Fault::ArenaSizeUnknown)?;
            let zero = arena_sizes::zero(&ty)?;
            let unit = cost_of(&ty, &zero)?;
            let cost = (count as i128)
                .checked_mul(unit)
                .ok_or(Fault::ArenaExhausted)?;
            let mut s = store.borrow_mut();
            if s.left < cost {
                return Err(Fault::ArenaExhausted.into());
            }
            let from = s.slots.len();
            if from.checked_add(count).is_none()
                || s.slots.try_reserve(count).is_err()
                || s.costs.try_reserve(count).is_err()
                || s.types.try_reserve(count).is_err()
            {
                fortis_trap::halt("out of memory");
            }
            s.left -= cost;
            s.slots.extend(std::iter::repeat_n(zero, count));
            s.costs.extend(std::iter::repeat_n(unit, count));
            s.types.extend(std::iter::repeat_n(ty, count));
            drop(s);
            Ok(Value::Span {
                store: Rc::clone(store),
                from,
                len: count,
                writable: true,
            })
        }
        (Value::Arena(_), "copy_out") => {
            let Some(Value::Span {
                store, from, len, ..
            }) = args.first()
            else {
                unreachable!("checker asked for a view")
            };
            let (from, len) = (*from, *len);
            let s = store.borrow();
            let end =
                from.checked_add(len).ok_or(Fault::EscapedArena)?;
            if end > s.slots.len() {
                return Err(Fault::EscapedArena.into());
            }
            let items: Vec<Value> = s.slots[from..end].to_vec();
            drop(s);
            Ok(Value::List(Rc::new(RefCell::new(items)), None))
        }
        (
            Value::Span {
                store, from, len, ..
            },
            "get",
        ) => {
            let Value::Int(at, _) = args[0] else {
                unreachable!("checker asked for an integer")
            };
            let Some(i) = fits(at, *len) else {
                return Ok(absent_at_sites(Reason::IndexOutOfBounds, span, sites));
            };
            let s = store.borrow();
            let got = s.slots[from + i].clone();
            Ok(Value::Opt(Opt::Some(Box::new(got))))
        }
        (
            Value::Span {
                store, from, len, ..
            },
            "set",
        ) => {
            let Value::Int(at, _) = args[0] else {
                unreachable!("checker asked for an integer")
            };
            let Some(i) = fits(at, *len) else {
                return Ok(absent_at_sites(Reason::IndexOutOfBounds, span, sites));
            };
            let value = args.into_iter().nth(1).expect("checker");
            let (ty, old_cost) = {
                let s = store.borrow();
                (s.types[from + i].clone(), s.costs[from + i])
            };
            let value = retag_spelling(value, &ty.name(), program);
            let cost = cost_of(&ty, &value)?;
            let delta = cost
                .checked_sub(old_cost)
                .ok_or(Fault::ArenaExhausted)?;
            let mut s = store.borrow_mut();
            if s.left < delta {
                return Err(Fault::ArenaExhausted.into());
            }
            s.left = s
                .left
                .checked_sub(delta)
                .ok_or(Fault::ArenaExhausted)?;
            s.costs[from + i] = cost;
            s.slots[from + i] = value;
            Ok(Value::Opt(Opt::Some(Box::new(Value::Unit))))
        }
        _ => unreachable!("checker found this method"),
    }
}

#[cfg(test)]
mod arena_tests {
    use super::tests::build;
    use super::*;

    pub(super) fn out_of(src: &str) -> Vec<String> {
        let program = build(src);
        let mut lines: Vec<String> = Vec::new();
        run(&program, &mut lines).expect("прогон без аварии");
        lines
    }

    pub(super) fn fault_of(src: &str) -> Fault {
        let program = build(src);
        let mut lines: Vec<String> = Vec::new();
        match run(&program, &mut lines).expect_err("ожидалась авария")
        {
            Escape::Fault(f) => f,
            other => panic!("ожидалась авария, а вышло {other:?}"),
        }
    }

    #[test]
    fn a_slot_keeps_what_was_put_in_it() {
        assert_eq!(
            out_of(
                "main() {
                        arena(Resource::bytes(64), \"т\") { |a|
                            s as Span<int> = a.alloc(42);
                            v as ~int = s.get(0);
                            v.then { |x| fortis_print(\"{x}\"); }~;
                        };
                    }"
            ),
            vec!["42"]
        );
    }

    #[test]
    fn zeroed_slots_start_at_zero_and_take_writing() {
        assert_eq!(
            out_of(
                "main() {
                        arena(Resource::bytes(64), \"т\") { |a|
                            b as MutSpan<int> = a.alloc_zeroed(3);
                            b.set(1, 7)~;
                            v0 as ~int = b.get(0);
                            v1 as ~int = b.get(1);
                            v0.then { |x|
                                v1.then { |y|
                                    fortis_print(\"{x} {y} {b::len}\");
                                }~;
                            }~;
                        };
                    }"
            ),
            vec!["0 7 3"]
        );
    }

    #[test]
    fn reading_past_the_edge_gives_emptiness() {
        assert_eq!(
            out_of(
                "main() {
                        arena(Resource::bytes(64), \"т\") { |a|
                            b as MutSpan<int> = a.alloc_zeroed(2);
                            far as ~int = b.get(9);
                            far.then { |x| fortis_print(\"{x}\"); }~;
                            fortis_print(\"дальше\");
                        };
                    }"
            ),
            vec!["дальше"]
        );
    }

    #[test]
    fn writing_past_the_edge_is_empty() {
        assert_eq!(
            out_of(
                "main() {
                          arena(Resource::bytes(64), \"т\") { |a|
                              b as MutSpan<int> = a.alloc_zeroed(2);
                              far as int = b.set(9, 1)
                                  .then { |u| 1 }.or(0);
                              near as int = b.set(1, 1)
                                  .then { |u| 1 }.or(0);
                              fortis_print(\"{far} {near}\");
                          };
                      }"
            ),
            ["0 1"]
        );
    }

    #[test]
    fn capacity_runs_out() {
        let src = "capacity() as Resource { return Resource::bytes(4); }
                      main() {
                          arena(capacity(), \"мало\") { |a|
                              one as Span<int> = a.alloc(1);
                              two as Span<int> = a.alloc(2);
                          };
                      }";
        let fault = fault_of(src);
        assert_eq!(fault, Fault::ArenaExhausted);
        let Detail::Arena(label) = fault.detail() else {
            panic!("метки нет: {:?}", fault.detail());
        };
        let at = label.start as usize..label.end as usize;
        assert_eq!(&src[at], "\"мало\"");
    }

    #[test]
    fn a_huge_count_is_a_fault_not_an_overflow() {
        assert_eq!(
            fault_of(
                "capacity() as Resource { return Resource::bytes(8); }
                      main() {
                          arena(capacity(), \"т\") { |a|
                              b as MutSpan<int> =
                                  a.alloc_zeroed(1000000000);
                          };
                      }"
            ),
            Fault::ArenaExhausted
        );
    }
}

#[cfg(test)]
mod escape_tests {
    use super::arena_tests::{fault_of, out_of};
    use super::*;

    #[test]
    fn a_scalar_and_a_copy_come_out() {
        assert_eq!(
            out_of(
                "main() {
                        xs as List<int> =
                            arena(Resource::bytes(64), \"т\") { |a|
                                b as MutSpan<int> = a.alloc_zeroed(3);
                                b.set(0, 5)~;
                                a.copy_out(b)
                            };
                        fortis_print(\"{xs}\");
                    }"
            ),
            vec!["[5, 0, 0]"]
        );
    }

    #[test]
    fn a_view_that_outlived_its_arena_is_a_fault() {
        assert_eq!(
            fault_of(
                "entity Box { view as mut Span<int>; }
                      keep(b as MutRef<Box>, s as Span<int>) {
                          b::view = s;
                      }
                      fill(b as MutRef<Box>) {
                          arena(Resource::bytes(64), \"в\") { |a|
                              keep(b, a.alloc(7));
                          };
                      }
                      main() {
                          arena(Resource::bytes(64), \"н\") { |a|
                              seed as Span<int> = a.alloc(1);
                              b as mut Box = Box { view = seed };
                              edit as MutRef<Box> = b.mut_ref();
                              fill(edit);
                              b::view.get(0)~;
                          };
                      }"
            ),
            Fault::EscapedArena
        );
    }

    #[test]
    fn the_arena_dies_on_a_failing_path_too() {
        assert_eq!(
            fault_of(
                "capacity() as Resource { return Resource::bytes(4); }
                      main() {
                          arena(capacity(), \"мало\") { |a|
                              one as Span<int> = a.alloc(1);
                              two as Span<int> = a.alloc(2);
                          };
                      }"
            ),
            Fault::ArenaExhausted
        );
    }
}
#[cfg(test)]
mod message_tests {
    use super::tests::output;

    #[test]
    fn messages_from_one_sender_keep_their_order() {
        assert_eq!(
            output(
                "cell Log {
                     text as mut string = \"\";
                     make() as State { State { text = \"\" } }
                     mut state.add(s as string) {
                         state::text = \"{state::text}{s}\"; }
                     state.shown() as string {
                         return state::text.copy(); } }
                 main() {
                     l as Cell<Log> = create Log();
                     l.post().add(\"а\");
                     l.post().add(\"б\");
                     l.post().add(\"в\");
                     fortis_print(\"{l.ask().shown()}\");
                 }"
            ),
            vec!["абв"]
        );
    }

    #[test]
    fn a_handler_writes_only_its_own_state() {
        assert_eq!(
            output(
                "cell Counter {
                     count as mut int = 0;
                     make(start as int) as State { State { count =
                     start } }
                     mut state.bump() {
                         state::count = state::count + 1; }
                     state.current() as int { return state::count; } }
                 main() {
                     a as Cell<Counter> = create Counter(0);
                     b as Cell<Counter> = create Counter(100);
                     a.post().bump();
                     n as int = b.ask().current();
                     fortis_print(\"{a.ask().current()} {n}\");
                 }"
            ),
            vec!["1 100"]
        );
    }
}

/// Cell busy state. The message queue itself lives in the slot table;
/// this flag prevents re-entering a cell while it is handling a message.
impl PartialEq for Mailbox {
    fn eq(&self, _other: &Mailbox) -> bool {
        true
    }
}

#[derive(Debug, Default)]
pub struct Mailbox {
    /// Whether the cell is currently executing a message handler.
    pub(crate) busy: bool,
}

/// Queued message containing the handler name and pre-evaluated arguments
/// (evaluated in the sender context to preserve cell isolation).
#[derive(Debug)]
pub(crate) struct Letter {
    pub(crate) handler: String,
    pub(crate) args: Vec<Value>,
}

/// Maps a `CellError` to the corresponding runtime `Fault`.
pub(crate) fn fault_of(e: CellError) -> Fault {
    match e {
        CellError::Stopped => Fault::CellStopped,
        CellError::Busy | CellError::Pending => Fault::CellBusy,
    }
}
#[cfg(test)]
mod deliver_tests {
    use super::tests::{build, output};
    use super::*;

    const TALKER: &str = "cell Talker {
        n as mut int = 0;
        make() as State { State { n = 0 } }
        mut state.later() {
            state::n = state::n + 1;
            fortis_print(\"отложенное {state::n}\"); }
        mut state.now(me as Addr<Talker>) {
            fortis_print(\"начал\");
            me.post().later();
            fortis_print(\"кончил\"); } }
    ";

    #[test]
    fn a_message_sent_from_inside_waits_its_turn() {
        assert_eq!(
            output(&format!(
                "{TALKER}main() {{
                     t as Cell<Talker> = create Talker();
                     t.post().now(&t);
                     fortis_print(\"main дальше\");
                 }}"
            )),
            vec!["начал", "кончил", "отложенное 1", "main дальше"]
        );
    }

    #[test]
    fn an_ask_into_a_busy_cell_is_a_named_fault() {
        let program = build(
            "cell B {
                 idle as int = 0;
                 make() as State { State { } }
                 state.hit(a as Addr<A>) as int { return a.ask().value(); } }
             cell A {
                 other as Addr<B>;
                 n as int = 1;
                 make(b as Addr<B>) as State { State { other = b } }
                 state.value() as int { return state::n; }
                 state.go(me as Addr<A>) as int {
                     return state::other.ask().hit(me); } }
             main() {
                 b as Cell<B> = create B();
                 a as Cell<A> = create A(&b);
                 n as int = a.ask().go(&a);
                 fortis_print(\"{n}\");
             }",
        );
        let mut out: Vec<String> = Vec::new();
        let got = run(&program, &mut out);
        assert_eq!(got.unwrap_err().name(), "CellBusy");
    }

    #[test]
    fn a_stopped_cell_takes_nothing() {
        let program = build(
            "cell Log {
                 t as mut string = \"\";
                 make() as State { State { t = \"\" } }
                 mut state.add(s as string) {
                     state::t = \"{state::t}{s}\"; } }
             main() {
                 l as Cell<Log> = create Log();
                 l.post().add(\"а\");
                 l.drain();
                 l.post().add(\"б\");
             }",
        );
        let mut out: Vec<String> = Vec::new();
        let got = run(&program, &mut out);
        assert_eq!(got.unwrap_err().name(), "CellStopped");
    }

    #[test]
    fn a_drain_finishes_what_was_taken() {
        assert_eq!(
            output(&format!(
                "{TALKER}main() {{
                     t as Cell<Talker> = create Talker();
                     t.post().now(&t);
                     t.drain();
                     fortis_print(\"закрыто\");
                 }}"
            )),
            vec!["начал", "кончил", "отложенное 1", "закрыто"]
        );
    }
}
#[cfg(test)]
mod atomic_tests {
    use super::tests::output;
    use super::*;

    const BANK: &str = "cell Audit {
            lines as mut int;
            make() as State { State { lines = 0 } }
            mut state.record(n as int) {
                state::lines = state::lines + 1; }
            state.count() as int { return state::lines; }
            state.shout() { fortis_print(\"письмо\"); } }
        cell Account {
            money as mut int;
            log as mut List<int>;
            book as Addr<Audit>;
            make(start as int, a as Addr<Audit>) as State {
                State { money = start, log = [], book = a } }
            atomic mut state.take(n as int) as ~int {
                state::log.push~(n);
                emit state::book.record(n);
                if n > state::money { nothing as List<int> = []; return
                nothing.first(); }
                state::money = state::money - n;
                return state::money; }
            atomic state.burst() {
                emit state::book.shout();
                small as i8 = 127;
                small + 1~; }
            state.current() as string {
                return \"{state::money} {state::log.len()}\"; } }
    ";

    #[test]
    fn a_failed_turn_puts_everything_back() {
        assert_eq!(
            output(&format!(
                "{BANK}main() {{
                     au as Cell<Audit> = create Audit();
                     a as Cell<Account> = create Account(100, &au);
                     a.ask().take(30).or(-1)~;
                     fortis_print(\"{{a.ask().current()}}\");
                     a.ask().take(500).or(-1)~;
                     fortis_print(\"{{a.ask().current()}}\");
                 }}"
            )),
            vec!["70 1", "70 1"]
        );
    }

    #[test]
    fn a_held_letter_goes_only_on_commit() {
        assert_eq!(
            output(&format!(
                "{BANK}main() {{
                     au as Cell<Audit> = create Audit();
                     a as Cell<Account> = create Account(100, &au);
                     a.ask().take(30).or(-1)~;
                     a.ask().take(500).or(-1)~;
                     fortis_print(\"{{au.ask().count()}}\");
                 }}"
            )),
            vec!["1"]
        );
    }

    #[test]
    fn a_faulted_turn_sends_nothing() {
        let program = super::tests::build(&format!(
            "{BANK}main() {{
                 au as Cell<Audit> = create Audit();
                 a as Cell<Account> = create Account(100, &au);
                 a.post().burst();
             }}"
        ));
        let mut lines: Vec<String> = Vec::new();
        let got = run(&program, &mut lines);
        assert_eq!(
            got.expect_err("ожидалась авария"),
            Escape::Fault(Fault::ArithmeticOverflow)
        );
        assert!(lines.is_empty(), "напечатано: {lines:?}");
    }

    #[test]
    fn a_direct_atomic_call_rolls_back_in_place() {
        assert_eq!(
            output(
                "cell Box {
                     n as mut int = 0;
                     m as mut int = 0;
                     atomic mut state.inner() as ~int {
                         old as int = state::m;
                         state::m = 5;
                         ~{ state::m = old; }
                         nothing as List<int> = []; return
                         nothing.first();
                     }
                     atomic mut state.outer() as ~int {
                         state::n = 1;
                         (state.inner()).or(0)~;
                         return 2;
                     }
                     state.current() as string {
                         return \"{state::n} {state::m}\";
                     }
                 }
                 main() {
                     b as Cell<Box> = create Box();
                     b.ask().outer().or(-1)~;
                     fortis_print(\"{b.ask().current()}\");
                 }"
            ),
            vec!["1 0"]
        );
    }

    #[test]
    fn a_direct_atomic_call_outside_a_deal_is_still_a_deal() {
        assert_eq!(
            output(
                "cell Audit {
                     lines as mut int = 0;
                     mut state.record(n as int) {
                         state::lines = state::lines + n;
                     }
                     state.count() as int { return state::lines; }
                 }
                 cell Box {
                     a as Addr<Audit>;
                     m as mut int = 0;
                     make(x as Addr<Audit>) as State { State { a = x }
                     }
                     atomic mut state.inner() as ~int {
                         old as int = state::m;
                         state::m = 5;
                         ~{ state::m = old; }
                         emit state::a.record(1);
                         nothing as List<int> = []; return
                         nothing.first();
                     }
                     mut state.probe() as int {
                         (state.inner()).or(0)~;
                         return state::m;
                     }
                 }
                 main() {
                     au as Cell<Audit> = create Audit();
                     b as Cell<Box> = create Box(&au);
                     fortis_print(\"{b.ask().probe()}\");
                     fortis_print(\"{au.ask().count()}\");
                 }"
            ),
            vec!["0", "0"]
        );
    }

    #[test]
    fn a_long_chain_survives_a_failed_deal() {
        let src = "entity N { v as int; next as mut ~N; }
            empty_chain() as ~N { return ~; }
            cell Keep {
                head as mut ~N;
                make(n as int) as State {
                    head as mut ~N = empty_chain();
                    for i in 0..n {
                        node as mut N = N { v = i, next~ };
                        node::next = head;
                        head = node;
                    }
                    State { head = head }
                }
                atomic mut state.touch() as ~int {
                    nothing as List<int> = [];
                    return nothing.first();
                }
                state.alive() as int { return 1; }
            }
            main() {
                k as Cell<Keep> = create Keep(50000);
                k.ask().touch().or(0)~;
                fortis_print(\"{k.ask().alive()}\");
            }";
        assert_eq!(output(src), ["1"]);
    }

    #[test]
    fn a_failed_assert_drops_the_letters_of_its_deal() {
        let src = "cell Log {
                lines as mut int = 0;
                mut state.add() {
                    state::lines = state::lines + 1;
                    fortis_print(\"письмо дошло\");
                }
            }
            cell Worker {
                log as Addr<Log>;
                make(l as Addr<Log>) as State { State { log = l } }
                atomic mut state.work() {
                    emit state::log.add();
                    assert false;
                }
            }
            main() {
                l as Cell<Log> = create Log();
                w as Cell<Worker> = create Worker(&l);
                w.post().work();
                w.drain();
            }";
        let program = super::tests::build(src);
        let mut lines: Vec<String> = Vec::new();
        let got = run(&program, &mut lines);
        assert!(
            matches!(got, Err(Escape::Broken(_))),
            "ожидалось невыполненное assert: {got:?}"
        );
        assert!(lines.is_empty(), "напечатано: {lines:?}");
    }
}

/// Outcome of running a single `test` or `scenario` block.
pub enum Proof {
    Passed,
    /// Failed invariant or assertion: stores the condition span and optional
    /// failing step span (absent for standalone `assert`).
    Broke(Span, Option<Span>),
    /// Test aborted due to an escape (fault or early exit), returned intact
    /// so the caller can format diagnostics with source context.
    Fell(Escape),
}

/// Runs all `test` and `scenario` blocks in declaration order.
pub fn run_proofs(
    program: &Program,
    out: &mut dyn Output,
) -> Vec<(String, Proof)> {
    let checked = checked(program);
    let prepared = prepare_consts(program, &checked, CONST_BUDGET);
    let values = match prepared {
        Ok(values) => values,
        Err(why) => {
            return vec![(
                "constants".into(),
                Proof::Fell(const_eval::preparation_fault(why, out)),
            )];
        }
    };
    run_proofs_prepared(program, &checked, &values, out)
}

/// Runs tests and scenarios using constants from preparation.
pub fn run_proofs_prepared(
    program: &Program,
    checked: &CheckArtifact,
    constants: &ConstValues,
    out: &mut dyn Output,
) -> Vec<(String, Proof)> {
    vm::run_proofs_prepared(program, checked, constants, out)
}
