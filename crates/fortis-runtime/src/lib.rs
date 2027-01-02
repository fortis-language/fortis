//! Runtime: the C-ABI entry points that generated code calls rather than emits.
//!
//! There are 27 functions, and this list forms a fixed contract. Everything
//! generated code cannot perform inline it requests here by name, and each symbol
//! appears in emitted LLVM IR as a `declare`. The contract is kept small on
//! purpose so as much of the language as possible stays in the language itself.
//!
//! This crate has no knowledge of the AST, type checker, or code generator — only
//! the signatures.

mod tree;
pub mod sort;

use core::fmt::Write as _;
use std::cell::RefCell;
use std::collections::HashMap;
use std::ffi::c_void;
use std::mem::MaybeUninit;

use fortis_trap::{
    BAD_SITE_CODE, FortisSiteTable, Reason, detail, pair_detail,
    trap_line,
};

thread_local! {
    static LEDGER: RefCell<HashMap<usize, usize>> =
        RefCell::new(HashMap::new());
}

fn ledger_in(addr: usize, bytes: usize) {
    LEDGER.with(|l| {
        let mut ledger = l.borrow_mut();
        if ledger.try_reserve(1).is_err() {
            fortis_trap::halt("out of memory");
        }
        ledger.insert(addr, bytes);
    });
}

/// Removes an address from this thread's live allocation ledger.
///
/// Returns the recorded block size, or `None` if the address was not tracked.
pub fn ledger_out(addr: usize) -> Option<usize> {
    LEDGER.with(|l| l.borrow_mut().remove(&addr))
}

/// Returns how many blocks allocated on this thread have not yet been freed.
///
/// This is a Rust helper, not part of the C ABI contract called by
/// generated code.
pub fn outstanding() -> usize {
    LEDGER.with(|l| l.borrow().len())
}

unsafe extern "C" {
    fn malloc(bytes: usize) -> *mut c_void;
    fn free(block: *mut c_void);
}

/// Allocates the requested number of bytes.
///
/// Out-of-memory aborts with a named runtime halt instead of returning null.
/// Returning null would leave generated code dereferencing it, because Fortis
/// does not emit null checks on every allocation and permits no undefined
/// behavior.
#[unsafe(no_mangle)]
pub extern "C" fn fortis_alloc(bytes: u64) -> *mut c_void {
    let want = if bytes == 0 { 1 } else { bytes as usize };
    let block = unsafe { malloc(want) };
    if block.is_null() {
        fortis_trap::halt("out of memory");
    }
    ledger_in(block as usize, want);
    block
}

/// Frees a handle returned by `fortis_alloc`.
///
/// Null handles and tagged string-literal handles are ignored: literals live in
/// the program image and were never heap-allocated. Even though lowering emits
/// frees only for live heap handles, null and image handles have defined behavior
/// so the runtime avoids undefined behavior.
///
/// # Safety
///
/// `block` must be either null, a tagged image-literal handle, or a live handle
/// previously returned by `fortis_alloc` that has not yet been freed. Passing a
/// foreign, already-freed, or offset pointer is undefined behavior.
///
/// This function is marked `unsafe` because Rust callers must uphold that
/// precondition; the exported C ABI signature is unchanged.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fortis_free(block: *mut c_void) {
    if block.is_null() || in_image(block) {
        return;
    }
    let Some(bytes) = ledger_out(block as usize) else {
        fortis_trap::halt_bytes("freed twice or never allocated", 0);
    };
    unsafe {
        std::ptr::write_bytes(block.cast::<u8>(), 0xDD, bytes);
        std::hint::black_box(block);
        free(block)
    }
}

/// Reports whether a handle points into the program image.
///
/// String literals are aligned to 8 bytes with their handle shifted by 1 byte,
/// setting the least significant bit. Heap blocks are always aligned, so the tag
/// bit unambiguously identifies literals that must not be freed.
fn in_image(block: *const c_void) -> bool {
    block as usize & 1 == 1
}

/// Cell slot holding a generation counter and mailbox pointer.
///
/// A cell address packs the slot index and generation into one `u64`, matching
/// the tree-walking interpreter. Closing increments the generation so stale
/// addresses remain invalid even after the slot is reused for a new cell.
struct Slot {
    generation: u32,
    mailbox: *mut u8,
}

/// Table of cell slots.
///
/// Closed slots are recycled with an incremented generation. A slot that reaches
/// `u32::MAX` is retired permanently so an old `(slot, generation)` handle can
/// never refer to a different cell's mailbox.
#[derive(Default)]
struct SlotTable {
    slots: Vec<Slot>,
    free: Vec<u32>,
}

thread_local! {
    static CELLS: RefCell<SlotTable> =
        RefCell::new(SlotTable::default());
}

/// Claims a slot for a cell with an initialized mailbox pointer.
///
/// Returns a packed address with the slot index in the high 32 bits and the
/// generation in the low 32 bits. Generation `0` is never issued, so a zero
/// address is always invalid.
#[unsafe(no_mangle)]
pub extern "C" fn fortis_cell_open(mailbox: *mut u8) -> u64 {
    if mailbox.is_null() {
        return 0;
    }
    CELLS.with(|cells| {
        let mut cells = cells.borrow_mut();
        let (index, generation) = match cells.free.pop() {
            Some(index) => {
                let slot = &mut cells.slots[index as usize];
                slot.mailbox = mailbox;
                (index, slot.generation)
            }
            None => {
                let index = cells.slots.len() as u32;
                if cells.slots.try_reserve(1).is_err() {
                    fortis_trap::halt("out of memory");
                }
                cells.slots.push(Slot {
                    generation: 1,
                    mailbox,
                });
                (index, 1)
            }
        };
        ((index as u64) << 32) | u64::from(generation)
    })
}

/// Returns the mailbox pointer for a cell address, or null if closed or stale.
///
/// Checks bounds, generation, and liveness. Addresses may legally outlive their
/// cell, so every lookup validates them here.
#[unsafe(no_mangle)]
pub extern "C" fn fortis_cell_get(addr: u64) -> *mut u8 {
    CELLS.with(|cells| {
        let cells = cells.borrow();
        let generation = addr as u32;
        let Some(slot) = cells.slots.get((addr >> 32) as usize) else {
            return std::ptr::null_mut();
        };
        if generation == 0 || slot.generation != generation {
            return std::ptr::null_mut();
        }
        slot.mailbox
    })
}

/// Closes a cell by taking its mailbox pointer and incrementing its generation.
///
/// Returns null if the address is already closed or stale. A slot that reaches
/// `u32::MAX` is retired permanently so its previous handles cannot become valid
/// again.
#[unsafe(no_mangle)]
pub extern "C" fn fortis_cell_close(addr: u64) -> *mut u8 {
    CELLS.with(|cells| {
        let mut cells = cells.borrow_mut();
        let generation = addr as u32;
        let Some(slot) = cells.slots.get_mut((addr >> 32) as usize)
        else {
            return std::ptr::null_mut();
        };
        if generation == 0
            || slot.generation != generation
            || slot.mailbox.is_null()
        {
            return std::ptr::null_mut();
        }
        let mailbox =
            std::mem::replace(&mut slot.mailbox, std::ptr::null_mut());
        if generation < u32::MAX {
            slot.generation = generation + 1;
            if cells.free.try_reserve(1).is_err() {
                fortis_trap::halt("out of memory");
            }
            cells.free.push((addr >> 32) as u32);
        }
        mailbox
    })
}

/// Returns how many cells are currently alive.
///
/// This is a Rust helper, not part of the C ABI contract, used to verify that
/// compiled code closes every cell it opens.
pub fn live_cells() -> usize {
    CELLS.with(|cells| {
        cells
            .borrow()
            .slots
            .iter()
            .filter(|slot| !slot.mailbox.is_null())
            .count()
    })
}

/// Clears the cell table between runs so cells do not leak across executions.
pub fn reset_cells() {
    CELLS.with(|cells| *cells.borrow_mut() = SlotTable::default());
}

/// Returns the UTF-8 byte slice for a string handle.
///
/// # Safety
///
/// `text` must be a valid Fortis string handle (8-byte length followed by bytes),
/// either heap-allocated or a tagged literal in the program image.
unsafe fn text_bytes<'a>(text: *const c_void) -> &'a [u8] {
    let block = (text as usize & !1) as *const u8;
    let long = unsafe { (block as *const u64).read_unaligned() };
    unsafe {
        std::slice::from_raw_parts(block.add(8), long as usize)
    }
}

/// Writes a string to stdout without a trailing newline.
///
/// A string handle points to an 8-byte length followed by its bytes. Literal
/// handles carry a tag bit that is cleared before reading.
///
/// # Safety
///
/// `text` must be a valid Fortis string handle (8-byte length followed by bytes),
/// either heap-allocated or a tagged literal in the program image.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fortis_write_text(text: *const c_void) {
    let signs = unsafe { text_bytes(text) };
    if fortis_trap::write_stdout(signs).is_err() {
        fortis_trap::halt_bytes("print failed", signs.len());
    }
}

/// Reads `FORTIS_LOG` once before `main`; a bad value stops the program.
#[unsafe(no_mangle)]
pub extern "C" fn fortis_log_init() {
    if let Err(value) = fortis_trap::line::read_level() {
        let said = format!(
            "error: FORTIS_LOG=`{}` is not a log level: expected error, warn or info\n",
            value.to_string_lossy()
        );
        let _ = fortis_trap::write_stderr(said.as_bytes());
        std::process::exit(101);
    }
}

fn line_out(bytes: &[u8]) -> std::io::Result<()> {
    if fortis_trap::write_stderr(bytes).is_err() {
        std::process::exit(101);
    }
    Ok(())
}

/// Opens a line in the frame slot `line`; returns 1 when it is written.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fortis_line_open(
    line: *mut c_void,
    kind: i32,
    place: *const c_void,
) -> i32 {
    use fortis_trap::line::{Kind, Line};
    let kind = Kind::of(kind).unwrap_or(Kind::Write);
    let place = if place.is_null() {
        &[][..]
    } else {
        unsafe { text_bytes(place) }
    };
    let line = unsafe { &mut *(line as *mut MaybeUninit<Line>) };
    let mut out = line_out;
    match Line::open(line, kind, place, &mut out) {
        Ok(None) => 0,
        Ok(Some(_)) => 1,
        Err(_) => std::process::exit(101),
    }
}

/// Adds a text handle to the open line in the frame slot `line`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fortis_line_put(
    line: *mut c_void,
    text: *const c_void,
) {
    use fortis_trap::line::Line;
    let line = unsafe { &mut *(line as *mut Line) };
    let text = unsafe { text_bytes(text) };
    let mut out = line_out;
    if line.put(text, &mut out).is_err() {
        std::process::exit(101);
    }
}

/// Ends the line in the frame slot `line` and sends the rest.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fortis_line_close(line: *mut c_void) {
    use fortis_trap::line::Line;
    let line = unsafe { &mut *(line as *mut Line) };
    let mut out = line_out;
    if line.close(&mut out).is_err() {
        std::process::exit(101);
    }
}

/// Writes the text of an `f64` into `out`: an 8-byte length and the bytes.
///
/// Emitting the shortest round-tripping decimal representation (`7.5`, `0.1`,
/// `NaN`) requires a substantial algorithm, so compiled code delegates to Rust's
/// `Display`, matching the interpreter output exactly.
///
/// # Safety
/// `out` must be valid for writing 520 bytes; the longest text has 327.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fortis_float_text(value: f64, out: *mut c_void) {
    let mut text: StackText<512> = StackText { bytes: [0; 512], len: 0 };
    let _ = write!(&mut text, "{value}");
    let out = out.cast::<u8>();
    unsafe {
        out.cast::<u64>().write_unaligned(text.len as u64);
        std::ptr::copy_nonoverlapping(text.bytes.as_ptr(), out.add(8), text.len);
    }
}

/// Allocates a string block on the heap: an 8-byte length followed by its bytes.
fn text_block(text: &str) -> *mut c_void {
    let block = fortis_alloc(8 + text.len() as u64) as *mut u8;
    unsafe {
        (block as *mut u64).write_unaligned(text.len() as u64);
        std::ptr::copy_nonoverlapping(
            text.as_ptr(),
            block.add(8),
            text.len(),
        );
    }
    block as *mut c_void
}

struct StackText<const N: usize> {
    bytes: [u8; N],
    len: usize,
}

impl<const N: usize> core::fmt::Write for StackText<N> {
    fn write_str(&mut self, text: &str) -> core::fmt::Result {
        let Some(end) = self.len.checked_add(text.len()) else {
            return Err(core::fmt::Error);
        };
        if end > self.bytes.len() {
            return Err(core::fmt::Error);
        }
        self.bytes[self.len..end].copy_from_slice(text.as_bytes());
        self.len = end;
        Ok(())
    }
}

/// Converts decimal units and scale to the nearest float of `bits` width in
/// one rounding step.
///
/// Generated code passes the 128-bit units as two `i64` halves. Rendering the
/// exact decimal text into a stack buffer and parsing it lets the standard
/// library perform the correctly-rounded conversion without heap allocation,
/// matching the interpreter bit for bit.
#[unsafe(no_mangle)]
pub extern "C" fn fortis_decimal_to_f64(lo: u64, hi: i64, scale: u32, bits: u32) -> f64 {
    let units = (((hi as u64 as u128) << 64) | lo as u128) as i128;
    let mut text: StackText<64> = StackText { bytes: [0; 64], len: 0 };
    let _ = write!(&mut text, "{units}e-{scale}");
    let text = core::str::from_utf8(&text.bytes[..text.len]).expect("decimal text is UTF-8");
    if bits == 32 {
        f64::from(text.parse::<f32>().expect("decimal fits an f32"))
    } else {
        text.parse::<f64>().expect("decimal fits an f64")
    }
}

/// Hashes `len` bytes at `ptr` after folding in a previous 64-bit state.
///
/// Used by generated map indexes. A null pointer is never dereferenced when
/// `len == 0`; the call allocates nothing on the heap.
#[unsafe(no_mangle)]
pub extern "C" fn fortis_hash(state: u64, ptr: *const u8, len: u64) -> u64 {
    use std::hash::{DefaultHasher, Hasher};
    let mut hasher = DefaultHasher::new();
    hasher.write_u64(state);
    if len > 0 && !ptr.is_null() {
        let bytes = unsafe { std::slice::from_raw_parts(ptr, len as usize) };
        hasher.write(bytes);
    }
    hasher.finish()
}

/// Writes a signed integer to stdout without a trailing newline.
///
/// Values of `u64` above `i64::MAX` are printed by generated code in two calls,
/// while booleans and characters are printed as strings, keeping the runtime
/// contract minimal.
#[unsafe(no_mangle)]
pub extern "C" fn fortis_write_int(value: i64) {
    let mut text: StackText<32> = StackText { bytes: [0; 32], len: 0 };
    let _ = write!(&mut text, "{value}");
    let bytes = &text.bytes[..text.len];
    if fortis_trap::write_stdout(bytes).is_err() {
        fortis_trap::halt_bytes("print failed", bytes.len());
    }
}

/// Runs the program on a stack that holds every permitted call.
///
/// The linker records the needed size in the executable. Windows applies it to
/// the main thread by itself; Linux caps that thread at `ulimit -s`, so the
/// program runs on a thread of its own there.
#[unsafe(no_mangle)]
pub extern "C" fn fortis_enter(program: extern "C" fn()) {
    #[cfg(target_os = "linux")]
    {
        let stack = recorded_stack();
        let ran = std::thread::Builder::new().stack_size(stack).spawn(move || program());
        if !ran.is_ok_and(|thread| thread.join().is_ok()) {
            fortis_trap::halt_bytes("the program stack is not available", stack);
        }
    }
    #[cfg(not(target_os = "linux"))]
    program();
}

/// Size from the `PT_GNU_STACK` header, written by `-z stack-size`. An object
/// linked by hand without that option gets 64 MiB.
#[cfg(target_os = "linux")]
fn recorded_stack() -> usize {
    #[repr(C)]
    struct Header {
        kind: u32,
        flags: u32,
        offset: u64,
        address: u64,
        physical: u64,
        in_file: u64,
        in_memory: u64,
        align: u64,
    }
    unsafe extern "C" {
        fn getauxval(kind: u64) -> u64;
    }
    const AT_PHDR: u64 = 3;
    const AT_PHNUM: u64 = 5;
    const PT_GNU_STACK: u32 = 0x6474_e551;
    let headers = unsafe {
        std::slice::from_raw_parts(getauxval(AT_PHDR) as *const Header, getauxval(AT_PHNUM) as usize)
    };
    headers.iter().find(|h| h.kind == PT_GNU_STACK && h.in_memory != 0)
        .map_or(64 << 20, |h| h.in_memory as usize)
}

/// Flushes native program output and optionally checks runtime allocations.
#[unsafe(no_mangle)]
pub extern "C" fn fortis_finish() {
    let stdout = fortis_trap::flush_stdout();
    let stderr = fortis_trap::flush_stderr();
    if stdout.is_err() || stderr.is_err() {
        fortis_trap::halt_bytes("print failed", 0);
    }
    if std::env::var_os("FORTIS_CHECK_LEAKS").as_deref() == Some(std::ffi::OsStr::new("1")) {
        let blocks = outstanding();
        let cells = live_cells();
        if blocks != 0 || cells != 0 {
            let said = format!(
                "error[I1004]: internal runtime error: machine code left {blocks} blocks unfreed and {cells} cells open at exit\n"
            );
            let _ = fortis_trap::write_stderr(said.as_bytes());
            std::process::exit(101);
        }
    }
}

/// Aborts on a runtime trap using the same formatting as the interpreter.
///
/// Call sites pass a 4-byte site index and a pointer to the generator-emitted
/// `FortisSiteTable`, rather than inline strings. The runtime reads the reason
/// name, source snippet, and static details from the table, with dynamic details
/// passed via `(dynamic_ptr, dynamic_len)`.
///
/// Exits with status code `101`, matching the interpreter.
/// Splits an `at <file>:<line>[:<column>]` backtrace location.
fn trace_place(text: &str) -> Option<(&str, u32)> {
    let (rest, last) = text.rsplit_once(':')?;
    let last: u32 = last.trim().parse().ok()?;
    if let Some((file, second)) = rest.rsplit_once(':')
        && let Ok(line) = second.trim().parse::<u32>()
    {
        return Some((file, line));
    }
    Some((rest, last))
}

/// Prints user Fortis callers when `FORTIS_TRACE=1`, skipping the innermost
/// frame when it names the trap line already printed above. At `-O3` the
/// innermost inline frame can be folded into its caller, so that caller line
/// must still be reported.
///
/// `Backtrace::frames()` is still unstable, so this parses the full display
/// form instead; the trace tests pin the resulting names and lines.
fn print_call_trace(trap: Option<(&str, u32)>) {
    if std::env::var_os("FORTIS_TRACE").as_deref() != Some(std::ffi::OsStr::new("1"))
    {
        return;
    }
    let trace = std::backtrace::Backtrace::force_capture();
    let text = format!("{trace:#}");
    let mut pending: Option<String> = None;
    let mut innermost = true;
    for line in text.lines() {
        let trimmed = line.trim_start();
        if let Some(place) = trimmed.strip_prefix("at ") {
            let Some(name) = pending.take() else { continue };
            let Some((file, line)) = trace_place(place.trim()) else {
                continue;
            };
            if !(file.ends_with(".ft") || file.ends_with(".lang")) {
                continue;
            }
            let mut file = file.replace('\\', "/");
            if cfg!(windows) {
                file = file.trim_start_matches('/').to_string();
            }
            if innermost {
                innermost = false;
                if let Some((trap_file, trap_line)) = trap
                    && trap_file == file
                    && trap_line == line
                {
                    continue;
                }
            }
            let said = format!("  called from: {name} — {file}:{line}\n");
            let _ = fortis_trap::write_stderr(said.as_bytes());
        } else if !trimmed.is_empty() {
            let name = line
                .split_once(" - ")
                .map_or(trimmed, |(_, rest)| rest.trim());
            pending = Some(name.to_string());
        }
    }
}

/// Source location of the trap site, when the table is well formed.
fn trap_place(site: u32, table: *const FortisSiteTable) -> Option<(String, u32)> {
    if table.is_null() {
        return None;
    }
    let table = unsafe { &*table };
    let view = unsafe { table.site(site) }?;
    let mut file = view.file.replace('\\', "/");
    if cfg!(windows) {
        file = file.trim_start_matches('/').to_string();
    }
    Some((file, view.line))
}

#[unsafe(no_mangle)]
pub extern "C" fn fortis_trap(
    site: u32,
    table: *const FortisSiteTable,
    detail0: usize,
    detail1: usize,
) -> ! {
    let said = format!("{}\n", trap_message(site, table, detail0, detail1));
    let _ = fortis_trap::write_stderr(said.as_bytes());
    let place = trap_place(site, table);
    print_call_trace(place.as_ref().map(|(file, line)| (file.as_str(), *line)));
    let _ = fortis_trap::flush_stdout();
    std::process::exit(101)
}

/// Aborts on `.or_stop` over an empty value, printing the trap line and cause.
///
/// The cause arrives packed in 8 bytes (code, acquisition site, origin site),
/// with human-readable text resolved from the same `FortisSiteTable`.
#[unsafe(no_mangle)]
pub extern "C" fn fortis_trap_because(
    site: u32,
    table: *const FortisSiteTable,
    detail0: usize,
    detail1: usize,
    cause: u64,
) -> ! {
    let said = format!("{}\n", trap_message(site, table, detail0, detail1));
    let _ = fortis_trap::write_stderr(said.as_bytes());
    if let Some(said) = cause_text(table, cause) {
        let said = format!("  absent because: {said}\n");
        let _ = fortis_trap::write_stderr(said.as_bytes());
    }
    let place = trap_place(site, table);
    print_call_trace(place.as_ref().map(|(file, line)| (file.as_str(), *line)));
    let _ = fortis_trap::flush_stdout();
    std::process::exit(101)
}

/// Formats a cause line such as `R1005 KeyNotFound: m.get(k) — shop.ft:7`,
/// including the acquisition site when present.
fn cause_text(table: *const FortisSiteTable, cause: u64) -> Option<String> {
    if table.is_null() {
        return None;
    }
    let table = unsafe { &*table };
    let cause = fortis_trap::Cause::unpack(cause);
    let origin = unsafe { table.site(cause.site()) }?;
    let mut said = if cause.is_named() {
        fortis_trap::fault_line(origin.operation, origin.file, origin.line)
    } else {
        let reason = cause.reason()?;
        fortis_trap::cause_line(reason, origin.operation, origin.file, origin.line)
    };
    if let Some(received) = cause.received() {
        if let Some(at) = unsafe { table.site(received) } {
            said.push_str(&fortis_trap::received_line(at.file, at.line));
        }
    }
    Some(said)
}

/// Formats a trap message, or reports a malformed site table.
///
/// Factored out of `fortis_trap` so message formatting can be unit-tested
/// without exiting the process.
fn trap_message(
    site: u32,
    table: *const FortisSiteTable,
    detail0: usize,
    detail1: usize,
) -> String {
    if table.is_null() {
        return malformed();
    }
    let table = unsafe { &*table };
    let Some(view) = (unsafe { table.site(site) }) else {
        return malformed();
    };
    let Some(reason) = Reason::from_code(view.code) else {
        return malformed();
    };
    if !reason.channel().is_trap() {
        return malformed();
    }
    let subject = match view.detail_kind {
        detail::NONE => view.operation.to_string(),
        detail::PAIR => {
            if detail0 == 0 {
                return malformed();
            }
            let raw = detail0 as *const u8;
            let index = unsafe { (raw as *const i128).read_unaligned() };
            let length = unsafe { (raw.add(16) as *const i128).read_unaligned() };
            pair_detail(index, length)
        }
        detail::STATIC => view.detail.to_string(),
        detail::DYNAMIC => match dynamic(detail0, detail1) {
            Some(label) if reason == Reason::ArenaExhausted => {
                format!("{} in arena {label}", view.operation)
            }
            Some(text) => text,
            None => return malformed(),
        },
        _ => return malformed(),
    };
    trap_line(reason, &subject, view.file, view.line)
}

/// Formats the internal error message for a corrupted site table.
///
/// Valid compiled programs never trigger this path; reporting an internal error
/// code avoids panicking silently.
fn malformed() -> String {
    format!(
        "error[{BAD_SITE_CODE}]: internal runtime error: \
         malformed site table"
    )
}

/// Decodes dynamic detail bytes passed as trap arguments.
///
/// # Safety
///
/// If `pointer` is non-zero, it must point to `length` valid bytes for the
/// duration of the call. Only generated code invokes this helper for traps with
/// runtime-computed detail text.
fn dynamic(pointer: usize, length: usize) -> Option<String> {
    if length == 0 {
        return Some(String::new());
    }
    if pointer == 0 {
        return None;
    }
    let bytes = unsafe {
        std::slice::from_raw_parts(pointer as *const u8, length)
    };
    std::str::from_utf8(bytes).ok().map(str::to_string)
}

#[cfg(test)]
mod tests {
    use super::*;
    use fortis_trap::FortisSiteEntry;

    #[test]
    fn the_ledger_counts_blocks() {
        let before = outstanding();
        let block = fortis_alloc(8);
        assert_eq!(outstanding(), before + 1);
        unsafe { fortis_free(block) };
        assert_eq!(outstanding(), before);
    }

    #[test]
    fn a_literal_is_not_in_the_ledger() {
        let before = outstanding();
        #[repr(C, align(8))]
        struct TextBlock([u8; 11]);
        let block = TextBlock([2, 0, 0, 0, 0, 0, 0, 0, b'h', b'i', 0]);
        let start = &block as *const TextBlock as usize;
        let handle = (start + 1) as *mut c_void;
        unsafe { fortis_free(handle) };
        assert_eq!(outstanding(), before);
    }

    #[test]
    fn foreign_address_is_rejected_by_ledger() {
        assert!(ledger_out(0x1234_5678).is_none());
    }

    #[test]
    fn a_block_comes_back_and_goes_away() {
        let block = fortis_alloc(64);
        assert!(!block.is_null());
        unsafe { std::ptr::write_bytes(block as *mut u8, 7, 64) };
        assert_eq!(unsafe { *(block as *const u8).add(63) }, 7);
        unsafe { fortis_free(block) };
    }

    #[test]
    fn nothing_is_still_a_block() {
        let block = fortis_alloc(0);
        assert!(!block.is_null());
        unsafe { fortis_free(block) };
    }

    #[test]
    fn an_empty_handle_is_not_freed() {
        unsafe { fortis_free(std::ptr::null_mut()) };
    }

    #[test]
    fn a_literal_in_the_image_is_not_freed() {
        #[repr(C, align(8))]
        struct TextBlock([u8; 11]);
        let block = TextBlock([2, 0, 0, 0, 0, 0, 0, 0, b'h', b'i', 0]);
        let start = &block as *const TextBlock as usize;
        let handle = (start + 1) as *mut c_void;
        assert!(in_image(handle));
        unsafe { fortis_free(handle) };
        unsafe { fortis_write_text(handle) };
        let heap = fortis_alloc(8);
        assert!(!in_image(heap));
        unsafe { fortis_free(heap) };
    }

    #[test]
    fn a_whole_number_is_written() {
        fortis_write_int(0);
        fortis_write_int(i64::MIN);
        fortis_write_int(i64::MAX);
    }

    #[test]
    fn text_is_written() {
        #[repr(C, align(8))]
        struct TextBlock([u8; 11]);
        let block = TextBlock([2, 0, 0, 0, 0, 0, 0, 0, b'h', b'i', 0]);
        let start = &block as *const TextBlock as usize;
        let handle = (start + 1) as *mut c_void;
        unsafe { fortis_write_text(handle) };

        let empty = TextBlock([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
        let empty_start = &empty as *const TextBlock as usize;
        let empty_handle = (empty_start + 1) as *mut c_void;
        unsafe { fortis_write_text(empty_handle) };
    }

    /// Packed table text: file name, operation, and static detail.
    const TEXT: &[u8] = b"shop.ftxs.at(i)capacity must be positive";

    #[test]
    fn a_named_cause_prints_its_name_and_received_site() {
        let text: &[u8] = b"shop.ftShort";
        let entry = |line: u32| FortisSiteEntry {
            code: 0,
            detail_kind: detail::NONE,
            flags: 0,
            file_off: 0,
            file_len: 7,
            line,
            column: 3,
            op_off: 7,
            op_len: 5,
            detail_off: 0,
            detail_len: 0,
        };
        let entries = [entry(7), entry(12)];
        let table = FortisSiteTable {
            magic: fortis_trap::MAGIC,
            version: fortis_trap::VERSION,
            entry_size: std::mem::size_of::<FortisSiteEntry>() as u16,
            count: entries.len() as u32,
            text_len: text.len() as u32,
            entries: entries.as_ptr(),
            text: text.as_ptr(),
        };
        let cause = fortis_trap::Cause::named(0);
        assert_eq!(
            cause_text(&table, cause.pack()).as_deref(),
            Some("Short — shop.ft:7")
        );
        let marked = cause.received_at(1);
        assert_eq!(
            cause_text(&table, marked.pack()).as_deref(),
            Some("Short — shop.ft:7; received: shop.ft:12")
        );
    }

    fn an_entry(code: u16) -> FortisSiteEntry {
        FortisSiteEntry {
            code,
            detail_kind: detail::NONE,
            flags: 0,
            file_off: 0,
            file_len: 7,
            line: 7,
            column: 3,
            op_off: 7,
            op_len: 8,
            detail_off: 0,
            detail_len: 0,
        }
    }

    #[test]
    fn a_trap_names_the_reason_the_operation_and_the_place() {
        let entries = [an_entry(1001)];
        let table = FortisSiteTable {
            magic: fortis_trap::MAGIC,
            version: fortis_trap::VERSION,
            entry_size: std::mem::size_of::<FortisSiteEntry>() as u16,
            count: 1,
            text_len: TEXT.len() as u32,
            entries: entries.as_ptr(),
            text: TEXT.as_ptr(),
        };
        assert_eq!(
            trap_message(0, &table, 0, 0),
            "runtime trap[R1001]: ArithmeticOverflow: xs.at(i) \
             — shop.ft:7"
        );
    }

    #[test]
    fn a_pair_of_numbers_replaces_the_operation() {
        let mut entry = an_entry(1004);
        entry.detail_kind = detail::PAIR;
        let entries = [entry];
        let table = FortisSiteTable {
            magic: fortis_trap::MAGIC,
            version: fortis_trap::VERSION,
            entry_size: std::mem::size_of::<FortisSiteEntry>() as u16,
            count: 1,
            text_len: TEXT.len() as u32,
            entries: entries.as_ptr(),
            text: TEXT.as_ptr(),
        };
        let pair = [5i128, 3];
        assert_eq!(
            trap_message(0, &table, pair.as_ptr() as usize, 0),
            "runtime trap[R1004]: IndexOutOfBounds: index 5, length 3 \
             — shop.ft:7"
        );
    }

    #[test]
    fn a_negative_index_is_printed_as_itself() {
        let mut entry = an_entry(1004);
        entry.detail_kind = detail::PAIR;
        let entries = [entry];
        let table = FortisSiteTable {
            magic: fortis_trap::MAGIC,
            version: fortis_trap::VERSION,
            entry_size: std::mem::size_of::<FortisSiteEntry>() as u16,
            count: 1,
            text_len: TEXT.len() as u32,
            entries: entries.as_ptr(),
            text: TEXT.as_ptr(),
        };
        let pair = [-1i128, 3];
        assert_eq!(
            trap_message(0, &table, pair.as_ptr() as usize, 0),
            "runtime trap[R1004]: IndexOutOfBounds: index -1, \
             length 3 — shop.ft:7"
        );
    }

    #[test]
    fn wide_indices_are_printed_in_full() {
        let mut entry = an_entry(1004);
        entry.detail_kind = detail::PAIR;
        let entries = [entry];
        let table = FortisSiteTable {
            magic: fortis_trap::MAGIC,
            version: fortis_trap::VERSION,
            entry_size: std::mem::size_of::<FortisSiteEntry>() as u16,
            count: 1,
            text_len: TEXT.len() as u32,
            entries: entries.as_ptr(),
            text: TEXT.as_ptr(),
        };
        for (index, shown) in [
            (i128::from(u64::MAX), "18446744073709551615"),
            (i128::MAX, "170141183460469231731687303715884105727"),
        ] {
            let pair = [index, 3];
            assert_eq!(
                trap_message(0, &table, pair.as_ptr() as usize, 0),
                format!(
                    "runtime trap[R1004]: IndexOutOfBounds: index {shown}, \
                     length 3 — shop.ft:7"
                )
            );
        }
    }

    #[test]
    fn a_static_detail_is_read_from_the_table() {
        let mut entry = an_entry(1015);
        entry.detail_kind = detail::STATIC;
        entry.detail_off = 15;
        entry.detail_len = 25;
        let entries = [entry];
        let table = FortisSiteTable {
            magic: fortis_trap::MAGIC,
            version: fortis_trap::VERSION,
            entry_size: std::mem::size_of::<FortisSiteEntry>() as u16,
            count: 1,
            text_len: TEXT.len() as u32,
            entries: entries.as_ptr(),
            text: TEXT.as_ptr(),
        };
        assert_eq!(
            trap_message(0, &table, 0, 0),
            "runtime trap[R1015]: ExpectationFailed: capacity must be \
             positive — shop.ft:7"
        );
    }

    #[test]
    fn a_broken_table_is_named_not_guessed() {
        let malformed = malformed();
        let entries = [an_entry(1001)];
        let mut table = FortisSiteTable {
            magic: fortis_trap::MAGIC,
            version: fortis_trap::VERSION,
            entry_size: std::mem::size_of::<FortisSiteEntry>() as u16,
            count: 1,
            text_len: TEXT.len() as u32,
            entries: entries.as_ptr(),
            text: TEXT.as_ptr(),
        };
        assert_eq!(trap_message(0, &table, 0, 0).is_empty(), false);
        assert_eq!(trap_message(0, std::ptr::null(), 0, 0), malformed);
        assert_eq!(trap_message(1, &table, 0, 0), malformed);

        let saved = table.magic;
        table.magic = 0;
        assert_eq!(trap_message(0, &table, 0, 0), malformed);
        table.magic = saved;

        let cause_only = [an_entry(1012)];
        let cause = FortisSiteTable {
            entries: cause_only.as_ptr(),
            ..table
        };
        assert_eq!(trap_message(0, &cause, 0, 0), malformed);

        let unknown = [an_entry(9999)];
        let unknown = FortisSiteTable {
            entries: unknown.as_ptr(),
            ..table
        };
        assert_eq!(trap_message(0, &unknown, 0, 0), malformed);
    }

    #[test]
    fn no_unknown_trap() {
        for reason in Reason::ALL {
            let entries = [an_entry(reason.code())];
            let table = FortisSiteTable {
                magic: fortis_trap::MAGIC,
                version: fortis_trap::VERSION,
                entry_size: std::mem::size_of::<FortisSiteEntry>()
                    as u16,
                count: 1,
                text_len: TEXT.len() as u32,
                entries: entries.as_ptr(),
                text: TEXT.as_ptr(),
            };
            let said = trap_message(0, &table, 0, 0);
            if reason.channel().is_trap() {
                assert_eq!(
                    said,
                    trap_line(*reason, "xs.at(i)", "shop.ft", 7),
                    "{reason:?}"
                );
            } else {
                assert_eq!(
                    said,
                    malformed(),
                    "причина без канала аварии не авария"
                );
            }
        }
    }

    #[test]
    fn a_cell_takes_a_slot_and_gives_it_back() {
        reset_cells();
        let first = 16 as *mut u8;
        let addr = fortis_cell_open(first);
        assert_eq!(live_cells(), 1);
        assert_eq!(addr as u32, 1, "стартовое поколение — единица");
        assert_eq!(fortis_cell_get(addr), first);
        assert_eq!(fortis_cell_close(addr), first);
        assert_eq!(live_cells(), 0);
        assert!(fortis_cell_get(addr).is_null());
        assert!(fortis_cell_close(addr).is_null());
    }

    #[test]
    fn a_closed_slot_goes_to_the_last_closed_cell() {
        reset_cells();
        let a = fortis_cell_open(16 as *mut u8);
        let b = fortis_cell_open(32 as *mut u8);
        fortis_cell_close(a);
        fortis_cell_close(b);
        let c = fortis_cell_open(48 as *mut u8);
        let d = fortis_cell_open(64 as *mut u8);
        assert_eq!((c >> 32, d >> 32), (1, 0));
        assert_eq!(c as u32, a as u32 + 1);
        assert_eq!(d as u32, b as u32 + 1);
        assert!(fortis_cell_get(a).is_null());
        assert_eq!(fortis_cell_get(c), 48 as *mut u8);
        fortis_cell_close(c);
        fortis_cell_close(d);
        assert_eq!(live_cells(), 0);
    }

    #[test]
    fn an_exhausted_generation_retires_the_slot() {
        reset_cells();
        let first = fortis_cell_open(16 as *mut u8);
        fortis_cell_close(first);
        CELLS.with(|cells| {
            cells.borrow_mut().slots[0].generation = u32::MAX;
        });
        let last = fortis_cell_open(32 as *mut u8);
        assert_eq!((last >> 32, last as u32), (0, u32::MAX));
        assert_eq!(fortis_cell_close(last), 32 as *mut u8);
        assert!(fortis_cell_get(last).is_null());
        let fresh = fortis_cell_open(48 as *mut u8);
        assert_ne!(fresh >> 32, 0);
        assert_eq!(fortis_cell_get(fresh), 48 as *mut u8);
        fortis_cell_close(fresh);
        assert_eq!(live_cells(), 0);
    }

    #[test]
    fn a_null_mailbox_takes_no_slot() {
        reset_cells();
        assert_eq!(fortis_cell_open(std::ptr::null_mut()), 0);
        assert_eq!(live_cells(), 0);
        let addr = fortis_cell_open(16 as *mut u8);
        assert_eq!(addr, 1);
        assert_eq!(fortis_cell_close(addr), 16 as *mut u8);
        assert_eq!(live_cells(), 0);
    }

    #[test]
    fn an_address_outside_the_table_names_nothing() {
        reset_cells();
        assert!(fortis_cell_get(7 << 32 | 1).is_null());
        assert!(fortis_cell_close(7 << 32 | 1).is_null());
        assert!(fortis_cell_get(0).is_null());
    }
}

/// Reads a line from stdin, returning a heap string handle or null with `why`.
///
/// Delegates line-length limits, newline handling, and UTF-8 validation to the
/// same `fortis-trap` helper used by the interpreter so both execution paths
/// agree.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fortis_read_line(
    limit: i64,
    why: *mut u32,
) -> *mut c_void {
    let limit = limit.max(0) as u64;
    if fortis_trap::stdin_unreadable() {
        fortis_trap::halt("read failed");
    }
    let mut input = std::io::stdin().lock();
    match fortis_trap::read_line_from(&mut input, limit) {
        Ok(text) => text_block(&text),
        Err(reason) => {
            unsafe { why.write_unaligned(u32::from(reason.code())) };
            std::ptr::null_mut()
        }
    }
}

/// Reads one byte from stdin, returning `0..=255` or `-1` on EOF.
#[unsafe(no_mangle)]
pub extern "C" fn fortis_read_byte() -> i32 {
    if fortis_trap::stdin_unreadable() {
        fortis_trap::halt("read failed");
    }
    let mut input = std::io::stdin().lock();
    match fortis_trap::read_byte_from(&mut input) {
        Ok(byte) => i32::from(byte),
        Err(_) => -1,
    }
}

/// Reads one Unicode scalar value from stdin, or `u32::MAX` with `why` set.
///
/// # Safety
///
/// `why` must be valid for writing a reason code.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fortis_read_char(why: *mut u32) -> u32 {
    if fortis_trap::stdin_unreadable() {
        fortis_trap::halt("read failed");
    }
    let mut input = std::io::stdin().lock();
    match fortis_trap::read_char_from(&mut input) {
        Ok(c) => c as u32,
        Err(reason) => {
            unsafe { why.write_unaligned(u32::from(reason.code())) };
            u32::MAX
        }
    }
}

/// Decodes the Unicode scalar value at a byte offset, or `u32::MAX` if absent.
///
/// Uses the same `fortis-trap` decoder as the interpreter so both paths agree.
///
/// # Safety
///
/// `text` must be a valid Fortis string handle (8-byte length followed by bytes).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fortis_utf8_char_at(
    text: *const c_void,
    at: i64,
) -> u32 {
    let signs = unsafe { text_bytes(text) };
    let Ok(text) = std::str::from_utf8(signs) else {
        return u32::MAX;
    };
    match fortis_trap::utf8_char_at(text, at) {
        Some(c) => c as u32,
        None => u32::MAX,
    }
}

/// Builds a heap string from caller-supplied bytes, or returns null if invalid.
///
/// # Safety
///
/// `ptr` must be valid for reading `len` bytes. The caller owns and must free the
/// returned handle.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fortis_utf8_from_bytes(
    ptr: *const u8,
    len: u64,
) -> *mut c_void {
    if len == 0 {
        return text_block("");
    }
    if ptr.is_null() {
        return std::ptr::null_mut();
    }
    let bytes = unsafe {
        std::slice::from_raw_parts(ptr, len as usize)
    };
    match std::str::from_utf8(bytes) {
        Ok(text) => text_block(text),
        Err(_) => std::ptr::null_mut(),
    }
}

/// Parses a string as `f64`, writing to `out` and returning `0` or a reason code.
///
/// Uses the same `fortis-trap` parser as the interpreter so both paths agree.
///
/// # Safety
///
/// `text` must be a valid Fortis string handle (8-byte length followed by bytes),
/// and `out` must be valid for writing an `f64`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fortis_parse_f64(
    text: *const c_void,
    out: *mut f64,
) -> u32 {
    let signs = unsafe { text_bytes(text) };
    let Ok(s) = std::str::from_utf8(signs) else {
        return u32::from(fortis_trap::Reason::Rejected.code());
    };
    match fortis_trap::parse_f64_str(s) {
        Ok(v) => {
            unsafe { out.write_unaligned(v) };
            0
        }
        Err(why) => u32::from(why.code()),
    }
}
