//! Reasons and traps: a single registry shared across all layers.
//!
//! Every `R...` code is defined here and nowhere else. The
//! interpreter, code generator, and runtime share the exact same
//! numbers and names so programs behave consistently across execution
//! backends.
//!
//! This crate has no dependencies because it is linked into the
//! runtime shipped alongside compiled programs.

use std::mem::size_of;
use std::sync::OnceLock;

/// How a reason propagates through a program.
///
/// `Both` means a reason can be used on either channel depending on
/// the operation: indexing `xs[i]` traps on out-of-bounds, whereas
/// `xs.at(i)` returns an empty optional carrying the reason.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Channel {
    Cause,
    Trap,
    Both,
}

impl Channel {
    /// Returns whether this reason can travel as the cause of an empty
    /// optional.
    pub fn is_cause(self) -> bool {
        matches!(self, Channel::Cause | Channel::Both)
    }

    /// Returns whether this reason can halt the program as a trap.
    pub fn is_trap(self) -> bool {
        matches!(self, Channel::Trap | Channel::Both)
    }
}

macro_rules! reasons {
    ($($variant:ident = (
        $id:literal, $code:literal, $channel:ident
    ),)*) => {
        /// Reason code (`R...`), name, and propagation channel.
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
        pub enum Reason {
            $($variant,)*
        }

        impl Reason {
            /// All reasons in numeric order.
            pub const ALL: &[Reason] = &[$(Reason::$variant,)*];

            pub const fn id(self) -> &'static str {
                match self {
                    $(Reason::$variant => $id,)*
                }
            }

            pub const fn code(self) -> u16 {
                match self {
                    $(Reason::$variant => $code,)*
                }
            }

            pub const fn name(self) -> &'static str {
                match self {
                    $(Reason::$variant => stringify!($variant),)*
                }
            }

            pub const fn channel(self) -> Channel {
                match self {
                    $(Reason::$variant => Channel::$channel,)*
                }
            }

            pub fn from_code(code: u16) -> Option<Reason> {
                Reason::ALL.iter().copied().find(|r| r.code() == code)
            }
        }
    };
}

reasons! {
    ArithmeticOverflow = ("R1001", 1001, Both),
    DivisionByZero = ("R1002", 1002, Both),
    StackLimitExceeded = ("R1003", 1003, Trap),
    IndexOutOfBounds = ("R1004", 1004, Both),
    KeyNotFound = ("R1005", 1005, Both),
    ArenaExhausted = ("R1006", 1006, Trap),
    EscapedArena = ("R1007", 1007, Trap),
    CellBusy = ("R1008", 1008, Trap),
    CellStopped = ("R1009", 1009, Trap),
    CollectionModifiedDuringIteration = ("R1010", 1010, Trap),
    ArenaSizeUnknown = ("R1011", 1011, Trap),
    Rejected = ("R1012", 1012, Cause),
    NotFound = ("R1014", 1014, Cause),
    ExpectationFailed = ("R1015", 1015, Trap),
    AssertionFailed = ("R1016", 1016, Trap),
    EndOfInput = ("R1017", 1017, Cause),
    LineTooLong = ("R1018", 1018, Cause),
    NotUtf8 = ("R1019", 1019, Cause),
    ContractUnmet = ("R1020", 1020, Trap),
    FieldUnset = ("R1021", 1021, Cause),
    LetGo = ("R1022", 1022, Cause),
    StaleHandle = ("R1023", 1023, Cause),
}

impl Reason {
    /// Formats code and name together, e.g. `R1004 IndexOutOfBounds`.
    pub fn label(self) -> String {
        format!("{} {}", self.id(), self.name())
    }
}

/// Bit shift of the 16-bit reason code field in a packed cause.
pub const CODE_SHIFT: u32 = 48;
/// Bit shift of the 24-bit site field in a packed cause.
pub const SITE_SHIFT: u32 = 24;
/// Mask of each 24-bit field (`site` and `received`).
pub const FIELD_MASK: u64 = 0x00FF_FFFF;

/// First `code` of named faults; smaller codes are language reasons.
pub const NAMED_FAULT: u16 = 0x8000;

/// Sentinel site index meaning "no place" (`2^24 - 1`).
pub const UNPLACED: u32 = 0x00FF_FFFF;

/// Maximum number of sites in one program (`2^24 - 1`). Site indices run
/// `0..=UNPLACED - 1`, leaving `UNPLACED` as the sentinel.
pub const MAX_SITES: usize = 0x00FF_FFFF;

/// Packs `code`, `site`, and `received` into the 8-byte cause layout:
/// `code` in bits 48–63, `site` in bits 24–47, `received` in bits 0–23.
pub const fn packed_cause(code: u16, site: u32, received: u32) -> u64 {
    ((code as u64) << CODE_SHIFT)
        | (((site as u64) & FIELD_MASK) << SITE_SHIFT)
        | ((received as u64) & FIELD_MASK)
}

/// Cause carried by an empty optional: reason code, received site,
/// and origin site, packed into exactly 8 bytes.
///
/// Sites are indices into the program's single site table rather than
/// file positions, keeping `Cause` compact. The origin records *why*
/// (the operation that produced the empty value, even inside a
/// library). The received site records *where* in user code (the first
/// call that returned the empty value outward); zero means no received
/// site is recorded yet, otherwise `index + 1`.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Cause {
    bits: u64,
}

impl Cause {
    /// Creates a cause for `reason` at `site`. Returns `None` if the
    /// reason is trap-only (for example, `R1015` cannot be returned as
    /// an empty optional cause).
    pub fn new(reason: Reason, site: u32) -> Option<Cause> {
        if !reason.channel().is_cause() {
            return None;
        }
        debug_assert!(
            site <= UNPLACED,
            "site {site} does not fit in 24 bits"
        );
        Some(Cause {
            bits: packed_cause(reason.code(), site, 0),
        })
    }

    /// Cause of a named fault born at `site`.
    pub const fn named(site: u32) -> Cause {
        Cause {
            bits: packed_cause(NAMED_FAULT, site, 0),
        }
    }

    /// Reports whether this cause names a user fault rather than a
    /// language reason.
    pub const fn is_named(self) -> bool {
        self.code() >= NAMED_FAULT
    }

    /// Returns the packed 8-byte representation.
    pub const fn pack(self) -> u64 {
        self.bits
    }

    /// Restores a cause from its packed 8-byte representation.
    pub const fn unpack(bits: u64) -> Cause {
        Cause { bits }
    }

    /// Returns the recorded received site index, if any.
    pub const fn received(self) -> Option<u32> {
        match self.bits & FIELD_MASK {
            0 => None,
            n => Some(n as u32 - 1),
        }
    }

    /// Records `site` as the received site if none has been set yet.
    /// Keeps the first site because subsequent propagation only passes
    /// the empty value along.
    pub fn received_at(self, site: u32) -> Cause {
        if self.received().is_some() || site >= UNPLACED {
            return self;
        }
        Cause {
            bits: packed_cause(self.code(), self.site(), site + 1),
        }
    }

    pub const fn code(self) -> u16 {
        (self.bits >> CODE_SHIFT) as u16
    }

    pub const fn site(self) -> u32 {
        ((self.bits >> SITE_SHIFT) & FIELD_MASK) as u32
    }

    pub fn reason(self) -> Option<Reason> {
        Reason::from_code(self.code())
    }
}

/// Fragment of a site description: either literal language text or a
/// source snippet.
///
/// An operation snippet shows *where*, not *why*: for `.when` the
/// reason is the condition, and for a contract it is the contract
/// clauses and function. Both the checker and code generator assemble
/// the same string from these parts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Part {
    Word(String),
    Source(u32, u32, u32),
}

/// Joins site description parts into a single string, fetching source
/// snippets via `source` using each file ID.
pub fn said_text<'s>(
    parts: &[Part],
    source: impl Fn(u32) -> Option<&'s str>,
) -> String {
    let mut out = String::new();
    for part in parts {
        match part {
            Part::Word(w) => out.push_str(w),
            Part::Source(file, start, end) => {
                let range = *start as usize..*end as usize;
                let text = source(*file).and_then(|s| s.get(range));
                out.push_str(text.unwrap_or(""));
            }
        }
    }
    out
}

/// Formats a cause line such as
/// `R1004 IndexOutOfBounds: xs.at(i) — shop.ft:7`.
///
/// This is not a compiler diagnostic: it is written to program output
/// and does not affect the exit code.
pub fn cause_line(
    reason: Reason,
    subject: &str,
    file: &str,
    line: u32,
) -> String {
    format!(
        "{}: {} — {file}:{line}",
        reason.label(),
        one_line(subject)
    )
}

/// Escapes line breaks so a subject taken from source text stays on one line.
fn one_line(text: &str) -> String {
    if !text.contains(['\n', '\r']) {
        return text.to_string();
    }
    let mut out = String::with_capacity(text.len());
    for c in text.chars() {
        match c {
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            _ => out.push(c),
        }
    }
    out
}

/// Formats the trailing received-site suffix appended to a cause line
/// (`; received: file:line`).
pub fn received_line(file: &str, line: u32) -> String {
    format!("; received: {file}:{line}")
}

/// Formats a named fault such as `Card::Expired — shop.ft:7`.
pub fn fault_line(name: &str, file: &str, line: u32) -> String {
    format!("{name} — {file}:{line}")
}

/// Formats a trap line such as
/// `runtime trap[R1004]: IndexOutOfBounds: ...`.
///
/// `subject` is what matters most to the user: details when present,
/// otherwise the operation itself.
pub fn trap_line(
    reason: Reason,
    subject: &str,
    file: &str,
    line: u32,
) -> String {
    format!(
        "runtime trap[{}]: {}: {} — {file}:{line}",
        reason.id(),
        reason.name(),
        one_line(subject)
    )
}

/// Runtime halt code for non-`R` failures such as out-of-memory.
///
/// The runtime does not depend on `fortis-diagnostics` so it can be
/// linked standalone with compiled programs. Codes printed directly by
/// the runtime live here and are cross-checked by `fortis-diagnostics`
/// tests.
pub const HALT_CODE: &str = "I1003";

/// Code reported when the site table is corrupted. Valid programs
/// never trigger this path.
pub const BAD_SITE_CODE: &str = "I1002";

#[derive(Clone, Copy)]
enum Stream {
    Out,
    Err,
}

#[cfg(unix)]
mod os {
    use super::Stream;
    use std::sync::atomic::{AtomicU8, Ordering};

    unsafe extern "C" {
        fn fcntl(fd: i32, cmd: i32, ...) -> i32;
    }

    const F_GETFL: i32 = 3;
    const O_ACCMODE: i32 = 3;
    const O_WRONLY: i32 = 1;
    const EBADF: i32 = 9;

    static CLOSED: AtomicU8 = AtomicU8::new(0);

    // Runs before the Rust runtime replaces closed standard descriptors with
    // /dev/null, so a closed stream is still recognized later.
    extern "C" fn note_closed() {
        let mut closed = 0u8;
        for fd in 0..3 {
            if unsafe { fcntl(fd, F_GETFL, 0) } < 0 {
                closed |= 1 << fd;
            }
        }
        CLOSED.store(closed, Ordering::Relaxed);
    }

    #[used]
    #[cfg_attr(
        not(target_vendor = "apple"),
        unsafe(link_section = ".init_array")
    )]
    #[cfg_attr(
        target_vendor = "apple",
        unsafe(link_section = "__DATA,__mod_init_func")
    )]
    static INIT: extern "C" fn() = note_closed;

    pub fn missing(stream: Stream) -> Option<i32> {
        let fd = match stream {
            Stream::Out => 1,
            Stream::Err => 2,
        };
        if CLOSED.load(Ordering::Relaxed) & (1 << fd) != 0 {
            return Some(EBADF);
        }
        let flags = unsafe { fcntl(fd, F_GETFL, 0) };
        (flags < 0 || flags & O_ACCMODE == 0).then_some(EBADF)
    }

    pub fn stdin_unreadable() -> bool {
        if CLOSED.load(Ordering::Relaxed) & 1 != 0 {
            return true;
        }
        let flags = unsafe { fcntl(0, F_GETFL, 0) };
        flags < 0 || flags & O_ACCMODE == O_WRONLY
    }
}

#[cfg(windows)]
mod os {
    use super::Stream;
    use std::ffi::c_void;

    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn GetStdHandle(std_handle: u32) -> *mut c_void;
    }

    pub fn missing(stream: Stream) -> Option<i32> {
        let id = match stream {
            Stream::Out => (-11i32) as u32,
            Stream::Err => (-12i32) as u32,
        };
        let handle = unsafe { GetStdHandle(id) };
        if handle.is_null() || handle as isize == -1 {
            Some(6)
        } else {
            None
        }
    }

    pub fn stdin_unreadable() -> bool {
        let handle = unsafe { GetStdHandle((-10i32) as u32) };
        handle.is_null() || handle as isize == -1
    }
}

fn ignore_sigpipe() {
    #[cfg(unix)]
    {
        use std::sync::Once;
        unsafe extern "C" {
            fn signal(sig: i32, handler: *mut std::ffi::c_void) -> *mut std::ffi::c_void;
        }
        static ONCE: Once = Once::new();
        ONCE.call_once(|| {
            unsafe { signal(13, 1 as *mut std::ffi::c_void) };
        });
    }
}

fn missing_stream(stream: Stream) -> Option<std::io::Error> {
    static OUT: OnceLock<Option<i32>> = OnceLock::new();
    static ERR: OnceLock<Option<i32>> = OnceLock::new();
    let slot = match stream {
        Stream::Out => &OUT,
        Stream::Err => &ERR,
    };
    slot.get_or_init(|| os::missing(stream))
        .map(std::io::Error::from_raw_os_error)
}

/// Reports whether standard input is closed or not open for reading.
pub fn stdin_unreadable() -> bool {
    static IN: OnceLock<bool> = OnceLock::new();
    *IN.get_or_init(os::stdin_unreadable)
}

/// Writes bytes to standard output, reporting a closed stream as an error.
pub fn write_stdout(bytes: &[u8]) -> std::io::Result<()> {
    use std::io::Write;
    if bytes.is_empty() {
        return Ok(());
    }
    ignore_sigpipe();
    if let Some(error) = missing_stream(Stream::Out) {
        return Err(error);
    }
    std::io::stdout().lock().write_all(bytes)
}

/// Writes bytes to standard error, reporting a closed stream as an error.
pub fn write_stderr(bytes: &[u8]) -> std::io::Result<()> {
    use std::io::Write;
    if bytes.is_empty() {
        return Ok(());
    }
    ignore_sigpipe();
    if let Some(error) = missing_stream(Stream::Err) {
        return Err(error);
    }
    std::io::stderr().lock().write_all(bytes)
}

/// Flushes buffered standard output.
pub fn flush_stdout() -> std::io::Result<()> {
    use std::io::Write;
    ignore_sigpipe();
    std::io::stdout().lock().flush()
}

/// Flushes buffered standard error.
pub fn flush_stderr() -> std::io::Result<()> {
    use std::io::Write;
    ignore_sigpipe();
    std::io::stderr().lock().flush()
}

fn halt_line(cause: &str, bytes: Option<usize>) -> ! {
    ignore_sigpipe();
    let mut line = [0u8; 160];
    let mut len = 0usize;
    let mut push = |part: &[u8]| {
        let end = (len + part.len()).min(line.len());
        let take = end - len;
        line[len..end].copy_from_slice(&part[..take]);
        len = end;
    };
    push(b"error[");
    push(HALT_CODE.as_bytes());
    push(b"]: internal runtime error: ");
    push(cause.as_bytes());
    if let Some(mut value) = bytes {
        push(b", ");
        let mut digits = [0u8; 20];
        let mut at = digits.len();
        loop {
            at -= 1;
            digits[at] = b'0' + (value % 10) as u8;
            value /= 10;
            if value == 0 {
                break;
            }
        }
        push(&digits[at..]);
        push(b" bytes");
    }
    push(b"\n");
    let _ = write_stderr(&line[..len]);
    std::process::exit(101)
}

/// Stops the process after an environment failure without an `R` reason.
pub fn halt(cause: &str) -> ! {
    halt_line(cause, None)
}

/// Stops the process after an environment failure, naming the byte count.
pub fn halt_bytes(cause: &str, bytes: usize) -> ! {
    halt_line(cause, Some(bytes))
}

/// Formats index and length details for a bounds trap.
///
/// Values are signed because Fortis indices are signed; a negative
/// index must print as itself rather than wrapping to a large unsigned
/// integer.
pub fn pair_detail(index: i128, length: i128) -> String {
    format!("index {index}, length {length}")
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::mem::size_of;

    #[test]
    fn every_reason_has_the_agreed_shape() {
        for reason in Reason::ALL {
            let id = reason.id();
            let bytes = id.as_bytes();
            assert_eq!(bytes.len(), 5, "{id}");
            assert_eq!(bytes[0], b'R', "{id}");
            assert!(
                bytes[1..].iter().all(u8::is_ascii_digit),
                "{id}"
            );
            let digits: u16 =
                id[1..].parse().expect("четыре цифры после R");
            assert_eq!(digits, reason.code(), "{id}");
            let name = reason.name();
            assert!(
                name.bytes().all(|b| b.is_ascii_alphanumeric()),
                "{}",
                reason.name()
            );
        }
    }

    #[test]
    fn codes_and_names_are_unique() {
        for (i, reason) in Reason::ALL.iter().enumerate() {
            for other in &Reason::ALL[i + 1..] {
                assert_ne!(reason.code(), other.code(), "{reason:?}");
                assert_ne!(reason.name(), other.name(), "{reason:?}");
            }
        }
    }

    #[test]
    fn all_is_in_code_order() {
        for pair in Reason::ALL.windows(2) {
            assert!(
                pair[0].code() < pair[1].code(),
                "{:?} после {:?}",
                pair[0],
                pair[1]
            );
        }
    }

    #[test]
    fn the_channel_table_is_the_agreed_one() {
        use Channel::{Both, Cause as C, Trap as T};
        let agreed = [
            (1001, "ArithmeticOverflow", Both),
            (1002, "DivisionByZero", Both),
            (1003, "StackLimitExceeded", T),
            (1004, "IndexOutOfBounds", Both),
            (1005, "KeyNotFound", Both),
            (1006, "ArenaExhausted", T),
            (1007, "EscapedArena", T),
            (1008, "CellBusy", T),
            (1009, "CellStopped", T),
            (1010, "CollectionModifiedDuringIteration", T),
            (1011, "ArenaSizeUnknown", T),
            (1012, "Rejected", C),

            (1014, "NotFound", C),
            (1015, "ExpectationFailed", T),
            (1016, "AssertionFailed", T),
            (1017, "EndOfInput", C),
            (1018, "LineTooLong", C),
            (1019, "NotUtf8", C),
            (1020, "ContractUnmet", T),
            (1021, "FieldUnset", C),
            (1022, "LetGo", C),
            (1023, "StaleHandle", C),
        ];
        assert_eq!(Reason::ALL.len(), agreed.len());
        for (reason, (code, name, channel)) in
            Reason::ALL.iter().zip(agreed)
        {
            assert_eq!(reason.code(), code);
            assert_eq!(reason.name(), name);
            assert_eq!(reason.channel(), channel, "{name}");
        }
    }

    #[test]
    fn from_code_answers_exactly_the_known_codes() {
        for reason in Reason::ALL {
            let code = reason.code();
            assert_eq!(Reason::from_code(code), Some(*reason));
        }
        assert_eq!(Reason::from_code(0), None);
        assert_eq!(Reason::from_code(999), None);
        assert_eq!(Reason::from_code(1013), None);
        assert_eq!(Reason::from_code(1023), Some(Reason::StaleHandle));
        assert_eq!(Reason::from_code(1024), None);
    }

    #[test]
    fn a_cause_is_eight_bytes() {
        assert_eq!(size_of::<Cause>(), 8);
        let cause = Cause::new(Reason::IndexOutOfBounds, 7)
            .expect("R1004 ходит и причиной");
        assert_eq!(cause.code(), 1004);
        assert_eq!(cause.site(), 7);
        assert_eq!(
            cause.reason(),
            Some(Reason::IndexOutOfBounds)
        );
    }

    #[test]
    fn cause_fields_pack_and_unpack_at_the_boundaries() {
        for code in [0u16, 1005, 0x7FFF] {
            for site in [0u32, 1, 0xFF_FFFE, UNPLACED] {
                for received in [0u32, 1, 0xFF_FFFF] {
                    let bits = packed_cause(code, site, received);
                    let cause = Cause::unpack(bits);
                    assert_eq!(cause.pack(), bits);
                    assert_eq!(cause.code(), code);
                    assert_eq!(cause.site(), site);
                    assert_eq!(
                        cause.received(),
                        if received == 0 {
                            None
                        } else {
                            Some(received - 1)
                        }
                    );
                }
            }
        }
        for reason in Reason::ALL {
            for site in [0u32, 1, 0xFF_FFFE, UNPLACED] {
                let cause = Cause::new(*reason, site);
                assert_eq!(
                    cause.is_some(),
                    reason.channel().is_cause(),
                    "{reason:?}"
                );
                if let Some(cause) = cause {
                    assert_eq!(cause.code(), reason.code());
                    assert_eq!(cause.site(), site);
                    assert_eq!(Cause::unpack(cause.pack()), cause);
                }
            }
        }
    }

    #[test]
    fn tagging_a_cause_for_a_boxed_optional_is_lossless() {
        for code in [0u16, 1005, 0x7FFF] {
            for site in [0u32, 1, 0xFF_FFFE, UNPLACED] {
                for received in [0u32, 1, 0xFF_FFFF] {
                    let bits = packed_cause(code, site, received);
                    assert!(bits < 1u64 << 63, "bit 63 must stay clear: {bits:#x}");
                    assert_eq!(((bits << 1) | 1) >> 1, bits);
                }
            }
        }
    }

    #[test]
    fn received_at_respects_the_24_bit_boundary() {
        let cause = Cause::new(Reason::IndexOutOfBounds, 7).unwrap();
        let marked = cause.received_at(0xFF_FFFE);
        assert_eq!(marked.received(), Some(0xFF_FFFE));
        assert_eq!(marked.received_at(3).received(), Some(0xFF_FFFE));
        assert_eq!(cause.received_at(UNPLACED), cause);
        assert_eq!(cause.received_at(UNPLACED + 1), cause);
    }

    #[test]
    fn named_causes_stay_named_at_the_field_boundaries() {
        for site in [0u32, 1, 0xFF_FFFE, UNPLACED] {
            let cause = Cause::named(site);
            assert_eq!(cause.code(), NAMED_FAULT);
            assert!(cause.is_named());
            assert_eq!(cause.reason(), None);
            assert_eq!(cause.site(), site);
            assert_eq!(cause.received(), None);
            let marked = cause.received_at(0xFF_FFFE);
            assert_eq!(marked.received(), Some(0xFF_FFFE));
            assert_eq!(marked.received_at(3).received(), Some(0xFF_FFFE));
            assert_eq!(marked.site(), site);
            assert!(marked.is_named());
            assert_eq!(marked.reason(), None);
            assert_eq!(cause.received_at(UNPLACED), cause);
            assert_eq!(cause.received_at(UNPLACED + 1), cause);
            let bits = cause.pack();
            assert_eq!(Cause::unpack(bits), cause);
        }
        for code in [NAMED_FAULT, 0x8001, 0xFFFF] {
            for site in [0u32, 0xFF_FFFE] {
                for received in [0u32, 0xFF_FFFF] {
                    let cause =
                        Cause::unpack(packed_cause(code, site, received));
                    assert!(cause.is_named());
                    assert_eq!(cause.reason(), None);
                    assert_eq!(cause.code(), code);
                    assert_eq!(cause.site(), site);
                    assert_eq!(
                        cause.received(),
                        if received == 0 { None } else { Some(received - 1) }
                    );
                }
            }
        }
    }

    #[test]
    fn a_trap_only_reason_is_not_a_cause() {
        use Channel::Trap as T;
        for reason in Reason::ALL {
            let cause = Cause::new(*reason, 0);
            assert_eq!(
                cause.is_some(),
                reason.channel().is_cause(),
                "{reason:?}"
            );
            assert_eq!(
                cause.is_none(),
                reason.channel() == T,
                "{reason:?}"
            );
        }
    }

    #[test]
    fn the_two_lines_have_the_agreed_shape() {
        assert_eq!(
            cause_line(
                Reason::IndexOutOfBounds,
                "xs.at(i)",
                "shop.ft",
                7
            ),
            "R1004 IndexOutOfBounds: xs.at(i) — shop.ft:7"
        );
        assert_eq!(
            trap_line(
                Reason::IndexOutOfBounds,
                &pair_detail(5, 3),
                "shop.ft",
                7
            ),
            "runtime trap[R1004]: IndexOutOfBounds: index 5, length 3 \
             — shop.ft:7"
        );
        assert_eq!(
            trap_line(
                Reason::ExpectationFailed,
                "capacity must be positive",
                "shop.ft",
                9
            ),
            "runtime trap[R1015]: ExpectationFailed: capacity must be \
             positive — shop.ft:9"
        );
    }

    #[test]
    fn line_breaks_in_a_subject_are_escaped() {
        assert_eq!(
            trap_line(Reason::AssertionFailed, "a\n    == 2", "shop.ft", 3),
            "runtime trap[R1016]: AssertionFailed: a\\n    == 2 — shop.ft:3"
        );
        assert_eq!(
            cause_line(Reason::Rejected, "a\r\nb", "shop.ft", 3),
            "R1012 Rejected: a\\r\\nb — shop.ft:3"
        );
    }
}

/// Site table magic constant in the layout read by the runtime.
///
/// Built only during module code generation, since the type checker
/// has no raw pointers.
pub const MAGIC: u32 = u32::from_le_bytes(*b"LSIT");
pub const VERSION: u16 = 1;

pub mod detail {
    /// No extra details; prints only the operation.
    pub const NONE: u8 = 0;
    /// Address of two `i128`: index and length.
    pub const PAIR: u8 = 1;
    /// Static detail string stored in the table.
    pub const STATIC: u8 = 2;
    /// Detail string passed dynamically as a trap argument.
    pub const DYNAMIC: u8 = 3;
}

#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FortisSiteEntry {
    pub code: u16,
    pub detail_kind: u8,
    pub flags: u8,
    pub file_off: u32,
    pub file_len: u32,
    pub line: u32,
    pub column: u32,
    pub op_off: u32,
    pub op_len: u32,
    pub detail_off: u32,
    pub detail_len: u32,
}

#[repr(C)]
#[derive(Debug, Clone, Copy)]
pub struct FortisSiteTable {
    pub magic: u32,
    pub version: u16,
    pub entry_size: u16,
    pub count: u32,
    pub text_len: u32,
    pub entries: *const FortisSiteEntry,
    pub text: *const u8,
}

/// Site entry decoded from the table with slices pointing into its
/// text buffer.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SiteView<'a> {
    pub code: u16,
    pub detail_kind: u8,
    pub file: &'a str,
    pub line: u32,
    pub column: u32,
    pub operation: &'a str,
    pub detail: &'a str,
}

impl FortisSiteTable {
    /// Looks up a site entry by index.
    ///
    /// Returns `None` if the table is corrupt or `index` is out of
    /// bounds. In that case the runtime reports internal error `I1002`
    /// and exits with code 101.
    ///
    /// # Safety
    ///
    /// `entries` and `text` must be properly aligned and point to data
    /// that outlives `self`. Only the code generator emits this table,
    /// embedded in the same module.
    pub unsafe fn site(&self, index: u32) -> Option<SiteView<'_>> {
        if self.magic != MAGIC
            || self.version != VERSION
            || self.entry_size as usize != size_of::<FortisSiteEntry>()
            || index >= self.count
            || self.entries.is_null()
        {
            return None;
        }
        let entry = unsafe { &*self.entries.add(index as usize) };
        let text = if self.text_len == 0 {
            &[][..]
        } else if self.text.is_null() {
            return None;
        } else {
            unsafe {
                std::slice::from_raw_parts(
                    self.text,
                    self.text_len as usize,
                )
            }
        };
        let detail_kind = entry.detail_kind;
        if detail_kind > detail::DYNAMIC {
            return None;
        }
        Some(SiteView {
            code: entry.code,
            detail_kind,
            file: part(text, entry.file_off, entry.file_len)?,
            line: entry.line,
            column: entry.column,
            operation: part(text, entry.op_off, entry.op_len)?,
            detail: if detail_kind == detail::STATIC {
                part(text, entry.detail_off, entry.detail_len)?
            } else {
                ""
            },
        })
    }
}

fn part(text: &[u8], off: u32, len: u32) -> Option<&str> {
    let start = off as usize;
    let end = start.checked_add(len as usize)?;
    std::str::from_utf8(text.get(start..end)?).ok()
}

/// Reads a single line of at most `limit` bytes without the trailing
/// newline.
///
/// Shared by both the tree interpreter and compiled code so their
/// behavior matches exactly. Oversized lines are not buffered: the
/// remainder up to the newline is read and discarded, bounding memory
/// usage while leaving the next read positioned at the next line.
pub fn read_line_from(
    input: &mut impl std::io::BufRead,
    limit: u64,
) -> Result<String, Reason> {
    let mut line: Vec<u8> = Vec::new();
    let mut any = false;
    let mut ended = false;
    while !ended {
        let used = with_chunk(input, |chunk| {
            if chunk.is_empty() {
                return None;
            }
            any = true;
            let cut = chunk.iter().position(|b| *b == b'\n');
            let part = &chunk[..cut.unwrap_or(chunk.len())];
            if line.len() as u64 <= limit.saturating_add(1) {
                if line.try_reserve(part.len()).is_err() {
                    halt("out of memory");
                }
                line.extend_from_slice(part);
            }
            ended = cut.is_some();
            Some(part.len() + usize::from(ended))
        });
        let Some(used) = used else {
            break;
        };
        input.consume(used);
    }
    if !any {
        return Err(Reason::EndOfInput);
    }
    if ended && line.last() == Some(&b'\r') {
        line.pop();
    }
    if line.len() as u64 > limit {
        return Err(Reason::LineTooLong);
    }
    String::from_utf8(line).map_err(|_| Reason::NotUtf8)
}

/// Runs `take` on the next available chunk, retrying an interrupted read.
///
/// A real read error stops the program with `I1003`; it is not the end of
/// input.
fn with_chunk<T>(
    input: &mut impl std::io::BufRead,
    mut take: impl FnMut(&[u8]) -> T,
) -> T {
    loop {
        match input.fill_buf() {
            Ok(chunk) => return take(chunk),
            Err(error)
                if error.kind() == std::io::ErrorKind::Interrupted =>
            {
                continue;
            }
            Err(_) => halt("read failed"),
        }
    }
}

/// Reads a single byte from `input`, returning `EndOfInput` at EOF.
pub fn read_byte_from(
    input: &mut impl std::io::BufRead,
) -> Result<u8, Reason> {
    let found = with_chunk(input, |chunk| chunk.first().copied());
    let Some(byte) = found else {
        return Err(Reason::EndOfInput);
    };
    input.consume(1);
    Ok(byte)
}

/// Reads a single UTF-8 scalar value, consuming the maximal valid
/// prefix of an invalid sequence per RFC 3629.
///
/// On `0xC3 0x41`, only `0xC3` is consumed and `A` remains for the
/// next read. A lone invalid byte consumes just that byte.
pub fn read_char_from(
    input: &mut impl std::io::BufRead,
) -> Result<char, Reason> {
    let first = read_byte_from(input)?;
    let len = match first {
        0x00..=0x7F => return Ok(char::from(first)),
        0xC2..=0xDF => 2,
        0xE0..=0xEF => 3,
        0xF0..=0xF4 => 4,
        _ => return Err(Reason::NotUtf8),
    };
    let mut bytes = [0u8; 4];
    bytes[0] = first;
    let mut at = 1;
    while at < len {
        let next = peek_byte(input)?;
        if next & 0xC0 != 0x80
            || (at == 1 && !second_ok(first, next))
        {
            return Err(Reason::NotUtf8);
        }
        input.consume(1);
        bytes[at] = next;
        at += 1;
    }
    let Ok(text) = std::str::from_utf8(&bytes[..len]) else {
        return Err(Reason::NotUtf8);
    };
    text.chars().next().ok_or(Reason::NotUtf8)
}

/// Peeks the next byte without consuming it; returns an error at EOF.
fn peek_byte(input: &mut impl std::io::BufRead) -> Result<u8, Reason> {
    with_chunk(input, |chunk| chunk.first().copied())
        .ok_or(Reason::NotUtf8)
}

/// Returns whether `second` is a valid continuation byte after
/// `first` under RFC 3629.
fn second_ok(first: u8, second: u8) -> bool {
    match first {
        0xE0 => (0xA0..=0xBF).contains(&second),
        0xED => (0x80..=0x9F).contains(&second),
        0xF0 => (0x90..=0xBF).contains(&second),
        0xF4 => (0x80..=0x8F).contains(&second),
        _ => true,
    }
}

/// Returns the UTF-8 scalar value starting at byte offset `at`.
///
/// Returns `None` if `at` is negative or points to a continuation byte
/// rather than a scalar boundary, matching `utf8_char_at` in the
/// runtime.
pub fn utf8_char_at(text: &str, at: i64) -> Option<char> {
    let at = usize::try_from(at).ok()?;
    if at >= text.len() || !text.is_char_boundary(at) {
        return None;
    }
    text[at..].chars().next()
}

/// Maximum input length for direct `f64` parsing; longer inputs go
/// through stack-buffered normalization.
const PARSE_DIRECT: usize = 32_768;

/// Parses a string into `f64` using the same rule across execution
/// backends.
///
/// Parses literal syntax with exact binary64 rounding. `NaN` and
/// infinity spellings are rejected as parse errors, while values
/// outside the finite range overflow. Long inputs are normalized first
/// so Rust's exponent saturation does not produce wrong results.
pub fn parse_f64_str(s: &str) -> Result<f64, Reason> {
    if s.len() <= PARSE_DIRECT {
        let plain = s.bytes().all(|b| {
            matches!(b, b'0'..=b'9' | b'+' | b'-' | b'.' | b'e' | b'E')
        });
        if !plain {
            return Err(Reason::Rejected);
        }
        let v: f64 = s.parse().map_err(|_| Reason::Rejected)?;
        return if v.is_finite() {
            Ok(v)
        } else {
            Err(Reason::ArithmeticOverflow)
        };
    }
    parse_long_f64(s)
}

/// Parses a long float literal using a stack buffer of up to 800
/// bytes.
///
/// Keeps the 768 most significant digits and appends a sticky `1` if
/// any non-zero digits follow, which suffices because midpoints between
/// adjacent binary64 values have fewer than 768 digits.
fn parse_long_f64(s: &str) -> Result<f64, Reason> {
    let bytes = s.as_bytes();
    let mut at = 0;
    let negative = match bytes.first() {
        Some(b'+') => {
            at = 1;
            false
        }
        Some(b'-') => {
            at = 1;
            true
        }
        _ => false,
    };
    let start = at;
    let mut int_digits = 0usize;
    let mut total_digits = 0usize;
    let mut first_nonzero: Option<usize> = None;
    let mut dot = false;
    while at < bytes.len() {
        match bytes[at] {
            b'0'..=b'9' => {
                if !dot {
                    int_digits += 1;
                }
                if first_nonzero.is_none() && bytes[at] != b'0' {
                    first_nonzero = Some(total_digits);
                }
                total_digits += 1;
                at += 1;
            }
            b'.' if !dot => {
                dot = true;
                at += 1;
            }
            _ => break,
        }
    }
    if total_digits == 0 {
        return Err(Reason::Rejected);
    }
    let mantissa_end = at;
    let mut exp = 0i128;
    let mut exp_negative = false;
    if at < bytes.len() && (bytes[at] == b'e' || bytes[at] == b'E') {
        at += 1;
        if at < bytes.len()
            && (bytes[at] == b'+' || bytes[at] == b'-')
        {
            exp_negative = bytes[at] == b'-';
            at += 1;
        }
        let first = at;
        let cap = s.len() as i128 + 400;
        while at < bytes.len() && bytes[at].is_ascii_digit() {
            let d = i128::from(bytes[at] - b'0');
            exp = (exp * 10 + d).min(cap);
            at += 1;
        }
        if at == first {
            return Err(Reason::Rejected);
        }
    }
    if at != bytes.len() {
        return Err(Reason::Rejected);
    }
    if exp_negative {
        exp = -exp;
    }
    let zero = if negative { -0.0 } else { 0.0 };
    let Some(p) = first_nonzero else {
        return Ok(zero);
    };
    let k = exp + int_digits as i128 - p as i128 - 1;
    if k >= 309 {
        return Err(Reason::ArithmeticOverflow);
    }
    if k <= -325 {
        return Ok(zero);
    }
    let mut stack = [0u8; 800];
    let text = normalized(
        &mut stack, bytes, start, mantissa_end, p, k, negative,
    );
    let v: f64 = text.parse().map_err(|_| Reason::Rejected)?;
    if v.is_finite() {
        Ok(v)
    } else {
        Err(Reason::ArithmeticOverflow)
    }
}

/// Formats `[sign] first.rest[1]e<k>` into the stack buffer.
#[allow(clippy::too_many_arguments)]
fn normalized<'a>(
    buf: &'a mut [u8; 800],
    bytes: &[u8],
    start: usize,
    end: usize,
    p: usize,
    k: i128,
    negative: bool,
) -> &'a str {
    let mut n = 0usize;
    macro_rules! put {
        ($b:expr) => {
            buf[n] = $b;
            n += 1;
        };
    }
    if negative {
        put!(b'-');
    }
    let mut seen = 0usize;
    let mut kept = 0usize;
    let mut sticky = false;
    for &b in &bytes[start..end] {
        if b == b'.' {
            continue;
        }
        if seen < p {
            seen += 1;
            continue;
        }
        seen += 1;
        if kept == 0 {
            put!(b);
            put!(b'.');
            kept = 1;
        } else if kept < 768 {
            put!(b);
            kept += 1;
        } else if b != b'0' {
            sticky = true;
        }
    }
    if kept == 1 {
        put!(b'0');
    }
    if sticky {
        put!(b'1');
    }
    put!(b'e');
    let mut left = k.unsigned_abs() as u32;
    if k < 0 {
        put!(b'-');
    }
    let mut digits = [0u8; 3];
    let mut count = 0;
    loop {
        digits[count] = b'0' + (left % 10) as u8;
        left /= 10;
        count += 1;
        if left == 0 {
            break;
        }
    }
    while count > 0 {
        count -= 1;
        put!(digits[count]);
    }
    unsafe { std::str::from_utf8_unchecked(&buf[..n]) }
}

#[cfg(test)]
mod read_line_tests {
    use super::*;

    fn lines(text: &[u8], limit: u64) -> Vec<Result<String, Reason>> {
        let mut input = std::io::BufReader::with_capacity(3, text);
        let mut out = Vec::new();
        loop {
            let got = read_line_from(&mut input, limit);
            let done = got == Err(Reason::EndOfInput);
            out.push(got);
            if done {
                return out;
            }
        }
    }

    #[test]
    fn the_rule_of_a_line() {
        let ok = |s: &str| Ok(s.to_string());
        let end = Err(Reason::EndOfInput);
        let long = Err(Reason::LineTooLong);
        assert_eq!(lines(b"hello\n", 64), [ok("hello"), end.clone()]);
        assert_eq!(lines(b"", 64), [end.clone()]);
        assert_eq!(lines(b"\nlast", 64), [ok(""), ok("last"), end.clone()]);
        assert_eq!(lines("Жa\n".as_bytes(), 3), [ok("Жa"), end.clone()]);
        assert_eq!(lines("Жa\n".as_bytes(), 2), [long.clone(), end.clone()]);
        assert_eq!(lines(b"line\r\n", 4), [ok("line"), end.clone()]);
        assert_eq!(lines(b"a\rb\n", 64), [ok("a\rb"), end.clone()]);
        assert_eq!(
            lines(b"too long a line\nok\n", 4),
            [long, ok("ok"), end.clone()]
        );
        assert_eq!(
            lines(b"\xff\nok\n", 64),
            [Err(Reason::NotUtf8), ok("ok"), end]
        );
    }

    #[test]
    fn the_largest_limits_do_not_overflow() {
        for limit in [i64::MAX as u64, u64::MAX] {
            let mut input = std::io::BufReader::new(&b"short\n"[..]);
            assert_eq!(
                read_line_from(&mut input, limit),
                Ok("short".to_string())
            );
        }
    }

    #[test]
    fn a_scalar_starts_only_on_its_first_byte() {
        let text = "AЖ💡\0";
        let want = [
            None,
            Some('A'),
            Some('Ж'),
            None,
            Some('💡'),
            None,
            None,
            None,
            Some('\0'),
            None,
        ];
        for (i, want) in want.iter().enumerate() {
            let at = i as i64 - 1;
            assert_eq!(utf8_char_at(text, at), *want, "смещение {at}");
        }
    }
}

#[cfg(test)]
mod io_tests {
    use super::*;

    fn reader(bytes: &[u8]) -> std::io::BufReader<&[u8]> {
        std::io::BufReader::with_capacity(1, bytes)
    }

    #[test]
    fn a_byte_is_one_and_the_end_is_the_end() {
        let mut input = reader(b"A");
        assert_eq!(read_byte_from(&mut input), Ok(b'A'));
        assert_eq!(read_byte_from(&mut input), Err(Reason::EndOfInput));
    }

    #[test]
    fn a_character_crosses_buffer_edges() {
        let mut input = reader("AЖ💡".as_bytes());
        assert_eq!(read_char_from(&mut input), Ok('A'));
        assert_eq!(read_char_from(&mut input), Ok('Ж'));
        assert_eq!(read_char_from(&mut input), Ok('💡'));
        assert_eq!(read_char_from(&mut input), Err(Reason::EndOfInput));
    }

    #[test]
    fn a_bad_continuation_stays_in_the_stream() {
        let mut input = reader(&[0xC3, b'A']);
        assert_eq!(read_char_from(&mut input), Err(Reason::NotUtf8));
        assert_eq!(read_byte_from(&mut input), Ok(b'A'));
    }

    #[test]
    fn a_lone_bad_byte_is_eaten_alone() {
        let mut input = reader(&[0x96, b'A']);
        assert_eq!(read_char_from(&mut input), Err(Reason::NotUtf8));
        assert_eq!(read_byte_from(&mut input), Ok(b'A'));
    }

    #[test]
    fn a_truncated_sequence_eats_its_prefix() {
        let mut input = reader(&[0xE2, 0x82]);
        assert_eq!(read_char_from(&mut input), Err(Reason::NotUtf8));
        assert_eq!(read_byte_from(&mut input), Err(Reason::EndOfInput));
    }

    #[test]
    fn a_forbidden_second_byte_leaves_the_tail() {
        let mut input = reader(&[0xED, 0xA0, 0x80]);
        assert_eq!(read_char_from(&mut input), Err(Reason::NotUtf8));
        assert_eq!(read_byte_from(&mut input), Ok(0xA0));
    }

    struct InterruptedOnce {
        bytes: &'static [u8],
        at: usize,
        first: bool,
    }

    impl std::io::Read for InterruptedOnce {
        fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
            if !self.first {
                self.first = true;
                return Err(std::io::Error::from(
                    std::io::ErrorKind::Interrupted,
                ));
            }
            let take = buf.len().min(self.bytes.len() - self.at);
            buf[..take]
                .copy_from_slice(&self.bytes[self.at..self.at + take]);
            self.at += take;
            Ok(take)
        }
    }

    impl std::io::BufRead for InterruptedOnce {
        fn fill_buf(&mut self) -> std::io::Result<&[u8]> {
            if !self.first {
                self.first = true;
                return Err(std::io::Error::from(
                    std::io::ErrorKind::Interrupted,
                ));
            }
            Ok(&self.bytes[self.at..])
        }

        fn consume(&mut self, amount: usize) {
            self.at += amount;
        }
    }

    #[test]
    fn an_interrupted_read_is_retried() {
        let mut input = InterruptedOnce {
            bytes: b"line\nA",
            at: 0,
            first: false,
        };
        assert_eq!(
            read_line_from(&mut input, 8),
            Ok("line".to_string())
        );
        assert_eq!(read_byte_from(&mut input), Ok(b'A'));
    }
}

#[cfg(test)]
mod parse_float_tests {
    use super::*;

    #[test]
    fn short_and_long_forms_give_one_answer() {
        assert_eq!(parse_f64_str("1.5"), Ok(1.5));
        assert_eq!(parse_f64_str("-0"), Ok(-0.0));
        assert_eq!(parse_f64_str("-1e-400"), Ok(-0.0));
        assert_eq!(
            parse_f64_str("1e309"),
            Err(Reason::ArithmeticOverflow)
        );
        assert_eq!(parse_f64_str(""), Err(Reason::Rejected));
        assert_eq!(parse_f64_str("1e"), Err(Reason::Rejected));
        assert_eq!(parse_f64_str("0x10"), Err(Reason::Rejected));
    }

    #[test]
    fn the_long_path_keeps_the_value() {
        let mut text = String::from("1");
        text.push_str(&"0".repeat(700_000));
        text.push_str("e-700000");
        assert_eq!(parse_f64_str(&text), Ok(1.0));
        let mut tail = String::from("0.");
        tail.push_str(&"0".repeat(40_000));
        tail.push_str("1e40000");
        assert_eq!(parse_f64_str(&tail), Ok(0.1));
        let mut huge = String::from("1");
        huge.push_str(&"0".repeat(700_000));
        huge.push_str("e700000");
        assert_eq!(
            parse_f64_str(&huge),
            Err(Reason::ArithmeticOverflow)
        );
    }

    #[test]
    fn halves_round_to_even() {
        let up = parse_f64_str("9007199254740993").unwrap();
        let down = parse_f64_str("9007199254740995").unwrap();
        assert_eq!(up.to_bits(), 9007199254740992f64.to_bits());
        assert_eq!(down.to_bits(), 9007199254740996f64.to_bits());
    }

    #[test]
    fn names_are_not_numbers() {
        for text in ["NaN", "inf", "-inf", "Infinity"] {
            assert_eq!(parse_f64_str(text), Err(Reason::Rejected));
        }
    }

    #[test]
    fn the_sticky_digit_decides_at_the_768th() {
        let mid =
            "1.00000000000000011102230246251565404236316680908203125";
        let zeros = "0".repeat(40_000);
        let exact = format!("{mid}{zeros}");
        assert_eq!(parse_f64_str(&exact).unwrap().to_bits(), 1.0f64.to_bits());
        let above = format!("{mid}{zeros}1");
        let next = 1.0f64 + 2.0f64.powi(-52);
        assert_eq!(parse_f64_str(&above).unwrap().to_bits(), next.to_bits());
    }
}
