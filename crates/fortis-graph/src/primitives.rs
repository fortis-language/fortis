//! Standard library primitives: a single table for the whole checker.
//!
//! Primitives are operations that cannot be written in Fortis itself. Only
//! the standard library invokes them, and this table is the single source of
//! their signatures, argument ownership modes, return types, causes, and costs.

use fortis_trap::Reason;

use crate::{IntWidth, Ty};

/// Signature of a built-in operation, one expected type per argument slot.
///
/// An argument count alone would not check types, letting `Resource::bytes("three")`
/// pass checking and fail at runtime where execution expects a narrower
/// type than checking proved.
pub type Builtin = Vec<Ty>;

/// How a primitive uses an argument.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ArgMode {
    /// Borrows the argument in place; ownership stays with the caller.
    Read,
    /// Consumes the argument; the caller no longer owns it after the call.
    Give,
}

/// Heap allocation performed by a primitive.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PrimAlloc {
    /// Allocates a string: `8 + len` bytes on the heap.
    String,
}

/// Metadata for a single standard library primitive.
pub struct StdPrimitive {
    pub name: &'static str,
    pub public_hint: &'static str,
    pub params: fn() -> Builtin,
    pub arg_modes: &'static [ArgMode],
    pub result: fn() -> Ty,
    pub reasons: &'static [Reason],
    pub io: bool,
    /// Reads the clock.
    pub time: bool,
    /// Nondeterministic operation (e.g. identifier or counter generation).
    pub nondet: bool,
    pub alloc: Option<PrimAlloc>,
}

fn int() -> Ty {
    Ty::Int(IntWidth::signed(64))
}

fn byte() -> Ty {
    Ty::Int(IntWidth::unsigned(8))
}

fn optional(ty: Ty) -> Ty {
    Ty::optional(ty)
}

fn text_ref() -> Ty {
    Ty::Ref(Box::new(Ty::Str))
}

fn one_text_value() -> Builtin {
    vec![Ty::Text]
}

fn level_and_text() -> Builtin {
    vec![int(), Ty::Text]
}

fn read_line_params() -> Builtin {
    vec![Ty::Resource]
}

fn read_line_result() -> Ty {
    optional(optional(Ty::Str))
}

fn one_text() -> Builtin {
    vec![text_ref()]
}

fn text_and_at() -> Builtin {
    vec![text_ref(), int()]
}

fn byte_len_result() -> Ty {
    int()
}

fn byte_at_result() -> Ty {
    optional(byte())
}

fn char_at_result() -> Ty {
    optional(Ty::Char)
}

fn bytes() -> Builtin {
    vec![Ty::List(Box::new(byte()))]
}

fn from_bytes_result() -> Ty {
    optional(Ty::Str)
}

fn two_floats() -> Builtin {
    vec![Ty::Float(64), Ty::Float(64)]
}

fn float() -> Ty {
    Ty::Float(64)
}

fn one_float() -> Builtin {
    vec![Ty::Float(64)]
}

fn parse_f64_result() -> Ty {
    optional(Ty::Float(64))
}

fn no_params() -> Builtin {
    Vec::new()
}

fn byte_result() -> Ty {
    optional(byte())
}

fn stale_handle_result() -> Ty {
    optional(Ty::Bool)
}

fn char_result() -> Ty {
    optional(optional(Ty::Char))
}

fn unit_result() -> Ty {
    Ty::Unit
}

fn unsigned64() -> Ty {
    Ty::Int(IntWidth::unsigned(64))
}

fn one_resource() -> Builtin {
    vec![Ty::Resource]
}

pub static STD_PRIMITIVES: [StdPrimitive; 19] = [
    StdPrimitive {
        name: "fortis_print",
        public_hint: "std::io::print(...)",
        params: one_text_value,
        arg_modes: &[ArgMode::Read],
        result: unit_result,
        reasons: &[],
        io: true,
        time: false,
        alloc: None,
        nondet: false,
    },
    StdPrimitive {
        name: "fortis_write",
        public_hint: "std::io::write(...)",
        params: one_text_value,
        arg_modes: &[ArgMode::Read],
        result: unit_result,
        reasons: &[],
        io: true,
        time: false,
        alloc: None,
        nondet: false,
    },
    StdPrimitive {
        name: "fortis_print_error",
        public_hint: "std::io::print_error(...)",
        params: one_text_value,
        arg_modes: &[ArgMode::Read],
        result: unit_result,
        reasons: &[],
        io: true,
        time: false,
        alloc: None,
        nondet: false,
    },
    StdPrimitive {
        name: "fortis_write_error",
        public_hint: "std::io::write_error(...)",
        params: one_text_value,
        arg_modes: &[ArgMode::Read],
        result: unit_result,
        reasons: &[],
        io: true,
        time: false,
        alloc: None,
        nondet: false,
    },
    StdPrimitive {
        name: "fortis_debug",
        public_hint: "std::io::debug(...)",
        params: one_text_value,
        arg_modes: &[ArgMode::Read],
        result: unit_result,
        reasons: &[],
        io: true,
        time: false,
        alloc: None,
        nondet: false,
    },
    StdPrimitive {
        name: "fortis_log",
        public_hint: "std::log::...",
        params: level_and_text,
        arg_modes: &[ArgMode::Read, ArgMode::Read],
        result: unit_result,
        reasons: &[],
        io: true,
        time: true,
        alloc: None,
        nondet: false,
    },
    StdPrimitive {
        name: "fortis_read_line",
        public_hint: "std::io::line(...)",
        params: read_line_params,
        arg_modes: &[ArgMode::Read],
        result: read_line_result,
        reasons: &[
            Reason::EndOfInput,
            Reason::LineTooLong,
            Reason::NotUtf8,
        ],
        io: true,
        time: false,
        alloc: Some(PrimAlloc::String),
        nondet: false,
    },
    StdPrimitive {
        name: "fortis_utf8_byte_len",
        public_hint: "std::text::byte_len(...)",
        params: one_text,
        arg_modes: &[ArgMode::Read],
        result: byte_len_result,
        reasons: &[],
        io: false,
        time: false,
        alloc: None,
        nondet: false,
    },
    StdPrimitive {
        name: "fortis_utf8_byte_at",
        public_hint: "std::text::byte_at(...)",
        params: text_and_at,
        arg_modes: &[ArgMode::Read, ArgMode::Read],
        result: byte_at_result,
        reasons: &[Reason::IndexOutOfBounds],
        io: false,
        time: false,
        alloc: None,
        nondet: false,
    },
    StdPrimitive {
        name: "fortis_utf8_char_at",
        public_hint: "std::text::char_at(...)",
        params: text_and_at,
        arg_modes: &[ArgMode::Read, ArgMode::Read],
        result: char_at_result,
        reasons: &[Reason::IndexOutOfBounds],
        io: false,
        time: false,
        alloc: None,
        nondet: false,
    },
    StdPrimitive {
        name: "fortis_utf8_from_bytes",
        public_hint: "std::text::from_bytes(...)",
        params: bytes,
        arg_modes: &[ArgMode::Give],
        result: from_bytes_result,
        reasons: &[Reason::NotUtf8],
        io: false,
        time: false,
        alloc: Some(PrimAlloc::String),
        nondet: false,
    },
    StdPrimitive {
        name: "fortis_ieee_div_f64",
        public_hint: "std::math::div_f64(...)",
        params: two_floats,
        arg_modes: &[ArgMode::Read, ArgMode::Read],
        result: float,
        reasons: &[],
        io: false,
        time: false,
        alloc: None,
        nondet: false,
    },
    StdPrimitive {
        name: "fortis_ieee_sqrt_f64",
        public_hint: "std::math::sqrt_f64(...)",
        params: one_float,
        arg_modes: &[ArgMode::Read],
        result: float,
        reasons: &[],
        io: false,
        time: false,
        alloc: None,
        nondet: false,
    },
    StdPrimitive {
        name: "fortis_parse_f64",
        public_hint: "std::parse::float(...)",
        params: one_text,
        arg_modes: &[ArgMode::Read],
        result: parse_f64_result,
        reasons: &[Reason::ArithmeticOverflow, Reason::Rejected],
        io: false,
        time: false,
        alloc: None,
        nondet: false,
    },
    StdPrimitive {
        name: "fortis_stdin_byte",
        public_hint: "std::io::byte()",
        params: no_params,
        arg_modes: &[],
        result: byte_result,
        reasons: &[Reason::EndOfInput],
        io: true,
        time: false,
        alloc: None,
        nondet: false,
    },
    StdPrimitive {
        name: "fortis_stdin_char",
        public_hint: "std::io::char()",
        params: no_params,
        arg_modes: &[],
        result: char_result,
        reasons: &[Reason::EndOfInput, Reason::NotUtf8],
        io: true,
        time: false,
        alloc: None,
        nondet: false,
    },
    StdPrimitive {
        name: "fortis_resource_bytes",
        public_hint: "Resource::bytes(...)",
        params: one_resource,
        arg_modes: &[ArgMode::Read],
        result: int,
        reasons: &[],
        io: false,
        time: false,
        alloc: None,
        nondet: false,
    },
    StdPrimitive {
        name: "fortis_pool_next_id",
        public_hint: "std::pool::Pool()",
        params: no_params,
        arg_modes: &[],
        result: unsigned64,
        reasons: &[],
        io: false,
        time: false,
        alloc: None,
        nondet: true,
    },
    StdPrimitive {
        name: "fortis_stale_handle",
        public_hint: "std::pool",
        params: no_params,
        arg_modes: &[],
        result: stale_handle_result,
        reasons: &[Reason::StaleHandle],
        io: false,
        time: false,
        alloc: None,
        nondet: false,
    },
];

/// Looks up a primitive by name.
pub fn primitive(name: &str) -> Option<&'static StdPrimitive> {
    STD_PRIMITIVES.iter().find(|p| p.name == name)
}

/// Reports whether `callee` is a built-in constructor taking `argc` arguments.
/// With `None` the argument count is not checked.
pub fn builtin_constructor(callee: &str, argc: Option<usize>) -> bool {
    let expected = match callee {
        "Map" | "TreeMap" => 0,
        "Map::with_seed" | "Resource::bytes" => 1,
        _ => return false,
    };
    argc.is_none_or(|n| n == expected)
}

/// Reports whether argument `idx` is borrowed in place.
///
/// Built-in constructors and primitives marked `ArgMode::Read` borrow;
/// ordinary functions and primitives marked `ArgMode::Give` take ownership.
pub fn builtin_reads(callee: &str, idx: usize) -> bool {
    if builtin_constructor(callee, None) {
        return true;
    }
    primitive(callee).is_some_and(|p| {
        p.arg_modes.get(idx) == Some(&ArgMode::Read)
    })
}

/// Reports whether the primitive performs external I/O.
pub fn is_io_primitive(callee: &str) -> bool {
    primitive(callee).is_some_and(|p| p.io)
}

/// Reports whether the primitive reads the clock.
pub fn is_time_primitive(callee: &str) -> bool {
    primitive(callee).is_some_and(|p| p.time)
}

/// Reports whether the primitive is nondeterministic.
pub fn is_nondet_primitive(callee: &str) -> bool {
    primitive(callee).is_some_and(|p| p.nondet)
}

/// Reports whether the primitive is pure (no I/O, no nondeterminism, no heap allocation).
pub fn is_pure_primitive(callee: &str) -> bool {
    primitive(callee)
        .is_some_and(|p| !p.io && !p.nondet && p.alloc.is_none())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_table_keeps_ownership_and_effects_apart() {
        assert_eq!(STD_PRIMITIVES.len(), 19);
        assert!(is_time_primitive("fortis_log"));
        assert!(!is_time_primitive("fortis_print"));
        assert!(is_io_primitive("fortis_print"));
        assert!(is_io_primitive("fortis_debug"));
        assert!(builtin_reads("Resource::bytes", 0));
        assert!(builtin_reads("Map::with_seed", 0));
        assert!(builtin_reads("fortis_read_line", 0));
        assert!(!builtin_reads("fortis_utf8_from_bytes", 0));
        assert!(builtin_reads("fortis_utf8_byte_at", 1));
        assert!(builtin_reads("fortis_ieee_div_f64", 1));
        assert!(builtin_reads("fortis_parse_f64", 0));
        assert!(builtin_reads("fortis_resource_bytes", 0));
        assert!(is_io_primitive("fortis_read_line"));
        assert!(is_io_primitive("fortis_stdin_byte"));
        assert!(is_io_primitive("fortis_stdin_char"));
        assert!(!is_io_primitive("fortis_utf8_byte_len"));
        assert!(!is_io_primitive("fortis_resource_bytes"));
        assert!(!is_io_primitive("fortis_ieee_sqrt_f64"));
        assert!(is_pure_primitive("fortis_utf8_char_at"));
        assert!(is_pure_primitive("fortis_parse_f64"));
        assert!(is_pure_primitive("fortis_resource_bytes"));
        assert!(!is_pure_primitive("fortis_pool_next_id"));
        assert!(is_nondet_primitive("fortis_pool_next_id"));
        assert!(!is_nondet_primitive("fortis_stale_handle"));
        assert!(is_pure_primitive("fortis_stale_handle"));
        assert!(!is_pure_primitive("fortis_utf8_from_bytes"));
        assert!(primitive("no_such").is_none());
    }
}
