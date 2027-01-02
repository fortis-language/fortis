//! Fortis runtime declarations and the native entry point.

use crate::writer::LlvmWriter;

/// Maximum number of active Fortis frames, including the entry frame.
pub const CALL_DEPTH: u32 = 120;

const DECLARATIONS: &str = "declare ptr @fortis_alloc(i64)
declare void @fortis_free(ptr)
declare void @fortis_trap(i32, ptr, i64, i64) noreturn nomerge
declare void @fortis_trap_because(i32, ptr, i64, i64, i64) noreturn nomerge
declare void @fortis_write_int(i64)
declare void @fortis_write_text(ptr)
declare void @fortis_float_text(double, ptr)
declare double @fortis_decimal_to_f64(i64, i64, i32, i32)
declare i64 @fortis_hash(i64, ptr, i64) memory(argmem: read)
declare ptr @fortis_read_line(i64, ptr)
declare i32 @fortis_utf8_char_at(ptr, i64)
declare ptr @fortis_utf8_from_bytes(ptr, i64)
declare i32 @fortis_parse_f64(ptr, ptr)
declare i32 @fortis_read_byte()
declare i32 @fortis_read_char(ptr)
declare i32 @fortis_line_open(ptr, i32, ptr)
declare void @fortis_line_put(ptr, ptr)
declare void @fortis_line_close(ptr)
declare void @fortis_log_init()
declare i64 @fortis_cell_open(ptr)
declare ptr @fortis_cell_get(i64)
declare ptr @fortis_cell_close(i64)
declare i64 @fortis_tree_find(ptr, ptr, i64, ptr)
declare ptr @fortis_tree_at(ptr, i64, i64)
declare ptr @fortis_tree_insert(ptr, i64, i64)
declare void @fortis_tree_remove(ptr, i64, i64)
declare void @fortis_tree_free(ptr)
declare i64 @fortis_sort_next(ptr, ptr, i64, i64, i64, i1)
declare void @fortis_finish()
declare void @fortis_enter(ptr)

@fortis_depth = internal global i32 0, align 4";

pub fn declare(writer: &mut LlvmWriter) {
    writer.line(format_args!("{DECLARATIONS}\n"));
}

pub(crate) fn entry(
    writer: &mut LlvmWriter,
    dbg: (u32, u32),
    log: bool,
) {
    let (scope, location) = dbg;
    let log = if log {
        "  call void @fortis_log_init()\n"
    } else {
        ""
    };
    writer.line(format_args!(
        "define internal void @fortis_program() !dbg !{scope} {{\nentry:\n  store i32 1, ptr @fortis_depth, align 4\n{log}  call void @fortis_main(), !dbg !{location}\n  call void @fortis_finish()\n  ret void\n}}\n\ndefine i32 @main() {{\nentry:\n  call void @fortis_enter(ptr @fortis_program)\n  ret i32 0\n}}"
    ));
}
