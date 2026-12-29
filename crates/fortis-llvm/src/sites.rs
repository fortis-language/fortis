//! Emits the runtime's repr(C) site table in checker index order.

use std::mem::size_of;

use fortis_diagnostics::SourceFile;
use fortis_graph::{Site, SiteTable};
use fortis_trap::{FortisSiteEntry, FortisSiteTable, MAGIC, NAMED_FAULT, Reason, VERSION, detail};

use crate::Error;
use crate::writer::{LlvmWriter, byte_literal};

const ENTRY_TY: &str = "{ i16, i8, i8, i32, i32, i32, i32, i32, i32, i32, i32 }";
const TABLE_TY: &str = "{ i32, i16, i16, i32, i32, ptr, ptr }";
const _: () = {
    assert!(size_of::<FortisSiteEntry>() == 36);
    assert!(size_of::<FortisSiteTable>() == 32 || size_of::<usize>() != 8);
};

fn count(n: usize) -> Result<u32, Error> {
    u32::try_from(n).map_err(|_| Error::new("runtime site table exceeds 32-bit geometry"))
}

fn append(pool: &mut Vec<u8>, text: &str) -> Result<(u32, u32), Error> {
    let offset = count(pool.len())?;
    let len = count(text.len())?;
    offset.checked_add(len).ok_or_else(|| Error::new("runtime site text exceeds 32-bit geometry"))?;
    pool.extend_from_slice(text.as_bytes());
    Ok((offset, len))
}

/// Text of the operation at a site, or its structured explanation.
pub(crate) fn operation(site: &Site, files: &[SourceFile]) -> String {
    let source = |id| files.iter().find(|file| file.id == id).map(|file| file.src.as_str());
    let (id, start, end) = site.at;
    match &site.said {
        Some(parts) => fortis_trap::said_text(parts, source),
        None => source(id).and_then(|src| src.get(start as usize..end as usize)).unwrap_or("").to_string(),
    }
}

/// Emits the text pool, entry array, and header consumed by the trap runtime.
pub fn emit(writer: &mut LlvmWriter, sites: &SiteTable, files: &[SourceFile]) -> Result<(), Error> {
    let mut text = Vec::new();
    let mut entries = Vec::new();
    for site in sites.entries() {
        let (id, start, _) = site.at;
        let file = files.iter().find(|file| file.id == id);
        let (file_off, file_len) = append(&mut text, file.map_or("", |file| &file.name))?;
        let (line, column) = file.map_or((0, 0), |file| file.line_col(start));
        let operation = operation(site, files);
        let (op_off, op_len) = append(&mut text, &operation)?;
        let (detail_kind, code) = match site.reason {
            Some(Reason::IndexOutOfBounds) => (detail::PAIR, Reason::IndexOutOfBounds.code()),
            Some(Reason::ExpectationFailed) => (detail::DYNAMIC, Reason::ExpectationFailed.code()),
            Some(Reason::ArenaExhausted) => (detail::DYNAMIC, Reason::ArenaExhausted.code()),
            Some(reason) => (detail::NONE, reason.code()),
            None => (detail::NONE, NAMED_FAULT),
        };
        entries.push(format!(
            "{ENTRY_TY} {{ i16 {code}, i8 {detail_kind}, i8 0, i32 {file_off}, i32 {file_len}, i32 {line}, i32 {column}, i32 {op_off}, i32 {op_len}, i32 0, i32 0 }}"
        ));
    }
    let len = count(text.len())?;
    let entries_len = count(entries.len())?;
    let entry_size = size_of::<FortisSiteEntry>();
    writer.line(format_args!(
        "@fortis_site_text = private constant [{len} x i8] {}", byte_literal(&text)
    ));
    writer.line(format_args!(
        "@fortis_site_entries = private constant [{entries_len} x {ENTRY_TY}] [{}], align 4",
        entries.join(",\n  ")
    ));
    writer.line(format_args!(
        "@fortis_site_table = private constant {TABLE_TY} {{ i32 {MAGIC}, i16 {VERSION}, i16 {entry_size}, i32 {entries_len}, i32 {len}, ptr @fortis_site_entries, ptr @fortis_site_text }}, align 8\n"
    ));
    Ok(())
}
