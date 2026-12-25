//! Source site table mapping runtime check indices to source locations.
//!
//! Generated machine code checks sit next to each operation but must
//! report failures using file, line, column, and snippet. Rather than
//! embedding strings per check, trap calls carry a compact table index.

use std::borrow::Cow;
use std::collections::HashMap;

use fortis_trap::Reason;

/// Check site emitted by type checking: operation span and reason.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Planned {
    pub at: (u32, u32, u32),
    pub reason: Reason,
    /// Structured diagnostic text when the source snippet alone is insufficient.
    pub said: Option<Vec<fortis_trap::Part>>,
}

/// Source file name and text visible to code generation.
/// Combined with `Site` (one entry) and `Sites` (indexed lookup table).
pub struct FileText<'a> {
    pub id: u32,
    pub name: &'a str,
    pub source: &'a str,
}

/// Single runtime trap or emptiness site entry.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Site<'a> {
    /// File name displayed in diagnostics.
    pub file: &'a str,
    pub line: u32,
    pub column: u32,
    /// Source snippet of the operation (or contract condition).
    pub operation: Cow<'a, str>,
    pub reason: Reason,
}

/// Site table covering all generated function bodies.
#[derive(Debug, Default)]
pub struct Sites<'a> {
    entries: Vec<Site<'a>>,
    keys: HashMap<(u32, u32, u32, u16), u32>,
}

impl<'a> Sites<'a> {
    /// Builds the table in the exact same order as the interpreter so causes
    /// and traps identify the same site with the same index.
    pub fn planned(
        planned: &[Planned],
        files: &'a [FileText<'a>],
    ) -> Sites<'a> {
        let mut sites = Sites::default();
        for place in planned {
            let (file_id, start, end) = place.at;
            let file = files.iter().find(|f| f.id == file_id);
            let range = start as usize..end as usize;
            let operation = match &place.said {
                Some(parts) => Cow::Owned(fortis_trap::said_text(parts, |id| {
                    let found = files.iter().find(|f| f.id == id);
                    found.map(|f| f.source)
                })),
                None => Cow::Borrowed(
                    file.and_then(|f| f.source.get(range)).unwrap_or(""),
                ),
            };
            let (line, column) = file
                .map(|f| line_col(f.source, start))
                .unwrap_or((0, 0));
            sites.push(
                Site {
                    file: file.map(|f| f.name).unwrap_or(""),
                    line,
                    column,
                    operation,
                    reason: place.reason,
                },
                file_id,
                start,
                end,
            );
        }
        sites
    }

    fn push(
        &mut self,
        site: Site<'a>,
        file: u32,
        start: u32,
        end: u32,
    ) {
        let key = (file, start, end, site.reason.code());
        if self.keys.contains_key(&key) {
            return;
        }
        let index = self.entries.len() as u32;
        self.keys.insert(key, index);
        self.entries.push(site);
    }

    /// Looks up the table index for `(file, start, end)` and `reason`.
    pub fn index_of(
        &self,
        file: u32,
        start: u32,
        end: u32,
        reason: Reason,
    ) -> Option<u32> {
        self.keys
            .get(&(file, start, end, reason.code()))
            .copied()
    }

    pub fn entries(&self) -> &[Site<'a>] {
        &self.entries
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

/// Computes 1-based `(line, column)` from a byte offset.
///
/// Columns count Unicode scalar values rather than bytes. Out-of-boundary
/// offsets are backed up to a UTF-8 char boundary instead of panicking.
fn line_col(source: &str, offset: u32) -> (u32, u32) {
    let mut offset = offset.min(source.len() as u32) as usize;
    while offset > 0 && !source.is_char_boundary(offset) {
        offset -= 1;
    }
    let before = &source[..offset];
    let breaks = before.bytes().filter(|b| *b == b'\n').count();
    let line = breaks as u32 + 1;
    let start = before.rfind('\n').map(|at| at + 1).unwrap_or(0);
    let column = source[start..offset].chars().count() as u32 + 1;
    (line, column)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_column_is_counted_in_characters() {
        assert_eq!(line_col("привет x", 13), (1, 8));
        assert_eq!(line_col("a\nпривет", 4), (2, 2));
        assert_eq!(line_col("a\nпривет", 6), (2, 3));
    }

    #[test]
    fn an_offset_inside_a_letter_moves_back() {
        assert_eq!(line_col("привет", 1), (1, 1));
        assert_eq!(line_col("привет", 3), (1, 2));
    }

}
