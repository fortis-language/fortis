use std::collections::BTreeMap;

use fortis_diagnostics::{SourceFile, Span};
use fortis_trap::{Part, Reason};

/// A program site that may produce emptiness or a trap: operation span and reason.
///
/// `reason` is `None` for a named fault, whose site carries its display name
/// in `said` instead.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Site {
    pub at: (u32, u32, u32),
    pub reason: Option<Reason>,
    /// Structured reason text when the operation slice alone does not explain
    /// why a value is absent (e.g., failed `v > 0` or `requires ...` on `half`).
    pub said: Option<Vec<Part>>,
}

/// Table of emptiness and trap sites for a program.
///
/// Indices are assigned in traversal order, and each `(span, reason)` pair
/// receives a single index even if checked multiple times (such as generic bodies).
#[derive(Debug, Clone)]
pub struct SiteTable {
    entries: Vec<Site>,
    keys: BTreeMap<(Span, u16), u32>,
    /// Resolved source locations: file name, line number, and operation text.
    /// Empty until source files are provided via `locate`.
    places: Vec<(String, u32, String)>,
    /// Source files supplied to `locate`, kept for spans outside the table.
    files: Vec<SourceFile>,
    limit: usize,
    overflow: Option<Span>,
}

impl Default for SiteTable {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            keys: BTreeMap::new(),
            places: Vec::new(),
            files: Vec::new(),
            limit: fortis_trap::MAX_SITES,
            overflow: None,
        }
    }
}

impl SiteTable {
    /// Sets the maximum number of sites, for exercising E9014 in tests.
    pub fn set_limit(&mut self, limit: usize) {
        self.limit = limit;
    }

    /// Returns the span of the first site beyond the limit, if any.
    pub fn overflow(&self) -> Option<Span> {
        self.overflow
    }

    /// Records a site and returns its index.
    pub fn note(&mut self, at: Span, reason: Reason) -> u32 {
        let key = (at, reason.code());
        if let Some(index) = self.keys.get(&key) {
            return *index;
        }
        if self.entries.len() >= self.limit && self.overflow.is_none() {
            self.overflow = Some(at);
        }
        let index = self.entries.len() as u32;
        self.keys.insert(key, index);
        self.entries.push(Site {
            at: (at.file, at.start, at.end),
            reason: Some(reason),
            said: None,
        });
        index
    }

    /// Records where a named fault is born; `name` is what `{~}` prints.
    pub fn note_fault(&mut self, at: Span, name: String) -> u32 {
        let key = (at, fortis_trap::NAMED_FAULT);
        if let Some(index) = self.keys.get(&key) {
            return *index;
        }
        if self.entries.len() >= self.limit && self.overflow.is_none() {
            self.overflow = Some(at);
        }
        let index = self.entries.len() as u32;
        self.keys.insert(key, index);
        self.entries.push(Site {
            at: (at.file, at.start, at.end),
            reason: None,
            said: Some(vec![Part::Word(name)]),
        });
        index
    }

    /// Records a site with structured reason parts for its diagnostic message.
    pub fn note_said(&mut self, at: Span, reason: Reason, said: Vec<Part>) {
        let index = self.note(at, reason);
        self.entries[index as usize].said = Some(said);
    }

    /// Returns the index of a previously recorded `(span, reason)` site.
    pub fn index_of(&self, at: Span, reason: Reason) -> Option<u32> {
        self.keys.get(&(at, reason.code())).copied()
    }

    /// Returns the first site recorded at this source location.
    pub fn first_at(&self, at: Span) -> Option<u32> {
        self.keys.range((at, u16::MIN)..=(at, u16::MAX))
            .map(|(_, &index)| index)
            .min()
    }

    pub fn entries(&self) -> &[Site] {
        &self.entries
    }

    /// Text of a located site: its structured `said` text when present,
    /// otherwise the operation snippet.
    pub fn text(&self, index: u32) -> Option<&str> {
        self.places
            .get(index as usize)
            .map(|(_, _, text)| text.as_str())
    }

    /// Populates file names, line numbers, and source snippets for recorded sites.
    /// The checker does not retain source files; callers supply them here.
    pub fn locate(&mut self, files: &[SourceFile]) {
        self.files = files.to_vec();
        self.places = self
            .entries
            .iter()
            .map(|site| {
                let (file, start, end) = site.at;
                let found = files.iter().find(|f| f.id == file);
                let Some(f) = found else {
                    return Default::default();
                };
                let text = match &site.said {
                    Some(parts) => fortis_trap::said_text(parts, |id| {
                        let found = files.iter().find(|f| f.id == id);
                        found.map(|f| f.src.as_str())
                    }),
                    None => f
                        .src
                        .get(start as usize..end as usize)
                        .unwrap_or("")
                        .to_string(),
                };
                let line = f.line_col(start).0;
                (f.name.clone(), line, text)
            })
            .collect();
    }

    /// File and 1-based line of a source span, as `file:line`.
    pub fn place_of(&self, at: Span) -> Option<String> {
        let file = self.files.iter().find(|f| f.id == at.file)?;
        Some(format!("{}:{}", file.name, file.line_col(at.start).0))
    }

    /// Formats a trap cause as text (for example, `R1012 Rejected: n > 0 - shop.ft:3`).
    ///
    /// If the site was not located, formats a placeholder word rather than inventing a location.
    pub fn show(&self, cause: fortis_trap::Cause) -> String {
        let mut said = if cause.is_named() {
            match self.places.get(cause.site() as usize) {
                Some((file, line, text)) if !file.is_empty() => {
                    fortis_trap::fault_line(text, file, *line)
                }
                _ => "a fault at an unknown place".to_string(),
            }
        } else {
            let Some(reason) = cause.reason() else {
                return format!("R{} unknown reason", cause.code());
            };
            match self.places.get(cause.site() as usize) {
                Some((file, line, text)) if !file.is_empty() => {
                    fortis_trap::cause_line(reason, text, file, *line)
                }
                _ => format!("{} at an unknown place", reason.label()),
            }
        };
        let got = cause.received().and_then(|r| self.places.get(r as usize));
        if let Some((file, line, _)) = got {
            said.push_str(&fortis_trap::received_line(file, *line));
        }
        said
    }
}
