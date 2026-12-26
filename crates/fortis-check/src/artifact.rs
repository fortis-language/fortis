use super::*;

/// Complete result of checking: name resolution and expression types.
///
/// Built once and shared by execution, constant evaluation, cost analysis,
/// ownership checking, and codegen so every pass agrees on a single check.
#[derive(Debug, Clone)]
pub struct CheckArtifact {
    pub resolution: Resolution,
    pub types: Types,
    /// Sites where a value is wrapped into `~T` by one layer: value span
    /// mapped to the target optional type.
    pub injections: Types,
    /// Sites where emptiness or traps can occur. Each site's index is its row
    /// here, shared identically by the interpreter and native codegen.
    pub sites: SiteTable,
    /// Substituted type parameters at generic function calls, constructors,
    /// and methods on generic types: call span mapped to callee name and
    /// `(param, type)` pairs in declaration order.
    pub instances: Instances,
    /// Signatures of nested functions (parameters and return type) keyed by name span.
    /// Their module-level symbol names are assigned during lifting.
    pub nested: HashMap<(u32, u32, u32), (Vec<Ty>, Option<Ty>)>,
}

/// Type-parameter bindings recorded at generic call sites.
///
/// A generic body is checked once with `T` as a placeholder. Native codegen
/// needs concrete types, which are known only at call sites where checking
/// inferred them. Recording them avoids re-inferring and drifting apart.
pub type Instances =
    HashMap<(u32, u32, u32), (String, Vec<(String, Ty)>)>;

/// Side notes collected during the checker walk.
#[derive(Debug, Clone, Default)]
pub struct Notes {
    /// `.or_stop` calls with computed messages, evaluated only on the empty path.
    pub lazy_stops: BTreeSet<(u32, u32, u32)>,
    /// Match-arm spans where `{~}` displays the active failure reason.
    pub shown: BTreeSet<(u32, u32, u32)>,
    /// Patterns `v as T` inside `~...` matches: type span and the number of outer layers peeled.
    pub peels: Vec<((u32, u32, u32), usize)>,
    pub injections: Types,
    pub sites: SiteTable,
    pub instances: Instances,
    /// Effect parameter `(E)` substitutions on call edges, keyed by call span.
    pub subst: HashMap<(u32, u32, u32), EffectSubst>,
    /// Reset statements `place~;` that write emptiness into a mutable optional place.
    pub resets: BTreeSet<(u32, u32, u32)>,
    /// Struct-literal fields written without a value (`next~`), mapped to their
    /// descriptive owner label (e.g. `next` on `Node`).
    pub unset: BTreeMap<(u32, u32, u32), String>,
    /// Search predicates passed by name: function name span and whether it takes `Ref<T>`.
    pub predicates: BTreeMap<(u32, u32, u32), bool>,
    /// Field names bound by `Pattern::VariantWith`, keyed by variant name span.
    pub variant_fields: BTreeMap<(u32, u32, u32), Vec<String>>,
    /// Signatures of nested functions keyed by name span.
    pub nested: HashMap<(u32, u32, u32), (Vec<Ty>, Option<Ty>)>,
}

/// A program site that may produce emptiness or a trap: operation span and reason.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Site {
    pub at: (u32, u32, u32),
    pub reason: Reason,
    /// Structured reason text when the operation slice alone does not explain
    /// why a value is absent (e.g., failed `v > 0` or `requires(...)` on `half`).
    pub said: Option<Vec<Part>>,
}

/// Table of emptiness and trap sites for a program.
///
/// Indices are assigned in traversal order, and each `(span, reason)` pair
/// receives a single index even if checked multiple times (such as generic bodies).
#[derive(Debug, Clone, Default)]
pub struct SiteTable {
    pub(crate) entries: Vec<Site>,
    pub(crate) keys: HashMap<((u32, u32, u32), u16), u32>,
    /// Resolved source locations: file name, line number, and operation text.
    /// Empty until source files are provided via `locate`.
    pub(crate) places: Vec<(String, u32, String)>,
}

impl SiteTable {
    /// Records a site and returns its index.
    pub fn note(&mut self, at: Span, reason: Reason) -> u32 {
        let at = (at.file, at.start, at.end);
        let key = (at, reason.code());
        if let Some(index) = self.keys.get(&key) {
            return *index;
        }
        let index = self.entries.len() as u32;
        self.keys.insert(key, index);
        self.entries.push(Site {
            at,
            reason,
            said: None,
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
        let at = (at.file, at.start, at.end);
        self.keys.get(&(at, reason.code())).copied()
    }

    pub fn entries(&self) -> &[Site] {
        &self.entries
    }

    /// Populates file names, line numbers, and source snippets for recorded sites.
    /// The checker does not retain source files; callers supply them here.
    pub fn locate(&mut self, files: &[SourceFile]) {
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

    /// Formats a trap cause as text (for example, `R1012 Rejected: n > 0 — shop.ft:3`).
    ///
    /// If the site was not located, formats a placeholder word rather than inventing a location.
    pub fn show(&self, cause: fortis_trap::Cause) -> String {
        let Some(reason) = cause.reason() else {
            return format!("R{} unknown reason", cause.code());
        };
        let mut said = match self.places.get(cause.site() as usize) {
            Some((file, line, text)) if !file.is_empty() => {
                fortis_trap::cause_line(reason, text, file, *line)
            }
            _ => format!("{} at an unknown place", reason.label()),
        };
        let got = cause.received().and_then(|r| self.places.get(r as usize));
        if let Some((file, line, _)) = got {
            said.push_str(&fortis_trap::received_line(file, *line));
        }
        said
    }
}
