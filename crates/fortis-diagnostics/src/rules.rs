//! Rule registry: name, title, explanation, and example for each
//! active code.
//!
//! There is a single registry across the compiler. It powers
//! `--explain`, ensures every code has an explanation, and defines the
//! rule names accepted in `fortis.lint`.
//!
//! Rule prose lives in `rules.txt` as embedded data rather than inline
//! Rust source; this module handles only the record layout and parser.

use std::sync::OnceLock;

use crate::codes::{ALL, Code};

/// Single registry entry.
///
/// - `title`: short line shown in the diagnostic header.
/// - `explanation`: what the rule means and how to satisfy it.
/// - `example`: lines of a program that gives the code, or a command. A
///   program of several files names each one in a `// path.ft` line.
pub struct Rule {
    pub code: Code,
    pub name: &'static str,
    pub title: &'static str,
    pub explanation: String,
    pub example: Vec<&'static str>,
    pub related: Vec<Code>,
}

/// Entry for a retired code; its number is never reused.
pub struct Retired {
    pub code: Code,
    pub name: &'static str,
    /// Code that replaced the retired one, or `None` if there is no
    /// replacement.
    pub replaced_by: Option<Code>,
    pub reason: String,
}

/// Complete registry of active rules and retired codes.
struct Registry {
    rules: Vec<Rule>,
    retired: Vec<Retired>,
}

/// Raw registry text embedded into the compiler at build time.
const TEXT: &str = include_str!("../rules.txt");

/// Returns the registry parsed lazily on first access.
///
/// Parsing cannot fail in a valid compiler build because the text is
/// embedded and verified by crate tests; a failure here is an internal
/// compiler bug and panics immediately.
fn registry() -> &'static Registry {
    static ONCE: OnceLock<Registry> = OnceLock::new();
    ONCE.get_or_init(|| match parsed(TEXT) {
        Ok(registry) => registry,
        Err(why) => panic!("rules.txt: {why}"),
    })
}

/// Returns all active rules in file order.
pub fn rules() -> &'static [Rule] {
    &registry().rules
}

/// Returns all retired codes.
pub fn retired() -> &'static [Retired] {
    &registry().retired
}

/// Looks up a rule by code. Returns `None` if inactive or retired.
pub fn rule(code: Code) -> Option<&'static Rule> {
    rules().iter().find(|rule| rule.code == code)
}

/// Parses the embedded registry text.
///
/// Each entry has a header with code and name, `key: value` fields,
/// and an indented explanation, ending where the next header begins.
/// Fields may appear in any order, but unknown keys are rejected
/// instead of silently ignored.
fn parsed(text: &'static str) -> Result<Registry, String> {
    let mut registry = Registry {
        rules: Vec::new(),
        retired: Vec::new(),
    };
    let mut lines = text.lines().enumerate().peekable();
    while let Some((at, line)) = lines.next() {
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let no = at + 1;
        let mut head = line.split(' ');
        let (gone, code, name) = match (head.next(), head.next()) {
            (Some("retired"), Some(code)) => (true, code, head.next()),
            (Some(code), name) => (false, code, name),
            _ => return Err(format!("line {no}: no code")),
        };
        let name = name.ok_or(format!("line {no}: no name"))?;
        let mut fields = Fields::default();
        while let Some((at, line)) =
            lines.next_if(|(_, line)| inside(line))
        {
            fields.take(line).map_err(|why| {
                format!("line {}: {why}", at + 1)
            })?;
        }
        if gone {
            registry.retired.push(fields.retired(code, name, no)?);
        } else {
            registry.rules.push(fields.rule(code, name, no)?);
        }
    }
    Ok(registry)
}

/// Returns whether a line continues the current entry (blank, indented,
/// a program line `| ...`, or a field). The next entry's header is unindented and has no colon.
fn inside(line: &str) -> bool {
    !line.starts_with('#')
        && (line.is_empty()
            || line.starts_with([' ', '|'])
            || line.contains(": "))
}

/// Accumulated fields for the entry currently being parsed.
#[derive(Default)]
struct Fields {
    title: Option<&'static str>,
    example: Vec<&'static str>,
    related: Vec<&'static str>,
    replaced_by: Option<&'static str>,
    text: Vec<&'static str>,
}

impl Fields {
    /// Processes a single line of an entry: a field, an explanation
    /// line, or a paragraph break.
    fn take(&mut self, line: &'static str) -> Result<(), String> {
        if line.is_empty() {
            self.text.push("");
            return Ok(());
        }
        if let Some(words) = line.strip_prefix("    ") {
            self.text.push(words.trim());
            return Ok(());
        }
        if let Some(code) = line.strip_prefix('|') {
            self.example.push(code.strip_prefix(' ').unwrap_or(code));
            return Ok(());
        }
        let (key, value) = line
            .split_once(": ")
            .ok_or(format!("not a field: {line}"))?;
        match key {
            "title" => self.title = Some(value),
            "example" => self.example.push(value),
            "related" => self.related.extend(value.split(' ')),
            "replaced-by" => self.replaced_by = Some(value),
            _ => return Err(format!("unknown field `{key}`")),
        }
        Ok(())
    }

    /// Builds an active rule entry. Its code must be present in `ALL`.
    fn rule(
        self,
        code: &str,
        name: &'static str,
        no: usize,
    ) -> Result<Rule, String> {
        let at = |why: &str| format!("line {no}: {code}: {why}");
        let mut related = Vec::new();
        for other in self.related {
            related.push(active(other).ok_or(at("unknown related"))?);
        }
        Ok(Rule {
            code: active(code).ok_or(at("not an active code"))?,
            name,
            title: self.title.ok_or(at("no title"))?,
            explanation: joined(&self.text),
            example: self.example,
            related,
        })
    }

    /// Builds a retired code entry. Its code must not be present in
    /// `ALL` because retired numbers are never reused.
    fn retired(
        self,
        code: &'static str,
        name: &'static str,
        no: usize,
    ) -> Result<Retired, String> {
        let at = |why: &str| format!("line {no}: {code}: {why}");
        if active(code).is_some() {
            return Err(at("a retired code is still active"));
        }
        let replaced_by = match self.replaced_by {
            Some(next) => {
                Some(active(next).ok_or(at("bad replacement"))?)
            }
            None => None,
        };
        Ok(Retired {
            code: Code::new(code),
            name,
            replaced_by,
            reason: joined(&self.text),
        })
    }
}

/// Joins explanation lines into paragraphs separated by blank lines,
/// joining lines within each paragraph with spaces.
fn joined(lines: &[&str]) -> String {
    lines
        .split(|line| line.is_empty())
        .filter(|para| !para.is_empty())
        .map(|para| para.join(" "))
        .collect::<Vec<_>>()
        .join("\n\n")
}

/// Looks up an active code by its text representation.
fn active(text: &str) -> Option<Code> {
    ALL.iter().copied().find(|code| code.text() == text)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn snake_case(name: &str) -> bool {
        !name.is_empty()
            && !name.starts_with(|c: char| c.is_ascii_digit())
            && name.chars().all(|c| {
                c.is_ascii_lowercase()
                    || c.is_ascii_digit()
                    || c == '_'
            })
    }

    #[test]
    fn the_registry_text_reads() {
        if let Err(why) = parsed(TEXT) {
            panic!("{why}");
        }
    }

    #[test]
    fn rules_cover_codes() {
        for code in ALL {
            let found =
                rules().iter().filter(|r| r.code == *code).count();
            assert_eq!(found, 1, "у кода {code} {found} записей");
        }
    }

    #[test]
    fn every_code_has_a_name_and_an_explanation() {
        for rule in rules() {
            assert!(snake_case(rule.name), "имя: {}", rule.name);
            assert!(!rule.title.is_empty(), "{}", rule.code);
            assert_ne!(rule.title, rule.name, "{}", rule.code);
            assert!(!rule.explanation.is_empty(), "{}", rule.code);
            assert!(!rule.example.is_empty(), "пример: {}", rule.code);
        }
    }

    #[test]
    fn names_are_unique() {
        let all = rules();
        for (i, rule) in all.iter().enumerate() {
            for other in &all[i + 1..] {
                assert_ne!(rule.name, other.name, "имя повторено");
            }
        }
    }

    #[test]
    fn a_broken_entry_is_named() {
        let said = |text| parsed(text).err().unwrap_or_default();
        let lost = said("E9999 nope\ntitle: x\n");
        assert!(lost.contains("not an active"), "{lost}");
        assert!(said("E0001 x\ncolour: red\n").contains("`colour`"));
        assert!(said("E0001 x\nexample: y\n").contains("no title"));
        assert!(said("retired E0001 x\n").contains("still active"));
    }

    #[test]
    fn retired_codes_say_what_replaced_them() {
        let old = retired();
        assert!(!old.is_empty());
        for gone in old {
            assert!(!gone.reason.is_empty(), "{}", gone.code);
        }
        let e7003 = old.iter().find(|g| g.code.text() == "E7003");
        assert_eq!(
            e7003.and_then(|g| g.replaced_by).map(Code::text),
            Some("E4006")
        );
        for code in ["E2007", "E2014"] {
            assert!(rules().iter().all(|r| r.code.text() != code));
            let gone = old
                .iter()
                .find(|g| g.code.text() == code)
                .unwrap_or_else(|| panic!("{code} is not retired"));
            assert!(gone.replaced_by.is_none());
            assert!(!gone.reason.is_empty());
        }
    }
}
