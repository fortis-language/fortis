//! Case rules for declared names and the names of used modules.

use std::collections::{HashMap, HashSet};

use fortis_diagnostics::{Diagnostic, FileId, Sink, Span, codes};
use fortis_tree::{
    BindingKind, GenericParamKind, Program, Resolution, TestKind,
};

const LANGUAGE_WORDS: &[&str] = &[
    "as", "mut", "shadow", "true", "false", "if", "else", "while", "for",
    "in", "break", "continue", "return", "match", "enum", "arena",
    "create", "atomic", "emit", "use", "test", "scenario", "assert",
    "invariant",
];

/// Checks the case of every declaration, binding, module word and result
/// name, and refuses a value binding that hides a module.
pub(crate) fn check(
    program: &Program,
    resolution: &Resolution,
    sink: &mut Sink,
) {
    let mut seen: HashSet<(FileId, u32, u32)> = HashSet::new();
    let mut writer = Writer {
        sink,
        seen: &mut seen,
    };

    for f in &program.functions {
        let bare = bare(&f.name);
        writer.value("function", bare, f.name_span);
        check_generics(&mut writer, &f.generics);
        if let Some((name, span)) = &f.result_name {
            writer.value("result name", name, *span);
        }
    }
    for t in &program.tests {
        let what = match t.kind {
            TestKind::Test => "test name",
            TestKind::Scenario => "scenario name",
        };
        writer.value(what, &t.name, t.name_span);
    }
    for d in &program.types {
        let name = bare(&d.name);
        if !crate::data::is_builtin_type(name) {
            writer.ty(name, d.name_span);
        }
        for (name, span) in &d.generics {
            writer.ty(name, *span);
        }
        for f in &d.fields {
            writer.value("field", &f.name, f.name_span);
        }
        for m in &d.methods {
            writer.value("method", &m.name, m.name_span);
        }
    }
    for e in &program.enums {
        let name = bare(&e.name);
        if !crate::data::is_builtin_type(name) {
            writer.ty(name, e.name_span);
        }
        for v in &e.variants {
            writer.value("variant", &v.name, v.name_span);
            for f in &v.fields {
                writer.value("field", &f.name, f.name_span);
            }
        }
    }
    for c in &program.consts {
        writer.constant(bare(&c.name), c.name_span);
    }

    for b in &resolution.bindings {
        let what = match b.kind {
            BindingKind::Function => "function",
            BindingKind::Constant | BindingKind::Receiver | BindingKind::Capture => {
                continue;
            }
            BindingKind::Parameter => "parameter",
            BindingKind::Local => "local",
            BindingKind::Iteration => "loop name",
            BindingKind::PatternBinding => "pattern name",
            BindingKind::Arena => "arena name",
            BindingKind::BlockParam => "block parameter",
        };
        writer.value(what, &b.name, b.span);
    }

    check_uses(program, &mut writer);
    check_module_names(program, resolution, writer.sink);
}

fn check_generics(
    writer: &mut Writer<'_, '_>,
    generics: &[fortis_tree::GenericParam],
) {
    for g in generics {
        let what = match g.kind {
            GenericParamKind::Type { .. } => "type parameter",
            GenericParamKind::Contract => "effect parameter",
        };
        writer.ty_named(what, &g.name, g.span);
    }
}

fn check_uses(program: &Program, writer: &mut Writer<'_, '_>) {
    for u in &program.uses {
        for (i, word) in u.path.iter().enumerate() {
            let span = u.word_spans.get(i).copied().unwrap_or(u.span);
            writer.module_word(word, span);
        }
    }
}

fn check_module_names(
    program: &Program,
    resolution: &Resolution,
    sink: &mut Sink,
) {
    let mut modules: HashMap<(FileId, String), Span> = HashMap::new();
    for u in &program.uses {
        if let Some(last) = u.path.last() {
            modules
                .entry((u.span.file, last.clone()))
                .or_insert(u.span);
        }
    }
    for b in &resolution.bindings {
        if !matches!(
            b.kind,
            BindingKind::Parameter
                | BindingKind::Local
                | BindingKind::Iteration
                | BindingKind::PatternBinding
                | BindingKind::BlockParam
        ) {
            continue;
        }
        let used = modules
            .get(&(b.span.file, b.name.clone()))
            .copied();
        if b.name != "std" && used.is_none() {
            continue;
        }
        let mut diagnostic = Diagnostic::error(
            codes::E3013,
            format!(
                "`{}` is also the name of a module this file uses",
                b.name
            ),
            b.span,
        )
        .with_label("this name hides the module")
        .with_help("rename the variable");
        if let Some(at) = used {
            diagnostic = diagnostic.with_place(at, "the module is used here");
        } else {
            diagnostic = diagnostic.with_note("`std` is always a module");
        }
        sink.push(diagnostic);
    }
}

struct Writer<'a, 's> {
    sink: &'s mut Sink,
    seen: &'a mut HashSet<(FileId, u32, u32)>,
}

impl Writer<'_, '_> {
    fn mark(&mut self, span: Span) -> bool {
        self.seen.insert((span.file, span.start, span.end))
    }

    fn value(&mut self, what: &str, name: &str, span: Span) {
        if !value_ok(name) && self.mark(span) {
            let mut fixed = lower_name(name);
            let mut taken = None;
            if is_word(&fixed) {
                taken = Some(fixed.clone());
                fixed.push_str("_word");
            }
            let mut diagnostic = Diagnostic::error(
                codes::E3012,
                format!("{} {what} is written in lower case", article(what)),
                span,
            )
            .with_help(format!("write `{fixed}`"));
            if let Some(word) = taken {
                diagnostic = diagnostic.with_note(format!(
                    "`{word}` is a word of the language and is taken"
                ));
            }
            self.sink.push(diagnostic);
        }
    }

    fn module_word(&mut self, name: &str, span: Span) {
        if !value_ok(name) && self.mark(span) {
            let mut fixed = lower_name(name);
            let mut taken = None;
            if is_word(&fixed) {
                taken = Some(fixed.clone());
                fixed.push_str("_word");
            }
            let mut diagnostic = Diagnostic::error(
                codes::E3012,
                "a module word is written in lower case",
                span,
            )
            .with_help(format!("write `{fixed}`"));
            if let Some(word) = taken {
                diagnostic = diagnostic.with_note(format!(
                    "`{word}` is a word of the language and is taken"
                ));
            }
            self.sink.push(diagnostic);
        }
    }

    fn ty(&mut self, name: &str, span: Span) {
        self.ty_named("type", name, span);
    }

    fn ty_named(&mut self, what: &str, name: &str, span: Span) {
        if !type_ok(name) && self.mark(span) {
            let fixed = upper_name(name);
            let mut diagnostic = Diagnostic::error(
                codes::E3012,
                format!("{} {what} starts with an upper-case letter and has no `_`", article(what)),
                span,
            )
            .with_help(format!("write `{fixed}`"));
            if is_word(&fixed.to_lowercase()) || fixed == "State" {
                diagnostic = diagnostic.with_note(format!(
                    "`{fixed}` is a word of the language and is taken"
                ));
            }
            self.sink.push(diagnostic);
        }
    }

    fn constant(&mut self, name: &str, span: Span) {
        if !const_ok(name) && self.mark(span) {
            let fixed = shout(name);
            self.sink.push(
                Diagnostic::error(
                    codes::E3012,
                    format!(
                        "a constant name `{name}` is written in capitals"
                    ),
                    span,
                )
                .with_help(format!("write `{fixed}`")),
            );
        }
    }
}

fn article(word: &str) -> &'static str {
    if word.starts_with(['a', 'e']) { "an" } else { "a" }
}

fn bare(name: &str) -> &str {
    name.rsplit("::").next().unwrap_or(name)
}

fn type_ok(name: &str) -> bool {
    let rest = name.trim_start_matches('_');
    rest.chars().next().is_some_and(char::is_uppercase)
        && !rest.contains('_')
}

fn value_ok(name: &str) -> bool {
    !name.chars().any(char::is_uppercase)
}

fn const_ok(name: &str) -> bool {
    let rest = name.trim_start_matches('_');
    rest.chars().any(char::is_alphabetic)
        && !rest.chars().any(char::is_lowercase)
}

fn is_word(name: &str) -> bool {
    name == "state" || LANGUAGE_WORDS.contains(&name)
}

/// Converts a wrong value spelling to lower snake case.
pub(crate) fn lower_name(name: &str) -> String {
    let chars: Vec<char> = name.chars().collect();
    let mut out = String::new();
    for (i, &c) in chars.iter().enumerate() {
        if c == '_' {
            out.push('_');
            continue;
        }
        if c.is_uppercase() {
            let prev = i.checked_sub(1).map(|j| chars[j]);
            let next = chars.get(i + 1).copied();
            let after_lower = prev.is_some_and(|p| {
                p.is_lowercase() || p.is_ascii_digit()
            });
            let after_upper = prev.is_some_and(char::is_uppercase);
            let before_lower = next.is_some_and(char::is_lowercase);
            if (after_lower || (after_upper && before_lower))
                && !out.is_empty()
                && !out.ends_with('_')
            {
                out.push('_');
            }
            for low in c.to_lowercase() {
                out.push(low);
            }
        } else {
            out.push(c);
        }
    }
    out
}

/// Converts a wrong type spelling to upper case with no underscores.
pub(crate) fn upper_name(name: &str) -> String {
    let mut out = String::new();
    let mut cap = true;
    for c in name.chars() {
        if c == '_' {
            cap = true;
            continue;
        }
        if cap {
            for up in c.to_uppercase() {
                out.push(up);
            }
            cap = false;
        } else {
            out.push(c);
        }
    }
    if out.is_empty() {
        out.push('X');
    }
    out
}

/// Converts a wrong constant spelling to shouting snake case.
fn shout(name: &str) -> String {
    lower_name(name).to_uppercase()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_convert_as_the_rule_says() {
        assert_eq!(lower_name("NoOwner"), "no_owner");
        assert_eq!(lower_name("HTTPError"), "http_error");
        assert_eq!(upper_name("user_name"), "UserName");
    }
}
