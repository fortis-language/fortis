use crate::{Diagnostic, Label, Severity, Sink, SourceFile, rule};
use std::fmt::Write as _;

/// Maximum number of characters from a source line shown in a
/// diagnostic.
///
/// A single source line can span tens of thousands of characters;
/// printing it in full repeatedly would produce megabytes of output.
/// A window crops the line around the labeled spans.
const SHOWN_CHARS: usize = 120;

/// Number of context characters kept to the left and right of labels.
const CONTEXT_AROUND: usize = 20;

/// Cropped view of a source line around its labels, plus the column
/// offset applied to positions.
struct Window {
    text: String,
    /// Column shift: character `i` of the original line appears at
    /// `i - from` in `text`. Accounts for a leading ellipsis, which
    /// occupies columns and shifts carets right.
    from: usize,
}

fn window(text: &str, spans: &[(usize, usize)]) -> Window {
    let long = text.chars().count();
    if long <= SHOWN_CHARS {
        return Window {
            text: text.to_string(),
            from: 0,
        };
    }
    let first = spans.iter().map(|s| s.0).min().unwrap_or(0);
    let last = spans
        .iter()
        .map(|s| s.1.max(s.0 + 1))
        .max()
        .unwrap_or(first + 1);
    let need = last.saturating_sub(first).max(1);
    let want = (need + 2 * CONTEXT_AROUND).max(SHOWN_CHARS).min(long);
    let mut from = first.saturating_sub(CONTEXT_AROUND);
    if from + want > long {
        from = long - want;
    }
    let head = if from > 0 { 3 } else { 0 };
    let take = want.saturating_sub(head).max(1);
    let shown: String = text.chars().skip(from).take(take).collect();
    let tail = if from + take < long { "..." } else { "" };
    let head_text = if from > 0 { "..." } else { "" };
    Window {
        text: format!("{head_text}{shown}{tail}"),
        from: from.saturating_sub(head),
    }
}

/// Renders diagnostics with header, location, source snippet, and
/// underlines.
pub fn render(
    file: &SourceFile,
    diagnostics: &[Diagnostic],
) -> String {
    render_files(std::slice::from_ref(file), diagnostics)
}

/// Renders diagnostics across multiple files, selecting each source
/// file by span file ID.
///
/// A blank line separates consecutive diagnostics so adjacent frames
/// do not merge visually.
pub fn render_files(
    files: &[SourceFile],
    diagnostics: &[Diagnostic],
) -> String {
    let width = gutter_width(files, diagnostics);
    let blocks: Vec<String> = diagnostics
        .iter()
        .map(|diagnostic| render_one(files, diagnostic, width))
        .collect();
    blocks.join("\n")
}

/// Renders diagnostics together with suppression notes and the final
/// summary line.
///
/// `name` is used in the summary (for example, `could not compile
/// 'shop.ft'`). Counts come directly from the sink so shown and
/// suppressed diagnostics remain distinct.
pub fn render_outcome(
    name: &str,
    files: &[SourceFile],
    sink: &Sink,
) -> String {
    let mut out = render_files(files, sink.diagnostics());
    if let Some(line) = summary(name, sink) {
        out.push_str(&line);
        out.push('\n');
    }
    for note in sink.hidden_notes() {
        let _ = writeln!(out, "note: {note}");
    }
    out
}

/// Formats the summary line; errors take precedence over warnings.
pub fn summary(name: &str, sink: &Sink) -> Option<String> {
    let errors = sink.error_count();
    if errors > 0 {
        let word = if errors == 1 { "error" } else { "errors" };
        return Some(format!(
            "error: could not compile `{name}` due to {errors} \
             previous {word}"
        ));
    }
    let warnings = sink.warning_count();
    if warnings > 0 {
        let word = if warnings == 1 { "warning" } else { "warnings" };
        return Some(format!(
            "warning: `{name}` compiled with {warnings} {word}"
        ));
    }
    None
}

/// Returns suppression notes from `sink`. Provided as a free
/// function so the driver does not need to call the method directly.
pub fn hidden_notes(sink: &Sink) -> Vec<String> {
    sink.hidden_notes()
}

fn render_one(
    files: &[SourceFile],
    diagnostic: &Diagnostic,
    width: usize,
) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "{}[{}]: {}",
        diagnostic.severity.label(),
        diagnostic.code,
        diagnostic.message
    );
    let labels = all_labels(diagnostic);
    if !labels.is_empty() {
        render_frames(files, &labels, width, &mut out);
    }
    render_tail(diagnostic, width, &mut out);
    out
}

fn all_labels(diagnostic: &Diagnostic) -> Vec<(&Label, bool)> {
    let mut labels = Vec::new();
    if let Some(primary) = &diagnostic.primary {
        labels.push((primary, true));
    }
    labels.extend(
        diagnostic.secondary.iter().map(|label| (label, false)),
    );
    labels
}

fn render_frames(
    files: &[SourceFile],
    labels: &[(&Label, bool)],
    width: usize,
    out: &mut String,
) {
    let anchor = labels
        .iter()
        .find(|(_, primary)| *primary)
        .map(|(label, _)| *label)
        .unwrap_or(labels[0].0);
    if let Some(file) = find_file(files, anchor.span.file) {
        let (line, col) = file.line_col(anchor.span.start);
        let _ = writeln!(
            out,
            "{}--> {}:{}:{}",
            " ".repeat(width),
            file.name,
            line,
            col
        );
    }

    let mut groups: Vec<(u32, u32, Vec<(&Label, bool)>)> = Vec::new();
    for (label, primary) in labels {
        let line = find_file(files, label.span.file)
            .map(|file| file.line_col(label.span.start).0)
            .unwrap_or(0);
        match groups.iter_mut().find(|group| {
            group.0 == label.span.file && group.1 == line
        }) {
            Some(group) => group.2.push((*label, *primary)),
            None => groups.push((
                label.span.file,
                line,
                vec![(*label, *primary)],
            )),
        }
    }
    groups.sort_by_key(|group| (file_rank(files, group.0), group.1));

    for (file_id, line, mut group) in groups {
        group.sort_by_key(|(label, _)| label.span.start);
        let Some(file) = find_file(files, file_id) else {
            let _ = writeln!(
                out,
                "{}--> file {} is missing; byte {}",
                " ".repeat(width),
                file_id,
                group[0].0.span.start
            );
            for (label, _) in &group {
                if !label.text.is_empty() {
                    let _ = writeln!(
                        out,
                        "{}= {}",
                        " ".repeat(width + 1),
                        label.text
                    );
                }
            }
            continue;
        };
        let text = file.line_text(line).unwrap_or("");
        let spans: Vec<(usize, usize)> = group
            .iter()
            .map(|(label, _)| char_span(file, label.span, line, text))
            .collect();
        let window = window(text, &spans);
        let (shown, positions) = displayed(&window.text);
        let window_len = positions.len() - 1;
        let display_width = positions.last().copied().unwrap_or(0);
        let rel = |at: usize| -> usize {
            let index = (at as isize - window.from as isize)
                .clamp(0, window_len as isize) as usize;
            positions[index]
        };

        let gutter = " ".repeat(width + 1);
        let _ = writeln!(out, "{gutter}|");
        let _ = writeln!(out, "{line:>width$} | {shown}");
        let mut arrows = vec![' '; display_width.max(1)];
        for (primary, (start, end)) in
            group.iter().map(|(_, primary)| *primary).zip(&spans)
        {
            if primary {
                continue;
            }
            let start = rel(*start);
            let end = rel(*end).max(start + 1).min(arrows.len());
            for cell in &mut arrows[start..end] {
                *cell = '-';
            }
        }
        for (primary, (start, end)) in
            group.iter().map(|(_, primary)| *primary).zip(&spans)
        {
            if !primary {
                continue;
            }
            let start = rel(*start);
            let end = rel(*end).max(start + 1).min(arrows.len());
            for cell in &mut arrows[start..end] {
                *cell = '^';
            }
        }
        let arrow_text: String = arrows.iter().collect();
        let arrow_text = arrow_text.trim_end();
        let inline =
            (0..group.len()).max_by_key(|i| spans[*i].0).unwrap_or(0);
        let _ = write!(out, "{gutter}| {arrow_text}");
        if let Some((label, _)) = group.get(inline) {
            if !label.text.is_empty() {
                let _ = write!(out, " {}", label.text);
            }
        }
        let _ = writeln!(out);

        for (i, (label, _)) in group.iter().enumerate() {
            if i == inline || label.text.is_empty() {
                continue;
            }
            let at = rel(spans[i].0);
            let _ = writeln!(out, "{gutter}| {}|", " ".repeat(at));
            let _ = writeln!(
                out,
                "{gutter}| {}{}",
                " ".repeat(at),
                label.text
            );
        }
    }
}

fn render_tail(
    diagnostic: &Diagnostic,
    width: usize,
    out: &mut String,
) {
    let mut lines: Vec<String> = Vec::new();
    for help in &diagnostic.help {
        lines.push(format!("= help: {help}"));
    }
    for note in &diagnostic.notes {
        lines.push(format!("= note: {note}"));
    }
    if diagnostic.severity == Severity::Error
        && rule(diagnostic.code).is_some()
    {
        lines.push(format!(
            "= note: for more information, try `fortis --explain {}`",
            diagnostic.code
        ));
    }
    if lines.is_empty() {
        return;
    }
    let gutter = " ".repeat(width + 1);
    if diagnostic.primary.is_some() || !diagnostic.secondary.is_empty()
    {
        let _ = writeln!(out, "{gutter}|");
    }
    for line in lines {
        let _ = writeln!(out, "{gutter}{line}");
    }
}

fn char_span(
    file: &SourceFile,
    span: crate::Span,
    line: u32,
    text: &str,
) -> (usize, usize) {
    let line_len = text.chars().count();
    let (start_line, start_col) = file.line_col(span.start);
    debug_assert_eq!(
        start_line, line,
        "the label is on the wrong line"
    );
    let start = (start_col as usize).saturating_sub(1).min(line_len);
    let (end_line, end_col) = file.line_col(span.end);
    let end = if end_line == line {
        (end_col as usize).saturating_sub(1).min(line_len)
    } else {
        line_len
    };
    (start, end.max(start).min(line_len))
}

/// Expands tabs and returns the shown text with the display column of every
/// character boundary of the original text.
fn displayed(text: &str) -> (String, Vec<usize>) {
    const TAB: usize = 8;
    let count = text.chars().count();
    let mut shown = String::new();
    let mut positions = Vec::with_capacity(count + 1);
    let mut column = 0;
    positions.push(0);
    for c in text.chars() {
        if c == '\t' {
            let next = (column / TAB + 1) * TAB;
            for _ in column..next {
                shown.push(' ');
            }
            column = next;
        } else {
            shown.push(c);
            column += char_width(c);
        }
        positions.push(column);
    }
    (shown, positions)
}

/// Terminal cells occupied by one Unicode scalar value.
fn char_width(c: char) -> usize {
    let code = c as u32;
    if code < 0x20 || (0x7f..0xa0).contains(&code) {
        return 0;
    }
    if in_ranges(code, ZERO_WIDTH) {
        return 0;
    }
    if in_ranges(code, WIDE) { 2 } else { 1 }
}

fn in_ranges(code: u32, ranges: &[(u32, u32)]) -> bool {
    ranges.iter().any(|&(first, last)| (first..=last).contains(&code))
}

/// Combining marks and other characters that occupy no cell.
const ZERO_WIDTH: &[(u32, u32)] = &[
    (0x0300, 0x036F),
    (0x0483, 0x0489),
    (0x0591, 0x05BD),
    (0x05BF, 0x05BF),
    (0x05C1, 0x05C2),
    (0x05C4, 0x05C5),
    (0x05C7, 0x05C7),
    (0x0610, 0x061A),
    (0x064B, 0x065F),
    (0x0670, 0x0670),
    (0x06D6, 0x06ED),
    (0x0711, 0x0711),
    (0x0730, 0x074A),
    (0x07A6, 0x07B0),
    (0x07EB, 0x07F3),
    (0x0816, 0x082D),
    (0x0859, 0x085B),
    (0x08D3, 0x0902),
    (0x093A, 0x093A),
    (0x093C, 0x093C),
    (0x0941, 0x0948),
    (0x094D, 0x094D),
    (0x0951, 0x0957),
    (0x0962, 0x0963),
    (0x1AB0, 0x1AFF),
    (0x1DC0, 0x1DFF),
    (0x200B, 0x200F),
    (0x202A, 0x202E),
    (0x2060, 0x206F),
    (0x20D0, 0x20FF),
    (0x302A, 0x302D),
    (0x3099, 0x309A),
    (0xFB1E, 0xFB1E),
    (0xFE00, 0xFE0F),
    (0xFE20, 0xFE2F),
    (0xFEFF, 0xFEFF),
    (0x1F3FB, 0x1F3FF),
    (0xE0100, 0xE01EF),
];

/// East Asian wide and emoji characters.
const WIDE: &[(u32, u32)] = &[
    (0x1100, 0x115F),
    (0x231A, 0x231B),
    (0x2329, 0x232A),
    (0x23E9, 0x23EC),
    (0x23F0, 0x23F0),
    (0x23F3, 0x23F3),
    (0x25FD, 0x25FE),
    (0x2614, 0x2615),
    (0x2648, 0x2653),
    (0x267F, 0x267F),
    (0x2693, 0x2693),
    (0x26A1, 0x26A1),
    (0x26AA, 0x26AB),
    (0x26BD, 0x26BE),
    (0x26C4, 0x26C5),
    (0x26CE, 0x26CE),
    (0x26D4, 0x26D4),
    (0x26EA, 0x26EA),
    (0x26F2, 0x26F3),
    (0x26F5, 0x26F5),
    (0x26FA, 0x26FA),
    (0x26FD, 0x26FD),
    (0x2705, 0x2705),
    (0x270A, 0x270B),
    (0x2728, 0x2728),
    (0x274C, 0x274C),
    (0x274E, 0x274E),
    (0x2753, 0x2755),
    (0x2757, 0x2757),
    (0x2795, 0x2797),
    (0x27B0, 0x27B0),
    (0x27BF, 0x27BF),
    (0x2B1B, 0x2B1C),
    (0x2B50, 0x2B50),
    (0x2B55, 0x2B55),
    (0x2E80, 0x303E),
    (0x3041, 0x33FF),
    (0x3400, 0x4DBF),
    (0x4E00, 0x9FFF),
    (0xA000, 0xA4CF),
    (0xA960, 0xA97F),
    (0xAC00, 0xD7A3),
    (0xF900, 0xFAFF),
    (0xFE10, 0xFE19),
    (0xFE30, 0xFE6F),
    (0xFF00, 0xFF60),
    (0xFFE0, 0xFFE6),
    (0x1F004, 0x1F004),
    (0x1F0CF, 0x1F0CF),
    (0x1F18E, 0x1F18E),
    (0x1F191, 0x1F19A),
    (0x1F200, 0x1F251),
    (0x1F300, 0x1F64F),
    (0x1F680, 0x1F6FF),
    (0x1F900, 0x1F9FF),
    (0x1FA70, 0x1FAFF),
    (0x20000, 0x2FFFD),
    (0x30000, 0x3FFFD),
];

fn find_file(files: &[SourceFile], id: u32) -> Option<&SourceFile> {
    files.iter().find(|file| file.id == id)
}

fn file_rank(files: &[SourceFile], id: u32) -> usize {
    files
        .iter()
        .position(|file| file.id == id)
        .unwrap_or(usize::MAX)
}

fn gutter_width(
    files: &[SourceFile],
    diagnostics: &[Diagnostic],
) -> usize {
    let mut width = 1;
    for diagnostic in diagnostics {
        for (label, _) in all_labels(diagnostic) {
            if let Some(file) = find_file(files, label.span.file) {
                let (line, _) = file.line_col(label.span.start);
                width = width.max(line.to_string().len());
            }
        }
    }
    width
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Diagnostic, Span, codes};

    fn file(src: &str) -> SourceFile {
        SourceFile::new(0, "проба", src)
    }

    #[test]
    fn arrow_length_counted_in_chars() {
        let file = file("zzz(\"два\")");
        let span = Span::new(0, 0, file.src.len() as u32);
        let text = render(
            &file,
            &[Diagnostic::error(codes::E4001, "тут", span)],
        );
        let arrow = text
            .lines()
            .find(|line| line.contains('^'))
            .expect("стрелка");
        assert_eq!(arrow.chars().filter(|c| *c == '^').count(), 10);
    }

    #[test]
    fn arrow_aligns_under_cyrillic() {
        let file = file("привет плохо");
        let start = "привет ".len() as u32;
        let span = Span::new(0, start, start + "плохо".len() as u32);
        let text = render(
            &file,
            &[Diagnostic::error(codes::E4001, "тут", span)],
        );
        let arrow_line = text
            .lines()
            .find(|line| line.contains('^'))
            .expect("стрелка");
        let before = arrow_line.split('|').nth(1).unwrap();
        assert_eq!(
            before.chars().take_while(|c| *c == ' ').count(),
            1 + 7
        );
    }

    #[test]
    fn arrow_accounts_for_wide_and_combining_characters() {
        let src = "main() { fortis_print(\"界\"); n as int = \"a\"; }";
        let wide = file(src);
        let start = src.find("\"a\"").unwrap();
        let chars_before = src[..start].chars().count();
        let span = Span::new(0, start as u32, start as u32 + 3);
        let text = render(
            &wide,
            &[Diagnostic::error(codes::E4001, "тут", span)],
        );
        let arrow = text.lines().find(|l| l.contains('^')).unwrap();
        let before = arrow.split('|').nth(1).unwrap();
        let spaces = before.chars().take_while(|c| *c == ' ').count();
        assert_eq!(spaces, 1 + chars_before + 1, "{text}");

        let src = "e\u{0301}x";
        let combined = file(src);
        let start = src.find('x').unwrap() as u32;
        let text = render(
            &combined,
            &[Diagnostic::error(codes::E4001, "тут", Span::new(0, start, start + 1))],
        );
        let arrow = text.lines().find(|l| l.contains('^')).unwrap();
        let before = arrow.split('|').nth(1).unwrap();
        assert_eq!(before.chars().take_while(|c| *c == ' ').count(), 1 + 1);
    }

    #[test]
    fn a_tab_is_expanded_for_carets() {
        let src = "\tn as int = \"a\";";
        let file = file(src);
        let start = src.find("\"a\"").unwrap() as u32;
        let span = Span::new(0, start, start + 3);
        let text = render(
            &file,
            &[Diagnostic::error(codes::E4001, "тут", span)],
        );
        let shown = text.lines().find(|l| l.contains("n as int")).unwrap();
        assert!(!shown.contains('\t'), "{shown}");
        assert!(shown.contains("        n as int"), "{shown}");
        let arrow = text.lines().find(|l| l.contains('^')).unwrap();
        let before = arrow.split('|').nth(1).unwrap();
        let spaces = before.chars().take_while(|c| *c == ' ').count();
        assert_eq!(spaces, 1 + 8 + (start as usize - 1), "{text}");
    }

    #[test]
    fn arrow_stops_at_the_end_of_the_line() {
        let src = "a = match n {
    1 => 2,
};";
        let file = file(src);
        let span = Span::new(0, 4, (src.len() - 1) as u32);
        let text = render(
            &file,
            &[Diagnostic::error(codes::E2001, "разбор неполон", span)],
        );
        assert!(text.contains("^^^^^^^^^"), "{text}");
    }

    #[test]
    fn a_long_line_is_shown_by_a_window() {
        let long = "x".repeat(70_000);
        let src = format!("{long}\n");
        let file = file(&src);
        let at = Span::new(0, 69_000, 69_001);
        let shown = render(
            &file,
            &[Diagnostic::error(codes::E4001, "далеко", at)],
        );
        let widest = shown
            .lines()
            .map(|line| line.chars().count())
            .max()
            .unwrap_or(0);
        assert!(widest < 200, "самая длинная строка: {widest}");
        assert!(shown.contains("..."), "окно не отмечено");
        assert!(shown.contains("^"), "стрелки нет");
    }

    #[test]
    fn two_labels_on_one_line_share_a_frame() {
        let src = "    number as int = \"hello\";\n";
        let file = file(src);
        let declared = Span::new(0, 4, 10);
        let value = Span::new(0, 20, 27);
        let said =
            Diagnostic::error(codes::E4001, "mismatched types", value)
                .with_label("expected `int`, found `string`")
                .with_place(declared, "expected due to this");
        let text = render(&file, &[said]);
        assert_eq!(text.matches("-->").count(), 1, "{text}");
        assert_eq!(text.matches("1 |").count(), 1, "{text}");
        let arrows = text
            .lines()
            .find(|line| line.contains('^'))
            .expect("стрелки");
        assert!(arrows.contains("------"), "{text}");
        assert!(arrows.contains("^^^^^^^"), "{text}");
        assert!(
            arrows.contains("expected `int`, found `string`"),
            "{text}"
        );
        assert!(
            text.contains("|     |\n  |     expected due to this"),
            "{text}"
        );
    }

    #[test]
    fn a_label_on_another_line_gets_its_own_frame() {
        let src = "one\ntwo\n";
        let file = file(src);
        let said = Diagnostic::error(
            codes::E4001,
            "ошибка",
            Span::new(0, 0, 3),
        )
        .with_label("здесь")
        .with_place(Span::new(0, 4, 7), "и здесь");
        let text = render(&file, &[said]);
        assert_eq!(text.matches("-->").count(), 1, "{text}");
        assert!(text.contains("1 | one"), "{text}");
        assert!(text.contains("2 | two"), "{text}");
    }

    #[test]
    fn summary_counts_errors_and_warnings() {
        let mut sink = Sink::new();
        sink.error(codes::E0001, "нет файла", None);
        assert_eq!(
            summary("shop.ft", &sink).as_deref(),
            Some(
                "error: could not compile `shop.ft` due to 1 \
                 previous error"
            )
        );
        sink.warning(codes::W1001, "лишняя", None);
        assert!(
            summary("shop.ft", &sink)
                .unwrap()
                .contains("1 previous error"),
            "предупреждение не должно менять строку об ошибке"
        );
        let mut clean = Sink::new();
        clean.warning(codes::W1001, "лишняя", None);
        assert_eq!(
            summary("shop.ft", &clean).as_deref(),
            Some("warning: `shop.ft` compiled with 1 warning")
        );
    }

    #[test]
    fn the_explain_hint_follows_a_coded_error() {
        let file = file("x");
        let shown = render(
            &file,
            &[Diagnostic::error(
                codes::E4001,
                "mismatched types",
                Span::new(0, 0, 1),
            )],
        );
        assert!(shown.contains("--explain E4001"), "{shown}");
    }

    #[test]
    fn a_missing_file_is_named_not_borrowed() {
        let file = file("wrong\n");
        let diagnostic = Diagnostic::error(
            codes::E4001,
            "error",
            Span::new(9, 2, 3),
        )
        .with_note("место недоступно");
        let report = render(&file, &[diagnostic]);
        assert!(
            report.contains("file 9 is missing; byte 2"),
            "{report}"
        );
        assert!(report.contains("место недоступно"), "{report}");
        assert!(!report.contains("wrong"), "{report}");
    }
}
