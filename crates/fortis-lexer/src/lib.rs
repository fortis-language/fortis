//! Lexer: converts source text into a token stream.

use fortis_diagnostics::{Diagnostic, Sink, SourceFile, Span, codes};

/// Kind of token recognized by the lexer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TokenKind {
    Ident(String),
    /// Keyword. Separated from identifiers here rather than in the
    /// parser because the keyword list is a single language-wide table.
    Keyword(Keyword),
    /// Interpolated string: alternating text segments and expressions.
    Str(Vec<StrPart>),
    /// Integer literal. Digits are kept as raw text because only the
    /// type checker knows the target integer width.
    Int(String),
    /// Decimal literal (with the `d` suffix). Kept as raw text so
    /// exact digits are never lost through `f64`.
    Dec(String),
    /// Floating-point literal.
    Float(String),
    Char(char),
    LParen,
    RParen,
    LBrace,
    RBrace,
    /// Square brackets used for list literals and indexing.
    LBracket,
    RBracket,
    Semi,
    Comma,
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Shl,
    Shr,
    Amp,
    Caret,
    Pipe,
    AmpAmp,
    PipePipe,
    Bang,
    Eq,
    EqEq,
    BangEq,
    /// `=>`: match arm arrow.
    FatArrow,
    /// `~`: optional type marker (for example, `~int` is `int` or empty).
    Tilde,
    /// `.`: field access and method call.
    Dot,
    /// `..`: range separator (`0..3`, `low..`).
    DotDot,
    /// `::`: module member or enum variant separator (`a::parse`).
    ColonColon,
    /// `:`: generic parameter bound separator (`<T: ordered>`).
    Colon,
    /// `?`: recognized solely to produce a clear error, not an operator.
    Question,
    Lt,
    LtEq,
    Gt,
    GtEq,
    /// Compound assignment (`x += y` behaves like `x = x + y`).
    PlusEq,
    MinusEq,
    StarEq,
    SlashEq,
    PercentEq,
    AmpEq,
    PipeEq,
    CaretEq,
    ShlEq,
    ShrEq,
    /// End of file. Represented as an explicit token so the parser can
    /// inspect the current token uniformly without checking for stream
    /// exhaustion everywhere.
    Eof,
}

/// Reserved keywords of the language.
///
/// The list is small and closed: any word not listed here is an
/// ordinary identifier.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Keyword {
    As,
    Mut,
    Shadow,
    True,
    False,
    If,
    Else,
    While,
    For,
    In,
    Break,
    Continue,
    Return,
    Match,
    Enum,
    Arena,
    Create,
    Atomic,
    Emit,
    Use,
    Test,
    Scenario,
    Assert,
    Invariant,
}

impl Keyword {
    fn from(word: &str) -> Option<Keyword> {
        Some(match word {
            "as" => Keyword::As,
            "mut" => Keyword::Mut,
            "shadow" => Keyword::Shadow,
            "true" => Keyword::True,
            "false" => Keyword::False,
            "if" => Keyword::If,
            "else" => Keyword::Else,
            "while" => Keyword::While,
            "for" => Keyword::For,
            "in" => Keyword::In,
            "break" => Keyword::Break,
            "continue" => Keyword::Continue,
            "return" => Keyword::Return,
            "match" => Keyword::Match,
            "enum" => Keyword::Enum,
            "arena" => Keyword::Arena,
            "create" => Keyword::Create,
            "atomic" => Keyword::Atomic,
            "emit" => Keyword::Emit,
            "use" => Keyword::Use,
            "test" => Keyword::Test,
            "scenario" => Keyword::Scenario,
            "assert" => Keyword::Assert,
            "invariant" => Keyword::Invariant,
            _ => return None,
        })
    }
}

#[cfg(test)]
#[test]
fn visibility_and_removed_surface_lex_as_names() {
    for word in ["public", "private", "surface"] {
        assert_eq!(Keyword::from(word), None);
    }
}

/// Part of a string literal: either literal text or an interpolated
/// expression inside braces.
///
/// Interpolation is split in the lexer so `"total: {a + b}"` forms a
/// single token rather than three.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StrPart {
    Text(String),
    /// Raw expression text. Carved out by the lexer and parsed later
    /// by the parser.
    Expr(String, Span),
}

/// A token paired with its source span.
///
/// The span travels through the AST to diagnostics so errors can point
/// directly at the originating source text.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

pub struct Lexer<'a> {
    file: &'a SourceFile,
    sink: &'a mut Sink,
    pos: usize,
    after_value: bool,
}

impl<'a> Lexer<'a> {
    pub fn new(file: &'a SourceFile, sink: &'a mut Sink) -> Lexer<'a> {
        Lexer { file, sink, pos: 0, after_value: false }
    }

    /// Scans the entire file into a vector of tokens.
    ///
    /// Always terminates: each iteration advances `pos` by at least
    /// one character, or breaks on EOF.
    pub fn tokenize(mut self) -> Vec<Token> {
        let mut tokens = Vec::new();
        loop {
            let (start, kind) = self.next_token();
            let span =
                Span::new(self.file.id, start as u32, self.pos as u32);
            let done = kind == TokenKind::Eof;
            self.after_value = token_ends_value(&kind);
            tokens.push(Token { kind, span });
            if done {
                return tokens;
            }
        }
    }

    /// Scans the next token, skipping trivia and looping past any unknown
    /// characters.
    ///
    /// Uses a loop instead of recursion so long runs of invalid input
    /// cannot overflow the stack. Returns the token's own start offset.
    fn next_token(&mut self) -> (usize, TokenKind) {
        loop {
            self.skip_trivia();
            let start = self.pos;
            if let Some(kind) = self.one_token() {
                return (start, kind);
            }
        }
    }

    fn one_token(&mut self) -> Option<TokenKind> {
        let Some(b) = self.peek() else {
            return Some(TokenKind::Eof);
        };
        if (b == b'-' && self.peek_at(1) == Some(b'-'))
            || (b == b'+' && self.peek_at(1) == Some(b'+'))
        {
            return self.double_sign(b);
        }
        if let Some(kind) = self.two_char() {
            return Some(kind);
        }
        Some(match b {
            b'(' => self.single(TokenKind::LParen),
            b')' => self.single(TokenKind::RParen),
            b'{' => self.single(TokenKind::LBrace),
            b'}' => self.single(TokenKind::RBrace),
            b'[' => self.single(TokenKind::LBracket),
            b']' => self.single(TokenKind::RBracket),
            b';' => self.single(TokenKind::Semi),
            b'~' => self.single(TokenKind::Tilde),
            b'?' => self.single(TokenKind::Question),
            b'.' => self.single(TokenKind::Dot),
            b',' => self.single(TokenKind::Comma),
            b':' => self.single(TokenKind::Colon),
            b'+' => self.single(TokenKind::Plus),
            b'-' => self.single(TokenKind::Minus),
            b'*' => self.single(TokenKind::Star),
            b'/' => self.single(TokenKind::Slash),
            b'%' => self.single(TokenKind::Percent),
            b'&' => self.single(TokenKind::Amp),
            b'^' => self.single(TokenKind::Caret),
            b'|' => self.single(TokenKind::Pipe),
            b'!' => self.single(TokenKind::Bang),
            b'=' => self.single(TokenKind::Eq),
            b'<' => self.single(TokenKind::Lt),
            b'>' => self.single(TokenKind::Gt),
            b'"' => self.string(),
            b'\'' => self.char_lit(),
            _ if b.is_ascii_digit() => self.number(),
            _ if self.peek_char().is_some_and(is_ident_start) => {
                self.ident()?
            }
            _ if self.peek_char().is_some_and(is_non_ascii_ident_char) => {
                let start = self.pos;
                self.consume_ident_tail();
                self.report_non_ascii_ident(start);
                let word = self.file.src[start..self.pos].to_string();
                return Some(TokenKind::Ident(word));
            }
            _ => {
                let start = self.pos;
                self.bump_char();
                let span = Span::new(
                    self.file.id,
                    start as u32,
                    self.pos as u32,
                );
                let what = &self.file.src[start..self.pos];
                let shown = match what.chars().next() {
                    Some(c) if !c.is_ascii_graphic() => {
                        format!("`{what}` (U+{:04X})", c as u32)
                    }
                    _ => format!("`{what}`"),
                };
                self.sink.push(
                    Diagnostic::error(
                        codes::E1004,
                        format!("unexpected symbol {shown}"),
                        span,
                    )
                    .with_label("this character starts no token"),
                );
                return None;
            }
        })
    }

    /// Scans an ASCII identifier: an ASCII letter or underscore followed by
    /// ASCII letters, digits, or underscores.
    ///
    /// Follows maximal munch, so `print2` is one identifier rather
    /// than an identifier followed by a number. A trailing non-ASCII
    /// character is consumed into the same span and reported as a single
    /// `E1004` error rather than splitting the word.
    fn ident(&mut self) -> Option<TokenKind> {
        let start = self.pos;
        while let Some(c) = self.peek_char() {
            if is_ident_continue(c) {
                self.bump_char();
            } else {
                break;
            }
        }
        if self.peek_char().is_some_and(is_non_ascii_ident_char) {
            self.consume_ident_tail();
            self.report_non_ascii_ident(start);
            let word = self.file.src[start..self.pos].to_string();
            return Some(TokenKind::Ident(word));
        }
        let word = &self.file.src[start..self.pos];
        Some(match Keyword::from(word) {
            Some(kw) => TokenKind::Keyword(kw),
            None => TokenKind::Ident(word.to_string()),
        })
    }

    fn consume_ident_tail(&mut self) {
        while let Some(c) = self.peek_char() {
            if is_ident_continue(c) || is_non_ascii_ident_char(c) {
                self.bump_char();
            } else {
                break;
            }
        }
    }

    fn report_non_ascii_ident(&mut self, start: usize) {
        let span = Span::new(self.file.id, start as u32, self.pos as u32);
        let word = &self.file.src[start..self.pos];
        self.sink.push(
            Diagnostic::error(
                codes::E1004,
                format!("non-ASCII identifier `{word}`"),
                span,
            )
            .with_label(
                "identifiers may use only ASCII letters, digits, and '_'",
            )
            .with_help(
                "rename it using ASCII letters A-Z, a-z, digits 0-9, and '_'",
            ),
        );
    }

    /// Scans a string literal with optional `{...}` substitutions.
    ///
    /// Surrounding quotes are delimiters and excluded from the value.
    /// Substitutions are scanned here so the parser receives one token
    /// instead of bare braces that could be confused with blocks.
    fn string(&mut self) -> TokenKind {
        let open = self.pos;
        self.bump_char();
        let mut parts = Vec::new();
        let mut text = String::new();
        loop {
            match self.peek() {
                Some(b'"') => {
                    push_text(&mut parts, &mut text);
                    self.bump_char();
                    return TokenKind::Str(parts);
                }
                Some(b'{') => {
                    push_text(&mut parts, &mut text);
                    self.substitution(&mut parts);
                }
                Some(b'\\') => {
                    if let Some(c) = self.escape(true) {
                        text.push(c);
                    }
                }
                None | Some(b'\n') => {
                    let span = Span::new(
                        self.file.id,
                        open as u32,
                        self.pos as u32,
                    );
                    self.sink.push(
                        Diagnostic::error(
                            codes::E1001,
                            "unterminated string literal",
                            span,
                        )
                        .with_label(
                            "this string does not close before the \
                             end of the line",
                        )
                        .with_help("add the closing `\"`"),
                    );
                    push_text(&mut parts, &mut text);
                    return TokenKind::Str(parts);
                }
                _ => {
                    text.extend(self.peek_char());
                    self.bump_char();
                }
            }
        }
    }

    /// Skips whitespace and comments between tokens.
    fn skip_trivia(&mut self) {
        loop {
            match self.peek() {
                Some(b' ') | Some(b'\t') | Some(b'\n')
                | Some(b'\r') | Some(0x0b) | Some(0x0c) => {
                    self.bump_char();
                }
                Some(b'/') if self.peek_at(1) == Some(b'/') => {
                    while !matches!(self.peek(), None | Some(b'\n')) {
                        self.bump_char();
                    }
                }
                Some(b'/') if self.peek_at(1) == Some(b'*') => {
                    self.block_comment()
                }
                _ => return,
            }
        }
    }

    /// Scans a block comment with nesting depth tracking so commenting
    /// out code that already contains `/* */` works without prematurely
    /// ending the outer comment.
    fn block_comment(&mut self) {
        let start = self.pos;
        self.bump_char();
        self.bump_char();
        let mut depth = 1usize;
        while let Some(b) = self.peek() {
            if b == b'*' && self.peek_at(1) == Some(b'/') {
                self.bump_char();
                self.bump_char();
                depth -= 1;
                if depth == 0 {
                    return;
                }
            } else if b == b'/' && self.peek_at(1) == Some(b'*') {
                self.bump_char();
                self.bump_char();
                depth += 1;
            } else {
                self.bump_char();
            }
        }
        let span =
            Span::new(self.file.id, start as u32, self.pos as u32);
        self.sink.push(
            Diagnostic::error(
                codes::E1002,
                "unterminated block comment",
                span,
            )
            .with_label("this comment does not close")
            .with_help("add `*/` for every `/*`"),
        );
    }

    fn single(&mut self, kind: TokenKind) -> TokenKind {
        self.bump_char();
        kind
    }

    /// Reports `--` or `++` written as two adjacent signs.
    fn double_sign(&mut self, b: u8) -> Option<TokenKind> {
        let start = self.pos;
        self.bump_char();
        self.bump_char();
        let span = Span::new(
            self.file.id,
            start as u32,
            self.pos as u32,
        );
        let next_expr = self.next_starts_expression();
        if b == b'-' {
            self.sink.push(
                Diagnostic::error(
                    codes::E2015,
                    "`--` is not an operator",
                    span,
                )
                .with_label("a decrement is written `-= 1`")
                .with_help(
                    "write `i -= 1;`; a double minus is written `- -x`",
                ),
            );
            next_expr.then_some(TokenKind::Minus)
        } else {
            self.sink.push(
                Diagnostic::error(
                    codes::E2015,
                    "`++` is not an operator",
                    span,
                )
                .with_label("an increment is written `+= 1`")
                .with_help("write `i += 1;`"),
            );
            (self.after_value && next_expr).then_some(TokenKind::Plus)
        }
    }

    fn next_starts_expression(&self) -> bool {
        let mut at = self.pos;
        while let Some(b) = self.file.src.as_bytes().get(at).copied() {
            if b.is_ascii_whitespace() {
                at += 1;
                continue;
            }
            if b == b'/' {
                match self.file.src.as_bytes().get(at + 1).copied() {
                    Some(b'/') => return false,
                    Some(b'*') => return true,
                    _ => return true,
                }
            }
            return matches!(
                b,
                b'a'..=b'z'
                    | b'A'..=b'Z'
                    | b'_'
                    | b'0'..=b'9'
                    | b'('
                    | b'['
                    | b'"'
                    | b'\''
                    | b'~'
                    | b'-'
                    | b'!'
                    | b'*'
                    | b'&'
            );
        }
        false
    }

    fn peek(&self) -> Option<u8> {
        self.file.src.as_bytes().get(self.pos).copied()
    }

    /// Peeks the next Unicode scalar value.
    fn peek_char(&self) -> Option<char> {
        self.file.src[self.pos..].chars().next()
    }

    fn peek_at(&self, n: usize) -> Option<u8> {
        self.file.src.as_bytes().get(self.pos + n).copied()
    }

    /// Advances by one full Unicode scalar value rather than a single
    /// byte so multi-byte characters are never split.
    fn bump_char(&mut self) {
        if let Some(c) = self.file.src[self.pos..].chars().next() {
            self.pos += c.len_utf8();
        }
    }
}

/// Returns whether a token can end a value expression.
fn token_ends_value(kind: &TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Ident(_)
            | TokenKind::Int(_)
            | TokenKind::Dec(_)
            | TokenKind::Float(_)
            | TokenKind::Char(_)
            | TokenKind::Str(_)
            | TokenKind::Keyword(Keyword::True | Keyword::False)
            | TokenKind::RParen
            | TokenKind::RBracket
            | TokenKind::RBrace
    )
}

/// Returns whether `c` may start an identifier (an ASCII letter or
/// underscore).
fn is_ident_start(c: char) -> bool {
    c == '_' || c.is_ascii_alphabetic()
}

fn is_ident_continue(c: char) -> bool {
    is_ident_start(c) || c.is_ascii_digit()
}


/// Returns whether `c` is a non-ASCII character consumed into a rejected
/// identifier word so a bad symbol never splits into a second token.
fn is_non_ascii_ident_char(c: char) -> bool {
    !c.is_ascii()
}

#[cfg(test)]
mod tests {
    use super::*;

    pub(super) fn kinds(src: &str) -> Vec<TokenKind> {
        let file = SourceFile::new(0, "проба", src);
        let mut sink = Sink::new();
        Lexer::new(&file, &mut sink)
            .tokenize()
            .into_iter()
            .map(|t| t.kind)
            .collect()
    }

    pub(super) fn errors(src: &str) -> usize {
        let file = SourceFile::new(0, "проба", src);
        let mut sink = Sink::new();
        let _ = Lexer::new(&file, &mut sink).tokenize();
        sink.error_count()
    }

    pub(super) fn text(s: &str) -> TokenKind {
        TokenKind::Str(vec![StrPart::Text(s.to_string())])
    }

    #[test]
    fn hello_tokenizes() {
        assert_eq!(
            kinds("main() { fortis_print(\"Привет\"); }"),
            vec![
                TokenKind::Ident("main".into()),
                TokenKind::LParen,
                TokenKind::RParen,
                TokenKind::LBrace,
                TokenKind::Ident("fortis_print".into()),
                TokenKind::LParen,
                text("Привет"),
                TokenKind::RParen,
                TokenKind::Semi,
                TokenKind::RBrace,
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn identifier_munched_whole() {
        assert_eq!(
            kinds("print2"),
            vec![TokenKind::Ident("print2".into()), TokenKind::Eof]
        );
    }

    #[test]
    fn identifiers_are_ascii_only_and_reject_non_ascii_words() {
        assert_eq!(
            kinds("_ _x print2 if_count"),
            vec![
                TokenKind::Ident("_".into()),
                TokenKind::Ident("_x".into()),
                TokenKind::Ident("print2".into()),
                TokenKind::Ident("if_count".into()),
                TokenKind::Eof,
            ]
        );
        for bad in ["счёт_2", "λ", "Точка", "foo_счёт", "iТочка", "x₂", "Ω"] {
            assert_eq!(errors(bad), 1, "{bad}");
        }
        assert_eq!(errors("// русский комментарий\nmain() { fortis_print(\"один\"); }"), 0);
        assert_eq!(errors("c as char = 'λ';"), 0);
        for odd in ['\u{200B}', '\u{00A0}', '\u{202E}', '\u{2028}'] {
            assert_eq!(errors(&format!("a{odd}b")), 1, "{odd:?}");
        }
        assert_eq!(errors("\u{0301}x"), 1);
    }

    #[test]
    fn combining_marks_stay_inside_one_rejected_word() {
        assert_eq!(errors("नमस्ते"), 1);
        assert_eq!(
            kinds("नमस्ते"),
            vec![TokenKind::Ident("नमस्ते".into()), TokenKind::Eof]
        );
        assert_eq!(errors("x\u{0301}"), 1);
        assert_eq!(
            kinds("x\u{0301}"),
            vec![TokenKind::Ident("x\u{0301}".into()), TokenKind::Eof]
        );
    }

    #[test]
    fn non_ascii_symbols_and_bidi_are_one_rejected_word() {
        assert_eq!(errors("∑ as int = 1;"), 1);
        assert_eq!(
            kinds("∑ as int = 1;")[0],
            TokenKind::Ident("∑".into())
        );
        assert_eq!(errors("😀 as int = 1;"), 1);
        assert_eq!(
            kinds("😀 as int = 1;")[0],
            TokenKind::Ident("😀".into())
        );
        assert_eq!(errors("x\u{202E}y as int = 1;"), 1);
        assert_eq!(
            kinds("x\u{202E}y as int = 1;")[0],
            TokenKind::Ident("x\u{202E}y".into())
        );
    }

    #[test]
    fn keywords_are_not_identifiers() {
        assert_eq!(
            kinds("as mut shadow true false assign"),
            vec![
                TokenKind::Keyword(Keyword::As),
                TokenKind::Keyword(Keyword::Mut),
                TokenKind::Keyword(Keyword::Shadow),
                TokenKind::Keyword(Keyword::True),
                TokenKind::Keyword(Keyword::False),
                TokenKind::Ident("assign".into()),
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn two_char_operators_win_over_one() {
        assert_eq!(
            kinds("== != <= >= << >> && ||"),
            vec![
                TokenKind::EqEq,
                TokenKind::BangEq,
                TokenKind::LtEq,
                TokenKind::GtEq,
                TokenKind::Shl,
                TokenKind::Shr,
                TokenKind::AmpAmp,
                TokenKind::PipePipe,
                TokenKind::Eof,
            ]
        );
        assert_eq!(
            kinds("= < > & |"),
            vec![
                TokenKind::Eq,
                TokenKind::Lt,
                TokenKind::Gt,
                TokenKind::Amp,
                TokenKind::Pipe,
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn compound_assignment_signs_are_one_token() {
        assert_eq!(
            kinds("+= -= *= /= %= &= |= ^= <<= >>="),
            vec![
                TokenKind::PlusEq,
                TokenKind::MinusEq,
                TokenKind::StarEq,
                TokenKind::SlashEq,
                TokenKind::PercentEq,
                TokenKind::AmpEq,
                TokenKind::PipeEq,
                TokenKind::CaretEq,
                TokenKind::ShlEq,
                TokenKind::ShrEq,
                TokenKind::Eof,
            ]
        );
        assert_eq!(
            kinds("<= >= << // x"),
            vec![
                TokenKind::LtEq,
                TokenKind::GtEq,
                TokenKind::Shl,
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn block_comments_nest() {
        assert_eq!(
            kinds("/* a /* b */ c */ x"),
            vec![TokenKind::Ident("x".into()), TokenKind::Eof]
        );
        assert_eq!(errors("/* a /* b */ x"), 1);
    }

    #[test]
    fn every_lexical_failure_names_its_rule() {
        for (src, wanted) in [
            ("\"забыли кавычку", codes::E1001),
            ("/* забыли закрыть", codes::E1002),
            ("''", codes::E1003),
            ("@", codes::E1004),
            ("'ab'", codes::E1005),
            ("\"{a\"", codes::E1006),
            ("\"a\\qb\"", codes::E1007),
            ("'\\q'", codes::E1007),
            ("\"\\u{D800}\"", codes::E1008),
            ("\"\\u41\"", codes::E1008),
        ] {
            let file = SourceFile::new(0, "проба", src);
            let mut sink = Sink::new();
            let _ = Lexer::new(&file, &mut sink).tokenize();
            let found: Vec<_> =
                sink.diagnostics().iter().map(|d| d.code).collect();
            assert_eq!(found, vec![wanted], "{src:?}");
        }
    }

    #[test]
    fn unterminated_are_reported() {
        assert_eq!(errors("\"забыли кавычку"), 1);
        assert_eq!(errors("/* забыли закрыть"), 1);
        assert_eq!(errors("\"забыли скобку {a\""), 1);
    }

    #[test]
    fn one_typo_one_message() {
        assert_eq!(errors("main() { @ @ }"), 2);
    }

    #[test]
    fn spans_cover_tokens() {
        let file = SourceFile::new(0, "проба", "main()");
        let mut sink = Sink::new();
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        assert_eq!((tokens[0].span.start, tokens[0].span.end), (0, 4));
        assert_eq!((tokens[1].span.start, tokens[1].span.end), (4, 5));
    }

    #[test]
    fn a_token_after_an_invalid_symbol_has_its_own_span() {
        for (src, wanted) in [
            ("main() {\n    @ +\n}", TokenKind::Plus),
            ("main() {\n    @ )\n}", TokenKind::RParen),
        ] {
            let file = SourceFile::new(0, "проба", src);
            let mut sink = Sink::new();
            let tokens = Lexer::new(&file, &mut sink).tokenize();
            let at = src.rfind(|c| c == '+' || c == ')').unwrap();
            let token = tokens
                .iter()
                .rev()
                .find(|t| t.kind == wanted)
                .expect("token");
            assert_eq!(
                (token.span.start, token.span.end),
                (at as u32, at as u32 + 1)
            );
        }
    }
}

impl<'a> Lexer<'a> {
    /// Scans an integer, float, or decimal literal.
    ///
    /// Digits are preserved as text because the lexer does not know
    /// the expected width (for example, `200` fits in `u8` but not
    /// `i8`). For `decimal`, preserving digits avoids losing precision
    /// through `f64`.
    fn number(&mut self) -> TokenKind {
        let start = self.pos;
        fn digit(b: Option<u8>) -> bool {
            matches!(b, Some(c) if c.is_ascii_digit() || c == b'_')
        }
        while digit(self.peek()) {
            self.bump_char();
        }
        let mut fractional = false;
        if self.peek() == Some(b'.')
            && matches!(self.peek_at(1), Some(b) if b.is_ascii_digit())
        {
            fractional = true;
            self.bump_char();
            while digit(self.peek()) {
                self.bump_char();
            }
        }
        let end = self.pos;
        let raw = &self.file.src[start..end];
        let bytes = raw.as_bytes();
        let bad = bytes.iter().enumerate().any(|(i, &b)| {
            b == b'_'
                && !(i > 0
                    && bytes[i - 1].is_ascii_digit()
                    && i + 1 < bytes.len()
                    && bytes[i + 1].is_ascii_digit())
        });
        if bad {
            let span = Span::new(
                self.file.id,
                start as u32,
                end as u32,
            );
            self.sink.push(
                Diagnostic::error(
                    codes::E1009,
                    "an underscore in a number must stand between two digits",
                    span,
                )
                .with_label("this underscore separates no digits")
                .with_note(
                    "write `1_000_000`; a lone underscore is not a number",
                ),
            );
        }
        let digits: String = raw.replace('_', "");
        if self.peek() == Some(b'd') {
            self.bump_char();
            return TokenKind::Dec(digits);
        }
        if fractional {
            TokenKind::Float(digits)
        } else {
            TokenKind::Int(digits)
        }
    }
}

impl<'a> Lexer<'a> {
    /// Scans two-character operators before single-character ones so
    /// `<=` is not split into `<` and `=`, and `&&` is not split into
    /// two `&`.
    fn two_char(&mut self) -> Option<TokenKind> {
        if let Some(kind) = self.three_char() {
            return Some(kind);
        }
        let kind = match (self.peek()?, self.peek_at(1)?) {
            (b':', b':') => TokenKind::ColonColon,
            (b'.', b'.') => TokenKind::DotDot,
            (b'=', b'=') => TokenKind::EqEq,
            (b'=', b'>') => TokenKind::FatArrow,
            (b'!', b'=') => TokenKind::BangEq,
            (b'<', b'=') => TokenKind::LtEq,
            (b'>', b'=') => TokenKind::GtEq,
            (b'<', b'<') => TokenKind::Shl,
            (b'>', b'>') => TokenKind::Shr,
            (b'&', b'&') => TokenKind::AmpAmp,
            (b'|', b'|') => TokenKind::PipePipe,
            (b'+', b'=') => TokenKind::PlusEq,
            (b'-', b'=') => TokenKind::MinusEq,
            (b'*', b'=') => TokenKind::StarEq,
            (b'/', b'=') => TokenKind::SlashEq,
            (b'%', b'=') => TokenKind::PercentEq,
            (b'&', b'=') => TokenKind::AmpEq,
            (b'|', b'=') => TokenKind::PipeEq,
            (b'^', b'=') => TokenKind::CaretEq,
            _ => return None,
        };
        self.bump_char();
        self.bump_char();
        Some(kind)
    }
}

impl<'a> Lexer<'a> {
    /// Scans three-character compound shift assignments: `<<=` and
    /// `>>=`.
    fn three_char(&mut self) -> Option<TokenKind> {
        let kind = match (
            self.peek()?,
            self.peek_at(1)?,
            self.peek_at(2)?,
        ) {
            (b'<', b'<', b'=') => TokenKind::ShlEq,
            (b'>', b'>', b'=') => TokenKind::ShrEq,
            _ => return None,
        };
        self.bump_char();
        self.bump_char();
        self.bump_char();
        Some(kind)
    }
}

impl<'a> Lexer<'a> {
    /// Scans a character literal: one Unicode scalar value in single
    /// quotes. Multi-byte characters are valid `char` values just like
    /// ASCII ones.
    fn char_lit(&mut self) -> TokenKind {
        let open = self.pos;
        self.bump_char();
        let value = match self.file.src[self.pos..].chars().next() {
            Some('\'') | None => {
                if self.peek() == Some(b'\'') {
                    self.bump_char();
                }
                let span = Span::new(
                    self.file.id,
                    open as u32,
                    self.pos as u32,
                );
                self.sink.push(
                    Diagnostic::error(
                        codes::E1003,
                        "empty character literal",
                        span,
                    )
                    .with_label(
                        "there is no character between the quotes",
                    )
                    .with_help("write one character, or use a string"),
                );
                return TokenKind::Char('?');
            }
            Some('\\') => self.escape(false).unwrap_or('?'),
            Some(c) => {
                self.bump_char();
                c
            }
        };
        if self.peek() == Some(b'\'') {
            self.bump_char();
        } else {
            while !matches!(
                self.peek(),
                None | Some(b'\'') | Some(b'\n')
            ) {
                self.bump_char();
            }
            let span =
                Span::new(self.file.id, open as u32, self.pos as u32);
            if self.peek() == Some(b'\'') {
                self.bump_char();
            }
            self.sink.push(
                Diagnostic::error(
                    codes::E1005,
                    "more than one character in a char literal",
                    span,
                )
                .with_label(
                    "this literal holds more than one character",
                )
                .with_help(
                    "write one character, or use a string with \
                     double quotes",
                ),
            );
        }
        TokenKind::Char(value)
    }
}

/// Pushes the accumulated text segment onto `parts` if non-empty.
///
/// Empty segments are skipped so `"{a}{b}"` produces two expression
/// parts rather than empty strings around them.
fn push_text(parts: &mut Vec<StrPart>, text: &mut String) {
    if !text.is_empty() {
        parts.push(StrPart::Text(std::mem::take(text)));
    }
}

impl<'a> Lexer<'a> {
    /// Extracts a braced substitution expression as raw text along
    /// with its source span, leaving parsing to the parser so
    /// diagnostics inside the substitution still point to the original
    /// location.
    fn substitution(&mut self, parts: &mut Vec<StrPart>) {
        self.bump_char();
        let from = self.pos;
        let mut depth = 1usize;
        while let Some(b) = self.peek() {
            if self.skipped_aside() {
                continue;
            }
            if b == b'{' {
                depth += 1;
            } else if b == b'}' {
                depth -= 1;
                if depth == 0 {
                    break;
                }
            } else if b == b'"' || b == b'\n' {
                break;
            }
            self.bump_char();
        }
        let span =
            Span::new(self.file.id, from as u32, self.pos as u32);
        if self.peek() != Some(b'}') {
            self.sink.push(
                Diagnostic::error(
                    codes::E1006,
                    "unterminated substitution in string",
                    span,
                )
                .with_label("this substitution does not close")
                .with_help("add `}` before the end of the line"),
            );
        } else {
            self.bump_char();
        }
        parts.push(StrPart::Expr(
            self.file.src[from..span.end as usize].to_string(),
            span,
        ));
    }

    /// Parses a backslash escape sequence.
    ///
    /// The escape set is closed; unknown escapes are errors rather
    /// than guesses. `\u{...}` inserts a character by Unicode scalar
    /// value, and a backslash before a newline continues the line by
    /// discarding the line break and following indentation.
    ///
    /// Returns the decoded character, or `None` for a line
    /// continuation or after reporting an error.
    fn escape(&mut self, in_string: bool) -> Option<char> {
        let start = self.pos;
        self.bump_char();
        let plain = match self.peek() {
            Some(b'"') => Some('"'),
            Some(b'\'') => Some('\''),
            Some(b'\\') => Some('\\'),
            Some(b'n') => Some('\n'),
            Some(b't') => Some('\t'),
            Some(b'r') => Some('\r'),
            Some(b'0') => Some('\0'),
            Some(b'{') => Some('{'),
            Some(b'}') => Some('}'),
            _ => None,
        };
        if let Some(c) = plain {
            self.bump_char();
            return Some(c);
        }
        if self.peek() == Some(b'u') {
            return self.unicode(start);
        }
        if in_string && self.continuation() {
            return None;
        }
        if self.peek().is_some_and(|c| c != b'\n') {
            self.bump_char();
        }
        self.unknown_escape(start);
        None
    }

    /// Consumes a line continuation after a backslash (`\n` or `\r\n`
    /// plus leading indentation on the next line). Returns whether a
    /// continuation occurred.
    fn continuation(&mut self) -> bool {
        let at = usize::from(self.peek() == Some(b'\r'));
        if self.peek_at(at) != Some(b'\n') {
            return false;
        }
        for _ in 0..=at {
            self.bump_char();
        }
        while matches!(self.peek(), Some(b' ') | Some(b'\t')) {
            self.bump_char();
        }
        true
    }

    /// Parses `\u{...}`: 1 to 6 hexadecimal digits forming a valid
    /// Unicode scalar value (excluding surrogates).
    fn unicode(&mut self, start: usize) -> Option<char> {
        self.bump_char();
        let mut digits = String::new();
        let braced = self.peek() == Some(b'{');
        if braced {
            self.bump_char();
            while let Some(c) = self.peek_char() {
                if !c.is_ascii_hexdigit() {
                    break;
                }
                digits.push(c);
                self.bump_char();
            }
        }
        let closed = braced && self.peek() == Some(b'}');
        if closed {
            self.bump_char();
        }
        let value = u32::from_str_radix(&digits, 16).ok();
        let fits = closed && (1..=6).contains(&digits.len());
        let found = value.filter(|_| fits).and_then(char::from_u32);
        if let Some(c) = found {
            return Some(c);
        }
        let at =
            Span::new(self.file.id, start as u32, self.pos as u32);
        let shown = &self.file.src[start..self.pos];
        let says = if fits {
            format!("`{shown}` is not a Unicode scalar value")
        } else {
            format!("malformed escape `{shown}`")
        };
        self.sink.push(
            Diagnostic::error(codes::E1008, says, at)
                .with_label("this escape names no character")
                .with_note(
                    "write `\\u{` with one to six hex digits and `}`: \
                     up to 10FFFF, not a surrogate",
                ),
        );
        None
    }

    /// Reports an unknown escape sequence with its span and the valid
    /// set.
    fn unknown_escape(&mut self, start: usize) {
        let at =
            Span::new(self.file.id, start as u32, self.pos as u32);
        let shown = &self.file.src[start..self.pos];
        self.sink.push(
            Diagnostic::error(
                codes::E1007,
                format!("unknown escape `{shown}`"),
                at,
            )
            .with_label("this escape is not in the language")
            .with_note(
                "escapes are \\\" \\' \\\\ \\n \\t \\r \\0 \\{ \\} \
                 \\u{…}",
            ),
        );
    }

    /// Returns whether a char literal closes before the end of the line.
    ///
    /// Checked before skipping over it so an unclosed quote inside a
    /// substitution is reported as a typo. Backslash escapes the next
    /// character so `\'` does not close the literal prematurely.
    fn closes(&self, quote: u8) -> bool {
        let mut at = 1;
        while let Some(c) = self.peek_at(at) {
            if c == b'\n' {
                return false;
            }
            if c == quote {
                return true;
            }
            at += if c == b'\\' { 2 } else { 1 };
        }
        false
    }

    fn skip_closed_literal(&mut self, quote: u8) {
        self.bump_char();
        while let Some(c) = self.peek() {
            if c == b'\n' {
                break;
            }
            self.bump_char();
            if c == quote {
                break;
            }
            if c == b'\\' && self.peek() != Some(b'\n') {
                self.bump_char();
            }
        }
    }

    fn skip_line_comment(&mut self) {
        while !matches!(self.peek(), None | Some(b'\n')) {
            self.bump_char();
        }
    }

    fn skip_block_comment_in_line(&mut self) {
        self.bump_char();
        self.bump_char();
        let mut deep = 1usize;
        while deep > 0 {
            match (self.peek(), self.peek_at(1)) {
                (Some(b'/'), Some(b'*')) => {
                    deep += 1;
                    self.bump_char();
                    self.bump_char();
                }
                (Some(b'*'), Some(b'/')) => {
                    deep -= 1;
                    self.bump_char();
                    self.bump_char();
                }
                (Some(b'\n'), _) | (None, _) => break,
                (Some(_), _) => self.bump_char(),
            }
        }
    }

    fn skip_string_indent(&mut self) {
        while matches!(self.peek(), Some(b' ') | Some(b'\t')) {
            self.bump_char();
        }
    }

    fn skip_string_escape(&mut self) {
        self.bump_char();
        match self.peek() {
            Some(b'u') => {
                self.bump_char();
                if self.peek() == Some(b'{') {
                    self.bump_char();
                    while matches!(
                        self.peek(),
                        Some(c) if c.is_ascii_hexdigit()
                    ) {
                        self.bump_char();
                    }
                    if self.peek() == Some(b'}') {
                        self.bump_char();
                    }
                }
            }
            Some(b'\r') => {
                self.bump_char();
                if self.peek() == Some(b'\n') {
                    self.bump_char();
                }
                self.skip_string_indent();
            }
            Some(b'\n') => {
                self.bump_char();
                self.skip_string_indent();
            }
            Some(_) => {
                self.bump_char();
            }
            None => {}
        }
    }

    /// Skips a double-quoted literal starting at `self.pos`, including any
    /// substitutions inside it. Restores the cursor and returns false when
    /// the literal does not close before the end of the line.
    fn skip_nested_string(&mut self) -> bool {
        let start = self.pos;
        self.bump_char();
        let mut frames = vec![0usize];
        while let Some(&state) = frames.last() {
            if state == 0 {
                match self.peek() {
                    Some(b'"') => {
                        self.bump_char();
                        frames.pop();
                    }
                    Some(b'{') => {
                        self.bump_char();
                        frames.push(1);
                    }
                    Some(b'\\') => self.skip_string_escape(),
                    Some(b'\n') | None => break,
                    Some(_) => {
                        self.bump_char();
                    }
                }
            } else {
                match self.peek() {
                    Some(b'"') => {
                        self.bump_char();
                        frames.push(0);
                    }
                    Some(b'\'') => {
                        if self.closes(b'\'') {
                            self.skip_closed_literal(b'\'');
                        } else {
                            self.bump_char();
                        }
                    }
                    Some(b'/') if self.peek_at(1) == Some(b'*') => {
                        self.skip_block_comment_in_line();
                    }
                    Some(b'/') if self.peek_at(1) == Some(b'/') => {
                        self.skip_line_comment();
                    }
                    Some(b'{') => {
                        self.bump_char();
                        *frames.last_mut().unwrap() = state + 1;
                    }
                    Some(b'}') => {
                        self.bump_char();
                        if state == 1 {
                            frames.pop();
                        } else {
                            *frames.last_mut().unwrap() = state - 1;
                        }
                    }
                    Some(b'\n') | None => break,
                    Some(_) => {
                        self.bump_char();
                    }
                }
            }
        }
        if frames.is_empty() {
            true
        } else {
            self.pos = start;
            false
        }
    }

    /// Skips a construct whose braces do not count toward substitution
    /// nesting (such as a nested literal or comment). Returns whether
    /// the cursor advanced, positioned immediately after the construct.
    fn skipped_aside(&mut self) -> bool {
        match (self.peek(), self.peek_at(1)) {
            (Some(b'/'), Some(b'*')) => {
                self.skip_block_comment_in_line();
                true
            }
            (Some(b'/'), Some(b'/')) => {
                self.skip_line_comment();
                true
            }
            (Some(b'\''), _) if self.closes(b'\'') => {
                self.skip_closed_literal(b'\'');
                true
            }
            (Some(b'"'), _) => self.skip_nested_string(),
            _ => false,
        }
    }
}

#[cfg(test)]
mod literal_tests {
    use super::tests::{errors, kinds, text};
    use super::*;

    #[test]
    fn a_long_run_of_junk_does_not_eat_the_stack() {
        let junk = "@".repeat(10_000);
        assert_eq!(errors(&junk), 10_000);
    }

    #[test]
    fn a_substitution_does_not_make_a_string_multiline() {
        assert_eq!(errors("\"{1 /* here\nnext_line */ + 2}\""), 3);
    }

    #[test]
    fn a_brace_inside_a_comment_does_not_close_a_substitution() {
        assert_eq!(
            kinds("\"{1 /* } */ + 2}\""),
            vec![
                TokenKind::Str(vec![StrPart::Expr(
                    "1 /* } */ + 2".into(),
                    Span::new(0, 2, 15)
                )]),
                TokenKind::Eof
            ]
        );
    }

    #[test]
    fn a_brace_inside_a_char_literal_does_not_close_it_either() {
        assert_eq!(
            kinds("\"{'}'}\""),
            vec![
                TokenKind::Str(vec![StrPart::Expr(
                    "'}'".into(),
                    Span::new(0, 2, 5)
                )]),
                TokenKind::Eof
            ]
        );
    }

    #[test]
    fn numbers_keep_their_digits() {
        assert_eq!(
            kinds("42 3.14 19.99d 1_000"),
            vec![
                TokenKind::Int("42".into()),
                TokenKind::Float("3.14".into()),
                TokenKind::Dec("19.99".into()),
                TokenKind::Int("1000".into()),
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn dot_belongs_to_number_only_before_a_digit() {
        assert_eq!(
            kinds("1.foo"),
            vec![
                TokenKind::Int("1".into()),
                TokenKind::Dot,
                TokenKind::Ident("foo".into()),
                TokenKind::Eof,
            ]
        );
    }

    /// Each escape decodes to one character, line continuations emit
    /// none, and `\{` does not start a substitution.
    #[test]
    fn escapes_become_one_character_each() {
        let cases = [
            ("\"a\\\"b\"", "a\"b"),
            ("\"\\\\\"", "\\"),
            ("\"\\n\\t\\r\\0\"", "\n\t\r\0"),
            ("\"\\{x\\}\"", "{x}"),
            ("\"\\u{41}\\u{1F600}\"", "A\u{1F600}"),
            ("\"ab\\\n    cd\"", "abcd"),
            ("\"ab\\\r\n\tcd\"", "abcd"),
        ];
        for (src, want) in cases {
            assert_eq!(kinds(src)[0], text(want), "{src:?}");
        }
        assert_eq!(kinds("'\\''")[0], TokenKind::Char('\''));
        assert_eq!(kinds("'\\u{42}'")[0], TokenKind::Char('B'));
    }

    /// An escaped quote inside a nested string does not terminate the
    /// enclosing substitution.
    #[test]
    fn an_escaped_quote_inside_a_substitution_stays_inside() {
        let found = kinds("\"{f(\"a\\\"b\")}\"");
        assert_eq!(errors("\"{f(\"a\\\"b\")}\""), 0, "{found:?}");
    }

    #[test]
    fn a_quoted_brace_in_a_nested_substitution_stays_inside() {
        let src = r#""{ "{s == "}"}" }""#;
        assert_eq!(errors(src), 0, "{:?}", kinds(src));
        let src = r#""{ "{s == "\{"}" }""#;
        assert_eq!(errors(src), 0, "{:?}", kinds(src));
    }

    #[test]
    fn char_literal_holds_one_scalar() {
        assert_eq!(
            kinds("'я'"),
            vec![TokenKind::Char('я'), TokenKind::Eof]
        );
        assert_eq!(errors("'ab'"), 1);
        assert_eq!(errors("''"), 1);
    }

    #[test]
    fn string_splits_into_text_and_expressions() {
        let k = kinds("\"итого: {a + b} руб\"");
        let TokenKind::Str(parts) = &k[0] else {
            panic!("ожидалась строка, а не {:?}", k[0]);
        };
        assert_eq!(parts.len(), 3);
        assert!(
            matches!(&parts[0], StrPart::Text(t) if t == "итого: ")
        );
        assert!(
            matches!(&parts[1], StrPart::Expr(e, _) if e == "a + b")
        );
        assert!(matches!(&parts[2], StrPart::Text(t) if t == " руб"));
    }

    #[test]
    fn adjacent_substitutions_leave_no_empty_text() {
        let k = kinds("\"{a}{b}\"");
        let TokenKind::Str(parts) = &k[0] else {
            panic!()
        };
        assert_eq!(parts.len(), 2);
    }
}

#[cfg(test)]
mod range_tests {
    use super::tests::kinds;
    use super::*;

    #[test]
    fn two_dots_are_one_sign() {
        assert_eq!(
            kinds("0..3 a.. 1.5..2"),
            vec![
                TokenKind::Int("0".into()),
                TokenKind::DotDot,
                TokenKind::Int("3".into()),
                TokenKind::Ident("a".into()),
                TokenKind::DotDot,
                TokenKind::Float("1.5".into()),
                TokenKind::DotDot,
                TokenKind::Int("2".into()),
                TokenKind::Eof,
            ]
        );
    }
}

#[cfg(test)]
mod module_tests {
    use super::tests::kinds;
    use super::*;

    #[test]
    fn two_colons_are_one_sign() {
        assert_eq!(
            kinds("a::b"),
            vec![
                TokenKind::Ident("a".into()),
                TokenKind::ColonColon,
                TokenKind::Ident("b".into()),
                TokenKind::Eof,
            ]
        );
        assert_eq!(
            kinds("a:b"),
            vec![
                TokenKind::Ident("a".into()),
                TokenKind::Colon,
                TokenKind::Ident("b".into()),
                TokenKind::Eof,
            ]
        );
    }
}
