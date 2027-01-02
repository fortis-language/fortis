//! Recursive-descent parser converting a token stream into an AST.
//!
//! Each grammar rule corresponds to a single parsing method whose doc comment
//! repeats the rule. The complete grammar is summarized below.
//!
//! ```text
//! program          = { test | use_decl
//!                    | [ visibility ] top_decl
//!                    | visibility "{" { top_decl } "}" } EOF
//! top_decl         = const_decl | type_decl | enum_decl | function
//! visibility       = "public" | "private"
//! test             = ( "test" | "scenario" ) ident block
//! use_decl         = "use" ident { "::" ident } ";"
//! const_decl       = "const" ident "as" type "=" expr ";"
//!
//! type_decl        = ( ( "struct" | "entity" ) ident
//!                    [ "<" ident { "," ident } ">" ] | "cell" ident )
//!                    "{" { [ visibility ] member
//!                    | visibility "{" { member } "}" } "}"
//! member           = field | constructor | method
//! field            = ident "as" [ "mut" ] type [ "=" expr ] ";"
//! constructor      = "make" "(" [ params ] ")" [ "as" type ]
//!                    [ contract ] fn_body
//! method           = [ "atomic" ] [ "mut" ] "state" "." ident
//!                    "(" [ params ] ")" [ "as" type ] [ contract ] fn_body
//!
//! enum_decl        = "enum" ident "{" variant { "," variant } [ "," ] "}"
//! variant          = ident [ "(" variant_field { "," variant_field } ")" ]
//! variant_field    = ident "as" type
//!
//! function         = ident [ "<" ident { "," ident } ">" ] "("
//!                    [ params ] ")" [ result ] [ contract ] { clause }
//!                    fn_body
//! result           = [ ident ] "as" type
//! clause           = "requires" condition
//!                    | "ensures" ( condition | ensure_match )
//! ensure_match     = "match" expr "{" pattern "=>" condition
//!                    { "," pattern "=>" condition } [ "," ] "}"
//! nested_function  = ident "(" [ params ] ")" [ "as" type ]
//!                    [ contract ] fn_body
//! capture          = "capture" "(" ident [ ".copy" "()" ]
//!                    { "," ident [ ".copy" "()" ] } ")"
//! anon_function    = [ capture ] "(" [ params ] ")"
//!                    [ "as" type ] [ contract ] fn_body
//! params           = [ ident "as" [ "mut" ] type { "," ident "as"
//!                    [ "mut" ] type } [ "," ] ]
//! contract         = [ "(" contract_item { "," contract_item } ")" ]
//! contract_item    = ident
//! type             = "~" ( "(" type ")" | "()" [ "as" type ]
//!                      | type_path )
//!                    | core [ "~" fault_set ]
//! core             = "()" | "*" [ "mut" ] type
//!                    | "(" [ type { "," type } ] ")"
//!                      [ "as" ( type | "()" ) ]
//!                      [ "(" ident { "," ident } ")" ]
//!                    | type_path
//! fault_set        = "~" | type_path { "|" type_path } [ "|" "~" ]
//! type_path        = ident { "::" ident } [ "<" type { "," type } ">" ]
//!
//! block            = "{" { stmt } "}"
//! fn_body          = "{" { stmt } [ expr ] "}"
//!
//! stmt             = if_stmt | while_stmt | for_stmt | return_stmt
//!                    | assign_stmt | decl_stmt | expr ";"
//!                    | expr "~" ";" | "~" block
//!                    | "break" ";" | "continue" ";"
//!                    | "assert" expr ";" | "emit" expr ";"
//!                    | "invariant" expr ";"
//! if_stmt          = "if" condition block [ "else" ( if_stmt | block ) ]
//! while_stmt       = "while" condition block
//! for_stmt         = "for" binder [ "," binder ] "in" expr block
//! binder           = ident | "_"
//! return_stmt      = "return" [ expr | "~" ] ";"
//! assign_stmt      = assign_place ( "=" | "+=" | "-=" | "*=" | "/="
//!                    | "%=" | "&=" | "|=" | "^=" | "<<=" | ">>=" ) expr ";"
//! assign_place     = ( "*" unary | "(" assign_place ")" | ident )
//!                    { "::" ident | "[" expr "]" }
//! decl_stmt        = [ "shadow" ] ident "as" [ "mut" ] type "=" expr ";"
//! condition        = expr
//!
//! expr             = range
//! range            = or [ ".." [ or ] ] | ".." or
//!                    (the prefix form `..b` is allowed as a whole round
//!                    search rule, also in extra brackets)
//! or               = and { "||" and }
//! and              = equality { "&&" equality }
//! equality         = bit_or [ ( "==" | "!=" ) bit_or ]
//! bit_or           = bit_xor { "|" bit_xor }
//! bit_xor          = bit_and { "^" bit_and }
//! bit_and          = comparison { "&" comparison }
//! comparison       = shift { ( "<" | "<=" | ">" | ">=" ) shift }
//! shift            = sum { ( "<<" | ">>" ) sum }
//! sum              = product { ( "+" | "-" ) product }
//! product          = unary { ( "*" | "/" | "%" ) unary }
//! unary            = ( "-" | "!" | "&" [ "mut" ] | "*" ) unary
//!                    | primary
//! primary          = number | char | string | "true" | "false"
//!                    | match_expr | list | arena | create | ( "(" expr ")"
//!                    | variant_path | module_call | struct_lit | call
//!                    | name_path ) postfix
//!
//! match_expr       = "match" ( expr | block ) "{"
//!                    [ arm { "," arm } [ "," ] ] "}"
//! arm              = pattern "=>" ( fn_body | expr )
//! pattern          = "_" | "~" | ident "as" type
//!                    | record_pattern | variant_pattern | expr
//!                    ("(_)" and "(...)" around a name are wildcards and
//!                    constants as their kinds say: capitals are constants,
//!                    lower case names bind in a variant pattern)
//! record_pattern   = name_path "{"
//!                    [ field_pattern { "," field_pattern } [ "," ] ] "}"
//! variant_pattern  = name_path "::" ident "("
//!                    [ pattern { "," pattern } [ "," ] ] ")"
//! field_pattern    = ".." | ident [ "=" pattern ]
//!
//! postfix          = { index | "?" [ "~" fault ] | step | search
//!                    | "." "or_return" "(" ")" | method_call
//!                    | "(" [ args ] ")" | "::" ident }
//! index            = "[" expr "]"
//! step             = "." ( "then" | "when" | "or_else" ) step_block
//! step_block       = "{" [ "|" ident { "," ident } "|" ] { stmt } [ expr ] "}"
//!                    (a step without names has no bars: `{ ... }`, not
//!                    `{ || ... }`; `_` may repeat as a parameter)
//! search           = "." ( "find" | "any" | "count" | "keep" )
//!                    "(" [ expr { "," expr } [ "," ] ] ")"
//!                    | "." action "[" pattern [ "," ident ] "]" "(" expr ")"
//! action           = "find" | "any" | "count" | "keep" | "map" | "sum"
//!                    | "sort" | "sort_descending"
//!                    (round brackets hold ordinary expressions, never
//!                    patterns; square brackets hold a pattern)
//! method_call      = "." ident [ "~" ] "(" [ args ] ")"
//!
//! list             = "[" [ expr { "," expr } [ "," ] ] "]"
//! arena            = "arena" "(" expr "," expr ")" "{"
//!                    "|" ident "|" { stmt } [ expr ] "}"
//! create           = "create" name_path "("
//!                    [ expr { "," expr } [ "," ] ] ")"
//! variant_path     = name_path "::" ident [ "{" fields "}" ]
//! variant_call     = name_path "::" ident "(" expr ")"
//!                    (a variant with one field may be built in short
//!                    form; two or more fields need names)
//! module_call      = ( ident "::" name_path [ expr_type_args ]
//!                    | name_path expr_type_args "::" name_path )
//!                    "(" [ args ] ")"
//! struct_lit       = name_path "{" fields "}"
//! name_path        = ident { "::" ident }
//! call             = ident "(" [ args ] ")"
//! fields           = [ field_value { "," field_value } [ "," ] ]
//! field_value      = ident ( "=" expr | "~" )
//! args             = [ expr { "," expr } [ "," ] ]
//! ```
//!
//! Expressions have ten precedence levels, ordered from lowest (loosest binding)
//! to highest (tightest binding), each parsed by its own method.

use std::collections::HashSet;

use fortis_diagnostics::{Diagnostic, Sink, SourceFile, Span, codes};
use fortis_lexer::{Keyword, Lexer, StrPart as LexPart, Token, TokenKind};
use fortis_tree::{
    Anonymous, ArenaExpr, Arm, AssignStmt, BinOp, Block, Bound, Capture,
    Capability, ChainOp,
    ConstDecl,
    EnsureClause, EnumDecl, Expr, ExprKind, FaultExpr, Field, FieldPattern, ForStmt, ForValue, Function,
    GenericParam, GenericParamKind,
    IfStmt, InlineBlock, LetStmt, Make, MatchExpr, Method, NodeId, Param,
    Pattern, Program, ReturnStmt, SearchHead, SearchOp, Step, Stmt,
    StrPart, TestDecl, TestKind, TypeDecl, TypeExpr, TypeExprKind,
    TypeKind, UnOp, UseDecl, Variant, Vis, WhileStmt,
};

pub fn parse(tokens: Vec<Token>, sink: &mut Sink) -> Program {
    parser(tokens, sink).program()
}

fn brace_prefix(tokens: &[Token]) -> Vec<i64> {
    let mut out = Vec::with_capacity(tokens.len() + 1);
    let mut open = 0i64;
    out.push(0);
    for token in tokens {
        match token.kind {
            TokenKind::LBrace => open += 1,
            TokenKind::RBrace => open -= 1,
            _ => {}
        }
        out.push(open);
    }
    out
}

fn scan_names(
    tokens: &[Token],
    braces: &[i64],
) -> (HashSet<String>, HashSet<String>) {
    let mut modules = HashSet::new();
    modules.insert("std".to_string());
    let mut consts = HashSet::new();
    for (i, token) in tokens.iter().enumerate() {
        if braces.get(i).copied().unwrap_or(0) != 0 {
            continue;
        }
        match &token.kind {
            TokenKind::Keyword(Keyword::Use) => {
                let mut words = Vec::new();
                let mut j = i + 1;
                while let Some(next) = tokens.get(j) {
                    match &next.kind {
                        TokenKind::Ident(word) => {
                            words.push(word.clone());
                        }
                        TokenKind::Semi | TokenKind::Eof => break,
                        _ => {}
                    }
                    j += 1;
                }
                if let Some(first) = words.first() {
                    modules.insert(first.clone());
                }
                if let Some(last) = words.last() {
                    modules.insert(last.clone());
                }
            }
            TokenKind::Ident(word) if word == "const" => {
                if let Some(TokenKind::Ident(name)) =
                    tokens.get(i + 1).map(|t| &t.kind)
                {
                    consts.insert(name.clone());
                }
            }
            _ => {}
        }
    }
    (modules, consts)
}

fn parser(tokens: Vec<Token>, sink: &mut Sink) -> Parser<'_> {
    let braces = brace_prefix(&tokens);
    let (modules, consts) = scan_names(&tokens, &braces);
    Parser {
        tokens,
        braces,
        pos: 0,
        sink,
        depth: 0,
        peak: 0,
        next_id: 1,
        no_struct_lit: false,
        no_bare_block: false,
        in_substitution: false,
        prefix_range: false,
        dropped_arm: false,
        pattern_deep: false,
        tail_ok: false,
        tail_statement: false,
        enclosing: None,
        modules,
        consts,
    }
}

fn method_header(
    vis: Vis,
    atomic: bool,
    writes: bool,
    name: &str,
    params: &[Param],
    result: Option<&TypeExpr>,
    effects: Option<&Vec<(String, Span)>>,
) -> String {
    let mut out = String::new();
    match vis {
        Vis::Public => out.push_str("public "),
        Vis::Private => out.push_str("private "),
        Vis::Unspecified => {}
    }
    if atomic {
        out.push_str("atomic ");
    }
    if writes {
        out.push_str("mut ");
    }
    out.push_str("state.");
    out.push_str(name);
    out.push('(');
    let parts: Vec<String> = params
        .iter()
        .map(|p| {
            format!(
                "{} as {}{}",
                p.name,
                if p.is_mut { "mut " } else { "" },
                p.ty
            )
        })
        .collect();
    out.push_str(&parts.join(", "));
    out.push(')');
    if let Some(ty) = result {
        out.push_str(" as ");
        out.push_str(&ty.to_string());
    }
    if let Some(words) = effects {
        out.push_str(" (");
        out.push_str(
            &words
                .iter()
                .map(|(word, _)| word.as_str())
                .collect::<Vec<_>>()
                .join(", "),
        );
        out.push(')');
    }
    out
}

/// Parses a standalone type annotation without any surrounding declaration.
pub fn parse_type(source: &str) -> Option<TypeExpr> {
    let mut sink = Sink::new();
    let file = SourceFile::new(0, "", source);
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let mut parser = parser(tokens, &mut sink);
    let ty = parser.type_name("type name")?;
    (parser.at(&TokenKind::Eof) && !sink.has_errors()).then_some(ty)
}

struct Parser<'a> {
    tokens: Vec<Token>,
    braces: Vec<i64>,
    pos: usize,
    sink: &'a mut Sink,
    /// Current recursive nesting depth of the parser.
    depth: u32,
    /// Maximum AST depth reached, including loop-built chains whose leading nodes
    /// nest further after parsing.
    peak: u32,
    /// Next unique AST node id to assign (`0` is reserved for `NodeId::DUMMY`).
    next_id: u32,
    /// Disables struct literals at the current position.
    ///
    /// `Point { x = 1 }` and `if p { ... }` start identically (identifier followed by
    /// `{`), so struct literals are disallowed in `if`/`while` headers unless wrapped
    /// in parentheses.
    no_struct_lit: bool,
    /// Disables bare chain-step blocks at the current position.
    ///
    /// In `if p.or_else { 0 } > 5 { ... }`, the boundary between the step block and
    /// the statement body is ambiguous; wrap such steps in parentheses in headers.
    no_bare_block: bool,
    /// Whether the parser is inside a string interpolation fragment.
    ///
    /// Blocks are disallowed inside interpolations (e.g.
    /// `"{a.then { |v| v * 2 }.or(0)}"`) to avoid visually ambiguous nested braces.
    in_substitution: bool,
    /// Whether an open range may start with `..` (`..5`), only as a search rule.
    prefix_range: bool,
    /// Whether the just-parsed `match` arm used a removed pattern (already diagnosed
    /// and omitted from the AST).
    dropped_arm: bool,
    /// Whether a pattern parse stopped at the nesting limit so callers do not
    /// retry it as an expression.
    pattern_deep: bool,
    /// Whether a trailing expression without `;` is permitted (true inside arena
    /// bodies).
    tail_ok: bool,
    /// Whether the previous expression statement yielded a value.
    tail_statement: bool,
    /// Enclosing type declaration (`name` and generic parameters, e.g. `Box` and
    /// `Box<T>`) used to expand `State`.
    enclosing: Option<(String, Vec<String>)>,
    /// Module words of this file: every `use` path's first and last word, and `std`.
    modules: HashSet<String>,
    /// Constants declared in this file, by name.
    consts: HashSet<String>,
}

impl<'a> Parser<'a> {
    fn next_id(&mut self) -> NodeId {
        let id = NodeId(self.next_id);
        self.next_id = self.next_id.checked_add(1).expect("node id overflow");
        id
    }

    /// ```text
    /// program    = { test | use_decl
    ///              | [ visibility ] top_decl
    ///              | visibility "{" { top_decl } "}" } EOF
    /// top_decl   = const_decl | type_decl | enum_decl | function
    /// visibility = "public" | "private"
    /// ```
    fn program(&mut self) -> Program {
        let mut program = Program::default();
        let mut section = None;
        while !self.at(&TokenKind::Eof) {
            if section.is_some() && self.eat(&TokenKind::RBrace) {
                section = None;
                continue;
            }
            let before = self.pos;
            let Some(vis) = self.visibility(&mut section, false)
            else {
                continue;
            };
            if !self.top_declaration(&mut program, vis) {
                self.recover_to_declaration(
                    i64::from(section.is_some()),
                    before,
                );
            }
        }
        if section.is_some() {
            self.expect(&TokenKind::RBrace, "`}`");
        }
        program
    }

    fn top_declaration(&mut self, p: &mut Program, vis: Vis) -> bool {
        let at = self.peek().span;
        let proof = match self.peek().kind {
            TokenKind::Keyword(Keyword::Test) => Some(TestKind::Test),
            TokenKind::Keyword(Keyword::Scenario) => {
                Some(TestKind::Scenario)
            }
            _ => None,
        };
        if let Some(kind) = proof {
            self.forbid_visibility(vis, at);
            return self
                .test_decl(kind)
                .map(|d| p.tests.push(d))
                .is_some();
        }
        if self.at(&TokenKind::Keyword(Keyword::Use)) {
            self.forbid_visibility(vis, at);
            return self.use_decl().map(|u| p.uses.push(u)).is_some();
        }
        if self.at_word("surface") && self.next_is(&TokenKind::LBrace)
        {
            self.removed(
                at,
                "`surface { ... }` was removed",
                "use `public` or `private` on declarations or \
                 sections",
            );
            self.bump();
            self.skip_braces();
            return true;
        }
        if self.at_word("const") {
            let next = self.tokens.get(self.pos + 1).map(|t| &t.kind);
            if matches!(next, Some(TokenKind::LParen | TokenKind::Lt)) {
                return self
                    .function(vis)
                    .map(|f| p.functions.push(f))
                    .is_some();
            }
            if matches!(next, Some(TokenKind::Ident(_)))
                && !self.const_follows_a_name()
            {
                self.sink.push(
                    Diagnostic::error(
                        codes::E2016,
                        "`const` before a function is not allowed: \
                         declare an ordinary function with `pure`",
                        at,
                    )
                    .with_label(
                        "`const` declares a constant, not a \
                                 function",
                    )
                    .with_help("write `pure` on an ordinary function"),
                );
                self.bump();
                return self.function(vis).is_some();
            }
            return self
                .const_decl(vis)
                .map(|c| p.consts.push(c))
                .is_some();
        }
        if (self.at_word("struct")
            || self.at_word("entity")
            || self.at_word("cell"))
            && !matches!(
                self.tokens.get(self.pos + 1).map(|t| &t.kind),
                Some(TokenKind::LParen | TokenKind::Lt)
            )
        {
            let mut recovered = false;
            let made = self.type_decl(vis, &mut recovered);
            self.enclosing = None;
            return made.map(|t| p.types.push(t)).is_some() || recovered;
        }
        if self.at(&TokenKind::Keyword(Keyword::Enum)) {
            return self
                .enum_decl(vis)
                .map(|e| p.enums.push(e))
                .is_some();
        }
        if self.at_word("main") {
            self.forbid_visibility(vis, at);
        }
        self.function(vis).map(|f| p.functions.push(f)).is_some()
    }

    fn visibility(
        &mut self,
        section: &mut Option<Vis>,
        member: bool,
    ) -> Option<Vis> {
        let next = self.tokens.get(self.pos + 1).map(|t| &t.kind);
        let modifier = matches!(next, Some(TokenKind::LBrace))
            || if member {
                matches!(
                    next,
                    Some(TokenKind::Keyword(Keyword::Atomic | Keyword::Mut))
                ) || matches!(next, Some(TokenKind::Ident(n)) if n == "make")
                    || matches!(next, Some(TokenKind::Ident(_)))
                        && self.tokens.get(self.pos + 2).is_some_and(
                            |t| {
                                matches!(
                                    t.kind,
                                    TokenKind::Keyword(Keyword::As)
                                        | TokenKind::LParen
                                        | TokenKind::Dot
                                )
                            },
                        )
            } else {
                matches!(
                    next,
                    Some(
                        TokenKind::Ident(_)
                            | TokenKind::Keyword(
                                Keyword::Enum
                                    | Keyword::Use
                                    | Keyword::Test
                                    | Keyword::Scenario
                            )
                    )
                )
            };
        let Some(vis) = self.visibility_word().filter(|_| modifier)
        else {
            return Some(section.unwrap_or_default());
        };
        let at = self.bump().span;
        if section.is_some() {
            self.forbid_visibility(vis, at);
            if self.at(&TokenKind::LBrace) {
                self.skip_braces();
                return None;
            }
            return *section;
        }
        if self.eat(&TokenKind::LBrace) {
            *section = Some(vis);
            return None;
        }
        Some(vis)
    }

    fn visibility_word(&self) -> Option<Vis> {
        if self.at_word("public") {
            Some(Vis::Public)
        } else if self.at_word("private") {
            Some(Vis::Private)
        } else {
            None
        }
    }

    fn forbid_visibility(&mut self, vis: Vis, at: Span) {
        if vis != Vis::Unspecified {
            self.sink.push(
                Diagnostic::error(
                    codes::E8015,
                    "a visibility modifier is not allowed here",
                    at,
                )
                .with_note(
                    "put visibility on an eligible declaration \
                            or in a section of its own level",
                ),
            );
        }
    }

    fn skip_braces(&mut self) {
        self.bump();
        let mut depth = 1;
        while depth != 0 && !self.at(&TokenKind::Eof) {
            match self.bump().kind {
                TokenKind::LBrace => depth += 1,
                TokenKind::RBrace => depth -= 1,
                _ => {}
            }
        }
    }

    /// ```text
    /// test = ( "test" | "scenario" ) ident block
    /// ```
    ///
    /// Tests take no parameters and return no value; they report pass or fail.
    fn test_decl(&mut self, kind: TestKind) -> Option<TestDecl> {
        self.bump();
        let (name, name_span) = self.ident("check name")?;
        self.check_header(kind);
        let body = self.block()?;
        Some(TestDecl {
            kind,
            name,
            name_span,
            body,
        })
    }

    /// ```text
    /// use_decl = "use" ident { "::" ident } ";"
    /// ```
    ///
    /// Module paths use `::`, matching calls. Dot-separated `use` paths are rejected
    /// with a targeted diagnostic while still registering the import to avoid
    /// cascading errors.
    fn use_decl(&mut self) -> Option<UseDecl> {
        let start = self.peek().span;
        self.bump();
        let mut path = Vec::new();
        let mut word_spans = Vec::new();
        let mut dotted = None;
        loop {
            let (name, at) = self.decl_ident("module name", None)?;
            path.push(name);
            word_spans.push(at);
            if self.eat(&TokenKind::ColonColon) {
                continue;
            }
            if self.eat(&TokenKind::Dot) {
                dotted.get_or_insert(at);
                continue;
            }
            break;
        }
        let end = self.expect(&TokenKind::Semi, "`;`")?;
        if let Some(at) = dotted {
            self.removed(
                at.to(end),
                "`use a.b` was removed",
                "a module path is written with `::`: `use a::b;`",
            );
        }
        Some(UseDecl {
            path,
            span: start.to(end),
            word_spans,
        })
    }
    /// Distinguishes a `const` declaration from a disallowed `const f(...)` form,
    /// skipping type arguments so diagnostics point at `const`.
    fn const_follows_a_name(&self) -> bool {
        if !matches!(
            self.tokens.get(self.pos + 1).map(|t| &t.kind),
            Some(TokenKind::Ident(_))
        ) {
            return false;
        }
        let mut at = self.pos + 2;
        if matches!(
            self.tokens.get(at).map(|t| &t.kind),
            Some(TokenKind::Lt)
        ) {
            let mut deep = 0usize;
            while let Some(kind) = self.tokens.get(at).map(|t| &t.kind)
            {
                match kind {
                    TokenKind::Lt => deep += 1,
                    TokenKind::Gt => deep -= 1,
                    TokenKind::Shr => deep = deep.saturating_sub(2),
                    _ => {}
                }
                at += 1;
                if deep == 0 {
                    break;
                }
            }
        }
        !matches!(
            self.tokens.get(at).map(|t| &t.kind),
            Some(TokenKind::LParen)
        )
    }

    /// ```text
    /// const_decl = "const" ident "as" type "=" expr ";"
    /// ```
    fn const_decl(&mut self, vis: Vis) -> Option<ConstDecl> {
        self.bump();
        let (name, name_span) =
            self.decl_ident("constant name", None)?;
        self.expect(&TokenKind::Keyword(Keyword::As), "`as`")?;
        let ty = self.type_name("type name")?;
        self.expect(&TokenKind::Eq, "`=`")?;
        let value = self.expression()?;
        self.expect(&TokenKind::Semi, "`;`")?;
        Some(ConstDecl {
            vis,
            name,
            name_span,
            ty,
            value,
        })
    }
    /// ```text
    /// function      = ident [ generic_params ] "(" [ params ] ")"
    ///                 [ result ] [ contract ] { clause } fn_body
    /// clause        = "requires" condition
    ///               | "ensures" ( condition | ensure_match )
    /// generic_params = "<" generic_param { "," generic_param } ">"
    /// generic_param  = ident [ ":" capability { "+" capability } ]
    ///                | "(" ident ")"
    /// capability     = "ordered" | "equatable" | "copyable" | "printable"
    /// ```
    fn function(&mut self, vis: Vis) -> Option<Function> {
        let (name, name_span) =
            self.decl_ident("function name", None)?;
        let generics = self.generic_params()?;
        self.expect(&TokenKind::LParen, "`(`")?;
        let params = self.params()?;
        self.expect(&TokenKind::RParen, "`)`")?;
        let (result_name, result) = self.result()?;
        let Written { words, requires: old_requires, marked } = self.effects()?;
        let (new_requires, clauses, first_clause) = self.clauses(None)?;
        let mut requires = old_requires;
        requires.extend(new_requires);
        if name == "main" {
            if let Some(at) = first_clause
                .or(result_name.as_ref().map(|(_, at)| *at))
            {
                self.sink.push(
                    Diagnostic::error(
                        codes::E3008,
                        "`main` has no clauses",
                        at,
                    )
                    .with_note(
                        "the program starts here: no caller could use them",
                    ),
                );
            }
        } else {
            self.name_needs_ensures(
                &result_name,
                marked || !clauses.is_empty(),
            );
        }
        let body = self.body(result.is_some())?;
        Some(Function {
            id: self.next_id(),
            vis,
            name,
            name_span,
            params,
            generics,
            effects: words,
            requires,
            result_name,
            ensures: clauses,
            result,
            body,
        })
    }

    /// Skips capability bounds where they are not supported.
    fn skip_capability_bounds(&mut self) {
        while !self.at(&TokenKind::Comma)
            && !self.at(&TokenKind::Gt)
            && !self.at(&TokenKind::Shr)
            && !self.at(&TokenKind::Eof)
        {
            self.bump();
        }
    }

    /// Parses generic parameters: type parameters `T` and effect-set parameters `(E)`.
    ///
    /// Parentheses distinguish effect sets without introducing keywords. Duplicate
    /// names emit `E3003`. Capabilities follow `:` separated by `+` from a closed set.
    fn generic_params(&mut self) -> Option<Vec<GenericParam>> {
        let mut out: Vec<GenericParam> = Vec::new();
        if !self.eat(&TokenKind::Lt) {
            return Some(out);
        }
        loop {
            let (name, span, kind) = if self.eat(&TokenKind::LParen) {
                let (name, span) = self.decl_ident(
                    "contract parameter name",
                    None,
                )?;
                self.expect(&TokenKind::RParen, "`)`")?;
                if self.eat(&TokenKind::Colon) {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E2001,
                            "an effect parameter takes no capability \
                             bounds",
                            span,
                        )
                        .with_note(
                            "bounds belong to a type parameter: \
                             `<T: ordered>`",
                        ),
                    );
                    self.skip_capability_bounds();
                }
                (name, span, GenericParamKind::Contract)
            } else {
                let (name, span) =
                    self.decl_ident("type parameter name", None)?;
                let bounds = if self.eat(&TokenKind::Colon) {
                    self.capabilities(&name)?
                } else {
                    Vec::new()
                };
                (name, span, GenericParamKind::Type { bounds })
            };
            if out.iter().any(|g| g.name == name) {
                self.sink.push(
                    Diagnostic::error(
                        codes::E3003,
                        format!(
                            "`{name}` is already in the family"
                        ),
                        span,
                    )
                    .with_label("this parameter is declared twice")
                    .with_note(
                        "each name in `<...>` stands for one \
                         parameter",
                    ),
                );
            } else {
                out.push(GenericParam { name, span, kind });
            }
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.close_angle()?;
        Some(out)
    }

    /// Parses capability bounds such as `ordered + copyable`.
    ///
    /// Bound names are contextual keywords recognized only inside `<...>`. The set
    /// of capabilities is closed and unknown names list the valid ones.
    fn capabilities(&mut self, name: &str) -> Option<Vec<Bound>> {
        let mut out: Vec<Bound> = Vec::new();
        loop {
            let (word, at) = self.ident("capability name")?;
            let Some(capability) = Capability::named(&word) else {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4002,
                        format!(
                            "`{word}` is not a capability: \
                             ordered, equatable, copyable, printable"
                        ),
                        at,
                    )
                    .with_label("this word is not in the list"),
                );
                if !self.eat(&TokenKind::Plus) {
                    break;
                }
                continue;
            };
            if out.iter().any(|b| b.capability == capability) {
                self.sink.push(
                    Diagnostic::error(
                        codes::E3003,
                        format!(
                            "`{word}` is already a bound on `{name}`"
                        ),
                        at,
                    )
                    .with_label("this capability is written twice")
                    .with_note(
                        "one capability is written once in `<...>`",
                    ),
                );
            } else {
                out.push(Bound { capability });
            }
            if !self.eat(&TokenKind::Plus) {
                break;
            }
        }
        Some(out)
    }

    /// Reports whether `(` starts an anonymous function rather than a parenthesized
    /// expression.
    ///
    /// Matches an empty parameter list or `ident "as" [ "mut" ] type` items followed
    /// by `{`, `as`, or a contract list and `{`.
    fn looks_like_anonymous_function(&self) -> bool {
        self.anonymous_at(self.pos)
    }

    fn anonymous_at(&self, open: usize) -> bool {
        if self.tokens.get(open).map(|t| &t.kind)
            != Some(&TokenKind::LParen)
        {
            return false;
        }
        let Some(close) = self.matching(open) else {
            return false;
        };
        if close > open + 1 && !self.params_until(open + 1, close) {
            return false;
        }
        if self.clause_word_at(close + 1) {
            return true;
        }
        match self.tokens.get(close + 1).map(|t| &t.kind) {
            Some(TokenKind::LBrace) => true,
            Some(TokenKind::Keyword(Keyword::As)) => {
                self.brace_after_type(close + 2)
            }
            Some(TokenKind::Ident(_)) => {
                self.at_result_name(close + 1)
                    && self.brace_after_type(close + 3)
            }
            Some(TokenKind::LParen) => {
                self.contracts_end(close + 1).is_some_and(|after| {
                    matches!(
                        self.tokens.get(after).map(|t| &t.kind),
                        Some(TokenKind::LBrace)
                    ) || self.clause_word_at(after)
                })
            }
            _ => false,
        }
    }

    /// Checks that the entire token slice from `from` to `close` forms a valid
    /// parameter list (not just its prefix, so `(a + b)` is not misread).
    fn params_until(&self, from: usize, close: usize) -> bool {
        let mut at = from;
        loop {
            if at >= close {
                return true;
            }
            if !matches!(
                self.tokens.get(at).map(|t| &t.kind),
                Some(TokenKind::Ident(_))
            ) || self.tokens.get(at + 1).map(|t| &t.kind)
                != Some(&TokenKind::Keyword(Keyword::As))
            {
                return false;
            }
            at += 2;
            if self.tokens.get(at).map(|t| &t.kind)
                == Some(&TokenKind::Keyword(Keyword::Mut))
            {
                at += 1;
            }
            let start = at;
            let mut deep = 0i32;
            while at < close {
                match &self.tokens[at].kind {
                    TokenKind::LParen | TokenKind::Lt => deep += 1,
                    TokenKind::RParen => {
                        if deep == 0 {
                            return false;
                        }
                        deep -= 1;
                    }
                    TokenKind::Gt => {
                        if deep == 0 {
                            return false;
                        }
                        deep -= 1;
                    }
                    TokenKind::Shr => {
                        if deep < 2 {
                            return false;
                        }
                        deep -= 2;
                    }
                    TokenKind::Comma if deep == 0 => break,
                    TokenKind::Eof => return false,
                    _ => {}
                }
                at += 1;
            }
            if at == start {
                return false;
            }
            if at >= close {
                return true;
            }
            at += 1;
        }
    }

    /// ```text
    /// anon_function = "(" [ params ] ")" [ "as" type ] [ contract ] fn_body
    /// ```
    fn anonymous_function(&mut self) -> Option<Expr> {
        let opening = self.peek().span;
        self.expect(&TokenKind::LParen, "`(`")?;
        let params = self.params()?;
        self.expect(&TokenKind::RParen, "`)`")?;
        let (result_name, result) = self.result()?;
        let written = self.effects()?;
        let (_, _, clause_seen) =
            self.clauses(Some("an anonymous function"))?;
        self.name_needs_ensures(
            &result_name,
            written.marked || clause_seen.is_some(),
        );
        let Written { words: effects, .. } = written;
        let body = self.body(result.is_some())?;
        let span = opening.to(body.span);
        Some(Expr {
            id: self.next_id(),
            kind: ExprKind::Fn(Box::new(Anonymous {
                captures: Vec::new(),
                function: Function {
                    id: self.next_id(),
                    vis: Vis::Unspecified,
                    name: "(anonymous)".to_string(),
                    name_span: span,
                    effects,
                    requires: Vec::new(),
                    result_name: None,
                    ensures: Vec::new(),
                    generics: Vec::new(),
                    params,
                    result,
                    body,
                },
            })),
            span,
        })
    }

    /// Reports whether `capture(...)` precedes an anonymous function; otherwise
    /// `capture` parses as an ordinary function call.
    fn capture_starts_anonymous(&self) -> bool {
        if !matches!(&self.peek().kind, TokenKind::Ident(name) if name == "capture")
        {
            return false;
        }
        let open = self.pos + 1;
        if self.tokens.get(open).map(|t| &t.kind)
            != Some(&TokenKind::LParen)
        {
            return false;
        }
        let Some(close) = self.matching(open) else {
            return false;
        };
        self.anonymous_at(close + 1)
    }

    /// ```text
    /// capture = "capture" "(" ident [ ".copy" "()" ]
    ///           { "," ident [ ".copy" "()" ] } ")"
    /// ```
    ///
    /// Empty lists and duplicate names are reported as errors.
    fn capture_list(&mut self) -> Option<Vec<Capture>> {
        let opening = self.peek().span;
        if !self.at_word("capture") {
            self.unexpected("`capture`");
            return None;
        }
        self.bump();
        self.expect(&TokenKind::LParen, "`(`")?;
        let mut captures: Vec<Capture> = Vec::new();
        if self.at(&TokenKind::RParen) {
            self.sink.push(
                Diagnostic::error(
                    codes::E2001,
                    "an empty `capture()` captures nothing",
                    opening.to(self.peek().span),
                )
                .with_note(
                    "name the outer values the body reads: \
                     `capture(a, b.copy())`",
                ),
            );
        }
        while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof)
        {
            let (name, name_span) = self.ident("captured name")?;
            let mut span = name_span;
            let copy = if self.eat(&TokenKind::Dot) {
                let (word, word_span) = self.ident("capture form")?;
                if word != "copy" {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E2001,
                            "a capture is `name` or `name.copy()`",
                            word_span,
                        )
                        .with_note(
                            "a copied value stays with its owner",
                        ),
                    );
                }
                self.expect(&TokenKind::LParen, "`(`")?;
                let close =
                    self.expect(&TokenKind::RParen, "`)`")?;
                span = span.to(close);
                true
            } else {
                false
            };
            if captures.iter().any(|c| c.name == name) {
                self.sink.push(
                    Diagnostic::error(
                        codes::E2001,
                        format!("`{name}` is captured twice"),
                        span,
                    )
                    .with_note(
                        "one name in a capture list is one local of \
                         the body",
                    ),
                );
            }
            captures.push(Capture {
                id: self.next_id(),
                name: name.clone(),
                source: name,
                name_span,
                copy,
                span,
            });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(&TokenKind::RParen, "`)`")?;
        Some(captures)
    }

    /// Parses `capture(...)` followed by an anonymous function.
    fn capture_function(&mut self) -> Option<Expr> {
        let start = self.peek().span;
        let captures = self.capture_list()?;
        let mut f = self.anonymous_function()?;
        let span = start.to(f.span);
        if let ExprKind::Fn(a) = &mut f.kind {
            a.captures = captures;
            a.function.name_span = span;
        }
        f.span = span;
        Some(f)
    }

    /// Reports whether the current statement begins a nested function declaration
    /// rather than a call.
    ///
    /// Checks for parameter syntax inside `(...)` followed by `{`, `as`, or a
    /// contract list and `{`. A call immediately followed by another call
    /// (`maker()(5)`) is never treated as a contract list.
    fn looks_like_nested_function(&self) -> bool {
        if !matches!(self.peek().kind, TokenKind::Ident(_))
            || !self.next_is(&TokenKind::LParen)
        {
            return false;
        }
        let open = self.pos + 1;
        let Some(close) = self.matching(open) else {
            return false;
        };
        if close > open + 1 && !self.looks_like_params(open + 1) {
            return false;
        }
        if self.clause_word_at(close + 1) {
            return true;
        }
        match self.tokens.get(close + 1).map(|t| &t.kind) {
            Some(TokenKind::LBrace) => true,
            Some(TokenKind::LParen) => {
                self.contracts_end(close + 1).is_some_and(|after| {
                    matches!(
                        self.tokens.get(after).map(|t| &t.kind),
                        Some(TokenKind::LBrace)
                    ) || self.clause_word_at(after)
                })
            }
            Some(TokenKind::Keyword(Keyword::As)) => {
                self.brace_after_type(close + 2)
            }
            Some(TokenKind::Ident(_)) => {
                self.at_result_name(close + 1)
                    && self.brace_after_type(close + 3)
            }
            _ => false,
        }
    }

    /// Finds the index of the matching `)` for the `(` at `open`.
    fn matching(&self, open: usize) -> Option<usize> {
        let mut deep = 0usize;
        for at in open..self.tokens.len() {
            match self.tokens[at].kind {
                TokenKind::LParen => deep += 1,
                TokenKind::RParen => {
                    deep = deep.checked_sub(1)?;
                    if deep == 0 {
                        return Some(at);
                    }
                }
                TokenKind::Eof => return None,
                _ => {}
            }
        }
        None
    }

    /// Checks whether tokens starting at `from` begin a parameter list
    /// (`ident "as" [ "mut" ]`). Because `as` never starts an expression argument,
    /// this unambiguously separates declarations from calls.
    fn looks_like_params(&self, from: usize) -> bool {
        let mut at = from;
        if !matches!(
            self.tokens.get(at).map(|t| &t.kind),
            Some(TokenKind::Ident(_))
        ) || self.tokens.get(at + 1).map(|t| &t.kind)
            != Some(&TokenKind::Keyword(Keyword::As))
        {
            return false;
        }
        at += 2;
        if self.tokens.get(at).map(|t| &t.kind)
            == Some(&TokenKind::Keyword(Keyword::Mut))
        {
            at += 1;
        }
        matches!(
            self.tokens.get(at).map(|t| &t.kind),
            Some(
                TokenKind::Ident(_)
                    | TokenKind::LParen
                    | TokenKind::Tilde
                    | TokenKind::Star
            )
        )
    }

    /// Returns the index immediately past a contract list `( [ item { "," item } ] )`.
    ///
    /// Skips removed `requires(...)` and `ensures(...)` forms whole so the
    /// following `{` is found; both are diagnosed separately where they occur.
    fn contracts_end(&self, open: usize) -> Option<usize> {
        let mut at = open + 1;
        if self.tokens.get(at).map(|t| &t.kind)
            == Some(&TokenKind::RParen)
        {
            return Some(at + 1);
        }
        loop {
            let requires = self.clause_word_at(at)
                && self.tokens.get(at + 1).map(|t| &t.kind)
                    == Some(&TokenKind::LParen);
            if requires {
                at = self.matching(at + 1)? + 1;
            } else if matches!(
                self.tokens.get(at).map(|t| &t.kind),
                Some(TokenKind::Ident(_))
            ) {
                at += 1;
            } else {
                return None;
            }
            match self.tokens.get(at).map(|t| &t.kind) {
                Some(TokenKind::Comma) => at += 1,
                Some(TokenKind::RParen) => return Some(at + 1),
                _ => return None,
            }
        }
    }

    /// Reports whether tokens from `from` form a type followed by `{` at depth zero.
    ///
    /// A clause word at depth zero signals a declaration too: its condition is
    /// not walked, because the caller only needs to recognize the signature.
    fn brace_after_type(&self, from: usize) -> bool {
        let mut at = from;
        let mut deep = 0i32;
        while let Some(token) = self.tokens.get(at) {
            if deep == 0 && self.clause_word_at(at) {
                return true;
            }
            match &token.kind {
                TokenKind::Eof => return false,
                TokenKind::LParen => {
                    if deep == 0
                        && let Some(after) = self.contracts_end(at)
                        && matches!(
                            self.tokens.get(after).map(|t| &t.kind),
                            Some(TokenKind::LBrace)
                        )
                    {
                        return true;
                    }
                    deep += 1;
                }
                TokenKind::Lt => deep += 1,
                TokenKind::RParen => {
                    if deep == 0 {
                        return false;
                    }
                    deep -= 1;
                }
                TokenKind::Gt => {
                    if deep == 0 {
                        return false;
                    }
                    deep -= 1;
                }
                TokenKind::Shr => {
                    if deep < 2 {
                        return false;
                    }
                    deep -= 2;
                }
                TokenKind::LBrace => {
                    if deep == 0 {
                        return true;
                    }
                }
                TokenKind::Ident(_)
                | TokenKind::ColonColon
                | TokenKind::Tilde
                | TokenKind::Star
                | TokenKind::Comma
                | TokenKind::Pipe
                | TokenKind::Keyword(Keyword::Mut)
                | TokenKind::Keyword(Keyword::As) => {}
                _ => return false,
            }
            at += 1;
        }
        false
    }

    /// ```text
    /// nested_function = ident "(" [ params ] ")" [ "as" type ] [ contract ] fn_body
    /// ```
    ///
    /// Nested functions have no own generic parameters or contract clauses; they
    /// inherit type parameters from the enclosing function.
    fn nested_function(&mut self) -> Option<Stmt> {
        let (name, name_span) =
            self.decl_ident("function name", None)?;
        self.expect(&TokenKind::LParen, "`(`")?;
        let params = self.params()?;
        self.expect(&TokenKind::RParen, "`)`")?;
        let (result_name, result) = self.result()?;
        let written = self.effects()?;
        let (_, _, clause_seen) =
            self.clauses(Some("a nested function"))?;
        self.name_needs_ensures(
            &result_name,
            written.marked || clause_seen.is_some(),
        );
        let Written { words: effects, .. } = written;
        let body = self.body(result.is_some())?;
        Some(Stmt::Fn(Box::new(Function {
            id: self.next_id(),
            vis: Vis::Unspecified,
            name,
            name_span,
            params,
            generics: Vec::new(),
            effects,
            requires: Vec::new(),
            result_name: None,
            ensures: Vec::new(),
            result,
            body,
        })))
    }

    /// ```text
    /// params = [ ident "as" [ "mut" ] type
    ///          { "," ident "as" [ "mut" ] type } [ "," ] ]
    /// ```
    fn params(&mut self) -> Option<Vec<Param>> {
        let mut params = Vec::new();
        while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof)
        {
            let (name, name_span) = self.ident("parameter name")?;
            self.expect(&TokenKind::Keyword(Keyword::As), "`as`")?;
            let is_mut = self.eat(&TokenKind::Keyword(Keyword::Mut));
            let ty = self.type_name("type name")?;
            params.push(Param {
                name,
                name_span,
                is_mut,
                ty,
            });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        Some(params)
    }

    /// ```text
    /// block = "{" { stmt } "}"
    /// ```
    fn block(&mut self) -> Option<Block> {
        self.braced(false)
    }

    /// Parses a braced block. When `tail` is `true`, allows a trailing expression
    /// without `;`; nested blocks (`if` branches, loop bodies) do not inherit it.
    fn braced(&mut self, tail: bool) -> Option<Block> {
        let open = self.expect(&TokenKind::LBrace, "`{`")?;
        self.deeper()?;
        let outer = std::mem::replace(&mut self.tail_ok, tail);
        let flags = self.lift();
        let mut statements = Vec::new();
        while !self.at(&TokenKind::RBrace) && !self.at(&TokenKind::Eof)
        {
            let from = self.pos;
            match self.statement() {
                Some(s) => statements.push(s),
                None => self.recover_to_statement(from),
            }
        }
        self.tail_ok = outer;
        self.depth -= 1;
        self.restore(flags);
        let close = self.expect(&TokenKind::RBrace, "`}`")?;
        let tail = tail
            && self.tail_statement
            && matches!(statements.last(), Some(Stmt::Expr(_)));
        Some(Block {
            id: self.next_id(),
            statements,
            span: open.to(close),
            tail,
        })
    }

    /// ```text
    /// stmt = if_stmt | while_stmt | for_stmt | return_stmt | assign_stmt
    ///      | decl_stmt | nested_function | expr ";" | expr "~" ";"
    ///      | "~" block | "~" "?" ";" | "~" fault_expr "?" ";"
    ///      | "break" ";" | "continue" ";"
    ///      | "assert" expr ";" | "emit" expr ";" | "invariant" expr ";"
    /// ```
    ///
    /// If an expression succeeds but `;` is missing, the statement is still returned
    /// after emitting the diagnostic so recovery does not discard following lines.
    fn statement(&mut self) -> Option<Stmt> {
        if matches!(self.peek().kind, TokenKind::Keyword(_))
            && self.next_is(&TokenKind::Keyword(Keyword::As))
        {
            self.ident("variable name");
            return None;
        }
        if self.at(&TokenKind::Keyword(Keyword::If)) {
            let stmt = self.if_stmt();
            self.tail_statement = false;
            if stmt.is_some() {
                self.no_semicolon_after("an `if`");
            }
            return stmt;
        }
        if self.at(&TokenKind::Keyword(Keyword::While)) {
            let stmt = self.while_stmt();
            self.tail_statement = false;
            if stmt.is_some() {
                self.no_semicolon_after("a `while`");
            }
            return stmt;
        }
        if self.at(&TokenKind::Keyword(Keyword::For)) {
            let stmt = self.for_stmt();
            self.tail_statement = false;
            if stmt.is_some() {
                self.no_semicolon_after("a `for`");
            }
            return stmt;
        }
        if self.at(&TokenKind::Keyword(Keyword::Return)) {
            let stmt = self.return_stmt();
            self.tail_statement = false;
            return stmt;
        }
        if self.at_removed("fail") {
            return self.fail_stmt();
        }
        if self.at(&TokenKind::Tilde) && self.next_is(&TokenKind::LBrace) {
            self.bump();
            let body = self.block()?;
            self.no_semicolon_after("a `~{ ... }`");
            return Some(Stmt::Undo(body));
        }
        if self.at(&TokenKind::Tilde) && self.next_is(&TokenKind::Question) {
            let tilde = self.bump().span;
            let question = self.bump().span;
            let span = tilde.to(question);
            self.end_statement();
            self.tail_statement = false;
            return Some(Stmt::Return(ReturnStmt {
                value: Some(Expr {
                    id: self.next_id(),
                    kind: ExprKind::Empty,
                    span,
                }),
                span,
                local: true,
            }));
        }
        if self.at(&TokenKind::Tilde) && self.starts_fault() {
            let value = self.fault_expr()?;
            if self.at(&TokenKind::Question) {
                let question = self.bump().span;
                let span = value.span.to(question);
                self.end_statement();
                self.tail_statement = false;
                return Some(Stmt::Return(ReturnStmt {
                    value: Some(value),
                    span,
                    local: true,
                }));
            }
            let stmt = Self::message(value);
            self.tail_statement = self.tail_ok
                && matches!(stmt, Stmt::Expr(_))
                && self.at(&TokenKind::RBrace);
            if !self.tail_statement {
                self.end_statement();
            }
            return Some(stmt);
        }
        if self.at_removed("post") || self.at_removed("drain") {
            return self.removed_message();
        }
        if self.eat(&TokenKind::Keyword(Keyword::Assert)) {
            let value = self.expression()?;
            self.end_statement();
            return Some(Stmt::Assert(value));
        }
        if self.eat(&TokenKind::Keyword(Keyword::Invariant)) {
            let value = self.expression()?;
            self.end_statement();
            return Some(Stmt::Invariant(value));
        }
        if self.eat(&TokenKind::Keyword(Keyword::Emit)) {
            let value = self.expression()?;
            self.end_statement();
            return Some(Stmt::Emit(value));
        }
        if let Some(s) = self.jump_stmt() {
            return Some(s);
        }
        if self.at_clause_word() {
            self.late_clause();
            return None;
        }
        if self.looks_like_nested_function() {
            return self.nested_function();
        }
        if self.looks_like_assignment() {
            return self.assignment();
        }
        if self.looks_like_declaration() {
            return self.declaration();
        }
        let value = self.expression()?;
        if self.at(&TokenKind::Tilde) {
            return self.end_of_value(value);
        }
        let stmt = Self::message(value);
        self.tail_statement = self.tail_ok
            && matches!(stmt, Stmt::Expr(_))
            && self.at(&TokenKind::RBrace);
        if !self.tail_statement {
            self.end_statement();
        }
        Some(stmt)
    }

    /// ```text
    /// expr = range
    /// ```
    ///
    /// Entry point for expression parsing, guarding recursion depth so deeply nested
    /// inputs fail cleanly instead of overflowing the stack.
    fn expression(&mut self) -> Option<Expr> {
        self.deeper()?;
        let result = self.range();
        self.depth -= 1;
        result
    }

    /// Consumes one nesting-depth level, or reports an error when the limit is hit.
    ///
    /// Shared by expressions, unary operators, and blocks so all recursive forms draw
    /// from the same depth budget.
    fn deeper(&mut self) -> Option<()> {
        if self.depth >= MAX_NESTING {
            self.too_deep();
            return None;
        }
        self.depth += 1;
        self.peak = self.peak.max(self.depth);
        Some(())
    }

    /// Reports that expression/block nesting exceeded `MAX_NESTING`.
    fn too_deep(&mut self) {
        self.sink.push(
            Diagnostic::error(
                codes::E2013,
                "nested too deeply",
                self.peek().span,
            )
            .with_label("the nesting limit is reached here")
            .with_note("split this into parts"),
        );
    }

    /// Parses a subtree measuring depth from the current baseline and folds the peak
    /// back into the enclosing state.
    fn measured(
        &mut self,
        next: fn(&mut Parser<'a>) -> Option<Expr>,
    ) -> (Option<Expr>, u32) {
        let outer = std::mem::replace(&mut self.peak, self.depth);
        let result = next(self);
        let bottom = self.peak;
        self.peak = outer.max(bottom);
        (result, bottom)
    }

    /// ```text
    /// or = and { "||" and }
    /// ```
    fn or(&mut self) -> Option<Expr> {
        self.left_assoc(
            Parser::and,
            &[(TokenKind::PipePipe, BinOp::Or)],
        )
    }

    /// ```text
    /// and = equality { "&&" equality }
    /// ```
    fn and(&mut self) -> Option<Expr> {
        self.left_assoc(
            Parser::equality,
            &[(TokenKind::AmpAmp, BinOp::And)],
        )
    }

    /// ```text
    /// equality = bit_or [ ( "==" | "!=" ) bit_or ]
    /// ```
    ///
    /// Equality is non-associative: chained `a == b == c` is rejected.
    fn equality(&mut self) -> Option<Expr> {
        let left = self.bit_or()?;
        let op = if self.eat(&TokenKind::EqEq) {
            BinOp::Eq
        } else if self.eat(&TokenKind::BangEq) {
            BinOp::Ne
        } else {
            return Some(left);
        };
        let mut right = self.bit_or()?;
        if self.at(&TokenKind::EqEq) || self.at(&TokenKind::BangEq) {
            let span = self.peek().span;
            self.sink.push(
                Diagnostic::error(
                    codes::E2009,
                    "equality does not chain",
                    span,
                )
                .with_label("a second comparison follows")
                .with_note("write `a == b && b == c`"),
            );
            while self.eat(&TokenKind::EqEq)
                || self.eat(&TokenKind::BangEq)
            {
                right = self.bit_or()?;
            }
        }
        let span = left.span.to(right.span);
        Some(Expr {
            id: self.next_id(),
            kind: ExprKind::Binary {
                op,
                left: Box::new(left),
                right: Box::new(right),
            },
            span,
        })
    }

    /// ```text
    /// bit_or = bit_xor { "|" bit_xor }
    /// ```
    fn bit_or(&mut self) -> Option<Expr> {
        self.left_assoc(
            Parser::bit_xor,
            &[(TokenKind::Pipe, BinOp::BitOr)],
        )
    }

    /// ```text
    /// bit_xor = bit_and { "^" bit_and }
    /// ```
    fn bit_xor(&mut self) -> Option<Expr> {
        self.left_assoc(
            Parser::bit_and,
            &[(TokenKind::Caret, BinOp::BitXor)],
        )
    }

    /// ```text
    /// bit_and = comparison { "&" comparison }
    /// ```
    fn bit_and(&mut self) -> Option<Expr> {
        self.left_assoc(
            Parser::comparison,
            &[(TokenKind::Amp, BinOp::BitAnd)],
        )
    }

    /// ```text
    /// shift = sum { ( "<<" | ">>" ) sum }
    /// ```
    fn shift(&mut self) -> Option<Expr> {
        self.left_assoc(
            Parser::sum,
            &[
                (TokenKind::Shl, BinOp::Shl),
                (TokenKind::Shr, BinOp::Shr),
            ],
        )
    }

    /// ```text
    /// sum = product { ( "+" | "-" ) product }
    /// ```
    fn sum(&mut self) -> Option<Expr> {
        self.left_assoc(
            Parser::product,
            &[
                (TokenKind::Plus, BinOp::Add),
                (TokenKind::Minus, BinOp::Sub),
            ],
        )
    }

    /// ```text
    /// product = unary { ( "*" | "/" | "%" ) unary }
    /// ```
    fn product(&mut self) -> Option<Expr> {
        self.left_assoc(
            Parser::unary,
            &[
                (TokenKind::Star, BinOp::Mul),
                (TokenKind::Slash, BinOp::Div),
                (TokenKind::Percent, BinOp::Rem),
            ],
        )
    }

    /// Parses a left-associative binary precedence level shared by eight operators.
    fn left_assoc(
        &mut self,
        next: fn(&mut Parser<'a>) -> Option<Expr>,
        ops: &[(TokenKind, BinOp)],
    ) -> Option<Expr> {
        let (left, mut bottom) = self.measured(next);
        let mut left = left?;
        'outer: loop {
            for (token, op) in ops {
                if self.eat(token) {
                    if bottom >= MAX_NESTING {
                        self.too_deep();
                        return None;
                    }
                    bottom += 1;
                    self.depth += 1;
                    let (right, below) = self.measured(next);
                    self.depth -= 1;
                    bottom = bottom.max(below);
                    self.peak = self.peak.max(bottom);
                    let right = right?;
                    let span = left.span.to(right.span);
                    left = Expr {
                        id: self.next_id(),
                        kind: ExprKind::Binary {
                            op: *op,
                            left: Box::new(left),
                            right: Box::new(right),
                        },
                        span,
                    };
                    continue 'outer;
                }
            }
            return Some(left);
        }
    }

    /// ```text
    /// unary = ( "-" | "!" | "&" [ "mut" ] | "*" ) unary
    ///       | "~" fault_expr [ "?" ] | primary
    /// fault_expr = "(" expr ")" | struct_lit | variant_lit | name_path
    /// ```
    ///
    /// A fault expression starts with `~` in operand position and is a closed
    /// operand: no postfix follows it. A `?` directly after it would be a
    /// statement exit, which belongs at the start of a statement.
    fn unary(&mut self) -> Option<Expr> {
        if self.at(&TokenKind::Tilde) && self.next_is(&TokenKind::Question) {
            let start = self.bump().span;
            let end = self.bump().span;
            self.sink.push(
                Diagnostic::error(
                    codes::E2001,
                    "`~?` leaves the function and is a statement",
                    start.to(end),
                )
                .with_label("an exit is not a value")
                .with_help("write `~?;` as a statement, or `return ~;`"),
            );
            return None;
        }
        if self.at(&TokenKind::Tilde) && self.starts_fault() {
            let fault = self.fault_expr()?;
            if self.at(&TokenKind::Question) {
                let question = self.bump().span;
                self.sink.push(
                    Diagnostic::error(
                        codes::E2001,
                        "a fault exit is a statement, not a value",
                        question,
                    )
                    .with_label("this `?` stands in an expression")
                    .with_help(
                        "write `return ~E { ... };` or put it in a \
                         block: `{ return ~E { ... }; }`",
                    ),
                );
            }
            return Some(fault);
        }
        let start = self.peek().span;
        let op = if self.eat(&TokenKind::Minus) {
            UnOp::Neg
        } else if self.eat(&TokenKind::Bang) {
            UnOp::Not
        } else if self.eat(&TokenKind::Amp) {
            if self.eat(&TokenKind::Keyword(Keyword::Mut)) {
                UnOp::AddrMut
            } else {
                UnOp::Addr
            }
        } else if self.eat(&TokenKind::Star) {
            UnOp::Deref
        } else {
            return self.primary();
        };
        self.deeper()?;
        let value = self.unary();
        self.depth -= 1;
        let value = value?;
        let span = start.to(value.span);
        Some(Expr {
            id: self.next_id(),
            kind: ExprKind::Unary {
                op,
                value: Box::new(value),
            },
            span,
        })
    }

    /// Reports whether the token after the current `~` starts a fault
    /// expression (`~(expr)` or a path/literal).
    fn starts_fault(&self) -> bool {
        matches!(
            self.tokens.get(self.pos + 1).map(|t| &t.kind),
            Some(TokenKind::Ident(_) | TokenKind::LParen)
        )
    }

    /// Parses `~E`, `~c`, `~(expr)`, `~E { ... }`, `~E::V`, `~E::V { ... }`.
    ///
    /// A field access or a call after `~name` is refused: only a value or a
    /// name is a fault; write `~(expr)` for anything else.
    fn fault_expr(&mut self) -> Option<Expr> {
        let start = self.bump().span;
        if self.at(&TokenKind::LParen) {
            let open = self.bump().span;
            self.deeper()?;
            let outer = self.lift();
            let inner = self.expression();
            self.restore(outer);
            self.depth -= 1;
            let mut inner = inner?;
            let close = self.expect(&TokenKind::RParen, "`)`")?;
            inner.span = open.to(close);
            return Some(Expr {
                id: self.next_id(),
                span: start.to(close),
                kind: ExprKind::Fault(Box::new(inner)),
            });
        }
        if !matches!(self.peek().kind, TokenKind::Ident(_)) {
            self.unexpected("a fault name or `(`");
            return None;
        }
        let expr = self.raw_name_or_lit()?;
        let allowed = matches!(
            &expr.kind,
            ExprKind::Name(_)
                | ExprKind::StructLit { .. }
                | ExprKind::VariantLit { .. }
                | ExprKind::Member { path: true, .. }
        );
        let postfix = self.at(&TokenKind::LParen)
            || self.at(&TokenKind::Dot)
            || self.at(&TokenKind::LBracket);
        if !allowed || postfix {
            let end = if postfix { self.peek().span } else { expr.span };
            self.sink.push(
                Diagnostic::error(
                    codes::E2001,
                    "a fault is written as a value or a name",
                    start.to(end),
                )
                .with_label("this is not a fault value")
                .with_help(
                    "bind the value first or write `~(expr)`",
                ),
            );
            return None;
        }
        Some(Expr {
            id: self.next_id(),
            span: start.to(expr.span),
            kind: ExprKind::Fault(Box::new(expr)),
        })
    }

    /// Parses a name, `::` path, or fresh literal without any postfix links.
    ///
    /// Used by fault replacement expressions, where a following `?`, `.`, `(`,
    /// or `[` belongs outside the fault operand.
    fn raw_name_or_lit(&mut self) -> Option<Expr> {
        let (mut name, name_span) = self.ident("name")?;
        if name == "State" {
            if self.type_args_ahead() {
                if self.enclosing.is_some() {
                    self.no_type_args(name_span);
                }
                self.type_args()?;
            }
            name = self.own_name(name_span);
        }
        if self.at(&TokenKind::ColonColon) {
            return self.qualified_with(name, name_span, true);
        }
        if self.at(&TokenKind::LBrace) && !self.no_struct_lit {
            return self.struct_lit(name, name_span, Vec::new());
        }
        if self.at(&TokenKind::LBrace)
            && self.no_struct_lit
            && self.double_braced_here()
        {
            let open = self.peek().span;
            self.header_literal_error(open);
            return self.struct_lit(name, name_span, Vec::new());
        }
        Some(Expr {
            id: self.next_id(),
            kind: ExprKind::Name(name),
            span: name_span,
        })
    }

    /// Reports whether the brace at the current position closes before another
    /// brace starts: `E { ... } { ... }` in a header.
    fn double_braced_here(&self) -> bool {
        let mut depth = 0i32;
        let mut at = self.pos;
        let mut has_field = false;
        let mut has_arrow = false;
        let mut after_ident = false;
        while let Some(token) = self.tokens.get(at) {
            match &token.kind {
                TokenKind::LBrace => {
                    depth += 1;
                    after_ident = false;
                }
                TokenKind::RBrace => {
                    depth -= 1;
                    after_ident = false;
                    if depth == 0 {
                        return (has_field || !has_arrow)
                            && matches!(
                                self.tokens.get(at + 1).map(|t| &t.kind),
                                Some(TokenKind::LBrace)
                            );
                    }
                }
                TokenKind::Eq if depth == 1 => {
                    has_field = true;
                    after_ident = false;
                }
                TokenKind::Tilde
                    if depth == 1 && after_ident =>
                {
                    has_field = true;
                    after_ident = false;
                }
                TokenKind::FatArrow if depth == 1 => {
                    has_arrow = true;
                    after_ident = false;
                }
                TokenKind::Ident(_) if depth == 1 => {
                    after_ident = true;
                }
                TokenKind::Eof => return false,
                _ => after_ident = false,
            }
            at += 1;
        }
        false
    }

    /// Diagnoses a literal written directly as a header fault replacement.
    fn header_literal_error(&mut self, at: Span) {
        self.sink.push(
            Diagnostic::error(
                codes::E2001,
                "a literal is not allowed in a header",
                at,
            )
            .with_label("this brace starts a literal")
            .with_help("write `? ~(E { ... })` in a header"),
        );
    }

    /// ```text
    /// primary = number | char | string | "true" | "false"
    ///         | match_expr | list | arena | create
    ///         | anon_function | capture anon_function
    ///         | ( "(" expr ")" | variant_path | module_call
    ///           | struct_lit | call | name_path ) postfix
    /// ```
    fn primary(&mut self) -> Option<Expr> {
        if self.at_removed("ask") {
            let start = self.bump().span;
            self.removed(
                start,
                "`ask` before a call was removed",
                "ask as a link of the chain: `c.ask().query(args)`",
            );
            let inner = self.primary()?;
            return Some(Expr {
                id: self.next_id(),
                span: start.to(inner.span),
                kind: ExprKind::Ask(Box::new(inner)),
            });
        }
        let span = self.peek().span;
        let kind = match self.peek().kind.clone() {
            TokenKind::Int(v) => {
                self.bump();
                ExprKind::Int(v)
            }
            TokenKind::Dec(v) => {
                self.bump();
                ExprKind::Dec(v)
            }
            TokenKind::Float(v) => {
                self.bump();
                ExprKind::Float(v)
            }
            TokenKind::Char(v) => {
                self.bump();
                ExprKind::Char(v)
            }
            TokenKind::Keyword(Keyword::True) => {
                self.bump();
                ExprKind::Bool(true)
            }
            TokenKind::Keyword(Keyword::False) => {
                self.bump();
                ExprKind::Bool(false)
            }
            TokenKind::Str(parts) => {
                self.bump();
                return self.string(parts, span);
            }
            TokenKind::LParen if self.looks_like_anonymous_function() => {
                let f = self.anonymous_function()?;
                return self.members(f);
            }
            TokenKind::LParen => {
                self.bump();
                let outer = self.lift();
                let inner = self.expression();
                self.restore(outer);
                let mut inner = inner?;
                let close = self.expect(&TokenKind::RParen, "`)`")?;
                inner.span = span.to(close);
                return self.members(inner);
            }
            TokenKind::Ident(_) if self.at_removed("try") => {
                return self.try_expr();
            }
            TokenKind::Ident(name)
                if name == "capture"
                    && !self.no_struct_lit
                    && self.capture_starts_anonymous() =>
            {
                let f = self.capture_function()?;
                return self.members(f);
            }
            TokenKind::Ident(_) => return self.name_or_call(),
            TokenKind::Keyword(Keyword::Match) => {
                return self.match_expr();
            }
            TokenKind::LBracket => return self.list_lit(),
            TokenKind::Keyword(Keyword::Arena) => {
                return self.arena_expr();
            }
            TokenKind::Keyword(Keyword::Create) => {
                return self.create_expr();
            }
            _ => {
                self.unexpected("expression");
                return None;
            }
        };
        Some(Expr::with_id(self.next_id(), kind, span))
    }

    /// ```text
    /// struct_lit = name_path [ expr_type_args ] "{" fields "}"
    /// fields     = [ field_value { "," field_value } [ "," ] ]
    /// field_value = ident ( "=" expr | "~" )
    /// ```
    ///
    /// Fields are named; source order does not matter because layout follows the
    /// declaration.
    fn struct_lit(
        &mut self,
        name: String,
        name_span: Span,
        generic_args: Vec<TypeExpr>,
    ) -> Option<Expr> {
        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut fields = Vec::new();
        let outer = self.lift();
        while !self.at(&TokenKind::RBrace) && !self.at(&TokenKind::Eof)
        {
            let (field, field_span) = self.ident("field name")?;
            let value = self.field_value(field_span)?;
            fields.push((field, field_span, value));
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.restore(outer);
        let close = self.expect(&TokenKind::RBrace, "`}`")?;
        Some(Expr {
            id: self.next_id(),
            kind: ExprKind::StructLit {
                name,
                generic_args,
                fields,
            },
            span: name_span.to(close),
        })
    }

    /// Parses a header expression with struct literals disabled so `if p { ... }`
    /// is never confused with `Point { x = 1 }`; wrap literals in parentheses inside
    /// headers.
    fn header_expr(&mut self, condition: bool) -> Option<Expr> {
        let outer = (
            std::mem::replace(&mut self.no_struct_lit, true),
            std::mem::replace(&mut self.no_bare_block, true),
        );
        let e = if condition {
            self.condition()
        } else {
            self.expression()
        };
        self.restore(outer);
        e
    }

    /// Reports whether the next argument is written as `name = value` so a targeted
    /// error can be emitted instead of failing at `)`.
    fn named_argument_ahead(&self) -> bool {
        matches!(self.peek().kind, TokenKind::Ident(_))
            && self.tokens.get(self.pos + 1).map(|t| &t.kind)
                == Some(&TokenKind::Eq)
    }

    /// Parses a call argument, diagnosing and recovering from disallowed `name =`
    /// syntax so no secondary error is reported at `)`.
    fn argument(&mut self, said: &mut bool) -> Option<Expr> {
        if self.named_argument_ahead() {
            if !*said {
                self.sink.push(
                    Diagnostic::error(
                        codes::E2008,
                        "call arguments have no names: the name is \
                         in the declaration",
                        self.peek().span,
                    )
                    .with_label("this argument has a name"),
                );
                *said = true;
            }
            self.bump();
            self.bump();
        }
        let outer = self.lift();
        let e = self.expression();
        self.restore(outer);
        e
    }

    /// Temporarily clears both header restrictions inside parenthesized expressions
    /// and returns the previous flags for restoration.
    fn lift(&mut self) -> (bool, bool) {
        (
            std::mem::replace(&mut self.no_struct_lit, false),
            std::mem::replace(&mut self.no_bare_block, false),
        )
    }

    fn restore(&mut self, (lit, bare): (bool, bool)) {
        self.no_struct_lit = lit;
        self.no_bare_block = bare;
    }

    /// ```text
    /// call = ident [ expr_type_args ] "(" [ args ] ")"
    /// ```
    ///
    /// An immediately following `(` selects a call; otherwise parses as a name.
    fn name_or_call(&mut self) -> Option<Expr> {
        let (mut name, name_span) = self.ident("name")?;
        if name == "State" {
            if self.type_args_ahead() {
                if self.enclosing.is_some() {
                    self.no_type_args(name_span);
                }
                self.type_args()?;
            }
            name = self.own_name(name_span);
        }
        if self.at(&TokenKind::Lt)
            && self.bare_type_args_ahead()
        {
            self.sink.push(
                Diagnostic::error(
                    codes::E2001,
                    "type arguments are written with `::`",
                    name_span,
                )
                .with_label("this type argument list lacks `::`")
                .with_help(format!(
                    "write `{name}::<...>(...)`"
                )),
            );
            self.bump();
            let mut generics = Vec::new();
            loop {
                generics.push(self.type_name("type argument")?);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.close_angle()?;
            let (args, close) = self.call_args()?;
            let call = Expr {
                id: self.next_id(),
                kind: ExprKind::Call {
                    callee: name,
                    generic_args: generics,
                    args,
                },
                span: name_span.to(close),
            };
            return self.members(call);
        }
        if self.at(&TokenKind::ColonColon) {
            if self.type_args_ahead() {
                return self.qualified(name, name_span);
            }
            let starts_upper = name
                .chars()
                .next()
                .is_some_and(|c| c.is_uppercase());
            let is_const = self.consts.contains(&name);
            let is_module = self.modules.contains(&name);
            if !is_const && (starts_upper || is_module) {
                return self.qualified(name, name_span);
            }
            let base = Expr {
                id: self.next_id(),
                kind: ExprKind::Name(name),
                span: name_span,
            };
            return self.members(base);
        }
        if self.at(&TokenKind::LBrace) && !self.no_struct_lit {
            return self.struct_lit(name, name_span, Vec::new());
        }
        if self.at(&TokenKind::LBrace)
            && self.no_struct_lit
            && self.double_braced_here()
        {
            let open = self.peek().span;
            self.sink.push(
                Diagnostic::error(
                    codes::E2001,
                    "a literal is not allowed in a header",
                    open,
                )
                .with_label("this brace starts a literal")
                .with_help(
                    "wrap the literal in round brackets, or take \
                     it into a name first",
                ),
            );
            return self.struct_lit(name, name_span, Vec::new());
        }
        if !self.at(&TokenKind::LParen) {
            let base = Expr {
                id: self.next_id(),
                kind: ExprKind::Name(name),
                span: name_span,
            };
            return self.members(base);
        }
        let (args, close) = self.call_args()?;
        let call = Expr {
            id: self.next_id(),
            kind: ExprKind::Call {
                callee: name,
                generic_args: Vec::new(),
                args,
            },
            span: name_span.to(close),
        };
        self.members(call)
    }

    /// Reports whether the next tokens are `::<` (turbofish type arguments). `::`
    /// followed by an identifier stays a path, and bare `<` stays a comparison.
    fn type_args_ahead(&self) -> bool {
        self.at(&TokenKind::ColonColon)
            && self.tokens.get(self.pos + 1).map(|t| &t.kind)
                == Some(&TokenKind::Lt)
    }

    /// Reports whether the next tokens are `<...>(`, type arguments written
    /// without `::` before a call. A comma outside inner brackets ends the
    /// search: `f(a<b, c>(d))` passes two comparisons.
    fn bare_type_args_ahead(&self) -> bool {
        let mut at = self.pos;
        if self.tokens.get(at).map(|t| &t.kind)
            != Some(&TokenKind::Lt)
        {
            return false;
        }
        let mut deep = 0i32;
        while let Some(token) = self.tokens.get(at) {
            match &token.kind {
                TokenKind::Lt => deep += 1,
                TokenKind::Gt => {
                    deep -= 1;
                    if deep == 0 {
                        let Some(next) = self.tokens.get(at + 1)
                        else {
                            return false;
                        };
                        return next.kind == TokenKind::LParen
                            && token.span.file == next.span.file
                            && token.span.end == next.span.start;
                    }
                }
                TokenKind::Shr => {
                    if deep < 2 {
                        return false;
                    }
                    deep -= 2;
                    if deep == 0 {
                        let Some(next) = self.tokens.get(at + 1)
                        else {
                            return false;
                        };
                        return next.kind == TokenKind::LParen
                            && token.span.file == next.span.file
                            && token.span.end == next.span.start;
                    }
                }
                TokenKind::Comma if deep > 1 => {}
                TokenKind::GtEq | TokenKind::ShrEq => return false,
                TokenKind::Ident(_)
                | TokenKind::ColonColon
                | TokenKind::Tilde
                | TokenKind::Star
                | TokenKind::LParen
                | TokenKind::RParen
                | TokenKind::Pipe
                | TokenKind::Keyword(Keyword::Mut)
                | TokenKind::Keyword(Keyword::As) => {}
                TokenKind::Eof => return false,
                _ => return false,
            }
            at += 1;
        }
        false
    }

    /// Diagnoses type arguments written directly on `State` before expanding the name.
    fn no_type_args(&mut self, at: Span) {
        self.sink.push(
            Diagnostic::error(
                codes::E3006,
                "`State` already names the enclosing type",
                at,
            )
            .with_label("`State` takes no type arguments")
            .with_note("write `State` alone"),
        );
    }

    /// ```text
    /// expr_type_args = "::" type_args
    /// type_args      = "<" type { "," type } ">"
    /// ```
    ///
    /// Uses the same closing-angle splitting as types so `>>` splits into two `>`
    /// tokens.
    fn type_args(&mut self) -> Option<Vec<TypeExpr>> {
        if !self.type_args_ahead() {
            return Some(Vec::new());
        }
        self.pos += 2;
        let mut args = Vec::new();
        loop {
            args.push(self.type_name("type argument")?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.close_angle()?;
        Some(args)
    }

    /// ```text
    /// args = [ expr { "," expr } [ "," ] ]
    /// ```
    ///
    /// Parses parenthesized call arguments and returns them with the closing `)` span.
    fn call_args(&mut self) -> Option<(Vec<Expr>, Span)> {
        self.bump();
        let mut args = Vec::new();
        let mut said = false;
        if !self.at(&TokenKind::RParen) {
            loop {
                args.push(self.argument(&mut said)?);
                if !self.eat(&TokenKind::Comma)
                    || self.at(&TokenKind::RParen)
                {
                    break;
                }
            }
        }
        let close = self.expect(&TokenKind::RParen, "`)`")?;
        Some((args, close))
    }

    /// Parses an interpolated string, running a sub-parser on each embedded
    /// expression fragment extracted by the lexer.
    fn string(
        &mut self,
        parts: Vec<LexPart>,
        span: Span,
    ) -> Option<Expr> {
        let mut out = Vec::new();
        for part in parts {
            match part {
                LexPart::Text(t) => out.push(StrPart::Text(t)),
                LexPart::Expr(text, at) if text.trim() == "~" => {
                    out.push(StrPart::Why(at));
                }
                LexPart::Expr(text, at) => {
                    match parse_fragment(
                        &text,
                        at,
                        self.sink,
                        self.depth,
                        &mut self.next_id,
                        self.enclosing.clone(),
                        self.modules.clone(),
                        self.consts.clone(),
                    ) {
                        Some((e, bottom)) => {
                            self.peak = self.peak.max(bottom);
                            out.push(StrPart::Expr(e));
                        }
                        None => return None,
                    }
                }
            }
        }
        Some(Expr {
            id: self.next_id(),
            kind: ExprKind::Str(out),
            span,
        })
    }

    fn peek(&self) -> &Token {
        &self.tokens[self.pos.min(self.tokens.len() - 1)]
    }

    fn at(&self, kind: &TokenKind) -> bool {
        &self.peek().kind == kind
    }

    /// Consumes the current token if it matches `kind`, returning whether it did.
    fn eat(&mut self, kind: &TokenKind) -> bool {
        if self.at(kind) {
            self.bump();
            return true;
        }
        false
    }

    fn bump(&mut self) -> Token {
        let t = self.peek().clone();
        if self.pos < self.tokens.len() - 1 {
            self.pos += 1;
        }
        t
    }

    /// Consumes the expected token or reports a diagnostic describing what is missing.
    fn expect(
        &mut self,
        kind: &TokenKind,
        what: &str,
    ) -> Option<Span> {
        if self.at(kind) {
            return Some(self.bump().span);
        }
        self.unexpected(what);
        None
    }

    /// Parses a declared name and refuses `_`, which is a wildcard.
    fn decl_ident(
        &mut self,
        what: &str,
        hint: Option<&str>,
    ) -> Option<(String, Span)> {
        let (name, span) = self.ident(what)?;
        if name == "_" {
            let mut said = Diagnostic::error(
                codes::E2004,
                "`_` cannot be a name",
                span,
            )
            .with_label("`_` is a wildcard, not a name")
            .with_note("choose another name");
            if let Some(hint) = hint {
                said = said.with_help(hint);
            }
            self.sink.push(said);
        }
        Some((name, span))
    }

    fn ident(&mut self, what: &str) -> Option<(String, Span)> {
        if let TokenKind::Ident(name) = &self.peek().kind {
            let name = name.clone();
            return Some((name, self.bump().span));
        }
        if let TokenKind::Keyword(k) = &self.peek().kind {
            let word = keyword_word(*k);
            self.sink.push(
                Diagnostic::error(
                    codes::E2004,
                    format!(
                        "`{word}` is a language word and cannot be a \
                            name"
                    ),
                    self.peek().span,
                )
                .with_label("this word is reserved by the language")
                .with_note("choose another name"),
            );
            self.bump();
            return None;
        }
        self.unexpected(what);
        None
    }

    fn unexpected(&mut self, expected: &str) {
        let token = self.peek().clone();
        let got = describe(&token.kind);
        self.sink.error(
            codes::E2001,
            format!("expected {expected}, found {got}"),
            token.span,
        );
    }

    /// Synchronizes to the end of the current statement after an error.
    ///
    /// Closes any braces opened since `from` while leaving enclosing closing braces
    /// untouched. Stops immediately after a statement's own block if the next token
    /// starts a new statement so recovery never swallows subsequent statements.
    fn recover_to_statement(&mut self, from: usize) {
        let mut open: i64 = self.tokens[from..self.pos]
            .iter()
            .map(|t| match t.kind {
                TokenKind::LBrace => 1,
                TokenKind::RBrace => -1,
                _ => 0,
            })
            .sum();
        while !self.at(&TokenKind::Eof) {
            if self.at(&TokenKind::LBrace) {
                open += 1;
            }
            if self.at(&TokenKind::RBrace) {
                if open <= 0 {
                    return;
                }
                open -= 1;
                if open == 0 {
                    self.bump();
                    let ended = self.eat(&TokenKind::Semi)
                        || self.starts_statement();
                    if ended {
                        return;
                    }
                    continue;
                }
            }
            if self.at(&TokenKind::Semi) && open <= 0 {
                self.bump();
                return;
            }
            self.bump();
        }
    }

    /// Parses `expr~;` (explicit discard / ending a value).
    ///
    /// The `~` must be adjacent to the expression with no intervening whitespace so
    /// `node::next ~;` is not ambiguous. Type checking determines whether the target
    /// is a value, binding, or `~T` slot.
    fn end_of_value(&mut self, value: Expr) -> Option<Stmt> {
        let tilde = self.bump().span;
        if tilde.start != value.span.end {
            self.detached_tilde(tilde);
        }
        self.end_statement();
        Some(Stmt::Discard(value))
    }

    /// Parses a struct-literal field value: `= expr` or `~` (explicitly empty).
    ///
    /// `field~` initializes a `~T` field to empty; type checking rejects it for
    /// non-optional field types.
    fn field_value(&mut self, field_span: Span) -> Option<Expr> {
        if self.at(&TokenKind::Tilde) {
            let tilde = self.bump().span;
            if tilde.start != field_span.end {
                self.detached_tilde(tilde);
            }
            return Some(Expr {
                id: self.next_id(),
                kind: ExprKind::Empty,
                span: field_span.to(tilde),
            });
        }
        self.expect(&TokenKind::Eq, "`=`")?;
        self.expression()
    }

    /// Reports a diagnostic when `~` is separated from its target by whitespace.
    fn detached_tilde(&mut self, at: Span) {
        self.sink.push(
            Diagnostic::error(
                codes::E2018,
                "`~` is separated from what it ends",
                at,
            )
            .with_label("write it right after the expression, without \
                         a space")
            .with_note(
                "`~` belongs to the expression it ends: `next~`, \
                 `a + a~`",
            ),
        );
    }

    fn end_statement(&mut self) {
        if self.expect(&TokenKind::Semi, "`;`").is_none()
            && !self.starts_statement()
        {
            self.recover_to_statement(self.pos);
        }
    }

    /// Reports a stray `;` after a block that takes none, and consumes it.
    fn no_semicolon_after(&mut self, what: &str) {
        if self.at(&TokenKind::Semi) {
            let at = self.bump().span;
            self.sink.push(
                Diagnostic::error(
                    codes::E2001,
                    format!("no `;` is written after {what} block"),
                    at,
                )
                .with_label("a block ends the statement by itself")
                .with_help("remove the `;`"),
            );
        }
    }

    /// Reports whether the current token starts a new statement (used during error
    /// recovery after block-terminated statements).
    fn starts_statement(&self) -> bool {
        match &self.peek().kind {
            TokenKind::Keyword(k) => *k != Keyword::Else,
            TokenKind::Ident(_)
            | TokenKind::RBrace
            | TokenKind::Eof => true,
            _ => false,
        }
    }

    /// Advances past the end of the current top-level declaration by balancing brace
    /// nesting from file scope (`level`).
    fn recover_to_declaration(&mut self, level: i64, from: usize) {
        let base = self.braces.get(from).copied().unwrap_or_default();
        let mut open = self
            .braces
            .get(self.pos)
            .copied()
            .unwrap_or_default()
            - base;
        let boundary = self.pos > from
            && open == 0
            && self.after_declaration()
            && self.starts_top_declaration();
        let mut opened = false;
        while !self.at(&TokenKind::Eof) {
            if boundary {
                return;
            }
            if self.at(&TokenKind::LBrace) {
                open += 1;
                opened = true;
            }
            if self.at(&TokenKind::RBrace) {
                if level != 0 && open <= 0 {
                    return;
                }
                open -= 1;
                if open <= 0 {
                    self.bump();
                    return;
                }
            }
            if self.at(&TokenKind::Semi) && open <= 0 {
                self.bump();
                return;
            }
            self.bump();
        }
        if open > 0 && opened {
            self.unexpected("`}`");
        }
    }

    fn after_declaration(&self) -> bool {
        self.pos > 0
            && matches!(
                self.tokens.get(self.pos - 1).map(|t| &t.kind),
                Some(TokenKind::Semi | TokenKind::RBrace)
            )
    }

    fn starts_top_declaration(&self) -> bool {
        match &self.peek().kind {
            TokenKind::Ident(_) | TokenKind::Keyword(Keyword::Use)
            | TokenKind::Keyword(Keyword::Enum)
            | TokenKind::Keyword(Keyword::Test)
            | TokenKind::Keyword(Keyword::Scenario) => true,
            _ => false,
        }
    }
}

fn describe(kind: &TokenKind) -> String {
    match kind {
        TokenKind::Ident(n) => format!("name `{n}`"),
        TokenKind::Keyword(_) => "keyword".to_string(),
        TokenKind::Str(_) => "string".to_string(),
        TokenKind::Int(_) => "integer".to_string(),
        TokenKind::Dec(_) => "decimal".to_string(),
        TokenKind::Float(_) => "float".to_string(),
        TokenKind::Char(_) => "char".to_string(),
        TokenKind::Eof => "end of file".to_string(),
        other => format!("`{}`", sign(other)),
    }
}

/// Returns the display spelling of an operator token for diagnostics.
fn sign(kind: &TokenKind) -> &'static str {
    match kind {
        TokenKind::LParen => "(",
        TokenKind::RParen => ")",
        TokenKind::LBrace => "{",
        TokenKind::RBrace => "}",
        TokenKind::LBracket => "[",
        TokenKind::RBracket => "]",
        TokenKind::Semi => ";",
        TokenKind::Comma => ",",
        TokenKind::Plus => "+",
        TokenKind::Minus => "-",
        TokenKind::Star => "*",
        TokenKind::Slash => "/",
        TokenKind::Percent => "%",
        TokenKind::Shl => "<<",
        TokenKind::Shr => ">>",
        TokenKind::Amp => "&",
        TokenKind::Caret => "^",
        TokenKind::Pipe => "|",
        TokenKind::AmpAmp => "&&",
        TokenKind::PipePipe => "||",
        TokenKind::Bang => "!",
        TokenKind::Eq => "=",
        TokenKind::EqEq => "==",
        TokenKind::BangEq => "!=",
        TokenKind::Lt => "<",
        TokenKind::LtEq => "<=",
        TokenKind::Gt => ">",
        TokenKind::GtEq => ">=",
        TokenKind::Tilde => "~",
        TokenKind::Dot => ".",
        TokenKind::DotDot => "..",
        TokenKind::ColonColon => "::",
        TokenKind::Colon => ":",
        TokenKind::FatArrow => "=>",
        TokenKind::Question => "?",
        TokenKind::PlusEq => "+=",
        TokenKind::MinusEq => "-=",
        TokenKind::StarEq => "*=",
        TokenKind::SlashEq => "/=",
        TokenKind::PercentEq => "%=",
        TokenKind::AmpEq => "&=",
        TokenKind::PipeEq => "|=",
        TokenKind::CaretEq => "^=",
        TokenKind::ShlEq => "<<=",
        TokenKind::ShrEq => ">>=",
        _ => "unknown symbol",
    }
}

/// Reports whether `kind` is `=` or a compound assignment operator (`+=`, etc.).
fn assigns(kind: &TokenKind) -> bool {
    *kind == TokenKind::Eq || compound_op(kind).is_some()
}

/// Maps a compound assignment token (such as `+=`) to its binary operator.
fn compound_op(kind: &TokenKind) -> Option<BinOp> {
    Some(match kind {
        TokenKind::PlusEq => BinOp::Add,
        TokenKind::MinusEq => BinOp::Sub,
        TokenKind::StarEq => BinOp::Mul,
        TokenKind::SlashEq => BinOp::Div,
        TokenKind::PercentEq => BinOp::Rem,
        TokenKind::AmpEq => BinOp::BitAnd,
        TokenKind::PipeEq => BinOp::BitOr,
        TokenKind::CaretEq => BinOp::BitXor,
        TokenKind::ShlEq => BinOp::Shl,
        TokenKind::ShrEq => BinOp::Shr,
        _ => return None,
    })
}

/// Root of an assignment place: a variable name or pointer dereference.
enum PlaceRoot {
    Named(String, Span),
    Deref(Box<Expr>, Span),
}


impl<'a> Parser<'a> {
    /// Reports whether the current statement is a declaration rather than an
    /// expression by peeking one token ahead for `as`.
    fn looks_like_declaration(&self) -> bool {
        if self.at(&TokenKind::Keyword(Keyword::Shadow)) {
            return true;
        }
        matches!(
            self.peek().kind,
            TokenKind::Ident(_) | TokenKind::Keyword(_)
        ) && self.tokens.get(self.pos + 1).map(|t| &t.kind)
            == Some(&TokenKind::Keyword(Keyword::As))
    }

    /// ```text
    /// decl_stmt = [ "shadow" ] ident "as" [ "mut" ] type "=" expr ";"
    /// ```
    fn declaration(&mut self) -> Option<Stmt> {
        let is_shadow = self.eat(&TokenKind::Keyword(Keyword::Shadow));
        let (name, name_span) = self.decl_ident(
            "variable name",
            Some("drop the result with `f()~;`"),
        )?;
        self.expect(&TokenKind::Keyword(Keyword::As), "`as`")?;
        let is_mut = self.eat(&TokenKind::Keyword(Keyword::Mut));
        let ty = self.type_name("type name")?;
        self.expect(&TokenKind::Eq, "`=`")?;
        let value = self.expression()?;
        self.end_statement();
        Some(Stmt::Let(LetStmt {
            id: self.next_id(),
            name,
            name_span,
            is_mut,
            is_shadow,
            ty,
            value,
        }))
    }
}

/// Renders a token slice back into readable source-like text for diagnostics.
fn render_tokens(tokens: &[Token]) -> String {
    let text = |kind: &TokenKind| -> String {
        match kind {
            TokenKind::Ident(name) => name.clone(),
            TokenKind::Keyword(word) => keyword_word(*word).to_string(),
            TokenKind::Str(parts) => {
                let mut out = String::from("\"");
                for part in parts {
                    match part {
                        LexPart::Text(t) => out.push_str(t),
                        LexPart::Expr(raw, _) => {
                            out.push('{');
                            out.push_str(raw);
                            out.push('}');
                        }
                    }
                }
                out.push('"');
                out
            }
            TokenKind::Int(text)
            | TokenKind::Dec(text)
            | TokenKind::Float(text) => text.clone(),
            TokenKind::Char(c) => format!("'{c}'"),
            TokenKind::LParen => "(".into(),
            TokenKind::RParen => ")".into(),
            TokenKind::LBrace => "{".into(),
            TokenKind::RBrace => "}".into(),
            TokenKind::LBracket => "[".into(),
            TokenKind::RBracket => "]".into(),
            TokenKind::Semi => ";".into(),
            TokenKind::Comma => ",".into(),
            TokenKind::Plus => "+".into(),
            TokenKind::Minus => "-".into(),
            TokenKind::Star => "*".into(),
            TokenKind::Slash => "/".into(),
            TokenKind::Percent => "%".into(),
            TokenKind::Shl => "<<".into(),
            TokenKind::Shr => ">>".into(),
            TokenKind::Amp => "&".into(),
            TokenKind::Caret => "^".into(),
            TokenKind::Pipe => "|".into(),
            TokenKind::AmpAmp => "&&".into(),
            TokenKind::PipePipe => "||".into(),
            TokenKind::Bang => "!".into(),
            TokenKind::Eq => "=".into(),
            TokenKind::EqEq => "==".into(),
            TokenKind::BangEq => "!=".into(),
            TokenKind::FatArrow => "=>".into(),
            TokenKind::Tilde => "~".into(),
            TokenKind::Dot => ".".into(),
            TokenKind::DotDot => "..".into(),
            TokenKind::ColonColon => "::".into(),
            TokenKind::Colon => ":".into(),
            TokenKind::Question => "?".into(),
            TokenKind::Lt => "<".into(),
            TokenKind::LtEq => "<=".into(),
            TokenKind::Gt => ">".into(),
            TokenKind::GtEq => ">=".into(),
            TokenKind::PlusEq => "+=".into(),
            TokenKind::MinusEq => "-=".into(),
            TokenKind::StarEq => "*=".into(),
            TokenKind::SlashEq => "/=".into(),
            TokenKind::PercentEq => "%=".into(),
            TokenKind::AmpEq => "&=".into(),
            TokenKind::PipeEq => "|=".into(),
            TokenKind::CaretEq => "^=".into(),
            TokenKind::ShlEq => "<<=".into(),
            TokenKind::ShrEq => ">>=".into(),
            TokenKind::Eof => String::new(),
        }
    };
    let wordish = |kind: &TokenKind| {
        matches!(
            kind,
            TokenKind::Ident(_)
                | TokenKind::Keyword(_)
                | TokenKind::Str(_)
                | TokenKind::Int(_)
                | TokenKind::Dec(_)
                | TokenKind::Float(_)
                | TokenKind::Char(_)
        )
    };
    let binary = |kind: &TokenKind| {
        matches!(
            kind,
            TokenKind::Plus
                | TokenKind::Minus
                | TokenKind::Star
                | TokenKind::Slash
                | TokenKind::Percent
                | TokenKind::Shl
                | TokenKind::Shr
                | TokenKind::Amp
                | TokenKind::Caret
                | TokenKind::Pipe
                | TokenKind::AmpAmp
                | TokenKind::PipePipe
                | TokenKind::Eq
                | TokenKind::EqEq
                | TokenKind::BangEq
                | TokenKind::FatArrow
                | TokenKind::Lt
                | TokenKind::LtEq
                | TokenKind::Gt
                | TokenKind::GtEq
                | TokenKind::PlusEq
                | TokenKind::MinusEq
                | TokenKind::StarEq
                | TokenKind::SlashEq
                | TokenKind::PercentEq
                | TokenKind::AmpEq
                | TokenKind::PipeEq
                | TokenKind::CaretEq
                | TokenKind::ShlEq
                | TokenKind::ShrEq
        )
    };
    let mut out = String::new();
    for (i, token) in tokens.iter().enumerate() {
        if i > 0 {
            let prev = &tokens[i - 1].kind;
            let cur = &token.kind;
            let tight = matches!(
                cur,
                TokenKind::RParen
                    | TokenKind::RBracket
                    | TokenKind::RBrace
                    | TokenKind::Comma
                    | TokenKind::Semi
                    | TokenKind::Colon
                    | TokenKind::Dot
                    | TokenKind::DotDot
                    | TokenKind::ColonColon
                    | TokenKind::Question
            ) || matches!(
                prev,
                TokenKind::LParen
                    | TokenKind::LBracket
                    | TokenKind::LBrace
                    | TokenKind::Dot
                    | TokenKind::DotDot
                    | TokenKind::ColonColon
                    | TokenKind::Tilde
                    | TokenKind::Bang
            );
            let unary = matches!(prev, TokenKind::Minus)
                && (i == 1
                    || !wordish(&tokens[i - 2].kind)
                        && !matches!(
                            tokens[i - 2].kind,
                            TokenKind::RParen
                                | TokenKind::RBracket
                                | TokenKind::RBrace
                        ));
            let spaced = !tight
                && !unary
                && ((wordish(prev) && wordish(cur))
                    || (wordish(prev) && binary(cur))
                    || (binary(prev) && wordish(cur))
                    || binary(prev) && binary(cur)
                    || matches!(prev, TokenKind::Comma));
            if spaced {
                out.push(' ');
            }
        }
        out.push_str(&text(&token.kind));
    }
    out
}

/// Returns the source spelling of a keyword token for diagnostics complaining
/// about keywords used as identifiers.
fn keyword_word(k: Keyword) -> &'static str {
    match k {
        Keyword::As => "as",
        Keyword::Mut => "mut",
        Keyword::Shadow => "shadow",
        Keyword::True => "true",
        Keyword::False => "false",
        Keyword::If => "if",
        Keyword::Else => "else",
        Keyword::While => "while",
        Keyword::For => "for",
        Keyword::In => "in",
        Keyword::Break => "break",
        Keyword::Continue => "continue",
        Keyword::Return => "return",
        Keyword::Match => "match",
        Keyword::Enum => "enum",
        Keyword::Arena => "arena",
        Keyword::Create => "create",
        Keyword::Atomic => "atomic",
        Keyword::Emit => "emit",
        Keyword::Use => "use",
        Keyword::Test => "test",
        Keyword::Scenario => "scenario",
        Keyword::Assert => "assert",
        Keyword::Invariant => "invariant",
    }
}

impl<'a> Parser<'a> {
    /// ```text
    /// comparison = shift { ( "<" | "<=" | ">" | ">=" ) shift }
    /// ```
    ///
    /// The only precedence level that builds a chained node: `0 <= i < n` parses as
    /// a single chained comparison rather than `(0 <= i) < n`.
    fn comparison(&mut self) -> Option<Expr> {
        let start = self.pos;
        let first = self.shift()?;
        if self.at_word("within") {
            let first_end = self.pos;
            self.pos += 1;
            let second_start = self.pos;
            let list = self.shift()?;
            let second_end = self.pos;
            let left = render_tokens(&self.tokens[start..first_end]);
            let right = render_tokens(&self.tokens[second_start..second_end]);
            let span = first.span.to(list.span);
            self.sink.push(
                Diagnostic::error(
                    codes::E2015,
                    "`within` was removed",
                    span,
                )
                .with_label("this form is not in the language")
                .with_help(format!(
                    "write `0 <= {left} < {right}.len()` for a list, \
                     or `{right}.has({left})` for a map"
                )),
            );
            return Some(Expr {
                id: self.next_id(),
                kind: ExprKind::Bool(false),
                span,
            });
        }
        let mut rest: Vec<(BinOp, Expr)> = Vec::new();
        loop {
            let op = if self.eat(&TokenKind::Lt) {
                BinOp::Lt
            } else if self.eat(&TokenKind::LtEq) {
                BinOp::Le
            } else if self.eat(&TokenKind::Gt) {
                BinOp::Gt
            } else if self.eat(&TokenKind::GtEq) {
                BinOp::Ge
            } else {
                break;
            };
            let op_span = self.tokens[self.pos - 1].span;
            if let Some((prev, _)) = rest.last() {
                if prev.direction() != op.direction() {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E2010,
                            "chain links point opposite ways",
                            op_span,
                        )
                        .with_label("this link points the other way")
                        .with_note(
                            "split into two comparisons with `&&`",
                        ),
                    );
                }
            }
            rest.push((op, self.shift()?));
        }
        if rest.is_empty() {
            return Some(first);
        }
        if rest.len() == 1 {
            let (op, right) = rest.pop().unwrap();
            let span = first.span.to(right.span);
            return Some(Expr {
                id: self.next_id(),
                kind: ExprKind::Binary {
                    op,
                    left: Box::new(first),
                    right: Box::new(right),
                },
                span,
            });
        }
        let span = first.span.to(rest.last().unwrap().1.span);
        Some(Expr {
            id: self.next_id(),
            kind: ExprKind::Chain {
                first: Box::new(first),
                rest,
            },
            span,
        })
    }
}


/// Parses an expression embedded inside a string interpolation fragment.
///
/// Offsets spans to the fragment's starting position in the source file and
/// threads the enclosing nesting depth through so deeply nested interpolations
/// hit `MAX_NESTING` cleanly. Returns the updated peak depth.
fn parse_fragment(
    text: &str,
    at: Span,
    sink: &mut Sink,
    depth: u32,
    next_id: &mut u32,
    enclosing: Option<(String, Vec<String>)>,
    modules: HashSet<String>,
    consts: HashSet<String>,
) -> Option<(Expr, u32)> {
    let file = fortis_diagnostics::SourceFile::new(
        at.file,
        "substitution",
        text,
    );
    let mut inner = Sink::new();
    let tokens: Vec<Token> = fortis_lexer::Lexer::new(&file, &mut inner)
        .tokenize()
        .into_iter()
        .map(|t| {
            let span = Span::new(
                at.file,
                at.start + t.span.start,
                at.start + t.span.end,
            );
            let kind = match t.kind {
                TokenKind::Str(parts) => TokenKind::Str(
                    parts
                        .into_iter()
                        .map(|p| match p {
                            LexPart::Text(text) => LexPart::Text(text),
                            LexPart::Expr(text, sp) => LexPart::Expr(
                                text,
                                Span::new(
                                    at.file,
                                    at.start + sp.start,
                                    at.start + sp.end,
                                ),
                            ),
                        })
                        .collect(),
                ),
                other => other,
            };
            Token { kind, span }
        })
        .collect();
    let collected: Vec<_> = inner.diagnostics().to_vec();
    for mut d in collected {
        if let Some(primary) = d.primary.as_mut() {
            primary.span = Span::new(
                at.file,
                at.start + primary.span.start,
                at.start + primary.span.end,
            );
        }
        for label in &mut d.secondary {
            label.span = Span::new(
                at.file,
                at.start + label.span.start,
                at.start + label.span.end,
            );
        }
        sink.push(d);
    }
    sink.absorb_hidden(&inner);
    let braces = brace_prefix(&tokens);
    let mut inner = Parser {
        tokens,
        braces,
        pos: 0,
        sink,
        depth,
        peak: depth,
        next_id: *next_id,
        no_struct_lit: false,
        no_bare_block: false,
        in_substitution: true,
        prefix_range: false,
        dropped_arm: false,
        pattern_deep: false,
        tail_ok: false,
        tail_statement: false,
        enclosing,
        modules,
        consts,
    };
    if inner.at(&TokenKind::Eof) {
        inner.sink.push(
            Diagnostic::error(codes::E2011, "empty substitution", at)
                .with_label("this substitution is empty")
                .with_note("write an expression between the braces"),
        );
        return None;
    }
    if let Some(brace) = inner
        .tokens
        .iter()
        .find(|t| matches!(t.kind, TokenKind::LBrace))
    {
        inner.sink.push(
            Diagnostic::error(
                codes::E2005,
                "braces `{ ... }` are not written inside a string \
                 substitution",
                brace.span,
            )
            .with_label("nested braces start here")
            .with_note(
                "take the value into a name first: \
                 `v as ... = ...; std::io::print(\"{v}\")`",
            ),
        );
    }
    let result = inner.expression()?;
    *next_id = inner.next_id;
    if !inner.at(&TokenKind::Eof) {
        inner.sink.push(
            Diagnostic::error(
                codes::E2012,
                "extra text in the substitution",
                inner.peek().span,
            )
            .with_label("this text is outside the expression")
            .with_note("only one expression fits between the braces"),
        );
        return None;
    }
    Some((result, inner.peak))
}

impl<'a> Parser<'a> {
    /// ```text
    /// if_stmt = "if" condition block [ "else" ( if_stmt | block ) ]
    /// ```
    ///
    /// Conditions omit parentheses because the mandatory `{` unambiguously marks
    /// their end.
    fn if_stmt(&mut self) -> Option<Stmt> {
        self.expect(&TokenKind::Keyword(Keyword::If), "`if`")?;
        let cond = self.header_expr(true)?;
        let then_block = self.block()?;
        let else_block =
            if self.eat(&TokenKind::Keyword(Keyword::Else)) {
                if self.at(&TokenKind::Keyword(Keyword::If)) {
                    self.deeper()?;
                    let inner = self.if_stmt();
                    self.depth -= 1;
                    let inner = inner?;
                    let span = inner.span();
                    Some(Block {
                        id: self.next_id(),
                        statements: vec![inner],
                        span,
                        tail: false,
                    })
                } else {
                    Some(self.block()?)
                }
            } else {
                None
            };
        Some(Stmt::If(IfStmt {
            cond,
            then_block,
            else_block,
        }))
    }
}

impl<'a> Parser<'a> {
    /// ```text
    /// while_stmt = "while" condition block
    /// ```
    fn while_stmt(&mut self) -> Option<Stmt> {
        self.expect(&TokenKind::Keyword(Keyword::While), "`while`")?;
        let cond = self.header_expr(true)?;
        let body = self.block()?;
        Some(Stmt::While(WhileStmt { cond, body }))
    }

    /// ```text
    /// for_stmt = "for" binder [ "," binder ] "in" expr block
    /// binder   = ident | "_"
    /// ```
    fn for_stmt(&mut self) -> Option<Stmt> {
        self.expect(&TokenKind::Keyword(Keyword::For), "`for`")?;
        let (name, name_span) = self.ident("loop variable name")?;
        let value = if self.eat(&TokenKind::Comma) {
            let (name, span) = self.ident("loop value name")?;
            Some((name, span))
        } else {
            None
        };
        self.expect(&TokenKind::Keyword(Keyword::In), "`in`")?;
        let source = self.header_expr(false)?;
        let body = self.block()?;
        let id = self.next_id();
        let value = value.map(|(name, span)| ForValue {
            id: self.next_id(),
            name,
            span,
        });
        Some(Stmt::For(ForStmt {
            id,
            name,
            name_span,
            value,
            source,
            body,
        }))
    }

    /// Reports whether the current statement begins an assignment by peeking ahead
    /// for `=` or a compound assignment operator.
    fn looks_like_assignment(&self) -> bool {
        self.scan_place(self.pos)
            .and_then(|at| self.tokens.get(at))
            .is_some_and(|t| assigns(&t.kind))
    }

    fn skip_balanced(
        &self,
        mut at: usize,
        open: &TokenKind,
        close: &TokenKind,
    ) -> Option<usize> {
        let mut depth = 0usize;
        loop {
            match self.tokens.get(at).map(|t| &t.kind) {
                Some(k) if k == open => depth += 1,
                Some(k) if k == close => depth -= 1,
                Some(TokenKind::Eof) | None => return None,
                _ => {}
            }
            at += 1;
            if depth == 0 {
                return Some(at);
            }
        }
    }

    fn scan_unary_place(&self, mut at: usize) -> Option<usize> {
        loop {
            match self.tokens.get(at).map(|t| &t.kind) {
                Some(
                    TokenKind::Minus
                    | TokenKind::Bang
                    | TokenKind::Star,
                ) => at += 1,
                Some(TokenKind::Amp) => {
                    at += 1;
                    if matches!(
                        self.tokens.get(at).map(|t| &t.kind),
                        Some(TokenKind::Keyword(Keyword::Mut))
                    ) {
                        at += 1;
                    }
                }
                _ => break,
            }
        }
        at = match self.tokens.get(at).map(|t| &t.kind) {
            Some(TokenKind::Ident(_)) => at + 1,
            Some(TokenKind::LParen) => self.skip_balanced(
                at,
                &TokenKind::LParen,
                &TokenKind::RParen,
            )?,
            _ => return None,
        };
        loop {
            match self.tokens.get(at).map(|t| &t.kind) {
                Some(TokenKind::Dot) => {
                    if !matches!(
                        self.tokens.get(at + 1).map(|t| &t.kind),
                        Some(TokenKind::Ident(_))
                    ) {
                        return None;
                    }
                    at += 2;
                }
                Some(TokenKind::ColonColon) => {
                    if !matches!(
                        self.tokens.get(at + 1).map(|t| &t.kind),
                        Some(TokenKind::Ident(_))
                    ) {
                        return None;
                    }
                    at += 2;
                }
                Some(TokenKind::LBracket) => {
                    at = self.skip_balanced(
                        at,
                        &TokenKind::LBracket,
                        &TokenKind::RBracket,
                    )?;
                }
                Some(TokenKind::LParen) => {
                    at = self.skip_balanced(
                        at,
                        &TokenKind::LParen,
                        &TokenKind::RParen,
                    )?;
                }
                _ => return Some(at),
            }
        }
    }

    fn scan_place(&self, at: usize) -> Option<usize> {
        let mut at = match self.tokens.get(at).map(|t| &t.kind) {
            Some(TokenKind::Ident(_)) => at + 1,
            Some(TokenKind::Star) => self.scan_unary_place(at + 1)?,
            Some(TokenKind::LParen) => {
                let end = self.scan_place(at + 1)?;
                if !matches!(
                    self.tokens.get(end).map(|t| &t.kind),
                    Some(TokenKind::RParen)
                ) {
                    return None;
                }
                end + 1
            }
            _ => return None,
        };
        loop {
            match self.tokens.get(at).map(|t| &t.kind) {
                Some(TokenKind::Dot | TokenKind::ColonColon) => {
                    if !matches!(
                        self.tokens.get(at + 1).map(|t| &t.kind),
                        Some(TokenKind::Ident(_))
                    ) {
                        return None;
                    }
                    at += 2;
                }
                Some(TokenKind::LBracket) => {
                    at = self.skip_balanced(
                        at,
                        &TokenKind::LBracket,
                        &TokenKind::RBracket,
                    )?;
                }
                _ => return Some(at),
            }
        }
    }

    /// ```text
    /// assign_place = ( "*" unary | "(" assign_place ")" | ident )
    ///                { "::" ident | "[" expr "]" }
    /// ```
    fn assign_place(
        &mut self,
    ) -> Option<(PlaceRoot, Vec<Step>, Vec<Span>)> {
        let start = self.peek().span;
        let (root, mut path, mut ends) =
            if self.eat(&TokenKind::LParen) {
                self.deeper()?;
                let inner = self.assign_place();
                self.depth -= 1;
                let inner = inner?;
                self.expect(&TokenKind::RParen, "`)`")?;
                inner
            } else if self.at(&TokenKind::Star) {
                let star = self.bump().span;
                self.deeper()?;
                let ptr = self.unary();
                self.depth -= 1;
                let ptr = ptr?;
                let span = star.to(ptr.span);
                (
                    PlaceRoot::Deref(Box::new(ptr), span),
                    Vec::new(),
                    Vec::new(),
                )
            } else {
                let (name, name_span) = self.ident("variable name")?;
                (
                    PlaceRoot::Named(name, name_span),
                    Vec::new(),
                    Vec::new(),
                )
            };
        loop {
            if self.eat(&TokenKind::ColonColon) {
                let (field, at) = self.ident("field name")?;
                path.push(Step::Field(field, at));
                ends.push(start.to(at));
                continue;
            }
            if self.at(&TokenKind::Dot) {
                let dot = self.bump().span;
                let (field, at) = self.ident("field name")?;
                self.sink.push(
                    Diagnostic::error(
                        codes::E2015,
                        "a field is written with `::`, not `.`"
                            .to_string(),
                        dot.to(at),
                    )
                    .with_label("this form is not in the language")
                    .with_help(format!("write `::{field}`")),
                );
                path.push(Step::Field(field, at));
                ends.push(start.to(at));
                continue;
            }
            if self.at(&TokenKind::LBracket) {
                self.bump();
                path.push(Step::Index(self.expression()?));
                let end = self.expect(&TokenKind::RBracket, "`]`")?;
                ends.push(start.to(end));
                continue;
            }
            break;
        }
        Some((root, path, ends))
    }

    /// ```text
    /// assign_stmt = assign_place ( "=" | "+=" | "-=" | "*=" | "/="
    ///               | "%=" | "&=" | "|=" | "^=" | "<<=" | ">>=" ) expr ";"
    /// ```
    ///
    /// Compound operators are preserved in the AST so the left-hand place is
    /// evaluated only once.
    fn assignment(&mut self) -> Option<Stmt> {
        let start = self.peek().span;
        let (root, path, ends) = self.assign_place()?;
        let op = compound_op(&self.peek().kind);
        if op.is_some() {
            self.bump();
        } else {
            self.expect(&TokenKind::Eq, "`=`")?;
        }
        let value = self.expression()?;
        self.end_statement();
        let (name, name_span, deref) = match root {
            PlaceRoot::Named(name, at) => (name, at, None),
            PlaceRoot::Deref(ptr, at) => {
                (String::new(), at, Some(ptr))
            }
        };
        Some(Stmt::Assign(AssignStmt {
            start,
            id: self.next_id(),
            root_id: self.next_id(),
            name,
            name_span,
            deref,
            path,
            op,
            ends,
            value,
        }))
    }

    /// Parses `break;` and `continue;` statements.
    fn jump_stmt(&mut self) -> Option<Stmt> {
        let span = self.peek().span;
        if self.eat(&TokenKind::Keyword(Keyword::Break)) {
            self.end_statement();
            return Some(Stmt::Break(span));
        }
        if self.eat(&TokenKind::Keyword(Keyword::Continue)) {
            self.end_statement();
            return Some(Stmt::Continue(span));
        }
        None
    }
}

impl<'a> Parser<'a> {
    /// ```text
    /// range = or [ ".." [ or ] ]
    /// ```
    ///
    /// Lowest expression precedence: `0..n + 1` means `0..(n + 1)`. Non-chaining: a
    /// second `..` is a parse error.
    fn range(&mut self) -> Option<Expr> {
        if self.prefix_range && self.at(&TokenKind::DotDot) {
            let dots = self.bump().span;
            let end = self.or()?;
            let span = dots.to(end.span);
            return Some(Expr {
                id: self.next_id(),
                span,
                kind: ExprKind::Range {
                    start: None,
                    end: Some(Box::new(end)),
                },
            });
        }
        let start = self.or()?;
        if !self.eat(&TokenKind::DotDot) {
            return Some(start);
        }
        let dots = self.tokens[self.pos - 1].span;
        let end = if self.range_ends_here() {
            None
        } else {
            Some(Box::new(self.or()?))
        };
        let last = end.as_ref().map_or(dots, |e| e.span);
        Some(Expr {
            id: self.next_id(),
            span: start.span.to(last),
            kind: ExprKind::Range {
                start: Some(Box::new(start)),
                end,
            },
        })
    }

    /// Reports whether a range ends immediately after `..` (open-ended range before
    /// a block, `;`, closing delimiter, or comma).
    fn range_ends_here(&self) -> bool {
        matches!(
            self.peek().kind,
            TokenKind::LBrace
                | TokenKind::RBrace
                | TokenKind::Semi
                | TokenKind::RParen
                | TokenKind::RBracket
                | TokenKind::Comma
                | TokenKind::FatArrow
                | TokenKind::Eof
        )
    }
}



impl<'a> Parser<'a> {
    /// ```text
    /// return_stmt = "return" [ expr | "~" ] ";"
    /// ```
    ///
    /// A `;` immediately after `return` denotes an empty return; `return ~;`
    /// returns an explicit absence whose expression spans `return ~`.
    fn return_stmt(&mut self) -> Option<Stmt> {
        let span = self.peek().span;
        self.expect(&TokenKind::Keyword(Keyword::Return), "`return`")?;
        let value = if self.at(&TokenKind::Semi) {
            None
        } else if self.at(&TokenKind::Tilde)
            && self.next_is(&TokenKind::Semi)
        {
            let tilde = self.bump().span;
            Some(Expr {
                id: self.next_id(),
                kind: ExprKind::Empty,
                span: span.to(tilde),
            })
        } else {
            Some(self.expression()?)
        };
        self.end_statement();
        Some(Stmt::Return(ReturnStmt { value, span, local: false }))
    }
}

impl<'a> Parser<'a> {
    /// ```text
    /// fn_body = "{" { stmt } [ expr ] "}"
    /// ```
    ///
    /// When `answers` is `true`, a trailing expression without `;` is lowered into an
    /// explicit `return` node. When `false`, it is diagnosed as a missing `;` with a
    /// hint if a return value was intended.
    fn body(&mut self, answers: bool) -> Option<Block> {
        let mut body = self.braced(true)?;
        if !body.tail {
            return Some(body);
        }
        body.tail = false;
        let Some(Stmt::Expr(value)) = body.statements.pop() else {
            unreachable!("a tail is always an expression");
        };
        if answers {
            let span = value.span;
            body.statements.push(Stmt::Return(ReturnStmt {
                value: Some(value),
                span,
                local: false,
            }));
            return Some(body);
        }
        self.sink.push(
            Diagnostic::error(
                codes::E2001,
                "expected `;`, found `}`",
                self.tokens[self.pos - 1].span,
            )
            .with_note(
                "no result without `as`: add `;` or declare the type",
            ),
        );
        body.statements.push(Stmt::Expr(value));
        Some(body)
    }
}

impl<'a> Parser<'a> {
    /// ```text
    /// match_expr = "match" ( expr | block ) "{"
    ///              [ arm { "," arm } [ "," ] ] "}"
    /// ```
    ///
    /// Parsed as a primary expression so `match x { ... } + 1` binds tighter than
    /// addition. A braced first block is the transactional form.
    fn match_expr(&mut self) -> Option<Expr> {
        self.match_with(false)
    }

    /// Parses a match whose arms give expressions, or `conditions` of `ensures`.
    fn match_with(&mut self, conditions: bool) -> Option<Expr> {
        let start = self.peek().span;
        self.expect(&TokenKind::Keyword(Keyword::Match), "`match`")?;
        let scrutinee = if !conditions && self.at(&TokenKind::LBrace) {
            let block = self.braced(true)?;
            let span = block.span;
            Expr {
                id: self.next_id(),
                kind: ExprKind::Block(Box::new(block)),
                span,
            }
        } else {
            self.header_expr(false)?
        };
        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut arms = Vec::new();
        while !self.at(&TokenKind::RBrace) && !self.at(&TokenKind::Eof)
        {
            let arm = self.arm(conditions)?;
            if !std::mem::take(&mut self.dropped_arm) {
                arms.push(arm);
            }
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        let close = self.expect(&TokenKind::RBrace, "`}`")?;
        Some(Expr {
            id: self.next_id(),
            kind: ExprKind::Match(MatchExpr {
                scrutinee: Box::new(scrutinee),
                arms,
            }),
            span: start.to(close),
        })
    }

    /// ```text
    /// arm     = pattern "=>" ( fn_body | expr )
    /// pattern = "_" | "()" | "~" | "~_" | "~" ident "as" type
    ///         | "~" record_pattern | "~" variant_pattern
    ///         | "~" name_path "::" ident | ident "as" type
    ///         | record_pattern | variant_pattern | expr
    /// ```
    ///
    /// `_` is recognized contextually as a single-underscore identifier rather than a
    /// separate keyword token.
    fn arm(&mut self, conditions: bool) -> Option<Arm> {
        // A `>` closing a generic type may split `=>` into `=` and `>`.
        let start = self.peek().span;
        self.pattern_deep = false;
        let removed = self.at_word("ok")
            && self.next_is(&TokenKind::LParen)
            || self.at_removed("fail");
        let pattern = if self.at_wildcard() {
            self.pos += 1;
            Pattern::Wildcard
        } else if self.at(&TokenKind::LParen)
            && self.next_is(&TokenKind::RParen)
            && self.tokens.get(self.pos + 2).map(|t| &t.kind)
                == Some(&TokenKind::FatArrow)
        {
            let open = self.bump().span;
            let close = self.bump().span;
            Pattern::Unit(open.to(close))
        } else if self.at(&TokenKind::Tilde) {
            self.fault_pattern()?
        } else if matches!(self.peek().kind, TokenKind::Ident(_))
            && self.next_is(&TokenKind::Keyword(Keyword::As))
        {
            let (name, name_span) = self.ident("name")?;
            self.bump();
            let ty = self.type_name("type of the value")?;
            Pattern::Typed {
                id: self.next_id(),
                name,
                name_span,
                ty,
            }
        } else if removed {
            self.removed(
                start,
                "this pattern was removed",
                "an absence is handled by steps: `.then`, `.or`, \
                 `.or_else`; `match` is for ordinary values",
            );
            while !self.at(&TokenKind::FatArrow)
                && !self.at(&TokenKind::Eof)
            {
                self.bump();
            }
            self.dropped_arm = true;
            Pattern::Wildcard
        } else {
            self.parse_pattern(true, false, false)?
        };
        if self.at(&TokenKind::FatArrow) {
            self.bump();
        } else if self.at(&TokenKind::Eq) && self.next_is(&TokenKind::Gt)
        {
            self.bump();
            self.bump();
        } else {
            self.expect(&TokenKind::FatArrow, "`=>`")?;
        }
        if self.at_removed("fail") {
            let at = self.bump().span;
            self.removed(
                at,
                "`fail` was removed",
                "an absence comes from a step: `.when { ... }`, \
                 `.first()` or `.or_return()`",
            );
        }
        let outer = self.lift();
        let value = if self.at(&TokenKind::LBrace) {
            self.braced(true).map(|block| {
                let span = block.span;
                Expr {
                    id: self.next_id(),
                    span,
                    kind: ExprKind::Block(Box::new(block)),
                }
            })
        } else if conditions {
            self.condition()
        } else {
            self.expression()
        };
        self.restore(outer);
        let value = value?;
        let span = start.to(value.span);
        Some(Arm {
            id: self.next_id(),
            pattern,
            value,
            span,
        })
    }

    fn at_wildcard(&self) -> bool {
        self.at_word("_")
    }

    /// Parses a fault pattern starting at `~`.
    ///
    /// `~` alone matches the unnamed fault; `~_` matches any fault;
    /// `~c as A` binds the payload of `A`; `~A { .. }`,
    /// `~A::V(..)` and `~E::V` match the payload itself.
    fn fault_pattern(&mut self) -> Option<Pattern> {
        let open = self.bump().span;
        if self.at(&TokenKind::FatArrow) {
            return Some(Pattern::Absent(open));
        }
        let inner = if self.at_wildcard() {
            self.pos += 1;
            Pattern::Wildcard
        } else if matches!(self.peek().kind, TokenKind::Ident(_))
            && self.next_is(&TokenKind::Keyword(Keyword::As))
        {
            let (name, name_span) = self.ident("name")?;
            self.bump();
            let ty = self.type_path("type of the fault")?;
            Pattern::Typed {
                id: self.next_id(),
                name,
                name_span,
                ty,
            }
        } else if self.record_follows() {
            self.record_pattern(true)?
        } else if let Some(variant) = self.variant_pattern() {
            variant
        } else if self.pattern_deep {
            return None;
        } else if matches!(self.peek().kind, TokenKind::Ident(_))
            && self.next_is(&TokenKind::ColonColon)
        {
            let literal = self.parse_pattern(true, false, false)?;
            if !matches!(
                &literal,
                Pattern::Literal(Expr {
                    kind: ExprKind::Member { path: true, .. },
                    ..
                })
            ) {
                let at = self.peek().span;
                self.sink.push(
                    Diagnostic::error(
                        codes::E2001,
                        "expected a fault pattern",
                        at,
                    )
                    .with_label("this is not a fault pattern")
                    .with_help(
                        "write `~c as Card`, `~Card::Expired`, \
                         `~_` or `~`",
                    ),
                );
                return None;
            }
            literal
        } else {
            let at = self.peek().span;
            self.sink.push(
                Diagnostic::error(
                    codes::E2001,
                    "expected a fault pattern",
                    at,
                )
                .with_label("this is not a fault pattern")
                .with_help(
                    "write `~c as Card`, `~Card::Expired`, `~_` or \
                     `~`",
                ),
            );
            return None;
        };
        let span = open.to(pattern_span(&inner, open));
        Some(Pattern::Fault {
            id: self.next_id(),
            inner: Box::new(inner),
            span,
        })
    }

    /// Reports whether the current token is an identifier matching `word` (used for
    /// contextual words such as `_` and `within`).
    fn at_word(&self, word: &str) -> bool {
        let TokenKind::Ident(name) = &self.peek().kind else {
            return false;
        };
        name == word
    }

    /// Reports whether token `at` is the contextual word of a contract clause.
    fn clause_word_at(&self, at: usize) -> bool {
        matches!(
            self.tokens.get(at).map(|t| &t.kind),
            Some(TokenKind::Ident(name))
                if name == "requires" || name == "ensures"
        )
    }
}

/// Maximum allowed AST nesting depth shared across parentheses, blocks, unary
/// operators, chains, type layers, `else if`, and string interpolations.
const MAX_NESTING: u32 = 256;


impl<'a> Parser<'a> {
    /// ```text
    /// type = "~" ( "(" type ")" | "()" | type_path )
    ///      | core [ "~" fault_set ]
    /// core = "()" | "*" [ "mut" ] type
    ///      | "(" [ type { "," type } ] ")" [ "as" ( type | "()" ) ]
    ///        [ "(" [ ident { "," ident } ] ")" ]
    ///      | type_path
    /// fault_set = "~" | type_path { "|" type_path } [ "|" "~" ]
    /// ```
    fn type_name(&mut self, what: &str) -> Option<TypeExpr> {
        let entry = self.depth;
        self.deeper()?;
        let got = self.type_name_inner(what);
        self.depth = entry;
        got
    }

    fn type_name_inner(&mut self, what: &str) -> Option<TypeExpr> {
        let start = self.peek().span;
        if self.eat(&TokenKind::Tilde) {
            if self.at(&TokenKind::Tilde) {
                self.double_optional();
                return None;
            }
            let inner = if self.at(&TokenKind::LParen) {
                if self.next_is(&TokenKind::RParen)
                    && self.tokens.get(self.pos + 2).map(|t| &t.kind)
                        == Some(&TokenKind::Keyword(Keyword::As))
                {
                    self.paren_type(what)?
                } else if self.next_is(&TokenKind::RParen) {
                    let open = self.bump().span;
                    let close = self.bump().span;
                    TypeExpr::named("()", open.to(close))
                } else {
                    self.paren_type(what)?
                }
            } else {
                self.type_path(what)?
            };
            if self.at(&TokenKind::Tilde) {
                self.double_optional_fault();
                self.bump();
                let _ = self.fault_set_after_tilde(what);
                return None;
            }
            return Some(TypeExpr {
                span: start.to(inner.span),
                kind: TypeExprKind::Optional(
                    Box::new(inner),
                    vec![FaultExpr::Unnamed],
                ),
            });
        }
        if self.eat(&TokenKind::Star) {
            let mutable = self.eat(&TokenKind::Keyword(Keyword::Mut));
            let inner = self.type_name(what)?;
            return Some(TypeExpr {
                span: start.to(inner.span),
                kind: TypeExprKind::Ptr {
                    mutable,
                    inner: Box::new(inner),
                },
            });
        }
        let core = if self.at(&TokenKind::LParen) {
            self.paren_type(what)?
        } else {
            self.type_path(what)?
        };
        if !self.eat(&TokenKind::Tilde) {
            return Some(core);
        }
        let faults = self.fault_set_after_tilde(what)?;
        let last = self.tokens[self.pos - 1].span;
        Some(TypeExpr {
            span: core.span.to(last),
            kind: TypeExprKind::Optional(Box::new(core), faults),
        })
    }

    /// Parses a fault set after `T ~` has consumed its leading `~`.
    ///
    /// ```text
    /// fault_set = "~" | type_path { "|" type_path } [ "|" "~" ]
    /// ```
    ///
    /// `~` closes the set: `|` cannot follow it.
    fn fault_set_after_tilde(
        &mut self,
        what: &str,
    ) -> Option<Vec<FaultExpr>> {
        if self.eat(&TokenKind::Tilde) {
            return Some(vec![FaultExpr::Unnamed]);
        }
        let mut faults =
            vec![FaultExpr::Type(self.type_path(what)?)];
        while self.eat(&TokenKind::Pipe) {
            if self.eat(&TokenKind::Tilde) {
                faults.push(FaultExpr::Unnamed);
                break;
            }
            faults.push(FaultExpr::Type(self.type_path(what)?));
        }
        Some(faults)
    }

    /// Diagnoses a fault set written right after a `~`-prefixed type.
    fn double_optional_fault(&mut self) {
        self.sink.push(
            Diagnostic::error(
                codes::E2006,
                "a fault set after `~` needs brackets",
                self.peek().span,
            )
            .with_label("this `~` follows another `~`")
            .with_help("write `T ~ E | ~` or `~(T ~ E)`"),
        );
    }

    /// ```text
    /// type_path = ident { "::" ident } [ type_args ]
    /// ```
    fn type_path(&mut self, what: &str) -> Option<TypeExpr> {
        let start = self.peek().span;
        let (mut name, mut span) = self.ident(what)?;
        let mut has_path = false;
        while self.eat(&TokenKind::ColonColon) {
            has_path = true;
            let (part, part_span) = self.ident("type name")?;
            name.push_str("::");
            name.push_str(&part);
            span = part_span;
        }
        if !has_path && name == "State" {
            return self.own_type(span);
        }
        if !has_path && name == "Outcome" && self.at(&TokenKind::Lt) {
            let (inner, at) = self.outcome_type(start)?;
            self.removed(
                at,
                "`Outcome` was removed",
                "a result that may be absent is `~T`",
            );
            return Some(TypeExpr {
                span: at,
                kind: TypeExprKind::Optional(
                    Box::new(inner),
                    vec![FaultExpr::Unnamed],
                ),
            });
        }
        let name_span = start.to(span);
        let mut args = Vec::new();
        if self.eat(&TokenKind::Lt) {
            loop {
                args.push(self.type_name("argument type")?);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            span = self.close_angle()?;
        }
        Some(TypeExpr {
            kind: TypeExprKind::Named { name, name_span, args },
            span: start.to(span),
        })
    }

    /// Expands `State` in type position to the enclosing type declaration with its
    /// parameters so downstream phases and diagnostics see the real type name.
    fn own_type(&mut self, at: Span) -> Option<TypeExpr> {
        let full = match self.enclosing.clone() {
            Some((name, generics)) => {
                let full = TypeExpr {
                    kind: TypeExprKind::Named {
                        name,
                        name_span: at,
                        args: generics
                            .into_iter()
                            .map(|name| TypeExpr::named(name, at))
                            .collect(),
                    },
                    span: at,
                };
                if self.at(&TokenKind::Lt) {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E3006,
                            format!("`State` already names `{full}`"),
                            at,
                        )
                        .with_label("`State` takes no type arguments")
                        .with_note("write `State` alone"),
                    );
                }
                full
            }
            None => {
                self.outside_state(at);
                TypeExpr::named("State", at)
            }
        };
        if self.eat(&TokenKind::Lt) {
            loop {
                self.type_name("argument type")?;
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.close_angle()?;
        }
        Some(full)
    }

    /// Expands `State` in expression position (`State { ... }`, `State(...)`) to the
    /// enclosing type name without parameters (inferred by type checking).
    fn own_name(&mut self, at: Span) -> String {
        match self.enclosing.clone() {
            Some((name, _)) => name,
            None => {
                self.outside_state(at);
                "State".to_string()
            }
        }
    }

    fn outside_state(&mut self, at: Span) {
        self.sink.push(
            Diagnostic::error(
                codes::E3006,
                "`State` names a type only inside its own declaration",
                at,
            )
            .with_label("there is no type around this")
            .with_note(
                "outside a `struct`, `entity` or `cell`, name the \
                 type itself",
            ),
        );
    }

    fn result_type(&mut self) -> Option<TypeExpr> {
        let ty = self.type_name("result type")?;
        let bare_function = match &ty.kind {
            TypeExprKind::Fn { .. } => true,
            TypeExprKind::Optional(inner, _) => {
                matches!(inner.kind, TypeExprKind::Fn { .. })
            }
            _ => false,
        };
        if bare_function {
            self.sink.push(
                Diagnostic::error(
                    codes::E2001,
                    "a function result of function type needs \
                     parentheses",
                    ty.span,
                )
                .with_note(format!("write `as ({ty})`")),
            );
        }
        Some(ty)
    }

    fn paren_type(&mut self, what: &str) -> Option<TypeExpr> {
        let opening = self.pos;
        let open = self.expect(&TokenKind::LParen, "`(`")?;
        let mut params = Vec::new();
        while !self.at(&TokenKind::RParen) {
            params.push(self.type_name(what)?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        let close = self.expect(&TokenKind::RParen, "`)`")?;
        if self.at(&TokenKind::Minus) && self.next_is(&TokenKind::Gt) {
            self.pos = opening;
            self.unexpected(what);
            return None;
        }
        if !self.eat(&TokenKind::Keyword(Keyword::As)) {
            if params.is_empty() && self.at(&TokenKind::Tilde) {
                return Some(TypeExpr::named("()", open.to(close)));
            }
            if params.len() != 1 {
                self.expect(&TokenKind::Keyword(Keyword::As), "`as`")?;
                return None;
            }
            return Some(TypeExpr {
                kind: TypeExprKind::Group(Box::new(params.remove(0))),
                span: open.to(close),
            });
        }
        let bare_result = self.at(&TokenKind::LParen)
            && self.next_is(&TokenKind::RParen)
            && self.tokens.get(self.pos + 2).map(|t| &t.kind)
                != Some(&TokenKind::Tilde);
        let result = if bare_result {
            self.bump();
            self.bump();
            None
        } else {
            Some(Box::new(self.type_name("function result type")?))
        };
        let mut contracts = None;
        if self.eat(&TokenKind::LParen) {
            let mut words = Vec::new();
            if !self.eat(&TokenKind::RParen) {
                loop {
                    words.push(self.ident("contract name")?);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(&TokenKind::RParen, "`)`")?;
            }
            contracts = Some(words);
        }
        Some(TypeExpr {
            kind: TypeExprKind::Fn { params, result, contracts },
            span: open.to(self.tokens[self.pos - 1].span),
        })
    }

    /// Diagnoses two consecutive `~` tokens without separating parentheses.
    fn double_optional(&mut self) {
        self.sink.push(
            Diagnostic::error(
                codes::E2006,
                "two optional layers need brackets",
                self.peek().span,
            )
            .with_label("a second `~` right after the first")
            .with_note(
                "write `~(~T)`: the bracket shows where the outer \
                 layer ends",
            ),
        );
    }

    /// Consumes a single closing `>`, splitting a lexed `>>` shift token in place.
    ///
    /// Required for nested generics like `List<List<int>>` while keeping `a >> b`
    /// lexed as a shift outside type argument lists.
    fn close_angle(&mut self) -> Option<Span> {
        if self.at(&TokenKind::Shr) {
            let span = self.peek().span;
            self.tokens[self.pos].kind = TokenKind::Gt;
            self.tokens[self.pos].span.start += 1;
            return Some(Span::new(span.file, span.start, span.start + 1));
        }
        if self.at(&TokenKind::ShrEq) {
            let span = self.peek().span;
            self.tokens[self.pos].kind = TokenKind::GtEq;
            self.tokens[self.pos].span.start += 1;
            return Some(Span::new(span.file, span.start, span.start + 1));
        }
        if self.at(&TokenKind::GtEq) {
            let span = self.peek().span;
            self.tokens[self.pos].kind = TokenKind::Eq;
            self.tokens[self.pos].span = Span::new(
                span.file,
                span.start + 1,
                span.start + 2,
            );
            return Some(Span::new(span.file, span.start, span.start + 1));
        }
        self.expect(&TokenKind::Gt, "`>`")
    }

    /// Parses removed `Outcome<T ! A | B>` syntax solely to emit diagnostic `E2015`
    /// instead of cascading token errors, then continues as `~T`.
    fn outcome_type(&mut self, start: Span) -> Option<(TypeExpr, Span)> {
        self.expect(&TokenKind::Lt, "`<`")?;
        let inner = self.type_name("result type")?;
        if self.eat(&TokenKind::Comma) {
            self.type_name("error type")?;
            let end = self.close_angle()?;
            return Some((inner, start.to(end)));
        }
        self.expect(&TokenKind::Bang, "`!`")?;
        let mut names = Vec::new();
        loop {
            let (name, _) = self.ident("enum name")?;
            names.push(name);
            if !self.eat(&TokenKind::Pipe) {
                break;
            }
        }
        let end = self.close_angle()?;
        let _ = names;
        Some((inner, start.to(end)))
    }
}

impl<'a> Parser<'a> {
    /// ```text
    /// condition = expr
    /// ```
    fn condition(&mut self) -> Option<Expr> {
        self.check()
    }

    /// Parses a condition expression.
    fn check(&mut self) -> Option<Expr> {
        self.expression()
    }
}

impl<'a> Parser<'a> {
    /// ```text
    /// step_block = "{" [ "|" ident { "," ident } "|" ] { stmt } [ expr ] "}"
    /// ```
    ///
    /// Parameter bars are omitted when the block takes no parameters (e.g.
    /// `.or_else { 0 }`).
    fn inline_block(&mut self) -> Option<InlineBlock> {
        let open = self.expect(&TokenKind::LBrace, "`{`")?;
        let mut params = Vec::new();
        let mut param_ids = Vec::new();
        if self.at(&TokenKind::PipePipe) {
            let at = self.bump().span;
            self.sink.push(
                Diagnostic::error(
                    codes::E2001,
                    "a step without names is written without bars",
                    at,
                )
                .with_label("these two bars start no parameter list")
                .with_help("drop the bars: `{ ... }`"),
            );
        } else if self.eat(&TokenKind::Pipe) {
            loop {
                params.push(self.ident("block parameter name")?);
                param_ids.push(self.next_id());
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::Pipe, "`|`")?;
        }
        let body = self.block_body(open)?;
        Some(InlineBlock {
            param_ids,
            params,
            body,
        })
    }

    /// ```text
    /// step = "." ( "then" | "when" | "or_else" ) step_block
    /// ```
    fn chain_step(
        &mut self,
        base: Expr,
        op: ChainOp,
        op_span: Span,
    ) -> Option<Expr> {
        if !self.in_substitution && self.no_bare_block {
            self.sink.push(
                Diagnostic::error(
                    codes::E2005,
                    "a step with a block in a header needs round \
                     brackets",
                    op_span,
                )
                .with_label("this step takes a block")
                .with_note(
                    "write the expression in brackets: \
                     `if (p.or_else { 0 }) > 5 { ... }`",
                ),
            );
        }
        let block = self.inline_block()?;
        let span = base.span.to(block.body.span);
        Some(Expr {
            id: self.next_id(),
            kind: ExprKind::ChainCall {
                base: Box::new(base),
                op,
                op_span,
                block: Box::new(block),
            },
            span,
        })
    }

    /// Reports whether `[` has a matching `]` immediately followed by `(`, marking a
    /// search slot `find[v](...)` rather than indexing.
    fn slot_ahead(&self) -> bool {
        let mut depth = 0usize;
        for (i, t) in self.tokens[self.pos..].iter().enumerate() {
            match t.kind {
                TokenKind::LBracket => depth += 1,
                TokenKind::RBracket => {
                    depth -= 1;
                    if depth == 0 {
                        return self
                            .tokens
                            .get(self.pos + i + 1)
                            .is_some_and(|n| {
                                n.kind == TokenKind::LParen
                            });
                    }
                }
                TokenKind::Eof => return false,
                _ => {}
            }
        }
        false
    }

    /// ```text
    /// search      = "." ( "find" | "any" | "count" | "keep" )
    ///               "(" [ expr { "," expr } [ "," ] ] ")"
    ///               | "." action "[" pattern [ "," ident ] "]" "(" expr ")"
    /// ```
    ///
    /// Parses a parenthesized search rule such as `xs.find(2)` or `xs.any(10..)`.
    /// The rule evaluates once before iteration.
    fn search_arg(
        &mut self,
        base: Expr,
        op: SearchOp,
        op_span: Span,
    ) -> Option<Expr> {
        self.expect(&TokenKind::LParen, "`(`")?;
        let outer = self.lift();
        let old_prefix =
            std::mem::replace(&mut self.prefix_range, true);
        let result = self.search_args(base, op, op_span);
        self.prefix_range = old_prefix;
        self.restore(outer);
        result
    }

    fn search_args(
        &mut self,
        base: Expr,
        op: SearchOp,
        op_span: Span,
    ) -> Option<Expr> {
        if self.record_pattern_ahead() {
            self.pattern_deep = false;
            let pattern = self.record_pattern(true);
            let span = pattern
                .as_ref()
                .map_or(self.peek().span, |p| pattern_span(p, op_span));
            self.sink.push(
                Diagnostic::error(
                    codes::E2020,
                    "a pattern is written in square brackets",
                    span,
                )
                .with_label("a round search rule is a value")
                .with_help(
                    "write the pattern in square brackets with a \
                     test: `xs.any[p](p::age >= 18)`",
                ),
            );
            return None;
        }
        let mut args = Vec::new();
        let mut said = false;
        let mut trailing = false;
        loop {
            if self.at(&TokenKind::LBracket)
                && self.next_is(&TokenKind::DotDot)
            {
                self.list_pattern_rejected()?;
                return None;
            }
            args.push(self.argument(&mut said)?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
            if self.at(&TokenKind::RParen) {
                trailing = true;
                break;
            }
        }
        if args.len() == 1 && !trailing {
            let arg = args.pop().expect("checked length");
            let close = self.expect(&TokenKind::RParen, "`)`")?;
            let span = base.span.to(close);
            return Some(Expr {
                id: self.next_id(),
                kind: ExprKind::SearchCall {
                    base: Box::new(base),
                    op,
                    op_span,
                    head: Box::new(SearchHead::Arg(arg)),
                },
                span,
            });
        }
        let close = self.expect(&TokenKind::RParen, "`)`")?;
        let span = base.span.to(close);
        Some(Expr {
            id: self.next_id(),
            kind: ExprKind::MethodCall {
                base: Box::new(base),
                name: op.name().to_string(),
                name_span: op_span,
                args,
            },
            span,
        })
    }

    /// Reports whether a record pattern in a round search starts here:
    /// `Name { .. }` with `..` or a field range or a bare field name.
    fn record_pattern_ahead(&self) -> bool {
        let mut i = self.pos;
        loop {
            match self.tokens.get(i).map(|t| &t.kind) {
                Some(TokenKind::Ident(_)) => i += 1,
                _ => return false,
            }
            match self.tokens.get(i).map(|t| &t.kind) {
                Some(TokenKind::ColonColon) => {
                    i += 1;
                }
                Some(TokenKind::LBrace) => break,
                _ => return false,
            }
        }
        let mut depth = 0i32;
        let mut paren = 0i32;
        let mut field_start = false;
        let mut at = i;
        while let Some(token) = self.tokens.get(at) {
            match &token.kind {
                TokenKind::LBrace => {
                    depth += 1;
                    if depth == 1 {
                        field_start = true;
                    }
                }
                TokenKind::RBrace => {
                    depth -= 1;
                    if depth == 0 {
                        return false;
                    }
                }
                TokenKind::LParen | TokenKind::LBracket => paren += 1,
                TokenKind::RParen | TokenKind::RBracket => paren -= 1,
                TokenKind::DotDot
                    if depth == 1 && paren == 0 && field_start =>
                {
                    return true;
                }
                TokenKind::Comma if depth == 1 && paren == 0 => {
                    field_start = true;
                }
                TokenKind::Ident(name)
                    if depth == 1 && paren == 0 && field_start =>
                {
                    if name == "_" {
                        return true;
                    }
                    if matches!(
                        self.tokens.get(at + 1).map(|t| &t.kind),
                        Some(TokenKind::Comma | TokenKind::RBrace)
                    ) {
                        return true;
                    }
                    field_start = false;
                }
                TokenKind::Eof => return false,
                _ if depth == 1 && paren == 0 => {
                    field_start = false;
                }
                _ => {}
            }
            at += 1;
        }
        false
    }

    /// Parses a search slot such as `xs.find[v](v > 3)`. Slot bindings are scoped to
    /// the condition expression.
    fn search_slot(
        &mut self,
        base: Expr,
        op: SearchOp,
        op_span: Span,
    ) -> Option<Expr> {
        let open = self.expect(&TokenKind::LBracket, "`[`")?;
        let outer = self.lift();
        self.pattern_deep = false;
        let pattern = self.parse_pattern(true, true, true);
        self.restore(outer);
        let pattern = pattern?;
        let value = if self.eat(&TokenKind::Comma) {
            let (name, span) = self.ident("second search name")?;
            Some(ForValue {
                id: self.next_id(),
                name,
                span,
            })
        } else {
            None
        };
        let close_b = self.expect(&TokenKind::RBracket, "`]`")?;
        let pattern_span = match &pattern {
            Pattern::Bind { span, .. } => *span,
            _ => open.to(close_b),
        };
        if pattern.bindings().is_empty()
            && value.as_ref().is_none_or(|v| v.name == "_")
        {
            self.sink.push(
                Diagnostic::error(
                    codes::E2020,
                    "a search slot binds a name".to_string(),
                    pattern_span,
                )
                .with_label("this names nothing")
                .with_help(
                    "name an element or field: `find[v](v > 3)`, or \
                     drop the brackets: `find(2)`",
                ),
            );
        }
        self.expect(&TokenKind::LParen, "`(`")?;
        let outer = self.lift();
        let cond = self.expression()?;
        self.restore(outer);
        let close = self.expect(&TokenKind::RParen, "`)`")?;
        let span = base.span.to(close);
        Some(Expr {
            id: self.next_id(),
            kind: ExprKind::SearchCall {
                base: Box::new(base),
                op,
                op_span,
                head: Box::new(SearchHead::Bind {
                    pattern,
                    pattern_span,
                    value,
                    cond: Box::new(cond),
                }),
            },
            span,
        })
    }

    /// Diagnoses a block following a method name that does not accept one, consuming
    /// the block whole to emit a single error.
    fn block_not_allowed(&mut self, name: &str, at: Span) {
        if self.in_substitution {
            return;
        }
        self.sink.push(
            Diagnostic::error(
                codes::E2005,
                format!("`.{name}` does not take a block"),
                at,
            )
            .with_label("a block follows this name")
            .with_note(
                "a block follows only `then`, `when` and `or_else`; \
                 other methods take arguments in round brackets",
            ),
        );
    }
}

impl<'a> Parser<'a> {
    /// Reports whether a removed keyword (`fail` or `try`) appears in statement or
    /// expression form rather than as an ordinary variable name.
    ///
    /// Triggered when immediately followed by another value token (or `{` for `try`
    /// outside headers), excluding words like `within`.
    fn at_removed(&self, word: &str) -> bool {
        if !self.at_word(word) {
            return false;
        }
        let Some(next) = self.tokens.get(self.pos + 1) else {
            return false;
        };
        match &next.kind {
            TokenKind::Ident(after) => {
                after != "within"
            }
            TokenKind::Int(_)
            | TokenKind::Dec(_)
            | TokenKind::Float(_)
            | TokenKind::Char(_)
            | TokenKind::Str(_)
            | TokenKind::Keyword(Keyword::True)
            | TokenKind::Keyword(Keyword::False) => true,
            TokenKind::LBrace => word == "try" && !self.no_struct_lit,
            _ => false,
        }
    }

    /// Diagnoses removed `fail` statements with a targeted migration error.
    fn fail_stmt(&mut self) -> Option<Stmt> {
        let span = self.bump().span;
        self.removed(
            span,
            "`fail` was removed",
            "a function that may not answer returns `~T`: leave \
             with `.or_return()` or answer with `.when { ... }`",
        );
        let value = self.expression()?;
        self.end_statement();
        Some(Stmt::Discard(value))
    }

    /// Reports that a removed construct was encountered and suggests its replacement.
    fn removed(&mut self, at: Span, what: &str, instead: &str) {
        self.sink.push(
            Diagnostic::error(codes::E2015, what.to_string(), at)
                .with_label("this form is not in the language")
                .with_note(instead.to_string()),
        );
    }

    /// Parses `.or_return()` and emits targeted diagnostics for removed `.or_fail()`,
    /// `.or_value(d)`, and `.or_return(d)`.
    fn unwrap_call(
        &mut self,
        base: Expr,
        name: &str,
        at: Span,
    ) -> Option<Expr> {
        self.expect(&TokenKind::LParen, "`(`")?;
        let value = if self.at(&TokenKind::RParen) {
            None
        } else {
            Some(self.expression()?)
        };
        let close = self.expect(&TokenKind::RParen, "`)`")?;
        let span = base.span.to(close);
        let whole = at.to(close);
        match (name, value) {
            ("or_return", None) => Some(Expr {
                id: self.next_id(),
                kind: ExprKind::Try {
                    base: Box::new(base),
                    fault: None,
                    question: None,
                },
                span,
            }),
            ("or_return", Some(_)) => {
                self.removed(
                    whole,
                    "`.or_return(value)` was removed",
                    "`.or_return()` leaves with the same absence; a \
                     replacement is `.or(value)`",
                );
                Some(base)
            }
            ("or_value", Some(d)) => {
                self.removed(
                    whole,
                    "`.or_value(...)` was removed",
                    "the replacement is written `.or(...)`",
                );
                Some(Expr {
                    id: self.next_id(),
                    kind: ExprKind::MethodCall {
                        base: Box::new(base),
                        name: "or".to_string(),
                        name_span: at,
                        args: vec![d],
                    },
                    span,
                })
            }
            _ => {
                self.removed(
                    whole,
                    "`.or_fail()` was removed",
                    "an absence leaves the function with \
                     `.or_return()`",
                );
                Some(base)
            }
        }
    }

    /// Diagnoses removed `try` expressions (`try { f() }` and `try f()`) while
    /// returning the inner expression so parsing continues cleanly.
    fn try_expr(&mut self) -> Option<Expr> {
        let start = self.bump().span;
        self.removed(
            start,
            "`try` was removed",
            "a call that may not answer returns `~T`: \
             `f().or_return()` or a chain",
        );
        if !self.eat(&TokenKind::LBrace) {
            return self.primary();
        }
        let inner = self.expression()?;
        self.expect(&TokenKind::RBrace, "`}`")?;
        self.members(inner)
    }
}


impl<'a> Parser<'a> {
    /// Reports whether the token at `self.pos` starts a function header (`name(`
    /// or `name<...>(`, without consuming input). Function type parameter lists
    /// never nest `<`, and `no_gt_before` caches any span known to contain no
    /// `>` so recovery stays linear even on unclosed inputs.
    fn looks_like_fn_header(&self, no_gt_before: &mut usize) -> bool {
        if !matches!(self.peek().kind, TokenKind::Ident(_)) {
            return false;
        }
        let mut i = self.pos + 1;
        let Some(tok) = self.tokens.get(i) else {
            return false;
        };
        if tok.kind == TokenKind::LParen {
            return true;
        }
        if tok.kind != TokenKind::Lt || self.pos < *no_gt_before {
            return false;
        }
        i += 1;
        while let Some(t) = self.tokens.get(i) {
            match t.kind {
                TokenKind::Gt => {
                    return self
                        .tokens
                        .get(i + 1)
                        .is_some_and(|n| n.kind == TokenKind::LParen);
                }
                TokenKind::Lt => return false,
                TokenKind::LBrace
                | TokenKind::RBrace
                | TokenKind::Semi
                | TokenKind::Eof => {
                    *no_gt_before = i;
                    return false;
                }
                _ => {}
            }
            i += 1;
        }
        *no_gt_before = i;
        false
    }

    /// Reports whether the current token begins a new top-level declaration
    /// outside an unclosed `cell <...>` parameter list.
    fn at_top_declaration_start(&self, no_gt_before: &mut usize) -> bool {
        let next_ident = matches!(
            self.tokens.get(self.pos + 1).map(|t| &t.kind),
            Some(TokenKind::Ident(_))
        );
        let next_vis_target = matches!(
            self.tokens.get(self.pos + 1).map(|t| &t.kind),
            Some(
                TokenKind::LBrace
                    | TokenKind::Ident(_)
                    | TokenKind::Keyword(
                        Keyword::Enum
                            | Keyword::Use
                            | Keyword::Test
                            | Keyword::Scenario
                    )
            )
        );
        ((self.at_word("struct")
            || self.at_word("entity")
            || self.at_word("cell")
            || self.at_word("const"))
            && next_ident)
            || ((self.at_word("public") || self.at_word("private"))
                && next_vis_target)
            || matches!(
                self.peek().kind,
                TokenKind::Keyword(
                    Keyword::Enum
                        | Keyword::Use
                        | Keyword::Test
                        | Keyword::Scenario
                )
            )
            || self.looks_like_fn_header(no_gt_before)
    }

    /// ```text
    /// type_decl = ( ( "struct" | "entity" ) ident
    ///             [ "<" ident { "," ident } ">" ] | "cell" ident )
    ///             "{" { [ visibility ] member
    ///             | visibility "{" { member } "}" } "}"
    /// member    = field | constructor | method
    /// ```
    ///
    /// `struct`, `entity`, and `cell` are contextual keywords recognized only at the
    /// start of a type declaration.
    fn type_decl(
        &mut self,
        vis: Vis,
        recovered: &mut bool,
    ) -> Option<TypeDecl> {
        let kind = if self.at_word("struct") {
            TypeKind::Struct
        } else if self.at_word("cell") {
            TypeKind::Cell
        } else {
            TypeKind::Entity
        };
        self.pos += 1;
        let (name, name_span) = self.decl_ident("type name", None)?;
        let mut generics = Vec::new();
        if kind == TypeKind::Cell && self.at(&TokenKind::Lt) {
            self.sink.push(
                Diagnostic::error(
                    codes::E2001,
                    "a cell takes no type parameters",
                    self.peek().span,
                )
                .with_note(
                    "write the concrete types in the fields and handlers",
                ),
            );
            let mut depth = 0usize;
            let mut no_gt_before = 0usize;
            while !self.at(&TokenKind::LBrace)
                && !self.at(&TokenKind::RBrace)
                && !self.at(&TokenKind::Semi)
                && !self.at(&TokenKind::Eof)
                && !self.at_top_declaration_start(&mut no_gt_before)
            {
                match self.peek().kind {
                    TokenKind::Lt => {
                        depth += 1;
                        self.bump();
                    }
                    TokenKind::Gt => {
                        self.bump();
                        depth = depth.saturating_sub(1);
                        if depth == 0 {
                            break;
                        }
                    }
                    TokenKind::Shr => {
                        self.bump();
                        depth = depth.saturating_sub(2);
                        if depth == 0 {
                            break;
                        }
                    }
                    _ => {
                        self.bump();
                    }
                }
            }
            if !self.at(&TokenKind::LBrace) {
                self.eat(&TokenKind::Semi);
                *recovered = true;
                return None;
            }
        } else if self.eat(&TokenKind::Lt) {
            loop {
                let (param, param_span) =
                    self.decl_ident("type parameter name", None)?;
                if self.eat(&TokenKind::Colon) {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E2001,
                            "a type declaration takes no capability \
                             bounds",
                            param_span,
                        )
                        .with_note(
                            "bounds belong to a free function's \
                             `<T: ...>`",
                        ),
                    );
                    self.skip_capability_bounds();
                }
                generics.push((param, param_span));
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.close_angle()?;
        }
        self.enclosing = Some((
            name.clone(),
            generics.iter().map(|(g, _)| g.clone()).collect(),
        ));
        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut fields = Vec::new();
        let mut make: Option<Make> = None;
        let mut methods = Vec::new();
        let mut section = None;
        while !self.at(&TokenKind::Eof) {
            if self.at(&TokenKind::RBrace) {
                if section.take().is_some() {
                    self.bump();
                    continue;
                }
                break;
            }
            let Some(vis) = self.visibility(&mut section, true) else {
                continue;
            };
            if self.at_word("make") && self.next_is(&TokenKind::LParen)
            {
                let m = self.make_decl(vis)?;
                if let Some(first) = &make {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E2017,
                            "constructor is already taken",
                            m.span,
                        )
                        .with_label("this is the second constructor")
                        .with_place(
                            first.span,
                            "the first constructor is here",
                        ),
                    );
                } else {
                    make = Some(m);
                }
                continue;
            }
            if self.member_is_method() {
                methods.push(self.method(vis)?);
                continue;
            }
            let mut vis = vis;
            if kind == TypeKind::Cell {
                self.forbid_visibility(vis, self.peek().span);
                vis = Vis::Unspecified;
            }
            fields.push(self.field(vis)?);
        }
        self.expect(&TokenKind::RBrace, "`}`")?;
        Some(TypeDecl {
            vis,
            kind,
            name,
            name_span,
            generics,
            fields,
            make,
            methods,
        })
    }

}

impl<'a> Parser<'a> {
    /// Reports whether the next token after the current one matches `kind`.
    fn next_is(&self, kind: &TokenKind) -> bool {
        self.tokens.get(self.pos + 1).map(|t| &t.kind) == Some(kind)
    }

    /// ```text
    /// constructor = "make" "(" [ params ] ")" [ "as" type ] [ contract ] fn_body
    /// ```
    ///
    /// Constructors are unnamed and invoked by the type name. A missing `as` clause
    /// is accepted by the parser and validated during type checking.
    fn make_decl(&mut self, vis: Vis) -> Option<Make> {
        let start = self.peek().span;
        self.pos += 1;
        self.expect(&TokenKind::LParen, "`(`")?;
        let params = self.params()?;
        self.expect(&TokenKind::RParen, "`)`")?;
        let (result_name, result) = self.result()?;
        let effects = self.signed_effects(&result_name, "a constructor")?;
        let body = self.body(result.is_some())?;
        Some(Make {
            vis,
            params,
            result,
            effects,
            body,
            span: start,
        })
    }

    /// Whether the current member starts a method header.
    fn member_is_method(&self) -> bool {
        let mut at = self.pos;
        loop {
            match self.tokens.get(at).map(|t| &t.kind) {
                Some(TokenKind::Keyword(Keyword::Atomic | Keyword::Mut)) => {
                    at += 1;
                }
                Some(TokenKind::Ident(word))
                    if (word == "public" || word == "private")
                        && self.tokens.get(at + 1).map(|t| &t.kind)
                            != Some(&TokenKind::LParen) =>
                {
                    at += 1;
                }
                _ => break,
            }
        }
        match self.tokens.get(at).map(|t| &t.kind) {
            Some(TokenKind::Ident(word)) if word == "state" => matches!(
                self.tokens.get(at + 1).map(|t| &t.kind),
                Some(TokenKind::Dot | TokenKind::LParen)
            ),
            Some(TokenKind::Ident(_)) => matches!(
                self.tokens.get(at + 1).map(|t| &t.kind),
                Some(TokenKind::LParen)
            ),
            _ => false,
        }
    }

    /// ```text
    /// method = [ "public" | "private" ] [ "atomic" ] [ "mut" ]
    ///          "state" "." Name "(" [ params ] ")" [ "as" type ]
    ///          [ contract ] fn_body
    /// ```
    ///
    /// The old header without `state`, and with `mut` after the result,
    /// is diagnosed and recovered.
    fn method(&mut self, vis: Vis) -> Option<Method> {
        let start = self.peek().span;
        let mut outer = vis;
        let mut atomic = false;
        let mut writes = false;
        let mut wrong_order = false;
        let mut order: Vec<u8> = Vec::new();
        loop {
            if self.at(&TokenKind::Keyword(Keyword::Atomic)) {
                if order.contains(&3) {
                    wrong_order = true;
                }
                atomic = true;
                order.push(2);
                self.bump();
                continue;
            }
            if self.at(&TokenKind::Keyword(Keyword::Mut)) {
                if order.contains(&3) {
                    wrong_order = true;
                }
                writes = true;
                order.push(3);
                self.bump();
                continue;
            }
            if (self.at_word("public") || self.at_word("private"))
                && !self.next_is(&TokenKind::LParen)
            {
                let word = if self.at_word("public") {
                    Vis::Public
                } else {
                    Vis::Private
                };
                if outer != Vis::Unspecified {
                    wrong_order = true;
                } else {
                    if !order.is_empty() {
                        wrong_order = true;
                    }
                    outer = word;
                }
                order.push(1);
                self.bump();
                continue;
            }
            break;
        }
        let states_method = matches!(
            &self.peek().kind,
            TokenKind::Ident(word) if word == "state"
        ) && self.next_is(&TokenKind::Dot);
        if states_method {
            self.bump();
            self.bump();
            let (name, name_span) =
                self.decl_ident("method name", None)?;
            self.expect(&TokenKind::LParen, "`(`")?;
            let params = self.params()?;
            self.expect(&TokenKind::RParen, "`)`")?;
            let (result_name, result) = self.result()?;
            let effects = self.signed_effects(&result_name, "a method")?;
            let body = self.body(result.is_some())?;
            let header = method_header(
                outer,
                atomic,
                writes,
                &name,
                &params,
                result.as_ref(),
                effects.as_ref(),
            );
            if wrong_order {
                self.sink.push(
                    Diagnostic::error(
                        codes::E2001,
                        "method modifiers are out of order",
                        start,
                    )
                    .with_label(
                        "write them in the order: visibility, \
                         `atomic`, `mut`, `state`",
                    )
                    .with_help(format!("write `{header}`")),
                );
            }
            return Some(Method {
                vis: outer,
                name,
                name_span,
                params,
                result,
                writes,
                atomic,
                effects,
                body,
            });
        }
        let (name, name_span) = self.decl_ident("method name", None)?;
        self.expect(&TokenKind::LParen, "`(`")?;
        let params = self.params()?;
        self.expect(&TokenKind::RParen, "`)`")?;
        let (result_name, result) = self.result()?;
        let trailing_mut = self.eat(&TokenKind::Keyword(Keyword::Mut));
        let writes = writes || trailing_mut;
        let effects = self.signed_effects(&result_name, "a method")?;
        let header_end = self
            .tokens
            .get(self.pos.saturating_sub(1))
            .map_or(name_span, |t| t.span);
        let body = self.body(result.is_some())?;
        let header = method_header(
            outer,
            atomic,
            writes,
            &name,
            &params,
            result.as_ref(),
            effects.as_ref(),
        );
        self.sink.push(
            Diagnostic::error(
                codes::E2015,
                "a method header is written with `state`",
                start.to(header_end),
            )
            .with_label("this form is not in the language")
            .with_note(format!("write `{header}`")),
        );
        Some(Method {
            vis: outer,
            name,
            name_span,
            params,
            result,
            writes,
            atomic,
            effects,
            body,
        })
    }

}

impl<'a> Parser<'a> {
    /// ```text
    /// field = ident "as" [ "mut" ] type [ "=" expr ] ";"
    /// ```
    fn field(&mut self, vis: Vis) -> Option<Field> {
        let (name, name_span) = self.decl_ident("field name", None)?;
        self.expect(&TokenKind::Keyword(Keyword::As), "`as`")?;
        let is_mut = self.eat(&TokenKind::Keyword(Keyword::Mut));
        let ty = self.type_name("type name")?;
        let default = if self.eat(&TokenKind::Eq) {
            Some(self.expression()?)
        } else {
            None
        };
        self.end_statement();
        Some(Field {
            vis,
            name,
            name_span,
            is_mut,
            ty,
            default,
        })
    }
}

impl<'a> Parser<'a> {
    /// ```text
    /// method_call = "." ident [ "~" ] "(" [ args ] ")"
    /// ```
    ///
    /// Arguments are positional, matching free function calls.
    fn method_call(
        &mut self,
        base: Expr,
        name: String,
        at: Span,
    ) -> Option<Expr> {
        self.expect(&TokenKind::LParen, "`(`")?;
        let mut args = Vec::new();
        let mut said = false;
        if !self.at(&TokenKind::RParen) {
            loop {
                args.push(self.argument(&mut said)?);
                if !self.eat(&TokenKind::Comma)
                    || self.at(&TokenKind::RParen)
                {
                    break;
                }
            }
        }
        let close = self.expect(&TokenKind::RParen, "`)`")?;
        let span = base.span.to(close);
        Some(Expr {
            id: self.next_id(),
            kind: ExprKind::MethodCall {
                base: Box::new(base),
                name,
                name_span: at,
                args,
            },
            span,
        })
    }
}
impl<'a> Parser<'a> {
    /// ```text
    /// postfix = { index | "?" [ fault_expr ] | step | search
    ///           | "." "or_return" "(" ")" | method_call
    ///           | "(" [ args ] ")" | "::" ident }
    /// ```
    ///
    /// Parses chained postfix operations, which bind tighter than all binary
    /// operators (so `DbError::Timeout + 1` groups the variant first).
    fn members(&mut self, mut base: Expr) -> Option<Expr> {
        let mut bottom = self.peak.max(self.depth);
        loop {
            bottom = bottom.max(self.peak);
            self.peak = bottom;
            let link = self.at(&TokenKind::LBracket)
                || self.at(&TokenKind::LParen)
                || self.at(&TokenKind::Dot)
                || self.at(&TokenKind::Question)
                || (self.at(&TokenKind::ColonColon)
                    && !self.type_args_ahead());
            if !link {
                break;
            }
            if bottom >= MAX_NESTING {
                self.too_deep();
                return None;
            }
            bottom += 1;
            if self.at(&TokenKind::ColonColon)
                && !self.type_args_ahead()
            {
                self.bump();
                let (name, name_span) = self.ident("field name")?;
                let span = base.span.to(name_span);
                base = Expr {
                    id: self.next_id(),
                    kind: ExprKind::Member {
                        base: Box::new(base),
                        name,
                        name_span,
                        path: false,
                    },
                    span,
                };
                continue;
            }
            if self.at(&TokenKind::LParen) {
                let (args, close) = self.call_args()?;
                base = Expr {
                    id: self.next_id(),
                    span: base.span.to(close),
                    kind: ExprKind::CallValue {
                        callee: Box::new(base),
                        args,
                    },
                };
                continue;
            }
            if self.at(&TokenKind::LBracket) {
                base = self.index_at(base)?;
                continue;
            }
            if self.at(&TokenKind::Question) {
                let question = self.bump().span;
                let fault = if self.at(&TokenKind::Tilde)
                    && !self.next_is(&TokenKind::Semi)
                {
                    let replacement = self.fault_expr()?;
                    Some(Box::new(replacement))
                } else {
                    None
                };
                let replaced = fault.is_some();
                let end = fault
                    .as_ref()
                    .map_or(question, |fault| fault.span);
                base = Expr {
                    id: self.next_id(),
                    span: base.span.to(end),
                    kind: ExprKind::Try {
                        base: Box::new(base),
                        fault,
                        question: Some(question),
                    },
                };
                if replaced {
                    if self.at(&TokenKind::LBracket)
                        || self.at(&TokenKind::LParen)
                        || self.at(&TokenKind::Dot)
                        || self.at(&TokenKind::Question)
                        || self.at(&TokenKind::ColonColon)
                    {
                        let at = self.peek().span;
                        self.sink.push(
                            Diagnostic::error(
                                codes::E2001,
                                "a link after a fault replacement needs brackets",
                                at,
                            )
                            .with_label("this link comes after `? ~...`")
                            .with_help(
                                "write brackets around the whole question: \
                                 `(e? ~E).m()`",
                            ),
                        );
                        return None;
                    }
                    break;
                }
                continue;
            }
            let dot = self.peek().span;
            if !self.eat(&TokenKind::Dot) {
                break;
            }
            let (name, name_span) =
                self.ident("name after the dot")?;
            let unwraps = matches!(
                name.as_str(),
                "or_fail" | "or_value" | "or_return"
            );
            if unwraps {
                base = self.unwrap_call(base, &name, name_span)?;
                continue;
            }
            if let Some(op) = ChainOp::from_name(&name)
                && self.at(&TokenKind::LBrace)
            {
                base = self.chain_step(base, op, dot.to(name_span))?;
                continue;
            }
            if let Some(op) = SearchOp::from_name(&name)
                && !matches!(
                    &base.kind,
                    ExprKind::MethodCall { name, args, .. }
                        if name == "post" && args.is_empty()
                )
            {
                if self.at(&TokenKind::LBrace) {
                    if matches!(
                        op,
                        SearchOp::Find | SearchOp::Any | SearchOp::Count
                    ) {
                        if !self.in_substitution {
                            self.sink.push(
                                Diagnostic::error(
                                    codes::E2005,
                                    format!(
                                        "`.{}` no longer takes a block",
                                        op.name()
                                    ),
                                    name_span,
                                )
                                .with_label("a block follows this name")
                                .with_help(
                                    "write the condition in brackets: \
                                     `find[x](x > 3)`, the rule in brackets: \
                                     `find(2)`, `any(10..)`",
                                ),
                            );
                        }
                    } else {
                        self.block_not_allowed(&name, name_span);
                    }
                    self.inline_block()?;
                    continue;
                }
                if self.at(&TokenKind::LBracket) && self.slot_ahead() {
                    base = self.search_slot(
                        base,
                        op,
                        dot.to(name_span),
                    )?;
                    continue;
                }
                let boxed = matches!(
                    op,
                    SearchOp::Map
                        | SearchOp::Sum
                        | SearchOp::Sort
                        | SearchOp::SortDescending
                );
                if !boxed
                    && self.at(&TokenKind::LParen)
                    && self.tokens.get(self.pos + 1).is_some_and(|t| {
                        t.kind != TokenKind::RParen
                    })
                {
                    base = self.search_arg(
                        base,
                        op,
                        dot.to(name_span),
                    )?;
                    continue;
                }
            }
            if self.at(&TokenKind::LBrace)
                && self.next_is(&TokenKind::Pipe)
            {
                self.block_not_allowed(&name, name_span);
                self.inline_block()?;
                continue;
            }
            if self.at(&TokenKind::LBrace) && !self.no_struct_lit {
                self.removed(
                    name_span,
                    "`Type.Variant { ... }` was removed",
                    "a variant is built with `::`: `Type::Variant { \
                     ... }`",
                );
                base = self.variant_lit(
                    base,
                    name,
                    name_span,
                    Vec::new(),
                )?;
                continue;
            }
            let (name, name_span) = if self.at(&TokenKind::Tilde)
                && self.next_is(&TokenKind::LParen)
                && self.peek().span.start == name_span.end
            {
                let tilde = self.bump().span;
                (format!("{name}~"), name_span.to(tilde))
            } else {
                (name, name_span)
            };
            if self.at(&TokenKind::LParen) {
                let asks = name == "ask";
                base = self.method_call(base, name, name_span)?;
                if asks {
                    base = self.ask_link(base)?;
                }
                continue;
            }
            let action = (self.at(&TokenKind::ColonColon)
                && self.type_args_ahead())
                || (self.at(&TokenKind::LBracket) && self.slot_ahead())
                || (self.at(&TokenKind::LBrace)
                    && ChainOp::from_name(&name).is_some());
            if !action {
                self.sink.push(
                    Diagnostic::error(
                        codes::E2015,
                        "a field is read with `::`, not `.`".to_string(),
                        dot.to(name_span),
                    )
                    .with_label("this form is not in the language")
                    .with_help(format!("write `::{name}`")),
                );
            }
            let span = base.span.to(name_span);
            base = Expr {
                id: self.next_id(),
                kind: ExprKind::Member {
                    base: Box::new(base),
                    name,
                    name_span,
                    path: false,
                },
                span,
            };
        }
        Some(base)
    }

}

impl<'a> Parser<'a> {
    /// ```text
    /// enum_decl = "enum" ident "{" variant { "," variant } [ "," ] "}"
    /// ```
    fn enum_decl(&mut self, vis: Vis) -> Option<EnumDecl> {
        self.expect(&TokenKind::Keyword(Keyword::Enum), "`enum`")?;
        let (name, name_span) = self.decl_ident("enum name", None)?;
        self.expect(&TokenKind::LBrace, "`{`")?;
        if self.at(&TokenKind::RBrace) {
            self.unexpected("variant");
        }
        let mut variants = Vec::new();
        while !self.at(&TokenKind::RBrace) && !self.at(&TokenKind::Eof)
        {
            if let Some(vis) = self.visibility_word() {
                if self.next_is(&TokenKind::LBrace) {
                    let at = self.bump().span;
                    self.forbid_visibility(vis, at);
                    self.skip_braces();
                    self.eat(&TokenKind::Comma);
                    continue;
                }
                if matches!(
                    self.tokens.get(self.pos + 1).map(|t| &t.kind),
                    Some(TokenKind::Ident(_))
                ) {
                    let at = self.bump().span;
                    self.forbid_visibility(vis, at);
                }
            }
            variants.push(self.variant()?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(&TokenKind::RBrace, "`}`")?;
        Some(EnumDecl {
            vis,
            name,
            name_span,
            variants,
        })
    }

}

impl<'a> Parser<'a> {
    /// ```text
    /// record_pattern  = name_path "{"
    ///                   [ field_pattern { "," field_pattern } [ "," ] ] "}"
    /// field_pattern   = ".." | ident [ "=" pattern ]
    /// variant_pattern = name_path "::" ident "("
    ///                   [ pattern { "," pattern } [ "," ] ] ")"
    /// ```
    ///
    /// Matched only when the full form succeeds; otherwise falls back to an ordinary
    /// value pattern. Parenthesized names must match the variant's declared fields.
    fn variant_pattern(&mut self) -> Option<Pattern> {
        self.variant_pattern_mode(true)
    }

    fn variant_pattern_mode(&mut self, bind: bool) -> Option<Pattern> {
        let start = self.pos;
        let Some((mut head, head_span)) = self.try_ident() else {
            return None;
        };
        let dot = self.eat(&TokenKind::Dot);
        if !dot && !self.eat(&TokenKind::ColonColon) {
            self.pos = start;
            return None;
        }
        let Some((mut variant, mut variant_span)) = self.try_ident()
        else {
            self.pos = start;
            return None;
        };
        while !dot && self.eat(&TokenKind::ColonColon) {
            head.push_str("::");
            head.push_str(&variant);
            let Some(next) = self.try_ident() else {
                self.pos = start;
                return None;
            };
            (variant, variant_span) = next;
        }
        if !self.at(&TokenKind::LParen) {
            self.pos = start;
            return None;
        }
        self.bump();
        let outer = self.lift();
        let mut args = Vec::new();
        while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof)
        {
            match self.parse_pattern(bind, false, bind) {
                Some(p) => args.push(p),
                None => {
                    self.restore(outer);
                    self.pos = start;
                    return None;
                }
            }
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.restore(outer);
        if !self.eat(&TokenKind::RParen) {
            self.pos = start;
            return None;
        }
        if dot {
            let method_like = head
                .chars()
                .next()
                .is_some_and(char::is_lowercase)
                || variant
                    .chars()
                    .next()
                    .is_some_and(char::is_lowercase);
            if method_like {
                self.sink.push(
                    Diagnostic::error(
                        codes::E2015,
                        "patterns hold no calls",
                        head_span.to(variant_span),
                    )
                    .with_label("this is a call in a pattern")
                    .with_help(
                        "bind the value before `match` and call \
                         a method in the arm",
                    ),
                );
            } else {
                self.removed(
                    variant_span,
                    "`Type.Variant(...)` in a pattern was removed",
                    "a variant is named with `::`: \
                     `Type::Variant(...)`",
                );
            }
        }
        Some(Pattern::VariantWith {
            id: self.next_id(),
            base: Expr {
                id: self.next_id(),
                kind: ExprKind::Name(head),
                span: head_span,
            },
            variant,
            variant_span,
            args,
        })
    }

    fn record_follows(&self) -> bool {
        let mut end = self.pos;
        while matches!(
            self.tokens.get(end).map(|t| &t.kind),
            Some(TokenKind::Ident(_))
        ) {
            match self.tokens.get(end + 1).map(|t| &t.kind) {
                Some(TokenKind::LBrace) => return true,
                Some(TokenKind::ColonColon) => end += 2,
                _ => break,
            }
        }
        false
    }

    fn record_pattern(&mut self, bind: bool) -> Option<Pattern> {
        let (name, name_span) = self.name_path("type name")?;
        self.expect(&TokenKind::LBrace, "`{`")?;
        let outer = self.lift();
        let mut fields = Vec::new();
        let mut rest = false;
        while !self.at(&TokenKind::RBrace) && !self.at(&TokenKind::Eof)
        {
            if self.eat(&TokenKind::DotDot) {
                rest = true;
                self.eat(&TokenKind::Comma);
                break;
            }
            let Some((fname, fspan)) = self.try_ident() else {
                self.restore(outer);
                self.ident("field name")?;
                return None;
            };
            let pattern = if self.eat(&TokenKind::Eq) {
                let Some(p) = self.parse_pattern(bind, false, false)
                else {
                    self.restore(outer);
                    return None;
                };
                p
            } else if fname == "_" {
                Pattern::Wildcard
            } else {
                if !bind {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E2020,
                            "a search without `[...]` cannot bind \
                             names",
                            fspan,
                        )
                        .with_label("field name without `=`")
                        .with_help(
                            "compare with `field = val` or bind in \
                             brackets: `find[Type { field, ..
                             }](...)`",
                        ),
                    );
                }
                Pattern::Bind {
                    id: self.next_id(),
                    name: fname.clone(),
                    span: fspan,
                }
            };
            fields.push(FieldPattern {
                id: self.next_id(),
                name: fname,
                name_span: fspan,
                pattern,
            });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.restore(outer);
        let close = self.expect(&TokenKind::RBrace, "`}`")?;
        Some(Pattern::Record {
            id: self.next_id(),
            name,
            name_span,
            fields,
            rest,
            span: name_span.to(close),
        })
    }

    fn parse_pattern(
        &mut self,
        bind: bool,
        top_bind: bool,
        bind_bare: bool,
    ) -> Option<Pattern> {
        let entry = self.depth;
        if self.deeper().is_none() {
            self.pattern_deep = true;
            return None;
        }
        let got = self.parse_pattern_inner(bind, top_bind, bind_bare);
        self.depth = entry;
        got
    }

    fn parse_pattern_inner(
        &mut self,
        bind: bool,
        top_bind: bool,
        bind_bare: bool,
    ) -> Option<Pattern> {
        if self.at(&TokenKind::LBracket) {
            self.list_pattern_rejected()?;
            return None;
        }
        if self.at_wildcard() {
            self.pos += 1;
            return Some(Pattern::Wildcard);
        }
        if self.record_follows()
        {
            return self.record_pattern(bind);
        }
        let variant_pat = if bind {
            self.variant_pattern()
        } else {
            self.variant_pattern_mode(false)
        };
        if self.pattern_deep {
            return None;
        }
        if let Some(p) = variant_pat {
            return Some(p);
        }
        if (top_bind || bind_bare)
            && matches!(self.peek().kind, TokenKind::Ident(_))
            && !self
                .peek_ident_text()
                .is_some_and(|name| {
                    name == "_"
                        || name
                            .chars()
                            .next()
                            .is_some_and(char::is_uppercase)
                })
            && self.tokens.get(self.pos + 1).is_some_and(|t| {
                matches!(
                    t.kind,
                    TokenKind::RBracket
                        | TokenKind::Comma
                        | TokenKind::RParen
                )
            })
        {
            let (name, span) = self.ident("name")?;
            return Some(Pattern::Bind {
                id: self.next_id(),
                name,
                span,
            });
        }
        let expr = self.expression()?;
        if matches!(&expr.kind, ExprKind::Name(name) if name == "_") {
            return Some(Pattern::Wildcard);
        }
        if let ExprKind::Range { start: Some(start), end } = &expr.kind
        {
            Some(Pattern::Range {
                id: self.next_id(),
                start: start.clone(),
                end: end.clone(),
                span: expr.span,
            })
        } else {
            Some(Pattern::Literal(expr))
        }
    }

    fn list_pattern_rejected(&mut self) -> Option<()> {
        let open = self.expect(&TokenKind::LBracket, "`[`")?;
        let mut depth = 1usize;
        let mut end = open;
        while depth > 0 && !self.at(&TokenKind::Eof) {
            let t = self.bump();
            end = t.span;
            match t.kind {
                TokenKind::LBracket => depth += 1,
                TokenKind::RBracket => depth -= 1,
                _ => {}
            }
        }
        self.sink.push(
            Diagnostic::error(
                codes::E2021,
                "list pattern is not supported".to_string(),
                open.to(end),
            )
            .with_help(
                "check nested lists explicitly: \
                 `rows.find[r](r.any(10..))`",
            ),
        );
        Some(())
    }
}

fn pattern_span(pattern: &Pattern, fallback: Span) -> Span {
    match pattern {
        Pattern::Literal(e) => e.span,
        Pattern::Range { span, .. }
        | Pattern::Bind { span, .. }
        | Pattern::Record { span, .. }
        | Pattern::Absent(span)
        | Pattern::Unit(span)
        | Pattern::Fault { span, .. } => *span,
        Pattern::VariantWith {
            base, variant_span, ..
        } => base.span.to(*variant_span),
        Pattern::Typed {
            name_span, ty, ..
        } => name_span.to(ty.span),
        Pattern::Wildcard => fallback,
    }
}

impl<'a> Parser<'a> {
    /// Consumes and returns an identifier if present without advancing otherwise.
    fn try_ident(&mut self) -> Option<(String, Span)> {
        let TokenKind::Ident(name) = &self.peek().kind else {
            return None;
        };
        let name = name.clone();
        let span = self.peek().span;
        self.pos += 1;
        Some((name, span))
    }

    fn peek_ident_text(&self) -> Option<&str> {
        match &self.peek().kind {
            TokenKind::Ident(name) => Some(name.as_str()),
            _ => None,
        }
    }
}
impl<'a> Parser<'a> {
    /// Parses variant payload fields `{ field = value, ... }`, matching struct
    /// literal syntax while keeping `(...)` reserved for calls.
    fn variant_lit(
        &mut self,
        base: Expr,
        variant: String,
        at: Span,
        generic_args: Vec<TypeExpr>,
    ) -> Option<Expr> {
        self.expect(&TokenKind::LBrace, "`{`")?;
        let outer = self.lift();
        let mut fields = Vec::new();
        while !self.at(&TokenKind::RBrace) && !self.at(&TokenKind::Eof)
        {
            let (field, field_span) = self.ident("field name")?;
            let value = self.field_value(field_span)?;
            fields.push((field, field_span, value));
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.restore(outer);
        let close = self.expect(&TokenKind::RBrace, "`}`")?;
        let span = base.span.to(close);
        Some(Expr {
            id: self.next_id(),
            kind: ExprKind::VariantLit {
                base: Box::new(base),
                variant,
                variant_span: at,
                generic_args,
                fields,
            },
            span,
        })
    }
}

impl<'a> Parser<'a> {
    /// ```text
    /// variant = ident [ "(" variant_field { "," variant_field } ")" ]
    /// ```
    ///
    /// Variant payloads reuse field syntax inside parentheses rather than braces.
    fn variant(&mut self) -> Option<Variant> {
        let (name, name_span) =
            self.decl_ident("variant name", None)?;
        let mut fields = Vec::new();
        if self.eat(&TokenKind::LParen) {
            if self.at(&TokenKind::RParen) {
                self.unexpected("variant field");
            }
            while !self.at(&TokenKind::RParen)
                && !self.at(&TokenKind::Eof)
            {
                fields.push(self.variant_field()?);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RParen, "`)`")?;
        }
        Some(Variant {
            name,
            name_span,
            fields,
        })
    }

    /// ```text
    /// variant_field = ident "as" type
    /// ```
    ///
    /// Variant fields are immutable and have no defaults.
    fn variant_field(&mut self) -> Option<Field> {
        if let Some(vis) = self.visibility_word() {
            if matches!(
                self.tokens.get(self.pos + 1).map(|t| &t.kind),
                Some(TokenKind::Ident(_))
            ) {
                let at = self.bump().span;
                self.forbid_visibility(vis, at);
            }
        }
        let (name, name_span) = self.decl_ident("field name", None)?;
        self.expect(&TokenKind::Keyword(Keyword::As), "`as`")?;
        let ty = self.type_name("type name")?;
        Some(Field {
            name,
            name_span,
            vis: Vis::Unspecified,
            is_mut: false,
            ty,
            default: None,
        })
    }

    /// ```text
    /// variant_path = name_path "::" ident [ "{" fields "}" ]
    /// ```
    ///
    /// Parses enum variants written with `::` (unit `Color::Red` or payload
    /// `Shape::Circle { r = 3 }`), tagging the node with `path` for type checking.
    fn variant_path(
        &mut self,
        mut path: Vec<String>,
        head_span: Span,
        name_span: Span,
        generic_args: Vec<TypeExpr>,
        raw: bool,
    ) -> Option<Expr> {
        let name = path.pop().unwrap();
        let base = Expr {
            id: self.next_id(),
            kind: ExprKind::Name(path.join("::")),
            span: head_span,
        };
        if self.at(&TokenKind::LBrace) && !self.no_struct_lit {
            let lit =
                self.variant_lit(base, name, name_span, generic_args)?;
            return if raw { Some(lit) } else { self.members(lit) };
        }
        if self.at(&TokenKind::LBrace)
            && self.no_struct_lit
            && self.double_braced_here()
        {
            let open = self.peek().span;
            self.header_literal_error(open);
            let lit =
                self.variant_lit(base, name, name_span, generic_args)?;
            return Some(lit);
        }
        let member = Expr {
            id: self.next_id(),
            kind: ExprKind::Member {
                base: Box::new(base),
                name,
                name_span,
                path: true,
            },
            span: head_span.to(name_span),
        };
        if raw {
            Some(member)
        } else {
            self.members(member)
        }
    }
}
impl<'a> Parser<'a> {
    /// ```text
    /// list = "[" [ expr { "," expr } [ "," ] ] "]"
    /// ```
    ///
    /// Trailing commas are allowed so appending entries stays a single-line edit.
    fn list_lit(&mut self) -> Option<Expr> {
        let start = self.peek().span;
        self.expect(&TokenKind::LBracket, "`[`")?;
        let outer = self.lift();
        let mut items = Vec::new();
        while !self.at(&TokenKind::RBracket)
            && !self.at(&TokenKind::Eof)
        {
            if self.at(&TokenKind::DotDot) {
                let at = self.bump().span;
                self.sink.push(
                    Diagnostic::error(
                        codes::E2021,
                        "list pattern is not supported".to_string(),
                        at,
                    )
                    .with_help(
                        "check nested lists explicitly: \
                         `rows.find[r](r.any(10..))`",
                    ),
                );
                if !self.eat(&TokenKind::Comma) {
                    continue;
                }
                continue;
            }
            items.push(self.expression()?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.restore(outer);
        let close = self.expect(&TokenKind::RBracket, "`]`")?;
        Some(Expr {
            id: self.next_id(),
            kind: ExprKind::ListLit(items),
            span: start.to(close),
        })
    }
}

impl<'a> Parser<'a> {
    /// ```text
    /// index = "[" expr "]"
    /// ```
    fn index_at(&mut self, base: Expr) -> Option<Expr> {
        self.expect(&TokenKind::LBracket, "`[`")?;
        let outer = self.lift();
        let at = self.expression()?;
        self.restore(outer);
        let close = self.expect(&TokenKind::RBracket, "`]`")?;
        let span = base.span.to(close);
        Some(Expr {
            id: self.next_id(),
            kind: ExprKind::Index {
                base: Box::new(base),
                at: Box::new(at),
            },
            span,
        })
    }
}

impl<'a> Parser<'a> {
    /// ```text
    /// contract      = [ "(" [ contract_item { "," contract_item } ] ")" ]
    /// contract_item = ident
    /// ```
    ///
    /// Contract names (such as `pure` and `stateless`) are contextual keywords
    /// recognized only inside this signature clause. The removed `(requires(...))`
    /// and `(ensures)` forms are still consumed here so their conditions survive
    /// and one targeted `E2015` replaces the old spelling.
    fn effects(&mut self) -> Option<Written> {
        let mut out = Vec::new();
        let mut requires = Vec::new();
        let mut marked = false;
        let open = self.eat(&TokenKind::LParen);
        if !open || self.eat(&TokenKind::RParen) {
            return Some(Written {
                words: open.then(Vec::new),
                requires,
                marked,
            });
        }
        loop {
            let word = self.at_word("requires")
                && self.next_is(&TokenKind::LParen);
            if word {
                let start = self.peek().span;
                self.bump();
                self.bump();
                let condition = self.expression()?;
                let close = self.expect(&TokenKind::RParen, "`)`")?;
                requires.push(condition);
                self.removed(
                    start.to(close),
                    "`(requires(...))` was removed",
                    "write `requires c` before `{`",
                );
            } else if self.at_word("ensures") {
                let at = self.bump().span;
                if self.at(&TokenKind::LParen) {
                    let close = self.matching(self.pos)?;
                    let end = self.tokens[close].span;
                    self.pos = close + 1;
                    self.removed(
                        at.to(end),
                        "`(ensures(...))` was removed",
                        "write `ensures c` before `{`",
                    );
                } else {
                    self.removed(
                        at,
                        "`(ensures)` was removed",
                        "write `ensures c` before `{`",
                    );
                }
                marked = true;
            } else {
                out.push(self.ident("contract name")?);
            }
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(&TokenKind::RParen, "`)`")?;
        let bare = out.is_empty()
            && (!requires.is_empty() || marked);
        Some(Written { words: (!bare).then_some(out), requires, marked })
    }

    /// Parses contracts for methods and constructors, where clauses are refused
    /// with `E6024` (conditions are supported only on free functions).
    fn signed_effects(
        &mut self,
        result_name: &Option<(String, Span)>,
        what: &str,
    ) -> Option<Option<Vec<(String, Span)>>> {
        let written = self.effects()?;
        let (_, _, clause_seen) = self.clauses(Some(what))?;
        self.name_needs_ensures(
            result_name,
            written.marked || clause_seen.is_some(),
        );
        Some(written.words)
    }
}

/// Parsed contract clause.
struct Written {
    /// `None` when omitted. Removed clause forms alone do not declare an effect
    /// bound; an explicit `()` does.
    words: Option<Vec<(String, Span)>>,
    requires: Vec<Expr>,
    /// Whether the removed `(ensures)` marker stood in the contract list.
    marked: bool,
}

impl<'a> Parser<'a> {
    /// Whether the token at `at` is a name that stands before `as`.
    fn at_result_name(&self, at: usize) -> bool {
        self.tokens.get(at..at + 2).is_some_and(|t| {
            matches!(t[0].kind, TokenKind::Ident(_))
                && t[1].kind == TokenKind::Keyword(Keyword::As)
        })
    }

    /// ```text
    /// result = [ ident ] "as" type
    /// ```
    fn result(
        &mut self,
    ) -> Option<(Option<(String, Span)>, Option<TypeExpr>)> {
        let name = if self.at_result_name(self.pos) {
            Some(self.decl_ident("result name", None)?)
        } else {
            None
        };
        let ty = if self.eat(&TokenKind::Keyword(Keyword::As)) {
            Some(self.result_type()?)
        } else {
            None
        };
        Some((name, ty))
    }

    /// Whether `ensures` starts a removed in-body clause rather than an
    /// ordinary name statement. A parenthesis stays a call.
    fn at_clause_word(&self) -> bool {
        self.at_word("ensures")
            && match self.tokens.get(self.pos + 1).map(|t| &t.kind) {
                Some(TokenKind::Ident(name)) => name != "within",
                Some(
                    TokenKind::Int(_)
                    | TokenKind::Dec(_)
                    | TokenKind::Float(_)
                    | TokenKind::Char(_)
                    | TokenKind::Str(_)
                    | TokenKind::Bang
                    | TokenKind::Keyword(
                        Keyword::True | Keyword::False | Keyword::Match,
                    ),
                ) => true,
                _ => false,
            }
    }

    /// ```text
    /// clauses = { "requires" condition | ensure_clause }
    /// ```
    ///
    /// `None` accepts clauses on a free function; `Some(what)` consumes them
    /// for a signature that cannot have any and reports `E6024`.
    fn clauses(
        &mut self,
        what: Option<&str>,
    ) -> Option<(Vec<Expr>, Vec<EnsureClause>, Option<Span>)> {
        let mut requires = Vec::new();
        let mut ensures = Vec::new();
        let mut first = None;
        while self.at_word("requires") || self.at_word("ensures") {
            let at = self.peek().span;
            first.get_or_insert(at);
            if self.at_word("requires") {
                self.bump();
                if self.misplaced_contract_ahead() {
                    let name_span = self.peek().span;
                    let (name, _) = self.ident("condition name")?;
                    self.bump();
                    while !self.at(&TokenKind::RParen)
                        && !self.at(&TokenKind::Eof)
                    {
                        self.bump();
                    }
                    self.expect(&TokenKind::RParen, "`)`")?;
                    let condition = Expr {
                        id: self.next_id(),
                        kind: ExprKind::Name(name),
                        span: name_span,
                    };
                    self.sink.push(
                        Diagnostic::error(
                            codes::E2001,
                            "the contract list stands before `requires`",
                            at.to(name_span),
                        )
                        .with_label("this contract list belongs before `requires`")
                        .with_help(
                            "write the contract list before the clause: \
                             `f(x as bool) (pure) requires x { }`",
                        ),
                    );
                    match what {
                        None => requires.push(condition),
                        Some(what) => self.misplaced(
                            at,
                            &format!("{what} has no `requires`"),
                            "`requires` and `ensures` belong to a free function \
                             declared in a module",
                        ),
                    }
                    continue;
                }
                let condition = self.header_expr(true)?;
                match what {
                    None => requires.push(condition),
                    Some(what) => self.misplaced(
                        at,
                        &format!("{what} has no `requires`"),
                        "`requires` and `ensures` belong to a free function \
                         declared in a module",
                    ),
                }
            } else {
                let clause = self.ensure_clause()?;
                match what {
                    None => ensures.push(clause),
                    Some(what) => self.misplaced(
                        at,
                        &format!("{what} has no postconditions"),
                        "`requires` and `ensures` belong to a free function \
                         declared in a module",
                    ),
                }
            }
        }
        Some((requires, ensures, first))
    }

    /// Reports whether `requires name (word, ...)` has its contract list
    /// after the condition name.
    fn misplaced_contract_ahead(&self) -> bool {
        const WORDS: &[&str] = &[
            "pure", "no_alloc", "stateless", "idempotent", "thread_safe",
            "parallel", "reentrant", "no_capture",
        ];
        let mut at = self.pos;
        if !matches!(
            self.tokens.get(at).map(|t| &t.kind),
            Some(TokenKind::Ident(_))
        ) {
            return false;
        }
        at += 1;
        if self.tokens.get(at).map(|t| &t.kind)
            != Some(&TokenKind::LParen)
        {
            return false;
        }
        at += 1;
        let mut words = 0;
        loop {
            let Some(TokenKind::Ident(word)) =
                self.tokens.get(at).map(|t| &t.kind)
            else {
                return false;
            };
            if !WORDS.contains(&word.as_str()) {
                return false;
            }
            words += 1;
            at += 1;
            match self.tokens.get(at).map(|t| &t.kind) {
                Some(TokenKind::Comma) => at += 1,
                Some(TokenKind::RParen) => {
                    at += 1;
                    break;
                }
                _ => return false,
            }
        }
        words > 0
            && match self.tokens.get(at).map(|t| &t.kind) {
                Some(TokenKind::LBrace) => true,
                Some(TokenKind::Ident(word)) => {
                    word == "requires" || word == "ensures"
                }
                _ => false,
            }
    }

    /// ```text
    /// ensure_clause = "ensures" ( condition | ensure_match )
    /// ensure_match  = "match" expr "{" pattern "=>" condition
    ///                 { "," pattern "=>" condition } [ "," ] "}"
    /// ```
    fn ensure_clause(&mut self) -> Option<EnsureClause> {
        let start = self.bump().span;
        let condition = if self.at(&TokenKind::Keyword(Keyword::Match)) {
            self.match_with(true)?
        } else {
            self.header_expr(true)?
        };
        Some(EnsureClause {
            id: self.next_id(),
            span: start.to(condition.span),
            condition,
        })
    }

    fn late_clause(&mut self) {
        let at = self.peek().span;
        self.removed(
            at,
            "`ensures` in the body was removed",
            "move `ensures c` before `{`, without `;`",
        );
    }

    fn misplaced(&mut self, at: Span, says: &str, note: &str) {
        self.sink.push(
            Diagnostic::error(codes::E6024, says, at).with_note(note),
        );
    }

    /// Reports a result name that no `ensures` clause gives a meaning.
    fn name_needs_ensures(
        &mut self,
        name: &Option<(String, Span)>,
        satisfied: bool,
    ) {
        if satisfied {
            return;
        }
        if let Some((out, at)) = name {
            self.misplaced(
                *at,
                &format!(
                    "the result name `{out}` needs an `ensures` clause"
                ),
                "the name exists only for postconditions: write \
                 `ensures c` before `{`, or remove the name",
            );
        }
    }

    /// A test has no caller, so it has neither a result nor clauses.
    fn check_header(&mut self, kind: TestKind) {
        let named = self.at_result_name(self.pos);
        let clause = self.at_word("requires") || self.at_word("ensures");
        let old = self.at(&TokenKind::LParen)
            && self.contracts_end(self.pos).is_some_and(|end| {
                self.tokens[self.pos..end].iter().any(|t| {
                    matches!(&t.kind, TokenKind::Ident(w)
                        if w == "requires" || w == "ensures")
                })
            });
        if !named && !clause && !old {
            return;
        }
        self.sink.push(
            Diagnostic::error(
                codes::E3008,
                format!("`{}` has no clauses", kind.word()),
                self.peek().span,
            )
            .with_note("nothing calls a check: assert inside its body"),
        );
        while !self.at(&TokenKind::LBrace) && !self.at(&TokenKind::Eof) {
            self.bump();
        }
    }
}

impl<'a> Parser<'a> {
    /// ```text
    /// arena = "arena" "(" expr "," expr ")"
    ///         "{" "|" ident "|" { stmt } [ expr ] "}"
    /// ```
    ///
    /// `arena` is a true keyword because its body introduces a lexical region. Both
    /// positional arguments (capacity, then site tag) are mandatory.
    fn arena_expr(&mut self) -> Option<Expr> {
        let start = self.peek().span;
        self.bump();
        self.expect(&TokenKind::LParen, "`(`")?;
        let cap = self.expression()?;
        self.expect(&TokenKind::Comma, "`,`")?;
        let site = self.expression()?;
        self.expect(&TokenKind::RParen, "`)`")?;

        self.expect(&TokenKind::LBrace, "`{`")?;
        self.expect(&TokenKind::Pipe, "`|`")?;
        let (binding, binding_span) = self.decl_ident(
            "arena name",
            Some("drop the result with `f()~;`"),
        )?;
        self.expect(&TokenKind::Pipe, "`|`")?;
        let body = self.block_body(binding_span)?;
        let close = body.span;
        Some(Expr {
            id: self.next_id(),
            kind: ExprKind::Arena(Box::new(ArenaExpr {
                cap,
                site,
                binding,
                binding_span,
                body,
            })),
            span: start.to(close),
        })
    }
}

impl<'a> Parser<'a> {
    /// Parses a braced body up to `}` with an optional trailing expression, resetting
    /// header restrictions inside the body.
    fn block_body(&mut self, from: Span) -> Option<Block> {
        self.deeper()?;
        let tail = std::mem::replace(&mut self.tail_ok, true);
        let outer = self.lift();
        let mut statements = Vec::new();
        while !self.at(&TokenKind::RBrace) && !self.at(&TokenKind::Eof)
        {
            let at = self.pos;
            match self.statement() {
                Some(st) => statements.push(st),
                None => self.recover_to_statement(at),
            }
        }
        self.tail_ok = tail;
        self.restore(outer);
        self.depth -= 1;
        let close = self.expect(&TokenKind::RBrace, "`}`")?;
        let tail = matches!(statements.last(), Some(Stmt::Expr(_)))
            && self.tail_statement;
        Some(Block {
            id: self.next_id(),
            statements,
            span: from.to(close),
            tail,
        })
    }
}

impl<'a> Parser<'a> {
    /// ```text
    /// create = "create" name_path "(" [ expr { "," expr } [ "," ] ] ")"
    /// ```
    ///
    /// The `create` keyword distinguishes spawning a cell (with its own memory and
    /// lifecycle) from constructing an ordinary value.
    fn create_expr(&mut self) -> Option<Expr> {
        let start = self.peek().span;
        self.bump();
        let (name, _) = self.name_path("cell name")?;
        self.expect(&TokenKind::LParen, "`(`")?;
        let mut args = Vec::new();
        if !self.at(&TokenKind::RParen) {
            loop {
                args.push(self.expression()?);
                if !self.eat(&TokenKind::Comma)
                    || self.at(&TokenKind::RParen)
                {
                    break;
                }
            }
        }
        let close = self.expect(&TokenKind::RParen, "`)`")?;
        Some(Expr {
            id: self.next_id(),
            kind: ExprKind::Create { name, args },
            span: start.to(close),
        })
    }
}

impl<'a> Parser<'a> {
    /// Converts cell message expressions (`c.post().handler(args);` and `c.drain();`)
    /// into message statements. Bare `c.post();` is preserved so type checking can
    /// report the missing handler.
    fn message(expr: Expr) -> Stmt {
        let ExprKind::MethodCall {
            base,
            name,
            name_span,
            args,
        } = expr.kind
        else {
            return Stmt::Expr(expr);
        };
        if name == "drain" && args.is_empty() {
            return Stmt::Drain(*base);
        }
        if name == "post" && args.is_empty() {
            return Stmt::Post(*base);
        }
        let ExprKind::MethodCall {
            base: cell,
            name: link,
            args: none,
            ..
        } = &base.kind
        else {
            return Stmt::Expr(Expr {
                id: expr.id,
                kind: ExprKind::MethodCall {
                    base,
                    name,
                    name_span,
                    args,
                },
                span: expr.span,
            });
        };
        if link == "post" && none.is_empty() {
            return Stmt::Post(Expr {
                id: expr.id,
                span: cell.span.to(expr.span),
                kind: ExprKind::MethodCall {
                    base: cell.clone(),
                    name,
                    name_span,
                    args,
                },
            });
        }
        Stmt::Expr(Expr {
            id: expr.id,
            kind: ExprKind::MethodCall {
                base,
                name,
                name_span,
                args,
            },
            span: expr.span,
        })
    }

    /// Parses `.ask()` as a chain link preceding a cell handler call (e.g.
    /// `c.ask().take(30).or(0)`).
    fn ask_link(&mut self, asked: Expr) -> Option<Expr> {
        let ExprKind::MethodCall { base, args, .. } = &asked.kind
        else {
            return Some(asked);
        };
        if !args.is_empty() {
            return Some(asked);
        }
        let cell = (**base).clone();
        if !self.at(&TokenKind::Dot) {
            return Some(Expr {
                id: self.next_id(),
                span: asked.span,
                kind: ExprKind::Ask(Box::new(cell)),
            });
        }
        self.bump();
        let (name, name_span) = self.ident("handler after `.ask()`")?;
        let call = self.method_call(cell, name, name_span)?;
        Some(Expr {
            id: self.next_id(),
            span: asked.span.to(call.span),
            kind: ExprKind::Ask(Box::new(call)),
        })
    }

    /// Diagnoses removed prefix forms (`post c.m(...)`, `drain c`, `ask c.m(...)`)
    /// while recovering with the equivalent chain semantics.
    fn removed_message(&mut self) -> Option<Stmt> {
        let word = if self.at_word("post") { "post" } else { "drain" };
        let span = self.bump().span;
        let (what, instead) = match word {
            "post" => (
                "`post` before a call was removed",
                "send the message as a link of the chain: \
                 `c.post().handler(args);`",
            ),
            _ => (
                "`drain` before a cell was removed",
                "drain the queue with a method: `c.drain();`",
            ),
        };
        self.removed(span, what, instead);
        let value = self.expression()?;
        self.end_statement();
        Some(if word == "post" {
            Stmt::Post(value)
        } else {
            Stmt::Drain(value)
        })
    }
}

impl<'a> Parser<'a> {
    /// ```text
    /// module_call = ( ident "::" name_path [ expr_type_args ]
    ///               | name_path expr_type_args "::" name_path )
    ///               "(" [ args ] ")"
    /// name_path   = ident { "::" ident }
    /// ```
    ///
    /// Name resolution distinguishes module paths from enum variants.
    fn qualified(
        &mut self,
        module: String,
        module_span: Span,
    ) -> Option<Expr> {
        self.qualified_with(module, module_span, false)
    }

    fn qualified_with(
        &mut self,
        module: String,
        module_span: Span,
        raw: bool,
    ) -> Option<Expr> {
        let starts_upper = |text: &str| {
            text.chars()
                .next()
                .is_some_and(|c| c.is_uppercase())
        };
        let mut path = vec![module];
        let mut last = module_span;
        let mut seen_upper = starts_upper(&path[0]);
        let mut tail = 0usize;
        while self.at(&TokenKind::ColonColon)
            && !self.type_args_ahead()
            && !(seen_upper && tail >= 1)
        {
            self.bump();
            let (name, at) = self.ident("function name")?;
            last = at;
            if seen_upper {
                tail += 1;
            } else if starts_upper(&name) {
                seen_upper = true;
            }
            path.push(name);
        }
        let args = self.type_args()?;
        if !args.is_empty()
            && self.at(&TokenKind::ColonColon)
            && !self.type_args_ahead()
        {
            self.bump();
            let (name, at) = self.ident("function name")?;
            last = at;
            path.push(name);
        }
        self.qualified_tail(path, module_span, last, args, raw)
    }

    /// Parses a call or struct literal after a qualified path with `::<...>` type
    /// arguments.
    fn qualified_tail(
        &mut self,
        path: Vec<String>,
        head_span: Span,
        last: Span,
        generic_args: Vec<TypeExpr>,
        raw: bool,
    ) -> Option<Expr> {
        if self.at(&TokenKind::LParen) {
            if raw {
                let open = self.peek().span;
                self.sink.push(
                    Diagnostic::error(
                        codes::E2001,
                        "a fault is written as a value or a name",
                        open,
                    )
                    .with_label("this is not a fault value")
                    .with_help(
                        "bind the value first or write `~(expr)`",
                    ),
                );
                return None;
            }
            let (args, close) = self.call_args()?;
            let call = Expr {
                id: self.next_id(),
                kind: ExprKind::Call {
                    callee: path.join("::"),
                    generic_args,
                    args,
                },
                span: head_span.to(close),
            };
            return self.members(call);
        }
        if !generic_args.is_empty() {
            if self.at(&TokenKind::LBrace) && self.no_struct_lit {
                let open = self.peek().span;
                if self.double_braced_here() {
                    self.header_literal_error(open);
                    if path.len() == 1 {
                        let name = path.into_iter().next().unwrap();
                        let lit = self.struct_lit(
                            name,
                            head_span,
                            generic_args,
                        )?;
                        return Some(lit);
                    }
                    return self.variant_path(
                        path,
                        head_span,
                        last,
                        generic_args,
                        true,
                    );
                }
                self.sink.push(
                    Diagnostic::error(
                        codes::E2001,
                        "a literal is not allowed in a header",
                        open,
                    )
                    .with_help(
                        "write `? ~(E { ... })` in a header",
                    ),
                );
                let base = Expr {
                    id: self.next_id(),
                    kind: ExprKind::Name(path.join("::")),
                    span: head_span.to(last),
                };
                return Some(base);
            }
            if self.at(&TokenKind::LBrace) && path.len() == 1 {
                let name = path.into_iter().next().unwrap();
                let lit = self.struct_lit(name, head_span, generic_args)?;
                return if raw { Some(lit) } else { self.members(lit) };
            }
            if self.at(&TokenKind::LBrace) {
                return self.variant_path(
                    path,
                    head_span,
                    last,
                    generic_args,
                    raw,
                );
            }
            self.sink.push(
                Diagnostic::error(
                    codes::E2001,
                    "type arguments need a call or a literal",
                    self.peek().span,
                )
                .with_note(
                    "continue with `(...)` or `{ field = value }`",
                ),
            );
            return None;
        }
        self.variant_path(path, head_span, last, Vec::new(), raw)
    }

    fn name_path(&mut self, what: &str) -> Option<(String, Span)> {
        let (mut name, start) = self.ident(what)?;
        let mut end = start;
        while self.eat(&TokenKind::ColonColon) {
            let (part, at) = self.ident(what)?;
            name.push_str("::");
            name.push_str(&part);
            end = at;
        }
        Some((name, start.to(end)))
    }
}

#[cfg(test)]
mod tests;
