//! The shift-reduce driver for the tables of `mettail-lalr`.
//!
//! The driver reads a template (text pieces and holes), runs the table, and
//! builds the term as a `DynamicValue`. Viewed through `RuntimeSourceView`,
//! the value gives the events the conversion to a ground term reads: for a
//! production a `Term` with the constructor, the span and one field for each
//! sort of its right side, and for a hole the `TemplateHole` scalar. A
//! variable and the name of a binder are `NativeVariable` leaves; one name
//! is one variable in a parse, and the conversion to a ground term decides
//! which binder a use belongs to.

use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::sync::OnceLock;

use mettail_grammar_core::{
    builtin_token_pattern, decode_double_quoted_string_literal, is_default_ascii_whitespace,
    BuiltinCarrier, BuiltinToken, Carrier, CategoryId, DynamicTerm, DynamicValue, GrammarCoreV1,
    Production, RuntimeTemplateHole, RuntimeTemplatePiece, SourceSpan, SyntaxItem, TokenId,
    TokenPattern,
};
use regex_syntax::hir::{Class, HirKind};

use mettail_lalr::{Action, Lookahead, RuleKind, StateId, Symbol, Table};

/// One symbol of the input, with its place in the template.
///
/// A place counts the bytes of the text pieces, and one for each hole, as
/// the template parser of the grammar core does.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lexeme {
    pub kind: LexemeKind,
    /// The text of an identifier or of a built-in literal, as written. Empty
    /// for a literal token and for a hole.
    pub text: String,
    pub span: SourceSpan,
    /// The end of the white space that follows the symbol: the start of the
    /// next symbol, or the end of the template. The span of a term ends
    /// here, as it does in the template parser of the grammar core.
    pub reach: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LexemeKind {
    /// A literal token, or the identifier token.
    Token(TokenId),
    /// A built-in literal. The sorts that have this carrier may read it.
    Literal(BuiltinCarrier),
    /// A hole, with the sort its declaration writes, if it writes one.
    Hole { id: u32, sort: Option<CategoryId> },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DriverError {
    /// No token of the grammar begins at this place.
    NoToken { at: u32 },
    /// The grammar has a token the lexer of this driver does not read.
    UnsupportedToken { token: TokenId },
    /// The table reads literals of a sort whose carrier this driver has no
    /// written form for.
    UnsupportedLiteral { sort: CategoryId },
    /// A built-in literal that its carrier does not hold.
    BadLiteral { at: SourceSpan },
    /// A built-in literal may be read at more than one sort here.
    LiteralSort { at: SourceSpan, sorts: Vec<CategoryId> },
    /// A production has a syntax item the driver builds no field for.
    UnsupportedItem { production: u32, item: &'static str },
    /// A hole piece names a hole that is not declared.
    UndeclaredHole { id: u32 },
    /// The table has no start state for the sort.
    NoStart { sort: CategoryId },
    /// The symbol at `at` cannot be read in the state the parse is in. `at`
    /// is the end of the template when the template ended too soon.
    Syntax { at: SourceSpan, expected: Vec<Lookahead> },
    /// A hole with no written sort may take more than one sort here, or
    /// none.
    HoleSort {
        id: u32,
        at: SourceSpan,
        sorts: Vec<CategoryId>,
    },
    /// One hole was read at two sorts.
    HoleSorts {
        id: u32,
        first: CategoryId,
        second: CategoryId,
    },
    /// A rule names a production the grammar does not have.
    NoProduction { production: u32 },
    /// The table uses a helper rule. Their shape is not fixed yet.
    Helper { helper: u32 },
    /// The table and the driver disagree. The table is not well formed.
    Table(&'static str),
}

type Ranges = Vec<(char, char)>;

fn identifier_classes() -> Option<&'static (Ranges, Ranges)> {
    static CLASSES: OnceLock<Option<(Ranges, Ranges)>> = OnceLock::new();
    CLASSES
        .get_or_init(|| {
            let pattern = builtin_token_pattern(BuiltinToken::Identifier)?;
            let hir = regex_syntax::Parser::new().parse(pattern).ok()?;
            let HirKind::Concat(parts) = hir.kind() else {
                return None;
            };
            let [first, rest] = parts.as_slice() else {
                return None;
            };
            let HirKind::Repetition(rest) = rest.kind() else {
                return None;
            };
            if rest.min != 0 || rest.max.is_some() {
                return None;
            }
            let ranges = |hir: &regex_syntax::hir::Hir| match hir.kind() {
                HirKind::Class(Class::Unicode(class)) => Some(
                    class
                        .ranges()
                        .iter()
                        .map(|range| (range.start(), range.end()))
                        .collect::<Ranges>(),
                ),
                _ => None,
            };
            Some((ranges(first)?, ranges(&rest.sub)?))
        })
        .as_ref()
}

fn within(ranges: &[(char, char)], character: char) -> bool {
    ranges
        .binary_search_by(|(start, end)| {
            if character < *start {
                Ordering::Greater
            } else if character > *end {
                Ordering::Less
            } else {
                Ordering::Equal
            }
        })
        .is_ok()
}

fn identifier_length(classes: &(Ranges, Ranges), text: &str) -> usize {
    let mut characters = text.char_indices();
    match characters.next() {
        Some((_, first)) if within(&classes.0, first) => {},
        _ => return 0,
    }
    for (at, character) in characters {
        if !within(&classes.1, character) {
            return at;
        }
    }
    text.len()
}

fn string_length(text: &str) -> usize {
    let bytes = text.as_bytes();
    if bytes.first() != Some(&b'"') {
        return 0;
    }
    let mut characters = text.char_indices().skip(1);
    while let Some((at, character)) = characters.next() {
        match character {
            '"' => return at + 1,
            '\\' => {
                if characters.next().is_none() {
                    return 0;
                }
            },
            _ => {},
        }
    }
    0
}

fn literal_length(carrier: BuiltinCarrier, text: &str) -> usize {
    match carrier {
        BuiltinCarrier::String => string_length(text),
        BuiltinCarrier::Integer => text.bytes().take_while(u8::is_ascii_digit).count(),
        BuiltinCarrier::Boolean => {
            if text.starts_with("false") {
                5
            } else if text.starts_with("true") {
                4
            } else {
                0
            }
        },
        _ => 0,
    }
}

/// Reads the text pieces as tokens of the grammar and passes holes through.
///
/// At each place the lexer takes the longest of: a literal token, a built-in
/// literal of a carrier some sort of the grammar has, and an identifier if
/// the grammar has the identifier token. At one length a literal token comes
/// first, then a built-in literal, then an identifier. A literal token that
/// no rule of the table uses is not read: the grammar core has `true` as a
/// token where the table reads it as a literal of a sort.
pub fn lex(
    table: &Table,
    grammar: &GrammarCoreV1,
    pieces: &[RuntimeTemplatePiece],
    holes: &[RuntimeTemplateHole],
) -> Result<Vec<Lexeme>, DriverError> {
    let mut literals: Vec<(&str, TokenId)> = Vec::new();
    let mut identifier = None;
    for token in &grammar.tokens {
        match &token.pattern {
            TokenPattern::Literal(text) if !text.is_empty() => {
                let used = table
                    .rules
                    .iter()
                    .any(|rule| rule.right.contains(&Symbol::Token(token.id)));
                if used {
                    literals.push((text.as_str(), token.id));
                }
            },
            TokenPattern::Builtin(BuiltinToken::Identifier) if identifier.is_none() => {
                identifier = Some(token.id);
            },
            _ => {},
        }
    }
    let classes = identifier_classes();
    if identifier.is_some() && classes.is_none() {
        return Err(DriverError::Table(
            "the identifier pattern of the grammar core is not two classes",
        ));
    }
    literals.sort_by(|left, right| right.0.len().cmp(&left.0.len()).then(left.1.cmp(&right.1)));
    let mut carriers: Vec<BuiltinCarrier> = Vec::new();
    for category in &grammar.categories {
        if let Carrier::Builtin(carrier) = category.carrier {
            if !carriers.contains(&carrier) {
                carriers.push(carrier);
            }
        }
    }
    let mut lexemes = Vec::new();
    let mut place = 0u32;
    for piece in pieces {
        match piece {
            RuntimeTemplatePiece::Hole(id) => {
                let declared = holes
                    .iter()
                    .find(|hole| hole.id == *id)
                    .ok_or(DriverError::UndeclaredHole { id: *id })?;
                lexemes.push(Lexeme {
                    kind: LexemeKind::Hole { id: *id, sort: declared.category },
                    text: String::new(),
                    span: SourceSpan { start: place, end: place + 1 },
                    reach: place + 1,
                });
                place += 1;
            },
            RuntimeTemplatePiece::Text(text) => {
                let bytes = text.as_bytes();
                let mut at = 0usize;
                while at < bytes.len() {
                    if is_default_ascii_whitespace(bytes[at]) {
                        at += 1;
                        continue;
                    }
                    let rest = &text[at..];
                    let mut best: Option<(usize, LexemeKind)> = literals
                        .iter()
                        .find(|(literal, _)| rest.starts_with(literal))
                        .map(|(literal, token)| (literal.len(), LexemeKind::Token(*token)));
                    for carrier in &carriers {
                        let length = literal_length(*carrier, rest);
                        if length > best.map_or(0, |(length, _)| length) {
                            best = Some((length, LexemeKind::Literal(*carrier)));
                        }
                    }
                    if let Some((token, classes)) = identifier.zip(classes) {
                        let length = identifier_length(classes, rest);
                        if length > best.map_or(0, |(length, _)| length) {
                            best = Some((length, LexemeKind::Token(token)));
                        }
                    }
                    let Some((length, kind)) = best else {
                        return Err(DriverError::NoToken { at: place + at as u32 });
                    };
                    let written = match kind {
                        LexemeKind::Literal(_) => rest[..length].to_string(),
                        LexemeKind::Token(token) if Some(token) == identifier => {
                            rest[..length].to_string()
                        },
                        _ => String::new(),
                    };
                    let start = place + at as u32;
                    at += length;
                    let end = place + at as u32;
                    while at < bytes.len() && is_default_ascii_whitespace(bytes[at]) {
                        at += 1;
                    }
                    lexemes.push(Lexeme {
                        kind,
                        text: written,
                        span: SourceSpan { start, end },
                        reach: place + at as u32,
                    });
                }
                place += bytes.len() as u32;
            },
        }
    }
    for index in 0..lexemes.len() {
        lexemes[index].reach = match lexemes.get(index + 1) {
            Some(next) => next.span.start,
            None => place,
        };
    }
    Ok(lexemes)
}

/// The place just after the template.
pub fn end_of(pieces: &[RuntimeTemplatePiece]) -> u32 {
    pieces
        .iter()
        .map(|piece| match piece {
            RuntimeTemplatePiece::Hole(_) => 1,
            RuntimeTemplatePiece::Text(text) => text.len() as u32,
        })
        .sum()
}

struct Entry {
    state: StateId,
    span: SourceSpan,
    value: Option<DynamicValue>,
    text: String,
}

fn literal_value(carrier: BuiltinCarrier, text: &str) -> Option<DynamicValue> {
    match carrier {
        BuiltinCarrier::String => decode_double_quoted_string_literal(text)
            .ok()
            .map(DynamicValue::Text),
        BuiltinCarrier::Integer => text.parse().ok().map(DynamicValue::Integer),
        BuiltinCarrier::Boolean => match text {
            "true" => Some(DynamicValue::Boolean(true)),
            "false" => Some(DynamicValue::Boolean(false)),
            _ => None,
        },
        _ => None,
    }
}

/// Runs the table over the lexemes and builds the term of sort `sort`.
pub fn parse(
    table: &Table,
    grammar: &GrammarCoreV1,
    sort: CategoryId,
    lexemes: &[Lexeme],
    end: u32,
) -> Result<DynamicValue, DriverError> {
    let productions: BTreeMap<u32, &Production> = grammar
        .productions
        .iter()
        .map(|production| (production.id.0, production))
        .collect();
    let mut variables: BTreeMap<String, moniker::FreeVar<String>> = BTreeMap::new();
    let mut variable = |name: &str| {
        variables
            .entry(name.to_string())
            .or_insert_with(|| moniker::FreeVar::fresh_named(name.to_string()))
            .clone()
    };
    let mut literal_sort: Option<(usize, CategoryId)> = None;
    let start = table.start(sort).ok_or(DriverError::NoStart { sort })?;
    let mut stack = vec![Entry {
        state: start,
        span: SourceSpan { start: 0, end: 0 },
        value: None,
        text: String::new(),
    }];
    let mut hole_sorts: BTreeMap<u32, CategoryId> = BTreeMap::new();
    let end_span = SourceSpan { start: end, end };
    let mut at = 0usize;
    loop {
        let state = stack
            .last()
            .ok_or(DriverError::Table("the stack is empty"))?
            .state;
        let reach = lexemes.get(at).map_or(end, |lexeme| lexeme.reach);
        let (lookahead, span) = match lexemes.get(at) {
            None => (Lookahead::End, end_span),
            Some(lexeme) => match lexeme.kind {
                LexemeKind::Token(token) => (Lookahead::Token(token), lexeme.span),
                LexemeKind::Literal(carrier) => {
                    let sort = match literal_sort {
                        Some((position, sort)) if position == at => sort,
                        _ => {
                            let sorts: Vec<CategoryId> = grammar
                                .categories
                                .iter()
                                .filter(|category| {
                                    category.carrier == Carrier::Builtin(carrier)
                                        && table
                                            .action(state, Lookahead::Literal(category.id))
                                            .is_some()
                                })
                                .map(|category| category.id)
                                .collect();
                            match sorts.as_slice() {
                                [] => {
                                    return Err(DriverError::Syntax {
                                        at: lexeme.span,
                                        expected: table.expected(state).collect(),
                                    })
                                },
                                [only] => {
                                    literal_sort = Some((at, *only));
                                    *only
                                },
                                _ => {
                                    return Err(DriverError::LiteralSort { at: lexeme.span, sorts })
                                },
                            }
                        },
                    };
                    (Lookahead::Literal(sort), lexeme.span)
                },
                LexemeKind::Hole { sort: Some(sort), .. } => (Lookahead::Hole(sort), lexeme.span),
                LexemeKind::Hole { id, sort: None } => {
                    let known = hole_sorts.get(&id).copied();
                    let sorts: Vec<CategoryId> = table.holes(state).collect();
                    let chosen = match (known, sorts.as_slice()) {
                        (Some(known), _) if sorts.contains(&known) => Some(known),
                        (None, [only]) => Some(*only),
                        _ => None,
                    };
                    match chosen {
                        Some(sort) => (Lookahead::Hole(sort), lexeme.span),
                        None if sorts.is_empty() || known.is_some() => {
                            return Err(DriverError::Syntax {
                                at: lexeme.span,
                                expected: table.expected(state).collect(),
                            })
                        },
                        None => return Err(DriverError::HoleSort { id, at: lexeme.span, sorts }),
                    }
                },
            },
        };
        match table.action(state, lookahead) {
            None => {
                return Err(DriverError::Syntax {
                    at: span,
                    expected: table.expected(state).collect(),
                })
            },
            Some(Action::Accept) => {
                let top = stack.pop().ok_or(DriverError::Table("nothing to accept"))?;
                return top
                    .value
                    .ok_or(DriverError::Table("the accepted symbol has no term"));
            },
            Some(Action::Shift(to)) => {
                let lexeme = lexemes.get(at);
                let value = match (lexeme.map(|lexeme| lexeme.kind), lookahead) {
                    (Some(LexemeKind::Literal(carrier)), Lookahead::Literal(_)) => Some(
                        literal_value(carrier, lexeme.map_or("", |lexeme| lexeme.text.as_str()))
                            .ok_or(DriverError::BadLiteral { at: span })?,
                    ),
                    (Some(LexemeKind::Hole { id, .. }), Lookahead::Hole(sort)) => {
                        match hole_sorts.insert(id, sort) {
                            Some(first) if first != sort => {
                                return Err(DriverError::HoleSorts { id, first, second: sort })
                            },
                            _ => {},
                        }
                        Some(DynamicValue::TemplateHole { id, category: sort })
                    },
                    _ => None,
                };
                stack.push(Entry {
                    state: to,
                    span: SourceSpan { start: span.start, end: reach },
                    value,
                    text: lexeme.map_or_else(String::new, |lexeme| lexeme.text.clone()),
                });
                at += 1;
            },
            Some(Action::Reduce(id)) => {
                let rule = table
                    .rule(id)
                    .ok_or(DriverError::Table("a reduction names no rule"))?;
                if stack.len() <= rule.right.len() {
                    return Err(DriverError::Table("a rule is longer than the stack"));
                }
                let popped = stack.split_off(stack.len() - rule.right.len());
                let span = match (popped.first(), popped.last()) {
                    (Some(first), Some(last)) => SourceSpan {
                        start: first.span.start,
                        end: last.span.end,
                    },
                    _ => SourceSpan { start: span.start, end: span.start },
                };
                let value = match rule.kind {
                    RuleKind::Hole => popped
                        .into_iter()
                        .next()
                        .and_then(|entry| entry.value)
                        .ok_or(DriverError::Table("a hole rule did not pop a hole"))?,
                    RuleKind::Literal => popped
                        .into_iter()
                        .next()
                        .and_then(|entry| entry.value)
                        .ok_or(DriverError::Table("a literal rule did not pop a literal"))?,
                    RuleKind::Variable => {
                        let name = popped
                            .first()
                            .map(|entry| entry.text.as_str())
                            .filter(|name| !name.is_empty())
                            .ok_or(DriverError::Table("a variable rule did not pop a name"))?;
                        DynamicValue::NativeVariable {
                            category: rule.result,
                            variable: variable(name),
                        }
                    },
                    RuleKind::Production(id) => {
                        let production = *productions
                            .get(&id.0)
                            .ok_or(DriverError::NoProduction { production: id.0 })?;
                        if production.syntax.len() != rule.right.len() {
                            return Err(DriverError::Table(
                                "a rule and its production differ in length",
                            ));
                        }
                        let mut fields = Vec::new();
                        for ((symbol, entry), item) in
                            rule.right.iter().zip(popped).zip(&production.syntax)
                        {
                            match (symbol, item) {
                                (Symbol::Sort(_), _) => {
                                    fields.push(entry.value.ok_or(DriverError::Table(
                                        "a sort of a rule has no term on the stack",
                                    ))?);
                                },
                                (
                                    Symbol::Token(_),
                                    SyntaxItem::Binder { category, multiple: false, .. },
                                ) => {
                                    fields.push(DynamicValue::NativeVariable {
                                        category: *category,
                                        variable: variable(&entry.text),
                                    });
                                },
                                (Symbol::Token(_), SyntaxItem::Token(_)) => {},
                                (_, SyntaxItem::CaptureIdent { .. }) => {
                                    return Err(DriverError::UnsupportedItem {
                                        production: id.0,
                                        item: "an identifier capture",
                                    })
                                },
                                _ => {
                                    return Err(DriverError::UnsupportedItem {
                                        production: id.0,
                                        item: "a syntax item that is not a token, a sort or a \
                                               binder of one name",
                                    })
                                },
                            }
                        }
                        DynamicValue::Term(Box::new(DynamicTerm {
                            category: rule.result,
                            constructor: production.constructor,
                            fields,
                            span,
                        }))
                    },
                    RuleKind::Helper(helper) => return Err(DriverError::Helper { helper }),
                };
                let under = stack
                    .last()
                    .ok_or(DriverError::Table("the stack is empty"))?
                    .state;
                let to = table
                    .goto(under, rule.result)
                    .ok_or(DriverError::Table("a reduction has no goto"))?;
                stack.push(Entry {
                    state: to,
                    span,
                    value: Some(value),
                    text: String::new(),
                });
            },
        }
    }
}

/// Lexes and parses a template at a sort.
pub fn parse_template(
    table: &Table,
    grammar: &GrammarCoreV1,
    sort: CategoryId,
    pieces: &[RuntimeTemplatePiece],
    holes: &[RuntimeTemplateHole],
) -> Result<DynamicValue, DriverError> {
    for token in &grammar.tokens {
        let used = table
            .rules
            .iter()
            .any(|rule| rule.right.contains(&Symbol::Token(token.id)));
        let read = matches!(
            token.pattern,
            TokenPattern::Literal(_) | TokenPattern::Builtin(BuiltinToken::Identifier)
        );
        if used && !read {
            return Err(DriverError::UnsupportedToken { token: token.id });
        }
    }
    for category in &grammar.categories {
        let used = table
            .rules
            .iter()
            .any(|rule| rule.right.contains(&Symbol::Literal(category.id)));
        let read = matches!(
            category.carrier,
            Carrier::Builtin(
                BuiltinCarrier::String | BuiltinCarrier::Integer | BuiltinCarrier::Boolean
            )
        );
        if used && !read {
            return Err(DriverError::UnsupportedLiteral { sort: category.id });
        }
    }
    let lexemes = lex(table, grammar, pieces, holes)?;
    parse(table, grammar, sort, &lexemes, end_of(pieces))
}
