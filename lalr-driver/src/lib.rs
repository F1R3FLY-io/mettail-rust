//! The shift-reduce driver for the tables of `mettail-lalr`.
//!
//! The driver reads a template (text pieces and holes), runs the table, and
//! builds the term as a `DynamicValue`. Viewed through `RuntimeSourceView`,
//! the value gives the events the conversion to a ground term reads: for a
//! production a `Term` with the constructor, the span and one field for each
//! sort of its right side, and for a hole the `TemplateHole` scalar.

use std::collections::BTreeMap;

use mettail_grammar_core::{
    is_default_ascii_whitespace, CategoryId, ConstructorId, DynamicTerm, DynamicValue,
    GrammarCoreV1, RuntimeTemplateHole, RuntimeTemplatePiece, SourceSpan, TokenId, TokenPattern,
};
use mettail_lalr::{Action, Lookahead, RuleKind, StateId, Symbol, Table};

/// One symbol of the input, with its place in the template.
///
/// A place counts the bytes of the text pieces, and one for each hole, as
/// the template parser of the grammar core does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Lexeme {
    pub kind: LexemeKind,
    pub span: SourceSpan,
    /// The end of the white space that follows a token in its text piece.
    /// The span of a term ends here, as it does in the template parser of
    /// the grammar core.
    pub reach: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LexemeKind {
    Token(TokenId),
    /// A hole, with the sort its declaration writes, if it writes one.
    Hole { id: u32, sort: Option<CategoryId> },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DriverError {
    /// No token of the grammar begins at this place.
    NoToken { at: u32 },
    /// The grammar has a token the lexer of this driver does not read.
    UnsupportedToken { token: TokenId },
    /// A hole piece names a hole that is not declared.
    UndeclaredHole { id: u32 },
    /// The table has no start state for the sort.
    NoStart { sort: CategoryId },
    /// The symbol at `at` cannot be read in the state the parse is in. `at`
    /// is the end of the template when the template ended too soon.
    Syntax { at: SourceSpan, expected: Vec<Lookahead> },
    /// A hole with no written sort may take more than one sort here, or
    /// none.
    HoleSort { id: u32, at: SourceSpan, sorts: Vec<CategoryId> },
    /// One hole was read at two sorts.
    HoleSorts { id: u32, first: CategoryId, second: CategoryId },
    /// A rule names a production the grammar does not have.
    NoProduction { production: u32 },
    /// The table uses a helper rule. Their shape is not fixed yet.
    Helper { helper: u32 },
    /// The table and the driver disagree. The table is not well formed.
    Table(&'static str),
}

/// Reads the text pieces as tokens of the grammar, by longest match over
/// its literal tokens, and passes holes through.
pub fn lex(
    grammar: &GrammarCoreV1,
    pieces: &[RuntimeTemplatePiece],
    holes: &[RuntimeTemplateHole],
) -> Result<Vec<Lexeme>, DriverError> {
    let mut literals: Vec<(&str, TokenId)> = Vec::new();
    for token in &grammar.tokens {
        if let TokenPattern::Literal(text) = &token.pattern {
            if !text.is_empty() {
                literals.push((text.as_str(), token.id));
            }
        }
    }
    literals.sort_by(|left, right| right.0.len().cmp(&left.0.len()).then(left.1.cmp(&right.1)));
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
                    let Some((literal, token)) =
                        literals.iter().find(|(literal, _)| rest.starts_with(literal))
                    else {
                        return Err(DriverError::NoToken { at: place + at as u32 });
                    };
                    let start = place + at as u32;
                    at += literal.len();
                    let end = place + at as u32;
                    while at < bytes.len() && is_default_ascii_whitespace(bytes[at]) {
                        at += 1;
                    }
                    lexemes.push(Lexeme {
                        kind: LexemeKind::Token(*token),
                        span: SourceSpan { start, end },
                        reach: place + at as u32,
                    });
                }
                place += bytes.len() as u32;
            },
        }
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
}

/// Runs the table over the lexemes and builds the term of sort `sort`.
pub fn parse(
    table: &Table,
    grammar: &GrammarCoreV1,
    sort: CategoryId,
    lexemes: &[Lexeme],
    end: u32,
) -> Result<DynamicValue, DriverError> {
    let constructors: BTreeMap<u32, ConstructorId> = grammar
        .productions
        .iter()
        .map(|production| (production.id.0, production.constructor))
        .collect();
    let start = table.start(sort).ok_or(DriverError::NoStart { sort })?;
    let mut stack = vec![Entry {
        state: start,
        span: SourceSpan { start: 0, end: 0 },
        value: None,
    }];
    let mut hole_sorts: BTreeMap<u32, CategoryId> = BTreeMap::new();
    let end_span = SourceSpan { start: end, end };
    let mut at = 0usize;
    loop {
        let state = stack.last().ok_or(DriverError::Table("the stack is empty"))?.state;
        let reach = lexemes.get(at).map_or(end, |lexeme| lexeme.reach);
        let (lookahead, span) = match lexemes.get(at) {
            None => (Lookahead::End, end_span),
            Some(lexeme) => match lexeme.kind {
                LexemeKind::Token(token) => (Lookahead::Token(token), lexeme.span),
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
                return top.value.ok_or(DriverError::Table("the accepted symbol has no term"));
            },
            Some(Action::Shift(to)) => {
                let value = match (lexemes.get(at).map(|lexeme| lexeme.kind), lookahead) {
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
                });
                at += 1;
            },
            Some(Action::Reduce(id)) => {
                let rule = table.rule(id).ok_or(DriverError::Table("a reduction names no rule"))?;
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
                    RuleKind::Production(production) => {
                        let constructor = *constructors
                            .get(&production.0)
                            .ok_or(DriverError::NoProduction { production: production.0 })?;
                        let mut fields = Vec::new();
                        for (symbol, entry) in rule.right.iter().zip(popped) {
                            if let Symbol::Sort(_) = symbol {
                                fields.push(entry.value.ok_or(DriverError::Table(
                                    "a sort of a rule has no term on the stack",
                                ))?);
                            }
                        }
                        DynamicValue::Term(Box::new(DynamicTerm {
                            category: rule.result,
                            constructor,
                            fields,
                            span,
                        }))
                    },
                    RuleKind::Helper(helper) => return Err(DriverError::Helper { helper }),
                };
                let under = stack.last().ok_or(DriverError::Table("the stack is empty"))?.state;
                let to = table
                    .goto(under, rule.result)
                    .ok_or(DriverError::Table("a reduction has no goto"))?;
                stack.push(Entry { state: to, span, value: Some(value) });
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
        let used = table.rules.iter().any(|rule| rule.right.contains(&Symbol::Token(token.id)));
        if used && !matches!(token.pattern, TokenPattern::Literal(_)) {
            return Err(DriverError::UnsupportedToken { token: token.id });
        }
    }
    let lexemes = lex(grammar, pieces, holes)?;
    parse(table, grammar, sort, &lexemes, end_of(pieces))
}
