//! The shift-reduce driver for the tables of `mettail-lalr`.
//!
//! The driver reads a template (text pieces and holes), runs the table, and
//! builds the term as a `DynamicValue`. Viewed through `RuntimeSourceView`,
//! the value gives the events the conversion to a ground term reads: for a
//! production a `Term` with the constructor, the span and one field for each
//! sort of its right side, and for a hole the `TemplateHole` scalar. A
//! variable and the name of a binder are `NativeVariable` leaves; one name
//! is one variable in a parse, and the conversion to a ground term decides
//! which binder a use belongs to. A ground scalar written in the template
//! is not decoded: it stands in the term as a hole with a number of its
//! own, and the parse gives its kind and its text beside the term.

use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::sync::OnceLock;

use mettail_grammar_core::{
    builtin_token_pattern, is_default_ascii_whitespace, BuiltinToken, CategoryId, DynamicTerm,
    DynamicValue, GrammarCoreV1, RuntimeTemplateHole, RuntimeTemplatePiece, SourceSpan, SyntaxItem,
    TokenId, TokenPattern, ELEMENT_SORT,
};
use regex_syntax::hir::{Class, HirKind};

use mettail_lalr::{
    Action, Lookahead, RuleKind, StateId, Symbol, Table, HELPER_FIRST, HELPER_NEXT, HELPER_PAIR,
    HELPER_TRAILING, HELPER_WHOLE,
};

pub mod ground;

pub use ground::GroundForm;
pub use mettail_grammar_core::ScalarKind;

/// A ground scalar written in a template. The driver decodes nothing: the
/// node makes the value of `written` with rholang's own normalization.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GroundLiteral {
    /// The hole number that stands for the scalar in the term. No hole of
    /// the template has it.
    pub slot: u32,
    /// The sort of the position.
    pub sort: CategoryId,
    /// The kind the form of the token says, which is the kind of `sort`.
    pub kind: ScalarKind,
    /// The token as it stands in the template, whole.
    pub written: String,
    pub span: SourceSpan,
}

/// The term of a template, and the scalars written in it in their order.
#[derive(Clone, Debug, PartialEq)]
pub struct Parsed {
    pub term: DynamicValue,
    pub literals: Vec<GroundLiteral>,
}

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
    /// A ground scalar, written as rholang writes it.
    Literal(GroundForm),
    /// A hole, with the sort its declaration writes, if it writes one.
    Hole { id: u32, sort: Option<CategoryId> },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DriverError {
    /// No token of the grammar begins at this place.
    NoToken { at: u32 },
    /// The grammar has a token the lexer of this driver does not read.
    UnsupportedToken { token: TokenId },
    /// A written scalar of a width the node does not have. The message is
    /// the node's.
    Literal { at: SourceSpan, message: String },
    /// A scalar is written in the form of one kind where the table takes a
    /// literal only of other sorts: `7` where an `Int32` is taken.
    LiteralKind {
        at: SourceSpan,
        written: ScalarKind,
        takes: Vec<CategoryId>,
    },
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
    /// `step_to_choice` after the parse ended.
    Ended,
    /// `step_to_choice` while a choice waits for `choose`.
    ChoiceWaits { sorts: Vec<CategoryId> },
    /// `choose` when the parse did not stop at a choice.
    NoChoice,
    /// `choose` with a sort the choice did not give.
    NotOffered { sort: CategoryId, sorts: Vec<CategoryId> },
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

/// The two classes of an identifier, as sorted ranges: the characters that
/// may begin one and those that may follow. They are read from the grammar
/// core's pattern by `regex-syntax`, whose version is a consensus constant.
pub fn identifier_ranges() -> Option<(&'static [(char, char)], &'static [(char, char)])> {
    identifier_classes().map(|(start, rest)| (start.as_slice(), rest.as_slice()))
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

/// A place in a template between two symbols.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cursor {
    piece: usize,
    offset: usize,
    place: u32,
}

/// The lexer of one template under one table.
///
/// At each place it takes the longest of: a literal token that some rule of
/// the table uses; a ground scalar in a form some sort of the table's
/// literal rules can hold; an identifier, if the grammar has the identifier
/// token. At one length a literal token comes first, then a scalar, then an
/// identifier.
///
/// A scalar that begins with `-` is read only where the caller says the
/// table takes such a literal and does not take the theory's own token
/// that begins there (TD-41): where both can come, the `-` is the
/// operator, with white space or without. So `7-1` and `7 - 1` both
/// subtract, and `7 - -1` subtracts `-1`.
pub struct Lexer<'a> {
    pieces: &'a [RuntimeTemplatePiece],
    holes: &'a [RuntimeTemplateHole],
    literals: Vec<(&'a str, TokenId)>,
    identifier: Option<(TokenId, &'static (Ranges, Ranges))>,
    grounds: Vec<(CategoryId, ScalarKind)>,
}

impl<'a> Lexer<'a> {
    pub fn new(
        table: &Table,
        grammar: &'a GrammarCoreV1,
        pieces: &'a [RuntimeTemplatePiece],
        holes: &'a [RuntimeTemplateHole],
    ) -> Result<Self, DriverError> {
        let mut literals: Vec<(&str, TokenId)> = Vec::new();
        let mut identifier = None;
        for token in &grammar.tokens {
            let used = table
                .rules
                .iter()
                .any(|rule| rule.right.contains(&Symbol::Token(token.id)));
            match &token.pattern {
                TokenPattern::Literal(text) if !text.is_empty() => {
                    if used {
                        literals.push((text.as_str(), token.id));
                    }
                },
                TokenPattern::Builtin(BuiltinToken::Identifier) => {
                    if identifier.is_none() {
                        let classes = identifier_classes().ok_or(DriverError::Table(
                            "the identifier pattern of the grammar core is not two classes",
                        ))?;
                        identifier = Some((token.id, classes));
                    }
                },
                _ if used => return Err(DriverError::UnsupportedToken { token: token.id }),
                _ => {},
            }
        }
        literals.sort_by(|left, right| right.0.len().cmp(&left.0.len()).then(left.1.cmp(&right.1)));
        let grounds = grammar
            .categories
            .iter()
            .filter(|category| {
                table
                    .rules
                    .iter()
                    .any(|rule| rule.right.contains(&Symbol::Literal(category.id)))
            })
            .filter_map(|category| category.scalar.map(|kind| (category.id, kind)))
            .collect();
        Ok(Self {
            pieces,
            holes,
            literals,
            identifier,
            grounds,
        })
    }

    /// The sorts the table reads a literal of, each with its ground kind.
    pub fn grounds(&self) -> &[(CategoryId, ScalarKind)] {
        &self.grounds
    }

    pub fn start(&self) -> Cursor {
        Cursor { piece: 0, offset: 0, place: 0 }
    }

    /// The place just after the template.
    pub fn end(&self) -> u32 {
        end_of(self.pieces)
    }

    /// The first hole number that no hole of the template has.
    pub fn first_slot(&self) -> u32 {
        self.holes.iter().map(|hole| hole.id + 1).max().unwrap_or(0)
    }

    fn skip(&self, mut cursor: Cursor) -> Cursor {
        while let Some(RuntimeTemplatePiece::Text(text)) = self.pieces.get(cursor.piece) {
            let bytes = text.as_bytes();
            while cursor.offset < bytes.len() && is_default_ascii_whitespace(bytes[cursor.offset]) {
                cursor.offset += 1;
            }
            if cursor.offset < bytes.len() {
                break;
            }
            cursor = Cursor {
                piece: cursor.piece + 1,
                offset: 0,
                place: cursor.place + bytes.len() as u32,
            };
        }
        cursor
    }

    /// The symbol at the cursor and the cursor after it, or `None` at the
    /// end. `signed` says whether a scalar of a form that begins with `-`
    /// is taken at this place, and `operator` whether a token of the theory
    /// is.
    pub fn next(
        &self,
        cursor: Cursor,
        signed: &dyn Fn(GroundForm) -> bool,
        operator: &dyn Fn(TokenId) -> bool,
    ) -> Result<Option<(Lexeme, Cursor)>, DriverError> {
        let cursor = self.skip(cursor);
        let (lexeme, after) = match self.pieces.get(cursor.piece) {
            None => return Ok(None),
            Some(RuntimeTemplatePiece::Hole(id)) => {
                let declared = self
                    .holes
                    .iter()
                    .find(|hole| hole.id == *id)
                    .ok_or(DriverError::UndeclaredHole { id: *id })?;
                (
                    Lexeme {
                        kind: LexemeKind::Hole { id: *id, sort: declared.category },
                        text: String::new(),
                        span: SourceSpan {
                            start: cursor.place,
                            end: cursor.place + 1,
                        },
                        reach: 0,
                    },
                    Cursor {
                        piece: cursor.piece + 1,
                        offset: 0,
                        place: cursor.place + 1,
                    },
                )
            },
            Some(RuntimeTemplatePiece::Text(text)) => {
                let rest = &text[cursor.offset..];
                let mut best: Option<(usize, LexemeKind)> = self
                    .literals
                    .iter()
                    .find(|(literal, _)| rest.starts_with(literal))
                    .map(|(literal, token)| (literal.len(), LexemeKind::Token(*token)));
                let minus = rest.starts_with('-')
                    && matches!(best, Some((_, LexemeKind::Token(token))) if operator(token));
                if !self.grounds.is_empty() {
                    for (form, length) in ground::matches(rest) {
                        let held = self.grounds.iter().any(|(_, kind)| form.may_be(*kind));
                        let taken = !rest.starts_with('-') || (!minus && signed(form));
                        if held && taken && length > best.map_or(0, |(length, _)| length) {
                            best = Some((length, LexemeKind::Literal(form)));
                        }
                    }
                }
                if let Some((token, classes)) = self.identifier {
                    let length = identifier_length(classes, rest);
                    if length > best.map_or(0, |(length, _)| length) {
                        best = Some((length, LexemeKind::Token(token)));
                    }
                }
                let start = cursor.place + cursor.offset as u32;
                let Some((length, kind)) = best else {
                    return Err(DriverError::NoToken { at: start });
                };
                let written = match kind {
                    LexemeKind::Literal(_) => rest[..length].to_string(),
                    LexemeKind::Token(token)
                        if self
                            .identifier
                            .is_some_and(|(identifier, _)| identifier == token) =>
                    {
                        rest[..length].to_string()
                    },
                    _ => String::new(),
                };
                (
                    Lexeme {
                        kind,
                        text: written,
                        span: SourceSpan { start, end: start + length as u32 },
                        reach: 0,
                    },
                    Cursor { offset: cursor.offset + length, ..cursor },
                )
            },
        };
        let next = self.skip(after);
        let reach = next.place + next.offset as u32;
        Ok(Some((Lexeme { reach, ..lexeme }, after)))
    }
}

/// Reads a whole template as at places that take every literal and no
/// operator: a scalar that begins with `-` is always read as one. The parse does not use this;
/// it asks the table at each place.
pub fn lex(
    table: &Table,
    grammar: &GrammarCoreV1,
    pieces: &[RuntimeTemplatePiece],
    holes: &[RuntimeTemplateHole],
) -> Result<Vec<Lexeme>, DriverError> {
    let lexer = Lexer::new(table, grammar, pieces, holes)?;
    let mut cursor = lexer.start();
    let mut lexemes = Vec::new();
    while let Some((lexeme, after)) = lexer.next(cursor, &|_| true, &|_| false)? {
        lexemes.push(lexeme);
        cursor = after;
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

#[derive(Clone)]
struct Entry {
    state: StateId,
    span: SourceSpan,
    value: Option<DynamicValue>,
    text: String,
}

/// Whether `lookahead`, read with these states on the stack, is taken: the
/// reductions it sets off end in a shift or in the acceptance of the term.
/// A state that reduces lists every lookahead the reduction has anywhere in
/// the grammar, and some of them are refused once the reduction is made;
/// this follows the reductions to find out. Nothing is built.
fn survives(table: &Table, states: &[StateId], lookahead: Lookahead) -> bool {
    let mut states = states.to_vec();
    loop {
        let Some(&state) = states.last() else {
            return false;
        };
        match table.action(state, lookahead) {
            None => return false,
            Some(Action::Shift(_) | Action::Accept) => return true,
            Some(Action::Reduce(id)) => {
                let Some(rule) = table.rule(id) else {
                    return false;
                };
                if states.len() <= rule.right.len() {
                    return false;
                }
                states.truncate(states.len() - rule.right.len());
                let Some(next) = states
                    .last()
                    .and_then(|under| table.goto(*under, rule.result))
                else {
                    return false;
                };
                states.push(next);
            },
        }
    }
}

/// What may be read next with these states on the stack, in order.
fn expected(table: &Table, states: &[StateId]) -> Vec<Lookahead> {
    let Some(&state) = states.last() else {
        return Vec::new();
    };
    table
        .expected(state)
        .filter(|lookahead| survives(table, states, *lookahead))
        .collect()
}

/// Where a parse stopped.
#[derive(Clone, Debug, PartialEq)]
pub enum Stopped {
    /// The term of the template and the scalars written in it.
    Done(Parsed),
    Refused(DriverError),
    /// A hole with no written sort (`hole` is its number), or a written
    /// scalar (`hole` is `None`), may be read at each of `sorts` here. The
    /// sorts are in the order of `CategoryId`. Go on with [`Parse::choose`].
    Choice {
        hole: Option<u32>,
        at: SourceSpan,
        sorts: Vec<CategoryId>,
    },
}

/// A parse that stops where a symbol has more than one reading, and goes on
/// when one is chosen. A clone is a second parse from the same place.
#[derive(Clone)]
pub struct Parse<'a> {
    table: &'a Table,
    grammar: &'a GrammarCoreV1,
    lexer: &'a Lexer<'a>,
    cursor: Cursor,
    ahead: Option<Option<(Lexeme, Cursor)>>,
    stack: Vec<Entry>,
    at: usize,
    hole_sorts: BTreeMap<u32, CategoryId>,
    literals: Vec<GroundLiteral>,
    variables: BTreeMap<String, moniker::FreeVar<String>>,
    picked: Option<(usize, CategoryId)>,
    /// The symbol, by its place, that was last found to be taken.
    taken: Option<(usize, Lookahead)>,
    waiting: Option<Vec<CategoryId>>,
    ended: bool,
    shifts: u64,
    reductions: u64,
}

impl<'a> Parse<'a> {
    pub fn new(
        table: &'a Table,
        grammar: &'a GrammarCoreV1,
        lexer: &'a Lexer<'a>,
        sort: CategoryId,
    ) -> Result<Self, DriverError> {
        let start = table.start(sort).ok_or(DriverError::NoStart { sort })?;
        Ok(Self {
            table,
            grammar,
            lexer,
            cursor: lexer.start(),
            ahead: None,
            stack: vec![Entry {
                state: start,
                span: SourceSpan { start: 0, end: 0 },
                value: None,
                text: String::new(),
            }],
            at: 0,
            hole_sorts: BTreeMap::new(),
            literals: Vec::new(),
            variables: BTreeMap::new(),
            picked: None,
            taken: None,
            waiting: None,
            ended: false,
            shifts: 0,
            reductions: 0,
        })
    }

    /// The symbols this parse has shifted.
    pub fn shifts(&self) -> u64 {
        self.shifts
    }

    /// The rules this parse has reduced by.
    pub fn reductions(&self) -> u64 {
        self.reductions
    }

    /// Runs to the end of the template, to a refusal, or to a choice.
    pub fn step_to_choice(&mut self) -> Stopped {
        if self.ended {
            return Stopped::Refused(DriverError::Ended);
        }
        if let Some(sorts) = &self.waiting {
            return Stopped::Refused(DriverError::ChoiceWaits { sorts: sorts.clone() });
        }
        let stopped = self.run().unwrap_or_else(Stopped::Refused);
        match &stopped {
            Stopped::Choice { sorts, .. } => self.waiting = Some(sorts.clone()),
            _ => self.ended = true,
        }
        stopped
    }

    /// Reads the symbol the parse stopped at as `sort`. The sort must be one
    /// of those the choice gave.
    pub fn choose(&mut self, sort: CategoryId) -> Result<(), DriverError> {
        let sorts = self.waiting.take().ok_or(DriverError::NoChoice)?;
        if !sorts.contains(&sort) {
            self.waiting = Some(sorts.clone());
            return Err(DriverError::NotOffered { sort, sorts });
        }
        self.picked = Some((self.at, sort));
        Ok(())
    }

    fn variable(&mut self, name: &str) -> moniker::FreeVar<String> {
        self.variables
            .entry(name.to_string())
            .or_insert_with(|| moniker::FreeVar::fresh_named(name.to_string()))
            .clone()
    }

    fn run(&mut self) -> Result<Stopped, DriverError> {
        let (table, grammar, lexer) = (self.table, self.grammar, self.lexer);
        let end = lexer.end();
        let end_span = SourceSpan { start: end, end };
        loop {
            let at = self.at;
            let state = self
                .stack
                .last()
                .ok_or(DriverError::Table("the stack is empty"))?
                .state;
            let stack = &self.stack;
            let states = || stack.iter().map(|entry| entry.state).collect::<Vec<_>>();
            let takes = |form: GroundForm| -> Vec<CategoryId> {
                lexer
                    .grounds()
                    .iter()
                    .filter(|(sort, kind)| {
                        form.may_be(*kind)
                            && table.action(state, Lookahead::Literal(*sort)).is_some()
                    })
                    .map(|(sort, _)| *sort)
                    .collect()
            };
            if self.ahead.is_none() {
                self.ahead =
                    Some(lexer.next(self.cursor, &|form| !takes(form).is_empty(), &|token| {
                        table.action(state, Lookahead::Token(token)).is_some()
                    })?);
            }
            let ahead = self.ahead.clone().flatten();
            let current = ahead.as_ref().map(|(lexeme, _)| lexeme);
            let reach = current.map_or(end, |lexeme| lexeme.reach);
            let mut scalar = None;
            let (lookahead, span) = match current {
                None => (Lookahead::End, end_span),
                Some(lexeme) => match lexeme.kind {
                    LexemeKind::Token(token) => (Lookahead::Token(token), lexeme.span),
                    LexemeKind::Literal(form) => {
                        let kind = ground::kind(form, &lexeme.text)
                            .map_err(|message| DriverError::Literal { at: lexeme.span, message })?;
                        scalar = Some(kind);
                        let sort = match self.picked {
                            Some((position, sort)) if position == at => sort,
                            _ => {
                                let admitted: Vec<CategoryId> = lexer
                                    .grounds()
                                    .iter()
                                    .filter(|(sort, _)| {
                                        table.action(state, Lookahead::Literal(*sort)).is_some()
                                    })
                                    .map(|(sort, _)| *sort)
                                    .collect();
                                let sorts: Vec<CategoryId> = lexer
                                    .grounds()
                                    .iter()
                                    .filter(|(sort, held)| *held == kind && admitted.contains(sort))
                                    .map(|(sort, _)| *sort)
                                    .collect();
                                match sorts.as_slice() {
                                    [] if admitted.is_empty() => {
                                        return Err(DriverError::Syntax {
                                            at: lexeme.span,
                                            expected: expected(table, &states()),
                                        })
                                    },
                                    [] => {
                                        return Err(DriverError::LiteralKind {
                                            at: lexeme.span,
                                            written: kind,
                                            takes: admitted,
                                        })
                                    },
                                    [only] => {
                                        self.picked = Some((at, *only));
                                        *only
                                    },
                                    _ => {
                                        return Ok(Stopped::Choice {
                                            hole: None,
                                            at: lexeme.span,
                                            sorts,
                                        })
                                    },
                                }
                            },
                        };
                        (Lookahead::Literal(sort), lexeme.span)
                    },
                    LexemeKind::Hole { sort: Some(sort), .. } => {
                        (Lookahead::Hole(sort), lexeme.span)
                    },
                    LexemeKind::Hole { id, sort: None } => {
                        let known = self.hole_sorts.get(&id).copied();
                        let on_stack = states();
                        let mut sorts: Vec<CategoryId> = table
                            .holes(state)
                            .filter(|sort| survives(table, &on_stack, Lookahead::Hole(*sort)))
                            .collect();
                        sorts.sort();
                        // A hole that could be read at the reserved
                        // element sort is read at it and not at a sort
                        // the element sort holds: whatever fills the
                        // hole at such a sort is an element. A sort it
                        // does not hold stays a reading of its own.
                        if let Some(element) = grammar
                            .categories
                            .iter()
                            .find(|category| category.name == ELEMENT_SORT)
                            .map(|category| category.id)
                            .filter(|element| sorts.contains(element))
                        {
                            sorts.retain(|sort| {
                                !table.rules.iter().any(|rule| {
                                    matches!(rule.kind, RuleKind::Production(_))
                                        && rule.result == element
                                        && rule.right.as_slice() == [Symbol::Sort(*sort)]
                                })
                            });
                        }
                        let picked = match self.picked {
                            Some((position, sort)) if position == at => Some(sort),
                            _ => None,
                        };
                        let chosen = match (known, picked, sorts.as_slice()) {
                            (Some(known), _, _) if sorts.contains(&known) => Some(known),
                            (None, Some(picked), _) if sorts.contains(&picked) => Some(picked),
                            (None, None, [only]) => Some(*only),
                            _ => None,
                        };
                        match chosen {
                            Some(sort) => (Lookahead::Hole(sort), lexeme.span),
                            None if sorts.is_empty() || known.is_some() || picked.is_some() => {
                                return Err(DriverError::Syntax {
                                    at: lexeme.span,
                                    expected: expected(table, &states()),
                                })
                            },
                            None => {
                                return Ok(Stopped::Choice {
                                    hole: Some(id),
                                    at: lexeme.span,
                                    sorts,
                                })
                            },
                        }
                    },
                },
            };
            // A state that reduces lists a lookahead the place may not take.
            // Find that out before the reduction, so that what is said to
            // be expected is everything the place takes.
            if matches!(table.action(state, lookahead), Some(Action::Reduce(_)))
                && self.taken != Some((at, lookahead))
            {
                let on_stack = states();
                if !survives(table, &on_stack, lookahead) {
                    return Err(DriverError::Syntax {
                        at: span,
                        expected: expected(table, &on_stack),
                    });
                }
                self.taken = Some((at, lookahead));
            }
            match table.action(state, lookahead) {
                None => {
                    return Err(DriverError::Syntax {
                        at: span,
                        expected: expected(table, &states()),
                    })
                },
                Some(Action::Accept) => {
                    let top = self
                        .stack
                        .pop()
                        .ok_or(DriverError::Table("nothing to accept"))?;
                    let term = top
                        .value
                        .ok_or(DriverError::Table("the accepted symbol has no term"))?;
                    return Ok(Stopped::Done(Parsed {
                        term,
                        literals: std::mem::take(&mut self.literals),
                    }));
                },
                Some(Action::Shift(to)) => {
                    let lexeme = current;
                    let value = match (lexeme.map(|lexeme| lexeme.kind), lookahead) {
                        (Some(LexemeKind::Literal(_)), Lookahead::Literal(sort)) => {
                            let kind = scalar.ok_or(DriverError::Table("a literal has no kind"))?;
                            let slot = lexer.first_slot() + self.literals.len() as u32;
                            self.literals.push(GroundLiteral {
                                slot,
                                sort,
                                kind,
                                written: lexeme.map_or_else(String::new, |l| l.text.clone()),
                                span,
                            });
                            Some(DynamicValue::TemplateHole { id: slot, category: sort })
                        },
                        (Some(LexemeKind::Hole { id, .. }), Lookahead::Hole(sort)) => {
                            match self.hole_sorts.insert(id, sort) {
                                Some(first) if first != sort => {
                                    return Err(DriverError::HoleSorts { id, first, second: sort })
                                },
                                _ => {},
                            }
                            Some(DynamicValue::TemplateHole { id, category: sort })
                        },
                        _ => None,
                    };
                    self.shifts += 1;
                    self.stack.push(Entry {
                        state: to,
                        span: SourceSpan { start: span.start, end: reach },
                        value,
                        text: lexeme.map_or_else(String::new, |lexeme| lexeme.text.clone()),
                    });
                    self.at += 1;
                    if let Some((_, after)) = &ahead {
                        self.cursor = *after;
                    }
                    self.ahead = None;
                },
                Some(Action::Reduce(id)) => {
                    let rule = table
                        .rule(id)
                        .ok_or(DriverError::Table("a reduction names no rule"))?;
                    self.reductions += 1;
                    if self.stack.len() <= rule.right.len() {
                        return Err(DriverError::Table("a rule is longer than the stack"));
                    }
                    let popped = self.stack.split_off(self.stack.len() - rule.right.len());
                    let span = match (popped.first(), popped.last()) {
                        (Some(first), Some(last)) => SourceSpan {
                            start: first.span.start,
                            end: last.span.end,
                        },
                        _ => SourceSpan { start: span.start, end: span.start },
                    };
                    let value = match rule.kind {
                        RuleKind::Hole => {
                            popped
                                .into_iter()
                                .next()
                                .and_then(|entry| entry.value)
                                .ok_or(DriverError::Table("a hole rule did not pop a hole"))?
                        },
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
                                variable: self.variable(name),
                            }
                        },
                        RuleKind::Production(id) => {
                            let production = grammar
                                .productions
                                .iter()
                                .find(|production| production.id == id)
                                .ok_or(DriverError::NoProduction { production: id.0 })?;
                            let helper = |symbol: Option<&Symbol>| {
                                matches!(symbol, Some(Symbol::Sort(sort))
                                    if !grammar.categories.iter().any(|category| category.id == *sort))
                            };
                            let mut fields = Vec::new();
                            let mut symbols = rule.right.iter().zip(popped).peekable();
                            for item in &production.syntax {
                                let kind = match item {
                                    SyntaxItem::Collection { kind, .. } => Some(*kind),
                                    SyntaxItem::Separated { source, .. } => match source.as_ref() {
                                        SyntaxItem::Collection { kind, .. } => Some(*kind),
                                        _ => None,
                                    },
                                    _ => None,
                                };
                                if let Some(kind) = kind {
                                    let entries =
                                        if helper(symbols.peek().map(|(symbol, _)| *symbol)) {
                                            let mut value =
                                                symbols.next().and_then(|(_, entry)| entry.value);
                                            match value {
                                                Some(DynamicValue::Sequence(ref mut entries)) => {
                                                    std::mem::take(entries)
                                                },
                                                _ => {
                                                    return Err(DriverError::Table(
                                                        "a collection has no sequence on the stack",
                                                    ))
                                                },
                                            }
                                        } else {
                                            Vec::new()
                                        };
                                    fields.push(DynamicValue::Collection { kind, entries });
                                    continue;
                                }
                                let (symbol, entry) = symbols.next().ok_or(DriverError::Table(
                                    "a rule is shorter than its production",
                                ))?;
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
                                            variable: self.variable(&entry.text),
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
                                            item: "a syntax item that is not a token, a sort, a \
                                                   binder of one name or a collection",
                                        })
                                    },
                                }
                            }
                            if symbols.next().is_some() {
                                return Err(DriverError::Table(
                                    "a rule is longer than its production",
                                ));
                            }
                            if production.classification.grouping {
                                // A grouping production leaves no node:
                                // what it read is its one argument.
                                let mut fields = fields.into_iter();
                                match (fields.next(), fields.next()) {
                                    (Some(argument), None) => argument,
                                    _ => {
                                        return Err(DriverError::Table(
                                            "a grouping production has not one argument",
                                        ))
                                    },
                                }
                            } else {
                                DynamicValue::Term(Box::new(DynamicTerm {
                                    category: rule.result,
                                    constructor: production.constructor,
                                    fields,
                                    span,
                                }))
                            }
                        },
                        RuleKind::Helper(helper) => {
                            let mut values = popped.into_iter().map(|entry| entry.value);
                            let missing =
                                DriverError::Table("a helper rule has no value on the stack");
                            match helper {
                                HELPER_FIRST => DynamicValue::Sequence(vec![values
                                    .next()
                                    .flatten()
                                    .ok_or(missing)?]),
                                HELPER_NEXT => {
                                    let mut first = values.next().flatten();
                                    let Some(DynamicValue::Sequence(ref mut entries)) = first
                                    else {
                                        return Err(missing);
                                    };
                                    let mut entries = std::mem::take(entries);
                                    entries.push(values.nth(1).flatten().ok_or(missing)?);
                                    DynamicValue::Sequence(entries)
                                },
                                HELPER_PAIR => {
                                    let key = values.next().flatten().ok_or(missing.clone())?;
                                    let value = values.nth(1).flatten().ok_or(missing)?;
                                    DynamicValue::Sequence(vec![key, value])
                                },
                                HELPER_WHOLE | HELPER_TRAILING => {
                                    values.next().flatten().ok_or(missing)?
                                },
                                _ => return Err(DriverError::Helper { helper }),
                            }
                        },
                    };
                    let under = self
                        .stack
                        .last()
                        .ok_or(DriverError::Table("the stack is empty"))?
                        .state;
                    let to = table
                        .goto(under, rule.result)
                        .ok_or(DriverError::Table("a reduction has no goto"))?;
                    self.stack.push(Entry {
                        state: to,
                        span,
                        value: Some(value),
                        text: String::new(),
                    });
                },
            }
        }
    }
}

/// Runs the table over the template and builds the term of sort `sort`. A
/// symbol with more than one reading is refused, with the sorts.
pub fn parse(
    table: &Table,
    grammar: &GrammarCoreV1,
    lexer: &Lexer<'_>,
    sort: CategoryId,
) -> Result<Parsed, DriverError> {
    match Parse::new(table, grammar, lexer, sort)?.step_to_choice() {
        Stopped::Done(parsed) => Ok(parsed),
        Stopped::Refused(error) => Err(error),
        Stopped::Choice { hole: Some(id), at, sorts } => {
            Err(DriverError::HoleSort { id, at, sorts })
        },
        Stopped::Choice { hole: None, at, sorts } => Err(DriverError::LiteralSort { at, sorts }),
    }
}

/// Lexes and parses a template at a sort.
pub fn parse_template(
    table: &Table,
    grammar: &GrammarCoreV1,
    sort: CategoryId,
    pieces: &[RuntimeTemplatePiece],
    holes: &[RuntimeTemplateHole],
) -> Result<Parsed, DriverError> {
    let lexer = Lexer::new(table, grammar, pieces, holes)?;
    parse(table, grammar, &lexer, sort)
}
