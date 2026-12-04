use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::hash::{Hash, Hasher};

/// Stable telescope index assigned at the first occurrence of a hole name.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FltHoleId(pub u32);

/// Half-open byte range relative to the start of the captured guest body.
///
/// Ranges are provenance only. Runtime guest parsing projects them away and
/// consumes the structural `FltTemplatePiece` payloads.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FltSourceRange {
    pub start: usize,
    pub end: usize,
}

impl FltSourceRange {
    pub const fn new(start: usize, end: usize) -> Self {
        Self { start, end }
    }

    pub fn len(self) -> Option<usize> {
        self.end.checked_sub(self.start)
    }

    pub const fn is_empty(self) -> bool {
        self.start == self.end
    }
}

/// Exact finite extent of one captured template. The values are recomputed by
/// validation and compared with trusted runtime limits before guest parsing.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FltTemplateBounds {
    pub source_bytes: usize,
    pub body_bytes: usize,
    pub piece_count: usize,
    pub hole_declarations: usize,
    pub hole_occurrences: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FltTemplateError {
    EmptySelector,
    InvalidSelector(String),
    EmptyRootCategory,
    InvalidRootCategory(String),
    EmptyHoleName(FltHoleId),
    InvalidHoleName(String),
    InvalidHoleCategory(String),
    UnknownHole(FltHoleId),
    UnusedHole(FltHoleId),
    DuplicateHoleId(FltHoleId),
    ConflictingHoleDeclaration(String),
    NonCanonicalHoleOrder {
        expected: FltHoleId,
        found: FltHoleId,
    },
    WrongFirstOccurrenceRange {
        id: FltHoleId,
        expected: FltSourceRange,
        found: FltSourceRange,
    },
    InvalidPieceRange(FltSourceRange),
    EmptyTextPiece(FltSourceRange),
    NonContiguousPieceRange {
        expected: usize,
        found: usize,
    },
    PieceWidthMismatch {
        range: FltSourceRange,
        bytes: usize,
    },
    WrongBounds {
        expected: FltTemplateBounds,
        found: FltTemplateBounds,
    },
    ExtentOverflow,
    SourceMismatch,
}

impl fmt::Display for FltTemplateError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptySelector => formatter.write_str("FLT selector is empty"),
            Self::InvalidSelector(selector) => {
                write!(formatter, "FLT selector `{selector}` is not a Rholang identifier")
            },
            Self::EmptyRootCategory => formatter.write_str("FLT result category is empty"),
            Self::InvalidRootCategory(category) => write!(
                formatter,
                "FLT result category `{category}` is not a qualified identifier",
            ),
            Self::EmptyHoleName(id) => write!(formatter, "FLT hole {id:?} has an empty name"),
            Self::InvalidHoleName(name) => {
                write!(formatter, "FLT hole name `{name}` is not an identifier")
            },
            Self::InvalidHoleCategory(category) => write!(
                formatter,
                "FLT hole category `{category}` is not a qualified identifier",
            ),
            Self::UnknownHole(id) => write!(formatter, "FLT template refers to unknown hole {id:?}"),
            Self::UnusedHole(id) => write!(formatter, "FLT hole {id:?} has no occurrence"),
            Self::DuplicateHoleId(id) => write!(formatter, "FLT hole id {id:?} is duplicated"),
            Self::ConflictingHoleDeclaration(name) => {
                write!(formatter, "FLT hole `{name}` has conflicting declarations")
            },
            Self::NonCanonicalHoleOrder { expected, found } => write!(
                formatter,
                "FLT hole ids are not first-occurrence ordered: expected {expected:?}, found {found:?}",
            ),
            Self::WrongFirstOccurrenceRange { id, expected, found } => write!(
                formatter,
                "FLT hole {id:?} has first range {found:?}, expected {expected:?}",
            ),
            Self::InvalidPieceRange(range) => {
                write!(formatter, "FLT piece has invalid source range {range:?}")
            },
            Self::EmptyTextPiece(range) => {
                write!(formatter, "FLT text piece at {range:?} is empty")
            },
            Self::NonContiguousPieceRange { expected, found } => write!(
                formatter,
                "FLT piece range starts at {found}, expected contiguous byte {expected}",
            ),
            Self::PieceWidthMismatch { range, bytes } => write!(
                formatter,
                "FLT piece range {range:?} does not have payload width {bytes}",
            ),
            Self::WrongBounds { expected, found } => write!(
                formatter,
                "FLT extent {found:?} does not match structural extent {expected:?}",
            ),
            Self::ExtentOverflow => formatter.write_str("FLT structural extent overflowed usize"),
            Self::SourceMismatch => formatter.write_str(
                "FLT structural pieces do not reconstruct the captured guest source",
            ),
        }
    }
}

impl std::error::Error for FltTemplateError {}

#[derive(Clone, Copy, Hash)]
pub struct FltHoleRef<'a> {
    pub id: FltHoleId,
    pub name: &'a str,
    pub category: Option<&'a str>,
    pub first_occurrence: FltSourceRange,
}

#[derive(Clone, Copy, Hash)]
pub enum FltPieceRef<'a> {
    Text { text: &'a str, range: FltSourceRange },
    Hole { id: FltHoleId, range: FltSourceRange },
}

impl FltPieceRef<'_> {
    pub const fn range(self) -> FltSourceRange {
        match self {
            Self::Text { range, .. } | Self::Hole { range, .. } => range,
        }
    }
}

pub trait FltStructuralInput {
    fn selector_name(&self) -> &str;
    fn category(&self) -> &str;
    fn open_src(&self) -> &str;
    fn body_src(&self) -> &str;
    fn close_src(&self) -> &str;
    fn holes(&self) -> impl ExactSizeIterator<Item = FltHoleRef<'_>>;
    fn pieces(&self) -> impl ExactSizeIterator<Item = FltPieceRef<'_>>;
}

pub fn hash_flt_structural<N: Hash, H: Hasher>(
    input: &impl FltStructuralInput,
    selector: &moniker::Var<N>,
    bounds: FltTemplateBounds,
    position: usize,
    state: &mut H,
) {
    selector.hash(state);
    input.selector_name().hash(state);
    input.category().hash(state);
    input.open_src().hash(state);
    input.body_src().hash(state);
    let holes = input.holes();
    holes.len().hash(state);
    for hole in holes {
        hole.hash(state);
    }
    let pieces = input.pieces();
    pieces.len().hash(state);
    for piece in pieces {
        piece.hash(state);
    }
    input.close_src().hash(state);
    bounds.hash(state);
    position.hash(state);
}

pub fn structural_flt_bounds<'a>(
    open_src: &str,
    body_src: &str,
    hole_declarations: usize,
    pieces: impl ExactSizeIterator<Item = FltPieceRef<'a>>,
    close_src: &str,
) -> Result<FltTemplateBounds, FltTemplateError> {
    let source_bytes = open_src
        .len()
        .checked_add(body_src.len())
        .and_then(|bytes| bytes.checked_add(close_src.len()))
        .ok_or(FltTemplateError::ExtentOverflow)?;
    let piece_count = pieces.len();
    let hole_occurrences = pieces
        .filter(|piece| matches!(piece, FltPieceRef::Hole { .. }))
        .count();
    Ok(FltTemplateBounds {
        source_bytes,
        body_bytes: body_src.len(),
        piece_count,
        hole_declarations,
        hole_occurrences,
    })
}

pub fn validate_flt_structural(
    input: &impl FltStructuralInput,
    bounds: FltTemplateBounds,
) -> Result<(), FltTemplateError> {
    if input.selector_name().is_empty() {
        return Err(FltTemplateError::EmptySelector);
    }
    if !valid_identifier(input.selector_name(), false) {
        return Err(FltTemplateError::InvalidSelector(input.selector_name().to_owned()));
    }
    if input.category().is_empty() {
        return Err(FltTemplateError::EmptyRootCategory);
    }
    if !valid_identifier(input.category(), true) {
        return Err(FltTemplateError::InvalidRootCategory(input.category().to_owned()));
    }
    let mut by_id = BTreeMap::new();
    let mut by_name: BTreeMap<&str, (FltHoleId, Option<&str>)> = BTreeMap::new();
    for (index, hole) in input.holes().enumerate() {
        let expected = FltHoleId(u32::try_from(index).unwrap_or(u32::MAX));
        if hole.id != expected {
            return Err(FltTemplateError::NonCanonicalHoleOrder { expected, found: hole.id });
        }
        if hole.name.is_empty() {
            return Err(FltTemplateError::EmptyHoleName(hole.id));
        }
        if !valid_identifier(&hole.name, false) {
            return Err(FltTemplateError::InvalidHoleName(hole.name.to_owned()));
        }
        if let Some(category) = hole.category {
            if !valid_identifier(category, true) {
                return Err(FltTemplateError::InvalidHoleCategory(category.to_owned()));
            }
        }
        if by_id.insert(hole.id, hole).is_some() {
            return Err(FltTemplateError::DuplicateHoleId(hole.id));
        }
        if let Some((prior_id, prior_category)) = by_name.get(hole.name) {
            if *prior_id != hole.id || *prior_category != hole.category {
                return Err(FltTemplateError::ConflictingHoleDeclaration(hole.name.to_owned()));
            }
        } else {
            by_name.insert(hole.name, (hole.id, hole.category));
        }
    }

    let mut occurred = BTreeSet::new();
    let mut cursor = 0usize;
    for piece in input.pieces() {
        let range = piece.range();
        if range.end < range.start || range.end > input.body_src().len() {
            return Err(FltTemplateError::InvalidPieceRange(range));
        }
        if range.start != cursor {
            return Err(FltTemplateError::NonContiguousPieceRange {
                expected: cursor,
                found: range.start,
            });
        }
        match piece {
            FltPieceRef::Text { text, range } => {
                if text.is_empty() {
                    return Err(FltTemplateError::EmptyTextPiece(range));
                }
                if range.len() != Some(text.len()) {
                    return Err(FltTemplateError::PieceWidthMismatch { range, bytes: text.len() });
                }
                if input.body_src().get(range.start..range.end) != Some(text) {
                    return Err(FltTemplateError::SourceMismatch);
                }
            },
            FltPieceRef::Hole { id, range } => {
                let hole = by_id.get(&id).ok_or(FltTemplateError::UnknownHole(id))?;
                if occurred.insert(id) {
                    let expected = FltHoleId(u32::try_from(occurred.len() - 1).unwrap_or(u32::MAX));
                    if id != expected {
                        return Err(FltTemplateError::NonCanonicalHoleOrder {
                            expected,
                            found: id,
                        });
                    }
                    if hole.first_occurrence != range {
                        return Err(FltTemplateError::WrongFirstOccurrenceRange {
                            id,
                            expected: range,
                            found: hole.first_occurrence,
                        });
                    }
                }
                let mut syntax = String::with_capacity(
                    3 + hole.name.len()
                        + hole
                            .category
                            .as_ref()
                            .map_or(0, |category| 1 + category.len()),
                );
                syntax.push_str("${");
                syntax.push_str(&hole.name);
                if let Some(category) = hole.category {
                    syntax.push(':');
                    syntax.push_str(category);
                }
                syntax.push('}');
                if range.len() != Some(syntax.len()) {
                    return Err(FltTemplateError::PieceWidthMismatch {
                        range,
                        bytes: syntax.len(),
                    });
                }
                if input.body_src().get(range.start..range.end) != Some(syntax.as_str()) {
                    return Err(FltTemplateError::SourceMismatch);
                }
            },
        }
        cursor = range.end;
    }
    if cursor != input.body_src().len() {
        return Err(FltTemplateError::SourceMismatch);
    }
    if occurred.len() != input.holes().len() {
        let unused = input
            .holes()
            .find(|hole| !occurred.contains(&hole.id))
            .expect("different cardinalities imply an unused declaration");
        return Err(FltTemplateError::UnusedHole(unused.id));
    }
    let expected = structural_flt_bounds(
        input.open_src(),
        input.body_src(),
        input.holes().len(),
        input.pieces(),
        input.close_src(),
    )?;
    if bounds != expected {
        return Err(FltTemplateError::WrongBounds { expected, found: bounds });
    }
    Ok(())
}

fn valid_identifier(value: &str, allow_dot: bool) -> bool {
    let mut parts = value.split('.');
    let valid_part = |part: &str| {
        let mut chars = part.chars();
        matches!(chars.next(), Some('a'..='z' | 'A'..='Z' | '_'))
            && chars.all(|character| matches!(character, 'a'..='z' | 'A'..='Z' | '0'..='9' | '_'))
    };
    valid_part(parts.next().unwrap_or(""))
        && (allow_dot || parts.clone().next().is_none())
        && parts.all(valid_part)
}

impl FltStructuralInput for crate::GuestBodyData {
    fn selector_name(&self) -> &str {
        &self.selector_name
    }
    fn category(&self) -> &str {
        &self.category
    }
    fn open_src(&self) -> &str {
        &self.open_src
    }
    fn body_src(&self) -> &str {
        &self.body_src
    }
    fn close_src(&self) -> &str {
        &self.close_src
    }

    fn holes(&self) -> impl ExactSizeIterator<Item = FltHoleRef<'_>> {
        self.holes.iter().map(|hole| FltHoleRef {
            id: FltHoleId(hole.id),
            name: &hole.name,
            category: hole.category.as_deref(),
            first_occurrence: FltSourceRange {
                start: hole.first_occurrence.start,
                end: hole.first_occurrence.end,
            },
        })
    }

    fn pieces(&self) -> impl ExactSizeIterator<Item = FltPieceRef<'_>> {
        self.pieces.iter().map(|piece| match piece {
            crate::GuestBodyPiece::Text { text, range } => FltPieceRef::Text {
                text,
                range: FltSourceRange { start: range.start, end: range.end },
            },
            crate::GuestBodyPiece::Hole { id, range } => FltPieceRef::Hole {
                id: FltHoleId(*id),
                range: FltSourceRange { start: range.start, end: range.end },
            },
        })
    }
}
