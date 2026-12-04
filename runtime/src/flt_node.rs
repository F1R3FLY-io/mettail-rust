//! Structural foreign-language templates captured by the host parser.
//!
//! An FLT is not a string interpolation. The capture records an ordered sequence
//! of guest-text spans and typed hole terminals. Guest lexers consume each text
//! span independently and receive holes as synthetic identifier terminals, so a
//! hole cannot join tokens, close a delimiter, or inject guest source.

use crate::{get_or_create_var, OrdVar, Var};
use mettail_grammar_core::{
    structural_flt_bounds, validate_flt_structural, FltHoleRef, FltPieceRef, FltStructuralInput,
};
pub use mettail_grammar_core::{FltHoleId, FltSourceRange, FltTemplateBounds, FltTemplateError};
use moniker::BoundTerm;

/// One declared FLT hole. Repeated occurrences share the same [`FltHoleId`].
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FltHole {
    pub id: FltHoleId,
    pub name: String,
    pub category: Option<String>,
    /// Range of the first occurrence. Later occurrences carry their own range
    /// on [`FltTemplatePiece::Hole`].
    pub first_occurrence: FltSourceRange,
}

/// One element of the structural template, in source order.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FltTemplatePiece {
    /// Exact guest source between holes. It is lexed in isolation, ensuring no
    /// token can span a hole boundary.
    Text { text: String, range: FltSourceRange },
    /// A typed lattice terminal referring to the template telescope.
    Hole { id: FltHoleId, range: FltSourceRange },
}

impl FltTemplatePiece {
    pub const fn range(&self) -> FltSourceRange {
        match self {
            Self::Text { range, .. } | Self::Hole { range, .. } => *range,
        }
    }
}

/// The variance selected by the Rholang use site. Guest text cannot choose it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FltPolarity {
    PositiveConstruction,
    NegativePattern,
}

/// Immutable, context-indexed view staged for the installed-language port.
#[derive(Clone, Copy, Debug)]
pub struct ScopedFltTemplate<'a> {
    pub selector: &'a OrdVar,
    pub selector_name: &'a str,
    pub category: &'a str,
    pub polarity: FltPolarity,
    pub telescope: &'a [FltHole],
    pub pieces: &'a [FltTemplatePiece],
    pub bounds: FltTemplateBounds,
}

/// Native capture of a delimited FLT guest body.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct FltNode {
    /// The lexical Rholang selector. This is closed/opened with the surrounding
    /// receive/new scope, so the surface tag denotes the installed handle bound
    /// at run time rather than an ambient global registry name.
    pub selector: OrdVar,
    /// Original lexical selector spelling. This is diagnostic syntax, never a
    /// registry-global name or an authority token.
    pub selector_name: String,
    /// Explicit result category selected before the guest body delimiter.
    pub category: String,
    pub open_src: String,
    /// Retained only for exact diagnostics and display. Parsing uses `pieces`.
    pub body_src: String,
    pub holes: Vec<FltHole>,
    pub pieces: Vec<FltTemplatePiece>,
    pub close_src: String,
    /// Exact finite structural extent, checked again by [`Self::validate`].
    pub bounds: FltTemplateBounds,
    /// Best available opener position retained for integration diagnostics.
    /// Piece ranges remain exact because they are body-relative.
    pub position: usize,
}

impl std::hash::Hash for FltNode {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        mettail_grammar_core::hash_flt_structural(
            self,
            &self.selector.0,
            self.bounds,
            self.position,
            state,
        );
    }
}

impl FltNode {
    /// Checked constructor for programmatically created, usually hole-free
    /// nodes. Parsed FLTs use [`Self::from_structural_parts`].
    pub fn new(
        selector_name: String,
        category: String,
        body_src: String,
        holes: Vec<FltHole>,
        position: usize,
    ) -> Result<Self, FltTemplateError> {
        let mut pieces = Vec::new();
        let mut cursor = 0usize;
        for hole in &holes {
            if hole.first_occurrence.start > cursor && hole.first_occurrence.start <= body_src.len()
            {
                pieces.push(FltTemplatePiece::Text {
                    text: body_src[cursor..hole.first_occurrence.start].to_string(),
                    range: FltSourceRange::new(cursor, hole.first_occurrence.start),
                });
            }
            pieces.push(FltTemplatePiece::Hole {
                id: hole.id,
                range: hole.first_occurrence,
            });
            cursor = hole.first_occurrence.end.min(body_src.len());
        }
        if cursor < body_src.len() {
            pieces.push(FltTemplatePiece::Text {
                text: body_src[cursor..].to_string(),
                range: FltSourceRange::new(cursor, body_src.len()),
            });
        }
        Self::from_structural_parts(
            selector_name,
            category,
            String::new(),
            body_src,
            holes,
            pieces,
            String::new(),
            position,
        )
    }

    pub fn from_structural_parts(
        selector_name: String,
        category: String,
        open_src: String,
        body_src: String,
        holes: Vec<FltHole>,
        pieces: Vec<FltTemplatePiece>,
        close_src: String,
        position: usize,
    ) -> Result<Self, FltTemplateError> {
        let selector = OrdVar(Var::Free(get_or_create_var(&selector_name)));
        let bounds = structural_bounds(&open_src, &body_src, &holes, &pieces, &close_src)?;
        let node = Self {
            selector,
            selector_name,
            category,
            open_src,
            body_src,
            holes,
            pieces,
            close_src,
            bounds,
            position,
        };
        node.validate()?;
        Ok(node)
    }

    /// Validate telescope identity, occurrence references, and exact-source
    /// reconstruction. The traversal is iterative and bounded by the node size.
    pub fn validate(&self) -> Result<(), FltTemplateError> {
        validate_flt_structural(self, self.bounds)
    }

    pub fn hole(&self, id: FltHoleId) -> Option<&FltHole> {
        self.holes.get(id.0 as usize).filter(|hole| hole.id == id)
    }

    /// Attach host-selected variance without copying or mutating the parsed
    /// structural capture.
    pub fn stage(&self, polarity: FltPolarity) -> ScopedFltTemplate<'_> {
        ScopedFltTemplate {
            selector: &self.selector,
            selector_name: &self.selector_name,
            category: &self.category,
            polarity,
            telescope: &self.holes,
            pieces: &self.pieces,
            bounds: self.bounds,
        }
    }
}

fn structural_bounds(
    open_src: &str,
    body_src: &str,
    holes: &[FltHole],
    pieces: &[FltTemplatePiece],
    close_src: &str,
) -> Result<FltTemplateBounds, FltTemplateError> {
    structural_flt_bounds(
        open_src,
        body_src,
        holes.len(),
        pieces.iter().map(|piece| match piece {
            FltTemplatePiece::Text { text, range } => FltPieceRef::Text { text, range: *range },
            FltTemplatePiece::Hole { id, range } => FltPieceRef::Hole { id: *id, range: *range },
        }),
        close_src,
    )
}

impl FltStructuralInput for FltNode {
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
            id: hole.id,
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
            FltTemplatePiece::Text { text, range } => FltPieceRef::Text {
                text,
                range: FltSourceRange { start: range.start, end: range.end },
            },
            FltTemplatePiece::Hole { id, range } => FltPieceRef::Hole {
                id: *id,
                range: FltSourceRange { start: range.start, end: range.end },
            },
        })
    }
}

impl BoundTerm<String> for FltNode {
    fn term_eq(&self, other: &Self) -> bool {
        self == other
    }

    fn close_term(&mut self, state: moniker::ScopeState, on_free: &impl moniker::OnFreeFn<String>) {
        self.selector.close_term(state, on_free);
    }

    fn open_term(
        &mut self,
        state: moniker::ScopeState,
        on_bound: &impl moniker::OnBoundFn<String>,
    ) {
        self.selector.open_term(state, on_bound);
    }

    fn visit_vars(&self, on_var: &mut impl FnMut(&moniker::Var<String>)) {
        self.selector.visit_vars(on_var);
    }

    fn visit_mut_vars(&mut self, on_var: &mut impl FnMut(&mut moniker::Var<String>)) {
        self.selector.visit_mut_vars(on_var);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Binder, Scope};

    #[test]
    fn selector_closes_and_reopens_with_its_rholang_binder() {
        let selector = get_or_create_var("lambda");
        let node = FltNode::new("lambda".into(), "Term".into(), "x".into(), Vec::new(), 0)
            .expect("valid node");
        assert_eq!(node.selector.0, Var::Free(selector.clone()));

        let scope = Scope::new::<String>(Binder(selector), node);
        assert!(matches!(scope.unsafe_body().selector.0, Var::Bound(_)));

        let (Binder(reopened_binder), reopened_node) = scope.unbind::<String>();
        assert_eq!(reopened_node.selector.0, Var::Free(reopened_binder));
    }

    #[test]
    fn structural_template_validates_and_preserves_repeated_hole_identity() {
        let node = FltNode::from_structural_parts(
            "lam".into(),
            "Term".into(),
            "lam:Term`".into(),
            "App(${f}, ${f})".into(),
            vec![FltHole {
                id: FltHoleId(0),
                name: "f".into(),
                category: None,
                first_occurrence: FltSourceRange::new(4, 8),
            }],
            vec![
                FltTemplatePiece::Text {
                    text: "App(".into(),
                    range: FltSourceRange::new(0, 4),
                },
                FltTemplatePiece::Hole {
                    id: FltHoleId(0),
                    range: FltSourceRange::new(4, 8),
                },
                FltTemplatePiece::Text {
                    text: ", ".into(),
                    range: FltSourceRange::new(8, 10),
                },
                FltTemplatePiece::Hole {
                    id: FltHoleId(0),
                    range: FltSourceRange::new(10, 14),
                },
                FltTemplatePiece::Text {
                    text: ")".into(),
                    range: FltSourceRange::new(14, 15),
                },
            ],
            "`".into(),
            0,
        )
        .expect("valid structural FLT");
        assert_eq!(node.holes.len(), 1);
        assert_eq!(
            node.pieces
                .iter()
                .filter(|piece| matches!(piece, FltTemplatePiece::Hole { .. }))
                .count(),
            2,
        );
        assert_eq!(
            node.bounds,
            FltTemplateBounds {
                source_bytes: 25,
                body_bytes: 15,
                piece_count: 5,
                hole_declarations: 1,
                hole_occurrences: 2,
            },
        );
        assert_eq!(node.holes[0].first_occurrence, FltSourceRange::new(4, 8));

        let construction = node.stage(FltPolarity::PositiveConstruction);
        let pattern = node.stage(FltPolarity::NegativePattern);
        assert_eq!(construction.selector_name, "lam");
        assert_eq!(construction.category, "Term");
        assert_eq!(construction.telescope, pattern.telescope);
        assert_eq!(construction.pieces, pattern.pieces);
        assert_eq!(construction.bounds, pattern.bounds);
        assert_ne!(construction.polarity, pattern.polarity);
    }

    #[test]
    fn text_cannot_impersonate_a_hole_piece() {
        let node = FltNode::from_structural_parts(
            "lam".into(),
            "Term".into(),
            "lam`".into(),
            "${x}".into(),
            Vec::new(),
            vec![FltTemplatePiece::Text {
                text: "${x}".into(),
                range: FltSourceRange::new(0, 4),
            }],
            "`".into(),
            0,
        )
        .expect("text is inert guest text, not a structural hole");
        assert!(node.holes.is_empty());
        assert!(matches!(node.pieces.as_slice(), [FltTemplatePiece::Text { .. }]));
    }

    #[test]
    fn malformed_hole_name_cannot_inject_guest_tokens() {
        let error = FltNode::from_structural_parts(
            "lam".into(),
            "Term".into(),
            "lam`".into(),
            "${x) K}".into(),
            vec![FltHole {
                id: FltHoleId(0),
                name: "x) K".into(),
                category: None,
                first_occurrence: FltSourceRange::new(0, 7),
            }],
            vec![FltTemplatePiece::Hole {
                id: FltHoleId(0),
                range: FltSourceRange::new(0, 7),
            }],
            "`".into(),
            0,
        )
        .expect_err("hole names are terminals, never guest source fragments");
        assert!(matches!(error, FltTemplateError::InvalidHoleName(_)));
    }

    #[test]
    fn telescope_order_and_first_offsets_are_canonical() {
        let error = FltNode::from_structural_parts(
            "lam".into(),
            "Term".into(),
            "lam`".into(),
            "${y}${x}".into(),
            vec![
                FltHole {
                    id: FltHoleId(0),
                    name: "x".into(),
                    category: None,
                    first_occurrence: FltSourceRange::new(4, 8),
                },
                FltHole {
                    id: FltHoleId(1),
                    name: "y".into(),
                    category: None,
                    first_occurrence: FltSourceRange::new(0, 4),
                },
            ],
            vec![
                FltTemplatePiece::Hole {
                    id: FltHoleId(1),
                    range: FltSourceRange::new(0, 4),
                },
                FltTemplatePiece::Hole {
                    id: FltHoleId(0),
                    range: FltSourceRange::new(4, 8),
                },
            ],
            "`".into(),
            0,
        )
        .expect_err("ids follow first occurrence, not declaration order alone");
        assert!(matches!(error, FltTemplateError::NonCanonicalHoleOrder { .. }));
    }
}
