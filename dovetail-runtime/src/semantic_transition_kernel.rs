//! Runtime execution boundary for verified GSLT semantic images.
//!
//! This module restores the compiler-produced positional pattern quotient and
//! source-exact generalized rules into one bounded Horn/WPDA evaluator. It
//! does not rebuild source syntax, parse text, or introduce a second semantic
//! evaluator.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use dovetail::egraph::{EClassId, EGraph, EGraphConfig, ENode};
use dovetail::hash::HashMap;
use dovetail::key::{ContentKey, FramedSemanticOperator, SemanticHash};
use dovetail::rules::Subst;
use dovetail::set_automaton::{
    FlatAutomatonEntryImage, FlatAutomatonImage, FlatAutomatonInvocationImage,
    FlatAutomatonNodeImage, FlatAutomatonRestoreError, FlatAutomatonStateImage, PatternId,
    SetAutomaton, SetAutomatonSearchStop, SetAutomatonStats,
};
use mettail_grammar_core::{
    AccountedTheoryFingerprintError, CheckedScalarProjectionV1, CollectionKind, LanguageRight,
    LanguageRights, PathMapModeV1, ProjectedTheorySemanticImageV1, ProjectionDirectionV1,
    ProjectionRelationBodyImageV1, SemanticEffectClassV1, SemanticNormalizationBranchingV1,
    SourceSemanticFieldKind, StoredLayoutOrigin, StoredPayloadAtom, StoredPayloadRole,
    StoredPayloadTag, TheoryActionExecutionImageV1, TheoryActionId, TheoryConstructorId,
    TheoryConstructorImageV1, TheoryEffectId, TheoryImageError, TheoryImageIntrinsicV1,
    TheoryImageOperatorV1, TheoryImageTermFormV1, TheoryJudgmentId,
    TheoryJudgmentPatternAutomatonV1, TheoryJudgmentRuleProgramId, TheoryLimitsV1,
    TheoryLiteralCarrierV1, TheoryLiteralV1, TheoryPatternAutomatonV1, TheoryPatternStateFormV1,
    TheoryPatternStateId, TheoryPatternStateV1, TheoryResourceProfileV1, TheoryRuleDispositionV1,
    TheoryRuleOriginV1, TheoryRuleProgramId, TheoryRuleProgramV1, TheorySemanticImageV1,
    TheorySortId, TheorySortKindImageV1, TheoryVariableId, VerifiedCostImageV1,
    VerifiedProjectedImageV1, PROJECTED_THEORY_IMAGE_ABI_V1,
};

const THEORY_OPERATOR_DISCRIMINANT: u32 = u32::MAX;
const THEORY_OPERATOR_DOMAIN: &[u8] = b"mettail-theory-machine-operator/1";
const THEORY_PATHMAP_MODE_DOMAIN: &[u8] = b"mettail-theory-pathmap-mode/1";
const THEORY_STORED_FIELD_DOMAIN: &[u8] = b"mettail-theory-stored-field/1";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StoredFieldHead {
    Scope {
        sort: TheorySortId,
        multiple: bool,
        arity: u32,
    },
    Bound {
        sort: TheorySortId,
        depth: u32,
        slot: u32,
    },
    Free {
        sort: TheorySortId,
    },
    Outer {
        sort: TheorySortId,
        layout: u32,
    },
    Optional {
        present: bool,
    },
    Payload(StoredPayloadTag),
    Collection {
        sort: TheorySortId,
        element: TheorySortId,
        kind: CollectionKind,
    },
    Product {
        sort: TheorySortId,
    },
    PathMapMode {
        sort: TheorySortId,
        mode: PathMapModeV1,
    },
}

impl StoredFieldHead {
    pub fn decode(operator: &FramedSemanticOperator, child_count: usize) -> Option<Self> {
        if let Some(exact) = exact_theory_operator_bytes(operator) {
            return match exact {
                [3, payload @ ..] if payload.len() == 9 => Some(Self::Collection {
                    sort: TheorySortId(read_u32(&payload[..4])),
                    element: TheorySortId(read_u32(&payload[4..8])),
                    kind: decode_runtime_collection_kind(payload[8]).ok()?,
                }),
                [4, payload @ ..] if payload.len() == 4 => {
                    Some(Self::Product { sort: TheorySortId(read_u32(payload)) })
                },
                _ => None,
            };
        }
        let segments = operator.payload_segments();
        if child_count == 0 && segments.len() == 3 && segments[1].len() == 4 {
            let sort = TheorySortId(read_u32(&segments[1]));
            if let Some(mode) = exact_theory_pathmap_mode(operator, sort) {
                return Some(Self::PathMapMode { sort, mode });
            }
        }

        if operator.stable_discriminant() != THEORY_OPERATOR_DISCRIMINANT
            || segments.len() != 2
            || segments[0].as_slice() != THEORY_STORED_FIELD_DOMAIN
        {
            return None;
        }
        let payload = segments[1].as_slice();
        match payload.first()? {
            0 if payload.len() == 10 && child_count == 1 && payload[5] <= 1 => Some(Self::Scope {
                sort: TheorySortId(read_u32(&payload[1..5])),
                multiple: payload[5] == 1,
                arity: read_u32(&payload[6..10]),
            }),
            1 if payload.len() == 13 && child_count == 0 => Some(Self::Bound {
                sort: TheorySortId(read_u32(&payload[1..5])),
                depth: read_u32(&payload[5..9]),
                slot: read_u32(&payload[9..13]),
            }),
            2 if payload.len() == 9 => Some(Self::Outer {
                sort: TheorySortId(read_u32(&payload[1..5])),
                layout: read_u32(&payload[5..9]),
            }),
            3 if payload.len() == 2
                && payload[1] <= 1
                && child_count == usize::from(payload[1]) =>
            {
                Some(Self::Optional { present: payload[1] == 1 })
            },
            4 if payload.len() == 2 => {
                let tag = StoredPayloadTag::from_code(payload[1])?;
                tag.fixed_width()
                    .is_none_or(|width| width == child_count)
                    .then_some(Self::Payload(tag))
            },
            6 if payload.len() == 5 && child_count == 2 => Some(Self::Free {
                sort: TheorySortId(read_u32(&payload[1..5])),
            }),
            _ => None,
        }
    }

    fn payload_bytes(self) -> usize {
        match self {
            Self::Scope { .. } => 10,
            Self::Bound { .. } => 13,
            Self::Free { .. } => 5,
            Self::Outer { .. } => 9,
            Self::Optional { .. } | Self::Payload(_) => 2,
            Self::Collection { .. } => 10,
            Self::Product { .. } => 5,
            Self::PathMapMode { .. } => 5,
        }
    }

    pub fn framed_bytes(self) -> usize {
        self.payload_bytes()
            + match self {
                Self::Collection { .. } | Self::Product { .. } => THEORY_OPERATOR_DOMAIN.len() + 28,
                Self::PathMapMode { .. } => THEORY_PATHMAP_MODE_DOMAIN.len() + 36,
                _ => THEORY_STORED_FIELD_DOMAIN.len() + 28,
            }
    }

    pub fn fresh_node_payload_bytes(
        self,
        degree: usize,
    ) -> Result<usize, SemanticMatchUndetermined> {
        fresh_framed_node_payload_bytes(self.framed_bytes(), degree)
    }

    pub fn encode(self) -> Result<FramedSemanticOperator, SemanticMatchUndetermined> {
        match self {
            Self::Collection { sort, element, kind } => {
                let operator = TheoryImageOperatorV1::Collection { sort, element, kind };
                return TheoryPositionalNativeEncoding::new(&operator)?
                    .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?
                    .encode();
            },
            Self::Product { sort } => {
                let operator = TheoryImageOperatorV1::Product { sort };
                return TheoryPositionalNativeEncoding::new(&operator)?
                    .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?
                    .encode();
            },
            Self::PathMapMode { sort, mode } => {
                return try_theory_pathmap_mode_to_machine(sort, mode)
            },
            _ => {},
        }
        let mut exact = Vec::new();
        exact
            .try_reserve_exact(self.payload_bytes())
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        let mut domain = Vec::new();
        domain
            .try_reserve_exact(THEORY_STORED_FIELD_DOMAIN.len())
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        let mut segments = Vec::new();
        segments
            .try_reserve_exact(2)
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        match self {
            Self::Scope { sort, multiple, arity } => {
                exact.push(0);
                exact.extend_from_slice(&sort.0.to_le_bytes());
                exact.push(u8::from(multiple));
                exact.extend_from_slice(&arity.to_le_bytes());
            },
            Self::Bound { sort, depth, slot } => {
                exact.push(1);
                exact.extend_from_slice(&sort.0.to_le_bytes());
                exact.extend_from_slice(&depth.to_le_bytes());
                exact.extend_from_slice(&slot.to_le_bytes());
            },
            Self::Outer { sort, layout } => {
                exact.push(2);
                exact.extend_from_slice(&sort.0.to_le_bytes());
                exact.extend_from_slice(&layout.to_le_bytes());
            },
            Self::Free { sort } => {
                exact.push(6);
                exact.extend_from_slice(&sort.0.to_le_bytes());
            },
            Self::Optional { present } => exact.extend_from_slice(&[3, u8::from(present)]),
            Self::Payload(tag) => exact.extend_from_slice(&[4, tag as u8]),
            Self::Collection { .. } | Self::Product { .. } | Self::PathMapMode { .. } => {
                unreachable!()
            },
        }
        domain.extend_from_slice(THEORY_STORED_FIELD_DOMAIN);
        segments.push(domain);
        segments.push(exact);
        Ok(FramedSemanticOperator::new(THEORY_OPERATOR_DISCRIMINANT, segments))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum StoredFieldObligation {
    Nominal(TheorySortId),
    Field { layout: u32, slot: u32, value: bool },
    Scope(TheorySortId),
    Collection(TheorySortId, CollectionKind),
    Payload(StoredPayloadRole),
}

pub fn stored_field_value_obligation(
    image: &TheorySemanticImageV1,
    layout: u32,
    slot: u32,
) -> Result<StoredFieldObligation, SemanticMatchUndetermined> {
    let field = image
        .stored_layouts
        .get(layout as usize)
        .and_then(|row| row.fields.get(slot as usize))
        .filter(|field| field.slot == slot)
        .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
    let nominal = || {
        field
            .nominal_sort
            .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)
    };
    Ok(match field.shape.kind {
        SourceSemanticFieldKind::Term(_) => StoredFieldObligation::Nominal(nominal()?),
        SourceSemanticFieldKind::Collection { kind, .. } => {
            StoredFieldObligation::Collection(nominal()?, kind)
        },
        SourceSemanticFieldKind::Scope { .. } => StoredFieldObligation::Scope(nominal()?),
        SourceSemanticFieldKind::Text => match field.nominal_sort {
            Some(sort) => StoredFieldObligation::Nominal(sort),
            None => {
                StoredFieldObligation::Payload(StoredPayloadRole::Value(StoredPayloadAtom::Text))
            },
        },
        SourceSemanticFieldKind::GuestBody => {
            if field.nominal_sort.is_some() || field.argument_ordinal.is_some() {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            }
            StoredFieldObligation::Payload(StoredPayloadRole::Value(StoredPayloadAtom::Guest))
        },
        SourceSemanticFieldKind::Predicate => {
            if !matches!(runtime_sort_kind(image, nominal()?)?, TheorySortKindImageV1::Opaque { abi } if abi == "mettail:guard-value/1")
            {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            }
            StoredFieldObligation::Payload(StoredPayloadRole::Value(StoredPayloadAtom::Predicate))
        },
    })
}

pub fn stored_scalar_matches(role: StoredPayloadRole, value: RuntimeLiteralRef<'_>) -> bool {
    use StoredPayloadAtom as A;
    use StoredPayloadRole as R;
    match (role, value) {
        (R::Value(A::Text), RuntimeLiteralRef::String(_))
        | (R::Value(A::Boolean), RuntimeLiteralRef::Boolean(_)) => true,
        (R::Value(A::U32), RuntimeLiteralRef::Integer(value)) => u32::try_from(value).is_ok(),
        (R::Value(A::U64), RuntimeLiteralRef::Integer(value)) => u64::try_from(value).is_ok(),
        (R::Value(A::Usize), RuntimeLiteralRef::Integer(value)) => usize::try_from(value).is_ok(),
        (R::Value(A::I64), RuntimeLiteralRef::Integer(value)) => i64::try_from(value).is_ok(),
        _ => false,
    }
}

fn stored_scalar_content_bytes(
    value: &TheoryLiteralV1,
) -> Result<usize, SemanticMatchUndetermined> {
    match value {
        TheoryLiteralV1::String(text) => text
            .len()
            .checked_add(9)
            .ok_or(SemanticMatchUndetermined::InputLimitExceeded),
        TheoryLiteralV1::Integer(_) => Ok(17),
        TheoryLiteralV1::Boolean(_) => Ok(2),
        _ => Err(SemanticMatchUndetermined::InvalidImageEvidence),
    }
}

pub fn stored_scalar_node_payload_bytes(
    value: &TheoryLiteralV1,
) -> Result<usize, SemanticMatchUndetermined> {
    let framed = stored_scalar_content_bytes(value)?
        .checked_add(THEORY_STORED_FIELD_DOMAIN.len() + 29)
        .ok_or(SemanticMatchUndetermined::InputLimitExceeded)?;
    fresh_framed_node_payload_bytes(framed, 0)
}

pub fn encode_stored_scalar(
    value: &TheoryLiteralV1,
) -> Result<FramedSemanticOperator, SemanticMatchUndetermined> {
    let size = stored_scalar_content_bytes(value)?
        .checked_add(1)
        .ok_or(SemanticMatchUndetermined::InputLimitExceeded)?;
    let mut exact = Vec::new();
    exact
        .try_reserve_exact(size)
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    exact.push(5);
    value.write_content(&mut exact);
    let mut domain = Vec::new();
    domain
        .try_reserve_exact(THEORY_STORED_FIELD_DOMAIN.len())
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    domain.extend_from_slice(THEORY_STORED_FIELD_DOMAIN);
    let mut segments = Vec::new();
    segments
        .try_reserve_exact(2)
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    segments.push(domain);
    segments.push(exact);
    Ok(FramedSemanticOperator::new(THEORY_OPERATOR_DISCRIMINANT, segments))
}

pub fn stored_scalar_view<'a, C: FnMut() -> bool>(
    operator: &'a FramedSemanticOperator,
    work: &mut u64,
    work_limit: u64,
    is_cancelled: &mut C,
) -> Result<Option<RuntimeLiteralRef<'a>>, SemanticMatchUndetermined> {
    charge_work(work, work_limit, is_cancelled)?;
    let segments = operator.payload_segments();
    if operator.stable_discriminant() != THEORY_OPERATOR_DISCRIMINANT
        || segments.len() != 2
        || segments[0].as_slice() != THEORY_STORED_FIELD_DOMAIN
        || segments[1].first() != Some(&5)
    {
        return Ok(None);
    }
    let payload = &segments[1][1..];
    let carrier = match payload.first() {
        Some(0) => TheoryLiteralCarrierV1::String,
        Some(2) => TheoryLiteralCarrierV1::Integer,
        Some(4) => TheoryLiteralCarrierV1::Boolean,
        _ => return Err(SemanticMatchUndetermined::InvalidImageEvidence),
    };
    runtime_literal_payload_ref(payload, &carrier, work, work_limit, is_cancelled)
}

fn fresh_framed_node_payload_bytes(
    framed_bytes: usize,
    degree: usize,
) -> Result<usize, SemanticMatchUndetermined> {
    let coordinates = degree
        .checked_mul(4)
        .ok_or(SemanticMatchUndetermined::InputLimitExceeded)?;
    let node = framed_bytes
        .checked_add(coordinates)
        .ok_or(SemanticMatchUndetermined::InputLimitExceeded)?;
    degree
        .checked_add(4)
        .and_then(|copies| copies.checked_mul(node))
        .and_then(|bytes| bytes.checked_add(coordinates))
        .and_then(|bytes| bytes.checked_add(13))
        .ok_or(SemanticMatchUndetermined::InputLimitExceeded)
}

mod equation_section;
pub use equation_section::{
    EquationSectionCarrierAdmission, EquationSectionFailure, EquationSectionFailureKind,
    EquationSectionLimits, EquationSectionPhaseReport, EquationSectionReport,
    SourceEquationSection, VerifiedEquationSectionCarrier,
};
mod graph_selection;
mod scope_bridge;

/// Inject one closed theory-image operator into the shared semantic-machine
/// carrier.  The stable discriminant selects the theory namespace and the two
/// framed payload segments retain the domain and the operator's complete exact
/// content, so no finite digest becomes semantic identity.
pub fn theory_operator_to_machine(operator: &TheoryImageOperatorV1) -> FramedSemanticOperator {
    if let TheoryImageOperatorV1::PathMapMode { sort, mode } = operator {
        return theory_pathmap_mode_to_machine(*sort, *mode);
    }
    let mut exact = Vec::new();
    operator.write_content(&mut exact);
    FramedSemanticOperator::new(
        THEORY_OPERATOR_DISCRIMINANT,
        vec![THEORY_OPERATOR_DOMAIN.to_vec(), exact],
    )
}

/// Allocation-free sizing for the existing positional/native machine encoding.
///
/// The borrowed operator cannot change between planning and encoding. A caller
/// must reserve its operation's cumulative work/payload allowance before calling
/// [`Self::encode`]. This plan grants no authority and does not validate a sort or
/// constructor signature; those come from the admitted image and typed adapter.
pub struct TheoryPositionalNativeEncoding<'a> {
    operator: &'a TheoryImageOperatorV1,
    inner_bytes: usize,
    framed_bytes: usize,
}

impl<'a> TheoryPositionalNativeEncoding<'a> {
    /// `None` denotes a form outside this adapter boundary, not an invalid theory.
    pub fn new(
        operator: &'a TheoryImageOperatorV1,
    ) -> Result<Option<Self>, SemanticMatchUndetermined> {
        let inner_bytes = match operator {
            TheoryImageOperatorV1::Constructor(_) | TheoryImageOperatorV1::Product { .. } => 5,
            TheoryImageOperatorV1::Collection { .. } => 10,
            TheoryImageOperatorV1::Literal {
                value: TheoryLiteralV1::String(value), ..
            } => value
                .len()
                .checked_add(14)
                .ok_or(SemanticMatchUndetermined::InputLimitExceeded)?,
            TheoryImageOperatorV1::Literal { value: TheoryLiteralV1::Integer(_), .. } => 22,
            TheoryImageOperatorV1::Literal {
                value: TheoryLiteralV1::BigInt(bytes), ..
            } => bytes
                .len()
                .checked_add(14)
                .ok_or(SemanticMatchUndetermined::InputLimitExceeded)?,
            TheoryImageOperatorV1::Literal {
                value: TheoryLiteralV1::BigRat { numerator, denominator },
                ..
            } => numerator
                .len()
                .checked_add(denominator.len())
                .and_then(|length| length.checked_add(22))
                .ok_or(SemanticMatchUndetermined::InputLimitExceeded)?,
            TheoryImageOperatorV1::Literal {
                value: TheoryLiteralV1::FixedPoint { unscaled, .. },
                ..
            } => unscaled
                .len()
                .checked_add(18)
                .ok_or(SemanticMatchUndetermined::InputLimitExceeded)?,
            TheoryImageOperatorV1::Literal { value: TheoryLiteralV1::Boolean(_), .. } => 7,
            TheoryImageOperatorV1::Literal { value: TheoryLiteralV1::Bytes(bytes), .. } => bytes
                .len()
                .checked_add(14)
                .ok_or(SemanticMatchUndetermined::InputLimitExceeded)?,
            TheoryImageOperatorV1::Literal { value: TheoryLiteralV1::FloatBits(_), .. } => 14,
            TheoryImageOperatorV1::Literal { value: TheoryLiteralV1::Unit, .. } => 6,
            _ => return Ok(None),
        };
        // The discriminant is also length-framed: 8 + 4, plus two 8-byte
        // payload frames. Keep the sole byte writer below unchanged.
        let framed_bytes = inner_bytes
            .checked_add(THEORY_OPERATOR_DOMAIN.len())
            .and_then(|bytes| bytes.checked_add(28))
            .ok_or(SemanticMatchUndetermined::InputLimitExceeded)?;
        Ok(Some(Self { operator, inner_bytes, framed_bytes }))
    }

    /// Complete exact operator-key length, including all three length frames.
    pub fn framed_bytes(&self) -> usize {
        self.framed_bytes
    }

    /// Conservative logical payload for one fresh `try_add_with_budget` call,
    /// including the caller's node and discarded copies. Child occurrences are
    /// counted separately even when they refer to the same class.
    ///
    /// The existing path clones twice during canonicalization, once into the
    /// class, and once per parent record: with the caller this is `degree + 4`
    /// node payloads. Extra coordinates cover parent IDs, union-find parent/rank,
    /// class key and memo value. Container headers, hash control storage,
    /// capacity growth and allocator overhead are not RSS-accounted here.
    /// Duplicates may conservatively pay this reservation, but must still use
    /// the existing duplicate-before-node-limit insertion decision.
    pub fn fresh_node_payload_bytes(
        &self,
        degree: usize,
    ) -> Result<usize, SemanticMatchUndetermined> {
        fresh_framed_node_payload_bytes(self.framed_bytes, degree)
    }

    /// Materialize using the original encoder after the caller's reservation.
    /// All three Vec capacities are requested before the byte writer runs.
    pub fn encode(self) -> Result<FramedSemanticOperator, SemanticMatchUndetermined> {
        let mut exact = Vec::new();
        exact
            .try_reserve_exact(self.inner_bytes)
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        let mut domain = Vec::new();
        domain
            .try_reserve_exact(THEORY_OPERATOR_DOMAIN.len())
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        let mut segments = Vec::new();
        segments
            .try_reserve_exact(2)
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        self.operator.write_content(&mut exact);
        debug_assert_eq!(exact.len(), self.inner_bytes);
        domain.extend_from_slice(THEORY_OPERATOR_DOMAIN);
        segments.push(domain);
        segments.push(exact);
        Ok(FramedSemanticOperator::new(THEORY_OPERATOR_DISCRIMINANT, segments))
    }
}

fn theory_pathmap_mode_to_machine(
    sort: TheorySortId,
    mode: PathMapModeV1,
) -> FramedSemanticOperator {
    try_theory_pathmap_mode_to_machine(sort, mode).expect("pathmap mode allocation")
}

fn try_theory_pathmap_mode_to_machine(
    sort: TheorySortId,
    mode: PathMapModeV1,
) -> Result<FramedSemanticOperator, SemanticMatchUndetermined> {
    let mut segments = Vec::new();
    segments
        .try_reserve_exact(3)
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    let mut domain = Vec::new();
    domain
        .try_reserve_exact(THEORY_PATHMAP_MODE_DOMAIN.len())
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    domain.extend_from_slice(THEORY_PATHMAP_MODE_DOMAIN);
    let mut sort_bytes = Vec::new();
    sort_bytes
        .try_reserve_exact(4)
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    sort_bytes.extend_from_slice(&sort.0.to_le_bytes());
    let mut mode_bytes = Vec::new();
    mode_bytes
        .try_reserve_exact(1)
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    mode_bytes.push(match mode {
        PathMapModeV1::NeutralEmpty => 0,
        PathMapModeV1::Set => 1,
        PathMapModeV1::Map => 2,
    });
    segments.push(domain);
    segments.push(sort_bytes);
    segments.push(mode_bytes);
    Ok(FramedSemanticOperator::new(THEORY_OPERATOR_DISCRIMINANT, segments))
}

/// Failure restoring an admitted theory's reusable matchers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TheoryPatternRestoreError {
    /// A dense image identifier cannot be represented on this target.
    IdentifierOverflow,
    /// The image violated Dovetail's canonical flat-automaton contract.
    Automaton(FlatAutomatonRestoreError),
    GraphMembership,
    /// A checked allocation failed while restoring reusable matcher state.
    Allocation,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProjectedMatcherRestoreError {
    InvalidImage,
    Fingerprint(TheoryImageError),
    Pattern(TheoryPatternRestoreError),
}

impl From<FlatAutomatonRestoreError> for TheoryPatternRestoreError {
    fn from(error: FlatAutomatonRestoreError) -> Self {
        Self::Automaton(error)
    }
}

/// Restore the exact positional quotient stored in a verified theory image.
///
/// `TheoryPatternEntryV1::rule` is the semantic dispatch identity; the entry's
/// dense `id` is only its serialized position.  Slot names are reconstructed
/// from dense variable identifiers using the same injective encoding as the
/// compiler.  [`SetAutomaton::restore_flat_image`] independently rechecks
/// backward references, the canonical state quotient, slot interfaces, and
/// entry uniqueness before any matcher can escape.
pub fn restore_theory_pattern_automaton(
    image: &TheoryPatternAutomatonV1,
) -> Result<SetAutomaton<FramedSemanticOperator>, TheoryPatternRestoreError> {
    let mut entries = Vec::new();
    entries
        .try_reserve_exact(image.entries.len())
        .map_err(|_| TheoryPatternRestoreError::Automaton(FlatAutomatonRestoreError::Allocation))?;
    for entry in &image.entries {
        entries.push(TheoryPatternEntryRef {
            pattern: PatternId(
                usize::try_from(entry.rule.0)
                    .map_err(|_| TheoryPatternRestoreError::IdentifierOverflow)?,
            ),
            root: entry.root,
            slot_variables: &entry.slot_variables,
        });
    }
    restore_theory_pattern_parts(&image.states, &entries)
}

/// Restore the exact positional quotient for Horn-clause conclusions.
/// Judgment roots use the same closed operator carrier and set-automaton
/// implementation as transition rules; only their dispatch identifier type
/// differs in the serialized image.
pub fn restore_theory_judgment_pattern_automaton(
    image: &TheoryJudgmentPatternAutomatonV1,
) -> Result<SetAutomaton<FramedSemanticOperator>, TheoryPatternRestoreError> {
    let mut entries = Vec::new();
    entries
        .try_reserve_exact(image.entries.len())
        .map_err(|_| TheoryPatternRestoreError::Automaton(FlatAutomatonRestoreError::Allocation))?;
    for entry in &image.entries {
        entries.push(TheoryPatternEntryRef {
            pattern: PatternId(
                usize::try_from(entry.rule.0)
                    .map_err(|_| TheoryPatternRestoreError::IdentifierOverflow)?,
            ),
            root: entry.root,
            slot_variables: &entry.slot_variables,
        });
    }
    restore_theory_pattern_parts(&image.states, &entries)
}

struct TheoryPatternEntryRef<'a> {
    pattern: PatternId,
    root: TheoryPatternStateId,
    slot_variables: &'a [TheoryVariableId],
}

fn restore_theory_pattern_parts(
    image_states: &[TheoryPatternStateV1],
    image_entries: &[TheoryPatternEntryRef<'_>],
) -> Result<SetAutomaton<FramedSemanticOperator>, TheoryPatternRestoreError> {
    let mut states = Vec::new();
    states
        .try_reserve_exact(image_states.len())
        .map_err(|_| TheoryPatternRestoreError::Automaton(FlatAutomatonRestoreError::Allocation))?;
    for state in image_states {
        let node = match &state.form {
            TheoryPatternStateFormV1::Bind => FlatAutomatonNodeImage::Var,
            TheoryPatternStateFormV1::Apply { operator, arguments } => {
                let mut invocations = Vec::new();
                invocations
                    .try_reserve_exact(arguments.len())
                    .map_err(|_| {
                        TheoryPatternRestoreError::Automaton(FlatAutomatonRestoreError::Allocation)
                    })?;
                for invocation in arguments {
                    let mut parent_slots = Vec::new();
                    parent_slots
                        .try_reserve_exact(invocation.parent_slots.len())
                        .map_err(|_| {
                            TheoryPatternRestoreError::Automaton(
                                FlatAutomatonRestoreError::Allocation,
                            )
                        })?;
                    for slot in &invocation.parent_slots {
                        parent_slots.push(
                            usize::try_from(*slot)
                                .map_err(|_| TheoryPatternRestoreError::IdentifierOverflow)?,
                        );
                    }
                    invocations.push(FlatAutomatonInvocationImage {
                        state: usize::try_from(invocation.state.0)
                            .map_err(|_| TheoryPatternRestoreError::IdentifierOverflow)?,
                        parent_slots,
                    });
                }
                FlatAutomatonNodeImage::App {
                    op: theory_operator_to_machine(operator),
                    args: invocations,
                }
            },
        };
        states.push(FlatAutomatonStateImage {
            slot_count: usize::try_from(state.slot_count)
                .map_err(|_| TheoryPatternRestoreError::IdentifierOverflow)?,
            node,
        });
    }

    let mut entries = Vec::new();
    entries
        .try_reserve_exact(image_entries.len())
        .map_err(|_| TheoryPatternRestoreError::Automaton(FlatAutomatonRestoreError::Allocation))?;
    for entry in image_entries {
        let mut slot_names = Vec::new();
        slot_names
            .try_reserve_exact(entry.slot_variables.len())
            .map_err(|_| {
                TheoryPatternRestoreError::Automaton(FlatAutomatonRestoreError::Allocation)
            })?;
        for variable in entry.slot_variables {
            slot_names.push(format!("v{}", variable.0));
        }
        entries.push(FlatAutomatonEntryImage {
            id: entry.pattern,
            root_state: usize::try_from(entry.root.0)
                .map_err(|_| TheoryPatternRestoreError::IdentifierOverflow)?,
            slot_names,
        });
    }

    SetAutomaton::restore_flat_image(FlatAutomatonImage { states, entries }).map_err(Into::into)
}

/// Why bounded semantic matching could not establish a complete answer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SemanticMatchUndetermined {
    WorkBudgetExhausted,
    Cancelled,
    InvalidImageEvidence,
    PremiseEvaluationUnavailable,
    ResourceGradeUnavailable,
    InputLimitExceeded,
    OutputLimitExceeded,
    EGraphNodeBudgetExhausted,
    AllocationFailed,
    FrontierLimitExceeded,
    ProofLimitExceeded,
    NormalizationStepLimitExceeded,
    NormalizationCycleDetected,
}

/// A complete negative semantic-matching result.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SemanticMatchRefutation {
    RequestRejected,
    NoTransition,
    PremiseRefuted,
    StuckNonterminal,
    NormalizationDeterminismClaimViolated,
}

/// One matcher-owned substitution for an action-selected rule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemanticRuleMatch {
    pub rule: TheoryRuleProgramId,
    pub root: EClassId,
    pub substitution: BTreeMap<TheoryVariableId, EClassId>,
}

/// Complete result of the private action-match phase.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProvenSemanticMatches {
    pub matches: Vec<SemanticRuleMatch>,
    pub work: u64,
    pub stats: SetAutomatonStats,
}

/// Three-valued result used by every bounded semantic stage.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SemanticMatchDecision {
    Proven(ProvenSemanticMatches),
    Refuted(SemanticMatchRefutation),
    Undetermined {
        reason: SemanticMatchUndetermined,
        work: u64,
        stats: SetAutomatonStats,
    },
}

/// One conclusion match for a checked Horn-clause activation. Premise
/// discharge owns the activation namespace and may extend this substitution
/// with premise-only existential variables before anything is published.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemanticJudgmentHeadMatch {
    pub rule: TheoryJudgmentRuleProgramId,
    pub substitution: BTreeMap<TheoryVariableId, EClassId>,
}

/// Complete private head-match set for one ground judgment query.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProvenSemanticJudgmentHeads {
    pub matches: Vec<SemanticJudgmentHeadMatch>,
    pub work: u64,
    pub stats: SetAutomatonStats,
}

/// Three-valued result of conclusion dispatch. This is deliberately named a
/// head decision: a successful head match is not a proof until every premise
/// in that fresh clause activation has succeeded.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SemanticJudgmentHeadDecision {
    Proven(ProvenSemanticJudgmentHeads),
    Refuted(SemanticMatchRefutation),
    Undetermined {
        reason: SemanticMatchUndetermined,
        work: u64,
        stats: SetAutomatonStats,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct SemanticJudgmentProofStep {
    pub activation: u64,
    pub rule: TheoryJudgmentRuleProgramId,
    pub parent_activation: Option<u64>,
    pub premise_index: Option<u32>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct SemanticJudgmentProofReceipt {
    pub language_fingerprint: [u8; 32],
    pub theory_fingerprint: [u8; 32],
    pub image_fingerprint: [u8; 32],
    pub judgment: TheoryJudgmentId,
    pub arguments: Vec<Vec<u8>>,
    pub steps: Vec<SemanticJudgmentProofStep>,
    pub work: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProvenSemanticJudgmentProofs {
    pub proofs: Vec<SemanticJudgmentProofReceipt>,
    pub work: u64,
    pub stats: SetAutomatonStats,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SemanticJudgmentDecision {
    Proven(ProvenSemanticJudgmentProofs),
    Refuted(SemanticMatchRefutation),
    Undetermined {
        reason: SemanticMatchUndetermined,
        work: u64,
        stats: SetAutomatonStats,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SemanticJudgmentLimits {
    pub work: u64,
    pub frontier: usize,
    pub proofs: usize,
    pub proof_nodes: usize,
    pub term_nodes: usize,
    pub term_bytes: usize,
}

impl From<TheoryLimitsV1> for SemanticJudgmentLimits {
    fn from(limits: TheoryLimitsV1) -> Self {
        Self {
            work: u64::from(limits.max_steps),
            frontier: limits.max_frontier as usize,
            proofs: limits.max_frontier as usize,
            proof_nodes: limits.max_proof_nodes as usize,
            term_nodes: limits.max_term_nodes as usize,
            term_bytes: limits.max_output_bytes as usize,
        }
    }
}

/// Bounds used to admit one canonical semantic input before action execution.
/// They are deliberately separate from successor/output limits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SemanticInputLimits {
    pub work: u64,
    pub nodes: usize,
    pub bytes: usize,
}

#[derive(Clone, Copy)]
struct GroundKeyLimits {
    work: u64,
    nodes: usize,
    bytes: usize,
    limit_reason: SemanticMatchUndetermined,
}

#[derive(Clone, Copy)]
struct TermConstructionLimits {
    work: u64,
    nodes: usize,
    bytes: usize,
}

struct TermInstantiation<'image, 'rule, 'substitution> {
    image: &'image TheorySemanticImageV1,
    terms: &'rule [mettail_grammar_core::TheoryImageTermNodeV1],
    variables: &'rule [mettail_grammar_core::TheoryImageVariableV1],
    substitution: &'substitution ActionSubstitution,
    root: mettail_grammar_core::TheoryTermId,
    limits: TermConstructionLimits,
}

struct ConstructionLookupContext<'substitution, 'graph, 'work, 'cancel, C> {
    substitution: &'substitution ActionSubstitution,
    egraph: &'graph mut EGraph<FramedSemanticOperator>,
    work: &'work mut u64,
    work_limit: u64,
    is_cancelled: &'cancel mut C,
}

struct CollectionCanonicalization<'image, 'operator> {
    image: &'image TheorySemanticImageV1,
    operator: &'operator TheoryImageOperatorV1,
    pathmap_mode: Option<PathMapModeV1>,
    limits: TermConstructionLimits,
}

#[derive(Clone, Copy)]
struct ProjectionLimits {
    work: u64,
    nodes: usize,
    bytes: usize,
    limit_reason: SemanticMatchUndetermined,
}

struct TermConstructionEnvironment {
    parent: Option<usize>,
    bindings: Vec<(TheoryVariableId, EClassId)>,
}

enum TermConstructionTask {
    Evaluate {
        term: mettail_grammar_core::TheoryTermId,
        environment: Option<usize>,
    },
    FinishApply {
        operator: TheoryImageOperatorV1,
        arguments: Vec<mettail_grammar_core::TheoryTermId>,
        slots: Vec<TheoryVariableId>,
        remainder: Option<TheoryVariableId>,
        pathmap_mode: Option<PathMapModeV1>,
        environment: Option<usize>,
        value_base: usize,
    },
    FinishMapSources {
        target_sort: TheorySortId,
        sources: Vec<mettail_grammar_core::TheoryTermId>,
        parameters: Vec<TheoryVariableId>,
        body: mettail_grammar_core::TheoryTermId,
        environment: Option<usize>,
        value_base: usize,
    },
    FinishMapBodies {
        target_sort: TheorySortId,
        row_count: usize,
        value_base: usize,
    },
    /// Batch MS3: close `atom` out of the evaluated body into a stored scope
    /// of sort `sort`.
    FinishScope {
        sort: TheorySortId,
        atom: EClassId,
        value_base: usize,
    },
}

/// An exact, acyclic, single-representative semantic input. Fields are private
/// so action execution cannot be invoked with a forged structural key.
pub struct SemanticTransitionInput {
    egraph: EGraph<FramedSemanticOperator>,
    root: EClassId,
    exact_key: ContentKey,
    admission_work: u64,
}

impl SemanticTransitionInput {
    pub fn admit<C>(
        egraph: EGraph<FramedSemanticOperator>,
        root: EClassId,
        limits: SemanticInputLimits,
        is_cancelled: C,
    ) -> SemanticInputDecision
    where
        C: FnMut() -> bool,
    {
        Self::admit_accounted(egraph, root, limits, is_cancelled).0
    }

    /// Run the same input admission while reporting work on every outcome,
    /// including structural refutation after traversal has started.
    ///
    /// The returned counter is stage-local and starts at zero. A caller with
    /// conversion prefix C and total ceiling L supplies L-C, then absorbs the
    /// reported A even on failure. On success `input.admission_work()` is A;
    /// later execution already includes A in its aggregate, so add only its
    /// increment beyond A to the outer counter. Input byte limits remain key/
    /// publication-size ceilings, not cumulative allocation-byte reporting.
    pub fn admit_accounted<C>(
        egraph: EGraph<FramedSemanticOperator>,
        root: EClassId,
        limits: SemanticInputLimits,
        mut is_cancelled: C,
    ) -> (SemanticInputDecision, u64)
    where
        C: FnMut() -> bool,
    {
        let mut work = 0;
        let decision = Self::admit_with_work(egraph, root, limits, &mut work, &mut is_cancelled);
        (decision, work)
    }

    fn admit_with_work<C: FnMut() -> bool>(
        egraph: EGraph<FramedSemanticOperator>,
        root: EClassId,
        limits: SemanticInputLimits,
        work: &mut u64,
        is_cancelled: &mut C,
    ) -> SemanticInputDecision {
        let Some(source_root) = egraph.try_find(root) else {
            return SemanticInputDecision::Refuted(SemanticMatchRefutation::RequestRejected);
        };
        if egraph.nodes(source_root).is_empty() {
            return SemanticInputDecision::Refuted(SemanticMatchRefutation::RequestRejected);
        }
        let exact_key = match exact_ground_key(
            &egraph,
            source_root,
            work,
            GroundKeyLimits {
                work: limits.work,
                nodes: limits.nodes,
                bytes: limits.bytes,
                limit_reason: SemanticMatchUndetermined::InputLimitExceeded,
            },
            is_cancelled,
        ) {
            Ok(exact_key) => exact_key,
            Err(SemanticMatchUndetermined::InvalidImageEvidence) => {
                return SemanticInputDecision::Refuted(SemanticMatchRefutation::RequestRejected);
            },
            Err(reason) => return SemanticInputDecision::Undetermined { reason, work: *work },
        };
        let (projected, remap) = match project_reachable_egraph(
            &egraph,
            &[source_root],
            work,
            ProjectionLimits {
                work: limits.work,
                nodes: limits.nodes,
                bytes: limits.bytes,
                limit_reason: SemanticMatchUndetermined::InputLimitExceeded,
            },
            is_cancelled,
        ) {
            Ok(projected) => projected,
            Err(SemanticMatchUndetermined::InvalidImageEvidence) => {
                return SemanticInputDecision::Refuted(SemanticMatchRefutation::RequestRejected);
            },
            Err(reason) => return SemanticInputDecision::Undetermined { reason, work: *work },
        };
        let projected_root = match remapped_eclass(&remap, source_root) {
            Ok(root) => root,
            Err(SemanticMatchUndetermined::InvalidImageEvidence) => {
                return SemanticInputDecision::Refuted(SemanticMatchRefutation::RequestRejected);
            },
            Err(reason) => return SemanticInputDecision::Undetermined { reason, work: *work },
        };
        SemanticInputDecision::Proven(Self {
            root: projected_root,
            egraph: projected,
            exact_key,
            admission_work: *work,
        })
    }

    pub fn egraph(&self) -> &EGraph<FramedSemanticOperator> {
        &self.egraph
    }

    pub fn root(&self) -> EClassId {
        self.root
    }

    pub fn exact_key(&self) -> &ContentKey {
        &self.exact_key
    }

    pub fn admission_work(&self) -> u64 {
        self.admission_work
    }

    /// Begin a read-only walk whose child tokens remain tied to this exact
    /// admitted input. No caller-supplied raw e-class identifier is accepted.
    pub fn root_subroot(&self) -> SemanticReachableSubroot<'_> {
        SemanticReachableSubroot { input: self, root: self.root }
    }
}

/// An owner-bound position in an already admitted exact tree. Its private
/// fields prevent stale numeric e-class IDs from being reused against a
/// different input whose IDs happen to collide. Only `child` creates another
/// token, so every token remains reachable from the authenticated root.
#[derive(Clone, Copy)]
pub struct SemanticReachableSubroot<'a> {
    input: &'a SemanticTransitionInput,
    root: EClassId,
}

impl<'a> SemanticReachableSubroot<'a> {
    pub fn operator(&self) -> Option<&FramedSemanticOperator> {
        let [node] = self.input.egraph.nodes(self.root) else {
            return None;
        };
        Some(&node.op)
    }

    /// Read only the exact source constructor tag from the same framed
    /// operator encoding used by the semantic matcher. This does not choose a
    /// normal form or interpret a grade; the checked finite roster determines
    /// whether the returned ID is a unit, product, or generator.
    pub fn constructor(&self) -> Option<TheoryConstructorId> {
        let bytes = exact_theory_operator_bytes(self.operator()?)?;
        let [0, a, b, c, d] = bytes else {
            return None;
        };
        Some(TheoryConstructorId(u32::from_le_bytes([*a, *b, *c, *d])))
    }

    pub fn child_count(&self) -> Option<usize> {
        let [node] = self.input.egraph.nodes(self.root) else {
            return None;
        };
        Some(node.children.len())
    }

    pub fn child(&self, index: usize) -> Option<Self> {
        let [node] = self.input.egraph.nodes(self.root) else {
            return None;
        };
        let root = *node.children.get(index)?;
        Some(Self { input: self.input, root })
    }

    /// Re-admit this exact reachable descendant using the shared projected
    /// e-graph and exact-key driver. This grants no funding authority: callers
    /// must retain the source grade receipt and check the selected projection
    /// receipt for the generator. Reported work is operation-local even on
    /// refusal and must be absorbed by the outer budget before another leaf.
    pub fn admit<C: FnMut() -> bool>(
        &self,
        limits: SemanticInputLimits,
        is_cancelled: C,
    ) -> (SemanticInputDecision, u64) {
        admit_existing_root(&self.input.egraph, self.root, limits, is_cancelled)
    }
}

pub enum SemanticInputDecision {
    Proven(SemanticTransitionInput),
    Refuted(SemanticMatchRefutation),
    Undetermined {
        reason: SemanticMatchUndetermined,
        work: u64,
    },
}

pub(crate) struct SemanticActionMatchRequest<'a> {
    pub image: &'a TheorySemanticImageV1,
    pub granted_rights: &'a LanguageRights,
    pub egraph: &'a mut EGraph<FramedSemanticOperator>,
    pub root: EClassId,
    pub limits: SemanticTransitionLimits,
}

/// Private matching phase for one exact projection direction. Publication and
/// authority revalidation remain the responsibility of the installed service.
pub(crate) struct SemanticProjectionMatchRequest<'a> {
    pub image: &'a ProjectedTheorySemanticImageV1,
    pub projection: u32,
    pub direction: ProjectionDirectionV1,
    pub granted_rights: &'a LanguageRights,
    pub egraph: &'a mut EGraph<FramedSemanticOperator>,
    pub root: EClassId,
    pub limits: SemanticTransitionLimits,
}

pub struct SemanticJudgmentHeadRequest<'a> {
    pub image: &'a TheorySemanticImageV1,
    pub judgment: TheoryJudgmentId,
    pub granted_rights: &'a LanguageRights,
    pub egraph: &'a EGraph<FramedSemanticOperator>,
    pub arguments: &'a [EClassId],
    pub work_limit: u64,
}

pub struct SemanticJudgmentProofRequest<'a> {
    pub image: &'a TheorySemanticImageV1,
    pub judgment: TheoryJudgmentId,
    pub granted_rights: &'a LanguageRights,
    pub egraph: &'a EGraph<FramedSemanticOperator>,
    pub arguments: &'a [EClassId],
    pub limits: SemanticJudgmentLimits,
}

pub struct SemanticActionExecutionRequest<'a> {
    pub image: &'a TheorySemanticImageV1,
    pub action: TheoryActionId,
    pub granted_rights: &'a LanguageRights,
    pub input: SemanticTransitionInput,
    pub limits: SemanticTransitionLimits,
}

/// Execute one installed, rule-backed projection direction. The installed
/// service must bind this image to its handle and codec profile before use.
pub struct SemanticProjectionExecutionRequest<'a> {
    pub scalar_binding: Option<&'a CheckedScalarProjectionV1>,
    pub image: &'a ProjectedTheorySemanticImageV1,
    pub projection: u32,
    pub direction: ProjectionDirectionV1,
    pub granted_rights: &'a LanguageRights,
    pub input: SemanticTransitionInput,
    pub limits: SemanticTransitionLimits,
}

/// Normalize an already-admitted term under its installed theory's directed
/// rewrite relation. There is no named action or fabricated entry rule.
pub struct SemanticRelationExecutionRequest<'a> {
    pub image: &'a TheorySemanticImageV1,
    pub relation_sort: TheorySortId,
    pub granted_rights: &'a LanguageRights,
    pub input: SemanticTransitionInput,
    pub limits: SemanticTransitionLimits,
}

#[derive(Clone, Copy)]
enum SemanticExecutionSelection {
    Action(TheoryActionId),
    RewriteRelation(TheorySortId),
    /// The exhaustive one-step roster on `relation_sort`. `graph: None` runs
    /// the unnamed relation. `graph: Some(g)` runs the members of the rewrite
    /// graph `g`, whose endpoint is `relation_sort`.
    RewriteStep {
        relation_sort: TheorySortId,
        graph: Option<TheorySortId>,
    },
}

struct SemanticExecutionRequest<'a> {
    image: &'a TheorySemanticImageV1,
    cost_image: Option<VerifiedCostImageV1<'a>>,
    /// Only the selected projected-image interpreter may dispatch appended
    /// rules without a second guest grade. This is not funding authority.
    projection_base_rule_count: Option<u32>,
    selection: SemanticExecutionSelection,
    granted_rights: &'a LanguageRights,
    input: SemanticTransitionInput,
    limits: SemanticTransitionLimits,
}

/// Verified matcher shared by action execution and OSLF checking.
///
/// Construction restores the exact positional quotient. Non-positional rules
/// execute from their canonical image through the bounded Horn/WPDA path.
/// Calls never mutate the matcher; all per-request substitutions and
/// diagnostics remain private until a complete bounded scan and action filter
/// have succeeded.
pub struct SemanticTransitionMatcher {
    transition_automaton: SetAutomaton<FramedSemanticOperator>,
    judgment_automaton: SetAutomaton<FramedSemanticOperator>,
    ordinary_rule_count: u32,
    /// Rewrite-graph membership and the graphs that registered family
    /// premises name. Absent when the image declares no rewrite graph.
    graph_selection: Option<graph_selection::GraphSelection>,
    projected_execution_fingerprint: Option<[u8; 32]>,
    installed_projected_image: Option<VerifiedProjectedImageV1>,
}

#[derive(Clone, Copy)]
enum TransitionRuleSelection<'a> {
    ActionRules(&'a [TheoryRuleProgramId]),
    /// One rewrite relation on `sort`. `graph` selects the relation: `None`
    /// is the unnamed relation and `Some(graph)` is the roster of that
    /// rewrite graph. `membership` labels each rule program with the graph
    /// that holds it and is absent when the image declares no rewrite graph.
    RewriteRelation {
        sort: TheorySortId,
        upper_exclusive: u32,
        membership: Option<&'a [Option<TheorySortId>]>,
        graph: Option<TheorySortId>,
    },
    SelectedPrograms(&'a [bool]),
}

struct TransitionRuleMatchRequest<'a> {
    image: &'a TheorySemanticImageV1,
    egraph: &'a mut EGraph<FramedSemanticOperator>,
    root: EClassId,
    limits: SemanticTransitionLimits,
    input_sort: TheorySortId,
}

impl TransitionRuleSelection<'_> {
    fn includes(self, rule: &TheoryRuleProgramV1) -> Result<bool, SemanticMatchUndetermined> {
        if rule.disposition != TheoryRuleDispositionV1::Executable {
            return Ok(false);
        }
        match self {
            Self::ActionRules(rules) => Ok(rules.contains(&rule.id)),
            Self::SelectedPrograms(selected) => selected
                .get(rule.id.0 as usize)
                .copied()
                .ok_or(SemanticMatchUndetermined::InvalidImageEvidence),
            Self::RewriteRelation { sort, upper_exclusive, membership, graph } => {
                if rule.id.0 >= upper_exclusive
                    || !matches!(rule.origin, TheoryRuleOriginV1::Rewrite { .. })
                {
                    return Ok(false);
                }
                let source = rule
                    .terms
                    .get(rule.left.0 as usize)
                    .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
                // A rewrite program is in the selected relation exactly when
                // its label equals the selected one. The unnamed relation
                // selects the label `None`.
                let retained = match (membership, graph) {
                    (Some(labels), selected) => labels
                        .get(rule.id.0 as usize)
                        .map(|member_of| *member_of == selected)
                        .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?,
                    (None, None) => true,
                    (None, Some(_)) => {
                        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                    },
                };
                Ok(source.sort == sort && retained)
            },
        }
    }
}

/// Label each rule program with the rewrite graph whose roster holds it.
/// `None` labels a member of the unnamed relation and every program that is
/// not a rewrite. The result is `None` when the image declares no rewrite
/// graph. Each graph sort must carry its dense identifier, because that
/// identifier is the label that registrations and family premises name.
fn restore_graph_membership(
    image: &TheorySemanticImageV1,
) -> Result<Option<Vec<Option<TheorySortId>>>, TheoryPatternRestoreError> {
    if !image
        .sorts
        .iter()
        .any(|sort| matches!(sort.kind, TheorySortKindImageV1::RewriteGraph { .. }))
    {
        return Ok(None);
    }
    let invalid = TheoryPatternRestoreError::GraphMembership;
    let mut source_programs = Vec::new();
    source_programs
        .try_reserve_exact(image.rules.len())
        .map_err(|_| TheoryPatternRestoreError::Allocation)?;
    source_programs.resize(image.rules.len(), None);
    let mut membership = Vec::new();
    membership
        .try_reserve_exact(image.rules.len())
        .map_err(|_| TheoryPatternRestoreError::Allocation)?;
    membership.resize(image.rules.len(), None);
    for (index, program) in image.rules.iter().enumerate() {
        if program.id.0 as usize != index {
            return Err(invalid);
        }
        if let TheoryRuleOriginV1::Rewrite { source } = program.origin {
            let slot = source_programs
                .get_mut(source as usize)
                .ok_or(invalid.clone())?;
            if slot.replace(index).is_some() {
                return Err(invalid);
            }
        }
    }
    for (sort_index, sort) in image.sorts.iter().enumerate() {
        let TheorySortKindImageV1::RewriteGraph { endpoint, rewrites } = &sort.kind else {
            continue;
        };
        if sort.id.0 as usize != sort_index || rewrites.windows(2).any(|pair| pair[0] >= pair[1]) {
            return Err(invalid);
        }
        for source in rewrites {
            let index = source_programs
                .get(*source as usize)
                .copied()
                .flatten()
                .ok_or(invalid.clone())?;
            let program = &image.rules[index];
            if membership[index].is_some()
                || [program.left, program.right].iter().any(|id| {
                    program.terms.get(id.0 as usize).map(|term| term.sort) != Some(*endpoint)
                })
            {
                return Err(invalid);
            }
            membership[index] = Some(sort.id);
        }
    }
    Ok(Some(membership))
}

impl SemanticTransitionMatcher {
    pub fn restore(image: &TheorySemanticImageV1) -> Result<Self, TheoryPatternRestoreError> {
        let graph_selection = graph_selection::GraphSelection::restore(image)?;
        Ok(Self {
            graph_selection,
            transition_automaton: restore_theory_pattern_automaton(&image.patterns)?,
            judgment_automaton: restore_theory_judgment_pattern_automaton(
                &image.judgment_patterns,
            )?,
            ordinary_rule_count: u32::try_from(image.rules.len())
                .map_err(|_| TheoryPatternRestoreError::IdentifierOverflow)?,
            projected_execution_fingerprint: None,
            installed_projected_image: None,
        })
    }

    pub fn restore_projected(
        image: &ProjectedTheorySemanticImageV1,
    ) -> Result<Self, ProjectedMatcherRestoreError> {
        if image.abi != PROJECTED_THEORY_IMAGE_ABI_V1
            || image.base_rule_count as usize > image.execution.rules.len()
            || image.execution.language_fingerprint != image.projected_language_fingerprint
        {
            return Err(ProjectedMatcherRestoreError::InvalidImage);
        }
        let fingerprint = image
            .execution
            .fingerprint()
            .map_err(ProjectedMatcherRestoreError::Fingerprint)?;
        let mut matcher =
            Self::restore(&image.execution).map_err(ProjectedMatcherRestoreError::Pattern)?;
        matcher.ordinary_rule_count = image.base_rule_count;
        matcher.projected_execution_fingerprint = Some(fingerprint);
        Ok(matcher)
    }

    /// Restore an installed immutable projected image without rehashing it on
    /// every request. The sealed witness is minted only by successful table
    /// installation; requests for an equal but different image take the
    /// accounted generic fingerprint path below.
    pub fn restore_projected_verified(
        witness: VerifiedProjectedImageV1,
    ) -> Result<Self, ProjectedMatcherRestoreError> {
        let image = witness.image();
        if image.abi != PROJECTED_THEORY_IMAGE_ABI_V1
            || image.base_rule_count as usize > image.execution.rules.len()
            || image.execution.language_fingerprint != image.projected_language_fingerprint
        {
            return Err(ProjectedMatcherRestoreError::InvalidImage);
        }
        let mut matcher =
            Self::restore(&image.execution).map_err(ProjectedMatcherRestoreError::Pattern)?;
        matcher.ordinary_rule_count = image.base_rule_count;
        matcher.projected_execution_fingerprint = Some(witness.execution_fingerprint());
        matcher.installed_projected_image = Some(witness);
        Ok(matcher)
    }

    fn execute_carrier_projection_accounted<C: FnMut() -> bool>(
        &self,
        binding: &CheckedScalarProjectionV1,
        granted_rights: &LanguageRights,
        input: SemanticTransitionInput,
        limits: SemanticTransitionLimits,
        mut is_cancelled: C,
    ) -> (SemanticProjectionDecision, u64) {
        let mut work = input.admission_work;
        let outcome = (|| {
            charge_work_units(&mut work, limits.work, 0, &mut is_cancelled)?;
            if !granted_rights.contains(LanguageRight::Match)
                || !granted_rights.contains(LanguageRight::Construct)
            {
                return Ok(None);
            }
            let image = binding.image();
            let relation = binding.relation();
            let carrier = binding.scalar_entry().carrier.clone();
            let view = theory_positional_native_view(
                &image.execution,
                &input.egraph,
                input.root,
                relation.input_sort,
                &mut work,
                limits.work,
                &mut is_cancelled,
            )?;
            let Some(TheoryPositionalNativeView::Literal { value, .. }) = view else {
                return Ok(None);
            };
            if !matches!(
                (&carrier, value),
                (TheoryLiteralCarrierV1::Boolean, RuntimeLiteralRef::Boolean(_))
                    | (TheoryLiteralCarrierV1::String, RuntimeLiteralRef::String(_))
            ) {
                return Ok(None);
            }
            let key_bytes = input.exact_key.len();
            if limits.term_nodes == 0 || key_bytes > limits.term_bytes {
                return Err(SemanticMatchUndetermined::InputLimitExceeded);
            }
            if limits.outputs == 0 || limits.output_nodes == 0 || key_bytes > limits.output_bytes {
                return Err(SemanticMatchUndetermined::OutputLimitExceeded);
            }
            let literal = match value {
                RuntimeLiteralRef::Boolean(value) => TheoryLiteralV1::Boolean(value),
                RuntimeLiteralRef::String(value) => {
                    charge_work_units(&mut work, limits.work, value.len(), &mut is_cancelled)?;
                    let mut owned = String::new();
                    owned
                        .try_reserve_exact(value.len())
                        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                    owned.push_str(value);
                    TheoryLiteralV1::String(owned)
                },
                _ => return Ok(None),
            };
            let operator = TheoryImageOperatorV1::Literal {
                sort: relation.output_sort,
                value: literal,
            };
            let encoding = TheoryPositionalNativeEncoding::new(&operator)?
                .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
            charge_work_units(
                &mut work,
                limits.work,
                encoding.fresh_node_payload_bytes(0)?,
                &mut is_cancelled,
            )?;
            let mut graph = EGraph::with_config(EGraphConfig { max_nodes: 1 });
            let output = graph
                .try_add_with_budget(ENode::leaf(encoding.encode()?))
                .ok_or(SemanticMatchUndetermined::EGraphNodeBudgetExhausted)?;
            charge_work_units(&mut work, limits.work, key_bytes, &mut is_cancelled)?;
            let output_key = exact_ground_key(
                &graph,
                output,
                &mut work,
                GroundKeyLimits {
                    work: limits.work,
                    nodes: limits.output_nodes,
                    bytes: limits.output_bytes,
                    limit_reason: SemanticMatchUndetermined::OutputLimitExceeded,
                },
                &mut is_cancelled,
            )?;
            if output_key.len() != key_bytes {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            }
            let receipt_bytes = key_bytes
                .checked_add(output_key.len())
                .ok_or(SemanticMatchUndetermined::OutputLimitExceeded)?;
            charge_work_units(&mut work, limits.work, receipt_bytes, &mut is_cancelled)?;
            let input_key = clone_copy_slice(input.exact_key.as_bytes())?;
            let output_key = clone_copy_slice(output_key.as_bytes())?;
            charge_work(&mut work, limits.work, &mut is_cancelled)?;
            let mut values = Vec::new();
            values
                .try_reserve_exact(1)
                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
            charge_work_units(&mut work, limits.work, 0, &mut is_cancelled)?;
            values.push(SemanticProjectionValue {
                output,
                output_sort: relation.output_sort,
                substitution: SemanticActionSubstitution { bindings: Vec::new() },
                receipt: SemanticProjectionReceipt {
                    projected_language_fingerprint: image.projected_language_fingerprint,
                    base_image_fingerprint: image.base_image_fingerprint,
                    image_fingerprint: self
                        .projected_execution_fingerprint
                        .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?,
                    host_signature_fingerprint: image.host_signature_fingerprint,
                    host_codec_profile_fingerprint: image.host_codec_profile_fingerprint,
                    projection: relation.projection,
                    direction: relation.direction,
                    input_sort: relation.input_sort,
                    output_sort: relation.output_sort,
                    evidence: SemanticProjectionEvidence::Carrier { carrier },
                    input: input_key,
                    output: output_key,
                    work,
                },
            });
            Ok(Some(ProvenSemanticProjections {
                egraph: graph,
                values,
                work,
                stats: SetAutomatonStats::default(),
            }))
        })();
        let decision = match outcome {
            Ok(Some(proven)) => SemanticProjectionDecision::Proven(proven),
            Ok(None) => {
                SemanticProjectionDecision::Refuted(SemanticMatchRefutation::RequestRejected)
            },
            Err(reason) => SemanticProjectionDecision::Undetermined {
                reason,
                work,
                stats: SetAutomatonStats::default(),
            },
        };
        (decision, work)
    }

    /// Execute a selected cross-sort relation through the existing bounded
    /// one-step action machine. The private action is a backend dispatch key,
    /// never part of the resulting projection receipt or the guest theory.
    pub fn execute_rule_projection_accounted<C>(
        &self,
        request: SemanticProjectionExecutionRequest<'_>,
        mut is_cancelled: C,
    ) -> (SemanticProjectionDecision, u64)
    where
        C: FnMut() -> bool,
    {
        let SemanticProjectionExecutionRequest {
            scalar_binding,
            image,
            projection,
            direction,
            granted_rights,
            mut input,
            limits,
        } = request;
        let invalid = |work| {
            (
                SemanticProjectionDecision::Undetermined {
                    reason: SemanticMatchUndetermined::InvalidImageEvidence,
                    work,
                    stats: SetAutomatonStats::default(),
                },
                work,
            )
        };
        if image.abi != PROJECTED_THEORY_IMAGE_ABI_V1
            || image.execution.language_fingerprint != image.projected_language_fingerprint
            || self.ordinary_rule_count != image.base_rule_count
        {
            return invalid(input.admission_work);
        }
        let Some(remaining) = limits.work.checked_sub(input.admission_work) else {
            return (
                SemanticProjectionDecision::Undetermined {
                    reason: SemanticMatchUndetermined::WorkBudgetExhausted,
                    work: input.admission_work,
                    stats: SetAutomatonStats::default(),
                },
                input.admission_work,
            );
        };
        if let Some(binding) = scalar_binding {
            if !binding.is_carrier()
                || !binding.same_image(image)
                || !self
                    .installed_projected_image
                    .as_ref()
                    .is_some_and(|witness| witness.same_image(image))
                || binding.relation().projection != projection
                || binding.relation().direction != direction
                || binding.relation().dispatch_action.is_some()
            {
                return invalid(input.admission_work);
            }
            return self.execute_carrier_projection_accounted(
                binding,
                granted_rights,
                input,
                limits,
                is_cancelled,
            );
        }
        let (fingerprint, hash_work) = if let Some(witness) = self
            .installed_projected_image
            .as_ref()
            .filter(|witness| witness.same_image(image))
        {
            (witness.execution_fingerprint(), 0)
        } else {
            match image
                .execution
                .fingerprint_accounted(remaining, &mut is_cancelled)
            {
                Ok(result) => result,
                Err(error) => {
                    let charged_work = input.admission_work.saturating_add(error.work());
                    let reason = match &error {
                        AccountedTheoryFingerprintError::WorkBudgetExhausted { .. } => {
                            SemanticMatchUndetermined::WorkBudgetExhausted
                        },
                        AccountedTheoryFingerprintError::Cancelled { .. } => {
                            SemanticMatchUndetermined::Cancelled
                        },
                        AccountedTheoryFingerprintError::Image { .. } => {
                            SemanticMatchUndetermined::InvalidImageEvidence
                        },
                    };
                    return (
                        SemanticProjectionDecision::Undetermined {
                            reason,
                            work: charged_work,
                            stats: SetAutomatonStats::default(),
                        },
                        charged_work,
                    );
                },
            }
        };
        let Some(after_hash) = input.admission_work.checked_add(hash_work) else {
            return invalid(input.admission_work);
        };
        input.admission_work = after_hash;
        if Some(fingerprint) != self.projected_execution_fingerprint {
            return invalid(after_hash);
        }
        let Some(after_relation_scan) = u64::try_from(image.relations.len())
            .ok()
            .and_then(|count| input.admission_work.checked_add(count))
        else {
            return invalid(input.admission_work);
        };
        if after_relation_scan > limits.work {
            return (
                SemanticProjectionDecision::Undetermined {
                    reason: SemanticMatchUndetermined::WorkBudgetExhausted,
                    work: input.admission_work,
                    stats: SetAutomatonStats::default(),
                },
                input.admission_work,
            );
        }
        input.admission_work = after_relation_scan;
        let mut selected = image.relations.iter().filter(|relation| {
            relation.projection == projection && relation.direction == direction
        });
        let Some(relation) = selected.next() else {
            return (
                SemanticProjectionDecision::Refuted(SemanticMatchRefutation::RequestRejected),
                input.admission_work,
            );
        };
        if selected.next().is_some() {
            return invalid(input.admission_work);
        }
        let (ProjectionRelationBodyImageV1::Rules(rows), Some(action_id)) =
            (&relation.body, relation.dispatch_action)
        else {
            return (
                SemanticProjectionDecision::Refuted(SemanticMatchRefutation::RequestRejected),
                input.admission_work,
            );
        };
        let Some(action) = image
            .execution
            .actions
            .get(action_id.0 as usize)
            .filter(|action| {
                action.id == action_id
                    && action.domain.as_slice() == [relation.input_sort]
                    && action.codomain == relation.output_sort
                    && action.effect_class == SemanticEffectClassV1::Pure
                    && matches!(action.execution, TheoryActionExecutionImageV1::OneStep)
            })
        else {
            return invalid(input.admission_work);
        };
        let Some(preflight_work) = u64::try_from(rows.len())
            .ok()
            .and_then(|rows| {
                u64::try_from(image.execution.rules.len())
                    .ok()
                    .and_then(|origins| rows.checked_add(origins))
            })
            .and_then(|count| input.admission_work.checked_add(count))
        else {
            return invalid(input.admission_work);
        };
        if preflight_work > limits.work {
            return (
                SemanticProjectionDecision::Undetermined {
                    reason: SemanticMatchUndetermined::WorkBudgetExhausted,
                    work: input.admission_work,
                    stats: SetAutomatonStats::default(),
                },
                input.admission_work,
            );
        }
        input.admission_work = preflight_work;
        if rows.is_empty()
            || action.transitions.len() != rows.len()
            || !action
                .transitions
                .iter()
                .zip(rows)
                .all(|(id, row)| *id == row.program)
        {
            return invalid(input.admission_work);
        }
        let mut origins = Vec::new();
        if origins
            .try_reserve_exact(image.execution.rules.len())
            .is_err()
        {
            return (
                SemanticProjectionDecision::Undetermined {
                    reason: SemanticMatchUndetermined::AllocationFailed,
                    work: input.admission_work,
                    stats: SetAutomatonStats::default(),
                },
                input.admission_work,
            );
        }
        origins.resize(image.execution.rules.len(), None);
        for row in rows {
            let Some(slot) = origins.get_mut(row.program.0 as usize) else {
                return invalid(preflight_work);
            };
            if row.program.0 < image.base_rule_count
                || slot.replace(row.source_occurrence).is_some()
            {
                return invalid(preflight_work);
            }
        }
        let mut guards = UnavailableGuardEvaluator;
        let (decision, work) = self.execute_entry_with_guards_accounted(
            SemanticExecutionRequest {
                image: &image.execution,
                cost_image: None,
                projection_base_rule_count: Some(image.base_rule_count),
                selection: SemanticExecutionSelection::Action(action_id),
                granted_rights,
                input,
                limits,
            },
            &mut guards,
            is_cancelled,
        );
        let SemanticTransitionDecision::Proven(proven) = decision else {
            return (
                match decision {
                    SemanticTransitionDecision::Refuted { reason: reason, .. } => {
                        SemanticProjectionDecision::Refuted(reason)
                    },
                    SemanticTransitionDecision::Undetermined { reason, work, stats, .. } => {
                        SemanticProjectionDecision::Undetermined { reason, work, stats }
                    },
                    SemanticTransitionDecision::ProvenRelation(_)
                    | SemanticTransitionDecision::ProvenSteps(_)
                    | SemanticTransitionDecision::Proven(_) => return invalid(work),
                },
                work,
            );
        };
        let total_work = proven.work;
        let stats = proven.stats;
        let (egraph, transitions) = proven.into_parts();
        let mut values = Vec::new();
        if values.try_reserve_exact(transitions.len()).is_err() {
            return (
                SemanticProjectionDecision::Undetermined {
                    reason: SemanticMatchUndetermined::AllocationFailed,
                    work: total_work,
                    stats,
                },
                total_work,
            );
        }
        for transition in transitions {
            let SemanticTransition {
                output,
                output_sort,
                substitution,
                receipt,
                grade_root: _,
            } = transition;
            let Some(source_occurrence) = origins.get(receipt.rule.0 as usize).copied().flatten()
            else {
                return invalid(total_work);
            };
            if receipt.action != action_id
                || receipt.language_fingerprint != image.projected_language_fingerprint
                || receipt.effect != action.effect
                || receipt.effect_class != SemanticEffectClassV1::Pure
                || output_sort != relation.output_sort
                || !receipt.normalization_hops.is_empty()
            {
                return invalid(total_work);
            }
            values.push(SemanticProjectionValue {
                output,
                output_sort,
                substitution,
                receipt: SemanticProjectionReceipt {
                    projected_language_fingerprint: image.projected_language_fingerprint,
                    base_image_fingerprint: image.base_image_fingerprint,
                    image_fingerprint: receipt.image_fingerprint,
                    host_signature_fingerprint: image.host_signature_fingerprint,
                    host_codec_profile_fingerprint: image.host_codec_profile_fingerprint,
                    projection,
                    direction,
                    input_sort: relation.input_sort,
                    output_sort,
                    evidence: SemanticProjectionEvidence::Rule {
                        source_occurrence,
                        rule: receipt.rule,
                        resource: receipt.resource,
                        premises: receipt.premises,
                    },
                    input: receipt.input,
                    output: receipt.output,
                    work: receipt.work,
                },
            });
        }
        (
            SemanticProjectionDecision::Proven(ProvenSemanticProjections {
                egraph,
                values,
                work: total_work,
                stats,
            }),
            total_work,
        )
    }

    /// Reuse the action matcher’s exact-ID selection and complete automaton
    /// scan for a typed projection relation. No direction is inferred from a
    /// term's shape, and no ordinary rewrite becomes a projection candidate.
    pub(crate) fn match_projection_relation_accounted<C>(
        &self,
        request: SemanticProjectionMatchRequest<'_>,
        mut is_cancelled: C,
    ) -> (SemanticMatchDecision, u64, SetAutomatonStats)
    where
        C: FnMut() -> bool,
    {
        let SemanticProjectionMatchRequest {
            image,
            projection,
            direction,
            granted_rights,
            egraph,
            root,
            limits,
        } = request;
        if !granted_rights.contains(LanguageRight::Match) || egraph.nodes(root).is_empty() {
            return (
                SemanticMatchDecision::Refuted(SemanticMatchRefutation::RequestRejected),
                0,
                SetAutomatonStats::default(),
            );
        }
        if image.abi != PROJECTED_THEORY_IMAGE_ABI_V1
            || image.execution.language_fingerprint != image.projected_language_fingerprint
            || self.ordinary_rule_count != image.base_rule_count
        {
            return (
                SemanticMatchDecision::Undetermined {
                    reason: SemanticMatchUndetermined::InvalidImageEvidence,
                    work: 0,
                    stats: SetAutomatonStats::default(),
                },
                0,
                SetAutomatonStats::default(),
            );
        }
        let (fingerprint, hash_work) = if let Some(witness) = self
            .installed_projected_image
            .as_ref()
            .filter(|witness| witness.same_image(image))
        {
            (witness.execution_fingerprint(), 0)
        } else {
            match image
                .execution
                .fingerprint_accounted(limits.work, &mut is_cancelled)
            {
                Ok(result) => result,
                Err(error) => {
                    let reason = match &error {
                        AccountedTheoryFingerprintError::WorkBudgetExhausted { .. } => {
                            SemanticMatchUndetermined::WorkBudgetExhausted
                        },
                        AccountedTheoryFingerprintError::Cancelled { .. } => {
                            SemanticMatchUndetermined::Cancelled
                        },
                        AccountedTheoryFingerprintError::Image { .. } => {
                            SemanticMatchUndetermined::InvalidImageEvidence
                        },
                    };
                    let work = error.work();
                    return (
                        SemanticMatchDecision::Undetermined {
                            reason,
                            work,
                            stats: SetAutomatonStats::default(),
                        },
                        work,
                        SetAutomatonStats::default(),
                    );
                },
            }
        };
        if Some(fingerprint) != self.projected_execution_fingerprint {
            return (
                SemanticMatchDecision::Undetermined {
                    reason: SemanticMatchUndetermined::InvalidImageEvidence,
                    work: hash_work,
                    stats: SetAutomatonStats::default(),
                },
                hash_work,
                SetAutomatonStats::default(),
            );
        }
        let Some(relation_work) = u64::try_from(image.relations.len())
            .ok()
            .and_then(|count| hash_work.checked_add(count))
        else {
            return (
                SemanticMatchDecision::Undetermined {
                    reason: SemanticMatchUndetermined::InvalidImageEvidence,
                    work: hash_work,
                    stats: SetAutomatonStats::default(),
                },
                hash_work,
                SetAutomatonStats::default(),
            );
        };
        if relation_work > limits.work {
            return (
                SemanticMatchDecision::Undetermined {
                    reason: SemanticMatchUndetermined::WorkBudgetExhausted,
                    work: hash_work,
                    stats: SetAutomatonStats::default(),
                },
                hash_work,
                SetAutomatonStats::default(),
            );
        }
        let Some(relation) = image
            .relations
            .iter()
            .find(|relation| relation.projection == projection && relation.direction == direction)
        else {
            return (
                SemanticMatchDecision::Refuted(SemanticMatchRefutation::RequestRejected),
                relation_work,
                SetAutomatonStats::default(),
            );
        };
        let ProjectionRelationBodyImageV1::Rules(rows) = &relation.body else {
            return (
                SemanticMatchDecision::Refuted(SemanticMatchRefutation::RequestRejected),
                relation_work,
                SetAutomatonStats::default(),
            );
        };
        // Charge the relation scan, row inspection, and full selected-program
        // bitmap before allocating or traversing them. Hashing above is also
        // charged, so no generic projected-image path gets a free validation.
        let Some(setup_work) = u64::try_from(rows.len())
            .ok()
            .and_then(|count| {
                u64::try_from(image.execution.rules.len())
                    .ok()
                    .and_then(|rules| count.checked_add(rules))
            })
            .and_then(|count| relation_work.checked_add(count))
        else {
            return (
                SemanticMatchDecision::Undetermined {
                    reason: SemanticMatchUndetermined::InvalidImageEvidence,
                    work: relation_work,
                    stats: SetAutomatonStats::default(),
                },
                relation_work,
                SetAutomatonStats::default(),
            );
        };
        if setup_work > limits.work {
            return (
                SemanticMatchDecision::Undetermined {
                    reason: SemanticMatchUndetermined::WorkBudgetExhausted,
                    work: relation_work,
                    stats: SetAutomatonStats::default(),
                },
                relation_work,
                SetAutomatonStats::default(),
            );
        }
        let mut selected = Vec::new();
        if selected
            .try_reserve_exact(image.execution.rules.len())
            .is_err()
        {
            return (
                SemanticMatchDecision::Undetermined {
                    reason: SemanticMatchUndetermined::AllocationFailed,
                    work: setup_work,
                    stats: SetAutomatonStats::default(),
                },
                setup_work,
                SetAutomatonStats::default(),
            );
        }
        selected.resize(image.execution.rules.len(), false);
        for row in rows {
            let Some(rule) = image
                .execution
                .rules
                .get(row.program.0 as usize)
                .filter(|rule| {
                    rule.id == row.program
                        && matches!(rule.origin, TheoryRuleOriginV1::Rewrite { .. })
                })
            else {
                return (
                    SemanticMatchDecision::Undetermined {
                        reason: SemanticMatchUndetermined::InvalidImageEvidence,
                        work: setup_work,
                        stats: SetAutomatonStats::default(),
                    },
                    setup_work,
                    SetAutomatonStats::default(),
                );
            };
            let Some(slot) = selected.get_mut(row.program.0 as usize) else {
                return (
                    SemanticMatchDecision::Undetermined {
                        reason: SemanticMatchUndetermined::InvalidImageEvidence,
                        work: setup_work,
                        stats: SetAutomatonStats::default(),
                    },
                    setup_work,
                    SetAutomatonStats::default(),
                );
            };
            if row.program.0 < image.base_rule_count
                || *slot
                || rule.terms.get(rule.left.0 as usize).map(|term| term.sort)
                    != Some(relation.input_sort)
                || rule.terms.get(rule.right.0 as usize).map(|term| term.sort)
                    != Some(relation.output_sort)
            {
                return (
                    SemanticMatchDecision::Undetermined {
                        reason: SemanticMatchUndetermined::InvalidImageEvidence,
                        work: setup_work,
                        stats: SetAutomatonStats::default(),
                    },
                    setup_work,
                    SetAutomatonStats::default(),
                );
            }
            *slot = true;
        }
        self.match_transition_rules_accounted(
            TransitionRuleSelection::SelectedPrograms(&selected),
            TransitionRuleMatchRequest {
                image: &image.execution,
                egraph,
                root,
                limits,
                input_sort: relation.input_sort,
            },
            setup_work,
            is_cancelled,
        )
    }

    /// Match one action at one canonical root under explicit authority and
    /// work bounds. Nested redexes found by the shared e-graph scan are not
    /// action successors of `root` and are discarded before publication.
    pub(crate) fn match_action_accounted<C>(
        &self,
        action_id: TheoryActionId,
        request: SemanticActionMatchRequest<'_>,
        is_cancelled: C,
    ) -> (SemanticMatchDecision, u64, SetAutomatonStats)
    where
        C: FnMut() -> bool,
    {
        let mut work = 0;
        let mut stats = SetAutomatonStats::default();
        let decision = (|| {
            let SemanticActionMatchRequest {
                image,
                granted_rights,
                egraph,
                root,
                limits,
            } = request;
            let Some(action) = image
                .actions
                .get(action_id.0 as usize)
                .filter(|candidate| candidate.id == action_id)
            else {
                return SemanticMatchDecision::Refuted(SemanticMatchRefutation::RequestRejected);
            };
            if !action.required_rights.is_subset_of(granted_rights) || egraph.nodes(root).is_empty()
            {
                return SemanticMatchDecision::Refuted(SemanticMatchRefutation::RequestRejected);
            }

            let [input_sort] = action.domain.as_slice() else {
                return SemanticMatchDecision::Undetermined {
                    reason: SemanticMatchUndetermined::InvalidImageEvidence,
                    work: 0,
                    stats: SetAutomatonStats::default(),
                };
            };
            if action.transitions.is_empty() {
                return SemanticMatchDecision::Undetermined {
                    reason: SemanticMatchUndetermined::InvalidImageEvidence,
                    work: 0,
                    stats: SetAutomatonStats::default(),
                };
            }
            for (index, rule_id) in action.transitions.iter().enumerate() {
                if action.transitions[..index].contains(rule_id) {
                    return SemanticMatchDecision::Undetermined {
                        reason: SemanticMatchUndetermined::InvalidImageEvidence,
                        work: 0,
                        stats: SetAutomatonStats::default(),
                    };
                }
                let Some(rule) = image.rules.get(rule_id.0 as usize).filter(|candidate| {
                    candidate.id == *rule_id
                        && candidate.disposition == TheoryRuleDispositionV1::Executable
                }) else {
                    return SemanticMatchDecision::Undetermined {
                        reason: SemanticMatchUndetermined::InvalidImageEvidence,
                        work: 0,
                        stats: SetAutomatonStats::default(),
                    };
                };
                let Some(source) = rule.terms.get(rule.left.0 as usize) else {
                    return SemanticMatchDecision::Undetermined {
                        reason: SemanticMatchUndetermined::InvalidImageEvidence,
                        work: 0,
                        stats: SetAutomatonStats::default(),
                    };
                };
                let Some(target) = rule.terms.get(rule.right.0 as usize) else {
                    return SemanticMatchDecision::Undetermined {
                        reason: SemanticMatchUndetermined::InvalidImageEvidence,
                        work: 0,
                        stats: SetAutomatonStats::default(),
                    };
                };
                if source.sort != *input_sort || target.sort != action.codomain {
                    return SemanticMatchDecision::Undetermined {
                        reason: SemanticMatchUndetermined::InvalidImageEvidence,
                        work: 0,
                        stats: SetAutomatonStats::default(),
                    };
                }
            }
            let (decision, child_work, child_stats) = self.match_transition_rules_accounted(
                TransitionRuleSelection::ActionRules(&action.transitions),
                TransitionRuleMatchRequest {
                    image,
                    egraph,
                    root,
                    limits,
                    input_sort: *input_sort,
                },
                0,
                is_cancelled,
            );
            work = child_work;
            stats = child_stats;
            decision
        })();
        (decision, work, stats)
    }

    pub(crate) fn match_rewrite_relation_accounted<C>(
        &self,
        sort: TheorySortId,
        request: SemanticActionMatchRequest<'_>,
        is_cancelled: C,
    ) -> (SemanticMatchDecision, u64, SetAutomatonStats)
    where
        C: FnMut() -> bool,
    {
        self.match_selected_rewrite_relation_accounted(None, sort, request, is_cancelled)
    }

    /// Match one rewrite relation on `sort`. `graph` selects the relation:
    /// `None` is the unnamed relation and `Some(graph)` is the roster of that
    /// rewrite graph. Both selections require the `Reduce` right and use the
    /// same accounting.
    fn match_selected_rewrite_relation_accounted<C>(
        &self,
        graph: Option<TheorySortId>,
        sort: TheorySortId,
        request: SemanticActionMatchRequest<'_>,
        is_cancelled: C,
    ) -> (SemanticMatchDecision, u64, SetAutomatonStats)
    where
        C: FnMut() -> bool,
    {
        let mut work = 0;
        let mut stats = SetAutomatonStats::default();
        let decision = (|| {
            let SemanticActionMatchRequest {
                image,
                granted_rights,
                egraph,
                root,
                limits,
            } = request;
            if !granted_rights.contains(LanguageRight::Reduce) || egraph.nodes(root).is_empty() {
                return SemanticMatchDecision::Refuted(SemanticMatchRefutation::RequestRejected);
            }
            let (decision, child_work, child_stats) = self.match_transition_rules_accounted(
                TransitionRuleSelection::RewriteRelation {
                    sort,
                    upper_exclusive: self.ordinary_rule_count,
                    membership: self.graph_membership(),
                    graph,
                },
                TransitionRuleMatchRequest {
                    image,
                    egraph,
                    root,
                    limits,
                    input_sort: sort,
                },
                0,
                is_cancelled,
            );
            work = child_work;
            stats = child_stats;
            decision
        })();
        (decision, work, stats)
    }

    fn match_transition_rules_accounted<C>(
        &self,
        selection: TransitionRuleSelection<'_>,
        request: TransitionRuleMatchRequest<'_>,
        initial_work: u64,
        mut is_cancelled: C,
    ) -> (SemanticMatchDecision, u64, SetAutomatonStats)
    where
        C: FnMut() -> bool,
    {
        let mut work = initial_work;
        let mut stats = SetAutomatonStats::default();
        let decision = (|| {
            let TransitionRuleMatchRequest { image, egraph, root, limits, input_sort } = request;
            let (validation, validation_work) = validate_ground_term_observation_accounted(
                image,
                egraph,
                root,
                input_sort,
                SemanticInputLimits {
                    work: limits.work,
                    nodes: limits.term_nodes,
                    bytes: limits.term_bytes,
                },
                initial_work,
                &mut is_cancelled,
            );
            work = validation_work;
            let requires_semantic_matching = match validation {
                Ok(observed) => observed,
                Err(reason) => {
                    return match reason {
                        SemanticMatchUndetermined::InvalidImageEvidence => {
                            SemanticMatchDecision::Refuted(SemanticMatchRefutation::RequestRejected)
                        },
                        reason => SemanticMatchDecision::Undetermined {
                            reason,
                            work,
                            stats: SetAutomatonStats::default(),
                        },
                    };
                },
            };
            let Some(remaining_work) = limits.work.checked_sub(validation_work) else {
                return SemanticMatchDecision::Undetermined {
                    reason: SemanticMatchUndetermined::InvalidImageEvidence,
                    work: validation_work,
                    stats: SetAutomatonStats::default(),
                };
            };

            let (scanned_matches, scan_stats) = if requires_semantic_matching {
                (Vec::new(), SetAutomatonStats::default())
            } else {
                let scan = match self.transition_automaton.search_eclass_bounded(
                    egraph,
                    root,
                    remaining_work,
                    &mut is_cancelled,
                ) {
                    Ok(scan) => scan,
                    Err(failure) => {
                        stats = failure.stats;
                        let Some(total) = validation_work.checked_add(failure.work) else {
                            return SemanticMatchDecision::Undetermined {
                                reason: SemanticMatchUndetermined::InvalidImageEvidence,
                                work: validation_work,
                                stats: failure.stats,
                            };
                        };
                        work = total;
                        return SemanticMatchDecision::Undetermined {
                            reason: semantic_stop_reason(failure.reason),
                            work,
                            stats: failure.stats,
                        };
                    },
                };

                // Capture completed scan work before any fallible rule selection or allocation.
                if let Err(reason) = absorb_matcher_accounting(
                    &mut work,
                    limits.work,
                    &mut stats,
                    scan.work,
                    scan.run.stats,
                ) {
                    return SemanticMatchDecision::Undetermined { reason, work, stats };
                }
                (scan.run.matches, scan.run.stats)
            };
            // The rule-selection scan and entries-by-rule table are full-image
            // work even when the requested relation contains few rules.
            let Some(preparation) = u64::try_from(image.rules.len())
                .ok()
                .and_then(|rules| {
                    u64::try_from(image.patterns.entries.len())
                        .ok()
                        .and_then(|entries| rules.checked_add(entries))
                })
                .and_then(|count| work.checked_add(count))
            else {
                return SemanticMatchDecision::Undetermined {
                    reason: SemanticMatchUndetermined::InvalidImageEvidence,
                    work,
                    stats,
                };
            };
            if preparation > limits.work {
                return SemanticMatchDecision::Undetermined {
                    reason: SemanticMatchUndetermined::WorkBudgetExhausted,
                    work,
                    stats,
                };
            }
            work = preparation;
            let mut selected_count = 0usize;
            for rule in &image.rules {
                match selection.includes(rule) {
                    Ok(true) => {
                        let Some(next) = selected_count.checked_add(1) else {
                            return SemanticMatchDecision::Undetermined {
                                reason: SemanticMatchUndetermined::InvalidImageEvidence,
                                work,
                                stats: scan_stats,
                            };
                        };
                        selected_count = next;
                    },
                    Ok(false) => {},
                    Err(reason) => {
                        return SemanticMatchDecision::Undetermined {
                            reason,
                            work,
                            stats: scan_stats,
                        };
                    },
                }
            }
            let mut entries_by_rule = Vec::new();
            if entries_by_rule
                .try_reserve_exact(image.rules.len())
                .is_err()
            {
                return SemanticMatchDecision::Undetermined {
                    reason: SemanticMatchUndetermined::AllocationFailed,
                    work,
                    stats: scan_stats,
                };
            }
            entries_by_rule.extend((0..image.rules.len()).map(|_| None));
            for entry in &image.patterns.entries {
                let Some(slot) = entries_by_rule.get_mut(entry.rule.0 as usize) else {
                    return SemanticMatchDecision::Undetermined {
                        reason: SemanticMatchUndetermined::InvalidImageEvidence,
                        work,
                        stats: scan_stats,
                    };
                };
                if slot.replace(entry).is_some() {
                    return SemanticMatchDecision::Undetermined {
                        reason: SemanticMatchUndetermined::InvalidImageEvidence,
                        work,
                        stats: scan_stats,
                    };
                }
            }
            let mut matches = Vec::new();
            if matches
                .try_reserve(selected_count.min(limits.outputs))
                .is_err()
            {
                return SemanticMatchDecision::Undetermined {
                    reason: SemanticMatchUndetermined::AllocationFailed,
                    work,
                    stats,
                };
            }
            for matched in scanned_matches {
                if is_cancelled() {
                    return SemanticMatchDecision::Undetermined {
                        reason: SemanticMatchUndetermined::Cancelled,
                        work,
                        stats,
                    };
                }
                if work == limits.work {
                    return SemanticMatchDecision::Undetermined {
                        reason: SemanticMatchUndetermined::WorkBudgetExhausted,
                        work,
                        stats,
                    };
                }
                work += 1;
                let Ok(rule_id) = u32::try_from(matched.pattern.0).map(TheoryRuleProgramId) else {
                    return SemanticMatchDecision::Undetermined {
                        reason: SemanticMatchUndetermined::InvalidImageEvidence,
                        work,
                        stats,
                    };
                };
                let Some(rule) = image
                    .rules
                    .get(rule_id.0 as usize)
                    .filter(|candidate| candidate.id == rule_id)
                else {
                    return SemanticMatchDecision::Undetermined {
                        reason: SemanticMatchUndetermined::InvalidImageEvidence,
                        work,
                        stats,
                    };
                };
                let selected = match selection.includes(rule) {
                    Ok(selected) => selected,
                    Err(reason) => {
                        return SemanticMatchDecision::Undetermined { reason, work, stats };
                    },
                };
                if !selected || !egraph.equiv(matched.root, root) {
                    continue;
                }
                let Some(entry) = entries_by_rule
                    .get(rule_id.0 as usize)
                    .and_then(|entry| *entry)
                else {
                    return SemanticMatchDecision::Undetermined {
                        reason: SemanticMatchUndetermined::InvalidImageEvidence,
                        work,
                        stats,
                    };
                };
                let substitution = match project_automaton_substitution(
                    &entry.slot_variables,
                    &matched.subst,
                    egraph,
                    &mut work,
                    limits.work,
                    &mut is_cancelled,
                ) {
                    Ok(substitution) => substitution,
                    Err(reason) => {
                        return SemanticMatchDecision::Undetermined { reason, work, stats };
                    },
                };
                if matches.len() == limits.outputs {
                    return SemanticMatchDecision::Undetermined {
                        reason: SemanticMatchUndetermined::OutputLimitExceeded,
                        work,
                        stats,
                    };
                }
                if matches.try_reserve(1).is_err() {
                    return SemanticMatchDecision::Undetermined {
                        reason: SemanticMatchUndetermined::AllocationFailed,
                        work,
                        stats,
                    };
                }
                matches.push(SemanticRuleMatch {
                    rule: rule_id,
                    root: egraph.find(matched.root),
                    substitution,
                });
            }

            for rule in &image.rules {
                let selected = match selection.includes(rule) {
                    Ok(selected) => selected,
                    Err(reason) => {
                        return SemanticMatchDecision::Undetermined { reason, work, stats };
                    },
                };
                if !selected {
                    continue;
                }
                let rule_id = rule.id;
                let Some(entry) = entries_by_rule.get(rule_id.0 as usize) else {
                    return SemanticMatchDecision::Undetermined {
                        reason: SemanticMatchUndetermined::InvalidImageEvidence,
                        work,
                        stats,
                    };
                };
                if entry.is_some() && !requires_semantic_matching {
                    continue;
                }
                // Batch MS3 (scope bridge): an `Abstraction` pattern that meets
                // an installed `Scope` requests an opened body. The evaluator
                // reads an immutable graph, so each pass records its requests,
                // the graph materializes them, and the next pass unifies again
                // from the start. A pass without a request is final.
                let mut scope_openings = scope_bridge::ScopeOpenings::enabled();
                let (projected, synthetic_terms) = loop {
                    let mut evaluator = HornEvaluator {
                        image,
                        egraph,
                        work,
                        work_limit: limits.work,
                        ground_key_nodes: limits.term_nodes,
                        ground_key_bytes: limits.term_bytes,
                        ground_key_limit_reason: SemanticMatchUndetermined::InputLimitExceeded,
                        is_cancelled: &mut is_cancelled,
                        synthetic_terms: Vec::new(),
                        lexical_scopes: Vec::new(),
                        collection_states: Vec::new(),
                        comprehension_states: Vec::new(),
                        derived_collections: Vec::new(),
                        next_activation: 0,
                        scope_openings,
                    };
                    let activation = match evaluator.fresh_activation() {
                        Ok(activation) => activation,
                        Err(reason) => {
                            work = evaluator.work;
                            return SemanticMatchDecision::Undetermined { reason, work, stats };
                        },
                    };
                    let equation = [(
                        HornTermRef::Clause {
                            activation,
                            rule: HornRuleRef::Transition(rule.id),
                            term: rule.left,
                            scope: None,
                        },
                        HornTermRef::Ground { class: root, sort: input_sort },
                    )];
                    let horn_substitutions =
                        match evaluator.unify_all(&equation, &Vec::new(), limits.frontier) {
                            Ok(substitutions) => substitutions,
                            Err(reason) => {
                                work = evaluator.work;
                                return SemanticMatchDecision::Undetermined { reason, work, stats };
                            },
                        };
                    if horn_substitutions.len() > limits.outputs.saturating_sub(matches.len()) {
                        work = evaluator.work;
                        return SemanticMatchDecision::Undetermined {
                            reason: SemanticMatchUndetermined::OutputLimitExceeded,
                            work,
                            stats,
                        };
                    }
                    let mut projected = Vec::new();
                    if projected
                        .try_reserve_exact(horn_substitutions.len())
                        .is_err()
                    {
                        work = evaluator.work;
                        return SemanticMatchDecision::Undetermined {
                            reason: SemanticMatchUndetermined::AllocationFailed,
                            work,
                            stats,
                        };
                    }
                    for substitution in &horn_substitutions {
                        match evaluator.project_transition_substitution(
                            rule,
                            activation,
                            substitution,
                        ) {
                            Ok(substitution) => projected.push(substitution),
                            Err(reason) => {
                                work = evaluator.work;
                                return SemanticMatchDecision::Undetermined { reason, work, stats };
                            },
                        }
                    }
                    work = evaluator.work;
                    let synthetic_terms = std::mem::take(&mut evaluator.synthetic_terms);
                    scope_openings = std::mem::take(&mut evaluator.scope_openings);
                    drop(evaluator);
                    if !scope_openings.has_requests() {
                        break (projected, synthetic_terms);
                    }
                    if let Err(reason) = scope_openings.materialize(
                        image,
                        egraph,
                        root,
                        &mut work,
                        TermConstructionLimits {
                            work: limits.work,
                            nodes: limits.term_nodes,
                            bytes: limits.term_bytes,
                        },
                        &mut is_cancelled,
                    ) {
                        return SemanticMatchDecision::Undetermined { reason, work, stats };
                    }
                };
                for projected in projected {
                    let substitution = match materialize_horn_substitution(
                        egraph,
                        &synthetic_terms,
                        &projected,
                        &mut work,
                        TermConstructionLimits {
                            work: limits.work,
                            nodes: limits.term_nodes,
                            bytes: limits.term_bytes,
                        },
                        &mut is_cancelled,
                    ) {
                        Ok(substitution) => substitution,
                        Err(reason) => {
                            return SemanticMatchDecision::Undetermined { reason, work, stats };
                        },
                    };
                    // Batch MS3: a value may depend on an opened binder only
                    // within its allowance (`check_dependency_bound`).
                    match scope_bridge::admits_dependencies(
                        scope_bridge::DependencyCheck {
                            rule,
                            substitution: &substitution,
                            redex: root,
                        },
                        egraph,
                        &mut work,
                        limits.work,
                        &mut is_cancelled,
                    ) {
                        Ok(true) => {},
                        Ok(false) => continue,
                        Err(reason) => {
                            return SemanticMatchDecision::Undetermined { reason, work, stats };
                        },
                    }
                    if matches.len() == limits.outputs {
                        return SemanticMatchDecision::Undetermined {
                            reason: SemanticMatchUndetermined::OutputLimitExceeded,
                            work,
                            stats,
                        };
                    }
                    if matches.try_reserve(1).is_err() {
                        return SemanticMatchDecision::Undetermined {
                            reason: SemanticMatchUndetermined::AllocationFailed,
                            work,
                            stats,
                        };
                    }
                    matches.push(SemanticRuleMatch {
                        rule: rule_id,
                        root: egraph.find(root),
                        substitution: substitution.into_iter().collect(),
                    });
                }
            }

            if matches.is_empty() {
                SemanticMatchDecision::Refuted(SemanticMatchRefutation::NoTransition)
            } else {
                SemanticMatchDecision::Proven(ProvenSemanticMatches { matches, work, stats })
            }
        })();
        (decision, work, stats)
    }

    /// Match the conclusions of one ground judgment query without publishing
    /// a proof. The synthetic judgment application is evaluated as a virtual
    /// root, so querying cannot mutate the caller's semantic e-graph.
    ///
    /// `Check` authorizes verification and `SearchProof` authorizes exploring
    /// rule alternatives. Possessing parse, reduce, or reflected grammar data
    /// alone is intentionally insufficient.
    pub fn match_judgment_heads<C>(
        &self,
        request: SemanticJudgmentHeadRequest<'_>,
        is_cancelled: C,
    ) -> SemanticJudgmentHeadDecision
    where
        C: FnMut() -> bool,
    {
        self.match_judgment_heads_accounted(request, is_cancelled).0
    }

    pub(crate) fn match_judgment_heads_accounted<C>(
        &self,
        request: SemanticJudgmentHeadRequest<'_>,
        mut is_cancelled: C,
    ) -> (SemanticJudgmentHeadDecision, u64, SetAutomatonStats)
    where
        C: FnMut() -> bool,
    {
        let mut work = 0;
        let mut stats = SetAutomatonStats::default();
        let decision = (|| {
            let SemanticJudgmentHeadRequest {
                image,
                judgment,
                granted_rights,
                egraph,
                arguments,
                work_limit,
            } = request;
            let Some(judgment_image) = image
                .judgments
                .get(judgment.0 as usize)
                .filter(|candidate| candidate.id == judgment)
            else {
                return SemanticJudgmentHeadDecision::Refuted(
                    SemanticMatchRefutation::RequestRejected,
                );
            };
            if !granted_rights.contains(LanguageRight::Check)
                || !granted_rights.contains(LanguageRight::SearchProof)
                || arguments.len() != judgment_image.arguments.len()
                || arguments
                    .iter()
                    .any(|argument| egraph.nodes(*argument).is_empty())
            {
                return SemanticJudgmentHeadDecision::Refuted(
                    SemanticMatchRefutation::RequestRejected,
                );
            }

            let operator =
                theory_operator_to_machine(&TheoryImageOperatorV1::Judgment { judgment });
            let scan = match self.judgment_automaton.search_application_bounded(
                egraph,
                &operator,
                arguments,
                work_limit,
                &mut is_cancelled,
            ) {
                Ok(scan) => scan,
                Err(failure) => {
                    work = failure.work;
                    stats = failure.stats;
                    return SemanticJudgmentHeadDecision::Undetermined {
                        reason: semantic_stop_reason(failure.reason),
                        work: failure.work,
                        stats: failure.stats,
                    };
                },
            };

            work = scan.work;
            stats = scan.run.stats;
            let selected: BTreeSet<_> = judgment_image.rules.iter().copied().collect();
            let entries: BTreeMap<_, _> = image
                .judgment_patterns
                .entries
                .iter()
                .map(|entry| (entry.rule, entry))
                .collect();
            let mut matches = Vec::new();
            for matched in scan.run.matches {
                if let Err(reason) = charge_work(&mut work, work_limit, &mut is_cancelled) {
                    return SemanticJudgmentHeadDecision::Undetermined { reason, work, stats };
                }
                let Ok(rule_id) = u32::try_from(matched.pattern.0).map(TheoryJudgmentRuleProgramId)
                else {
                    return SemanticJudgmentHeadDecision::Undetermined {
                        reason: SemanticMatchUndetermined::InvalidImageEvidence,
                        work,
                        stats,
                    };
                };
                if !selected.contains(&rule_id) {
                    continue;
                }
                let Some(rule) = image
                    .judgment_rules
                    .get(rule_id.0 as usize)
                    .filter(|candidate| candidate.id == rule_id && candidate.owner == judgment)
                else {
                    return SemanticJudgmentHeadDecision::Undetermined {
                        reason: SemanticMatchUndetermined::InvalidImageEvidence,
                        work,
                        stats,
                    };
                };
                let Some(entry) = entries.get(&rule.id) else {
                    return SemanticJudgmentHeadDecision::Undetermined {
                        reason: SemanticMatchUndetermined::InvalidImageEvidence,
                        work,
                        stats,
                    };
                };
                let substitution = match project_automaton_substitution(
                    &entry.slot_variables,
                    &matched.subst,
                    egraph,
                    &mut work,
                    work_limit,
                    &mut is_cancelled,
                ) {
                    Ok(substitution) => substitution,
                    Err(reason) => {
                        return SemanticJudgmentHeadDecision::Undetermined { reason, work, stats };
                    },
                };
                if matches.try_reserve(1).is_err() {
                    return SemanticJudgmentHeadDecision::Undetermined {
                        reason: SemanticMatchUndetermined::AllocationFailed,
                        work,
                        stats,
                    };
                }
                matches.push(SemanticJudgmentHeadMatch { rule: rule.id, substitution });
            }

            if matches.is_empty() {
                SemanticJudgmentHeadDecision::Refuted(SemanticMatchRefutation::NoTransition)
            } else {
                SemanticJudgmentHeadDecision::Proven(ProvenSemanticJudgmentHeads {
                    matches,
                    work,
                    stats,
                })
            }
        })();
        (decision, work, stats)
    }

    /// Search a checked Horn program for proofs of one ground judgment.
    ///
    /// The frontier is FIFO, every clause activation receives a globally fresh
    /// variable namespace, and every branch owns its substitution and proof
    /// trace. Results remain private until the frontier is completely explored;
    /// cancellation, exhaustion, malformed evidence, or a bound failure
    /// discards every proof accumulated so far.
    pub fn prove_ground_judgment<C>(
        &self,
        request: SemanticJudgmentProofRequest<'_>,
        is_cancelled: C,
    ) -> SemanticJudgmentDecision
    where
        C: FnMut() -> bool,
    {
        self.prove_ground_judgment_accounted(request, is_cancelled)
            .0
    }

    pub(crate) fn prove_ground_judgment_accounted<C>(
        &self,
        request: SemanticJudgmentProofRequest<'_>,
        is_cancelled: C,
    ) -> (SemanticJudgmentDecision, u64, SetAutomatonStats)
    where
        C: FnMut() -> bool,
    {
        let mut work = 0;
        let mut stats = SetAutomatonStats::default();
        let decision = (|| {
            let SemanticJudgmentProofRequest {
                image,
                judgment,
                granted_rights,
                egraph,
                arguments,
                limits,
            } = request;
            let Some(declaration) = image
                .judgments
                .get(judgment.0 as usize)
                .filter(|candidate| candidate.id == judgment)
            else {
                return SemanticJudgmentDecision::Refuted(SemanticMatchRefutation::RequestRejected);
            };
            if !granted_rights.contains(LanguageRight::Check)
                || !granted_rights.contains(LanguageRight::SearchProof)
                || arguments.len() != declaration.arguments.len()
            {
                return SemanticJudgmentDecision::Refuted(SemanticMatchRefutation::RequestRejected);
            }
            let image_fingerprint = match image.fingerprint() {
                Ok(fingerprint) => fingerprint,
                Err(_) => {
                    return SemanticJudgmentDecision::Undetermined {
                        reason: SemanticMatchUndetermined::InvalidImageEvidence,
                        work: 0,
                        stats: SetAutomatonStats::default(),
                    };
                },
            };
            let mut evaluator = HornEvaluator {
                image,
                egraph,
                work: 0,
                work_limit: limits.work,
                ground_key_nodes: limits.term_nodes,
                ground_key_bytes: limits.term_bytes,
                ground_key_limit_reason: SemanticMatchUndetermined::InputLimitExceeded,
                is_cancelled,
                synthetic_terms: Vec::new(),
                lexical_scopes: Vec::new(),
                collection_states: Vec::new(),
                comprehension_states: Vec::new(),
                derived_collections: Vec::new(),
                next_activation: 0,
                scope_openings: Default::default(),
            };
            let decision = (|| {
                let mut argument_keys = Vec::new();
                if argument_keys.try_reserve_exact(arguments.len()).is_err() {
                    return SemanticJudgmentDecision::Undetermined {
                        reason: SemanticMatchUndetermined::AllocationFailed,
                        work: evaluator.work,
                        stats: SetAutomatonStats::default(),
                    };
                }
                let mut requires_semantic_matching = false;
                for (&argument, &sort) in arguments.iter().zip(&declaration.arguments) {
                    match evaluator.validate_ground_term_observation(argument, sort) {
                        Ok(observed) => requires_semantic_matching |= observed,
                        Err(SemanticMatchUndetermined::InvalidImageEvidence) => {
                            return SemanticJudgmentDecision::Refuted(
                                SemanticMatchRefutation::RequestRejected,
                            );
                        },
                        Err(reason) => {
                            return SemanticJudgmentDecision::Undetermined {
                                reason,
                                work: evaluator.work,
                                stats: SetAutomatonStats::default(),
                            };
                        },
                    }
                    match exact_ground_key(
                        egraph,
                        argument,
                        &mut evaluator.work,
                        GroundKeyLimits {
                            work: limits.work,
                            nodes: limits.term_nodes,
                            bytes: limits.term_bytes,
                            limit_reason: SemanticMatchUndetermined::InputLimitExceeded,
                        },
                        &mut evaluator.is_cancelled,
                    ) {
                        Ok(key) => argument_keys.push(key.as_bytes().to_vec()),
                        Err(SemanticMatchUndetermined::InvalidImageEvidence) => {
                            return SemanticJudgmentDecision::Refuted(
                                SemanticMatchRefutation::RequestRejected,
                            );
                        },
                        Err(reason) => {
                            return SemanticJudgmentDecision::Undetermined {
                                reason,
                                work: evaluator.work,
                                stats: SetAutomatonStats::default(),
                            };
                        },
                    }
                }

                let mut root_terms = Vec::new();
                if root_terms.try_reserve_exact(arguments.len()).is_err() {
                    return SemanticJudgmentDecision::Undetermined {
                        reason: SemanticMatchUndetermined::AllocationFailed,
                        work: evaluator.work,
                        stats: SetAutomatonStats::default(),
                    };
                }
                for ((&class, &sort), _) in arguments
                    .iter()
                    .zip(&declaration.arguments)
                    .zip(&argument_keys)
                {
                    root_terms.push(HornTermRef::Ground { class: egraph.find(class), sort });
                }
                let mut root_goals = VecDeque::new();
                if root_goals.try_reserve_exact(1).is_err() {
                    return SemanticJudgmentDecision::Undetermined {
                        reason: SemanticMatchUndetermined::AllocationFailed,
                        work: evaluator.work,
                        stats: SetAutomatonStats::default(),
                    };
                }
                root_goals.push_back(HornGoal {
                    judgment,
                    terms: root_terms,
                    parent_activation: None,
                    premise_index: None,
                });
                let mut frontier = VecDeque::new();
                if frontier.try_reserve_exact(1).is_err() {
                    return SemanticJudgmentDecision::Undetermined {
                        reason: SemanticMatchUndetermined::AllocationFailed,
                        work: evaluator.work,
                        stats: SetAutomatonStats::default(),
                    };
                }
                frontier.push_back(HornBranch {
                    goals: root_goals,
                    substitution: Vec::new(),
                    steps: Vec::new(),
                });
                let mut proofs = Vec::new();

                while let Some(mut branch) = frontier.pop_front() {
                    if let Err(reason) = evaluator.charge() {
                        return SemanticJudgmentDecision::Undetermined {
                            reason,
                            work: evaluator.work,
                            stats,
                        };
                    }
                    let Some(goal) = branch.goals.pop_front() else {
                        if proofs.len() == limits.proofs {
                            return SemanticJudgmentDecision::Undetermined {
                                reason: SemanticMatchUndetermined::ProofLimitExceeded,
                                work: evaluator.work,
                                stats,
                            };
                        }
                        let arguments = match clone_byte_vectors(&argument_keys) {
                            Ok(arguments) => arguments,
                            Err(reason) => {
                                return SemanticJudgmentDecision::Undetermined {
                                    reason,
                                    work: evaluator.work,
                                    stats,
                                };
                            },
                        };
                        proofs.push(SemanticJudgmentProofReceipt {
                            language_fingerprint: image.language_fingerprint,
                            theory_fingerprint: image.theory_fingerprint,
                            image_fingerprint,
                            judgment,
                            arguments,
                            steps: branch.steps,
                            work: 0,
                        });
                        continue;
                    };
                    let Some(goal_declaration) = image
                        .judgments
                        .get(goal.judgment.0 as usize)
                        .filter(|candidate| candidate.id == goal.judgment)
                    else {
                        return SemanticJudgmentDecision::Undetermined {
                            reason: SemanticMatchUndetermined::InvalidImageEvidence,
                            work: evaluator.work,
                            stats,
                        };
                    };
                    if goal.terms.len() != goal_declaration.arguments.len() {
                        return SemanticJudgmentDecision::Undetermined {
                            reason: SemanticMatchUndetermined::InvalidImageEvidence,
                            work: evaluator.work,
                            stats,
                        };
                    }

                    let accelerated_arguments = if requires_semantic_matching {
                        Ok(None)
                    } else {
                        evaluator.ground_arguments(&goal, &branch.substitution)
                    };
                    let candidate_rules = match accelerated_arguments {
                        Ok(Some(ground_arguments)) => {
                            let Some(remaining) = limits.work.checked_sub(evaluator.work) else {
                                return SemanticJudgmentDecision::Undetermined {
                                    reason: SemanticMatchUndetermined::InvalidImageEvidence,
                                    work: evaluator.work,
                                    stats,
                                };
                            };
                            let (decision, child_work, child_stats) = self
                                .match_judgment_heads_accounted(
                                    SemanticJudgmentHeadRequest {
                                        image,
                                        judgment: goal.judgment,
                                        granted_rights,
                                        egraph,
                                        arguments: &ground_arguments,
                                        work_limit: remaining,
                                    },
                                    &mut evaluator.is_cancelled,
                                );
                            if let Err(reason) = absorb_matcher_accounting(
                                &mut evaluator.work,
                                limits.work,
                                &mut stats,
                                child_work,
                                child_stats,
                            ) {
                                return SemanticJudgmentDecision::Undetermined {
                                    reason,
                                    work: evaluator.work,
                                    stats,
                                };
                            }
                            let mut matched = BTreeSet::new();
                            match decision {
                                SemanticJudgmentHeadDecision::Proven(proven) => {
                                    matched
                                        .extend(proven.matches.into_iter().map(|item| item.rule));
                                },
                                SemanticJudgmentHeadDecision::Refuted(
                                    SemanticMatchRefutation::NoTransition,
                                ) => {},
                                SemanticJudgmentHeadDecision::Refuted(_) => {
                                    return SemanticJudgmentDecision::Undetermined {
                                        reason: SemanticMatchUndetermined::InvalidImageEvidence,
                                        work: evaluator.work,
                                        stats,
                                    };
                                },
                                SemanticJudgmentHeadDecision::Undetermined { reason, .. } => {
                                    return SemanticJudgmentDecision::Undetermined {
                                        reason,
                                        work: evaluator.work,
                                        stats,
                                    };
                                },
                            }
                            let positional: BTreeSet<_> = image
                                .judgment_patterns
                                .entries
                                .iter()
                                .map(|entry| entry.rule)
                                .collect();
                            let mut candidates = Vec::new();
                            if candidates
                                .try_reserve_exact(goal_declaration.rules.len())
                                .is_err()
                            {
                                return SemanticJudgmentDecision::Undetermined {
                                    reason: SemanticMatchUndetermined::AllocationFailed,
                                    work: evaluator.work,
                                    stats,
                                };
                            }
                            candidates.extend(goal_declaration.rules.iter().copied().filter(
                                |rule| !positional.contains(rule) || matched.contains(rule),
                            ));
                            candidates
                        },
                        Ok(None) => match clone_copy_slice(&goal_declaration.rules) {
                            Ok(rules) => rules,
                            Err(reason) => {
                                return SemanticJudgmentDecision::Undetermined {
                                    reason,
                                    work: evaluator.work,
                                    stats,
                                };
                            },
                        },
                        Err(reason) => {
                            return SemanticJudgmentDecision::Undetermined {
                                reason,
                                work: evaluator.work,
                                stats,
                            };
                        },
                    };

                    for rule_id in candidate_rules {
                        if let Err(reason) = evaluator.charge() {
                            return SemanticJudgmentDecision::Undetermined {
                                reason,
                                work: evaluator.work,
                                stats,
                            };
                        }
                        let Some(rule) =
                            image
                                .judgment_rules
                                .get(rule_id.0 as usize)
                                .filter(|candidate| {
                                    candidate.id == rule_id && candidate.owner == goal.judgment
                                })
                        else {
                            return SemanticJudgmentDecision::Undetermined {
                                reason: SemanticMatchUndetermined::InvalidImageEvidence,
                                work: evaluator.work,
                                stats,
                            };
                        };
                        if rule.conclusion.terms.len() != goal.terms.len() {
                            return SemanticJudgmentDecision::Undetermined {
                                reason: SemanticMatchUndetermined::InvalidImageEvidence,
                                work: evaluator.work,
                                stats,
                            };
                        }
                        let activation = match evaluator.fresh_activation() {
                            Ok(activation) => activation,
                            Err(reason) => {
                                return SemanticJudgmentDecision::Undetermined {
                                    reason,
                                    work: evaluator.work,
                                    stats,
                                };
                            },
                        };
                        let mut equations = Vec::new();
                        if equations.try_reserve_exact(goal.terms.len()).is_err() {
                            return SemanticJudgmentDecision::Undetermined {
                                reason: SemanticMatchUndetermined::AllocationFailed,
                                work: evaluator.work,
                                stats,
                            };
                        }
                        for (&query, &conclusion) in goal.terms.iter().zip(&rule.conclusion.terms) {
                            equations.push((
                                query,
                                HornTermRef::Clause {
                                    activation,
                                    rule: HornRuleRef::Judgment(rule.id),
                                    term: conclusion,
                                    scope: None,
                                },
                            ));
                        }
                        let substitutions = match evaluator.unify_all(
                            &equations,
                            &branch.substitution,
                            limits.frontier,
                        ) {
                            Ok(substitutions) => substitutions,
                            Err(reason) => {
                                return SemanticJudgmentDecision::Undetermined {
                                    reason,
                                    work: evaluator.work,
                                    stats,
                                };
                            },
                        };
                        for substitution in substitutions {
                            let mut child = match clone_horn_branch(&branch) {
                                Ok(child) => child,
                                Err(reason) => {
                                    return SemanticJudgmentDecision::Undetermined {
                                        reason,
                                        work: evaluator.work,
                                        stats,
                                    };
                                },
                            };
                            child.substitution = substitution;
                            if child.steps.len() == limits.proof_nodes {
                                return SemanticJudgmentDecision::Undetermined {
                                    reason: SemanticMatchUndetermined::ProofLimitExceeded,
                                    work: evaluator.work,
                                    stats,
                                };
                            }
                            child.steps.push(SemanticJudgmentProofStep {
                                activation,
                                rule: rule.id,
                                parent_activation: goal.parent_activation,
                                premise_index: goal.premise_index,
                            });
                            let total_goals =
                                match rule.premises.len().checked_add(child.goals.len()) {
                                    Some(total) => total,
                                    None => {
                                        return SemanticJudgmentDecision::Undetermined {
                                            reason:
                                                SemanticMatchUndetermined::FrontierLimitExceeded,
                                            work: evaluator.work,
                                            stats,
                                        };
                                    },
                                };
                            let mut goals = VecDeque::new();
                            if goals.try_reserve_exact(total_goals).is_err() {
                                return SemanticJudgmentDecision::Undetermined {
                                    reason: SemanticMatchUndetermined::AllocationFailed,
                                    work: evaluator.work,
                                    stats,
                                };
                            }
                            for (premise_index, premise) in rule.premises.iter().enumerate() {
                                let Ok(premise_index) = u32::try_from(premise_index) else {
                                    return SemanticJudgmentDecision::Undetermined {
                                        reason: SemanticMatchUndetermined::InvalidImageEvidence,
                                        work: evaluator.work,
                                        stats,
                                    };
                                };
                                let mut terms = Vec::new();
                                if terms.try_reserve_exact(premise.terms.len()).is_err() {
                                    return SemanticJudgmentDecision::Undetermined {
                                        reason: SemanticMatchUndetermined::AllocationFailed,
                                        work: evaluator.work,
                                        stats,
                                    };
                                }
                                for term in &premise.terms {
                                    terms.push(HornTermRef::Clause {
                                        activation,
                                        rule: HornRuleRef::Judgment(rule.id),
                                        term: *term,
                                        scope: None,
                                    });
                                }
                                goals.push_back(HornGoal {
                                    judgment: premise.judgment,
                                    terms,
                                    parent_activation: Some(activation),
                                    premise_index: Some(premise_index),
                                });
                            }
                            goals.append(&mut child.goals);
                            child.goals = goals;
                            if frontier.len() == limits.frontier {
                                return SemanticJudgmentDecision::Undetermined {
                                    reason: SemanticMatchUndetermined::FrontierLimitExceeded,
                                    work: evaluator.work,
                                    stats,
                                };
                            }
                            if frontier.try_reserve(1).is_err() {
                                return SemanticJudgmentDecision::Undetermined {
                                    reason: SemanticMatchUndetermined::AllocationFailed,
                                    work: evaluator.work,
                                    stats,
                                };
                            }
                            frontier.push_back(child);
                        }
                    }
                }

                if proofs.is_empty() {
                    SemanticJudgmentDecision::Refuted(SemanticMatchRefutation::PremiseRefuted)
                } else {
                    proofs.sort_unstable_by(|left, right| left.steps.cmp(&right.steps));
                    proofs.dedup_by(|left, right| left.steps == right.steps);
                    for proof in &mut proofs {
                        proof.work = evaluator.work;
                    }
                    SemanticJudgmentDecision::Proven(ProvenSemanticJudgmentProofs {
                        proofs,
                        work: evaluator.work,
                        stats,
                    })
                }
            })();
            work = evaluator.work;
            decision
        })();
        (decision, work, stats)
    }

    /// Execute a complete, one-step action on an owned private e-graph.
    ///
    /// Ownership is the transaction boundary: on every refuted or
    /// undetermined path the graph is dropped, so intermediate RHS nodes can
    /// never escape.  A successful result returns the graph together with all
    /// exact-keyed successors and receipts.
    pub fn execute_action<C>(
        &self,
        request: SemanticActionExecutionRequest<'_>,
        is_cancelled: C,
    ) -> SemanticTransitionDecision
    where
        C: FnMut() -> bool,
    {
        self.execute_action_accounted(request, is_cancelled).0
    }

    /// Execute once and report aggregate logical work on every outcome,
    /// including refutation. The aggregate includes input admission work.
    /// A preflight admission overdraw retains that already-spent prefix even
    /// though the legacy Undetermined decision embeds zero in that case.
    pub fn execute_action_accounted<C>(
        &self,
        request: SemanticActionExecutionRequest<'_>,
        is_cancelled: C,
    ) -> (SemanticTransitionDecision, u64)
    where
        C: FnMut() -> bool,
    {
        let mut guards = UnavailableGuardEvaluator;
        self.execute_action_with_guards_accounted(request, &mut guards, is_cancelled)
    }

    /// Execute a one-step named action using a source-verified Cost(G) image.
    /// The matched rewrite supplies its own grade; the host work meter remains
    /// an independent execution bound.
    pub fn execute_costed_action_accounted<C>(
        &self,
        request: SemanticActionExecutionRequest<'_>,
        cost_image: VerifiedCostImageV1<'_>,
        is_cancelled: C,
    ) -> (SemanticTransitionDecision, u64)
    where
        C: FnMut() -> bool,
    {
        let mut guards = UnavailableGuardEvaluator;
        self.execute_costed_action_with_guards_accounted(
            request,
            cost_image,
            &mut guards,
            is_cancelled,
        )
    }

    pub fn execute_costed_action_with_guards_accounted<C, G>(
        &self,
        request: SemanticActionExecutionRequest<'_>,
        cost_image: VerifiedCostImageV1<'_>,
        guards: &mut G,
        is_cancelled: C,
    ) -> (SemanticTransitionDecision, u64)
    where
        C: FnMut() -> bool,
        G: SemanticGuardEvaluator,
    {
        let SemanticActionExecutionRequest {
            image,
            action,
            granted_rights,
            input,
            limits,
        } = request;
        self.execute_entry_with_guards_accounted(
            SemanticExecutionRequest {
                image,
                cost_image: Some(cost_image),
                projection_base_rule_count: None,
                selection: SemanticExecutionSelection::Action(action),
                granted_rights,
                input,
                limits,
            },
            guards,
            is_cancelled,
        )
    }

    pub fn execute_action_with_guards<C, G>(
        &self,
        request: SemanticActionExecutionRequest<'_>,
        guards: &mut G,
        is_cancelled: C,
    ) -> SemanticTransitionDecision
    where
        C: FnMut() -> bool,
        G: SemanticGuardEvaluator,
    {
        self.execute_action_with_guards_accounted(request, guards, is_cancelled)
            .0
    }

    /// Guard-capable counterpart of execute_action_accounted; guards retain
    /// their existing all-outcome usage contract and are not charged twice.
    pub fn execute_action_with_guards_accounted<C, G>(
        &self,
        request: SemanticActionExecutionRequest<'_>,
        guards: &mut G,
        is_cancelled: C,
    ) -> (SemanticTransitionDecision, u64)
    where
        C: FnMut() -> bool,
        G: SemanticGuardEvaluator,
    {
        let SemanticActionExecutionRequest {
            image,
            action,
            granted_rights,
            input,
            limits,
        } = request;
        self.execute_entry_with_guards_accounted(
            SemanticExecutionRequest {
                image,
                cost_image: None,
                projection_base_rule_count: None,
                selection: SemanticExecutionSelection::Action(action),
                granted_rights,
                input,
                limits,
            },
            guards,
            is_cancelled,
        )
    }

    /// Execute the theory-wide directed relation from an admitted term. The
    /// existing iterative rule executor and normalization worklist do the
    /// work; a native literal is terminal only after exhaustive no-successor
    /// evidence from the relation matcher.
    pub fn execute_rewrite_relation_accounted<C>(
        &self,
        request: SemanticRelationExecutionRequest<'_>,
        is_cancelled: C,
    ) -> (SemanticTransitionDecision, u64)
    where
        C: FnMut() -> bool,
    {
        let SemanticRelationExecutionRequest {
            image,
            relation_sort,
            granted_rights,
            input,
            limits,
        } = request;
        let mut guards = UnavailableGuardEvaluator;
        self.execute_entry_with_guards_accounted(
            SemanticExecutionRequest {
                image,
                cost_image: None,
                projection_base_rule_count: None,
                selection: SemanticExecutionSelection::RewriteRelation(relation_sort),
                granted_rights,
                input,
                limits,
            },
            &mut guards,
            is_cancelled,
        )
    }

    /// Enumerate every complete proof of one directed rewrite from an admitted
    /// term. An empty proven roster is exhaustive no-successor evidence. The
    /// roster is published atomically, without grouping equal target terms.
    pub fn execute_rewrite_step_roster_accounted<C>(
        &self,
        request: SemanticRelationExecutionRequest<'_>,
        is_cancelled: C,
    ) -> (SemanticTransitionDecision, u64)
    where
        C: FnMut() -> bool,
    {
        let SemanticRelationExecutionRequest {
            image,
            relation_sort,
            granted_rights,
            input,
            limits,
        } = request;
        let mut guards = UnavailableGuardEvaluator;
        self.execute_entry_with_guards_accounted(
            SemanticExecutionRequest {
                image,
                cost_image: None,
                projection_base_rule_count: None,
                selection: SemanticExecutionSelection::RewriteStep { relation_sort, graph: None },
                granted_rights,
                input,
                limits,
            },
            &mut guards,
            is_cancelled,
        )
    }

    /// Guard-capable form of the exhaustive one-step roster. The installed
    /// caller must supply an effect-isolated evaluator: proving a guard must
    /// not commit host or guest effects, including on failed branches.
    pub fn execute_rewrite_step_roster_with_guards_accounted<C, G>(
        &self,
        request: SemanticRelationExecutionRequest<'_>,
        guards: &mut G,
        is_cancelled: C,
    ) -> (SemanticTransitionDecision, u64)
    where
        C: FnMut() -> bool,
        G: SemanticGuardEvaluator,
    {
        let SemanticRelationExecutionRequest {
            image,
            relation_sort,
            granted_rights,
            input,
            limits,
        } = request;
        self.execute_entry_with_guards_accounted(
            SemanticExecutionRequest {
                image,
                cost_image: None,
                projection_base_rule_count: None,
                selection: SemanticExecutionSelection::RewriteStep { relation_sort, graph: None },
                granted_rights,
                input,
                limits,
            },
            guards,
            is_cancelled,
        )
    }

    /// Execute a directed rewrite with a source-verified Cost(G) image. The
    /// grade is constructed from the same checked match substitution as the
    /// successor. Neither host work nor an action effect supplies a grade.
    pub fn execute_costed_rewrite_step_roster_accounted<C>(
        &self,
        request: SemanticRelationExecutionRequest<'_>,
        cost_image: VerifiedCostImageV1<'_>,
        is_cancelled: C,
    ) -> (SemanticTransitionDecision, u64)
    where
        C: FnMut() -> bool,
    {
        let mut guards = UnavailableGuardEvaluator;
        self.execute_costed_rewrite_step_roster_with_guards_accounted(
            request,
            cost_image,
            &mut guards,
            is_cancelled,
        )
    }

    /// Guard-capable costed roster. Guard evaluation remains private until
    /// every grade and rewrite proof in the bounded roster is complete.
    pub fn execute_costed_rewrite_step_roster_with_guards_accounted<C, G>(
        &self,
        request: SemanticRelationExecutionRequest<'_>,
        cost_image: VerifiedCostImageV1<'_>,
        guards: &mut G,
        is_cancelled: C,
    ) -> (SemanticTransitionDecision, u64)
    where
        C: FnMut() -> bool,
        G: SemanticGuardEvaluator,
    {
        let SemanticRelationExecutionRequest {
            image,
            relation_sort,
            granted_rights,
            input,
            limits,
        } = request;
        self.execute_entry_with_guards_accounted(
            SemanticExecutionRequest {
                image,
                cost_image: Some(cost_image),
                projection_base_rule_count: None,
                selection: SemanticExecutionSelection::RewriteStep { relation_sort, graph: None },
                granted_rights,
                input,
                limits,
            },
            guards,
            is_cancelled,
        )
    }

    /// Enumerate every complete proof of one step of the rewrite graph
    /// `graph` from an admitted term. `request.relation_sort` is the endpoint
    /// of `graph`. Only the members of `graph` run: neither the unnamed
    /// relation nor another graph with the same endpoint contributes a step.
    /// A `graph` that is not a `RewriteGraph` sort of the image with that
    /// endpoint is refused before any matcher work. An empty proven roster is
    /// exhaustive no-successor evidence, as for the unnamed roster.
    pub fn execute_graph_step_roster_accounted<C>(
        &self,
        request: SemanticRelationExecutionRequest<'_>,
        graph: TheorySortId,
        is_cancelled: C,
    ) -> (SemanticTransitionDecision, u64)
    where
        C: FnMut() -> bool,
    {
        let SemanticRelationExecutionRequest {
            image,
            relation_sort,
            granted_rights,
            input,
            limits,
        } = request;
        let mut guards = UnavailableGuardEvaluator;
        self.execute_entry_with_guards_accounted(
            SemanticExecutionRequest {
                image,
                cost_image: None,
                projection_base_rule_count: None,
                selection: SemanticExecutionSelection::RewriteStep {
                    relation_sort,
                    graph: Some(graph),
                },
                granted_rights,
                input,
                limits,
            },
            &mut guards,
            is_cancelled,
        )
    }

    /// The costed form of [`Self::execute_graph_step_roster_accounted`]. The
    /// grade of each step is constructed from the same checked match
    /// substitution as its successor, as in the unnamed costed roster.
    pub fn execute_costed_graph_step_roster_accounted<C>(
        &self,
        request: SemanticRelationExecutionRequest<'_>,
        graph: TheorySortId,
        cost_image: VerifiedCostImageV1<'_>,
        is_cancelled: C,
    ) -> (SemanticTransitionDecision, u64)
    where
        C: FnMut() -> bool,
    {
        let SemanticRelationExecutionRequest {
            image,
            relation_sort,
            granted_rights,
            input,
            limits,
        } = request;
        let mut guards = UnavailableGuardEvaluator;
        self.execute_entry_with_guards_accounted(
            SemanticExecutionRequest {
                image,
                cost_image: Some(cost_image),
                projection_base_rule_count: None,
                selection: SemanticExecutionSelection::RewriteStep {
                    relation_sort,
                    graph: Some(graph),
                },
                granted_rights,
                input,
                limits,
            },
            &mut guards,
            is_cancelled,
        )
    }

    fn execute_entry_with_guards_accounted<C, G>(
        &self,
        request: SemanticExecutionRequest<'_>,
        guards: &mut G,
        mut is_cancelled: C,
    ) -> (SemanticTransitionDecision, u64)
    where
        C: FnMut() -> bool,
        G: SemanticGuardEvaluator,
    {
        let mut work = request.input.admission_work;
        let mut stats = SetAutomatonStats::default();
        let retain_evidence =
            matches!(request.selection, SemanticExecutionSelection::RewriteStep { .. });
        let mut active = None;
        let mut fork = None;
        let mut pending = None;
        let mut judgments = None;
        let mut frontier = VecDeque::new();
        let mut completed = Vec::new();
        let mut decision = (|| {
            let SemanticExecutionRequest {
                image,
                cost_image,
                projection_base_rule_count,
                selection,
                granted_rights,
                input,
                limits,
            } = request;
            let SemanticTransitionInput {
                mut egraph,
                root,
                exact_key: input_key,
                admission_work: prefix_work,
            } = input;
            if prefix_work > limits.work {
                return SemanticTransitionDecision::Undetermined {
                    reason: SemanticMatchUndetermined::WorkBudgetExhausted,
                    work: 0,
                    stats: SetAutomatonStats::default(),
                    evidence: None,
                };
            }
            let initial_nodes = egraph.node_count();
            let Some(private_node_limit) = limits.term_nodes.checked_add(limits.output_nodes)
            else {
                return SemanticTransitionDecision::Undetermined {
                    reason: SemanticMatchUndetermined::OutputLimitExceeded,
                    work: prefix_work,
                    stats: SetAutomatonStats::default(),
                    evidence: None,
                };
            };
            if !egraph.set_additional_node_budget(private_node_limit) {
                return SemanticTransitionDecision::Undetermined {
                    reason: SemanticMatchUndetermined::OutputLimitExceeded,
                    work: prefix_work,
                    stats: SetAutomatonStats::default(),
                    evidence: None,
                };
            }
            let (matches, action_image) = match selection {
                SemanticExecutionSelection::Action(action) => {
                    let (decision, match_work, match_stats) = self.match_action_accounted(
                        action,
                        SemanticActionMatchRequest {
                            image,
                            granted_rights,
                            egraph: &mut egraph,
                            root,
                            limits: SemanticTransitionLimits {
                                work: limits.work.saturating_sub(prefix_work),
                                outputs: limits.frontier,
                                ..limits
                            },
                        },
                        &mut is_cancelled,
                    );
                    if let Err(reason) = absorb_matcher_accounting(
                        &mut work,
                        limits.work,
                        &mut stats,
                        match_work,
                        match_stats,
                    ) {
                        return SemanticTransitionDecision::Undetermined {
                            reason,
                            work,
                            stats,
                            evidence: None,
                        };
                    }
                    let ProvenSemanticMatches { matches, .. } = match decision {
                        SemanticMatchDecision::Proven(matches) => matches,
                        SemanticMatchDecision::Refuted(reason) => {
                            return SemanticTransitionDecision::Refuted { reason, evidence: None };
                        },
                        SemanticMatchDecision::Undetermined { reason, .. } => {
                            return SemanticTransitionDecision::Undetermined {
                                reason,
                                work,
                                stats,
                                evidence: None,
                            };
                        },
                    };
                    if matches.len() > limits.frontier {
                        return SemanticTransitionDecision::Undetermined {
                            reason: SemanticMatchUndetermined::FrontierLimitExceeded,
                            work,
                            stats,
                            evidence: None,
                        };
                    }
                    let Some(action_image) = image
                        .actions
                        .get(action.0 as usize)
                        .filter(|candidate| candidate.id == action)
                    else {
                        return SemanticTransitionDecision::Undetermined {
                            reason: SemanticMatchUndetermined::InvalidImageEvidence,
                            work,
                            stats,
                            evidence: None,
                        };
                    };
                    (Some(matches), Some(action_image))
                },
                SemanticExecutionSelection::RewriteStep { relation_sort: sort, graph } => {
                    // A graph step runs the members of one `RewriteGraph` sort
                    // on terms of its endpoint. Any other pairing is a
                    // malformed request, not an empty roster.
                    if let Some(graph) = graph {
                        match runtime_sort_kind(image, graph) {
                            Ok(TheorySortKindImageV1::RewriteGraph { endpoint, .. })
                                if *endpoint == sort => {},
                            _ => {
                                return SemanticTransitionDecision::Refuted {
                                    reason: SemanticMatchRefutation::RequestRejected,
                                    evidence: None,
                                };
                            },
                        }
                    }
                    let (decision, match_work, match_stats) = self
                        .match_selected_rewrite_relation_accounted(
                            graph,
                            sort,
                            SemanticActionMatchRequest {
                                image,
                                granted_rights,
                                egraph: &mut egraph,
                                root,
                                limits: SemanticTransitionLimits {
                                    work: limits.work.saturating_sub(prefix_work),
                                    outputs: limits.frontier,
                                    ..limits
                                },
                            },
                            &mut is_cancelled,
                        );
                    if let Err(reason) = absorb_matcher_accounting(
                        &mut work,
                        limits.work,
                        &mut stats,
                        match_work,
                        match_stats,
                    ) {
                        return SemanticTransitionDecision::Undetermined {
                            reason,
                            work,
                            stats,
                            evidence: None,
                        };
                    }
                    let matches = match decision {
                        SemanticMatchDecision::Proven(proven) => proven.matches,
                        SemanticMatchDecision::Refuted(SemanticMatchRefutation::NoTransition) => {
                            Vec::new()
                        },
                        SemanticMatchDecision::Refuted(reason) => {
                            return SemanticTransitionDecision::Refuted { reason, evidence: None };
                        },
                        SemanticMatchDecision::Undetermined { reason, .. } => {
                            return SemanticTransitionDecision::Undetermined {
                                reason,
                                work,
                                stats,
                                evidence: None,
                            };
                        },
                    };
                    (Some(matches), None)
                },
                SemanticExecutionSelection::RewriteRelation(_) => {
                    if !granted_rights.contains(LanguageRight::Reduce) {
                        return SemanticTransitionDecision::Refuted {
                            reason: SemanticMatchRefutation::RequestRejected,
                            evidence: None,
                        };
                    }
                    (None, None)
                },
            };
            let Ok(image_fingerprint) = image.fingerprint() else {
                return SemanticTransitionDecision::Undetermined {
                    reason: SemanticMatchUndetermined::InvalidImageEvidence,
                    work,
                    stats,
                    evidence: None,
                };
            };
            if let Some(base_count) = projection_base_rule_count {
                let Some(action) = action_image else {
                    return SemanticTransitionDecision::Undetermined {
                        reason: SemanticMatchUndetermined::InvalidImageEvidence,
                        work,
                        stats,
                        evidence: None,
                    };
                };
                if Some(image_fingerprint) != self.projected_execution_fingerprint
                    || base_count != self.ordinary_rule_count
                    || action.transitions.is_empty()
                    || action.transitions.iter().any(|id| id.0 < base_count)
                {
                    return SemanticTransitionDecision::Undetermined {
                        reason: SemanticMatchUndetermined::InvalidImageEvidence,
                        work,
                        stats,
                        evidence: None,
                    };
                }
            }
            let cost_image = match (image.resource_profile, cost_image, selection) {
                (TheoryResourceProfileV1::Uncosted, None, _) => None,
                (
                    TheoryResourceProfileV1::Costed { grade_sort },
                    Some(cost),
                    SemanticExecutionSelection::RewriteStep { .. },
                ) if cost.grade_sort() == grade_sort
                    && cost
                        .semantic_image()
                        .fingerprint()
                        .is_ok_and(|fingerprint| fingerprint == image_fingerprint) =>
                {
                    Some(cost)
                },
                (
                    TheoryResourceProfileV1::Costed { grade_sort },
                    Some(cost),
                    SemanticExecutionSelection::Action(_),
                ) if cost.grade_sort() == grade_sort
                    && cost
                        .semantic_image()
                        .fingerprint()
                        .is_ok_and(|fingerprint| fingerprint == image_fingerprint) =>
                {
                    Some(cost)
                },
                (
                    TheoryResourceProfileV1::Costed { .. },
                    None,
                    SemanticExecutionSelection::Action(_),
                ) if projection_base_rule_count.is_some() => None,
                (TheoryResourceProfileV1::Costed { .. }, None, _)
                | (TheoryResourceProfileV1::Costed { .. }, Some(_), _) => {
                    return SemanticTransitionDecision::Undetermined {
                        reason: SemanticMatchUndetermined::ResourceGradeUnavailable,
                        work,
                        stats,
                        evidence: None,
                    };
                },
                (TheoryResourceProfileV1::Uncosted, Some(_), _) => {
                    return SemanticTransitionDecision::Undetermined {
                        reason: SemanticMatchUndetermined::InvalidImageEvidence,
                        work,
                        stats,
                        evidence: None,
                    };
                },
            };
            let input = match clone_copy_slice(input_key.as_bytes()) {
                Ok(input) => input,
                Err(reason) => {
                    return SemanticTransitionDecision::Undetermined {
                        reason,
                        work,
                        stats,
                        evidence: None,
                    };
                },
            };
            let normalization_policy = match (selection, action_image) {
                (SemanticExecutionSelection::Action(_), Some(action_image)) => {
                    match &action_image.execution {
                        TheoryActionExecutionImageV1::OneStep => None,
                        TheoryActionExecutionImageV1::Normalize {
                            relation_sort,
                            terminal_constructors,
                            branching,
                        } => Some((*relation_sort, terminal_constructors.as_slice(), *branching)),
                    }
                },
                (SemanticExecutionSelection::RewriteRelation(sort), None) => {
                    Some((sort, &[][..], SemanticNormalizationBranchingV1::FairAllNormalForms))
                },
                (SemanticExecutionSelection::RewriteStep { .. }, None) => None,
                _ => {
                    return SemanticTransitionDecision::Undetermined {
                        reason: SemanticMatchUndetermined::InvalidImageEvidence,
                        work,
                        stats,
                        evidence: None,
                    };
                },
            };
            if let Some(matches) = matches {
                if let Err(reason) = enqueue_action_matches(
                    image,
                    &egraph,
                    root,
                    matches,
                    &mut frontier,
                    limits.frontier,
                ) {
                    return SemanticTransitionDecision::Undetermined {
                        reason,
                        work,
                        stats,
                        evidence: None,
                    };
                }
            }
            if matches!(selection, SemanticExecutionSelection::RewriteRelation(_)) {
                completed.push(CompletedActionBranch {
                    rule: None,
                    output: root,
                    grade: None,
                    grade_trace: None,
                    substitution: Vec::new(),
                    premises: Vec::new(),
                    normalization_hops: Vec::new(),
                });
            }
            let mut execution_stage = ActionExecutionStage::Entry;
            let mut normalization_frontier = VecDeque::new();
            let mut normal_forms = Vec::new();
            let mut fair_scheduler_visits = 0usize;
            loop {
                while let Some(next_branch) = frontier.pop_front() {
                    active = Some(next_branch);
                    let mut branch = active.as_mut().unwrap();
                    if let Err(reason) = charge_work(&mut work, limits.work, &mut is_cancelled) {
                        return SemanticTransitionDecision::Undetermined {
                            reason,
                            work,
                            stats,
                            evidence: None,
                        };
                    }
                    let Some(frame) = branch.frames.last_mut() else {
                        return SemanticTransitionDecision::Undetermined {
                            reason: SemanticMatchUndetermined::InvalidImageEvidence,
                            work,
                            stats,
                            evidence: None,
                        };
                    };
                    let task = frame.pending.pop_front();
                    let frame_rule = frame.rule;
                    let Some(rule) = image
                        .rules
                        .get(frame_rule.0 as usize)
                        .filter(|candidate| candidate.id == frame_rule)
                    else {
                        return SemanticTransitionDecision::Undetermined {
                            reason: SemanticMatchUndetermined::InvalidImageEvidence,
                            work,
                            stats,
                            evidence: None,
                        };
                    };

                    let Some(task) = task else {
                        if !frame.saved_forall_scopes.is_empty() {
                            return SemanticTransitionDecision::Undetermined {
                                reason: SemanticMatchUndetermined::InvalidImageEvidence,
                                work,
                                stats,
                                evidence: None,
                            };
                        }
                        let output = match instantiate_rule_term(
                            TermInstantiation {
                                image,
                                terms: &rule.terms,
                                variables: &rule.variables,
                                substitution: &frame.substitution,
                                root: rule.right,
                                limits: TermConstructionLimits {
                                    work: limits.work,
                                    nodes: private_node_limit,
                                    bytes: limits.output_bytes,
                                },
                            },
                            &mut egraph,
                            &mut work,
                            &mut is_cancelled,
                        ) {
                            Ok(output) => output,
                            Err(reason) => {
                                return SemanticTransitionDecision::Undetermined {
                                    reason,
                                    work,
                                    stats,
                                    evidence: None,
                                };
                            },
                        };
                        // Batch MS3: an output that still contains an atom of
                        // this frame lets a bound name escape; the derivation is
                        // refused.
                        match scope_bridge::output_escapes(
                            scope_bridge::EscapeScan {
                                rule,
                                substitution: &frame.substitution,
                                redex: frame.redex,
                                output,
                            },
                            &egraph,
                            &mut work,
                            limits.work,
                            &mut is_cancelled,
                        ) {
                            Ok(false) => {},
                            Ok(true) => {
                                active = None;
                                continue;
                            },
                            Err(reason) => {
                                return SemanticTransitionDecision::Undetermined {
                                    reason,
                                    work,
                                    stats,
                                    evidence: None,
                                };
                            },
                        }
                        let grade = if let Some(cost) = cost_image {
                            let Some(grade_root) = cost.grade_root(frame_rule) else {
                                return SemanticTransitionDecision::Undetermined {
                                    reason: SemanticMatchUndetermined::ResourceGradeUnavailable,
                                    work,
                                    stats,
                                    evidence: None,
                                };
                            };
                            let grade_class = match instantiate_rule_term(
                                TermInstantiation {
                                    image,
                                    terms: &rule.terms,
                                    variables: &rule.variables,
                                    substitution: &frame.substitution,
                                    root: grade_root,
                                    limits: TermConstructionLimits {
                                        work: limits.work,
                                        nodes: private_node_limit,
                                        bytes: limits.output_bytes,
                                    },
                                },
                                &mut egraph,
                                &mut work,
                                &mut is_cancelled,
                            ) {
                                Ok(grade_class) => grade_class,
                                Err(reason) => {
                                    return SemanticTransitionDecision::Undetermined {
                                        reason,
                                        work,
                                        stats,
                                        evidence: None,
                                    };
                                },
                            };
                            let key = match exact_ground_key(
                                &egraph,
                                grade_class,
                                &mut work,
                                GroundKeyLimits {
                                    work: limits.work,
                                    nodes: limits.output_nodes,
                                    bytes: limits.output_bytes,
                                    limit_reason: SemanticMatchUndetermined::OutputLimitExceeded,
                                },
                                &mut is_cancelled,
                            ) {
                                Ok(key) => key,
                                Err(reason) => {
                                    return SemanticTransitionDecision::Undetermined {
                                        reason,
                                        work,
                                        stats,
                                        evidence: None,
                                    };
                                },
                            };
                            match clone_copy_slice(key.as_bytes()) {
                                Ok(bytes) => Some(CheckedGradeRoot {
                                    root: egraph.find(grade_class),
                                    key: bytes,
                                }),
                                Err(reason) => {
                                    return SemanticTransitionDecision::Undetermined {
                                        reason,
                                        work,
                                        stats,
                                        evidence: None,
                                    };
                                },
                            }
                        } else {
                            None
                        };
                        if egraph.node_count().saturating_sub(initial_nodes) > private_node_limit {
                            return SemanticTransitionDecision::Undetermined {
                                reason: SemanticMatchUndetermined::EGraphNodeBudgetExhausted,
                                work,
                                stats,
                                evidence: None,
                            };
                        }
                        let Some(frame) = branch.frames.pop() else {
                            return SemanticTransitionDecision::Undetermined {
                                reason: SemanticMatchUndetermined::InvalidImageEvidence,
                                work,
                                stats,
                                evidence: None,
                            };
                        };
                        if let Some(return_to_parent) = frame.return_to_parent {
                            let Some(parent) = branch.frames.last_mut() else {
                                return SemanticTransitionDecision::Undetermined {
                                    reason: SemanticMatchUndetermined::InvalidImageEvidence,
                                    work,
                                    stats,
                                    evidence: None,
                                };
                            };
                            if parent.rule != return_to_parent.parent_rule {
                                return SemanticTransitionDecision::Undetermined {
                                    reason: SemanticMatchUndetermined::InvalidImageEvidence,
                                    work,
                                    stats,
                                    evidence: None,
                                };
                            }
                            if let Err(reason) = action_bind_new(
                                &mut parent.substitution,
                                return_to_parent.target,
                                egraph.find(output),
                            ) {
                                return SemanticTransitionDecision::Undetermined {
                                    reason,
                                    work,
                                    stats,
                                    evidence: None,
                                };
                            }
                            if let Err((reason, returned)) = push_premise_receipt(
                                &mut branch,
                                SemanticPremiseReceipt::Transition {
                                    rule: return_to_parent.parent_rule,
                                    premise: return_to_parent.parent_premise,
                                    child_rule: frame.rule,
                                },
                                limits.proof_nodes,
                            ) {
                                pending = Some(returned);
                                return SemanticTransitionDecision::Undetermined {
                                    reason,
                                    work,
                                    stats,
                                    evidence: None,
                                };
                            }
                            if let Err((reason, returned)) = push_action_branch(
                                &mut frontier,
                                active.take().unwrap(),
                                limits.frontier,
                            ) {
                                active = Some(returned);
                                return SemanticTransitionDecision::Undetermined {
                                    reason,
                                    work,
                                    stats,
                                    evidence: None,
                                };
                            }
                        } else {
                            if completed.len() == limits.frontier {
                                return SemanticTransitionDecision::Undetermined {
                                    reason: SemanticMatchUndetermined::FrontierLimitExceeded,
                                    work,
                                    stats,
                                    evidence: None,
                                };
                            }
                            if completed.try_reserve(1).is_err() {
                                return SemanticTransitionDecision::Undetermined {
                                    reason: SemanticMatchUndetermined::AllocationFailed,
                                    work,
                                    stats,
                                    evidence: None,
                                };
                            }
                            completed.push(CompletedActionBranch {
                                rule: Some(frame.rule),
                                output: egraph.find(output),
                                grade,
                                grade_trace: None,
                                substitution: frame.substitution,
                                premises: std::mem::take(&mut branch.premises),
                                normalization_hops: Vec::new(),
                            });
                        }
                        active = None;
                        continue;
                    };

                    match task {
                        ActionPremiseTask::Evaluate { premise } => {
                            let Some(premise_node) = rule.premises.get(premise as usize) else {
                                return SemanticTransitionDecision::Undetermined {
                                    reason: SemanticMatchUndetermined::InvalidImageEvidence,
                                    work,
                                    stats,
                                    evidence: None,
                                };
                            };
                            match &premise_node.form {
                                mettail_grammar_core::TheoryImagePremiseFormV1::Freshness {
                                    variable,
                                    target,
                                    remainder,
                                } => {
                                    let Some(variable_value) =
                                        action_lookup(&frame.substitution, *variable)
                                    else {
                                        return SemanticTransitionDecision::Undetermined {
                                            reason: SemanticMatchUndetermined::InvalidImageEvidence,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    };
                                    let Some(target_value) =
                                        action_lookup(&frame.substitution, *target)
                                    else {
                                        return SemanticTransitionDecision::Undetermined {
                                            reason: SemanticMatchUndetermined::InvalidImageEvidence,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    };
                                    let target_is_remainder = rule
                                        .variables
                                        .get(target.0 as usize)
                                        .filter(|declaration| declaration.id == *target)
                                        .map(|declaration| {
                                            declaration.role
                                            == mettail_grammar_core::TheoryVariableRoleV1::Remainder
                                        });
                                    if target_is_remainder != Some(*remainder) {
                                        return SemanticTransitionDecision::Undetermined {
                                            reason: SemanticMatchUndetermined::InvalidImageEvidence,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    }
                                    match freshness_holds(
                                        &egraph,
                                        variable_value,
                                        target_value,
                                        &mut work,
                                        limits.work,
                                        &mut is_cancelled,
                                    ) {
                                        Ok(true) => {},
                                        Ok(false) => {
                                            active = None;
                                            continue;
                                        },
                                        Err(reason) => {
                                            return SemanticTransitionDecision::Undetermined {
                                                reason,
                                                work,
                                                stats,
                                                evidence: None,
                                            };
                                        },
                                    }
                                    if let Err((reason, returned)) = push_premise_receipt(
                                        &mut branch,
                                        SemanticPremiseReceipt::Freshness {
                                            rule: frame_rule,
                                            premise,
                                        },
                                        limits.proof_nodes,
                                    ) {
                                        pending = Some(returned);
                                        return SemanticTransitionDecision::Undetermined {
                                            reason,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    }
                                    if let Err((reason, returned)) = push_action_branch(
                                        &mut frontier,
                                        active.take().unwrap(),
                                        limits.frontier,
                                    ) {
                                        active = Some(returned);
                                        return SemanticTransitionDecision::Undetermined {
                                            reason,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    }
                                },
                                mettail_grammar_core::TheoryImagePremiseFormV1::Transition {
                                    source,
                                    target,
                                } => {
                                    let Some(source_declaration) = rule
                                        .variables
                                        .get(source.0 as usize)
                                        .filter(|declaration| declaration.id == *source)
                                    else {
                                        return SemanticTransitionDecision::Undetermined {
                                            reason: SemanticMatchUndetermined::InvalidImageEvidence,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    };
                                    let Some(target_declaration) = rule
                                        .variables
                                        .get(target.0 as usize)
                                        .filter(|declaration| {
                                            declaration.id == *target
                                        && declaration.role
                                            == mettail_grammar_core::TheoryVariableRoleV1::Derived
                                        })
                                    else {
                                        return SemanticTransitionDecision::Undetermined {
                                            reason: SemanticMatchUndetermined::InvalidImageEvidence,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    };
                                    if source_declaration.sort != target_declaration.sort {
                                        return SemanticTransitionDecision::Undetermined {
                                            reason: SemanticMatchUndetermined::InvalidImageEvidence,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    }
                                    let Some(source_value) =
                                        action_lookup(&frame.substitution, *source)
                                    else {
                                        return SemanticTransitionDecision::Undetermined {
                                            reason: SemanticMatchUndetermined::InvalidImageEvidence,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    };
                                    if action_lookup(&frame.substitution, *target).is_some() {
                                        return SemanticTransitionDecision::Undetermined {
                                            reason: SemanticMatchUndetermined::InvalidImageEvidence,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    }
                                    let remaining = limits.work.saturating_sub(work);
                                    let (decision, child_work, child_stats) = self
                                        .match_premise_relation_accounted(
                                            frame_rule,
                                            premise,
                                            source_declaration.sort,
                                            SemanticActionMatchRequest {
                                                image,
                                                granted_rights,
                                                egraph: &mut egraph,
                                                root: source_value,
                                                limits: SemanticTransitionLimits {
                                                    work: remaining,
                                                    outputs: limits.frontier,
                                                    ..limits
                                                },
                                            },
                                            &mut is_cancelled,
                                        );
                                    if let Err(reason) = absorb_matcher_accounting(
                                        &mut work,
                                        limits.work,
                                        &mut stats,
                                        child_work,
                                        child_stats,
                                    ) {
                                        return SemanticTransitionDecision::Undetermined {
                                            reason,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    }
                                    let nested_matches = match decision {
                                        SemanticMatchDecision::Proven(proven) => proven.matches,
                                        SemanticMatchDecision::Refuted(
                                            SemanticMatchRefutation::NoTransition,
                                        ) => {
                                            active = None;
                                            continue;
                                        },
                                        SemanticMatchDecision::Refuted(reason) => {
                                            return SemanticTransitionDecision::Refuted {
                                                reason,
                                                evidence: None,
                                            };
                                        },
                                        SemanticMatchDecision::Undetermined { reason, .. } => {
                                            return SemanticTransitionDecision::Undetermined {
                                                reason,
                                                work,
                                                stats,
                                                evidence: None,
                                            };
                                        },
                                    };
                                    for nested in nested_matches {
                                        if nested.root != egraph.find(source_value) {
                                            return SemanticTransitionDecision::Undetermined {
                                                reason:
                                                    SemanticMatchUndetermined::InvalidImageEvidence,
                                                work,
                                                stats,
                                                evidence: None,
                                            };
                                        }
                                        let Some(child_rule) = image
                                            .rules
                                            .get(nested.rule.0 as usize)
                                            .filter(|candidate| candidate.id == nested.rule)
                                        else {
                                            return SemanticTransitionDecision::Undetermined {
                                                reason:
                                                    SemanticMatchUndetermined::InvalidImageEvidence,
                                                work,
                                                stats,
                                                evidence: None,
                                            };
                                        };
                                        fork = Some(match clone_action_branch(&branch) {
                                            Ok(child) => child,
                                            Err(reason) => {
                                                return SemanticTransitionDecision::Undetermined {
                                                    reason,
                                                    work,
                                                    stats,
                                                    evidence: None,
                                                };
                                            },
                                        });
                                        let mut child = fork.as_mut().unwrap();
                                        let substitution = match action_substitution_from_map(
                                            nested.substitution,
                                        ) {
                                            Ok(substitution) => substitution,
                                            Err(reason) => {
                                                return SemanticTransitionDecision::Undetermined {
                                                    reason,
                                                    work,
                                                    stats,
                                                    evidence: None,
                                                };
                                            },
                                        };
                                        let frame = match action_frame(
                                            child_rule,
                                            egraph.find(source_value),
                                            substitution,
                                            Some(ActionReturnFrame {
                                                parent_rule: frame_rule,
                                                parent_premise: premise,
                                                target: *target,
                                            }),
                                        ) {
                                            Ok(frame) => frame,
                                            Err(reason) => {
                                                return SemanticTransitionDecision::Undetermined {
                                                    reason,
                                                    work,
                                                    stats,
                                                    evidence: None,
                                                };
                                            },
                                        };
                                        if child.frames.len() == limits.proof_nodes {
                                            return SemanticTransitionDecision::Undetermined {
                                                reason:
                                                    SemanticMatchUndetermined::ProofLimitExceeded,
                                                work,
                                                stats,
                                                evidence: None,
                                            };
                                        }
                                        if child.frames.try_reserve(1).is_err() {
                                            return SemanticTransitionDecision::Undetermined {
                                                reason: SemanticMatchUndetermined::AllocationFailed,
                                                work,
                                                stats,
                                                evidence: None,
                                            };
                                        }
                                        child.frames.push(frame);
                                        if let Err((reason, returned)) = push_action_branch(
                                            &mut frontier,
                                            fork.take().unwrap(),
                                            limits.frontier,
                                        ) {
                                            fork = Some(returned);
                                            return SemanticTransitionDecision::Undetermined {
                                                reason,
                                                work,
                                                stats,
                                                evidence: None,
                                            };
                                        }
                                    }
                                },
                                mettail_grammar_core::TheoryImagePremiseFormV1::Judgment {
                                    judgment,
                                    terms,
                                } => {
                                    let mut arguments = Vec::new();
                                    if arguments.try_reserve_exact(terms.len()).is_err() {
                                        return SemanticTransitionDecision::Undetermined {
                                            reason: SemanticMatchUndetermined::AllocationFailed,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    }
                                    for term in terms {
                                        let argument = match instantiate_rule_term(
                                            TermInstantiation {
                                                image,
                                                terms: &rule.terms,
                                                variables: &rule.variables,
                                                substitution: &frame.substitution,
                                                root: *term,
                                                limits: TermConstructionLimits {
                                                    work: limits.work,
                                                    nodes: private_node_limit,
                                                    bytes: limits.term_bytes,
                                                },
                                            },
                                            &mut egraph,
                                            &mut work,
                                            &mut is_cancelled,
                                        ) {
                                            Ok(argument) => argument,
                                            Err(reason) => {
                                                return SemanticTransitionDecision::Undetermined {
                                                    reason,
                                                    work,
                                                    stats,
                                                    evidence: None,
                                                };
                                            },
                                        };
                                        arguments.push(argument);
                                    }
                                    if egraph.node_count().saturating_sub(initial_nodes)
                                        > private_node_limit
                                    {
                                        return SemanticTransitionDecision::Undetermined {
                                            reason:
                                                SemanticMatchUndetermined::EGraphNodeBudgetExhausted,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    }
                                    let remaining = limits.work.saturating_sub(work);
                                    let (decision, child_work, child_stats) = self
                                        .prove_ground_judgment_accounted(
                                            SemanticJudgmentProofRequest {
                                                image,
                                                judgment: *judgment,
                                                granted_rights,
                                                egraph: &egraph,
                                                arguments: &arguments,
                                                limits: SemanticJudgmentLimits {
                                                    work: remaining,
                                                    frontier: limits.frontier,
                                                    proofs: limits.proofs,
                                                    proof_nodes: limits.proof_nodes,
                                                    term_nodes: limits.term_nodes,
                                                    term_bytes: limits.term_bytes,
                                                },
                                            },
                                            &mut is_cancelled,
                                        );
                                    let mut decision = decision;
                                    if retain_evidence {
                                        if let SemanticJudgmentDecision::Proven(proven) =
                                            &mut decision
                                        {
                                            judgments = Some((
                                                frame_rule,
                                                premise,
                                                std::mem::take(&mut proven.proofs).into_iter(),
                                            ));
                                        }
                                    }
                                    if let Err(reason) = absorb_matcher_accounting(
                                        &mut work,
                                        limits.work,
                                        &mut stats,
                                        child_work,
                                        child_stats,
                                    ) {
                                        return SemanticTransitionDecision::Undetermined {
                                            reason,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    }
                                    match decision {
                                        SemanticJudgmentDecision::Proven(proven) => {
                                            if matches!(
                                                selection,
                                                SemanticExecutionSelection::RewriteStep { .. }
                                            ) {
                                                while let Some(proof) =
                                                    judgments.as_mut().unwrap().2.next()
                                                {
                                                    pending = Some(
                                                        SemanticPremiseReceipt::JudgmentProof {
                                                            rule: frame_rule,
                                                            premise,
                                                            proof,
                                                        },
                                                    );
                                                    fork = Some(
                                                        match clone_action_branch(&branch) {
                                                            Ok(child) => child,
                                                            Err(reason) => {
                                                                return SemanticTransitionDecision::Undetermined {
                                                                reason, work, stats, evidence: None };
                                                            },
                                                        },
                                                    );
                                                    let mut child = fork.as_mut().unwrap();
                                                    if let Err((reason, returned)) =
                                                        push_premise_receipt(
                                                            &mut child,
                                                            pending.take().unwrap(),
                                                            limits.proof_nodes,
                                                        )
                                                    {
                                                        pending = Some(returned);
                                                        return SemanticTransitionDecision::Undetermined {
                                                            reason, work, stats, evidence: None };
                                                    }
                                                    if let Err((reason, returned)) =
                                                        push_action_branch(
                                                            &mut frontier,
                                                            fork.take().unwrap(),
                                                            limits.frontier,
                                                        )
                                                    {
                                                        fork = Some(returned);
                                                        return SemanticTransitionDecision::Undetermined {
                                                            reason, work, stats, evidence: None };
                                                    }
                                                }
                                                judgments = None;
                                                active = None;
                                                continue;
                                            }
                                            let Ok(proofs) = u32::try_from(proven.proofs.len())
                                            else {
                                                return SemanticTransitionDecision::Undetermined {
                                                reason:
                                                    SemanticMatchUndetermined::ProofLimitExceeded,
                                                work,
                                                stats, evidence: None };
                                            };
                                            let proof_steps = proven.proofs.iter().try_fold(
                                                0u32,
                                                |total, proof| {
                                                    u32::try_from(proof.steps.len())
                                                        .ok()
                                                        .and_then(|steps| total.checked_add(steps))
                                                },
                                            );
                                            let Some(proof_steps) = proof_steps else {
                                                return SemanticTransitionDecision::Undetermined {
                                                reason:
                                                    SemanticMatchUndetermined::ProofLimitExceeded,
                                                work,
                                                stats, evidence: None };
                                            };
                                            if let Err((reason, returned)) = push_premise_receipt(
                                                &mut branch,
                                                SemanticPremiseReceipt::Judgment {
                                                    rule: frame_rule,
                                                    premise,
                                                    judgment: *judgment,
                                                    proofs,
                                                    proof_steps,
                                                },
                                                limits.proof_nodes,
                                            ) {
                                                pending = Some(returned);
                                                return SemanticTransitionDecision::Undetermined {
                                                    reason,
                                                    work,
                                                    stats,
                                                    evidence: None,
                                                };
                                            }
                                            if let Err((reason, returned)) = push_action_branch(
                                                &mut frontier,
                                                active.take().unwrap(),
                                                limits.frontier,
                                            ) {
                                                active = Some(returned);
                                                return SemanticTransitionDecision::Undetermined {
                                                    reason,
                                                    work,
                                                    stats,
                                                    evidence: None,
                                                };
                                            }
                                        },
                                        SemanticJudgmentDecision::Refuted(
                                            SemanticMatchRefutation::PremiseRefuted
                                            | SemanticMatchRefutation::NoTransition,
                                        ) => {},
                                        SemanticJudgmentDecision::Refuted(reason) => {
                                            return SemanticTransitionDecision::Refuted {
                                                reason,
                                                evidence: None,
                                            };
                                        },
                                        SemanticJudgmentDecision::Undetermined {
                                            reason, ..
                                        } => {
                                            return SemanticTransitionDecision::Undetermined {
                                                reason,
                                                work,
                                                stats,
                                                evidence: None,
                                            };
                                        },
                                    }
                                },
                                mettail_grammar_core::TheoryImagePremiseFormV1::ForAll {
                                    collection,
                                    parameter,
                                    body,
                                } => {
                                    let Some(collection_value) =
                                        action_lookup(&frame.substitution, *collection)
                                    else {
                                        return SemanticTransitionDecision::Undetermined {
                                            reason: SemanticMatchUndetermined::InvalidImageEvidence,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    };
                                    let Some(collection_declaration) = rule
                                        .variables
                                        .get(collection.0 as usize)
                                        .filter(|declaration| declaration.id == *collection)
                                    else {
                                        return SemanticTransitionDecision::Undetermined {
                                            reason: SemanticMatchUndetermined::InvalidImageEvidence,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    };
                                    let (element_sort, elements) =
                                        match concrete_collection_elements(
                                            image,
                                            &egraph,
                                            collection_value,
                                            collection_declaration.sort,
                                            &mut work,
                                            limits.work,
                                            &mut is_cancelled,
                                        ) {
                                            Ok(elements) => elements,
                                            Err(reason) => {
                                                return SemanticTransitionDecision::Undetermined {
                                                    reason,
                                                    work,
                                                    stats,
                                                    evidence: None,
                                                };
                                            },
                                        };
                                    let Some(parameter_declaration) = rule
                                        .variables
                                        .get(parameter.0 as usize)
                                        .filter(|declaration| declaration.id == *parameter)
                                    else {
                                        return SemanticTransitionDecision::Undetermined {
                                            reason: SemanticMatchUndetermined::InvalidImageEvidence,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    };
                                    if parameter_declaration.sort != element_sort
                                        || rule.premises.get(*body as usize).is_none()
                                    {
                                        return SemanticTransitionDecision::Undetermined {
                                            reason: SemanticMatchUndetermined::InvalidImageEvidence,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    }
                                    let Ok(element_count) = u32::try_from(elements.len()) else {
                                        return SemanticTransitionDecision::Undetermined {
                                            reason: SemanticMatchUndetermined::ProofLimitExceeded,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    };
                                    let Some(additional) = elements.len().checked_add(1) else {
                                        return SemanticTransitionDecision::Undetermined {
                                            reason:
                                                SemanticMatchUndetermined::FrontierLimitExceeded,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    };
                                    if frame.pending.try_reserve(additional).is_err() {
                                        return SemanticTransitionDecision::Undetermined {
                                            reason: SemanticMatchUndetermined::AllocationFailed,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    }
                                    frame.pending.push_front(ActionPremiseTask::RecordForAll {
                                        premise,
                                        elements: element_count,
                                    });
                                    for element in elements.into_iter().rev() {
                                        frame.pending.push_front(
                                            ActionPremiseTask::ForAllElement {
                                                body: *body,
                                                parameter: *parameter,
                                                element,
                                            },
                                        );
                                    }
                                    if let Err((reason, returned)) = push_action_branch(
                                        &mut frontier,
                                        active.take().unwrap(),
                                        limits.frontier,
                                    ) {
                                        active = Some(returned);
                                        return SemanticTransitionDecision::Undetermined {
                                            reason,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    }
                                },
                                mettail_grammar_core::TheoryImagePremiseFormV1::Intrinsic(
                                    intrinsic,
                                ) => {
                                    let evaluated = match execute_intrinsic(
                                        image,
                                        rule,
                                        intrinsic,
                                        &frame.substitution,
                                        &mut egraph,
                                        &mut work,
                                        limits,
                                        &mut is_cancelled,
                                    ) {
                                        Ok(Some(evaluated)) => evaluated,
                                        Ok(None) => {
                                            active = None;
                                            continue;
                                        },
                                        Err(reason) => {
                                            return SemanticTransitionDecision::Undetermined {
                                                reason,
                                                work,
                                                stats,
                                                evidence: None,
                                            };
                                        },
                                    };
                                    pending = Some(SemanticPremiseReceipt::Intrinsic {
                                        rule: frame_rule,
                                        premise,
                                        receipt: evaluated.receipt,
                                    });
                                    for (variable, value) in evaluated.bindings {
                                        if let Err(reason) = action_bind_new(
                                            &mut frame.substitution,
                                            variable,
                                            egraph.find(value),
                                        ) {
                                            return SemanticTransitionDecision::Undetermined {
                                                reason,
                                                work,
                                                stats,
                                                evidence: None,
                                            };
                                        }
                                    }
                                    if let Err((reason, returned)) = push_premise_receipt(
                                        &mut branch,
                                        pending.take().unwrap(),
                                        limits.proof_nodes,
                                    ) {
                                        pending = Some(returned);
                                        return SemanticTransitionDecision::Undetermined {
                                            reason,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    }
                                    if let Err((reason, returned)) = push_action_branch(
                                        &mut frontier,
                                        active.take().unwrap(),
                                        limits.frontier,
                                    ) {
                                        active = Some(returned);
                                        return SemanticTransitionDecision::Undetermined {
                                            reason,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    }
                                },
                                mettail_grammar_core::TheoryImagePremiseFormV1::Guard {
                                    commitment,
                                } => {
                                    let remaining = limits.work.saturating_sub(work);
                                    let decision = guards.evaluate_guard(SemanticGuardRequest {
                                        language_fingerprint: image.language_fingerprint,
                                        theory_fingerprint: image.theory_fingerprint,
                                        image_fingerprint,
                                        rule: frame_rule,
                                        premise,
                                        guard_commitment: *commitment,
                                        redex: frame.redex,
                                        substitution: &frame.substitution,
                                        egraph: &egraph,
                                        work_limit: remaining,
                                    });
                                    let (evidence_commitment, guard_work) = match decision {
                                        SemanticGuardDecision::Proven {
                                            evidence_commitment,
                                            work: guard_work,
                                        } => (evidence_commitment, guard_work),
                                        SemanticGuardDecision::Refuted { work: guard_work } => {
                                            if let Err(reason) = absorb_reported_work(
                                                &mut work,
                                                limits.work,
                                                guard_work,
                                            ) {
                                                return SemanticTransitionDecision::Undetermined {
                                                    reason,
                                                    work,
                                                    stats,
                                                    evidence: None,
                                                };
                                            }
                                            active = None;
                                            continue;
                                        },
                                        SemanticGuardDecision::Undetermined {
                                            reason,
                                            work: guard_work,
                                        } => {
                                            if let Err(accounting_reason) = absorb_reported_work(
                                                &mut work,
                                                limits.work,
                                                guard_work,
                                            ) {
                                                return SemanticTransitionDecision::Undetermined {
                                                    reason: accounting_reason,
                                                    work,
                                                    stats,
                                                    evidence: None,
                                                };
                                            }
                                            return SemanticTransitionDecision::Undetermined {
                                                reason,
                                                work,
                                                stats,
                                                evidence: None,
                                            };
                                        },
                                    };
                                    pending = Some(SemanticPremiseReceipt::Guard {
                                        rule: frame_rule,
                                        premise,
                                        guard_commitment: *commitment,
                                        evidence_commitment,
                                    });
                                    if let Err(reason) =
                                        absorb_reported_work(&mut work, limits.work, guard_work)
                                    {
                                        return SemanticTransitionDecision::Undetermined {
                                            reason,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    }
                                    if let Err((reason, returned)) = push_premise_receipt(
                                        &mut branch,
                                        pending.take().unwrap(),
                                        limits.proof_nodes,
                                    ) {
                                        pending = Some(returned);
                                        return SemanticTransitionDecision::Undetermined {
                                            reason,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    }
                                    if let Err((reason, returned)) = push_action_branch(
                                        &mut frontier,
                                        active.take().unwrap(),
                                        limits.frontier,
                                    ) {
                                        active = Some(returned);
                                        return SemanticTransitionDecision::Undetermined {
                                            reason,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    }
                                },
                            }
                        },
                        ActionPremiseTask::ForAllElement { body, parameter, element } => {
                            let scope = match clone_copy_slice(&frame.substitution) {
                                Ok(scope) => scope,
                                Err(reason) => {
                                    return SemanticTransitionDecision::Undetermined {
                                        reason,
                                        work,
                                        stats,
                                        evidence: None,
                                    };
                                },
                            };
                            if frame.saved_forall_scopes.len() == limits.proof_nodes {
                                return SemanticTransitionDecision::Undetermined {
                                    reason: SemanticMatchUndetermined::ProofLimitExceeded,
                                    work,
                                    stats,
                                    evidence: None,
                                };
                            }
                            if frame.saved_forall_scopes.try_reserve(1).is_err() {
                                return SemanticTransitionDecision::Undetermined {
                                    reason: SemanticMatchUndetermined::AllocationFailed,
                                    work,
                                    stats,
                                    evidence: None,
                                };
                            }
                            frame.saved_forall_scopes.push(scope);
                            if let Err(reason) =
                                action_bind_overlay(&mut frame.substitution, parameter, element)
                            {
                                return SemanticTransitionDecision::Undetermined {
                                    reason,
                                    work,
                                    stats,
                                    evidence: None,
                                };
                            }
                            if frame.pending.try_reserve(2).is_err() {
                                return SemanticTransitionDecision::Undetermined {
                                    reason: SemanticMatchUndetermined::AllocationFailed,
                                    work,
                                    stats,
                                    evidence: None,
                                };
                            }
                            frame.pending.push_front(ActionPremiseTask::RestoreForAll);
                            frame
                                .pending
                                .push_front(ActionPremiseTask::Evaluate { premise: body });
                            if let Err((reason, returned)) = push_action_branch(
                                &mut frontier,
                                active.take().unwrap(),
                                limits.frontier,
                            ) {
                                active = Some(returned);
                                return SemanticTransitionDecision::Undetermined {
                                    reason,
                                    work,
                                    stats,
                                    evidence: None,
                                };
                            }
                        },
                        ActionPremiseTask::RestoreForAll => {
                            let Some(scope) = frame.saved_forall_scopes.pop() else {
                                return SemanticTransitionDecision::Undetermined {
                                    reason: SemanticMatchUndetermined::InvalidImageEvidence,
                                    work,
                                    stats,
                                    evidence: None,
                                };
                            };
                            frame.substitution = scope;
                            if let Err((reason, returned)) = push_action_branch(
                                &mut frontier,
                                active.take().unwrap(),
                                limits.frontier,
                            ) {
                                active = Some(returned);
                                return SemanticTransitionDecision::Undetermined {
                                    reason,
                                    work,
                                    stats,
                                    evidence: None,
                                };
                            }
                        },
                        ActionPremiseTask::RecordForAll { premise, elements } => {
                            if let Err((reason, returned)) = push_premise_receipt(
                                &mut branch,
                                SemanticPremiseReceipt::ForAll {
                                    rule: frame_rule,
                                    premise,
                                    elements,
                                },
                                limits.proof_nodes,
                            ) {
                                pending = Some(returned);
                                return SemanticTransitionDecision::Undetermined {
                                    reason,
                                    work,
                                    stats,
                                    evidence: None,
                                };
                            }
                            if let Err((reason, returned)) = push_action_branch(
                                &mut frontier,
                                active.take().unwrap(),
                                limits.frontier,
                            ) {
                                active = Some(returned);
                                return SemanticTransitionDecision::Undetermined {
                                    reason,
                                    work,
                                    stats,
                                    evidence: None,
                                };
                            }
                        },
                    }
                    active = None;
                }

                match std::mem::replace(&mut execution_stage, ActionExecutionStage::Entry) {
                    ActionExecutionStage::Entry => {
                        if completed.is_empty()
                            && !matches!(selection, SemanticExecutionSelection::RewriteStep { .. })
                        {
                            return SemanticTransitionDecision::Refuted {
                                reason: SemanticMatchRefutation::PremiseRefuted,
                                evidence: None,
                            };
                        }
                        let Some((relation_sort, _, _)) = normalization_policy else {
                            break;
                        };
                        let entries = std::mem::take(&mut completed);
                        if normalization_frontier.try_reserve(entries.len()).is_err() {
                            return SemanticTransitionDecision::Undetermined {
                                reason: SemanticMatchUndetermined::AllocationFailed,
                                work,
                                stats,
                                evidence: None,
                            };
                        }
                        for mut entry in entries {
                            if let Some(rule_id) = entry.rule {
                                let Some(rule) = image
                                    .rules
                                    .get(rule_id.0 as usize)
                                    .filter(|candidate| candidate.id == rule_id)
                                else {
                                    return SemanticTransitionDecision::Undetermined {
                                        reason: SemanticMatchUndetermined::InvalidImageEvidence,
                                        work,
                                        stats,
                                        evidence: None,
                                    };
                                };
                                if rule.terms.get(rule.right.0 as usize).map(|term| term.sort)
                                    != Some(relation_sort)
                                {
                                    return SemanticTransitionDecision::Undetermined {
                                        reason: SemanticMatchUndetermined::InvalidImageEvidence,
                                        work,
                                        stats,
                                        evidence: None,
                                    };
                                }
                            } else if !matches!(
                                selection,
                                SemanticExecutionSelection::RewriteRelation(_)
                            ) {
                                return SemanticTransitionDecision::Undetermined {
                                    reason: SemanticMatchUndetermined::InvalidImageEvidence,
                                    work,
                                    stats,
                                    evidence: None,
                                };
                            }
                            let current = egraph.find(entry.output);
                            let key = match exact_ground_key(
                                &egraph,
                                current,
                                &mut work,
                                GroundKeyLimits {
                                    work: limits.work,
                                    nodes: limits.output_nodes,
                                    bytes: limits.output_bytes,
                                    limit_reason: SemanticMatchUndetermined::OutputLimitExceeded,
                                },
                                &mut is_cancelled,
                            ) {
                                Ok(key) => key,
                                Err(reason) => {
                                    return SemanticTransitionDecision::Undetermined {
                                        reason,
                                        work,
                                        stats,
                                        evidence: None,
                                    };
                                },
                            };
                            let current_key = match clone_copy_slice(key.as_bytes()) {
                                Ok(key) => key,
                                Err(reason) => {
                                    return SemanticTransitionDecision::Undetermined {
                                        reason,
                                        work,
                                        stats,
                                        evidence: None,
                                    };
                                },
                            };
                            let mut seen = Vec::new();
                            if seen.try_reserve_exact(1).is_err() {
                                return SemanticTransitionDecision::Undetermined {
                                    reason: SemanticMatchUndetermined::AllocationFailed,
                                    work,
                                    stats,
                                    evidence: None,
                                };
                            }
                            seen.push(match clone_copy_slice(&current_key) {
                                Ok(key) => key,
                                Err(reason) => {
                                    return SemanticTransitionDecision::Undetermined {
                                        reason,
                                        work,
                                        stats,
                                        evidence: None,
                                    };
                                },
                            });
                            if cost_image.is_some() {
                                let Some(grade) = entry.grade.as_ref() else {
                                    return SemanticTransitionDecision::Undetermined {
                                        reason: SemanticMatchUndetermined::ResourceGradeUnavailable,
                                        work,
                                        stats,
                                        evidence: None,
                                    };
                                };
                                let entry_grade = match clone_copy_slice(&grade.key) {
                                    Ok(key) => key,
                                    Err(reason) => {
                                        return SemanticTransitionDecision::Undetermined {
                                            reason,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    },
                                };
                                entry.grade_trace =
                                    Some(CheckedGradeTraceV2 { entry_grade, hops: Vec::new() });
                            }
                            normalization_frontier.push_back(PrivateNormalizationBranch {
                                entry,
                                current,
                                current_key,
                                seen,
                                hops: Vec::new(),
                            });
                        }
                        if normalization_frontier.len() > limits.frontier {
                            return SemanticTransitionDecision::Undetermined {
                                reason: SemanticMatchUndetermined::FrontierLimitExceeded,
                                work,
                                stats,
                                evidence: None,
                            };
                        }
                    },
                    ActionExecutionStage::Rewrite { branch, work_before_enumeration } => {
                        let Some((relation_sort, _, branching)) = normalization_policy else {
                            return SemanticTransitionDecision::Undetermined {
                                reason: SemanticMatchUndetermined::InvalidImageEvidence,
                                work,
                                stats,
                                evidence: None,
                            };
                        };
                        let groups = match normalization_successor_groups(
                            image,
                            &egraph,
                            relation_sort,
                            &branch.current_key,
                            std::mem::take(&mut completed),
                            &mut work,
                            limits,
                            &mut is_cancelled,
                        ) {
                            Ok(groups) => groups,
                            Err(reason) => {
                                return SemanticTransitionDecision::Undetermined {
                                    reason,
                                    work,
                                    stats,
                                    evidence: None,
                                };
                            },
                        };
                        if groups.is_empty() {
                            if matches!(selection, SemanticExecutionSelection::RewriteRelation(_)) {
                                if let Err(reason) = record_private_normal_form(
                                    &mut normal_forms,
                                    branch,
                                    &egraph,
                                    limits.outputs,
                                ) {
                                    return SemanticTransitionDecision::Undetermined {
                                        reason,
                                        work,
                                        stats,
                                        evidence: None,
                                    };
                                }
                            } else {
                                return SemanticTransitionDecision::Refuted {
                                    reason: SemanticMatchRefutation::StuckNonterminal,
                                    evidence: None,
                                };
                            }
                        } else {
                            if branching == SemanticNormalizationBranchingV1::Deterministic
                                && groups.len() != 1
                            {
                                return SemanticTransitionDecision::Refuted { reason: SemanticMatchRefutation::NormalizationDeterminismClaimViolated, evidence: None };
                            }
                            let Some(charged_work) = work.checked_sub(work_before_enumeration)
                            else {
                                return SemanticTransitionDecision::Undetermined {
                                    reason: SemanticMatchUndetermined::InvalidImageEvidence,
                                    work,
                                    stats,
                                    evidence: None,
                                };
                            };
                            let candidates = match expand_normalization_candidates(
                                groups,
                                cost_image,
                                &mut work,
                                limits,
                                &mut is_cancelled,
                            ) {
                                Ok(candidates) => candidates,
                                Err(reason) => {
                                    return SemanticTransitionDecision::Undetermined {
                                        reason,
                                        work,
                                        stats,
                                        evidence: None,
                                    };
                                },
                            };
                            let Some(next_frontier_len) =
                                normalization_frontier.len().checked_add(candidates.len())
                            else {
                                return SemanticTransitionDecision::Undetermined {
                                    reason: SemanticMatchUndetermined::FrontierLimitExceeded,
                                    work,
                                    stats,
                                    evidence: None,
                                };
                            };
                            if next_frontier_len > limits.frontier {
                                return SemanticTransitionDecision::Undetermined {
                                    reason: SemanticMatchUndetermined::FrontierLimitExceeded,
                                    work,
                                    stats,
                                    evidence: None,
                                };
                            }
                            if normalization_frontier
                                .try_reserve(candidates.len())
                                .is_err()
                            {
                                return SemanticTransitionDecision::Undetermined {
                                    reason: SemanticMatchUndetermined::AllocationFailed,
                                    work,
                                    stats,
                                    evidence: None,
                                };
                            }
                            let candidate_count = candidates.len();
                            let mut reusable_branch = Some(branch);
                            for (index, candidate) in candidates.into_iter().enumerate() {
                                let Some(base_branch) = reusable_branch.as_ref() else {
                                    return SemanticTransitionDecision::Undetermined {
                                        reason: SemanticMatchUndetermined::InvalidImageEvidence,
                                        work,
                                        stats,
                                        evidence: None,
                                    };
                                };
                                if base_branch.seen.iter().any(|seen| *seen == candidate.key) {
                                    return SemanticTransitionDecision::Undetermined {
                                        reason:
                                            SemanticMatchUndetermined::NormalizationCycleDetected,
                                        work,
                                        stats,
                                        evidence: None,
                                    };
                                }
                                let next = if index + 1 == candidate_count {
                                    reusable_branch
                                        .take()
                                        .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)
                                } else {
                                    clone_private_normalization_branch(base_branch)
                                };
                                let mut next = match next {
                                    Ok(next) => next,
                                    Err(reason) => {
                                        return SemanticTransitionDecision::Undetermined {
                                            reason,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    },
                                };
                                let before = match clone_copy_slice(&next.current_key) {
                                    Ok(key) => key,
                                    Err(reason) => {
                                        return SemanticTransitionDecision::Undetermined {
                                            reason,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    },
                                };
                                let after = match clone_copy_slice(&candidate.key) {
                                    Ok(key) => key,
                                    Err(reason) => {
                                        return SemanticTransitionDecision::Undetermined {
                                            reason,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    },
                                };
                                if next.hops.len() == limits.proof_nodes {
                                    return SemanticTransitionDecision::Undetermined {
                                        reason: SemanticMatchUndetermined::ProofLimitExceeded,
                                        work,
                                        stats,
                                        evidence: None,
                                    };
                                }
                                if next.hops.try_reserve(1).is_err()
                                    || next.seen.try_reserve(1).is_err()
                                {
                                    return SemanticTransitionDecision::Undetermined {
                                        reason: SemanticMatchUndetermined::AllocationFailed,
                                        work,
                                        stats,
                                        evidence: None,
                                    };
                                }
                                if let Some((selected_proof, selected_grade, exhaustive_proofs)) =
                                    candidate.selected
                                {
                                    let (Some(cost), Some(prior_grade), Some(trace)) = (
                                        cost_image,
                                        next.entry.grade.as_ref(),
                                        next.entry.grade_trace.as_mut(),
                                    ) else {
                                        return SemanticTransitionDecision::Undetermined {
                                            reason:
                                                SemanticMatchUndetermined::ResourceGradeUnavailable,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    };
                                    let product = match compose_checked_grade_roots(
                                        cost,
                                        prior_grade,
                                        &selected_grade,
                                        &mut egraph,
                                        &mut work,
                                        limits,
                                        &mut is_cancelled,
                                    ) {
                                        Ok(product) => product,
                                        Err(reason) => {
                                            return SemanticTransitionDecision::Undetermined {
                                                reason,
                                                work,
                                                stats,
                                                evidence: None,
                                            };
                                        },
                                    };
                                    if trace.hops.len() == limits.proof_nodes
                                        || trace.hops.try_reserve(1).is_err()
                                    {
                                        return SemanticTransitionDecision::Undetermined {
                                            reason: SemanticMatchUndetermined::ProofLimitExceeded,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    }
                                    trace.hops.push(SemanticGradedNormalizationHopReceiptV2 {
                                        before: match clone_copy_slice(&before) {
                                            Ok(value) => value,
                                            Err(reason) => {
                                                return SemanticTransitionDecision::Undetermined {
                                                    reason,
                                                    work,
                                                    stats,
                                                    evidence: None,
                                                };
                                            },
                                        },
                                        after: match clone_copy_slice(&after) {
                                            Ok(value) => value,
                                            Err(reason) => {
                                                return SemanticTransitionDecision::Undetermined {
                                                    reason,
                                                    work,
                                                    stats,
                                                    evidence: None,
                                                };
                                            },
                                        },
                                        exhaustive_proofs,
                                        selected_proof,
                                        charged_work,
                                    });
                                    next.entry.grade = Some(product);
                                }
                                next.hops.push(SemanticNormalizationHopReceiptV1 {
                                    before,
                                    after,
                                    exhaustive_proofs: candidate.proofs,
                                    charged_work,
                                });
                                next.current = egraph.find(candidate.output);
                                next.current_key = candidate.key;
                                next.seen.push(match clone_copy_slice(&next.current_key) {
                                    Ok(key) => key,
                                    Err(reason) => {
                                        return SemanticTransitionDecision::Undetermined {
                                            reason,
                                            work,
                                            stats,
                                            evidence: None,
                                        };
                                    },
                                });
                                normalization_frontier.push_back(next);
                            }
                        }
                    },
                }

                let Some((relation_sort, terminal_constructors, branching)) = normalization_policy
                else {
                    return SemanticTransitionDecision::Undetermined {
                        reason: SemanticMatchUndetermined::InvalidImageEvidence,
                        work,
                        stats,
                        evidence: None,
                    };
                };
                let mut scheduled = false;
                while let Some(branch) = normalization_frontier.pop_front() {
                    if is_cancelled() {
                        return SemanticTransitionDecision::Undetermined {
                            reason: SemanticMatchUndetermined::Cancelled,
                            work,
                            stats,
                            evidence: None,
                        };
                    }
                    if branching == SemanticNormalizationBranchingV1::FairAllNormalForms {
                        if fair_scheduler_visits == limits.normalization_steps {
                            return SemanticTransitionDecision::Undetermined {
                                reason: SemanticMatchUndetermined::NormalizationStepLimitExceeded,
                                work,
                                stats,
                                evidence: None,
                            };
                        }
                        fair_scheduler_visits += 1;
                    }
                    let terminal = if matches!(selection, SemanticExecutionSelection::Action(_)) {
                        match normalization_terminal_state(
                            image,
                            &egraph,
                            branch.current,
                            relation_sort,
                            terminal_constructors,
                        ) {
                            Ok(terminal) => terminal,
                            Err(reason) => {
                                return SemanticTransitionDecision::Undetermined {
                                    reason,
                                    work,
                                    stats,
                                    evidence: None,
                                };
                            },
                        }
                    } else {
                        false
                    };
                    if terminal {
                        if let Err(reason) = record_private_normal_form(
                            &mut normal_forms,
                            branch,
                            &egraph,
                            limits.outputs,
                        ) {
                            return SemanticTransitionDecision::Undetermined {
                                reason,
                                work,
                                stats,
                                evidence: None,
                            };
                        }
                        continue;
                    }
                    if branching == SemanticNormalizationBranchingV1::Deterministic
                        && branch.hops.len() == limits.normalization_steps
                    {
                        return SemanticTransitionDecision::Undetermined {
                            reason: SemanticMatchUndetermined::NormalizationStepLimitExceeded,
                            work,
                            stats,
                            evidence: None,
                        };
                    }
                    let work_before_enumeration = work;
                    let (decision, child_work, child_stats) = self
                        .match_rewrite_relation_accounted(
                            relation_sort,
                            SemanticActionMatchRequest {
                                image,
                                granted_rights,
                                egraph: &mut egraph,
                                root: branch.current,
                                limits: SemanticTransitionLimits {
                                    work: limits.work.saturating_sub(work),
                                    outputs: limits.frontier,
                                    ..limits
                                },
                            },
                            &mut is_cancelled,
                        );
                    if let Err(reason) = absorb_matcher_accounting(
                        &mut work,
                        limits.work,
                        &mut stats,
                        child_work,
                        child_stats,
                    ) {
                        return SemanticTransitionDecision::Undetermined {
                            reason,
                            work,
                            stats,
                            evidence: None,
                        };
                    }
                    let ProvenSemanticMatches { matches, .. } = match decision {
                        SemanticMatchDecision::Proven(matches) => matches,
                        SemanticMatchDecision::Refuted(SemanticMatchRefutation::NoTransition)
                            if matches!(
                                selection,
                                SemanticExecutionSelection::RewriteRelation(_)
                            ) =>
                        {
                            if let Err(reason) = record_private_normal_form(
                                &mut normal_forms,
                                branch,
                                &egraph,
                                limits.outputs,
                            ) {
                                return SemanticTransitionDecision::Undetermined {
                                    reason,
                                    work,
                                    stats,
                                    evidence: None,
                                };
                            }
                            continue;
                        },
                        SemanticMatchDecision::Refuted(
                            SemanticMatchRefutation::RequestRejected,
                        ) => {
                            return SemanticTransitionDecision::Refuted {
                                reason: SemanticMatchRefutation::RequestRejected,
                                evidence: None,
                            };
                        },
                        SemanticMatchDecision::Refuted(_) => {
                            return SemanticTransitionDecision::Refuted {
                                reason: SemanticMatchRefutation::StuckNonterminal,
                                evidence: None,
                            };
                        },
                        SemanticMatchDecision::Undetermined { reason, .. } => {
                            // This matcher receives the private frontier allowance,
                            // not the completed-normal-form output allowance.
                            let reason = match reason {
                                SemanticMatchUndetermined::OutputLimitExceeded => {
                                    SemanticMatchUndetermined::FrontierLimitExceeded
                                },
                                reason => reason,
                            };
                            return SemanticTransitionDecision::Undetermined {
                                reason,
                                work,
                                stats,
                                evidence: None,
                            };
                        },
                    };
                    if matches.len() > limits.frontier {
                        return SemanticTransitionDecision::Undetermined {
                            reason: SemanticMatchUndetermined::FrontierLimitExceeded,
                            work,
                            stats,
                            evidence: None,
                        };
                    }
                    if let Err(reason) = enqueue_action_matches(
                        image,
                        &egraph,
                        branch.current,
                        matches,
                        &mut frontier,
                        limits.frontier,
                    ) {
                        return SemanticTransitionDecision::Undetermined {
                            reason,
                            work,
                            stats,
                            evidence: None,
                        };
                    }
                    completed.clear();
                    execution_stage =
                        ActionExecutionStage::Rewrite { branch, work_before_enumeration };
                    scheduled = true;
                    break;
                }
                if !scheduled {
                    completed = normal_forms;
                    break;
                }
            }

            if let SemanticExecutionSelection::RewriteStep { relation_sort, .. } = selection {
                return publish_rewrite_step_roster(
                    image,
                    cost_image,
                    relation_sort,
                    image_fingerprint,
                    input,
                    egraph,
                    std::mem::take(&mut completed),
                    limits,
                    &mut work,
                    stats,
                    &mut is_cancelled,
                );
            }
            if completed.is_empty() {
                return SemanticTransitionDecision::Refuted {
                    reason: SemanticMatchRefutation::PremiseRefuted,
                    evidence: None,
                };
            }
            if let SemanticExecutionSelection::RewriteRelation(relation_sort) = selection {
                return publish_relation_normal_forms(
                    image,
                    relation_sort,
                    image_fingerprint,
                    &input,
                    egraph,
                    std::mem::take(&mut completed),
                    limits,
                    &mut work,
                    stats,
                    &mut is_cancelled,
                );
            }
            let (SemanticExecutionSelection::Action(action), Some(action_image)) =
                (selection, action_image)
            else {
                return SemanticTransitionDecision::Undetermined {
                    reason: SemanticMatchUndetermined::InvalidImageEvidence,
                    work,
                    stats,
                    evidence: None,
                };
            };
            let mut transitions = Vec::new();
            if transitions.try_reserve_exact(completed.len()).is_err() {
                return SemanticTransitionDecision::Undetermined {
                    reason: SemanticMatchUndetermined::AllocationFailed,
                    work,
                    stats,
                    evidence: None,
                };
            }
            for completed in std::mem::take(&mut completed) {
                let Some(rule_id) = completed.rule else {
                    return SemanticTransitionDecision::Undetermined {
                        reason: SemanticMatchUndetermined::InvalidImageEvidence,
                        work,
                        stats,
                        evidence: None,
                    };
                };
                let Some(rule) = image
                    .rules
                    .get(rule_id.0 as usize)
                    .filter(|candidate| candidate.id == rule_id)
                else {
                    return SemanticTransitionDecision::Undetermined {
                        reason: SemanticMatchUndetermined::InvalidImageEvidence,
                        work,
                        stats,
                        evidence: None,
                    };
                };
                let Some(output_sort) = rule.terms.get(rule.right.0 as usize).map(|term| term.sort)
                else {
                    return SemanticTransitionDecision::Undetermined {
                        reason: SemanticMatchUndetermined::InvalidImageEvidence,
                        work,
                        stats,
                        evidence: None,
                    };
                };
                let output_key = match exact_ground_key(
                    &egraph,
                    completed.output,
                    &mut work,
                    GroundKeyLimits {
                        work: limits.work,
                        nodes: limits.output_nodes,
                        bytes: limits.output_bytes,
                        limit_reason: SemanticMatchUndetermined::OutputLimitExceeded,
                    },
                    &mut is_cancelled,
                ) {
                    Ok(key) => key,
                    Err(reason) => {
                        return SemanticTransitionDecision::Undetermined {
                            reason,
                            work,
                            stats,
                            evidence: None,
                        };
                    },
                };
                let output = match clone_copy_slice(output_key.as_bytes()) {
                    Ok(output) => output,
                    Err(reason) => {
                        return SemanticTransitionDecision::Undetermined {
                            reason,
                            work,
                            stats,
                            evidence: None,
                        };
                    },
                };
                let (resource, grade_root) =
                    match (cost_image, completed.grade, completed.grade_trace) {
                        (None, None, None) => (SemanticResourceReceipt::NoSemanticGrade, None),
                        (Some(cost), Some(grade), None) => (
                            SemanticResourceReceipt::Checked {
                                grade_sort: cost.grade_sort(),
                                grade: grade.key,
                                cost_image_fingerprint: cost.fingerprint(),
                            },
                            Some(grade.root),
                        ),
                        (Some(cost), Some(grade), Some(trace))
                            if trace.hops.len() == completed.normalization_hops.len() =>
                        {
                            (
                                SemanticResourceReceipt::CheckedTraceV2 {
                                    grade_sort: cost.grade_sort(),
                                    grade: grade.key,
                                    cost_image_fingerprint: cost.fingerprint(),
                                    entry_grade: trace.entry_grade,
                                    hops: trace.hops,
                                },
                                Some(grade.root),
                            )
                        },
                        _ => {
                            return SemanticTransitionDecision::Undetermined {
                                reason: SemanticMatchUndetermined::ResourceGradeUnavailable,
                                work,
                                stats,
                                evidence: None,
                            };
                        },
                    };
                transitions.push(SemanticTransition {
                    output: completed.output,
                    output_sort,
                    grade_root,
                    substitution: SemanticActionSubstitution { bindings: completed.substitution },
                    receipt: SemanticTransitionReceipt {
                        language_fingerprint: image.language_fingerprint,
                        theory_fingerprint: image.theory_fingerprint,
                        image_fingerprint,
                        action,
                        rule: rule.id,
                        input: match clone_copy_slice(&input) {
                            Ok(input) => input,
                            Err(reason) => {
                                return SemanticTransitionDecision::Undetermined {
                                    reason,
                                    work,
                                    stats,
                                    evidence: None,
                                };
                            },
                        },
                        output,
                        effect: action_image.effect,
                        effect_class: action_image.effect_class,
                        resource,
                        premises: completed.premises,
                        normalization_hops: completed.normalization_hops,
                        work: 0,
                    },
                });
            }
            transitions.sort_unstable_by(|left, right| {
                left.receipt
                    .output
                    .cmp(&right.receipt.output)
                    .then_with(|| left.receipt.rule.cmp(&right.receipt.rule))
                    .then_with(|| left.substitution.cmp(&right.substitution))
                    .then_with(|| left.receipt.premises.cmp(&right.receipt.premises))
                    .then_with(|| {
                        left.receipt
                            .normalization_hops
                            .cmp(&right.receipt.normalization_hops)
                    })
                    .then_with(|| left.receipt.resource.cmp(&right.receipt.resource))
            });
            transitions.dedup_by(|left, right| {
                left.receipt.output == right.receipt.output
                    && left.receipt.rule == right.receipt.rule
                    && left.substitution == right.substitution
                    && left.receipt.premises == right.receipt.premises
                    && left.receipt.resource == right.receipt.resource
                    && left.receipt.normalization_hops == right.receipt.normalization_hops
            });
            if transitions.len() > limits.outputs {
                return SemanticTransitionDecision::Undetermined {
                    reason: SemanticMatchUndetermined::OutputLimitExceeded,
                    work,
                    stats,
                    evidence: None,
                };
            }
            let root_count = match transitions.iter().try_fold(0usize, |count, transition| {
                count
                    .checked_add(1)?
                    .checked_add(usize::from(transition.grade_root.is_some()))?
                    .checked_add(transition.substitution.bindings.len())
            }) {
                Some(count) => count,
                None => {
                    return SemanticTransitionDecision::Undetermined {
                        reason: SemanticMatchUndetermined::OutputLimitExceeded,
                        work,
                        stats,
                        evidence: None,
                    };
                },
            };
            let mut publication_roots = Vec::new();
            if publication_roots.try_reserve_exact(root_count).is_err() {
                return SemanticTransitionDecision::Undetermined {
                    reason: SemanticMatchUndetermined::AllocationFailed,
                    work,
                    stats,
                    evidence: None,
                };
            }
            for transition in &transitions {
                publication_roots.push(egraph.find(transition.output));
                if let Some(grade_root) = transition.grade_root {
                    publication_roots.push(egraph.find(grade_root));
                }
                publication_roots.extend(
                    transition
                        .substitution
                        .bindings
                        .iter()
                        .map(|(_, value)| egraph.find(*value)),
                );
            }
            let (published_egraph, publication_remap) = match project_reachable_egraph(
                &egraph,
                &publication_roots,
                &mut work,
                ProjectionLimits {
                    work: limits.work,
                    nodes: limits.output_nodes,
                    bytes: limits.output_bytes,
                    limit_reason: SemanticMatchUndetermined::OutputLimitExceeded,
                },
                &mut is_cancelled,
            ) {
                Ok(projected) => projected,
                Err(reason) => {
                    return SemanticTransitionDecision::Undetermined {
                        reason,
                        work,
                        stats,
                        evidence: None,
                    };
                },
            };
            for transition in &mut transitions {
                transition.output =
                    match remapped_eclass(&publication_remap, egraph.find(transition.output)) {
                        Ok(output) => output,
                        Err(reason) => {
                            return SemanticTransitionDecision::Undetermined {
                                reason,
                                work,
                                stats,
                                evidence: None,
                            };
                        },
                    };
                if let Some(grade_root) = transition.grade_root {
                    transition.grade_root =
                        match remapped_eclass(&publication_remap, egraph.find(grade_root)) {
                            Ok(root) => Some(root),
                            Err(reason) => {
                                return SemanticTransitionDecision::Undetermined {
                                    reason,
                                    work,
                                    stats,
                                    evidence: None,
                                };
                            },
                        };
                }
                for (_, value) in &mut transition.substitution.bindings {
                    *value = match remapped_eclass(&publication_remap, egraph.find(*value)) {
                        Ok(value) => value,
                        Err(reason) => {
                            return SemanticTransitionDecision::Undetermined {
                                reason,
                                work,
                                stats,
                                evidence: None,
                            };
                        },
                    };
                }
            }
            for transition in &mut transitions {
                transition.receipt.work = work;
            }
            if transitions.is_empty() {
                SemanticTransitionDecision::Refuted {
                    reason: SemanticMatchRefutation::NoTransition,
                    evidence: None,
                }
            } else {
                SemanticTransitionDecision::Proven(ProvenSemanticTransitions {
                    egraph: published_egraph,
                    transitions,
                    work,
                    stats,
                })
            }
        })();
        if retain_evidence
            && (active.is_some()
                || fork.is_some()
                || !frontier.is_empty()
                || !completed.is_empty()
                || pending.is_some()
                || judgments.is_some())
        {
            retain_failure_evidence(
                &mut decision,
                FailureEvidencePhase::Entry {
                    active,
                    fork,
                    frontier,
                    completed,
                    pending,
                    judgments,
                },
            );
        }
        (decision, work)
    }
}

fn publish_rewrite_step_roster<C>(
    image: &TheorySemanticImageV1,
    cost_image: Option<VerifiedCostImageV1<'_>>,
    relation_sort: TheorySortId,
    image_fingerprint: [u8; 32],
    input: Vec<u8>,
    egraph: EGraph<FramedSemanticOperator>,
    completed: Vec<CompletedActionBranch>,
    limits: SemanticTransitionLimits,
    work: &mut u64,
    stats: SetAutomatonStats,
    is_cancelled: &mut C,
) -> SemanticTransitionDecision
where
    C: FnMut() -> bool,
{
    let steps = match normalization_successor_steps(
        image,
        &egraph,
        relation_sort,
        &input,
        completed,
        work,
        limits,
        is_cancelled,
    ) {
        Ok(steps) => steps,
        Err((reason, evidence)) => {
            return SemanticTransitionDecision::Undetermined {
                reason,
                work: *work,
                stats,
                evidence: Some(evidence),
            };
        },
    };
    let mut remaining = steps.into_iter();
    let mut current = None;
    let mut occurrences = Vec::new();
    let mut decision = (|| {
        if remaining.len() > limits.outputs {
            return SemanticTransitionDecision::Undetermined {
                reason: SemanticMatchUndetermined::OutputLimitExceeded,
                work: *work,
                stats,
                evidence: None,
            };
        }
        let mut roots = Vec::new();
        if roots
            .try_reserve_exact(remaining.len().saturating_mul(2))
            .is_err()
        {
            return SemanticTransitionDecision::Undetermined {
                reason: SemanticMatchUndetermined::AllocationFailed,
                work: *work,
                stats,
                evidence: None,
            };
        }
        roots.extend(
            remaining
                .as_slice()
                .iter()
                .map(|step| egraph.find(step.output)),
        );
        roots.extend(
            remaining
                .as_slice()
                .iter()
                .filter_map(|step| step.grade.as_ref().map(|grade| egraph.find(grade.root))),
        );
        let (published_egraph, remap) = match project_reachable_egraph(
            &egraph,
            &roots,
            work,
            ProjectionLimits {
                work: limits.work,
                nodes: limits.output_nodes,
                bytes: limits.output_bytes,
                limit_reason: SemanticMatchUndetermined::OutputLimitExceeded,
            },
            is_cancelled,
        ) {
            Ok(projected) => projected,
            Err(reason) => {
                return SemanticTransitionDecision::Undetermined {
                    reason,
                    work: *work,
                    stats,
                    evidence: None,
                };
            },
        };
        if occurrences.try_reserve_exact(remaining.len()).is_err() {
            return SemanticTransitionDecision::Undetermined {
                reason: SemanticMatchUndetermined::AllocationFailed,
                work: *work,
                stats,
                evidence: None,
            };
        }
        while let Some(row) = remaining.next() {
            current = Some(row);
            let step = current.as_ref().unwrap();
            let output = match remapped_eclass(&remap, egraph.find(step.output)) {
                Ok(output) => output,
                Err(reason) => {
                    return SemanticTransitionDecision::Undetermined {
                        reason,
                        work: *work,
                        stats,
                        evidence: None,
                    };
                },
            };
            let grade_metadata = match (cost_image, step.grade.as_ref()) {
                (None, None) => None,
                (Some(cost), Some(grade)) => {
                    let root = match remapped_eclass(&remap, egraph.find(grade.root)) {
                        Ok(root) => root,
                        Err(reason) => {
                            return SemanticTransitionDecision::Undetermined {
                                reason,
                                work: *work,
                                stats,
                                evidence: None,
                            };
                        },
                    };
                    Some((cost.grade_sort(), cost.fingerprint(), root))
                },
                _ => {
                    return SemanticTransitionDecision::Undetermined {
                        reason: SemanticMatchUndetermined::ResourceGradeUnavailable,
                        work: *work,
                        stats,
                        evidence: None,
                    };
                },
            };
            let step = current.take().unwrap();
            let (resource, grade_root) = match step.grade {
                None => (SemanticResourceReceipt::NoSemanticGrade, None),
                Some(grade) => {
                    let (grade_sort, cost_image_fingerprint, root) = grade_metadata.unwrap();
                    (
                        SemanticResourceReceipt::Checked {
                            grade_sort,
                            grade: grade.key,
                            cost_image_fingerprint,
                        },
                        Some(root),
                    )
                },
            };
            occurrences.push(SemanticRewriteStepOccurrence {
                ordinal: occurrences.len(),
                output,
                output_sort: relation_sort,
                resource,
                grade_root,
                receipt: step.proof,
            });
        }
        SemanticTransitionDecision::ProvenSteps(ProvenSemanticRewriteSteps {
            egraph: published_egraph,
            language_fingerprint: image.language_fingerprint,
            theory_fingerprint: image.theory_fingerprint,
            image_fingerprint,
            relation_sort,
            input,
            occurrences: std::mem::take(&mut occurrences),
            work: *work,
            stats,
        })
    })();
    retain_failure_evidence(
        &mut decision,
        FailureEvidencePhase::Publication { remaining, current, occurrences },
    );
    decision
}

fn publish_relation_normal_forms<C>(
    image: &TheorySemanticImageV1,
    relation_sort: TheorySortId,
    image_fingerprint: [u8; 32],
    input: &[u8],
    egraph: EGraph<FramedSemanticOperator>,
    completed: Vec<CompletedActionBranch>,
    limits: SemanticTransitionLimits,
    work: &mut u64,
    stats: SetAutomatonStats,
    is_cancelled: &mut C,
) -> SemanticTransitionDecision
where
    C: FnMut() -> bool,
{
    let mut normal_forms = Vec::new();
    if normal_forms.try_reserve_exact(completed.len()).is_err() {
        return SemanticTransitionDecision::Undetermined {
            reason: SemanticMatchUndetermined::AllocationFailed,
            work: *work,
            stats,
            evidence: None,
        };
    }
    for completed in completed {
        if completed.rule.is_some()
            || !completed.substitution.is_empty()
            || !completed.premises.is_empty()
        {
            return SemanticTransitionDecision::Undetermined {
                reason: SemanticMatchUndetermined::InvalidImageEvidence,
                work: *work,
                stats,
                evidence: None,
            };
        }
        let output_key = match exact_ground_key(
            &egraph,
            completed.output,
            work,
            GroundKeyLimits {
                work: limits.work,
                nodes: limits.output_nodes,
                bytes: limits.output_bytes,
                limit_reason: SemanticMatchUndetermined::OutputLimitExceeded,
            },
            is_cancelled,
        ) {
            Ok(key) => key,
            Err(reason) => {
                return SemanticTransitionDecision::Undetermined {
                    reason,
                    work: *work,
                    stats,
                    evidence: None,
                };
            },
        };
        let output = match clone_copy_slice(output_key.as_bytes()) {
            Ok(output) => output,
            Err(reason) => {
                return SemanticTransitionDecision::Undetermined {
                    reason,
                    work: *work,
                    stats,
                    evidence: None,
                };
            },
        };
        let receipt_input = match clone_copy_slice(input) {
            Ok(input) => input,
            Err(reason) => {
                return SemanticTransitionDecision::Undetermined {
                    reason,
                    work: *work,
                    stats,
                    evidence: None,
                };
            },
        };
        normal_forms.push(SemanticRelationNormalForm {
            output: egraph.find(completed.output),
            output_sort: relation_sort,
            receipt: SemanticRelationNormalFormReceipt {
                language_fingerprint: image.language_fingerprint,
                theory_fingerprint: image.theory_fingerprint,
                image_fingerprint,
                relation_sort,
                input: receipt_input,
                output,
                normalization_hops: completed.normalization_hops,
                work: 0,
            },
        });
    }
    normal_forms.sort_unstable_by(|left, right| {
        left.receipt
            .output
            .cmp(&right.receipt.output)
            .then_with(|| {
                left.receipt
                    .normalization_hops
                    .cmp(&right.receipt.normalization_hops)
            })
    });
    let mut publication_roots = Vec::new();
    if publication_roots
        .try_reserve_exact(normal_forms.len())
        .is_err()
    {
        return SemanticTransitionDecision::Undetermined {
            reason: SemanticMatchUndetermined::AllocationFailed,
            work: *work,
            stats,
            evidence: None,
        };
    }
    publication_roots.extend(normal_forms.iter().map(|form| egraph.find(form.output)));
    let (published_egraph, publication_remap) = match project_reachable_egraph(
        &egraph,
        &publication_roots,
        work,
        ProjectionLimits {
            work: limits.work,
            nodes: limits.output_nodes,
            bytes: limits.output_bytes,
            limit_reason: SemanticMatchUndetermined::OutputLimitExceeded,
        },
        is_cancelled,
    ) {
        Ok(projected) => projected,
        Err(reason) => {
            return SemanticTransitionDecision::Undetermined {
                reason,
                work: *work,
                stats,
                evidence: None,
            };
        },
    };
    for form in &mut normal_forms {
        form.output = match remapped_eclass(&publication_remap, egraph.find(form.output)) {
            Ok(output) => output,
            Err(reason) => {
                return SemanticTransitionDecision::Undetermined {
                    reason,
                    work: *work,
                    stats,
                    evidence: None,
                };
            },
        };
        form.receipt.work = *work;
    }
    SemanticTransitionDecision::ProvenRelation(ProvenSemanticRelationNormalForms {
        egraph: published_egraph,
        normal_forms,
        work: *work,
        stats,
    })
}

/// Request bounds are explicit and may only attenuate an installed theory's
/// limits.  No execution entry point has an unbounded default.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SemanticTransitionLimits {
    pub work: u64,
    /// Independent bound on private normalization-machine transitions. It is
    /// not interchangeable with logical work: a cheap cyclic rewrite must
    /// still be unable to run indefinitely.
    pub normalization_steps: usize,
    pub outputs: usize,
    pub frontier: usize,
    pub proofs: usize,
    pub proof_nodes: usize,
    pub term_nodes: usize,
    pub term_bytes: usize,
    pub output_nodes: usize,
    pub output_bytes: usize,
}

impl From<TheoryLimitsV1> for SemanticTransitionLimits {
    fn from(limits: TheoryLimitsV1) -> Self {
        Self {
            work: u64::from(limits.max_steps),
            normalization_steps: limits.max_steps as usize,
            outputs: limits.max_frontier as usize,
            frontier: limits.max_frontier as usize,
            proofs: limits.max_frontier as usize,
            proof_nodes: limits.max_proof_nodes as usize,
            term_nodes: limits.max_term_nodes as usize,
            term_bytes: limits.max_output_bytes as usize,
            output_nodes: limits.max_output_nodes as usize,
            output_bytes: limits.max_output_bytes as usize,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum SemanticResourceReceipt {
    /// The authoritative theory is not a `Cost(G)` presentation. This is not a
    /// zero-cost claim: host execution resources remain independently metered.
    NoSemanticGrade,
    /// Exact grade evidence emitted by a verified cost image. The transition
    /// kernel never manufactures a unit from an action's effect class.
    Checked {
        grade_sort: TheorySortId,
        grade: Vec<u8>,
        cost_image_fingerprint: [u8; 32],
    },
    /// A named normalization action's ordered Cost(G) product. Every hop
    /// carries the exhaustive source-graded proof roster and the selected
    /// proof coordinate; equal outputs with different proofs remain distinct.
    CheckedTraceV2 {
        grade_sort: TheorySortId,
        grade: Vec<u8>,
        cost_image_fingerprint: [u8; 32],
        entry_grade: Vec<u8>,
        hops: Vec<SemanticGradedNormalizationHopReceiptV2>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct SemanticGradedNormalizationProofReceiptV2 {
    pub proof: SemanticNormalizationStepReceiptV1,
    pub grade: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct SemanticGradedNormalizationHopReceiptV2 {
    pub before: Vec<u8>,
    pub after: Vec<u8>,
    pub exhaustive_proofs: Vec<SemanticGradedNormalizationProofReceiptV2>,
    pub selected_proof: usize,
    pub charged_work: u64,
}

/// One complete proof of a directed rewrite used by private normalization.
/// Exact before/after keys make the witness independent of transient e-class
/// identifiers while the premise receipts retain the complete derivation.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct SemanticNormalizationStepReceiptV1 {
    pub rule: TheoryRuleProgramId,
    pub before: Vec<u8>,
    pub after: Vec<u8>,
    pub premises: Vec<SemanticPremiseReceipt>,
}

/// One exhaustively enumerated private normalization hop. Multiple proofs of
/// the same exact successor remain visible instead of becoming duplicate
/// public states.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct SemanticNormalizationHopReceiptV1 {
    pub before: Vec<u8>,
    pub after: Vec<u8>,
    pub exhaustive_proofs: Vec<SemanticNormalizationStepReceiptV1>,
    pub charged_work: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemanticTransitionReceipt {
    pub language_fingerprint: [u8; 32],
    pub theory_fingerprint: [u8; 32],
    pub image_fingerprint: [u8; 32],
    pub action: TheoryActionId,
    pub rule: TheoryRuleProgramId,
    pub input: Vec<u8>,
    pub output: Vec<u8>,
    pub effect: TheoryEffectId,
    pub effect_class: SemanticEffectClassV1,
    pub resource: SemanticResourceReceipt,
    pub premises: Vec<SemanticPremiseReceipt>,
    pub normalization_hops: Vec<SemanticNormalizationHopReceiptV1>,
    pub work: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemanticActionSubstitution {
    bindings: Vec<(TheoryVariableId, EClassId)>,
}

impl SemanticActionSubstitution {
    pub fn get(&self, variable: TheoryVariableId) -> Option<EClassId> {
        self.bindings
            .binary_search_by_key(&variable, |(candidate, _)| *candidate)
            .ok()
            .map(|index| self.bindings[index].1)
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = (TheoryVariableId, EClassId)> + '_ {
        self.bindings.iter().copied()
    }
}

impl PartialOrd for SemanticActionSubstitution {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for SemanticActionSubstitution {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.bindings.cmp(&other.bindings)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemanticTransition {
    pub output: EClassId,
    pub output_sort: TheorySortId,
    /// Source-derived grade retained in the same published e-graph as output.
    grade_root: Option<EClassId>,
    pub substitution: SemanticActionSubstitution,
    pub receipt: SemanticTransitionReceipt,
}

pub struct ProvenSemanticTransitions {
    egraph: EGraph<FramedSemanticOperator>,
    pub transitions: Vec<SemanticTransition>,
    pub work: u64,
    pub stats: SetAutomatonStats,
}

/// A direct relation result has no named action, entry rule, or action effect.
/// Rechecking the receipt means replaying its exact-keyed hops and the final
/// exhaustive no-successor query against this image and installed owner.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemanticRelationNormalFormReceipt {
    pub language_fingerprint: [u8; 32],
    pub theory_fingerprint: [u8; 32],
    pub image_fingerprint: [u8; 32],
    pub relation_sort: TheorySortId,
    pub input: Vec<u8>,
    pub output: Vec<u8>,
    pub normalization_hops: Vec<SemanticNormalizationHopReceiptV1>,
    pub work: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemanticRelationNormalForm {
    pub output: EClassId,
    pub output_sort: TheorySortId,
    pub receipt: SemanticRelationNormalFormReceipt,
}

pub struct ProvenSemanticRelationNormalForms {
    egraph: EGraph<FramedSemanticOperator>,
    normal_forms: Vec<SemanticRelationNormalForm>,
    pub work: u64,
    pub stats: SetAutomatonStats,
}

/// One directed rewrite proof occurrence. Equal output keys remain separate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemanticRewriteStepOccurrence {
    pub ordinal: usize,
    pub output: EClassId,
    pub output_sort: TheorySortId,
    pub resource: SemanticResourceReceipt,
    /// Checked cost-grade root in the same published e-graph as `output`.
    /// Only the kernel may pair this root with the opaque receipt key.
    grade_root: Option<EClassId>,
    pub receipt: SemanticNormalizationStepReceiptV1,
}

/// Exhaustive one-step result. An empty roster is checked no-successor
/// evidence. `work` is the aggregate charge for the entire enumeration.
pub struct ProvenSemanticRewriteSteps {
    egraph: EGraph<FramedSemanticOperator>,
    pub language_fingerprint: [u8; 32],
    pub theory_fingerprint: [u8; 32],
    pub image_fingerprint: [u8; 32],
    pub relation_sort: TheorySortId,
    pub input: Vec<u8>,
    pub occurrences: Vec<SemanticRewriteStepOccurrence>,
    pub work: u64,
    pub stats: SetAutomatonStats,
}

impl ProvenSemanticRewriteSteps {
    pub fn egraph(&self) -> &EGraph<FramedSemanticOperator> {
        &self.egraph
    }

    /// Re-admit one kernel-retained grade as an owned input to an installed
    /// guest-to-host projection. This uses the same reachable-egraph projector
    /// and exact-key checker as other chained semantic queries. The opaque
    /// receipt bytes are checked against the fresh root, never decoded.
    pub fn admit_grade_at<C: FnMut() -> bool>(
        &self,
        index: usize,
        limits: SemanticInputLimits,
        is_cancelled: C,
    ) -> (SemanticInputDecision, u64) {
        let Some(occurrence) = self.occurrences.get(index) else {
            return (
                SemanticInputDecision::Undetermined {
                    reason: SemanticMatchUndetermined::InvalidImageEvidence,
                    work: 0,
                },
                0,
            );
        };
        admit_checked_grade(
            &self.egraph,
            occurrence.grade_root,
            &occurrence.resource,
            limits,
            is_cancelled,
        )
    }

    pub fn into_parts(
        self,
    ) -> (EGraph<FramedSemanticOperator>, Vec<SemanticRewriteStepOccurrence>) {
        (self.egraph, self.occurrences)
    }
}

fn admit_checked_grade<C: FnMut() -> bool>(
    egraph: &EGraph<FramedSemanticOperator>,
    grade_root: Option<EClassId>,
    resource: &SemanticResourceReceipt,
    limits: SemanticInputLimits,
    is_cancelled: C,
) -> (SemanticInputDecision, u64) {
    let Some(root) = grade_root else {
        return (
            SemanticInputDecision::Undetermined {
                reason: SemanticMatchUndetermined::ResourceGradeUnavailable,
                work: 0,
            },
            0,
        );
    };
    let grade = match resource {
        SemanticResourceReceipt::Checked { grade, .. }
        | SemanticResourceReceipt::CheckedTraceV2 { grade, .. } => grade,
        SemanticResourceReceipt::NoSemanticGrade => {
            return (
                SemanticInputDecision::Undetermined {
                    reason: SemanticMatchUndetermined::ResourceGradeUnavailable,
                    work: 0,
                },
                0,
            );
        },
    };
    let (decision, work) = admit_existing_root(egraph, root, limits, is_cancelled);
    match decision {
        SemanticInputDecision::Proven(input)
            if input.exact_key().as_bytes() == grade.as_slice() =>
        {
            (SemanticInputDecision::Proven(input), work)
        },
        SemanticInputDecision::Proven(_) => (
            SemanticInputDecision::Undetermined {
                reason: SemanticMatchUndetermined::InvalidImageEvidence,
                work,
            },
            work,
        ),
        other => (other, work),
    }
}

/// Operation-local copy of one already published closed root into a bounded
/// input. The e-graph projector and exact-ground-key routine are shared with
/// ordinary result chaining; this introduces no new term decoder or matcher.
fn admit_existing_root<C: FnMut() -> bool>(
    source: &EGraph<FramedSemanticOperator>,
    root: EClassId,
    limits: SemanticInputLimits,
    mut is_cancelled: C,
) -> (SemanticInputDecision, u64) {
    let mut work = 0;
    let admitted = (|| {
        let source_root = source
            .try_find(root)
            .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
        let (graph, remap) = project_reachable_egraph(
            source,
            &[source_root],
            &mut work,
            ProjectionLimits {
                work: limits.work,
                nodes: limits.nodes,
                bytes: limits.bytes,
                limit_reason: SemanticMatchUndetermined::InputLimitExceeded,
            },
            &mut is_cancelled,
        )?;
        let root = remapped_eclass(&remap, source_root)?;
        let exact_key = exact_ground_key(
            &graph,
            root,
            &mut work,
            GroundKeyLimits {
                work: limits.work,
                nodes: limits.nodes,
                bytes: limits.bytes,
                limit_reason: SemanticMatchUndetermined::InputLimitExceeded,
            },
            &mut is_cancelled,
        )?;
        Ok(SemanticTransitionInput {
            egraph: graph,
            root,
            exact_key,
            admission_work: work,
        })
    })();
    match admitted {
        Ok(input) => (SemanticInputDecision::Proven(input), work),
        Err(reason) => (SemanticInputDecision::Undetermined { reason, work }, work),
    }
}

impl ProvenSemanticRelationNormalForms {
    pub fn egraph(&self) -> &EGraph<FramedSemanticOperator> {
        &self.egraph
    }

    /// Immutable roster from this kernel execution. Callers may inspect it,
    /// but cannot substitute a different output before a subsequent checked
    /// query is admitted from its exact e-graph.
    pub fn normal_forms(&self) -> &[SemanticRelationNormalForm] {
        &self.normal_forms
    }

    /// Admit one unary authored query around a proven normal form. The
    /// existing reachable-graph projector copies only this result's closed
    /// subgraph, then the existing exact-key admission machinery checks the
    /// new root. No reflected term, source rendering, reparsing, or second
    /// copy of the projected graph is involved.
    pub fn admit_unary_query_at<C: FnMut() -> bool>(
        &self,
        index: usize,
        image: &TheorySemanticImageV1,
        constructor: TheoryConstructorId,
        limits: SemanticInputLimits,
        is_cancelled: C,
    ) -> (SemanticInputDecision, u64) {
        self.admit_at(index, Some((image, constructor)), limits, is_cancelled)
    }

    /// Re-admit a selected relation result as the input of a subsequent
    /// installed projection. This shares the same closed, exact-keyed
    /// reachable-graph projection as unary query admission.
    pub fn admit_output_at<C: FnMut() -> bool>(
        &self,
        index: usize,
        limits: SemanticInputLimits,
        is_cancelled: C,
    ) -> (SemanticInputDecision, u64) {
        self.admit_at(index, None, limits, is_cancelled)
    }

    fn admit_at<C: FnMut() -> bool>(
        &self,
        index: usize,
        query: Option<(&TheorySemanticImageV1, TheoryConstructorId)>,
        limits: SemanticInputLimits,
        mut is_cancelled: C,
    ) -> (SemanticInputDecision, u64) {
        let mut work = 0;
        let admitted = (|| {
            let form = self
                .normal_forms
                .get(index)
                .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
            let operator =
                query.map(|(_, constructor)| TheoryImageOperatorV1::Constructor(constructor));
            let encoding = match (query, operator.as_ref()) {
                (Some((image, constructor)), Some(operator)) => {
                    let signature = image
                        .constructors
                        .get(constructor.0 as usize)
                        .filter(|signature| signature.id == constructor)
                        .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
                    if signature.domain.as_slice() != [form.output_sort] {
                        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                    }
                    Some(
                        TheoryPositionalNativeEncoding::new(operator)?
                            .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?,
                    )
                },
                (None, None) => None,
                _ => return Err(SemanticMatchUndetermined::InvalidImageEvidence),
            };
            let query_bytes = match &encoding {
                Some(encoding) => encoding
                    .framed_bytes()
                    .checked_add(12)
                    .ok_or(SemanticMatchUndetermined::InputLimitExceeded)?,
                None => 0,
            };
            let source_nodes = limits
                .nodes
                .checked_sub(usize::from(encoding.is_some()))
                .ok_or(SemanticMatchUndetermined::InputLimitExceeded)?;
            let source_bytes = limits
                .bytes
                .checked_sub(query_bytes)
                .ok_or(SemanticMatchUndetermined::InputLimitExceeded)?;
            let (mut graph, remap) = project_reachable_egraph(
                &self.egraph,
                &[form.output],
                &mut work,
                ProjectionLimits {
                    work: limits.work,
                    nodes: source_nodes,
                    bytes: source_bytes,
                    limit_reason: SemanticMatchUndetermined::InputLimitExceeded,
                },
                &mut is_cancelled,
            )?;
            let child = remapped_eclass(&remap, self.egraph.find(form.output))?;
            let root = if let Some(encoding) = encoding {
                charge_work(&mut work, limits.work, &mut is_cancelled)?;
                if !graph.set_additional_node_budget(1) {
                    return Err(SemanticMatchUndetermined::InputLimitExceeded);
                }
                let mut children = Vec::new();
                children
                    .try_reserve_exact(1)
                    .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                children.push(child);
                graph
                    .try_add_with_budget(ENode::new(encoding.encode()?, children))
                    .ok_or(SemanticMatchUndetermined::EGraphNodeBudgetExhausted)?
            } else {
                child
            };
            let root = graph.find(root);
            let exact_key = exact_ground_key(
                &graph,
                root,
                &mut work,
                GroundKeyLimits {
                    work: limits.work,
                    nodes: limits.nodes,
                    bytes: limits.bytes,
                    limit_reason: SemanticMatchUndetermined::InputLimitExceeded,
                },
                &mut is_cancelled,
            )?;
            Ok(SemanticTransitionInput {
                egraph: graph,
                root,
                exact_key,
                admission_work: work,
            })
        })();
        match admitted {
            Ok(input) => (SemanticInputDecision::Proven(input), work),
            Err(reason) => (SemanticInputDecision::Undetermined { reason, work }, work),
        }
    }

    pub fn into_parts(self) -> (EGraph<FramedSemanticOperator>, Vec<SemanticRelationNormalForm>) {
        (self.egraph, self.normal_forms)
    }
}

impl ProvenSemanticTransitions {
    pub fn egraph(&self) -> &EGraph<FramedSemanticOperator> {
        &self.egraph
    }

    /// Re-admit a named action's source-derived grade for an installed
    /// guest-to-host projection. Receipt bytes must match the retained root.
    pub fn admit_grade_at<C: FnMut() -> bool>(
        &self,
        index: usize,
        limits: SemanticInputLimits,
        is_cancelled: C,
    ) -> (SemanticInputDecision, u64) {
        let Some(transition) = self.transitions.get(index) else {
            return (
                SemanticInputDecision::Undetermined {
                    reason: SemanticMatchUndetermined::InvalidImageEvidence,
                    work: 0,
                },
                0,
            );
        };
        admit_checked_grade(
            &self.egraph,
            transition.grade_root,
            &transition.receipt.resource,
            limits,
            is_cancelled,
        )
    }

    pub fn into_parts(self) -> (EGraph<FramedSemanticOperator>, Vec<SemanticTransition>) {
        (self.egraph, self.transitions)
    }
}

pub struct SemanticFailureEvidence {
    phase: FailureEvidencePhase,
}

enum FailureEvidencePhase {
    Entry {
        active: Option<ActionBranch>,
        fork: Option<ActionBranch>,
        frontier: VecDeque<ActionBranch>,
        completed: Vec<CompletedActionBranch>,
        pending: Option<SemanticPremiseReceipt>,
        judgments:
            Option<(TheoryRuleProgramId, u32, std::vec::IntoIter<SemanticJudgmentProofReceipt>)>,
    },
    Preparation {
        remaining: std::vec::IntoIter<CompletedActionBranch>,
        current: Option<CompletedActionBranch>,
        steps: Vec<NormalizationSuccessorStep>,
    },
    Publication {
        remaining: std::vec::IntoIter<NormalizationSuccessorStep>,
        current: Option<NormalizationSuccessorStep>,
        occurrences: Vec<SemanticRewriteStepOccurrence>,
    },
}

impl SemanticFailureEvidence {
    pub fn visit_receipts<P, S, J>(&self, mut premise_group: P, mut step: S, mut judgment_group: J)
    where
        P: FnMut(&[SemanticPremiseReceipt]),
        S: FnMut(&SemanticNormalizationStepReceiptV1),
        J: FnMut(TheoryRuleProgramId, u32, &[SemanticJudgmentProofReceipt]),
    {
        match &self.phase {
            FailureEvidencePhase::Entry {
                active,
                fork,
                frontier,
                completed,
                pending,
                judgments,
            } => {
                for row in completed {
                    premise_group(&row.premises);
                }
                for row in active.iter().chain(fork.iter()).chain(frontier.iter()) {
                    premise_group(&row.premises);
                }
                if let Some(receipt) = pending {
                    premise_group(std::slice::from_ref(receipt));
                }
                if let Some((rule, premise, proofs)) = judgments {
                    judgment_group(*rule, *premise, proofs.as_slice());
                }
            },
            FailureEvidencePhase::Preparation { remaining, current, steps } => {
                for row in steps {
                    step(&row.proof);
                }
                for row in current.iter().chain(remaining.as_slice().iter()) {
                    premise_group(&row.premises);
                }
            },
            FailureEvidencePhase::Publication { remaining, current, occurrences } => {
                for row in occurrences {
                    step(&row.receipt);
                }
                for row in current.iter().chain(remaining.as_slice().iter()) {
                    step(&row.proof);
                }
            },
        }
    }
}

fn retain_failure_evidence(decision: &mut SemanticTransitionDecision, phase: FailureEvidencePhase) {
    match decision {
        SemanticTransitionDecision::Refuted { evidence, .. }
        | SemanticTransitionDecision::Undetermined { evidence, .. } => {
            if evidence.is_none() {
                *evidence = Some(SemanticFailureEvidence { phase });
            }
        },
        _ => {},
    }
}

pub enum SemanticTransitionDecision {
    Proven(ProvenSemanticTransitions),
    ProvenRelation(ProvenSemanticRelationNormalForms),
    ProvenSteps(ProvenSemanticRewriteSteps),
    Refuted {
        reason: SemanticMatchRefutation,
        evidence: Option<SemanticFailureEvidence>,
    },
    Undetermined {
        evidence: Option<SemanticFailureEvidence>,
        reason: SemanticMatchUndetermined,
        work: u64,
        stats: SetAutomatonStats,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SemanticProjectionEvidence {
    Rule {
        source_occurrence: u32,
        rule: TheoryRuleProgramId,
        resource: SemanticResourceReceipt,
        premises: Vec<SemanticPremiseReceipt>,
    },
    Carrier {
        carrier: TheoryLiteralCarrierV1,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemanticProjectionReceipt {
    pub projected_language_fingerprint: [u8; 32],
    pub base_image_fingerprint: [u8; 32],
    pub image_fingerprint: [u8; 32],
    pub host_signature_fingerprint: [u8; 32],
    pub host_codec_profile_fingerprint: [u8; 32],
    pub projection: u32,
    pub direction: ProjectionDirectionV1,
    pub input_sort: TheorySortId,
    pub output_sort: TheorySortId,
    pub evidence: SemanticProjectionEvidence,
    pub input: Vec<u8>,
    pub output: Vec<u8>,
    pub work: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemanticProjectionValue {
    pub output: EClassId,
    pub output_sort: TheorySortId,
    pub substitution: SemanticActionSubstitution,
    pub receipt: SemanticProjectionReceipt,
}

pub struct ProvenSemanticProjections {
    egraph: EGraph<FramedSemanticOperator>,
    pub values: Vec<SemanticProjectionValue>,
    pub work: u64,
    pub stats: SetAutomatonStats,
}

impl ProvenSemanticProjections {
    pub fn egraph(&self) -> &EGraph<FramedSemanticOperator> {
        &self.egraph
    }

    /// Re-admit one retained host result before typed reconstruction. The
    /// complete roster keeps equal-output proofs distinct; the receipt key is
    /// checked against this candidate's own e-graph root, not another member
    /// with equal bytes. Work and allocation remain bounded by the caller.
    pub fn admit_output_at<C: FnMut() -> bool>(
        &self,
        index: usize,
        limits: SemanticInputLimits,
        is_cancelled: C,
    ) -> (SemanticInputDecision, u64) {
        let Some(value) = self.values.get(index) else {
            return (
                SemanticInputDecision::Undetermined {
                    reason: SemanticMatchUndetermined::InvalidImageEvidence,
                    work: 0,
                },
                0,
            );
        };
        let (decision, work) =
            admit_existing_root(&self.egraph, value.output, limits, is_cancelled);
        match decision {
            SemanticInputDecision::Proven(input)
                if input.exact_key().as_bytes() == value.receipt.output.as_slice() =>
            {
                (SemanticInputDecision::Proven(input), work)
            },
            SemanticInputDecision::Proven(_) => (
                SemanticInputDecision::Undetermined {
                    reason: SemanticMatchUndetermined::InvalidImageEvidence,
                    work,
                },
                work,
            ),
            other => (other, work),
        }
    }

    pub fn into_parts(self) -> (EGraph<FramedSemanticOperator>, Vec<SemanticProjectionValue>) {
        (self.egraph, self.values)
    }
}

pub enum SemanticProjectionDecision {
    Proven(ProvenSemanticProjections),
    Refuted(SemanticMatchRefutation),
    Undetermined {
        reason: SemanticMatchUndetermined,
        work: u64,
        stats: SetAutomatonStats,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum SemanticIntrinsicOpcodeV1 {
    ExactTermEq,
    Utf8AtEnd,
    Utf8ScalarAt,
    Utf8Slice,
    CheckedNatAdd,
    Utf8ConcatMany,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct SemanticIntrinsicReceiptV1 {
    pub opcode: SemanticIntrinsicOpcodeV1,
    /// Recursive exact semantic keys in the opcode's declared input order.
    pub inputs: Vec<Vec<u8>>,
    /// Recursive exact semantic keys in the opcode's declared output order.
    pub outputs: Vec<Vec<u8>>,
    /// Intrinsic-local logical work; always strictly positive.
    pub work: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum SemanticPremiseReceipt {
    Freshness {
        rule: TheoryRuleProgramId,
        premise: u32,
    },
    Transition {
        rule: TheoryRuleProgramId,
        premise: u32,
        child_rule: TheoryRuleProgramId,
    },
    Judgment {
        rule: TheoryRuleProgramId,
        premise: u32,
        judgment: TheoryJudgmentId,
        proofs: u32,
        proof_steps: u32,
    },
    /// One specific judgment derivation enabling a rewrite occurrence.
    JudgmentProof {
        rule: TheoryRuleProgramId,
        premise: u32,
        proof: SemanticJudgmentProofReceipt,
    },
    ForAll {
        rule: TheoryRuleProgramId,
        premise: u32,
        elements: u32,
    },
    Intrinsic {
        rule: TheoryRuleProgramId,
        premise: u32,
        receipt: SemanticIntrinsicReceiptV1,
    },
    Guard {
        rule: TheoryRuleProgramId,
        premise: u32,
        guard_commitment: [u8; 32],
        evidence_commitment: [u8; 32],
    },
}

pub struct SemanticGuardRequest<'a> {
    pub language_fingerprint: [u8; 32],
    pub theory_fingerprint: [u8; 32],
    pub image_fingerprint: [u8; 32],
    pub rule: TheoryRuleProgramId,
    pub premise: u32,
    pub guard_commitment: [u8; 32],
    pub redex: EClassId,
    pub substitution: &'a [(TheoryVariableId, EClassId)],
    pub egraph: &'a EGraph<FramedSemanticOperator>,
    pub work_limit: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SemanticGuardDecision {
    Proven {
        evidence_commitment: [u8; 32],
        work: u64,
    },
    Refuted {
        work: u64,
    },
    Undetermined {
        reason: SemanticMatchUndetermined,
        work: u64,
    },
}

/// Capability-injected evaluator for an authoritative guard commitment.
/// Implementations are installed together with the checked theory and receive
/// no ambient authority from grammar data. When used for exhaustive rewrite
/// rosters, they must isolate effects until a selected path is committed;
/// evaluating failed or unselected proofs must not commit guest effects.
pub trait SemanticGuardEvaluator {
    fn evaluate_guard(&mut self, request: SemanticGuardRequest<'_>) -> SemanticGuardDecision;
}

struct UnavailableGuardEvaluator;

impl SemanticGuardEvaluator for UnavailableGuardEvaluator {
    fn evaluate_guard(&mut self, _request: SemanticGuardRequest<'_>) -> SemanticGuardDecision {
        SemanticGuardDecision::Undetermined {
            reason: SemanticMatchUndetermined::PremiseEvaluationUnavailable,
            work: 0,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct ScopedClauseVariable {
    activation: u64,
    variable: TheoryVariableId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum HornTermRef {
    Ground {
        class: EClassId,
        sort: TheorySortId,
    },
    Clause {
        activation: u64,
        rule: HornRuleRef,
        term: mettail_grammar_core::TheoryTermId,
        scope: Option<usize>,
    },
    Variable {
        variable: ScopedClauseVariable,
        sort: TheorySortId,
    },
    Synthetic {
        term: usize,
        sort: TheorySortId,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum HornRuleRef {
    Transition(TheoryRuleProgramId),
    Judgment(TheoryJudgmentRuleProgramId),
}

type ActionSubstitution = Vec<(TheoryVariableId, EClassId)>;

#[derive(Clone, Copy)]
enum ActionPremiseTask {
    Evaluate {
        premise: u32,
    },
    ForAllElement {
        body: u32,
        parameter: TheoryVariableId,
        element: EClassId,
    },
    RestoreForAll,
    RecordForAll {
        premise: u32,
        elements: u32,
    },
}

#[derive(Clone, Copy)]
struct ActionReturnFrame {
    parent_rule: TheoryRuleProgramId,
    parent_premise: u32,
    target: TheoryVariableId,
}

struct ActionFrame {
    rule: TheoryRuleProgramId,
    redex: EClassId,
    substitution: ActionSubstitution,
    pending: VecDeque<ActionPremiseTask>,
    saved_forall_scopes: Vec<ActionSubstitution>,
    return_to_parent: Option<ActionReturnFrame>,
}

struct ActionBranch {
    frames: Vec<ActionFrame>,
    premises: Vec<SemanticPremiseReceipt>,
}

#[derive(Clone)]
struct CheckedGradeRoot {
    root: EClassId,
    key: Vec<u8>,
}

struct CheckedGradeTraceV2 {
    entry_grade: Vec<u8>,
    hops: Vec<SemanticGradedNormalizationHopReceiptV2>,
}

struct CompletedActionBranch {
    rule: Option<TheoryRuleProgramId>,
    output: EClassId,
    grade: Option<CheckedGradeRoot>,
    grade_trace: Option<CheckedGradeTraceV2>,
    substitution: ActionSubstitution,
    premises: Vec<SemanticPremiseReceipt>,
    normalization_hops: Vec<SemanticNormalizationHopReceiptV1>,
}

struct PrivateNormalizationBranch {
    entry: CompletedActionBranch,
    current: EClassId,
    current_key: Vec<u8>,
    seen: Vec<Vec<u8>>,
    hops: Vec<SemanticNormalizationHopReceiptV1>,
}

struct NormalizationSuccessorGroup {
    output: EClassId,
    key: Vec<u8>,
    proofs: Vec<SemanticNormalizationStepReceiptV1>,
    grades: Vec<Option<CheckedGradeRoot>>,
}

struct NormalizationCandidate {
    output: EClassId,
    key: Vec<u8>,
    proofs: Vec<SemanticNormalizationStepReceiptV1>,
    selected: Option<(usize, CheckedGradeRoot, Vec<SemanticGradedNormalizationProofReceiptV2>)>,
}

struct NormalizationSuccessorStep {
    output: EClassId,
    key: Vec<u8>,
    grade: Option<CheckedGradeRoot>,
    proof: SemanticNormalizationStepReceiptV1,
    emission_order: usize,
}

enum ActionExecutionStage {
    Entry,
    Rewrite {
        branch: PrivateNormalizationBranch,
        work_before_enumeration: u64,
    },
}

type HornSubstitution = Vec<(ScopedClauseVariable, HornTermRef)>;

struct HornGoal {
    judgment: TheoryJudgmentId,
    terms: Vec<HornTermRef>,
    parent_activation: Option<u64>,
    premise_index: Option<u32>,
}

struct HornBranch {
    goals: VecDeque<HornGoal>,
    substitution: HornSubstitution,
    steps: Vec<SemanticJudgmentProofStep>,
}

#[derive(Clone, Copy)]
enum HornConstraint {
    Equation(HornTermRef, HornTermRef),
    Collection(usize),
    ComprehensionRow(usize),
    FinalizeDerived(usize),
}

struct HornUnificationBranch {
    pending: Vec<HornConstraint>,
    substitution: HornSubstitution,
}

struct HornLexicalScope {
    parent: Option<usize>,
    bindings: Vec<(TheoryVariableId, ScopedClauseVariable)>,
}

struct HornCollectionPatternState {
    sort: TheorySortId,
    operator: FramedSemanticOperator,
    collection: CollectionKind,
    patterns: Vec<HornTermRef>,
    target_arguments: Vec<HornTermRef>,
    remainder: Option<HornTermRef>,
    pattern_pathmap_mode: Option<PathMapModeV1>,
    target_pathmap_mode: Option<PathMapModeV1>,
}

struct HornComprehensionRowState {
    collection: HornCollectionPatternState,
    row_bodies: Vec<HornTermRef>,
    row_seeds: Vec<Vec<(HornTermRef, HornTermRef)>>,
    derived: Vec<HornDerivedCollection>,
    next_row: usize,
}

struct HornDerivedCollection {
    variable: ScopedClauseVariable,
    sort: TheorySortId,
    elements: Vec<HornTermRef>,
}

struct HornRowPairingBranch {
    next_left: usize,
    used_right: Vec<bool>,
    equations: Vec<(HornTermRef, HornTermRef)>,
    unmatched_left: Vec<HornTermRef>,
}

struct HornCollectionEquation {
    sort: TheorySortId,
    operator: FramedSemanticOperator,
    collection: CollectionKind,
    left_arguments: Vec<HornTermRef>,
    left_remainder: Option<HornTermRef>,
    left_pathmap_mode: Option<PathMapModeV1>,
    right_arguments: Vec<HornTermRef>,
    right_remainder: Option<HornTermRef>,
    right_pathmap_mode: Option<PathMapModeV1>,
}

enum HornTermForm {
    Variable(ScopedClauseVariable),
    Application {
        operator: FramedSemanticOperator,
        arguments: Vec<HornTermRef>,
        collection: Option<CollectionKind>,
        remainder: Option<HornTermRef>,
        pathmap_mode: Option<PathMapModeV1>,
    },
    Comprehension {
        sources: Vec<HornTermRef>,
        parameters: Vec<TheoryVariableId>,
        body: HornTermRef,
    },
}

struct HornClauseProgram<'a> {
    variables: &'a [mettail_grammar_core::TheoryImageVariableV1],
    terms: &'a [mettail_grammar_core::TheoryImageTermNodeV1],
}

struct HornSyntheticTerm {
    sort: TheorySortId,
    operator: FramedSemanticOperator,
    arguments: Vec<HornTermRef>,
    collection: Option<CollectionKind>,
    remainder: Option<HornTermRef>,
    pathmap_mode: Option<PathMapModeV1>,
}

struct HornTermView {
    term: HornTermRef,
    sort: TheorySortId,
    form: HornTermForm,
}

type ResolvedCollectionTerms = (
    TheorySortId,
    FramedSemanticOperator,
    CollectionKind,
    Option<PathMapModeV1>,
    Vec<HornTermRef>,
);

enum HornVirtualizationTask {
    Visit(HornTermRef),
    Finish {
        sort: TheorySortId,
        operator: FramedSemanticOperator,
        collection: Option<CollectionKind>,
        remainder: bool,
        pathmap_mode: Option<PathMapModeV1>,
        argument_count: usize,
        value_base: usize,
    },
}

enum RuntimeChildSortContract {
    Fixed(Vec<TheorySortId>),
    Homogeneous(TheorySortId),
    RemainderOnly,
}

struct RuntimeOperatorSignature {
    result: TheorySortId,
    children: RuntimeChildSortContract,
}

struct HornEvaluator<'a, C> {
    image: &'a TheorySemanticImageV1,
    egraph: &'a EGraph<FramedSemanticOperator>,
    work: u64,
    work_limit: u64,
    ground_key_nodes: usize,
    ground_key_bytes: usize,
    ground_key_limit_reason: SemanticMatchUndetermined,
    is_cancelled: C,
    synthetic_terms: Vec<HornSyntheticTerm>,
    lexical_scopes: Vec<HornLexicalScope>,
    collection_states: Vec<HornCollectionPatternState>,
    comprehension_states: Vec<HornComprehensionRowState>,
    derived_collections: Vec<HornDerivedCollection>,
    next_activation: u64,
    /// Openings of installed scopes for one transition rule (batch MS3). The
    /// default value is disabled and keeps the operator mismatch.
    scope_openings: scope_bridge::ScopeOpenings,
}

struct StoredScopeFrame {
    parent: Option<usize>,
    domain: TheorySortId,
    arity: u32,
}

pub fn validate_ground_term_accounted<C>(
    image: &TheorySemanticImageV1,
    egraph: &EGraph<FramedSemanticOperator>,
    root: EClassId,
    sort: TheorySortId,
    limits: SemanticInputLimits,
    initial_work: u64,
    is_cancelled: C,
) -> (Result<(), SemanticMatchUndetermined>, u64)
where
    C: FnMut() -> bool,
{
    let (result, work) = validate_ground_term_observation_accounted(
        image,
        egraph,
        root,
        sort,
        limits,
        initial_work,
        is_cancelled,
    );
    (result.map(|_| ()), work)
}

fn validate_ground_term_observation_accounted<C>(
    image: &TheorySemanticImageV1,
    egraph: &EGraph<FramedSemanticOperator>,
    root: EClassId,
    sort: TheorySortId,
    limits: SemanticInputLimits,
    initial_work: u64,
    is_cancelled: C,
) -> (Result<bool, SemanticMatchUndetermined>, u64)
where
    C: FnMut() -> bool,
{
    let mut validator = HornEvaluator {
        image,
        egraph,
        work: initial_work,
        work_limit: limits.work,
        ground_key_nodes: limits.nodes,
        ground_key_bytes: limits.bytes,
        ground_key_limit_reason: SemanticMatchUndetermined::InputLimitExceeded,
        is_cancelled,
        synthetic_terms: Vec::new(),
        lexical_scopes: Vec::new(),
        collection_states: Vec::new(),
        comprehension_states: Vec::new(),
        derived_collections: Vec::new(),
        next_activation: 0,
        scope_openings: Default::default(),
    };
    let result = validator.validate_ground_term_observation(root, sort);
    (result, validator.work)
}

impl<'a, C> HornEvaluator<'a, C>
where
    C: FnMut() -> bool,
{
    fn exact_ground_key(
        &mut self,
        root: EClassId,
    ) -> Result<ContentKey, SemanticMatchUndetermined> {
        exact_ground_key(
            self.egraph,
            root,
            &mut self.work,
            GroundKeyLimits {
                work: self.work_limit,
                nodes: self.ground_key_nodes,
                bytes: self.ground_key_bytes,
                limit_reason: self.ground_key_limit_reason,
            },
            &mut self.is_cancelled,
        )
    }

    fn charge(&mut self) -> Result<(), SemanticMatchUndetermined> {
        charge_work(&mut self.work, self.work_limit, &mut self.is_cancelled)
    }

    fn charge_units(&mut self, units: usize) -> Result<(), SemanticMatchUndetermined> {
        if (self.is_cancelled)() {
            return Err(SemanticMatchUndetermined::Cancelled);
        }
        let units =
            u64::try_from(units).map_err(|_| SemanticMatchUndetermined::WorkBudgetExhausted)?;
        self.work = self
            .work
            .checked_add(units)
            .filter(|work| *work <= self.work_limit)
            .ok_or(SemanticMatchUndetermined::WorkBudgetExhausted)?;
        Ok(())
    }

    fn fresh_activation(&mut self) -> Result<u64, SemanticMatchUndetermined> {
        let activation = self.next_activation;
        self.next_activation = self
            .next_activation
            .checked_add(1)
            .ok_or(SemanticMatchUndetermined::ProofLimitExceeded)?;
        Ok(activation)
    }

    fn synthetic_collection(
        &mut self,
        sort: TheorySortId,
        operator: FramedSemanticOperator,
        collection: CollectionKind,
        arguments: Vec<HornTermRef>,
        remainder: Option<HornTermRef>,
        pathmap_mode: Option<PathMapModeV1>,
    ) -> Result<HornTermRef, SemanticMatchUndetermined> {
        self.synthetic_terms
            .try_reserve(1)
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        let term = self.synthetic_terms.len();
        self.synthetic_terms.push(HornSyntheticTerm {
            sort,
            operator,
            arguments,
            collection: Some(collection),
            remainder,
            pathmap_mode,
        });
        Ok(HornTermRef::Synthetic { term, sort })
    }

    fn synthetic_application(
        &mut self,
        sort: TheorySortId,
        operator: FramedSemanticOperator,
        arguments: Vec<HornTermRef>,
        collection: Option<CollectionKind>,
        remainder: Option<HornTermRef>,
        pathmap_mode: Option<PathMapModeV1>,
    ) -> Result<HornTermRef, SemanticMatchUndetermined> {
        self.synthetic_terms
            .try_reserve(1)
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        let term = self.synthetic_terms.len();
        self.synthetic_terms.push(HornSyntheticTerm {
            sort,
            operator,
            arguments,
            collection,
            remainder,
            pathmap_mode,
        });
        Ok(HornTermRef::Synthetic { term, sort })
    }

    fn ground_virtual_term(
        &mut self,
        root: HornTermRef,
        substitution: &HornSubstitution,
    ) -> Result<HornTermRef, SemanticMatchUndetermined> {
        let mut tasks = Vec::new();
        tasks
            .try_reserve_exact(1)
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        tasks.push(HornVirtualizationTask::Visit(root));
        let mut values = Vec::new();
        while let Some(task) = tasks.pop() {
            self.charge()?;
            match task {
                HornVirtualizationTask::Visit(term) => {
                    let view = self.view(term, substitution)?;
                    match view.form {
                        HornTermForm::Variable(_) | HornTermForm::Comprehension { .. } => {
                            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                        },
                        HornTermForm::Application {
                            operator,
                            arguments,
                            collection,
                            remainder,
                            pathmap_mode,
                        } => {
                            if matches!(view.term, HornTermRef::Ground { .. }) {
                                values
                                    .try_reserve(1)
                                    .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                                values.push(view.term);
                                continue;
                            }
                            let child_count = arguments
                                .len()
                                .checked_add(usize::from(remainder.is_some()))
                                .ok_or(SemanticMatchUndetermined::AllocationFailed)?;
                            tasks
                                .try_reserve(child_count.saturating_add(1))
                                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                            tasks.push(HornVirtualizationTask::Finish {
                                sort: view.sort,
                                operator,
                                collection,
                                remainder: remainder.is_some(),
                                pathmap_mode,
                                argument_count: arguments.len(),
                                value_base: values.len(),
                            });
                            if let Some(remainder) = remainder {
                                tasks.push(HornVirtualizationTask::Visit(remainder));
                            }
                            for argument in arguments.into_iter().rev() {
                                tasks.push(HornVirtualizationTask::Visit(argument));
                            }
                        },
                    }
                },
                HornVirtualizationTask::Finish {
                    sort,
                    operator,
                    collection,
                    remainder,
                    pathmap_mode,
                    argument_count,
                    value_base,
                } => {
                    let expected = argument_count
                        .checked_add(usize::from(remainder))
                        .ok_or(SemanticMatchUndetermined::AllocationFailed)?;
                    if value_base > values.len() || values.len() - value_base != expected {
                        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                    }
                    let mut children = values.split_off(value_base);
                    let remainder = if remainder { children.pop() } else { None };
                    if children.len() != argument_count {
                        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                    }
                    let value = self.synthetic_application(
                        sort,
                        operator,
                        children,
                        collection,
                        remainder,
                        pathmap_mode,
                    )?;
                    values
                        .try_reserve(1)
                        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                    values.push(value);
                },
            }
        }
        match values.as_slice() {
            [value] => Ok(*value),
            _ => Err(SemanticMatchUndetermined::InvalidImageEvidence),
        }
    }

    fn project_transition_substitution(
        &mut self,
        rule: &TheoryRuleProgramV1,
        activation: u64,
        substitution: &HornSubstitution,
    ) -> Result<Vec<(TheoryVariableId, HornTermRef)>, SemanticMatchUndetermined> {
        let mut projected = Vec::new();
        projected
            .try_reserve_exact(rule.variables.len())
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        for declaration in &rule.variables {
            let variable = declaration.id;
            let scoped = ScopedClauseVariable { activation, variable };
            let Some(term) = Self::lookup_substitution(substitution, scoped) else {
                continue;
            };
            let term = self.ground_virtual_term(term, substitution)?;
            projected.push((variable, term));
        }
        Ok(projected)
    }

    fn lookup_substitution(
        substitution: &[(ScopedClauseVariable, HornTermRef)],
        variable: ScopedClauseVariable,
    ) -> Option<HornTermRef> {
        substitution
            .iter()
            .rev()
            .find_map(|(candidate, term)| (*candidate == variable).then_some(*term))
    }

    fn keyed_entry_key(
        &mut self,
        entry: EClassId,
        pair_sort: TheorySortId,
        key_sort: TheorySortId,
        value_sort: TheorySortId,
    ) -> Result<ContentKey, SemanticMatchUndetermined> {
        self.charge()?;
        let entry = self.egraph.find(entry);
        let [node] = self.egraph.nodes(entry) else {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        };
        let exact = exact_theory_operator_bytes(&node.op)
            .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
        if exact.len() != 5
            || exact[0] != 4
            || TheorySortId(read_u32(&exact[1..])) != pair_sort
            || node.children.len() != 2
        {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        }
        let TheorySortKindImageV1::Product { factors } = runtime_sort_kind(self.image, pair_sort)?
        else {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        };
        if factors.as_slice() != [key_sort, value_sort] {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        }
        let key = self.egraph.find(node.children[0]);
        self.exact_ground_key(key)
    }

    fn pathmap_mode(
        &mut self,
        marker: EClassId,
        sort: TheorySortId,
    ) -> Result<PathMapModeV1, SemanticMatchUndetermined> {
        self.charge()?;
        let marker = self.egraph.find(marker);
        let [node] = self.egraph.nodes(marker) else {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        };
        if !node.children.is_empty() {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        }
        exact_theory_pathmap_mode(&node.op, sort)
            .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)
    }

    fn clause_program(
        &self,
        rule: HornRuleRef,
    ) -> Result<HornClauseProgram<'_>, SemanticMatchUndetermined> {
        match rule {
            HornRuleRef::Transition(id) => {
                let program = self
                    .image
                    .rules
                    .get(id.0 as usize)
                    .filter(|candidate| candidate.id == id)
                    .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
                Ok(HornClauseProgram {
                    variables: &program.variables,
                    terms: &program.terms,
                })
            },
            HornRuleRef::Judgment(id) => {
                let program = self
                    .image
                    .judgment_rules
                    .get(id.0 as usize)
                    .filter(|candidate| candidate.id == id)
                    .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
                Ok(HornClauseProgram {
                    variables: &program.variables,
                    terms: &program.terms,
                })
            },
        }
    }

    fn scoped_clause_variable(
        &self,
        activation: u64,
        mut scope: Option<usize>,
        variable: TheoryVariableId,
    ) -> Result<ScopedClauseVariable, SemanticMatchUndetermined> {
        while let Some(index) = scope {
            let lexical = self
                .lexical_scopes
                .get(index)
                .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
            if let Some((_, scoped)) = lexical
                .bindings
                .iter()
                .find(|(candidate, _)| *candidate == variable)
            {
                return Ok(*scoped);
            }
            if lexical.parent.is_some_and(|parent| parent >= index) {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            }
            scope = lexical.parent;
        }
        Ok(ScopedClauseVariable { activation, variable })
    }

    fn push_lexical_scope(
        &mut self,
        parent: Option<usize>,
        parameters: &[TheoryVariableId],
    ) -> Result<(usize, Vec<ScopedClauseVariable>), SemanticMatchUndetermined> {
        let activation = self.fresh_activation()?;
        let mut bindings = Vec::new();
        bindings
            .try_reserve_exact(parameters.len())
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        let mut scoped = Vec::new();
        scoped
            .try_reserve_exact(parameters.len())
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        for parameter in parameters {
            let variable = ScopedClauseVariable { activation, variable: *parameter };
            bindings.push((*parameter, variable));
            scoped.push(variable);
        }
        self.lexical_scopes
            .try_reserve(1)
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        let index = self.lexical_scopes.len();
        if parent.is_some_and(|parent| parent >= index) {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        }
        self.lexical_scopes
            .push(HornLexicalScope { parent, bindings });
        Ok((index, scoped))
    }

    fn with_lexical_scope(
        term: HornTermRef,
        scope: usize,
    ) -> Result<HornTermRef, SemanticMatchUndetermined> {
        match term {
            HornTermRef::Clause { activation, rule, term, .. } => Ok(HornTermRef::Clause {
                activation,
                rule,
                term,
                scope: Some(scope),
            }),
            _ => Err(SemanticMatchUndetermined::InvalidImageEvidence),
        }
    }

    fn view(
        &mut self,
        mut term: HornTermRef,
        substitution: &[(ScopedClauseVariable, HornTermRef)],
    ) -> Result<HornTermView, SemanticMatchUndetermined> {
        let mut visited = BTreeSet::new();
        loop {
            self.charge()?;
            if !visited.insert(term) {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            }
            match term {
                HornTermRef::Variable { variable, sort } => {
                    if let Some(bound) = Self::lookup_substitution(substitution, variable) {
                        term = bound;
                    } else {
                        return Ok(HornTermView {
                            term,
                            sort,
                            form: HornTermForm::Variable(variable),
                        });
                    }
                },
                HornTermRef::Clause { activation, rule, term: term_id, scope } => {
                    let program = self.clause_program(rule)?;
                    let node = program
                        .terms
                        .get(term_id.0 as usize)
                        .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
                    match &node.form {
                        TheoryImageTermFormV1::Slot(variable) => {
                            let declaration = program
                                .variables
                                .get(variable.0 as usize)
                                .filter(|candidate| candidate.id == *variable)
                                .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
                            if declaration.sort != node.sort {
                                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                            }
                            term = HornTermRef::Variable {
                                variable: self
                                    .scoped_clause_variable(activation, scope, *variable)?,
                                sort: declaration.sort,
                            };
                        },
                        TheoryImageTermFormV1::Apply {
                            operator,
                            arguments,
                            slots,
                            remainder,
                            pathmap_mode,
                        } => {
                            let signature =
                                runtime_operator_signature(self.image, operator, *pathmap_mode)?;
                            if signature.result != node.sort {
                                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                            }
                            let child_count = slots
                                .len()
                                .checked_add(arguments.len())
                                .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
                            match &signature.children {
                                RuntimeChildSortContract::Fixed(sorts)
                                    if sorts.len() == child_count && remainder.is_none() => {},
                                RuntimeChildSortContract::Homogeneous(_) => {},
                                RuntimeChildSortContract::RemainderOnly
                                    if child_count == 0 && remainder.is_some() => {},
                                _ => {
                                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                                },
                            }
                            let mut children = Vec::new();
                            children
                                .try_reserve_exact(child_count)
                                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                            for (index, variable) in slots.iter().enumerate() {
                                let declaration = program
                                    .variables
                                    .get(variable.0 as usize)
                                    .filter(|candidate| candidate.id == *variable)
                                    .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
                                let expected = match &signature.children {
                                    RuntimeChildSortContract::Fixed(sorts) => sorts[index],
                                    RuntimeChildSortContract::Homogeneous(sort) => *sort,
                                    RuntimeChildSortContract::RemainderOnly => {
                                        return Err(
                                            SemanticMatchUndetermined::InvalidImageEvidence,
                                        );
                                    },
                                };
                                if declaration.sort != expected {
                                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                                }
                                children.push(HornTermRef::Variable {
                                    variable: ScopedClauseVariable {
                                        activation,
                                        variable: *variable,
                                    },
                                    sort: declaration.sort,
                                });
                            }
                            for (offset, argument) in arguments.iter().enumerate() {
                                let argument_node = program
                                    .terms
                                    .get(argument.0 as usize)
                                    .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
                                let expected = match &signature.children {
                                    RuntimeChildSortContract::Fixed(sorts) => {
                                        sorts[slots.len() + offset]
                                    },
                                    RuntimeChildSortContract::Homogeneous(sort) => *sort,
                                    RuntimeChildSortContract::RemainderOnly => {
                                        return Err(
                                            SemanticMatchUndetermined::InvalidImageEvidence,
                                        );
                                    },
                                };
                                let collection_splice =
                                    matches!(operator, TheoryImageOperatorV1::Collection { .. })
                                        && matches!(
                                            argument_node.form,
                                            TheoryImageTermFormV1::Map { .. }
                                        )
                                        && argument_node.sort == node.sort;
                                if !collection_splice && argument_node.sort != expected {
                                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                                }
                                children.push(HornTermRef::Clause {
                                    activation,
                                    rule,
                                    term: *argument,
                                    scope,
                                });
                            }
                            let remainder = match remainder {
                                Some(variable) => {
                                    if !matches!(
                                        &signature.children,
                                        RuntimeChildSortContract::Homogeneous(_)
                                            | RuntimeChildSortContract::RemainderOnly
                                    ) {
                                        return Err(
                                            SemanticMatchUndetermined::InvalidImageEvidence,
                                        );
                                    }
                                    let declaration = program
                                        .variables
                                        .get(variable.0 as usize)
                                        .filter(|candidate| candidate.id == *variable)
                                        .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
                                    if declaration.sort != node.sort {
                                        return Err(
                                            SemanticMatchUndetermined::InvalidImageEvidence,
                                        );
                                    }
                                    Some(HornTermRef::Variable {
                                        variable: self
                                            .scoped_clause_variable(activation, scope, *variable)?,
                                        sort: node.sort,
                                    })
                                },
                                None => None,
                            };
                            let collection = match operator {
                                TheoryImageOperatorV1::Collection { kind, .. } => Some(*kind),
                                _ => None,
                            };
                            let view = HornTermView {
                                term,
                                sort: node.sort,
                                form: HornTermForm::Application {
                                    operator: theory_operator_to_machine(operator),
                                    arguments: children,
                                    collection,
                                    remainder,
                                    pathmap_mode: *pathmap_mode,
                                },
                            };
                            self.charge_units(child_count)?;
                            return Ok(view);
                        },
                        TheoryImageTermFormV1::Map { sources, parameters, body } => {
                            let view_work = sources
                                .len()
                                .checked_add(parameters.len())
                                .and_then(|count| count.checked_add(1))
                                .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
                            let mut source_terms = Vec::new();
                            source_terms
                                .try_reserve_exact(sources.len())
                                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                            for source in sources {
                                let source_node = program
                                    .terms
                                    .get(source.0 as usize)
                                    .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
                                source_terms.push(HornTermRef::Clause {
                                    activation,
                                    rule,
                                    term: *source,
                                    scope,
                                });
                                if !matches!(
                                    runtime_sort_kind(self.image, source_node.sort)?,
                                    TheorySortKindImageV1::Collection { .. }
                                ) {
                                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                                }
                            }
                            let mut checked_parameters = Vec::new();
                            checked_parameters
                                .try_reserve_exact(parameters.len())
                                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                            for parameter in parameters {
                                let declaration = program
                                    .variables
                                    .get(parameter.0 as usize)
                                    .filter(|candidate| candidate.id == *parameter)
                                    .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
                                if declaration.role
                                    != mettail_grammar_core::TheoryVariableRoleV1::Binder
                                {
                                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                                }
                                checked_parameters.push(*parameter);
                            }
                            let body_node = program
                                .terms
                                .get(body.0 as usize)
                                .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
                            let TheorySortKindImageV1::Collection { element, .. } =
                                runtime_sort_kind(self.image, node.sort)?
                            else {
                                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                            };
                            if body_node.sort != *element || sources.is_empty() {
                                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                            }
                            let view = HornTermView {
                                term,
                                sort: node.sort,
                                form: HornTermForm::Comprehension {
                                    sources: source_terms,
                                    parameters: checked_parameters,
                                    body: HornTermRef::Clause {
                                        activation,
                                        rule,
                                        term: *body,
                                        scope,
                                    },
                                },
                            };
                            self.charge_units(view_work)?;
                            return Ok(view);
                        },
                    }
                },
                HornTermRef::Ground { class, sort } => {
                    return self.view_ground(class, sort);
                },
                HornTermRef::Synthetic { term: term_id, sort } => {
                    let synthetic = self
                        .synthetic_terms
                        .get(term_id)
                        .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
                    if synthetic.sort != sort {
                        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                    }
                    return Ok(HornTermView {
                        term,
                        sort,
                        form: HornTermForm::Application {
                            operator: synthetic.operator.clone(),
                            arguments: clone_copy_slice(&synthetic.arguments)?,
                            collection: synthetic.collection,
                            remainder: synthetic.remainder,
                            pathmap_mode: synthetic.pathmap_mode,
                        },
                    });
                },
            }
        }
    }

    fn stored_outer_arguments(
        &mut self,
        layout: u32,
        expected_sort: TheorySortId,
        children: &[EClassId],
    ) -> Result<Option<(TheoryConstructorId, Vec<HornTermRef>)>, SemanticMatchUndetermined> {
        let row = self
            .image
            .stored_layouts
            .get(layout as usize)
            .filter(|row| row.result_sort == expected_sort && row.fields.len() == children.len())
            .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
        let StoredLayoutOrigin::Authored { constructor, .. } = row.origin else {
            return Ok(None);
        };
        let signature = self
            .image
            .constructors
            .get(constructor.0 as usize)
            .filter(|signature| signature.id == constructor && signature.codomain == expected_sort)
            .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
        self.charge_units(signature.domain.len())?;
        let mut arguments = Vec::new();
        arguments
            .try_reserve_exact(signature.domain.len())
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        arguments.resize(signature.domain.len(), None);
        for (field, child) in row.fields.iter().zip(children) {
            self.charge()?;
            let Some(ordinal) = field.argument_ordinal else {
                continue;
            };
            let index = ordinal as usize;
            let sort = *signature
                .domain
                .get(index)
                .filter(|sort| Some(**sort) == field.nominal_sort)
                .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
            let mut class = self.egraph.find(*child);
            if field.shape.optional {
                let [node] = self.egraph.nodes(class) else {
                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                };
                match StoredFieldHead::decode(&node.op, node.children.len()) {
                    Some(StoredFieldHead::Optional { present: false }) => return Ok(None),
                    Some(StoredFieldHead::Optional { present: true }) => {
                        class = self.egraph.find(node.children[0])
                    },
                    _ => return Err(SemanticMatchUndetermined::InvalidImageEvidence),
                }
            }
            if let Some(HornTermRef::Ground { class: previous, .. }) = arguments[index] {
                if self.exact_ground_key(previous)? != self.exact_ground_key(class)? {
                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                }
            } else {
                arguments[index] = Some(HornTermRef::Ground { class, sort });
            }
        }
        if arguments.iter().any(Option::is_none) {
            return Ok(None);
        }
        self.charge_units(arguments.len())?;
        let mut complete = Vec::new();
        complete
            .try_reserve_exact(arguments.len())
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        complete.extend(arguments.into_iter().flatten());
        Ok(Some((constructor, complete)))
    }

    fn has_stored_physical_identity(&self, class: EClassId) -> bool {
        let [node] = self.egraph.nodes(self.egraph.find(class)) else {
            return false;
        };
        matches!(
            StoredFieldHead::decode(&node.op, node.children.len()),
            Some(
                StoredFieldHead::Outer { .. }
                    | StoredFieldHead::Payload(_)
                    | StoredFieldHead::Free { .. }
            )
        )
    }

    fn view_ground(
        &mut self,
        class: EClassId,
        expected_sort: TheorySortId,
    ) -> Result<HornTermView, SemanticMatchUndetermined> {
        self.charge()?;
        let class = self.egraph.find(class);
        let [node] = self.egraph.nodes(class) else {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        };
        let child_count = node.children.len();
        self.charge_units(child_count)?;
        let [node] = self.egraph.nodes(class) else {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        };
        runtime_sort_kind(self.image, expected_sort)?;
        if let Some(
            head @ (StoredFieldHead::Scope { .. }
            | StoredFieldHead::Bound { .. }
            | StoredFieldHead::Free { .. }
            | StoredFieldHead::Outer { .. }
            | StoredFieldHead::Optional { .. }
            | StoredFieldHead::Payload(_)),
        ) = StoredFieldHead::decode(&node.op, node.children.len())
        {
            let mut arguments = Vec::new();
            let mut operator = node.op.clone();
            match head {
                StoredFieldHead::Scope { sort, multiple, arity } => {
                    let TheorySortKindImageV1::Function {
                        codomain,
                        multiple: declared_multiple,
                        ..
                    } = runtime_sort_kind(self.image, expected_sort)?
                    else {
                        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                    };
                    if sort != expected_sort
                        || multiple != *declared_multiple
                        || (!multiple && arity != 1)
                    {
                        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                    }
                    arguments
                        .try_reserve_exact(1)
                        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                    arguments.push(HornTermRef::Ground {
                        class: self.egraph.find(node.children[0]),
                        sort: *codomain,
                    });
                },
                StoredFieldHead::Bound { sort, .. } | StoredFieldHead::Free { sort } => {
                    if sort != expected_sort {
                        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                    }
                },
                StoredFieldHead::Outer { sort, layout } => {
                    if sort != expected_sort {
                        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                    }
                    if let Some((constructor, projected)) =
                        self.stored_outer_arguments(layout, sort, &node.children)?
                    {
                        operator = theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(
                            constructor,
                        ));
                        arguments = projected;
                    }
                },
                StoredFieldHead::Payload(tag)
                    if tag.accepts(
                        StoredPayloadRole::Value(StoredPayloadAtom::Predicate),
                        node.children.len(),
                    ) && matches!(runtime_sort_kind(self.image, expected_sort)?, TheorySortKindImageV1::Opaque { abi } if abi == "mettail:guard-value/1") =>
                    {},
                _ => return Err(SemanticMatchUndetermined::InvalidImageEvidence),
            }
            return Ok(HornTermView {
                term: HornTermRef::Ground { class, sort: expected_sort },
                sort: expected_sort,
                form: HornTermForm::Application {
                    operator,
                    arguments,
                    collection: None,
                    remainder: None,
                    pathmap_mode: None,
                },
            });
        }
        let exact = exact_theory_operator_bytes(&node.op)
            .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
        let (&tag, payload) = exact
            .split_first()
            .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
        let mut arguments = Vec::new();
        let mut collection = None;
        let mut pathmap_mode = None;
        match tag {
            0 => {
                let signature = runtime_constructor_signature(
                    self.image,
                    expected_sort,
                    payload,
                    node.children.len(),
                )?;
                arguments
                    .try_reserve_exact(node.children.len())
                    .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                for (&child, &sort) in node.children.iter().zip(&signature.domain) {
                    arguments.push(HornTermRef::Ground { class: self.egraph.find(child), sort });
                }
            },
            1 => {
                if payload.len() != 4 {
                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                }
                let function = TheorySortId(read_u32(payload));
                let TheorySortKindImageV1::Function { domain, codomain, .. } =
                    runtime_sort_kind(self.image, function)?
                else {
                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                };
                if function != expected_sort || node.children.len() != 2 {
                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                }
                arguments
                    .try_reserve_exact(2)
                    .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                arguments.push(HornTermRef::Ground {
                    class: self.egraph.find(node.children[0]),
                    sort: *domain,
                });
                arguments.push(HornTermRef::Ground {
                    class: self.egraph.find(node.children[1]),
                    sort: *codomain,
                });
            },
            2 => {
                if payload.len() != 8 {
                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                }
                let result = TheorySortId(read_u32(&payload[..4]));
                let function = TheorySortId(read_u32(&payload[4..]));
                let TheorySortKindImageV1::Function { domain, codomain, .. } =
                    runtime_sort_kind(self.image, function)?
                else {
                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                };
                if result != expected_sort || *codomain != result || node.children.len() != 2 {
                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                }
                arguments
                    .try_reserve_exact(2)
                    .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                arguments.push(HornTermRef::Ground {
                    class: self.egraph.find(node.children[0]),
                    sort: function,
                });
                arguments.push(HornTermRef::Ground {
                    class: self.egraph.find(node.children[1]),
                    sort: *domain,
                });
            },
            3 => {
                if payload.len() != 9 {
                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                }
                let sort = TheorySortId(read_u32(&payload[..4]));
                let element = TheorySortId(read_u32(&payload[4..8]));
                let kind = decode_runtime_collection_kind(payload[8])?;
                let TheorySortKindImageV1::Collection {
                    kind: declared_kind,
                    key: declared_key,
                    element: declared_element,
                } = runtime_sort_kind(self.image, sort)?
                else {
                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                };
                if sort != expected_sort || kind != *declared_kind || element != *declared_element {
                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                }
                collection = Some(kind);
                let mut children = Vec::new();
                children
                    .try_reserve_exact(node.children.len())
                    .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                children.extend(node.children.iter().map(|child| self.egraph.find(*child)));
                match kind {
                    CollectionKind::List => {
                        if declared_key.is_some() {
                            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                        }
                        arguments
                            .try_reserve_exact(children.len())
                            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                        arguments.extend(
                            children
                                .into_iter()
                                .map(|class| HornTermRef::Ground { class, sort: element }),
                        );
                    },
                    CollectionKind::Bag | CollectionKind::Set => {
                        if declared_key.is_some() {
                            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                        }
                        let mut keys = Vec::new();
                        keys.try_reserve_exact(children.len())
                            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                        arguments
                            .try_reserve_exact(children.len())
                            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                        for class in children {
                            keys.push(self.exact_ground_key(class)?);
                            arguments.push(HornTermRef::Ground { class, sort: element });
                        }
                        let canonical = if kind == CollectionKind::Bag {
                            keys_are_nondecreasing(&keys)
                        } else {
                            keys_are_strictly_increasing(&keys)
                        };
                        if !canonical {
                            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                        }
                    },
                    CollectionKind::Map => {
                        let sorts =
                            runtime_keyed_collection_sorts(self.image, sort, kind, element)?;
                        let mut keys = Vec::new();
                        keys.try_reserve_exact(children.len())
                            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                        arguments
                            .try_reserve_exact(children.len())
                            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                        for class in children {
                            keys.push(self.keyed_entry_key(
                                class,
                                sorts.pair,
                                sorts.key,
                                sorts.value,
                            )?);
                            arguments.push(HornTermRef::Ground { class, sort: element });
                        }
                        if !keys_are_strictly_increasing(&keys) {
                            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                        }
                    },
                    CollectionKind::PathMap => {
                        let sorts =
                            runtime_keyed_collection_sorts(self.image, sort, kind, element)?;
                        let Some((&marker, entries)) = children.split_first() else {
                            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                        };
                        let mode = self.pathmap_mode(marker, sort)?;
                        pathmap_mode = Some(mode);
                        let mut keys = Vec::new();
                        keys.try_reserve_exact(entries.len())
                            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                        arguments
                            .try_reserve_exact(entries.len())
                            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                        match mode {
                            PathMapModeV1::NeutralEmpty => {
                                if !entries.is_empty() {
                                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                                }
                            },
                            PathMapModeV1::Set => {
                                for &class in entries {
                                    keys.push(self.exact_ground_key(class)?);
                                    arguments.push(HornTermRef::Ground { class, sort: sorts.key });
                                }
                            },
                            PathMapModeV1::Map => {
                                for &class in entries {
                                    keys.push(self.keyed_entry_key(
                                        class,
                                        sorts.pair,
                                        sorts.key,
                                        sorts.value,
                                    )?);
                                    arguments.push(HornTermRef::Ground { class, sort: element });
                                }
                            },
                        }
                        if !keys_are_strictly_increasing(&keys) {
                            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                        }
                    },
                }
            },
            4 => {
                if payload.len() != 4 {
                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                }
                let product = TheorySortId(read_u32(payload));
                let TheorySortKindImageV1::Product { factors } =
                    runtime_sort_kind(self.image, product)?
                else {
                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                };
                if product != expected_sort || factors.len() != node.children.len() {
                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                }
                arguments
                    .try_reserve_exact(factors.len())
                    .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                for (&child, &sort) in node.children.iter().zip(factors) {
                    arguments.push(HornTermRef::Ground { class: self.egraph.find(child), sort });
                }
            },
            5 => {
                if !node.children.is_empty()
                    || payload.len() < 5
                    || TheorySortId(read_u32(&payload[..4])) != expected_sort
                {
                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                }
                let TheorySortKindImageV1::Syntax { literal: Some(carrier) } =
                    runtime_sort_kind(self.image, expected_sort)?
                else {
                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                };
                if !literal_payload_matches_carrier(&payload[4..], carrier) {
                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                }
            },
            _ => return Err(SemanticMatchUndetermined::InvalidImageEvidence),
        }
        Ok(HornTermView {
            term: HornTermRef::Ground { class, sort: expected_sort },
            sort: expected_sort,
            form: HornTermForm::Application {
                operator: node.op.clone(),
                arguments,
                collection,
                remainder: None,
                pathmap_mode,
            },
        })
    }

    fn ground_arguments(
        &mut self,
        goal: &HornGoal,
        substitution: &[(ScopedClauseVariable, HornTermRef)],
    ) -> Result<Option<Vec<EClassId>>, SemanticMatchUndetermined> {
        let mut arguments = Vec::new();
        arguments
            .try_reserve_exact(goal.terms.len())
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        for term in &goal.terms {
            let view = self.view(*term, substitution)?;
            let HornTermRef::Ground { class, .. } = view.term else {
                return Ok(None);
            };
            arguments.push(class);
        }
        Ok(Some(arguments))
    }

    fn validate_stored_bound(
        &mut self,
        frames: &[StoredScopeFrame],
        current_frame: Option<usize>,
        depth: u32,
        slot: u32,
        expected_sort: Option<TheorySortId>,
    ) -> Result<(), SemanticMatchUndetermined> {
        let mut selected = current_frame;
        for level in 0..=depth {
            self.charge()?;
            let frame = selected
                .and_then(|index| frames.get(index))
                .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
            if level == depth {
                if expected_sort.is_some_and(|sort| sort != frame.domain) || slot >= frame.arity {
                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                }
            } else {
                selected = frame.parent;
            }
        }
        Ok(())
    }

    fn stored_unsigned(&mut self, class: EClassId) -> Result<u32, SemanticMatchUndetermined> {
        self.charge()?;
        let [node] = self.egraph.nodes(self.egraph.find(class)) else {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        };
        if !node.children.is_empty() {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        }
        match stored_scalar_view(&node.op, &mut self.work, self.work_limit, &mut self.is_cancelled)?
        {
            Some(RuntimeLiteralRef::Integer(value)) => {
                u32::try_from(value).map_err(|_| SemanticMatchUndetermined::InvalidImageEvidence)
            },
            _ => Err(SemanticMatchUndetermined::InvalidImageEvidence),
        }
    }

    fn validate_ground_term(
        &mut self,
        root: EClassId,
        sort: TheorySortId,
    ) -> Result<(), SemanticMatchUndetermined> {
        self.validate_ground_term_observation(root, sort)
            .map(|_| ())
    }

    fn validate_ground_term_observation(
        &mut self,
        root: EClassId,
        sort: TheorySortId,
    ) -> Result<bool, SemanticMatchUndetermined> {
        let mut pending = Vec::new();
        pending
            .try_reserve_exact(1)
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        pending.push((self.egraph.find(root), StoredFieldObligation::Nominal(sort), None));
        let mut frames: Vec<StoredScopeFrame> = Vec::new();
        let mut visited = BTreeSet::new();
        let mut requires_semantic_matching = false;
        while let Some((class, obligation, current_frame)) = pending.pop() {
            self.charge()?;
            if !visited.insert((class, obligation, current_frame)) {
                continue;
            }
            let graph = self.egraph;
            let [node] = graph.nodes(class) else {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            };
            match obligation {
                StoredFieldObligation::Field { layout, slot, value } => {
                    let field = self
                        .image
                        .stored_layouts
                        .get(layout as usize)
                        .and_then(|row| row.fields.get(slot as usize))
                        .filter(|field| field.slot == slot)
                        .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
                    if field.shape.optional && !value {
                        match StoredFieldHead::decode(&node.op, node.children.len()) {
                            Some(StoredFieldHead::Optional { present: false }) => {},
                            Some(StoredFieldHead::Optional { present: true }) => {
                                pending
                                    .try_reserve(1)
                                    .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                                pending.push((
                                    graph.find(node.children[0]),
                                    StoredFieldObligation::Field { layout, slot, value: true },
                                    current_frame,
                                ));
                            },
                            _ => return Err(SemanticMatchUndetermined::InvalidImageEvidence),
                        }
                    } else {
                        let next = stored_field_value_obligation(self.image, layout, slot)?;
                        pending
                            .try_reserve(1)
                            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                        pending.push((class, next, current_frame));
                    }
                    continue;
                },
                StoredFieldObligation::Scope(sort) => {
                    if !matches!(StoredFieldHead::decode(&node.op, node.children.len()), Some(StoredFieldHead::Scope { sort: actual, .. }) if actual == sort)
                    {
                        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                    }
                    pending
                        .try_reserve(1)
                        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                    pending.push((class, StoredFieldObligation::Nominal(sort), current_frame));
                    continue;
                },
                StoredFieldObligation::Collection(sort, kind) => {
                    let exact = exact_theory_operator_bytes(&node.op)
                        .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
                    if exact.len() != 10
                        || exact[0] != 3
                        || TheorySortId(read_u32(&exact[1..5])) != sort
                        || decode_runtime_collection_kind(exact[9])? != kind
                    {
                        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                    }
                    pending
                        .try_reserve(1)
                        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                    pending.push((class, StoredFieldObligation::Nominal(sort), current_frame));
                    continue;
                },
                StoredFieldObligation::Payload(role) => {
                    self.charge_units(node.children.len())?;
                    match StoredFieldHead::decode(&node.op, node.children.len()) {
                        None if node.children.is_empty() => {
                            let value = stored_scalar_view(
                                &node.op,
                                &mut self.work,
                                self.work_limit,
                                &mut self.is_cancelled,
                            )?
                            .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
                            if !stored_scalar_matches(role, value) {
                                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                            }
                        },
                        Some(StoredFieldHead::Payload(tag))
                            if tag.accepts(role, node.children.len()) =>
                        {
                            if tag == StoredPayloadTag::SelectorBound {
                                let depth = self.stored_unsigned(node.children[0])?;
                                let slot = self.stored_unsigned(node.children[1])?;
                                self.validate_stored_bound(
                                    &frames,
                                    current_frame,
                                    depth,
                                    slot,
                                    None,
                                )?;
                            }
                            pending
                                .try_reserve(node.children.len())
                                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                            for (index, child) in node.children.iter().enumerate().rev() {
                                let child_role = tag
                                    .child_role(role, index)
                                    .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
                                pending.push((
                                    graph.find(*child),
                                    StoredFieldObligation::Payload(child_role),
                                    current_frame,
                                ));
                            }
                        },
                        _ => return Err(SemanticMatchUndetermined::InvalidImageEvidence),
                    }
                    continue;
                },
                StoredFieldObligation::Nominal(sort) => {
                    match StoredFieldHead::decode(&node.op, node.children.len()) {
                        Some(StoredFieldHead::Free { sort: actual }) => {
                            runtime_sort_kind(self.image, sort)?;
                            if actual != sort {
                                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                            }
                            requires_semantic_matching = true;
                            self.charge_units(node.children.len())?;
                            pending
                                .try_reserve(2)
                                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                            for (child, role) in node
                                .children
                                .iter()
                                .zip([
                                    StoredPayloadRole::Value(StoredPayloadAtom::U64),
                                    StoredPayloadRole::Optional(StoredPayloadAtom::Text),
                                ])
                                .rev()
                            {
                                pending.push((
                                    graph.find(*child),
                                    StoredFieldObligation::Payload(role),
                                    current_frame,
                                ));
                            }
                            continue;
                        },
                        Some(StoredFieldHead::Outer { sort: actual, layout }) => {
                            let row = self
                                .image
                                .stored_layouts
                                .get(layout as usize)
                                .filter(|row| {
                                    actual == sort
                                        && row.result_sort == sort
                                        && row.fields.len() == node.children.len()
                                })
                                .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
                            self.charge_units(node.children.len())?;
                            self.stored_outer_arguments(layout, sort, &node.children)?;
                            requires_semantic_matching = true;
                            pending
                                .try_reserve(node.children.len())
                                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                            for (field, child) in row.fields.iter().zip(&node.children).rev() {
                                pending.push((
                                    graph.find(*child),
                                    StoredFieldObligation::Field {
                                        layout,
                                        slot: field.slot,
                                        value: false,
                                    },
                                    current_frame,
                                ));
                            }
                            continue;
                        },
                        Some(StoredFieldHead::Payload(tag))
                            if tag.accepts(
                                StoredPayloadRole::Value(StoredPayloadAtom::Predicate),
                                node.children.len(),
                            ) && matches!(runtime_sort_kind(self.image, sort)?, TheorySortKindImageV1::Opaque { abi } if abi == "mettail:guard-value/1") =>
                        {
                            pending
                                .try_reserve(1)
                                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                            pending.push((
                                class,
                                StoredFieldObligation::Payload(StoredPayloadRole::Value(
                                    StoredPayloadAtom::Predicate,
                                )),
                                current_frame,
                            ));
                            continue;
                        },
                        _ => {},
                    }
                    let view = self.view(HornTermRef::Ground { class, sort }, &[])?;
                    match view.form {
                        HornTermForm::Application { operator, arguments, .. } => {
                            let next_frame =
                                match StoredFieldHead::decode(&operator, arguments.len()) {
                                    Some(StoredFieldHead::Scope { arity, .. }) => {
                                        let TheorySortKindImageV1::Function { domain, .. } =
                                            runtime_sort_kind(self.image, view.sort)?
                                        else {
                                            return Err(
                                                SemanticMatchUndetermined::InvalidImageEvidence,
                                            );
                                        };
                                        frames.try_reserve(1).map_err(|_| {
                                            SemanticMatchUndetermined::AllocationFailed
                                        })?;
                                        let index = frames.len();
                                        frames.push(StoredScopeFrame {
                                            parent: current_frame,
                                            domain: *domain,
                                            arity,
                                        });
                                        Some(index)
                                    },
                                    Some(StoredFieldHead::Bound { sort, depth, slot }) => {
                                        self.validate_stored_bound(
                                            &frames,
                                            current_frame,
                                            depth,
                                            slot,
                                            Some(sort),
                                        )?;
                                        current_frame
                                    },
                                    _ => current_frame,
                                };
                            pending
                                .try_reserve(arguments.len())
                                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                            for term in arguments.into_iter().rev() {
                                let HornTermRef::Ground { class, sort } = term else {
                                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                                };
                                pending.push((
                                    class,
                                    StoredFieldObligation::Nominal(sort),
                                    next_frame,
                                ));
                            }
                        },
                        _ => return Err(SemanticMatchUndetermined::InvalidImageEvidence),
                    }
                },
            }
        }
        Ok(requires_semantic_matching)
    }

    fn occurs(
        &mut self,
        needle: ScopedClauseVariable,
        term: HornTermRef,
        substitution: &[(ScopedClauseVariable, HornTermRef)],
    ) -> Result<bool, SemanticMatchUndetermined> {
        let mut pending = Vec::new();
        pending
            .try_reserve_exact(1)
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        pending.push(term);
        let mut visited = BTreeSet::new();
        while let Some(term) = pending.pop() {
            self.charge()?;
            if !visited.insert(term) {
                continue;
            }
            match self.view(term, substitution)? {
                HornTermView {
                    form: HornTermForm::Variable(variable), ..
                } if variable == needle => return Ok(true),
                HornTermView { form: HornTermForm::Variable(_), .. } => {},
                HornTermView {
                    form: HornTermForm::Application { arguments, .. },
                    ..
                } => {
                    pending
                        .try_reserve(arguments.len())
                        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                    pending.extend(arguments.into_iter().rev());
                },
                HornTermView {
                    form: HornTermForm::Comprehension { mut sources, body, .. },
                    ..
                } => {
                    sources.push(body);
                    pending
                        .try_reserve(sources.len())
                        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                    pending.extend(sources.into_iter().rev());
                },
            }
        }
        Ok(false)
    }

    fn push_unification_branch(
        frontier: &mut VecDeque<HornUnificationBranch>,
        branch: HornUnificationBranch,
        frontier_limit: usize,
    ) -> Result<(), SemanticMatchUndetermined> {
        if frontier.len() == frontier_limit {
            return Err(SemanticMatchUndetermined::FrontierLimitExceeded);
        }
        frontier
            .try_reserve(1)
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        frontier.push_back(branch);
        Ok(())
    }

    fn extend_unification_equations(
        pending: &mut Vec<HornConstraint>,
        equations: &[(HornTermRef, HornTermRef)],
    ) -> Result<(), SemanticMatchUndetermined> {
        pending
            .try_reserve(equations.len())
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        pending.extend(
            equations
                .iter()
                .rev()
                .map(|&(left, right)| HornConstraint::Equation(left, right)),
        );
        Ok(())
    }

    fn clone_unification_branch(
        branch: &HornUnificationBranch,
    ) -> Result<HornUnificationBranch, SemanticMatchUndetermined> {
        Ok(HornUnificationBranch {
            pending: clone_copy_slice(&branch.pending)?,
            substitution: clone_copy_slice(&branch.substitution)?,
        })
    }

    fn store_collection_state(
        &mut self,
        state: HornCollectionPatternState,
    ) -> Result<usize, SemanticMatchUndetermined> {
        self.collection_states
            .try_reserve(1)
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        let index = self.collection_states.len();
        self.collection_states.push(state);
        Ok(index)
    }

    fn store_comprehension_state(
        &mut self,
        state: HornComprehensionRowState,
    ) -> Result<usize, SemanticMatchUndetermined> {
        self.comprehension_states
            .try_reserve(1)
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        let index = self.comprehension_states.len();
        self.comprehension_states.push(state);
        Ok(index)
    }

    fn store_derived_collection(
        &mut self,
        state: HornDerivedCollection,
    ) -> Result<usize, SemanticMatchUndetermined> {
        self.derived_collections
            .try_reserve(1)
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        let index = self.derived_collections.len();
        self.derived_collections.push(state);
        Ok(index)
    }

    fn collection_state_copy(
        &self,
        index: usize,
    ) -> Result<HornCollectionPatternState, SemanticMatchUndetermined> {
        let state = self
            .collection_states
            .get(index)
            .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
        Ok(HornCollectionPatternState {
            sort: state.sort,
            operator: state.operator.clone(),
            collection: state.collection,
            patterns: clone_copy_slice(&state.patterns)?,
            target_arguments: clone_copy_slice(&state.target_arguments)?,
            remainder: state.remainder,
            pattern_pathmap_mode: state.pattern_pathmap_mode,
            target_pathmap_mode: state.target_pathmap_mode,
        })
    }

    fn resolved_collection_mode(
        state: &HornCollectionPatternState,
    ) -> Result<Option<PathMapModeV1>, SemanticMatchUndetermined> {
        match state.collection {
            CollectionKind::PathMap => {
                match (state.pattern_pathmap_mode, state.target_pathmap_mode) {
                    (Some(left), Some(right)) if left != right => Ok(None),
                    (Some(mode), _) | (_, Some(mode)) => Ok(Some(mode)),
                    (None, None) => Err(SemanticMatchUndetermined::InvalidImageEvidence),
                }
            },
            _ if state.pattern_pathmap_mode.is_some() || state.target_pathmap_mode.is_some() => {
                Err(SemanticMatchUndetermined::InvalidImageEvidence)
            },
            _ => Ok(None),
        }
    }

    fn remove_copy_at<T: Copy>(
        values: &[T],
        index: usize,
    ) -> Result<Vec<T>, SemanticMatchUndetermined> {
        if index >= values.len() {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        }
        let mut output = Vec::new();
        output
            .try_reserve_exact(values.len() - 1)
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        output.extend(values[..index].iter().copied());
        output.extend(values[index + 1..].iter().copied());
        Ok(output)
    }

    fn push_collection_continuation(
        &mut self,
        branch: &mut HornUnificationBranch,
        state: HornCollectionPatternState,
    ) -> Result<(), SemanticMatchUndetermined> {
        let index = self.store_collection_state(state)?;
        branch
            .pending
            .try_reserve(1)
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        branch.pending.push(HornConstraint::Collection(index));
        Ok(())
    }

    fn arguments_contain_comprehension(
        &mut self,
        arguments: &[HornTermRef],
        substitution: &HornSubstitution,
    ) -> Result<bool, SemanticMatchUndetermined> {
        for argument in arguments {
            if matches!(
                self.view(*argument, substitution)?.form,
                HornTermForm::Comprehension { .. }
            ) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn expand_collection_constraint(
        &mut self,
        mut branch: HornUnificationBranch,
        state_index: usize,
        frontier: &mut VecDeque<HornUnificationBranch>,
        frontier_limit: usize,
    ) -> Result<(), SemanticMatchUndetermined> {
        let mut state = self.collection_state_copy(state_index)?;
        let resolved_mode = Self::resolved_collection_mode(&state)?;
        if state.collection == CollectionKind::PathMap
            && state.pattern_pathmap_mode.is_some()
            && state.target_pathmap_mode.is_some()
            && resolved_mode.is_none()
        {
            return Ok(());
        }
        if state.patterns.is_empty() {
            if let Some(remainder) = state.remainder {
                let fragment = self.collection_fragment(
                    state.sort,
                    &state.operator,
                    state.collection,
                    state.target_arguments,
                    None,
                    resolved_mode,
                )?;
                branch
                    .pending
                    .try_reserve(1)
                    .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                branch
                    .pending
                    .push(HornConstraint::Equation(remainder, fragment));
                Self::push_unification_branch(frontier, branch, frontier_limit)?;
            } else if state.target_arguments.is_empty() {
                Self::push_unification_branch(frontier, branch, frontier_limit)?;
            }
            return Ok(());
        }

        let pattern = state.patterns[0];
        if matches!(
            self.view(pattern, &branch.substitution)?.form,
            HornTermForm::Comprehension { .. }
        ) {
            if state.collection == CollectionKind::PathMap
                && state.target_pathmap_mode != Some(PathMapModeV1::Map)
            {
                return Ok(());
            }
            state.patterns.remove(0);
            let comprehension =
                self.prepare_comprehension_state(pattern, state, &branch.substitution)?;
            let index = self.store_comprehension_state(comprehension)?;
            branch
                .pending
                .try_reserve(1)
                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
            branch.pending.push(HornConstraint::ComprehensionRow(index));
            Self::push_unification_branch(frontier, branch, frontier_limit)?;
            return Ok(());
        }

        if state.target_arguments.is_empty() {
            return Ok(());
        }
        let candidate_indices: std::ops::Range<usize> = match state.collection {
            CollectionKind::List => 0..1,
            _ => 0..state.target_arguments.len(),
        };
        for candidate_index in candidate_indices {
            self.charge()?;
            let mut candidate = Self::clone_unification_branch(&branch)?;
            let target = state.target_arguments[candidate_index];
            let continuation = HornCollectionPatternState {
                sort: state.sort,
                operator: state.operator.clone(),
                collection: state.collection,
                patterns: clone_copy_slice(&state.patterns[1..])?,
                target_arguments: Self::remove_copy_at(&state.target_arguments, candidate_index)?,
                remainder: state.remainder,
                pattern_pathmap_mode: state.pattern_pathmap_mode,
                target_pathmap_mode: state.target_pathmap_mode,
            };
            self.push_collection_continuation(&mut candidate, continuation)?;
            candidate
                .pending
                .try_reserve(1)
                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
            candidate
                .pending
                .push(HornConstraint::Equation(pattern, target));
            Self::push_unification_branch(frontier, candidate, frontier_limit)?;
        }
        Ok(())
    }

    fn resolved_collection_terms(
        &mut self,
        root: HornTermRef,
        substitution: &HornSubstitution,
    ) -> Result<ResolvedCollectionTerms, SemanticMatchUndetermined> {
        let mut pending = Vec::new();
        pending
            .try_reserve_exact(1)
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        pending.push(root);
        let mut visited = BTreeSet::new();
        let mut expected = None;
        let mut arguments = Vec::new();
        while let Some(term) = pending.pop() {
            self.charge()?;
            let view = self.view(term, substitution)?;
            if !visited.insert(view.term) {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            }
            let HornTermForm::Application {
                operator,
                arguments: segment,
                collection: Some(collection),
                remainder,
                pathmap_mode,
            } = view.form
            else {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            };
            match &expected {
                None => expected = Some((view.sort, operator.clone(), collection, pathmap_mode)),
                Some((sort, expected_operator, expected_collection, expected_mode))
                    if *sort == view.sort
                        && *expected_operator == operator
                        && *expected_collection == collection
                        && (*expected_mode == pathmap_mode
                            || expected_mode.is_none()
                            || pathmap_mode.is_none()) => {},
                Some(_) => return Err(SemanticMatchUndetermined::InvalidImageEvidence),
            }
            arguments
                .try_reserve(segment.len())
                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
            arguments.extend(segment);
            if let Some(remainder) = remainder {
                pending
                    .try_reserve(1)
                    .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                pending.push(remainder);
            }
        }
        let (sort, operator, collection, mode) =
            expected.ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
        Ok((sort, operator, collection, mode, arguments))
    }

    fn prepare_comprehension_state(
        &mut self,
        comprehension: HornTermRef,
        collection: HornCollectionPatternState,
        substitution: &HornSubstitution,
    ) -> Result<HornComprehensionRowState, SemanticMatchUndetermined> {
        let HornTermView {
            form: HornTermForm::Comprehension { sources, parameters, body },
            ..
        } = self.view(comprehension, substitution)?
        else {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        };
        let (activation, rule, parent_scope) = match body {
            HornTermRef::Clause { activation, rule, scope, .. } => (activation, rule, scope),
            _ => return Err(SemanticMatchUndetermined::InvalidImageEvidence),
        };
        let parameter_sorts = {
            let program = self.clause_program(rule)?;
            let mut sorts = Vec::new();
            sorts
                .try_reserve_exact(parameters.len())
                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
            for parameter in &parameters {
                let declaration = program
                    .variables
                    .get(parameter.0 as usize)
                    .filter(|candidate| candidate.id == *parameter)
                    .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
                if declaration.role != mettail_grammar_core::TheoryVariableRoleV1::Binder {
                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                }
                sorts.push(declaration.sort);
            }
            sorts
        };
        if sources.is_empty() || parameters.is_empty() {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        }

        let mut resolved_sources = Vec::new();
        resolved_sources
            .try_reserve_exact(sources.len())
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        let mut derived_sources = Vec::new();
        for (index, source) in sources.iter().copied().enumerate() {
            let source_view = self.view(source, substitution)?;
            match source_view.form {
                HornTermForm::Variable(variable) if index > 0 && sources.len() > 1 => {
                    derived_sources.push((index, variable, source_view.sort));
                    resolved_sources.push(None);
                },
                HornTermForm::Variable(_) => {
                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                },
                HornTermForm::Application { .. } => {
                    let (sort, _, kind, _, rows) =
                        self.resolved_collection_terms(source, substitution)?;
                    if sort != source_view.sort
                        || (sources.len() > 1 && kind != CollectionKind::List)
                    {
                        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                    }
                    let TheorySortKindImageV1::Collection { element, .. } =
                        runtime_sort_kind(self.image, sort)?
                    else {
                        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                    };
                    resolved_sources.push(Some((*element, rows)));
                },
                HornTermForm::Comprehension { .. } => {
                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                },
            }
        }
        let row_count = resolved_sources
            .first()
            .and_then(Option::as_ref)
            .map(|(_, rows)| rows.len())
            .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
        if resolved_sources
            .iter()
            .flatten()
            .any(|(_, rows)| rows.len() != row_count)
        {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        }

        let mut row_bodies = Vec::new();
        let mut row_scoped_parameters = Vec::new();
        let mut row_seeds = Vec::new();
        row_bodies
            .try_reserve_exact(row_count)
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        row_scoped_parameters
            .try_reserve_exact(row_count)
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        row_seeds
            .try_reserve_exact(row_count)
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        for row in 0..row_count {
            let (scope, scoped_parameters) = self.push_lexical_scope(parent_scope, &parameters)?;
            row_bodies.push(Self::with_lexical_scope(body, scope)?);
            let mut seeds = Vec::new();
            seeds
                .try_reserve_exact(parameters.len())
                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
            if sources.len() == 1 {
                let Some((element_sort, rows)) = &resolved_sources[0] else {
                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                };
                match runtime_sort_kind(self.image, *element_sort)? {
                    TheorySortKindImageV1::Product { factors } => {
                        if factors.as_slice() != parameter_sorts.as_slice() {
                            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                        }
                        let row_view = self.view(rows[row], substitution)?;
                        let HornTermForm::Application {
                            operator,
                            arguments,
                            collection: None,
                            remainder: None,
                            pathmap_mode: None,
                        } = row_view.form
                        else {
                            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                        };
                        if operator
                            != theory_operator_to_machine(&TheoryImageOperatorV1::Product {
                                sort: *element_sort,
                            })
                            || arguments.len() != scoped_parameters.len()
                        {
                            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                        }
                        for ((variable, sort), value) in scoped_parameters
                            .iter()
                            .copied()
                            .zip(parameter_sorts.iter().copied())
                            .zip(arguments)
                        {
                            seeds.push((HornTermRef::Variable { variable, sort }, value));
                        }
                    },
                    _ => {
                        if scoped_parameters.len() != 1
                            || parameter_sorts.first() != Some(element_sort)
                        {
                            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                        }
                        seeds.push((
                            HornTermRef::Variable {
                                variable: scoped_parameters[0],
                                sort: parameter_sorts[0],
                            },
                            rows[row],
                        ));
                    },
                }
            } else {
                if sources.len() != parameters.len() {
                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                }
                for (index, source) in resolved_sources.iter().enumerate() {
                    if let Some((element_sort, rows)) = source {
                        if parameter_sorts[index] != *element_sort {
                            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                        }
                        seeds.push((
                            HornTermRef::Variable {
                                variable: scoped_parameters[index],
                                sort: parameter_sorts[index],
                            },
                            rows[row],
                        ));
                    }
                }
            }
            row_scoped_parameters.push(scoped_parameters);
            row_seeds.push(seeds);
        }

        let mut derived = Vec::new();
        derived
            .try_reserve_exact(derived_sources.len())
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        for (parameter_index, variable, sort) in derived_sources {
            let TheorySortKindImageV1::Collection { kind: CollectionKind::List, element, .. } =
                runtime_sort_kind(self.image, sort)?
            else {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            };
            if *element != parameter_sorts[parameter_index] {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            }
            let mut elements = Vec::new();
            elements
                .try_reserve_exact(row_count)
                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
            for row in &row_scoped_parameters {
                elements.push(HornTermRef::Variable {
                    variable: row[parameter_index],
                    sort: *element,
                });
            }
            derived.push(HornDerivedCollection { variable, sort, elements });
        }
        let _ = activation;
        Ok(HornComprehensionRowState {
            collection,
            row_bodies,
            row_seeds,
            derived,
            next_row: 0,
        })
    }

    fn comprehension_state_copy(
        &self,
        index: usize,
    ) -> Result<HornComprehensionRowState, SemanticMatchUndetermined> {
        let state = self
            .comprehension_states
            .get(index)
            .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
        let mut row_seeds = Vec::new();
        row_seeds
            .try_reserve_exact(state.row_seeds.len())
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        for seeds in &state.row_seeds {
            row_seeds.push(clone_copy_slice(seeds)?);
        }
        let mut derived = Vec::new();
        derived
            .try_reserve_exact(state.derived.len())
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        for item in &state.derived {
            derived.push(HornDerivedCollection {
                variable: item.variable,
                sort: item.sort,
                elements: clone_copy_slice(&item.elements)?,
            });
        }
        Ok(HornComprehensionRowState {
            collection: HornCollectionPatternState {
                sort: state.collection.sort,
                operator: state.collection.operator.clone(),
                collection: state.collection.collection,
                patterns: clone_copy_slice(&state.collection.patterns)?,
                target_arguments: clone_copy_slice(&state.collection.target_arguments)?,
                remainder: state.collection.remainder,
                pattern_pathmap_mode: state.collection.pattern_pathmap_mode,
                target_pathmap_mode: state.collection.target_pathmap_mode,
            },
            row_bodies: clone_copy_slice(&state.row_bodies)?,
            row_seeds,
            derived,
            next_row: state.next_row,
        })
    }

    fn expand_comprehension_row_constraint(
        &mut self,
        mut branch: HornUnificationBranch,
        state_index: usize,
        frontier: &mut VecDeque<HornUnificationBranch>,
        frontier_limit: usize,
    ) -> Result<(), SemanticMatchUndetermined> {
        let state = self.comprehension_state_copy(state_index)?;
        if state.next_row == state.row_bodies.len() {
            self.push_collection_continuation(&mut branch, state.collection)?;
            for derived in state.derived.into_iter().rev() {
                let index = self.store_derived_collection(derived)?;
                branch
                    .pending
                    .try_reserve(1)
                    .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                branch.pending.push(HornConstraint::FinalizeDerived(index));
            }
            Self::push_unification_branch(frontier, branch, frontier_limit)?;
            return Ok(());
        }
        if state.collection.target_arguments.is_empty() {
            return Ok(());
        }
        let candidates = match state.collection.collection {
            CollectionKind::List => 0..1,
            _ => 0..state.collection.target_arguments.len(),
        };
        for candidate_index in candidates {
            self.charge()?;
            let mut candidate = Self::clone_unification_branch(&branch)?;
            let target = state.collection.target_arguments[candidate_index];
            let mut continuation = self.comprehension_state_copy(state_index)?;
            continuation.next_row += 1;
            continuation.collection.target_arguments =
                Self::remove_copy_at(&continuation.collection.target_arguments, candidate_index)?;
            let continuation = self.store_comprehension_state(continuation)?;
            candidate
                .pending
                .try_reserve(1)
                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
            candidate
                .pending
                .push(HornConstraint::ComprehensionRow(continuation));
            let mut equations = clone_copy_slice(&state.row_seeds[state.next_row])?;
            equations
                .try_reserve(1)
                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
            equations.push((state.row_bodies[state.next_row], target));
            Self::extend_unification_equations(&mut candidate.pending, &equations)?;
            Self::push_unification_branch(frontier, candidate, frontier_limit)?;
        }
        Ok(())
    }

    fn expand_finalize_derived_constraint(
        &mut self,
        mut branch: HornUnificationBranch,
        state_index: usize,
        frontier: &mut VecDeque<HornUnificationBranch>,
        frontier_limit: usize,
    ) -> Result<(), SemanticMatchUndetermined> {
        let state = self
            .derived_collections
            .get(state_index)
            .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
        let variable = state.variable;
        let sort = state.sort;
        let elements = clone_copy_slice(&state.elements)?;
        let TheorySortKindImageV1::Collection { kind: CollectionKind::List, element, .. } =
            runtime_sort_kind(self.image, sort)?
        else {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        };
        let element = *element;
        for item in &elements {
            let view = self.view(*item, &branch.substitution)?;
            if view.sort != element
                || matches!(
                    view.form,
                    HornTermForm::Variable(_) | HornTermForm::Comprehension { .. }
                )
            {
                return Ok(());
            }
        }
        let synthetic = self.synthetic_collection(
            sort,
            theory_operator_to_machine(&TheoryImageOperatorV1::Collection {
                sort,
                element,
                kind: CollectionKind::List,
            }),
            CollectionKind::List,
            elements,
            None,
            None,
        )?;
        branch
            .pending
            .try_reserve(1)
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        branch
            .pending
            .push(HornConstraint::Equation(HornTermRef::Variable { variable, sort }, synthetic));
        Self::push_unification_branch(frontier, branch, frontier_limit)
    }

    fn collection_fragment(
        &mut self,
        sort: TheorySortId,
        operator: &FramedSemanticOperator,
        collection: CollectionKind,
        arguments: Vec<HornTermRef>,
        remainder: Option<HornTermRef>,
        pathmap_mode: Option<PathMapModeV1>,
    ) -> Result<HornTermRef, SemanticMatchUndetermined> {
        if collection != CollectionKind::PathMap && pathmap_mode.is_some() {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        }
        if collection == CollectionKind::PathMap
            && pathmap_mode.is_none()
            && (!arguments.is_empty() || remainder.is_none())
        {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        }
        if arguments.is_empty() && (collection != CollectionKind::PathMap || pathmap_mode.is_none())
        {
            if let Some(remainder) = remainder {
                return Ok(remainder);
            }
        }
        self.charge()?;
        self.synthetic_collection(
            sort,
            operator.clone(),
            collection,
            arguments,
            remainder,
            pathmap_mode,
        )
    }

    fn expand_ordered_collection(
        &mut self,
        mut branch: HornUnificationBranch,
        equation: HornCollectionEquation,
    ) -> Result<Option<HornUnificationBranch>, SemanticMatchUndetermined> {
        let HornCollectionEquation {
            sort,
            operator,
            left_arguments,
            left_remainder,
            right_arguments,
            right_remainder,
            ..
        } = equation;
        let common = left_arguments.len().min(right_arguments.len());
        let mut equations = Vec::new();
        equations
            .try_reserve_exact(common.saturating_add(1))
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        equations.extend(
            left_arguments[..common]
                .iter()
                .copied()
                .zip(right_arguments[..common].iter().copied()),
        );

        match left_arguments.len().cmp(&right_arguments.len()) {
            std::cmp::Ordering::Equal => match (left_remainder, right_remainder) {
                (Some(left), Some(right)) => equations.push((left, right)),
                (Some(left), None) => {
                    let empty = self.collection_fragment(
                        sort,
                        &operator,
                        CollectionKind::List,
                        Vec::new(),
                        None,
                        None,
                    )?;
                    equations.push((left, empty));
                },
                (None, Some(right)) => {
                    let empty = self.collection_fragment(
                        sort,
                        &operator,
                        CollectionKind::List,
                        Vec::new(),
                        None,
                        None,
                    )?;
                    equations.push((empty, right));
                },
                (None, None) => {},
            },
            std::cmp::Ordering::Greater => {
                let Some(right_tail) = right_remainder else {
                    return Ok(None);
                };
                let left_extra = clone_copy_slice(&left_arguments[common..])?;
                let fragment = self.collection_fragment(
                    sort,
                    &operator,
                    CollectionKind::List,
                    left_extra,
                    left_remainder,
                    None,
                )?;
                equations.push((right_tail, fragment));
            },
            std::cmp::Ordering::Less => {
                let Some(left_tail) = left_remainder else {
                    return Ok(None);
                };
                let right_extra = clone_copy_slice(&right_arguments[common..])?;
                let fragment = self.collection_fragment(
                    sort,
                    &operator,
                    CollectionKind::List,
                    right_extra,
                    right_remainder,
                    None,
                )?;
                equations.push((left_tail, fragment));
            },
        }
        Self::extend_unification_equations(&mut branch.pending, &equations)?;
        Ok(Some(branch))
    }

    fn clone_row_pairing_branch(
        branch: &HornRowPairingBranch,
    ) -> Result<HornRowPairingBranch, SemanticMatchUndetermined> {
        Ok(HornRowPairingBranch {
            next_left: branch.next_left,
            used_right: clone_copy_slice(&branch.used_right)?,
            equations: clone_copy_slice(&branch.equations)?,
            unmatched_left: clone_copy_slice(&branch.unmatched_left)?,
        })
    }

    fn expand_unordered_collection(
        &mut self,
        branch: &HornUnificationBranch,
        equation: &HornCollectionEquation,
        frontier_limit: usize,
    ) -> Result<Vec<HornUnificationBranch>, SemanticMatchUndetermined> {
        let HornCollectionEquation {
            sort,
            operator,
            collection,
            left_arguments,
            left_remainder,
            left_pathmap_mode,
            right_arguments,
            right_remainder,
            right_pathmap_mode,
        } = equation;
        let resolved_pathmap_mode = match collection {
            CollectionKind::PathMap => match (left_pathmap_mode, right_pathmap_mode) {
                (Some(left), Some(right)) if left != right => return Ok(Vec::new()),
                (Some(mode), _) | (_, Some(mode)) => Some(*mode),
                (None, None) => None,
            },
            _ if left_pathmap_mode.is_some() || right_pathmap_mode.is_some() => {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            },
            _ => None,
        };
        let mut pairing_frontier = VecDeque::new();
        let mut used_right = Vec::new();
        used_right
            .try_reserve_exact(right_arguments.len())
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        used_right.resize(right_arguments.len(), false);
        Self::push_row_pairing_branch(
            &mut pairing_frontier,
            HornRowPairingBranch {
                next_left: 0,
                used_right,
                equations: Vec::new(),
                unmatched_left: Vec::new(),
            },
            frontier_limit,
        )?;
        let mut expanded = Vec::new();

        while let Some(pairing) = pairing_frontier.pop_front() {
            self.charge()?;
            if pairing.next_left < left_arguments.len() {
                let left = left_arguments[pairing.next_left];
                for (right_index, &right) in right_arguments.iter().enumerate() {
                    if pairing.used_right[right_index] {
                        continue;
                    }
                    let mut candidate = Self::clone_row_pairing_branch(&pairing)?;
                    candidate.next_left += 1;
                    candidate.used_right[right_index] = true;
                    candidate
                        .equations
                        .try_reserve(1)
                        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                    candidate.equations.push((left, right));
                    Self::push_row_pairing_branch(
                        &mut pairing_frontier,
                        candidate,
                        frontier_limit,
                    )?;
                }
                if right_remainder.is_some() {
                    let mut unmatched = Self::clone_row_pairing_branch(&pairing)?;
                    unmatched.next_left += 1;
                    unmatched
                        .unmatched_left
                        .try_reserve(1)
                        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                    unmatched.unmatched_left.push(left);
                    Self::push_row_pairing_branch(
                        &mut pairing_frontier,
                        unmatched,
                        frontier_limit,
                    )?;
                }
                continue;
            }

            let mut unmatched_right = Vec::new();
            unmatched_right
                .try_reserve_exact(right_arguments.len())
                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
            unmatched_right.extend(
                right_arguments
                    .iter()
                    .zip(&pairing.used_right)
                    .filter_map(|(&term, &used)| (!used).then_some(term)),
            );
            if left_remainder.is_none() && !unmatched_right.is_empty() {
                continue;
            }

            let mut equations = pairing.equations;
            match (*left_remainder, *right_remainder) {
                (None, None) => {
                    if !pairing.unmatched_left.is_empty() {
                        continue;
                    }
                },
                (Some(left_tail), None) => {
                    if !pairing.unmatched_left.is_empty() {
                        continue;
                    }
                    let right_fragment = self.collection_fragment(
                        *sort,
                        operator,
                        *collection,
                        unmatched_right,
                        None,
                        *right_pathmap_mode,
                    )?;
                    equations.push((left_tail, right_fragment));
                },
                (None, Some(right_tail)) => {
                    let left_fragment = self.collection_fragment(
                        *sort,
                        operator,
                        *collection,
                        pairing.unmatched_left,
                        None,
                        *left_pathmap_mode,
                    )?;
                    equations.push((right_tail, left_fragment));
                },
                (Some(left_tail), Some(right_tail)) => {
                    let residual = HornTermRef::Variable {
                        variable: ScopedClauseVariable {
                            activation: self.fresh_activation()?,
                            variable: TheoryVariableId(0),
                        },
                        sort: *sort,
                    };
                    let left_fragment = self.collection_fragment(
                        *sort,
                        operator,
                        *collection,
                        unmatched_right,
                        Some(residual),
                        resolved_pathmap_mode,
                    )?;
                    let right_fragment = self.collection_fragment(
                        *sort,
                        operator,
                        *collection,
                        pairing.unmatched_left,
                        Some(residual),
                        resolved_pathmap_mode,
                    )?;
                    equations.push((left_tail, left_fragment));
                    equations.push((right_tail, right_fragment));
                },
            }

            if expanded.len() == frontier_limit {
                return Err(SemanticMatchUndetermined::FrontierLimitExceeded);
            }
            expanded
                .try_reserve(1)
                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
            let mut pending = clone_copy_slice(&branch.pending)?;
            Self::extend_unification_equations(&mut pending, &equations)?;
            expanded.push(HornUnificationBranch {
                pending,
                substitution: clone_copy_slice(&branch.substitution)?,
            });
        }
        Ok(expanded)
    }

    fn push_row_pairing_branch(
        frontier: &mut VecDeque<HornRowPairingBranch>,
        branch: HornRowPairingBranch,
        frontier_limit: usize,
    ) -> Result<(), SemanticMatchUndetermined> {
        if frontier.len() == frontier_limit {
            return Err(SemanticMatchUndetermined::FrontierLimitExceeded);
        }
        frontier
            .try_reserve(1)
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        frontier.push_back(branch);
        Ok(())
    }

    fn unify_all(
        &mut self,
        equations: &[(HornTermRef, HornTermRef)],
        substitution: &HornSubstitution,
        frontier_limit: usize,
    ) -> Result<Vec<HornSubstitution>, SemanticMatchUndetermined> {
        let mut pending = Vec::new();
        Self::extend_unification_equations(&mut pending, equations)?;
        let mut frontier = VecDeque::new();
        Self::push_unification_branch(
            &mut frontier,
            HornUnificationBranch {
                pending,
                substitution: clone_copy_slice(substitution)?,
            },
            frontier_limit,
        )?;
        let mut solutions = Vec::new();

        while let Some(mut branch) = frontier.pop_front() {
            self.charge()?;
            let Some(constraint) = branch.pending.pop() else {
                branch
                    .substitution
                    .sort_unstable_by_key(|(variable, _)| *variable);
                if solutions.len() == frontier_limit {
                    return Err(SemanticMatchUndetermined::FrontierLimitExceeded);
                }
                solutions
                    .try_reserve(1)
                    .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                solutions.push(branch.substitution);
                continue;
            };
            let (left, right) = match constraint {
                HornConstraint::Equation(left, right) => (left, right),
                HornConstraint::Collection(state) => {
                    self.expand_collection_constraint(
                        branch,
                        state,
                        &mut frontier,
                        frontier_limit,
                    )?;
                    continue;
                },
                HornConstraint::ComprehensionRow(state) => {
                    self.expand_comprehension_row_constraint(
                        branch,
                        state,
                        &mut frontier,
                        frontier_limit,
                    )?;
                    continue;
                },
                HornConstraint::FinalizeDerived(state) => {
                    self.expand_finalize_derived_constraint(
                        branch,
                        state,
                        &mut frontier,
                        frontier_limit,
                    )?;
                    continue;
                },
            };
            let left = self.view(left, &branch.substitution)?;
            let right = self.view(right, &branch.substitution)?;
            if left.sort != right.sort {
                continue;
            }
            let sort = left.sort;
            let left_term = left.term;
            let right_term = right.term;
            if let (
                HornTermRef::Ground { class: left_class, .. },
                HornTermRef::Ground { class: right_class, .. },
            ) = (left_term, right_term)
            {
                if self.has_stored_physical_identity(left_class)
                    || self.has_stored_physical_identity(right_class)
                {
                    if self.exact_ground_key(left_class)? == self.exact_ground_key(right_class)? {
                        Self::push_unification_branch(&mut frontier, branch, frontier_limit)?;
                    }
                    continue;
                }
            }
            match (left.form, right.form) {
                (HornTermForm::Variable(left), HornTermForm::Variable(right)) if left == right => {
                    Self::push_unification_branch(&mut frontier, branch, frontier_limit)?;
                },
                (HornTermForm::Variable(variable), _) => {
                    if self.occurs(variable, right_term, &branch.substitution)? {
                        continue;
                    }
                    branch
                        .substitution
                        .try_reserve(1)
                        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                    branch.substitution.push((variable, right_term));
                    Self::push_unification_branch(&mut frontier, branch, frontier_limit)?;
                },
                (_, HornTermForm::Variable(variable)) => {
                    if self.occurs(variable, left_term, &branch.substitution)? {
                        continue;
                    }
                    branch
                        .substitution
                        .try_reserve(1)
                        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                    branch.substitution.push((variable, left_term));
                    Self::push_unification_branch(&mut frontier, branch, frontier_limit)?;
                },
                (HornTermForm::Comprehension { .. }, _)
                | (_, HornTermForm::Comprehension { .. }) => {
                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                },
                (
                    HornTermForm::Application {
                        operator: left_operator,
                        arguments: left_arguments,
                        collection: left_collection,
                        remainder: left_remainder,
                        pathmap_mode: left_pathmap_mode,
                    },
                    HornTermForm::Application {
                        operator: right_operator,
                        arguments: right_arguments,
                        collection: right_collection,
                        remainder: right_remainder,
                        pathmap_mode: right_pathmap_mode,
                    },
                ) => {
                    if left_operator != right_operator || left_collection != right_collection {
                        let bridged = self.scope_bridge_equations(
                            scope_bridge::ScopeBridgeSide {
                                term: left_term,
                                operator: &left_operator,
                                arguments: &left_arguments,
                            },
                            scope_bridge::ScopeBridgeSide {
                                term: right_term,
                                operator: &right_operator,
                                arguments: &right_arguments,
                            },
                            sort,
                            &branch.substitution,
                        )?;
                        if let Some(equations) = bridged {
                            Self::extend_unification_equations(&mut branch.pending, &equations)?;
                            Self::push_unification_branch(&mut frontier, branch, frontier_limit)?;
                        }
                        continue;
                    }
                    // Map is collection-splice metasyntax, never an ordinary
                    // constructor child. Avoid re-viewing every child on the
                    // positional constructor path; an invalid direct Map is
                    // still rejected when its own equation is reached.
                    let (left_has_comprehension, right_has_comprehension) =
                        if left_collection.is_some() {
                            (
                                self.arguments_contain_comprehension(
                                    &left_arguments,
                                    &branch.substitution,
                                )?,
                                self.arguments_contain_comprehension(
                                    &right_arguments,
                                    &branch.substitution,
                                )?,
                            )
                        } else {
                            (false, false)
                        };
                    if left_has_comprehension || right_has_comprehension {
                        if left_has_comprehension == right_has_comprehension {
                            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                        }
                        let Some(collection) = left_collection else {
                            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                        };
                        let (
                            patterns,
                            target_arguments,
                            remainder,
                            pattern_pathmap_mode,
                            target_pathmap_mode,
                            target_remainder,
                        ) = if left_has_comprehension {
                            (
                                left_arguments,
                                right_arguments,
                                left_remainder,
                                left_pathmap_mode,
                                right_pathmap_mode,
                                right_remainder,
                            )
                        } else {
                            (
                                right_arguments,
                                left_arguments,
                                right_remainder,
                                right_pathmap_mode,
                                left_pathmap_mode,
                                left_remainder,
                            )
                        };
                        if target_remainder.is_some() {
                            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                        }
                        let state = self.store_collection_state(HornCollectionPatternState {
                            sort,
                            operator: left_operator,
                            collection,
                            patterns,
                            target_arguments,
                            remainder,
                            pattern_pathmap_mode,
                            target_pathmap_mode,
                        })?;
                        branch
                            .pending
                            .try_reserve(1)
                            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                        branch.pending.push(HornConstraint::Collection(state));
                        Self::push_unification_branch(&mut frontier, branch, frontier_limit)?;
                    } else {
                        match left_collection {
                            None => {
                                if left_pathmap_mode.is_some()
                                    || right_pathmap_mode.is_some()
                                    || left_remainder.is_some()
                                    || right_remainder.is_some()
                                    || left_arguments.len() != right_arguments.len()
                                {
                                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                                }
                                let equations = left_arguments
                                    .into_iter()
                                    .zip(right_arguments)
                                    .collect::<Vec<_>>();
                                Self::extend_unification_equations(
                                    &mut branch.pending,
                                    &equations,
                                )?;
                                Self::push_unification_branch(
                                    &mut frontier,
                                    branch,
                                    frontier_limit,
                                )?;
                            },
                            Some(CollectionKind::List) => {
                                if let Some(branch) = self.expand_ordered_collection(
                                    branch,
                                    HornCollectionEquation {
                                        sort,
                                        operator: left_operator,
                                        collection: CollectionKind::List,
                                        left_arguments,
                                        left_remainder,
                                        left_pathmap_mode,
                                        right_arguments,
                                        right_remainder,
                                        right_pathmap_mode,
                                    },
                                )? {
                                    Self::push_unification_branch(
                                        &mut frontier,
                                        branch,
                                        frontier_limit,
                                    )?;
                                }
                            },
                            Some(collection) => {
                                let equation = HornCollectionEquation {
                                    sort,
                                    operator: left_operator,
                                    collection,
                                    left_arguments,
                                    left_remainder,
                                    left_pathmap_mode,
                                    right_arguments,
                                    right_remainder,
                                    right_pathmap_mode,
                                };
                                for branch in self.expand_unordered_collection(
                                    &branch,
                                    &equation,
                                    frontier_limit,
                                )? {
                                    Self::push_unification_branch(
                                        &mut frontier,
                                        branch,
                                        frontier_limit,
                                    )?;
                                }
                            },
                        }
                    }
                },
            }
        }
        solutions.sort_unstable();
        solutions.dedup();
        Ok(solutions)
    }
}

fn exact_theory_operator_bytes(operator: &FramedSemanticOperator) -> Option<&[u8]> {
    let segments = operator.payload_segments();
    (operator.stable_discriminant() == THEORY_OPERATOR_DISCRIMINANT
        && segments.len() == 2
        && segments[0].as_slice() == THEORY_OPERATOR_DOMAIN)
        .then(|| segments[1].as_slice())
}

fn exact_theory_pathmap_mode(
    operator: &FramedSemanticOperator,
    expected_sort: TheorySortId,
) -> Option<PathMapModeV1> {
    let segments = operator.payload_segments();
    if operator.stable_discriminant() != THEORY_OPERATOR_DISCRIMINANT
        || segments.len() != 3
        || segments[0].as_slice() != THEORY_PATHMAP_MODE_DOMAIN
        || segments[1].as_slice() != expected_sort.0.to_le_bytes()
    {
        return None;
    }
    match segments[2].as_slice() {
        [0] => Some(PathMapModeV1::NeutralEmpty),
        [1] => Some(PathMapModeV1::Set),
        [2] => Some(PathMapModeV1::Map),
        _ => None,
    }
}

fn runtime_sort_kind(
    image: &TheorySemanticImageV1,
    sort: TheorySortId,
) -> Result<&TheorySortKindImageV1, SemanticMatchUndetermined> {
    image
        .sorts
        .get(sort.0 as usize)
        .filter(|candidate| candidate.id == sort)
        .map(|candidate| &candidate.kind)
        .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)
}

/// Resolve the existing tag-zero payload. Callers validate the outer framing
/// and expected sort and charge their own node/child work before this lookup.
fn runtime_constructor_signature<'a>(
    image: &'a TheorySemanticImageV1,
    expected_sort: TheorySortId,
    payload: &[u8],
    child_count: usize,
) -> Result<&'a TheoryConstructorImageV1, SemanticMatchUndetermined> {
    if payload.len() != 4 {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    }
    let constructor = TheoryConstructorId(read_u32(payload));
    let signature = image
        .constructors
        .get(constructor.0 as usize)
        .filter(|candidate| candidate.id == constructor)
        .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
    if signature.codomain != expected_sort || signature.domain.len() != child_count {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    }
    Ok(signature)
}

#[derive(Clone, Copy)]
struct RuntimeKeyedCollectionSorts {
    pair: TheorySortId,
    key: TheorySortId,
    value: TheorySortId,
}

fn runtime_keyed_collection_sorts(
    image: &TheorySemanticImageV1,
    sort: TheorySortId,
    expected_kind: CollectionKind,
    expected_pair: TheorySortId,
) -> Result<RuntimeKeyedCollectionSorts, SemanticMatchUndetermined> {
    let TheorySortKindImageV1::Collection { kind, key: Some(key), element } =
        runtime_sort_kind(image, sort)?
    else {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    };
    if *kind != expected_kind || *element != expected_pair {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    }
    let TheorySortKindImageV1::Product { factors } = runtime_sort_kind(image, *element)? else {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    };
    let [pair_key, value] = factors.as_slice() else {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    };
    if pair_key != key {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    }
    Ok(RuntimeKeyedCollectionSorts { pair: *element, key: *key, value: *value })
}

fn keys_are_nondecreasing(keys: &[ContentKey]) -> bool {
    keys.windows(2).all(|pair| pair[0] <= pair[1])
}

fn keys_are_strictly_increasing(keys: &[ContentKey]) -> bool {
    keys.windows(2).all(|pair| pair[0] < pair[1])
}

fn runtime_operator_signature(
    image: &TheorySemanticImageV1,
    operator: &TheoryImageOperatorV1,
    pathmap_mode: Option<PathMapModeV1>,
) -> Result<RuntimeOperatorSignature, SemanticMatchUndetermined> {
    if pathmap_mode.is_some()
        && !matches!(
            operator,
            TheoryImageOperatorV1::Collection { kind: CollectionKind::PathMap, .. }
        )
    {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    }
    let (result, children) = match operator {
        TheoryImageOperatorV1::Constructor(constructor) => {
            let signature = image
                .constructors
                .get(constructor.0 as usize)
                .filter(|candidate| candidate.id == *constructor)
                .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
            (
                signature.codomain,
                RuntimeChildSortContract::Fixed(clone_copy_slice(&signature.domain)?),
            )
        },
        TheoryImageOperatorV1::Abstraction { sort } => {
            let TheorySortKindImageV1::Function { domain, codomain, .. } =
                runtime_sort_kind(image, *sort)?
            else {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            };
            let mut children = Vec::new();
            children
                .try_reserve_exact(2)
                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
            children.extend([*domain, *codomain]);
            (*sort, RuntimeChildSortContract::Fixed(children))
        },
        TheoryImageOperatorV1::Substitution { sort, function } => {
            let TheorySortKindImageV1::Function { domain, codomain, .. } =
                runtime_sort_kind(image, *function)?
            else {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            };
            if codomain != sort {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            }
            let mut children = Vec::new();
            children
                .try_reserve_exact(2)
                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
            children.extend([*function, *domain]);
            (*sort, RuntimeChildSortContract::Fixed(children))
        },
        TheoryImageOperatorV1::Collection { sort, element, kind } => {
            let TheorySortKindImageV1::Collection {
                kind: declared_kind,
                key,
                element: declared_element,
            } = runtime_sort_kind(image, *sort)?
            else {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            };
            if declared_kind != kind || declared_element != element {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            }
            let children = match kind {
                CollectionKind::List | CollectionKind::Bag | CollectionKind::Set => {
                    if pathmap_mode.is_some() || key.is_some() {
                        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                    }
                    RuntimeChildSortContract::Homogeneous(*element)
                },
                CollectionKind::Map => {
                    if pathmap_mode.is_some() {
                        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                    }
                    runtime_keyed_collection_sorts(image, *sort, *kind, *element)?;
                    RuntimeChildSortContract::Homogeneous(*element)
                },
                CollectionKind::PathMap => {
                    let sorts = runtime_keyed_collection_sorts(image, *sort, *kind, *element)?;
                    match pathmap_mode {
                        Some(PathMapModeV1::NeutralEmpty) => {
                            RuntimeChildSortContract::Fixed(Vec::new())
                        },
                        Some(PathMapModeV1::Set) => {
                            RuntimeChildSortContract::Homogeneous(sorts.key)
                        },
                        Some(PathMapModeV1::Map) => {
                            RuntimeChildSortContract::Homogeneous(sorts.pair)
                        },
                        None => RuntimeChildSortContract::RemainderOnly,
                    }
                },
            };
            (*sort, children)
        },
        TheoryImageOperatorV1::Product { sort } => {
            let TheorySortKindImageV1::Product { factors } = runtime_sort_kind(image, *sort)?
            else {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            };
            (*sort, RuntimeChildSortContract::Fixed(clone_copy_slice(factors)?))
        },
        TheoryImageOperatorV1::Literal { sort, value } => {
            let TheorySortKindImageV1::Syntax { literal: Some(carrier) } =
                runtime_sort_kind(image, *sort)?
            else {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            };
            if !theory_literal_matches_carrier(value, carrier) {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            }
            (*sort, RuntimeChildSortContract::Fixed(Vec::new()))
        },
        TheoryImageOperatorV1::Judgment { .. } | TheoryImageOperatorV1::PathMapMode { .. } => {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        },
    };
    Ok(RuntimeOperatorSignature { result, children })
}

fn theory_literal_matches_carrier(
    literal: &mettail_grammar_core::TheoryLiteralV1,
    carrier: &TheoryLiteralCarrierV1,
) -> bool {
    mettail_grammar_core::is_canonical_theory_literal(literal)
        && matches!(
            (literal, carrier),
            (mettail_grammar_core::TheoryLiteralV1::String(_), TheoryLiteralCarrierV1::String)
                | (mettail_grammar_core::TheoryLiteralV1::Bytes(_), TheoryLiteralCarrierV1::Bytes)
                | (
                    mettail_grammar_core::TheoryLiteralV1::Integer(_),
                    TheoryLiteralCarrierV1::Integer
                )
                | (
                    mettail_grammar_core::TheoryLiteralV1::BigInt(_),
                    TheoryLiteralCarrierV1::Integer
                )
                | (
                    mettail_grammar_core::TheoryLiteralV1::BigRat { .. },
                    TheoryLiteralCarrierV1::Rational
                )
                | (
                    mettail_grammar_core::TheoryLiteralV1::FixedPoint { .. },
                    TheoryLiteralCarrierV1::FixedPoint
                )
                | (
                    mettail_grammar_core::TheoryLiteralV1::FloatBits(_),
                    TheoryLiteralCarrierV1::Float
                )
                | (
                    mettail_grammar_core::TheoryLiteralV1::Boolean(_),
                    TheoryLiteralCarrierV1::Boolean
                )
                | (mettail_grammar_core::TheoryLiteralV1::Unit, TheoryLiteralCarrierV1::Unit)
        )
}

fn decode_runtime_collection_kind(tag: u8) -> Result<CollectionKind, SemanticMatchUndetermined> {
    match tag {
        0 => Ok(CollectionKind::Bag),
        1 => Ok(CollectionKind::Set),
        2 => Ok(CollectionKind::List),
        3 => Ok(CollectionKind::Map),
        4 => Ok(CollectionKind::PathMap),
        _ => Err(SemanticMatchUndetermined::InvalidImageEvidence),
    }
}

fn read_u32(bytes: &[u8]) -> u32 {
    let mut value = [0; 4];
    value.copy_from_slice(&bytes[..4]);
    u32::from_le_bytes(value)
}

fn literal_payload_matches_carrier(payload: &[u8], carrier: &TheoryLiteralCarrierV1) -> bool {
    let Some((&tag, value)) = payload.split_first() else {
        return false;
    };
    let canonical = match tag {
        0 | 1 => {
            if value.len() < 8 {
                return false;
            }
            let mut length = [0; 8];
            length.copy_from_slice(&value[..8]);
            let Ok(length) = usize::try_from(u64::from_le_bytes(length)) else {
                return false;
            };
            let Some(expected) = 8usize.checked_add(length) else {
                return false;
            };
            value.len() == expected && (tag == 1 || std::str::from_utf8(&value[8..]).is_ok())
        },
        2 => value.len() == 16,
        3 => value.len() == 8,
        4 => value.len() == 1 && value[0] <= 1,
        5 => value.is_empty(),
        6 => read_framed_literal_bytes(value).is_some_and(|(bytes, rest)| {
            rest.is_empty() && mettail_grammar_core::is_canonical_signed_big_endian(bytes)
        }),
        7 => read_framed_literal_bytes(value)
            .and_then(|(numerator, rest)| {
                read_framed_literal_bytes(rest)
                    .map(|(denominator, tail)| (numerator, denominator, tail))
            })
            .is_some_and(|(numerator, denominator, tail)| {
                tail.is_empty()
                    && mettail_grammar_core::is_canonical_big_rational(numerator, denominator)
            }),
        8 => read_framed_literal_bytes(value).is_some_and(|(unscaled, rest)| {
            rest.len() == 4 && mettail_grammar_core::is_canonical_signed_big_endian(unscaled)
        }),
        _ => false,
    };
    canonical
        && matches!(
            (tag, carrier),
            (0, TheoryLiteralCarrierV1::String)
                | (1, TheoryLiteralCarrierV1::Bytes)
                | (2, TheoryLiteralCarrierV1::Integer)
                | (3, TheoryLiteralCarrierV1::Float)
                | (4, TheoryLiteralCarrierV1::Boolean)
                | (5, TheoryLiteralCarrierV1::Unit)
                | (6, TheoryLiteralCarrierV1::Integer)
                | (7, TheoryLiteralCarrierV1::Rational)
                | (8, TheoryLiteralCarrierV1::FixedPoint)
        )
}

fn read_framed_literal_bytes(bytes: &[u8]) -> Option<(&[u8], &[u8])> {
    let length = u64::from_le_bytes(bytes.get(..8)?.try_into().ok()?);
    let length = usize::try_from(length).ok()?;
    let end = 8usize.checked_add(length)?;
    Some((bytes.get(8..end)?, bytes.get(end..)?))
}

fn clone_copy_slice<T: Copy>(source: &[T]) -> Result<Vec<T>, SemanticMatchUndetermined> {
    let mut output = Vec::new();
    output
        .try_reserve_exact(source.len())
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    output.extend_from_slice(source);
    Ok(output)
}

fn clone_byte_vectors(source: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, SemanticMatchUndetermined> {
    let mut output = Vec::new();
    output
        .try_reserve_exact(source.len())
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    for value in source {
        output.push(clone_copy_slice(value)?);
    }
    Ok(output)
}

fn clone_horn_goal(source: &HornGoal) -> Result<HornGoal, SemanticMatchUndetermined> {
    Ok(HornGoal {
        judgment: source.judgment,
        terms: clone_copy_slice(&source.terms)?,
        parent_activation: source.parent_activation,
        premise_index: source.premise_index,
    })
}

fn clone_horn_branch(source: &HornBranch) -> Result<HornBranch, SemanticMatchUndetermined> {
    let mut goals = VecDeque::new();
    goals
        .try_reserve_exact(source.goals.len())
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    for goal in &source.goals {
        goals.push_back(clone_horn_goal(goal)?);
    }
    Ok(HornBranch {
        goals,
        substitution: clone_copy_slice(&source.substitution)?,
        steps: clone_copy_slice(&source.steps)?,
    })
}

fn action_substitution_from_map(
    source: BTreeMap<TheoryVariableId, EClassId>,
) -> Result<ActionSubstitution, SemanticMatchUndetermined> {
    let mut output = Vec::new();
    output
        .try_reserve_exact(source.len())
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    output.extend(source);
    Ok(output)
}

fn action_lookup(
    substitution: &ActionSubstitution,
    variable: TheoryVariableId,
) -> Option<EClassId> {
    substitution
        .binary_search_by_key(&variable, |(candidate, _)| *candidate)
        .ok()
        .map(|index| substitution[index].1)
}

fn action_bind_new(
    substitution: &mut ActionSubstitution,
    variable: TheoryVariableId,
    value: EClassId,
) -> Result<(), SemanticMatchUndetermined> {
    match substitution.binary_search_by_key(&variable, |(candidate, _)| *candidate) {
        Ok(_) => Err(SemanticMatchUndetermined::InvalidImageEvidence),
        Err(index) => {
            substitution
                .try_reserve(1)
                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
            substitution.insert(index, (variable, value));
            Ok(())
        },
    }
}

fn action_bind_overlay(
    substitution: &mut ActionSubstitution,
    variable: TheoryVariableId,
    value: EClassId,
) -> Result<(), SemanticMatchUndetermined> {
    match substitution.binary_search_by_key(&variable, |(candidate, _)| *candidate) {
        Ok(index) => substitution[index].1 = value,
        Err(index) => {
            substitution
                .try_reserve(1)
                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
            substitution.insert(index, (variable, value));
        },
    }
    Ok(())
}

fn clone_action_frame(source: &ActionFrame) -> Result<ActionFrame, SemanticMatchUndetermined> {
    let mut pending = VecDeque::new();
    pending
        .try_reserve_exact(source.pending.len())
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    pending.extend(source.pending.iter().copied());
    let mut saved_forall_scopes = Vec::new();
    saved_forall_scopes
        .try_reserve_exact(source.saved_forall_scopes.len())
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    for scope in &source.saved_forall_scopes {
        saved_forall_scopes.push(clone_copy_slice(scope)?);
    }
    Ok(ActionFrame {
        rule: source.rule,
        redex: source.redex,
        substitution: clone_copy_slice(&source.substitution)?,
        pending,
        saved_forall_scopes,
        return_to_parent: source.return_to_parent,
    })
}

fn clone_action_branch(source: &ActionBranch) -> Result<ActionBranch, SemanticMatchUndetermined> {
    let mut frames = Vec::new();
    frames
        .try_reserve_exact(source.frames.len())
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    for frame in &source.frames {
        frames.push(clone_action_frame(frame)?);
    }
    Ok(ActionBranch {
        frames,
        premises: clone_premise_receipts(&source.premises)?,
    })
}

fn clone_premise_receipts(
    source: &[SemanticPremiseReceipt],
) -> Result<Vec<SemanticPremiseReceipt>, SemanticMatchUndetermined> {
    let mut receipts = Vec::new();
    receipts
        .try_reserve_exact(source.len())
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    for receipt in source {
        receipts.push(match receipt {
            SemanticPremiseReceipt::Freshness { rule, premise } => {
                SemanticPremiseReceipt::Freshness { rule: *rule, premise: *premise }
            },
            SemanticPremiseReceipt::Transition { rule, premise, child_rule } => {
                SemanticPremiseReceipt::Transition {
                    rule: *rule,
                    premise: *premise,
                    child_rule: *child_rule,
                }
            },
            SemanticPremiseReceipt::Judgment {
                rule,
                premise,
                judgment,
                proofs,
                proof_steps,
            } => SemanticPremiseReceipt::Judgment {
                rule: *rule,
                premise: *premise,
                judgment: *judgment,
                proofs: *proofs,
                proof_steps: *proof_steps,
            },
            SemanticPremiseReceipt::JudgmentProof { rule, premise, proof } => {
                SemanticPremiseReceipt::JudgmentProof {
                    rule: *rule,
                    premise: *premise,
                    proof: SemanticJudgmentProofReceipt {
                        language_fingerprint: proof.language_fingerprint,
                        theory_fingerprint: proof.theory_fingerprint,
                        image_fingerprint: proof.image_fingerprint,
                        judgment: proof.judgment,
                        arguments: clone_byte_vectors(&proof.arguments)?,
                        steps: clone_copy_slice(&proof.steps)?,
                        work: proof.work,
                    },
                }
            },
            SemanticPremiseReceipt::ForAll { rule, premise, elements } => {
                SemanticPremiseReceipt::ForAll {
                    rule: *rule,
                    premise: *premise,
                    elements: *elements,
                }
            },
            SemanticPremiseReceipt::Intrinsic { rule, premise, receipt } => {
                SemanticPremiseReceipt::Intrinsic {
                    rule: *rule,
                    premise: *premise,
                    receipt: SemanticIntrinsicReceiptV1 {
                        opcode: receipt.opcode,
                        inputs: clone_byte_vectors(&receipt.inputs)?,
                        outputs: clone_byte_vectors(&receipt.outputs)?,
                        work: receipt.work,
                    },
                }
            },
            SemanticPremiseReceipt::Guard {
                rule,
                premise,
                guard_commitment,
                evidence_commitment,
            } => SemanticPremiseReceipt::Guard {
                rule: *rule,
                premise: *premise,
                guard_commitment: *guard_commitment,
                evidence_commitment: *evidence_commitment,
            },
        });
    }
    Ok(receipts)
}

fn push_action_branch(
    frontier: &mut VecDeque<ActionBranch>,
    branch: ActionBranch,
    limit: usize,
) -> Result<(), (SemanticMatchUndetermined, ActionBranch)> {
    if frontier.len() == limit {
        return Err((SemanticMatchUndetermined::FrontierLimitExceeded, branch));
    }
    if frontier.try_reserve(1).is_err() {
        return Err((SemanticMatchUndetermined::AllocationFailed, branch));
    }
    frontier.push_back(branch);
    Ok(())
}

fn push_premise_receipt(
    branch: &mut ActionBranch,
    receipt: SemanticPremiseReceipt,
    limit: usize,
) -> Result<(), (SemanticMatchUndetermined, SemanticPremiseReceipt)> {
    let used = branch.premises.iter().try_fold(0usize, |total, receipt| {
        let nodes = match receipt {
            SemanticPremiseReceipt::JudgmentProof { proof, .. } => {
                proof.steps.len().checked_add(1)?
            },
            _ => 1,
        };
        total.checked_add(nodes)
    });
    let new_nodes = match &receipt {
        SemanticPremiseReceipt::JudgmentProof { proof, .. } => proof.steps.len().checked_add(1),
        _ => Some(1),
    };
    if !used
        .zip(new_nodes)
        .and_then(|(used, new_nodes)| used.checked_add(new_nodes))
        .is_some_and(|total| total <= limit)
    {
        return Err((SemanticMatchUndetermined::ProofLimitExceeded, receipt));
    }
    if branch.premises.try_reserve(1).is_err() {
        return Err((SemanticMatchUndetermined::AllocationFailed, receipt));
    }
    branch.premises.push(receipt);
    Ok(())
}

fn action_frame(
    rule: &mettail_grammar_core::TheoryRuleProgramV1,
    redex: EClassId,
    substitution: ActionSubstitution,
    return_to_parent: Option<ActionReturnFrame>,
) -> Result<ActionFrame, SemanticMatchUndetermined> {
    let mut pending = VecDeque::new();
    pending
        .try_reserve_exact(rule.premise_roots.len())
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    pending.extend(
        rule.premise_roots
            .iter()
            .copied()
            .map(|premise| ActionPremiseTask::Evaluate { premise }),
    );
    Ok(ActionFrame {
        rule: rule.id,
        redex,
        substitution,
        pending,
        saved_forall_scopes: Vec::new(),
        return_to_parent,
    })
}

fn enqueue_action_matches(
    image: &TheorySemanticImageV1,
    egraph: &EGraph<FramedSemanticOperator>,
    root: EClassId,
    matches: Vec<SemanticRuleMatch>,
    frontier: &mut VecDeque<ActionBranch>,
    frontier_limit: usize,
) -> Result<(), SemanticMatchUndetermined> {
    for matched in matches {
        let rule = image
            .rules
            .get(matched.rule.0 as usize)
            .filter(|candidate| candidate.id == matched.rule)
            .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
        let substitution = action_substitution_from_map(matched.substitution)?;
        let frame = action_frame(rule, egraph.find(root), substitution, None)?;
        let mut frames = Vec::new();
        frames
            .try_reserve_exact(1)
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        frames.push(frame);
        push_action_branch(frontier, ActionBranch { frames, premises: Vec::new() }, frontier_limit)
            .map_err(|(reason, _)| reason)?;
    }
    Ok(())
}

fn record_private_normal_form(
    normal_forms: &mut Vec<CompletedActionBranch>,
    mut branch: PrivateNormalizationBranch,
    egraph: &EGraph<FramedSemanticOperator>,
    output_limit: usize,
) -> Result<(), SemanticMatchUndetermined> {
    if normal_forms.len() == output_limit {
        return Err(SemanticMatchUndetermined::OutputLimitExceeded);
    }
    normal_forms
        .try_reserve(1)
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    branch.entry.output = egraph.find(branch.current);
    branch.entry.normalization_hops = branch.hops;
    normal_forms.push(branch.entry);
    Ok(())
}

fn normalization_terminal_state(
    image: &TheorySemanticImageV1,
    egraph: &EGraph<FramedSemanticOperator>,
    root: EClassId,
    relation_sort: TheorySortId,
    terminal_constructors: &[TheoryConstructorId],
) -> Result<bool, SemanticMatchUndetermined> {
    let [node] = egraph.nodes(egraph.find(root)) else {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    };
    for terminal in terminal_constructors {
        let signature = image
            .constructors
            .get(terminal.0 as usize)
            .filter(|candidate| candidate.id == *terminal)
            .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
        if signature.codomain != relation_sort {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        }
        if node.op == theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(*terminal)) {
            if node.children.len() != signature.domain.len() {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            }
            return Ok(true);
        }
    }
    Ok(false)
}

fn normalization_successor_steps<C>(
    image: &TheorySemanticImageV1,
    egraph: &EGraph<FramedSemanticOperator>,
    relation_sort: TheorySortId,
    before: &[u8],
    completed: Vec<CompletedActionBranch>,
    work: &mut u64,
    limits: SemanticTransitionLimits,
    is_cancelled: &mut C,
) -> Result<Vec<NormalizationSuccessorStep>, (SemanticMatchUndetermined, SemanticFailureEvidence)>
where
    C: FnMut() -> bool,
{
    let mut remaining = completed.into_iter();
    let mut current = None;
    let mut steps = Vec::new();
    let result = (|| {
        steps
            .try_reserve_exact(remaining.len())
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        while let Some(row) = remaining.next() {
            current = Some(row);
            let completed = current.as_ref().unwrap();
            if !completed.normalization_hops.is_empty() {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            }
            let rule_id = completed
                .rule
                .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
            let rule = image
                .rules
                .get(rule_id.0 as usize)
                .filter(|candidate| {
                    candidate.id == rule_id
                        && candidate.disposition == TheoryRuleDispositionV1::Executable
                        && matches!(candidate.origin, TheoryRuleOriginV1::Rewrite { .. })
                })
                .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
            let source_sort = rule
                .terms
                .get(rule.left.0 as usize)
                .map(|term| term.sort)
                .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
            let output_sort = rule
                .terms
                .get(rule.right.0 as usize)
                .map(|term| term.sort)
                .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
            if source_sort != relation_sort || output_sort != relation_sort {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            }
            let output = egraph.find(completed.output);
            let key = exact_ground_key(
                egraph,
                output,
                work,
                GroundKeyLimits {
                    work: limits.work,
                    nodes: limits.output_nodes,
                    bytes: limits.output_bytes,
                    limit_reason: SemanticMatchUndetermined::OutputLimitExceeded,
                },
                is_cancelled,
            )?;
            let after = clone_copy_slice(key.as_bytes())?;
            let emission_order = steps.len();
            let key = clone_copy_slice(&after)?;
            let before = clone_copy_slice(before)?;
            let completed = current.take().unwrap();
            steps.push(NormalizationSuccessorStep {
                key,
                output,
                grade: completed.grade,
                proof: SemanticNormalizationStepReceiptV1 {
                    rule: rule_id,
                    before,
                    after,
                    premises: completed.premises,
                },
                emission_order,
            });
            if steps.len() > limits.proof_nodes {
                return Err(SemanticMatchUndetermined::ProofLimitExceeded);
            }
        }
        steps.sort_unstable_by(|left, right| {
            left.key
                .cmp(&right.key)
                .then_with(|| left.proof.rule.cmp(&right.proof.rule))
                .then_with(|| left.proof.premises.cmp(&right.proof.premises))
                .then_with(|| left.emission_order.cmp(&right.emission_order))
        });
        Ok(std::mem::take(&mut steps))
    })();
    result.map_err(|reason| {
        (
            reason,
            SemanticFailureEvidence {
                phase: FailureEvidencePhase::Preparation { remaining, current, steps },
            },
        )
    })
}

fn normalization_successor_groups<C>(
    image: &TheorySemanticImageV1,
    egraph: &EGraph<FramedSemanticOperator>,
    relation_sort: TheorySortId,
    before: &[u8],
    completed: Vec<CompletedActionBranch>,
    work: &mut u64,
    limits: SemanticTransitionLimits,
    is_cancelled: &mut C,
) -> Result<Vec<NormalizationSuccessorGroup>, SemanticMatchUndetermined>
where
    C: FnMut() -> bool,
{
    let steps = normalization_successor_steps(
        image,
        egraph,
        relation_sort,
        before,
        completed,
        work,
        limits,
        is_cancelled,
    )
    .map_err(|(reason, _)| reason)?;
    let mut groups: Vec<NormalizationSuccessorGroup> = Vec::new();
    groups
        .try_reserve_exact(steps.len())
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    for NormalizationSuccessorStep { key, output, grade, proof, .. } in steps {
        if let Some(group) = groups.last_mut().filter(|group| group.key == key) {
            group
                .proofs
                .try_reserve(1)
                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
            group
                .grades
                .try_reserve(1)
                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
            group.proofs.push(proof);
            group.grades.push(grade);
        } else {
            let mut proofs = Vec::new();
            proofs
                .try_reserve_exact(1)
                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
            let mut grades = Vec::new();
            grades
                .try_reserve_exact(1)
                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
            proofs.push(proof);
            grades.push(grade);
            groups.push(NormalizationSuccessorGroup { output, key, proofs, grades });
        }
    }
    Ok(groups)
}

fn expand_normalization_candidates<C: FnMut() -> bool>(
    groups: Vec<NormalizationSuccessorGroup>,
    cost_image: Option<VerifiedCostImageV1<'_>>,
    work: &mut u64,
    limits: SemanticTransitionLimits,
    is_cancelled: &mut C,
) -> Result<Vec<NormalizationCandidate>, SemanticMatchUndetermined> {
    let count = groups.iter().try_fold(0usize, |total, group| {
        if group.proofs.len() != group.grades.len() || group.proofs.is_empty() {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        }
        total
            .checked_add(if cost_image.is_some() {
                group.proofs.len()
            } else {
                1
            })
            .ok_or(SemanticMatchUndetermined::ProofLimitExceeded)
    })?;
    if count > limits.frontier || count > limits.proof_nodes {
        return Err(SemanticMatchUndetermined::ProofLimitExceeded);
    }
    let mut candidates = Vec::new();
    candidates
        .try_reserve_exact(count)
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    for group in groups {
        if cost_image.is_none() {
            if group.grades.iter().any(Option::is_some) {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            }
            candidates.push(NormalizationCandidate {
                output: group.output,
                key: group.key,
                proofs: group.proofs,
                selected: None,
            });
            continue;
        }
        if group.grades.iter().any(Option::is_none) {
            return Err(SemanticMatchUndetermined::ResourceGradeUnavailable);
        }
        for (index, grade) in group.grades.iter().enumerate() {
            let key_copy_work = group
                .key
                .len()
                .checked_add(1)
                .ok_or(SemanticMatchUndetermined::WorkBudgetExhausted)?;
            charge_work_units(work, limits.work, key_copy_work, is_cancelled)?;
            let mut proofs = Vec::new();
            let mut graded = Vec::new();
            proofs
                .try_reserve_exact(group.proofs.len())
                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
            graded
                .try_reserve_exact(group.proofs.len())
                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
            for (proof, proof_grade) in group.proofs.iter().zip(&group.grades) {
                let grade = proof_grade
                    .as_ref()
                    .ok_or(SemanticMatchUndetermined::ResourceGradeUnavailable)?;
                let copied = proof
                    .before
                    .len()
                    .checked_add(proof.after.len())
                    .and_then(|length| length.checked_mul(2))
                    .and_then(|length| length.checked_add(grade.key.len()))
                    .and_then(|length| {
                        proof
                            .premises
                            .len()
                            .checked_mul(2)
                            .and_then(|premises| length.checked_add(premises))
                    })
                    .and_then(|length| length.checked_add(1))
                    .ok_or(SemanticMatchUndetermined::WorkBudgetExhausted)?;
                charge_work_units(work, limits.work, copied, is_cancelled)?;
                proofs.push(clone_normalization_step_receipt(proof)?);
                graded.push(SemanticGradedNormalizationProofReceiptV2 {
                    proof: clone_normalization_step_receipt(proof)?,
                    grade: clone_copy_slice(&grade.key)?,
                });
            }
            let selected_grade = grade
                .as_ref()
                .ok_or(SemanticMatchUndetermined::ResourceGradeUnavailable)?;
            candidates.push(NormalizationCandidate {
                output: group.output,
                key: clone_copy_slice(&group.key)?,
                proofs,
                selected: Some((
                    index,
                    CheckedGradeRoot {
                        root: selected_grade.root,
                        key: clone_copy_slice(&selected_grade.key)?,
                    },
                    graded,
                )),
            });
        }
    }
    Ok(candidates)
}

fn clone_completed_action_branch(
    source: &CompletedActionBranch,
) -> Result<CompletedActionBranch, SemanticMatchUndetermined> {
    Ok(CompletedActionBranch {
        rule: source.rule,
        output: source.output,
        grade: source
            .grade
            .as_ref()
            .map(|grade| {
                Ok(CheckedGradeRoot {
                    root: grade.root,
                    key: clone_copy_slice(&grade.key)?,
                })
            })
            .transpose()?,
        grade_trace: source
            .grade_trace
            .as_ref()
            .map(clone_grade_trace)
            .transpose()?,
        substitution: clone_copy_slice(&source.substitution)?,
        premises: clone_premise_receipts(&source.premises)?,
        normalization_hops: clone_normalization_hops(&source.normalization_hops)?,
    })
}

fn clone_normalization_step_receipt(
    proof: &SemanticNormalizationStepReceiptV1,
) -> Result<SemanticNormalizationStepReceiptV1, SemanticMatchUndetermined> {
    Ok(SemanticNormalizationStepReceiptV1 {
        rule: proof.rule,
        before: clone_copy_slice(&proof.before)?,
        after: clone_copy_slice(&proof.after)?,
        premises: clone_premise_receipts(&proof.premises)?,
    })
}

fn clone_grade_trace(
    source: &CheckedGradeTraceV2,
) -> Result<CheckedGradeTraceV2, SemanticMatchUndetermined> {
    let mut hops = Vec::new();
    hops.try_reserve_exact(source.hops.len())
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    for hop in &source.hops {
        let mut proofs = Vec::new();
        proofs
            .try_reserve_exact(hop.exhaustive_proofs.len())
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        for proof in &hop.exhaustive_proofs {
            proofs.push(SemanticGradedNormalizationProofReceiptV2 {
                proof: clone_normalization_step_receipt(&proof.proof)?,
                grade: clone_copy_slice(&proof.grade)?,
            });
        }
        hops.push(SemanticGradedNormalizationHopReceiptV2 {
            before: clone_copy_slice(&hop.before)?,
            after: clone_copy_slice(&hop.after)?,
            exhaustive_proofs: proofs,
            selected_proof: hop.selected_proof,
            charged_work: hop.charged_work,
        });
    }
    Ok(CheckedGradeTraceV2 {
        entry_grade: clone_copy_slice(&source.entry_grade)?,
        hops,
    })
}

fn compose_checked_grade_roots<C: FnMut() -> bool>(
    cost: VerifiedCostImageV1<'_>,
    left: &CheckedGradeRoot,
    right: &CheckedGradeRoot,
    egraph: &mut EGraph<FramedSemanticOperator>,
    work: &mut u64,
    limits: SemanticTransitionLimits,
    is_cancelled: &mut C,
) -> Result<CheckedGradeRoot, SemanticMatchUndetermined> {
    charge_work(work, limits.work, is_cancelled)?;
    let mut children = Vec::new();
    children
        .try_reserve_exact(2)
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    children.push(egraph.find(left.root));
    children.push(egraph.find(right.root));
    let operator = TheoryImageOperatorV1::Constructor(cost.product_constructor());
    let root = egraph
        .try_add_with_budget(ENode::new(theory_operator_to_machine(&operator), children))
        .ok_or(SemanticMatchUndetermined::EGraphNodeBudgetExhausted)?;
    let root = egraph.find(root);
    let key = exact_ground_key(
        egraph,
        root,
        work,
        GroundKeyLimits {
            work: limits.work,
            nodes: limits.output_nodes,
            bytes: limits.output_bytes,
            limit_reason: SemanticMatchUndetermined::OutputLimitExceeded,
        },
        is_cancelled,
    )?;
    Ok(CheckedGradeRoot {
        root,
        key: clone_copy_slice(key.as_bytes())?,
    })
}

fn clone_normalization_hops(
    source: &[SemanticNormalizationHopReceiptV1],
) -> Result<Vec<SemanticNormalizationHopReceiptV1>, SemanticMatchUndetermined> {
    let mut hops = Vec::new();
    hops.try_reserve_exact(source.len())
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    for hop in source {
        let mut proofs = Vec::new();
        proofs
            .try_reserve_exact(hop.exhaustive_proofs.len())
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        for proof in &hop.exhaustive_proofs {
            proofs.push(clone_normalization_step_receipt(proof)?);
        }
        hops.push(SemanticNormalizationHopReceiptV1 {
            before: clone_copy_slice(&hop.before)?,
            after: clone_copy_slice(&hop.after)?,
            exhaustive_proofs: proofs,
            charged_work: hop.charged_work,
        });
    }
    Ok(hops)
}

fn clone_private_normalization_branch(
    source: &PrivateNormalizationBranch,
) -> Result<PrivateNormalizationBranch, SemanticMatchUndetermined> {
    let mut seen = Vec::new();
    seen.try_reserve_exact(source.seen.len())
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    for key in &source.seen {
        seen.push(clone_copy_slice(key)?);
    }
    Ok(PrivateNormalizationBranch {
        entry: clone_completed_action_branch(&source.entry)?,
        current: source.current,
        current_key: clone_copy_slice(&source.current_key)?,
        seen,
        hops: clone_normalization_hops(&source.hops)?,
    })
}

fn add_matcher_stats(target: &mut SetAutomatonStats, source: SetAutomatonStats) -> Result<(), ()> {
    target.root_classes = target
        .root_classes
        .checked_add(source.root_classes)
        .ok_or(())?;
    target.root_nodes = target.root_nodes.checked_add(source.root_nodes).ok_or(())?;
    target.application_roots = target
        .application_roots
        .checked_add(source.application_roots)
        .ok_or(())?;
    target.candidate_evaluations = target
        .candidate_evaluations
        .checked_add(source.candidate_evaluations)
        .ok_or(())?;
    target.state_evaluations = target
        .state_evaluations
        .checked_add(source.state_evaluations)
        .ok_or(())?;
    target.state_cache_hits = target
        .state_cache_hits
        .checked_add(source.state_cache_hits)
        .ok_or(())?;
    Ok(())
}

fn absorb_matcher_accounting(
    work: &mut u64,
    work_limit: u64,
    stats: &mut SetAutomatonStats,
    added_work: u64,
    added_stats: SetAutomatonStats,
) -> Result<(), SemanticMatchUndetermined> {
    let total = work
        .checked_add(added_work)
        .filter(|total| *total <= work_limit)
        .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
    *work = total;
    // A diagnostic overflow must not erase an already-completed child's work.
    add_matcher_stats(stats, added_stats)
        .map_err(|()| SemanticMatchUndetermined::InvalidImageEvidence)
}

fn semantic_stop_reason(reason: SetAutomatonSearchStop) -> SemanticMatchUndetermined {
    match reason {
        SetAutomatonSearchStop::WorkBudgetExhausted => {
            SemanticMatchUndetermined::WorkBudgetExhausted
        },
        SetAutomatonSearchStop::Cancelled => SemanticMatchUndetermined::Cancelled,
        SetAutomatonSearchStop::AllocationFailed => SemanticMatchUndetermined::AllocationFailed,
    }
}

fn project_automaton_substitution<C>(
    slot_variables: &[TheoryVariableId],
    matched: &Subst,
    egraph: &EGraph<FramedSemanticOperator>,
    work: &mut u64,
    work_limit: u64,
    is_cancelled: &mut C,
) -> Result<BTreeMap<TheoryVariableId, EClassId>, SemanticMatchUndetermined>
where
    C: FnMut() -> bool,
{
    let mut substitution = BTreeMap::new();
    for variable in slot_variables {
        charge_work(work, work_limit, is_cancelled)?;
        let name = format!("v{}", variable.0);
        let value = matched
            .get(&name)
            .copied()
            .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
        if substitution.insert(*variable, egraph.find(value)).is_some() {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        }
    }
    Ok(substitution)
}

fn charge_work<C>(
    work: &mut u64,
    limit: u64,
    is_cancelled: &mut C,
) -> Result<(), SemanticMatchUndetermined>
where
    C: FnMut() -> bool,
{
    if is_cancelled() {
        return Err(SemanticMatchUndetermined::Cancelled);
    }
    if *work == limit {
        return Err(SemanticMatchUndetermined::WorkBudgetExhausted);
    }
    *work += 1;
    Ok(())
}

fn absorb_reported_work(
    work: &mut u64,
    limit: u64,
    reported: u64,
) -> Result<(), SemanticMatchUndetermined> {
    *work = work
        .checked_add(reported)
        .filter(|total| *total <= limit)
        .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
    Ok(())
}

pub(crate) fn charge_work_units<C>(
    work: &mut u64,
    limit: u64,
    units: usize,
    is_cancelled: &mut C,
) -> Result<(), SemanticMatchUndetermined>
where
    C: FnMut() -> bool,
{
    if is_cancelled() {
        return Err(SemanticMatchUndetermined::Cancelled);
    }
    let units = u64::try_from(units).map_err(|_| SemanticMatchUndetermined::WorkBudgetExhausted)?;
    *work = work
        .checked_add(units)
        .filter(|total| *total <= limit)
        .ok_or(SemanticMatchUndetermined::WorkBudgetExhausted)?;
    Ok(())
}

#[derive(Clone, Copy)]
struct IntrinsicInput {
    variable: TheoryVariableId,
    sort: TheorySortId,
    value: EClassId,
}

struct ProvenIntrinsic {
    bindings: Vec<(TheoryVariableId, EClassId)>,
    receipt: SemanticIntrinsicReceiptV1,
}

/// An exact native value borrowed from the existing theory-machine encoding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RuntimeLiteralRef<'a> {
    String(&'a str),
    Integer(i128),
    BigInt(&'a [u8]),
    BigRat {
        numerator: &'a [u8],
        denominator: &'a [u8],
    },
    FixedPoint {
        unscaled: &'a [u8],
        scale: u32,
    },
    Boolean(bool),
    /// An exact byte string.
    Bytes(&'a [u8]),
    /// The bits of a binary64 value, so every NaN payload stays distinct.
    FloatBits(u64),
    Unit,
}

/// One local positional/native observation, without choosing among e-nodes or
/// materializing a subtree. Child coordinates retain order and multiplicity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TheoryPositionalNativeView<'a> {
    Constructor {
        signature: &'a TheoryConstructorImageV1,
        children: &'a [EClassId],
    },
    Literal {
        sort: TheorySortId,
        value: RuntimeLiteralRef<'a>,
    },
    /// A List, Bag, Set or Map node. Its children are the entries in node
    /// order; a Map entry is a pair child with a [`Self::Product`] view.
    Collection {
        sort: TheorySortId,
        element: TheorySortId,
        kind: CollectionKind,
        children: &'a [EClassId],
    },
    /// A product node with one child per factor, in factor order.
    Product {
        sort: TheorySortId,
        children: &'a [EClassId],
    },
}

/// Borrow a checked local view using the kernel's existing operator decoders.
///
/// The image must be the caller's admitted installed image. This checks root
/// validity, a sole representative, the expected sort, exact operator framing
/// and the supported head's signature. It does not validate descendants or
/// certify a transition receipt. Inverse FLT reconstruction must retain a borrow
/// of the original [`ProvenSemanticTransitions`] and validate each occurrence;
/// an arbitrary graph passing this local check is not a published result.
///
/// `Ok(None)` means no supported positional/native view was established. It
/// includes unsupported forms and some malformed literal forms; it is neither
/// successful admission nor complete semantic refutation. Failures and resource
/// exhaustion must not be converted into an empty successful result.
///
/// Work is cumulative: one node unit, every constructor, collection and product
/// child, and every payload byte of a String, Bytes, BigInt, BigRat or
/// FixedPoint literal (String bytes before UTF-8 validation). A PathMap node
/// has no view. No allocation or child-ID traversal
/// occurs here. The public entry rejects overdrawn counters before invoking the
/// private one-unit helper, whose callers otherwise maintain that invariant.
pub fn theory_positional_native_view<'a, C>(
    image: &'a TheorySemanticImageV1,
    egraph: &'a EGraph<FramedSemanticOperator>,
    class: EClassId,
    expected_sort: TheorySortId,
    work: &mut u64,
    work_limit: u64,
    is_cancelled: &mut C,
) -> Result<Option<TheoryPositionalNativeView<'a>>, SemanticMatchUndetermined>
where
    C: FnMut() -> bool,
{
    if *work > work_limit {
        return Err(SemanticMatchUndetermined::WorkBudgetExhausted);
    }
    charge_work(work, work_limit, is_cancelled)?;
    let class = egraph
        .try_find(class)
        .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
    let [node] = egraph.nodes(class) else {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    };
    runtime_sort_kind(image, expected_sort)?;
    let exact = exact_theory_operator_bytes(&node.op)
        .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
    let (&tag, payload) = exact
        .split_first()
        .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
    match tag {
        0 => {
            charge_work_units(work, work_limit, node.children.len(), is_cancelled)?;
            let signature =
                runtime_constructor_signature(image, expected_sort, payload, node.children.len())?;
            Ok(Some(TheoryPositionalNativeView::Constructor {
                signature,
                children: &node.children,
            }))
        },
        5 => Ok(runtime_node_literal_ref(
            image,
            node,
            expected_sort,
            work,
            work_limit,
            is_cancelled,
        )?
        .map(|value| TheoryPositionalNativeView::Literal { sort: expected_sort, value })),
        // The stored-field decoder reads the collection and product heads; the
        // view adds only its checks against the expected sort.
        3 | 4 => match StoredFieldHead::decode(&node.op, node.children.len()) {
            Some(StoredFieldHead::Collection { sort, element, kind }) => {
                let TheorySortKindImageV1::Collection {
                    kind: declared_kind,
                    key,
                    element: declared_element,
                } = runtime_sort_kind(image, expected_sort)?
                else {
                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                };
                if sort != expected_sort || *declared_kind != kind || *declared_element != element {
                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                }
                match (kind, key) {
                    (CollectionKind::Bag | CollectionKind::Set | CollectionKind::List, None) => {},
                    (CollectionKind::Map, Some(_)) => {
                        runtime_keyed_collection_sorts(image, sort, kind, element)?;
                    },
                    // The first child of a PathMap node is its mode marker, so
                    // the children are not the entries.
                    (CollectionKind::PathMap, Some(_)) => return Ok(None),
                    _ => return Err(SemanticMatchUndetermined::InvalidImageEvidence),
                }
                charge_work_units(work, work_limit, node.children.len(), is_cancelled)?;
                Ok(Some(TheoryPositionalNativeView::Collection {
                    sort,
                    element,
                    kind,
                    children: &node.children,
                }))
            },
            Some(StoredFieldHead::Product { sort }) => {
                let TheorySortKindImageV1::Product { factors } =
                    runtime_sort_kind(image, expected_sort)?
                else {
                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                };
                if sort != expected_sort || factors.len() != node.children.len() {
                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                }
                charge_work_units(work, work_limit, node.children.len(), is_cancelled)?;
                Ok(Some(TheoryPositionalNativeView::Product { sort, children: &node.children }))
            },
            // A malformed head of tag 3 or 4 is invalid evidence.
            _ => Err(SemanticMatchUndetermined::InvalidImageEvidence),
        },
        _ => Ok(None),
    }
}

fn rule_variable(
    rule: &TheoryRuleProgramV1,
    variable: TheoryVariableId,
) -> Result<&mettail_grammar_core::TheoryImageVariableV1, SemanticMatchUndetermined> {
    rule.variables
        .get(variable.0 as usize)
        .filter(|declaration| declaration.id == variable)
        .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)
}

fn runtime_literal_ref<'a, C>(
    image: &TheorySemanticImageV1,
    egraph: &'a EGraph<FramedSemanticOperator>,
    value: EClassId,
    expected_sort: TheorySortId,
    work: &mut u64,
    work_limit: u64,
    is_cancelled: &mut C,
) -> Result<Option<RuntimeLiteralRef<'a>>, SemanticMatchUndetermined>
where
    C: FnMut() -> bool,
{
    charge_work(work, work_limit, is_cancelled)?;
    let value = egraph.find(value);
    let [node] = egraph.nodes(value) else {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    };
    runtime_node_literal_ref(image, node, expected_sort, work, work_limit, is_cancelled)
}

/// Shared node body; the caller already charged the node lookup. Keep the
/// child/nonliteral refusals before literal-sort validation, and charge String
/// bytes before UTF-8 validation, preserving existing intrinsic observations.
fn runtime_node_literal_ref<'a, C>(
    image: &TheorySemanticImageV1,
    node: &'a ENode<FramedSemanticOperator>,
    expected_sort: TheorySortId,
    work: &mut u64,
    work_limit: u64,
    is_cancelled: &mut C,
) -> Result<Option<RuntimeLiteralRef<'a>>, SemanticMatchUndetermined>
where
    C: FnMut() -> bool,
{
    if !node.children.is_empty() {
        return Ok(None);
    }
    let exact = exact_theory_operator_bytes(&node.op)
        .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
    if exact.first() != Some(&5) {
        return Ok(None);
    }
    if exact.len() < 6 || TheorySortId(read_u32(&exact[1..5])) != expected_sort {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    }
    let TheorySortKindImageV1::Syntax { literal: Some(carrier) } =
        runtime_sort_kind(image, expected_sort)?
    else {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    };
    runtime_literal_payload_ref(&exact[5..], carrier, work, work_limit, is_cancelled)
}

fn runtime_literal_payload_ref<'a, C: FnMut() -> bool>(
    exact: &'a [u8],
    carrier: &TheoryLiteralCarrierV1,
    work: &mut u64,
    work_limit: u64,
    is_cancelled: &mut C,
) -> Result<Option<RuntimeLiteralRef<'a>>, SemanticMatchUndetermined> {
    let (&tag, payload) = exact
        .split_first()
        .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
    match (tag, carrier) {
        (0, TheoryLiteralCarrierV1::String) => {
            if payload.len() < 8 {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            }
            let mut length = [0u8; 8];
            length.copy_from_slice(&payload[..8]);
            let length = usize::try_from(u64::from_le_bytes(length))
                .map_err(|_| SemanticMatchUndetermined::InvalidImageEvidence)?;
            let bytes = payload
                .get(8..)
                .filter(|bytes| bytes.len() == length)
                .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
            charge_work_units(work, work_limit, bytes.len(), is_cancelled)?;
            let text = std::str::from_utf8(bytes)
                .map_err(|_| SemanticMatchUndetermined::InvalidImageEvidence)?;
            Ok(Some(RuntimeLiteralRef::String(text)))
        },
        (2, TheoryLiteralCarrierV1::Integer) if payload.len() == 16 => {
            let mut bytes = [0u8; 16];
            bytes.copy_from_slice(payload);
            Ok(Some(RuntimeLiteralRef::Integer(i128::from_le_bytes(bytes))))
        },
        (6, TheoryLiteralCarrierV1::Integer) => {
            let (bytes, rest) = read_framed_literal_bytes(payload)
                .filter(|(_, rest)| rest.is_empty())
                .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
            if !mettail_grammar_core::is_canonical_signed_big_endian(bytes) {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            }
            charge_work_units(work, work_limit, bytes.len(), is_cancelled)?;
            Ok(Some(RuntimeLiteralRef::BigInt(bytes)))
        },
        (7, TheoryLiteralCarrierV1::Rational) => {
            let (numerator, rest) = read_framed_literal_bytes(payload)
                .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
            let (denominator, tail) = read_framed_literal_bytes(rest)
                .filter(|(_, tail)| tail.is_empty())
                .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
            charge_work_units(
                work,
                work_limit,
                numerator.len().saturating_add(denominator.len()),
                is_cancelled,
            )?;
            if !mettail_grammar_core::is_canonical_big_rational(numerator, denominator) {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            }
            Ok(Some(RuntimeLiteralRef::BigRat { numerator, denominator }))
        },
        (8, TheoryLiteralCarrierV1::FixedPoint) => {
            let (unscaled, rest) = read_framed_literal_bytes(payload)
                .filter(|(_, rest)| rest.len() == 4)
                .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
            if !mettail_grammar_core::is_canonical_signed_big_endian(unscaled) {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            }
            charge_work_units(work, work_limit, unscaled.len(), is_cancelled)?;
            Ok(Some(RuntimeLiteralRef::FixedPoint { unscaled, scale: read_u32(rest) }))
        },
        (4, TheoryLiteralCarrierV1::Boolean) if matches!(payload, [0] | [1]) => {
            Ok(Some(RuntimeLiteralRef::Boolean(payload[0] == 1)))
        },
        (1, TheoryLiteralCarrierV1::Bytes) => {
            let (bytes, _) = read_framed_literal_bytes(payload)
                .filter(|(_, rest)| rest.is_empty())
                .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
            charge_work_units(work, work_limit, bytes.len(), is_cancelled)?;
            Ok(Some(RuntimeLiteralRef::Bytes(bytes)))
        },
        (3, TheoryLiteralCarrierV1::Float) => match <[u8; 8]>::try_from(payload) {
            Ok(bits) => Ok(Some(RuntimeLiteralRef::FloatBits(u64::from_le_bytes(bits)))),
            Err(_) => Ok(None),
        },
        (5, TheoryLiteralCarrierV1::Unit) if payload.is_empty() => {
            Ok(Some(RuntimeLiteralRef::Unit))
        },
        _ => Ok(None),
    }
}

fn add_intrinsic_literal(
    image: &TheorySemanticImageV1,
    egraph: &mut EGraph<FramedSemanticOperator>,
    sort: TheorySortId,
    value: TheoryLiteralV1,
) -> Result<EClassId, SemanticMatchUndetermined> {
    let operator = TheoryImageOperatorV1::Literal { sort, value };
    let signature = runtime_operator_signature(image, &operator, None)?;
    if signature.result != sort {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    }
    egraph
        .try_add_with_budget(ENode::leaf(theory_operator_to_machine(&operator)))
        .map(|value| egraph.find(value))
        .ok_or(SemanticMatchUndetermined::EGraphNodeBudgetExhausted)
}

fn intrinsic_variables(
    intrinsic: &TheoryImageIntrinsicV1,
) -> Result<(Vec<TheoryVariableId>, Vec<TheoryVariableId>), SemanticMatchUndetermined> {
    let (input_capacity, output_capacity) = match intrinsic {
        TheoryImageIntrinsicV1::ExactTermEq { .. }
        | TheoryImageIntrinsicV1::Utf8AtEnd { .. }
        | TheoryImageIntrinsicV1::CheckedNatAdd { .. } => (2, 1),
        TheoryImageIntrinsicV1::Utf8ScalarAt { .. } => (2, 2),
        TheoryImageIntrinsicV1::Utf8Slice { .. } => (3, 1),
        TheoryImageIntrinsicV1::Utf8ConcatMany { .. } => (1, 1),
    };
    let mut inputs = Vec::new();
    let mut outputs = Vec::new();
    inputs
        .try_reserve_exact(input_capacity)
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    outputs
        .try_reserve_exact(output_capacity)
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    match intrinsic {
        TheoryImageIntrinsicV1::ExactTermEq { left, right, output }
        | TheoryImageIntrinsicV1::CheckedNatAdd { left, right, output } => {
            inputs.extend([*left, *right]);
            outputs.push(*output);
        },
        TheoryImageIntrinsicV1::Utf8AtEnd { text, cursor, output } => {
            inputs.extend([*text, *cursor]);
            outputs.push(*output);
        },
        TheoryImageIntrinsicV1::Utf8ScalarAt { text, cursor, scalar, next_cursor } => {
            inputs.extend([*text, *cursor]);
            outputs.extend([*scalar, *next_cursor]);
        },
        TheoryImageIntrinsicV1::Utf8Slice { text, start, end, output } => {
            inputs.extend([*text, *start, *end]);
            outputs.push(*output);
        },
        TheoryImageIntrinsicV1::Utf8ConcatMany { pieces, output } => {
            inputs.push(*pieces);
            outputs.push(*output);
        },
    }
    Ok((inputs, outputs))
}

fn intrinsic_opcode(intrinsic: &TheoryImageIntrinsicV1) -> SemanticIntrinsicOpcodeV1 {
    match intrinsic {
        TheoryImageIntrinsicV1::ExactTermEq { .. } => SemanticIntrinsicOpcodeV1::ExactTermEq,
        TheoryImageIntrinsicV1::Utf8AtEnd { .. } => SemanticIntrinsicOpcodeV1::Utf8AtEnd,
        TheoryImageIntrinsicV1::Utf8ScalarAt { .. } => SemanticIntrinsicOpcodeV1::Utf8ScalarAt,
        TheoryImageIntrinsicV1::Utf8Slice { .. } => SemanticIntrinsicOpcodeV1::Utf8Slice,
        TheoryImageIntrinsicV1::CheckedNatAdd { .. } => SemanticIntrinsicOpcodeV1::CheckedNatAdd,
        TheoryImageIntrinsicV1::Utf8ConcatMany { .. } => SemanticIntrinsicOpcodeV1::Utf8ConcatMany,
    }
}

fn exact_intrinsic_keys<C>(
    egraph: &EGraph<FramedSemanticOperator>,
    values: &[EClassId],
    work: &mut u64,
    limits: GroundKeyLimits,
    is_cancelled: &mut C,
) -> Result<Vec<Vec<u8>>, SemanticMatchUndetermined>
where
    C: FnMut() -> bool,
{
    let mut keys = Vec::new();
    keys.try_reserve_exact(values.len())
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    for value in values {
        let key = exact_ground_key(egraph, *value, work, limits, is_cancelled)?;
        keys.push(clone_copy_slice(key.as_bytes())?);
    }
    Ok(keys)
}

fn execute_intrinsic<C>(
    image: &TheorySemanticImageV1,
    rule: &TheoryRuleProgramV1,
    intrinsic: &TheoryImageIntrinsicV1,
    substitution: &ActionSubstitution,
    egraph: &mut EGraph<FramedSemanticOperator>,
    work: &mut u64,
    limits: SemanticTransitionLimits,
    is_cancelled: &mut C,
) -> Result<Option<ProvenIntrinsic>, SemanticMatchUndetermined>
where
    C: FnMut() -> bool,
{
    let intrinsic_work_start = *work;
    charge_work(work, limits.work, is_cancelled)?;
    let (input_variables, output_variables) = intrinsic_variables(intrinsic)?;
    let mut inputs = Vec::new();
    inputs
        .try_reserve_exact(input_variables.len())
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    for variable in &input_variables {
        let declaration = rule_variable(rule, *variable)?;
        let value = action_lookup(substitution, *variable)
            .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
        inputs.push(IntrinsicInput {
            variable: *variable,
            sort: declaration.sort,
            value: egraph.find(value),
        });
    }
    for variable in &output_variables {
        let declaration = rule_variable(rule, *variable)?;
        if declaration.role != mettail_grammar_core::TheoryVariableRoleV1::Derived
            || action_lookup(substitution, *variable).is_some()
        {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        }
    }
    if inputs
        .iter()
        .zip(&input_variables)
        .any(|(input, variable)| input.variable != *variable)
    {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    }
    let mut input_classes = Vec::new();
    input_classes
        .try_reserve_exact(inputs.len())
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    input_classes.extend(inputs.iter().map(|input| input.value));
    let input_keys = exact_intrinsic_keys(
        egraph,
        &input_classes,
        work,
        GroundKeyLimits {
            work: limits.work,
            nodes: limits.term_nodes,
            bytes: limits.term_bytes,
            limit_reason: SemanticMatchUndetermined::InputLimitExceeded,
        },
        is_cancelled,
    )?;

    let mut bindings = Vec::new();
    bindings
        .try_reserve_exact(output_variables.len())
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    match intrinsic {
        TheoryImageIntrinsicV1::ExactTermEq { output, .. } => {
            if inputs.len() != 2 || inputs[0].sort != inputs[1].sort {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            }
            let sort = rule_variable(rule, *output)?.sort;
            let value = add_intrinsic_literal(
                image,
                egraph,
                sort,
                TheoryLiteralV1::Boolean(input_keys[0] == input_keys[1]),
            )?;
            bindings.push((*output, value));
        },
        TheoryImageIntrinsicV1::Utf8AtEnd { output, .. } => {
            let [text_input, cursor_input] = inputs.as_slice() else {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            };
            let Some(RuntimeLiteralRef::String(text)) = runtime_literal_ref(
                image,
                egraph,
                text_input.value,
                text_input.sort,
                work,
                limits.work,
                is_cancelled,
            )?
            else {
                return Ok(None);
            };
            let Some(RuntimeLiteralRef::Integer(cursor)) = runtime_literal_ref(
                image,
                egraph,
                cursor_input.value,
                cursor_input.sort,
                work,
                limits.work,
                is_cancelled,
            )?
            else {
                return Ok(None);
            };
            let at_end = usize::try_from(cursor).ok() == Some(text.len());
            let sort = rule_variable(rule, *output)?.sort;
            let value =
                add_intrinsic_literal(image, egraph, sort, TheoryLiteralV1::Boolean(at_end))?;
            bindings.push((*output, value));
        },
        TheoryImageIntrinsicV1::Utf8ScalarAt { scalar, next_cursor, .. } => {
            let [text_input, cursor_input] = inputs.as_slice() else {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            };
            let Some(RuntimeLiteralRef::String(text)) = runtime_literal_ref(
                image,
                egraph,
                text_input.value,
                text_input.sort,
                work,
                limits.work,
                is_cancelled,
            )?
            else {
                return Ok(None);
            };
            let Some(RuntimeLiteralRef::Integer(cursor)) = runtime_literal_ref(
                image,
                egraph,
                cursor_input.value,
                cursor_input.sort,
                work,
                limits.work,
                is_cancelled,
            )?
            else {
                return Ok(None);
            };
            let Ok(cursor) = usize::try_from(cursor) else {
                return Ok(None);
            };
            if cursor >= text.len() || !text.is_char_boundary(cursor) {
                return Ok(None);
            }
            let Some(character) = text[cursor..].chars().next() else {
                return Ok(None);
            };
            let next = cursor
                .checked_add(character.len_utf8())
                .ok_or(SemanticMatchUndetermined::OutputLimitExceeded)?;
            charge_work_units(work, limits.work, character.len_utf8(), is_cancelled)?;
            let mut scalar_text = String::new();
            scalar_text
                .try_reserve_exact(character.len_utf8())
                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
            scalar_text.push(character);
            let scalar_sort = rule_variable(rule, *scalar)?.sort;
            let scalar_value = add_intrinsic_literal(
                image,
                egraph,
                scalar_sort,
                TheoryLiteralV1::String(scalar_text),
            )?;
            let cursor_sort = rule_variable(rule, *next_cursor)?.sort;
            let next =
                i128::try_from(next).map_err(|_| SemanticMatchUndetermined::OutputLimitExceeded)?;
            let cursor_value =
                add_intrinsic_literal(image, egraph, cursor_sort, TheoryLiteralV1::Integer(next))?;
            bindings.extend([(*scalar, scalar_value), (*next_cursor, cursor_value)]);
        },
        TheoryImageIntrinsicV1::Utf8Slice { output, .. } => {
            let [text_input, start_input, end_input] = inputs.as_slice() else {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            };
            let Some(RuntimeLiteralRef::String(text)) = runtime_literal_ref(
                image,
                egraph,
                text_input.value,
                text_input.sort,
                work,
                limits.work,
                is_cancelled,
            )?
            else {
                return Ok(None);
            };
            let Some(RuntimeLiteralRef::Integer(start)) = runtime_literal_ref(
                image,
                egraph,
                start_input.value,
                start_input.sort,
                work,
                limits.work,
                is_cancelled,
            )?
            else {
                return Ok(None);
            };
            let Some(RuntimeLiteralRef::Integer(end)) = runtime_literal_ref(
                image,
                egraph,
                end_input.value,
                end_input.sort,
                work,
                limits.work,
                is_cancelled,
            )?
            else {
                return Ok(None);
            };
            let (Ok(start), Ok(end)) = (usize::try_from(start), usize::try_from(end)) else {
                return Ok(None);
            };
            if start > end
                || end > text.len()
                || !text.is_char_boundary(start)
                || !text.is_char_boundary(end)
            {
                return Ok(None);
            }
            let output_length = end - start;
            if output_length > limits.output_bytes {
                return Err(SemanticMatchUndetermined::OutputLimitExceeded);
            }
            charge_work_units(work, limits.work, output_length, is_cancelled)?;
            let mut sliced = String::new();
            sliced
                .try_reserve_exact(output_length)
                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
            sliced.push_str(&text[start..end]);
            let sort = rule_variable(rule, *output)?.sort;
            let value =
                add_intrinsic_literal(image, egraph, sort, TheoryLiteralV1::String(sliced))?;
            bindings.push((*output, value));
        },
        TheoryImageIntrinsicV1::CheckedNatAdd { output, .. } => {
            let [left_input, right_input] = inputs.as_slice() else {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            };
            let Some(RuntimeLiteralRef::Integer(left)) = runtime_literal_ref(
                image,
                egraph,
                left_input.value,
                left_input.sort,
                work,
                limits.work,
                is_cancelled,
            )?
            else {
                return Ok(None);
            };
            let Some(RuntimeLiteralRef::Integer(right)) = runtime_literal_ref(
                image,
                egraph,
                right_input.value,
                right_input.sort,
                work,
                limits.work,
                is_cancelled,
            )?
            else {
                return Ok(None);
            };
            if left < 0 || right < 0 {
                return Ok(None);
            }
            let Some(sum) = left.checked_add(right) else {
                return Ok(None);
            };
            let sort = rule_variable(rule, *output)?.sort;
            let value = add_intrinsic_literal(image, egraph, sort, TheoryLiteralV1::Integer(sum))?;
            bindings.push((*output, value));
        },
        TheoryImageIntrinsicV1::Utf8ConcatMany { output, .. } => {
            let [pieces_input] = inputs.as_slice() else {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            };
            let TheorySortKindImageV1::Collection {
                kind: CollectionKind::List,
                key: None,
                element,
            } = runtime_sort_kind(image, pieces_input.sort)?
            else {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            };
            let (element_sort, elements) = match concrete_collection_elements(
                image,
                egraph,
                pieces_input.value,
                pieces_input.sort,
                work,
                limits.work,
                is_cancelled,
            ) {
                Ok(elements) => elements,
                Err(SemanticMatchUndetermined::PremiseEvaluationUnavailable) => return Ok(None),
                Err(reason) => return Err(reason),
            };
            if element_sort != *element {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            }
            let mut pieces = Vec::new();
            pieces
                .try_reserve_exact(elements.len())
                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
            let mut total = 0usize;
            for element in elements {
                let Some(RuntimeLiteralRef::String(piece)) = runtime_literal_ref(
                    image,
                    egraph,
                    element,
                    element_sort,
                    work,
                    limits.work,
                    is_cancelled,
                )?
                else {
                    return Ok(None);
                };
                total = total
                    .checked_add(piece.len())
                    .filter(|total| *total <= limits.output_bytes)
                    .ok_or(SemanticMatchUndetermined::OutputLimitExceeded)?;
                pieces.push(piece);
            }
            charge_work_units(work, limits.work, total, is_cancelled)?;
            let mut concatenated = String::new();
            concatenated
                .try_reserve_exact(total)
                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
            for piece in pieces {
                concatenated.push_str(piece);
            }
            let sort = rule_variable(rule, *output)?.sort;
            let value =
                add_intrinsic_literal(image, egraph, sort, TheoryLiteralV1::String(concatenated))?;
            bindings.push((*output, value));
        },
    }

    if bindings.len() != output_variables.len()
        || bindings
            .iter()
            .zip(&output_variables)
            .any(|((variable, _), expected)| variable != expected)
    {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    }
    let mut output_classes = Vec::new();
    output_classes
        .try_reserve_exact(bindings.len())
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    output_classes.extend(bindings.iter().map(|(_, value)| *value));
    let output_keys = exact_intrinsic_keys(
        egraph,
        &output_classes,
        work,
        GroundKeyLimits {
            work: limits.work,
            nodes: limits.output_nodes,
            bytes: limits.output_bytes,
            limit_reason: SemanticMatchUndetermined::OutputLimitExceeded,
        },
        is_cancelled,
    )?;
    let intrinsic_work = work
        .checked_sub(intrinsic_work_start)
        .filter(|work| *work > 0)
        .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
    Ok(Some(ProvenIntrinsic {
        bindings,
        receipt: SemanticIntrinsicReceiptV1 {
            opcode: intrinsic_opcode(intrinsic),
            inputs: input_keys,
            outputs: output_keys,
            work: intrinsic_work,
        },
    }))
}

fn freshness_holds<C>(
    egraph: &EGraph<FramedSemanticOperator>,
    needle: EClassId,
    target: EClassId,
    work: &mut u64,
    work_limit: u64,
    is_cancelled: &mut C,
) -> Result<bool, SemanticMatchUndetermined>
where
    C: FnMut() -> bool,
{
    let needle = egraph.find(needle);
    let mut pending = Vec::new();
    pending
        .try_reserve_exact(1)
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    pending.push(egraph.find(target));
    let mut visited = BTreeSet::new();
    while let Some(term) = pending.pop() {
        charge_work(work, work_limit, is_cancelled)?;
        let term = egraph.find(term);
        if term == needle {
            return Ok(false);
        }
        if !visited.insert(term) {
            continue;
        }
        let [node] = egraph.nodes(term) else {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        };
        // Batch MS3: a stored head or scalar binds no name, so the search
        // continues into its children.
        if scope_bridge::is_stored_field_operator(&node.op) {
            pending
                .try_reserve(node.children.len())
                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
            pending.extend(node.children.iter().rev().map(|child| egraph.find(*child)));
            continue;
        }
        let exact = exact_theory_operator_bytes(&node.op)
            .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
        if exact.first() == Some(&1) {
            if exact.len() != 5 || node.children.len() != 2 {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            }
            let binder = egraph.find(node.children[0]);
            if binder != needle {
                pending
                    .try_reserve(1)
                    .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                pending.push(egraph.find(node.children[1]));
            }
            continue;
        }
        pending
            .try_reserve(node.children.len())
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        pending.extend(node.children.iter().rev().map(|child| egraph.find(*child)));
    }
    Ok(true)
}

fn concrete_collection_elements<C>(
    image: &TheorySemanticImageV1,
    egraph: &EGraph<FramedSemanticOperator>,
    collection: EClassId,
    expected_sort: TheorySortId,
    work: &mut u64,
    work_limit: u64,
    is_cancelled: &mut C,
) -> Result<(TheorySortId, Vec<EClassId>), SemanticMatchUndetermined>
where
    C: FnMut() -> bool,
{
    charge_work(work, work_limit, is_cancelled)?;
    let TheorySortKindImageV1::Collection { kind, key, element } =
        runtime_sort_kind(image, expected_sort)?
    else {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    };
    let collection = egraph.find(collection);
    let [node] = egraph.nodes(collection) else {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    };
    let exact = exact_theory_operator_bytes(&node.op)
        .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
    if exact.first() != Some(&3) {
        return Err(SemanticMatchUndetermined::PremiseEvaluationUnavailable);
    }
    if exact.len() != 10
        || TheorySortId(read_u32(&exact[1..5])) != expected_sort
        || TheorySortId(read_u32(&exact[5..9])) != *element
        || decode_runtime_collection_kind(exact[9])? != *kind
    {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    }
    let (element_sort, children) = if *kind == CollectionKind::PathMap {
        let Some((&marker, entries)) = node.children.split_first() else {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        };
        let marker = egraph.find(marker);
        let [marker_node] = egraph.nodes(marker) else {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        };
        let mode = exact_theory_pathmap_mode(&marker_node.op, expected_sort)
            .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
        match mode {
            PathMapModeV1::NeutralEmpty if !entries.is_empty() => {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            },
            PathMapModeV1::NeutralEmpty | PathMapModeV1::Map => (*element, entries),
            PathMapModeV1::Set => {
                (key.ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?, entries)
            },
        }
    } else {
        (*element, node.children.as_slice())
    };
    let mut elements = Vec::new();
    elements
        .try_reserve_exact(children.len())
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    elements.extend(children.iter().map(|child| egraph.find(*child)));
    Ok((element_sort, elements))
}

fn construction_lookup<C>(
    environments: &[TermConstructionEnvironment],
    mut environment: Option<usize>,
    variable: TheoryVariableId,
    context: ConstructionLookupContext<'_, '_, '_, '_, C>,
) -> Result<EClassId, SemanticMatchUndetermined>
where
    C: FnMut() -> bool,
{
    let ConstructionLookupContext {
        substitution,
        egraph,
        work,
        work_limit,
        is_cancelled,
    } = context;
    while let Some(index) = environment {
        charge_work(work, work_limit, is_cancelled)?;
        let frame = environments
            .get(index)
            .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
        if let Some((_, class)) = frame.bindings.iter().find(|(name, _)| *name == variable) {
            return Ok(egraph.find(*class));
        }
        if frame.parent.is_some_and(|parent| parent >= index) {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        }
        environment = frame.parent;
    }
    action_lookup(substitution, variable)
        .map(|class| egraph.find(class))
        .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)
}

fn take_construction_values(
    values: &mut Vec<EClassId>,
    value_base: usize,
    expected: usize,
) -> Result<Vec<EClassId>, SemanticMatchUndetermined> {
    if value_base > values.len() || values.len() - value_base != expected {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    }
    Ok(values.split_off(value_base))
}

fn concrete_product_factors(
    image: &TheorySemanticImageV1,
    egraph: &EGraph<FramedSemanticOperator>,
    product: EClassId,
    product_sort: TheorySortId,
) -> Result<Vec<EClassId>, SemanticMatchUndetermined> {
    let TheorySortKindImageV1::Product { factors } = runtime_sort_kind(image, product_sort)? else {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    };
    let product = egraph.find(product);
    let [node] = egraph.nodes(product) else {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    };
    if node.op != theory_operator_to_machine(&TheoryImageOperatorV1::Product { sort: product_sort })
        || node.children.len() != factors.len()
    {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    }
    let mut values = Vec::new();
    values
        .try_reserve_exact(node.children.len())
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    values.extend(node.children.iter().map(|child| egraph.find(*child)));
    Ok(values)
}

fn collection_construction_operator(
    image: &TheorySemanticImageV1,
    sort: TheorySortId,
) -> Result<(TheoryImageOperatorV1, Option<PathMapModeV1>), SemanticMatchUndetermined> {
    let TheorySortKindImageV1::Collection { kind, element, .. } = runtime_sort_kind(image, sort)?
    else {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    };
    Ok((
        TheoryImageOperatorV1::Collection { sort, element: *element, kind: *kind },
        (*kind == CollectionKind::PathMap).then_some(PathMapModeV1::Map),
    ))
}

/// Construct a closed observation constant with exactly the same worker used
/// for rule outputs, then obtain the exact native ground key used by Eq.
/// No rewrite search, action execution, guards, or authority is involved.
pub(crate) fn closed_predicate_term_key<C: FnMut() -> bool>(
    image: &TheorySemanticImageV1,
    term: &crate::theory_image_compiler::CompiledClosedTheoryTerm,
    limits: SemanticInputLimits,
    work: &mut u64,
    is_cancelled: &mut C,
) -> Result<ContentKey, SemanticMatchUndetermined> {
    let mut egraph = EGraph::with_config(EGraphConfig { max_nodes: limits.nodes });
    let root = instantiate_rule_term(
        TermInstantiation {
            image,
            terms: &term.terms,
            variables: &term.variables,
            substitution: &Vec::new(),
            root: term.root,
            limits: TermConstructionLimits {
                work: limits.work,
                nodes: limits.nodes,
                bytes: limits.bytes,
            },
        },
        &mut egraph,
        work,
        is_cancelled,
    )?;
    exact_ground_key(
        &egraph,
        root,
        work,
        GroundKeyLimits {
            work: limits.work,
            nodes: limits.nodes,
            bytes: limits.bytes,
            limit_reason: SemanticMatchUndetermined::OutputLimitExceeded,
        },
        is_cancelled,
    )
}

fn instantiate_rule_term<C>(
    request: TermInstantiation<'_, '_, '_>,
    egraph: &mut EGraph<FramedSemanticOperator>,
    work: &mut u64,
    is_cancelled: &mut C,
) -> Result<EClassId, SemanticMatchUndetermined>
where
    C: FnMut() -> bool,
{
    let TermInstantiation {
        image,
        terms,
        variables,
        substitution,
        root,
        limits,
    } = request;
    let mut tasks = Vec::new();
    tasks
        .try_reserve_exact(1)
        .map_err(|_| SemanticMatchUndetermined::OutputLimitExceeded)?;
    tasks.push(TermConstructionTask::Evaluate { term: root, environment: None });
    let mut values = Vec::new();
    let mut environments = Vec::new();
    let mut local_binders = scope_bridge::LocalBinderAllocator::default();

    while let Some(task) = tasks.pop() {
        charge_work(work, limits.work, is_cancelled)?;
        match task {
            TermConstructionTask::Evaluate { term, environment } => {
                let node = terms
                    .get(term.0 as usize)
                    .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
                match &node.form {
                    TheoryImageTermFormV1::Slot(variable) => {
                        let value = construction_lookup(
                            &environments,
                            environment,
                            *variable,
                            ConstructionLookupContext {
                                substitution,
                                egraph: &mut *egraph,
                                work: &mut *work,
                                work_limit: limits.work,
                                is_cancelled: &mut *is_cancelled,
                            },
                        )?;
                        values
                            .try_reserve(1)
                            .map_err(|_| SemanticMatchUndetermined::OutputLimitExceeded)?;
                        values.push(value);
                    },
                    TheoryImageTermFormV1::Apply {
                        operator,
                        arguments,
                        slots,
                        remainder,
                        pathmap_mode,
                    } => {
                        // Batch MS3: a binder bound to an atom, or a right-side
                        // local binder, builds a stored scope.
                        if let TheoryImageOperatorV1::Abstraction { sort } = operator {
                            if *sort != node.sort {
                                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                            }
                            let construction = scope_bridge::prepare_abstraction(
                                scope_bridge::AbstractionRequest {
                                    image,
                                    function: *sort,
                                    slots,
                                    substitution,
                                    environment,
                                    limits,
                                },
                                &mut environments,
                                &mut local_binders,
                                egraph,
                                work,
                                is_cancelled,
                            )?;
                            if let scope_bridge::AbstractionConstruction::Scope {
                                atom,
                                environment: body_environment,
                            } = construction
                            {
                                let [body] = arguments.as_slice() else {
                                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                                };
                                tasks
                                    .try_reserve(2)
                                    .map_err(|_| SemanticMatchUndetermined::OutputLimitExceeded)?;
                                tasks.push(TermConstructionTask::FinishScope {
                                    sort: *sort,
                                    atom,
                                    value_base: values.len(),
                                });
                                tasks.push(TermConstructionTask::Evaluate {
                                    term: *body,
                                    environment: body_environment,
                                });
                                continue;
                            }
                        }
                        let signature = runtime_operator_signature(image, operator, *pathmap_mode)?;
                        if signature.result != node.sort {
                            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                        }
                        tasks
                            .try_reserve(arguments.len().saturating_add(1))
                            .map_err(|_| SemanticMatchUndetermined::OutputLimitExceeded)?;
                        tasks.push(TermConstructionTask::FinishApply {
                            operator: operator.clone(),
                            arguments: clone_copy_slice(arguments)?,
                            slots: clone_copy_slice(slots)?,
                            remainder: *remainder,
                            pathmap_mode: *pathmap_mode,
                            environment,
                            value_base: values.len(),
                        });
                        for argument in arguments.iter().rev() {
                            tasks.push(TermConstructionTask::Evaluate {
                                term: *argument,
                                environment,
                            });
                        }
                    },
                    TheoryImageTermFormV1::Map { sources, parameters, body } => {
                        if sources.is_empty() || parameters.is_empty() {
                            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                        }
                        if !matches!(
                            runtime_sort_kind(image, node.sort)?,
                            TheorySortKindImageV1::Collection { .. }
                        ) {
                            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                        }
                        tasks
                            .try_reserve(sources.len().saturating_add(1))
                            .map_err(|_| SemanticMatchUndetermined::OutputLimitExceeded)?;
                        tasks.push(TermConstructionTask::FinishMapSources {
                            target_sort: node.sort,
                            sources: clone_copy_slice(sources)?,
                            parameters: clone_copy_slice(parameters)?,
                            body: *body,
                            environment,
                            value_base: values.len(),
                        });
                        for source in sources.iter().rev() {
                            tasks.push(TermConstructionTask::Evaluate {
                                term: *source,
                                environment,
                            });
                        }
                    },
                }
            },
            TermConstructionTask::FinishApply {
                operator,
                arguments,
                slots,
                remainder,
                pathmap_mode,
                environment,
                value_base,
            } => {
                let argument_values =
                    take_construction_values(&mut values, value_base, arguments.len())?;
                let capacity = slots
                    .len()
                    .checked_add(argument_values.len())
                    .and_then(|count| count.checked_add(usize::from(remainder.is_some())))
                    .ok_or(SemanticMatchUndetermined::OutputLimitExceeded)?;
                let mut children = Vec::new();
                children
                    .try_reserve_exact(capacity)
                    .map_err(|_| SemanticMatchUndetermined::OutputLimitExceeded)?;
                for variable in &slots {
                    charge_work(work, limits.work, is_cancelled)?;
                    children.push(construction_lookup(
                        &environments,
                        environment,
                        *variable,
                        ConstructionLookupContext {
                            substitution,
                            egraph: &mut *egraph,
                            work: &mut *work,
                            work_limit: limits.work,
                            is_cancelled: &mut *is_cancelled,
                        },
                    )?);
                }
                for (argument, value) in arguments.iter().zip(argument_values) {
                    charge_work(work, limits.work, is_cancelled)?;
                    let argument_node = terms
                        .get(argument.0 as usize)
                        .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
                    let splice = matches!(operator, TheoryImageOperatorV1::Collection { .. })
                        && matches!(argument_node.form, TheoryImageTermFormV1::Map { .. });
                    if splice {
                        append_collection_remainder(egraph, &operator, value, &mut children)?;
                    } else {
                        children.push(value);
                    }
                }
                if let Some(remainder) = remainder {
                    charge_work(work, limits.work, is_cancelled)?;
                    let remainder = construction_lookup(
                        &environments,
                        environment,
                        remainder,
                        ConstructionLookupContext {
                            substitution,
                            egraph: &mut *egraph,
                            work: &mut *work,
                            work_limit: limits.work,
                            is_cancelled: &mut *is_cancelled,
                        },
                    )?;
                    append_collection_remainder(egraph, &operator, remainder, &mut children)?;
                }
                // Batch MS3: beta of an application whose function value is a
                // stored scope.
                if let TheoryImageOperatorV1::Substitution { function, .. } = &operator {
                    let applied = scope_bridge::apply_stored_scope(
                        scope_bridge::StoredApplication {
                            image,
                            function: *function,
                            children: &children,
                            limits,
                        },
                        egraph,
                        work,
                        is_cancelled,
                    )?;
                    if let Some(value) = applied {
                        values
                            .try_reserve(1)
                            .map_err(|_| SemanticMatchUndetermined::OutputLimitExceeded)?;
                        values.push(value);
                        continue;
                    }
                }
                canonicalize_collection_children(
                    CollectionCanonicalization {
                        image,
                        operator: &operator,
                        pathmap_mode,
                        limits,
                    },
                    egraph,
                    &mut children,
                    work,
                    is_cancelled,
                )?;
                let value = egraph
                    .try_add_with_budget(ENode::new(
                        theory_operator_to_machine(&operator),
                        children,
                    ))
                    .ok_or(SemanticMatchUndetermined::EGraphNodeBudgetExhausted)?;
                values
                    .try_reserve(1)
                    .map_err(|_| SemanticMatchUndetermined::OutputLimitExceeded)?;
                values.push(egraph.find(value));
            },
            TermConstructionTask::FinishMapSources {
                target_sort,
                sources,
                parameters,
                body,
                environment,
                value_base,
            } => {
                let source_values =
                    take_construction_values(&mut values, value_base, sources.len())?;
                let mut parameter_sorts = Vec::new();
                parameter_sorts
                    .try_reserve_exact(parameters.len())
                    .map_err(|_| SemanticMatchUndetermined::OutputLimitExceeded)?;
                for parameter in &parameters {
                    let declaration = variables
                        .get(parameter.0 as usize)
                        .filter(|candidate| candidate.id == *parameter)
                        .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
                    if declaration.role != mettail_grammar_core::TheoryVariableRoleV1::Binder {
                        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                    }
                    parameter_sorts.push(declaration.sort);
                }

                let mut source_rows = Vec::new();
                source_rows
                    .try_reserve_exact(sources.len())
                    .map_err(|_| SemanticMatchUndetermined::OutputLimitExceeded)?;
                for (source, value) in sources.iter().zip(source_values) {
                    let source_sort = terms
                        .get(source.0 as usize)
                        .map(|node| node.sort)
                        .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
                    if sources.len() > 1
                        && !matches!(
                            runtime_sort_kind(image, source_sort)?,
                            TheorySortKindImageV1::Collection { kind: CollectionKind::List, .. }
                        )
                    {
                        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                    }
                    let (element_sort, elements) = concrete_collection_elements(
                        image,
                        egraph,
                        value,
                        source_sort,
                        work,
                        limits.work,
                        is_cancelled,
                    )?;
                    source_rows.push((element_sort, elements));
                }
                let row_count = source_rows
                    .first()
                    .map(|(_, rows)| rows.len())
                    .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
                if source_rows.iter().any(|(_, rows)| rows.len() != row_count) {
                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                }

                let mut row_environments = Vec::new();
                row_environments
                    .try_reserve_exact(row_count)
                    .map_err(|_| SemanticMatchUndetermined::OutputLimitExceeded)?;
                for row in 0..row_count {
                    charge_work(work, limits.work, is_cancelled)?;
                    let mut bindings = Vec::new();
                    bindings
                        .try_reserve_exact(parameters.len())
                        .map_err(|_| SemanticMatchUndetermined::OutputLimitExceeded)?;
                    if source_rows.len() == 1 {
                        let (element_sort, elements) = &source_rows[0];
                        match runtime_sort_kind(image, *element_sort)? {
                            TheorySortKindImageV1::Product { factors } => {
                                if factors.as_slice() != parameter_sorts.as_slice() {
                                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                                }
                                let factors = concrete_product_factors(
                                    image,
                                    egraph,
                                    elements[row],
                                    *element_sort,
                                )?;
                                bindings.extend(parameters.iter().copied().zip(factors));
                            },
                            _ => {
                                if parameters.len() != 1
                                    || parameter_sorts.first() != Some(element_sort)
                                {
                                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                                }
                                bindings.push((parameters[0], elements[row]));
                            },
                        }
                    } else {
                        if source_rows.len() != parameters.len() {
                            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                        }
                        for (index, (element_sort, elements)) in source_rows.iter().enumerate() {
                            if parameter_sorts[index] != *element_sort {
                                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                            }
                            bindings.push((parameters[index], elements[row]));
                        }
                    }
                    environments
                        .try_reserve(1)
                        .map_err(|_| SemanticMatchUndetermined::OutputLimitExceeded)?;
                    let index = environments.len();
                    environments
                        .push(TermConstructionEnvironment { parent: environment, bindings });
                    row_environments.push(index);
                }

                tasks
                    .try_reserve(row_count.saturating_add(1))
                    .map_err(|_| SemanticMatchUndetermined::OutputLimitExceeded)?;
                tasks.push(TermConstructionTask::FinishMapBodies {
                    target_sort,
                    row_count,
                    value_base: values.len(),
                });
                for environment in row_environments.into_iter().rev() {
                    tasks.push(TermConstructionTask::Evaluate {
                        term: body,
                        environment: Some(environment),
                    });
                }
            },
            TermConstructionTask::FinishMapBodies { target_sort, row_count, value_base } => {
                let mut children = take_construction_values(&mut values, value_base, row_count)?;
                let (operator, pathmap_mode) =
                    collection_construction_operator(image, target_sort)?;
                canonicalize_collection_children(
                    CollectionCanonicalization {
                        image,
                        operator: &operator,
                        pathmap_mode,
                        limits,
                    },
                    egraph,
                    &mut children,
                    work,
                    is_cancelled,
                )?;
                let value = egraph
                    .try_add_with_budget(ENode::new(
                        theory_operator_to_machine(&operator),
                        children,
                    ))
                    .ok_or(SemanticMatchUndetermined::EGraphNodeBudgetExhausted)?;
                values
                    .try_reserve(1)
                    .map_err(|_| SemanticMatchUndetermined::OutputLimitExceeded)?;
                values.push(egraph.find(value));
            },
            TermConstructionTask::FinishScope { sort, atom, value_base } => {
                let body = match take_construction_values(&mut values, value_base, 1)?.as_slice() {
                    [body] => *body,
                    _ => return Err(SemanticMatchUndetermined::InvalidImageEvidence),
                };
                let value = scope_bridge::close_scope(
                    scope_bridge::CloseScope {
                        image,
                        body,
                        atom,
                        function: sort,
                        limits,
                    },
                    egraph,
                    work,
                    is_cancelled,
                )?;
                values
                    .try_reserve(1)
                    .map_err(|_| SemanticMatchUndetermined::OutputLimitExceeded)?;
                values.push(value);
            },
        }
    }
    match values.as_slice() {
        [value] => Ok(*value),
        _ => Err(SemanticMatchUndetermined::InvalidImageEvidence),
    }
}

fn append_collection_remainder(
    egraph: &EGraph<FramedSemanticOperator>,
    operator: &TheoryImageOperatorV1,
    remainder: EClassId,
    children: &mut Vec<EClassId>,
) -> Result<(), SemanticMatchUndetermined> {
    let machine_operator = theory_operator_to_machine(operator);
    let nodes = egraph.nodes(remainder);
    let [node] = nodes else {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    };
    if node.op != machine_operator {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    }
    children
        .try_reserve(node.children.len())
        .map_err(|_| SemanticMatchUndetermined::OutputLimitExceeded)?;
    children.extend(node.children.iter().map(|child| egraph.find(*child)));
    Ok(())
}

fn canonicalize_collection_children<C>(
    request: CollectionCanonicalization<'_, '_>,
    egraph: &mut EGraph<FramedSemanticOperator>,
    children: &mut Vec<EClassId>,
    work: &mut u64,
    is_cancelled: &mut C,
) -> Result<(), SemanticMatchUndetermined>
where
    C: FnMut() -> bool,
{
    let CollectionCanonicalization { image, operator, pathmap_mode, limits } = request;
    let TheoryImageOperatorV1::Collection { sort, element, kind } = operator else {
        if pathmap_mode.is_some() {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        }
        return Ok(());
    };
    match kind {
        CollectionKind::List => {
            if pathmap_mode.is_some() {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            }
            let TheorySortKindImageV1::Collection { key: None, .. } =
                runtime_sort_kind(image, *sort)?
            else {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            };
        },
        CollectionKind::Bag | CollectionKind::Set => {
            if pathmap_mode.is_some() {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            }
            let TheorySortKindImageV1::Collection { key: None, .. } =
                runtime_sort_kind(image, *sort)?
            else {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            };
            let mut construction = CollectionConstructionContext {
                image,
                egraph,
                work,
                limits,
                is_cancelled,
            };
            let mut keyed = construction.exact_value_keys(children)?;
            keyed.sort_unstable();
            if *kind == CollectionKind::Set {
                keyed.dedup_by(|left, right| left.0 == right.0);
            }
            children.clear();
            children.extend(keyed.into_iter().map(|(_, child)| child));
        },
        CollectionKind::Map => {
            if pathmap_mode.is_some() {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            }
            let sorts = runtime_keyed_collection_sorts(image, *sort, *kind, *element)?;
            let mut construction = CollectionConstructionContext {
                image,
                egraph,
                work,
                limits,
                is_cancelled,
            };
            let mut keyed = construction.exact_pair_keys(children, sorts)?;
            keyed.sort_unstable();
            construction.reject_duplicate_construction_keys(&keyed)?;
            children.clear();
            children.extend(keyed.into_iter().map(|(_, child)| child));
        },
        CollectionKind::PathMap => {
            let sorts = runtime_keyed_collection_sorts(image, *sort, *kind, *element)?;
            let mut construction = CollectionConstructionContext {
                image,
                egraph,
                work,
                limits,
                is_cancelled,
            };
            construction.canonicalize_pathmap_children(children, *sort, sorts, pathmap_mode)?;
        },
    }
    Ok(())
}

struct CollectionConstructionContext<'image, 'graph, 'work, 'cancel, C> {
    image: &'image TheorySemanticImageV1,
    egraph: &'graph mut EGraph<FramedSemanticOperator>,
    work: &'work mut u64,
    limits: TermConstructionLimits,
    is_cancelled: &'cancel mut C,
}

enum HornMaterializationTask {
    Visit(HornTermRef),
    Finish { synthetic: usize, value_base: usize },
}

fn materialize_horn_substitution<C>(
    egraph: &mut EGraph<FramedSemanticOperator>,
    synthetic_terms: &[HornSyntheticTerm],
    projected: &[(TheoryVariableId, HornTermRef)],
    work: &mut u64,
    limits: TermConstructionLimits,
    is_cancelled: &mut C,
) -> Result<ActionSubstitution, SemanticMatchUndetermined>
where
    C: FnMut() -> bool,
{
    let initial_nodes = egraph.node_count();
    let mut published_bytes = 0usize;
    let mut memo = Vec::new();
    memo.try_reserve_exact(synthetic_terms.len())
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    memo.resize(synthetic_terms.len(), None);
    let mut visiting = Vec::new();
    visiting
        .try_reserve_exact(synthetic_terms.len())
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    visiting.resize(synthetic_terms.len(), false);
    let mut output = Vec::new();
    output
        .try_reserve_exact(projected.len())
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;

    for (variable, root) in projected {
        let mut tasks = Vec::new();
        tasks
            .try_reserve_exact(1)
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        tasks.push(HornMaterializationTask::Visit(*root));
        let mut values = Vec::new();
        while let Some(task) = tasks.pop() {
            charge_work(work, limits.work, is_cancelled)?;
            match task {
                HornMaterializationTask::Visit(HornTermRef::Ground { class, .. }) => {
                    values
                        .try_reserve(1)
                        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                    values.push(egraph.find(class));
                },
                HornMaterializationTask::Visit(HornTermRef::Synthetic { term, .. }) => {
                    if let Some(value) = memo.get(term).copied().flatten() {
                        values
                            .try_reserve(1)
                            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                        values.push(egraph.find(value));
                        continue;
                    }
                    let state = synthetic_terms
                        .get(term)
                        .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
                    let marker = visiting
                        .get_mut(term)
                        .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
                    if std::mem::replace(marker, true) {
                        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                    }
                    let child_count = state
                        .arguments
                        .len()
                        .checked_add(usize::from(state.remainder.is_some()))
                        .ok_or(SemanticMatchUndetermined::OutputLimitExceeded)?;
                    tasks
                        .try_reserve(child_count.saturating_add(1))
                        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                    tasks.push(HornMaterializationTask::Finish {
                        synthetic: term,
                        value_base: values.len(),
                    });
                    if let Some(remainder) = state.remainder {
                        tasks.push(HornMaterializationTask::Visit(remainder));
                    }
                    for argument in state.arguments.iter().rev() {
                        tasks.push(HornMaterializationTask::Visit(*argument));
                    }
                },
                HornMaterializationTask::Visit(
                    HornTermRef::Variable { .. } | HornTermRef::Clause { .. },
                ) => return Err(SemanticMatchUndetermined::InvalidImageEvidence),
                HornMaterializationTask::Finish { synthetic, value_base } => {
                    let state = synthetic_terms
                        .get(synthetic)
                        .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
                    let expected = state
                        .arguments
                        .len()
                        .checked_add(usize::from(state.remainder.is_some()))
                        .ok_or(SemanticMatchUndetermined::OutputLimitExceeded)?;
                    if value_base > values.len() || values.len() - value_base != expected {
                        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                    }
                    let mut children = values.split_off(value_base);
                    let remainder = state
                        .remainder
                        .map(|_| {
                            children
                                .pop()
                                .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)
                        })
                        .transpose()?;
                    if children.len() != state.arguments.len() {
                        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                    }
                    match state.collection {
                        None => {
                            if remainder.is_some() || state.pathmap_mode.is_some() {
                                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                            }
                        },
                        Some(CollectionKind::PathMap) => {
                            let mut mode = state.pathmap_mode;
                            if let Some(remainder) = remainder {
                                let [node] = egraph.nodes(remainder) else {
                                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                                };
                                if node.op != state.operator {
                                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                                }
                                let Some((&marker, entries)) = node.children.split_first() else {
                                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                                };
                                let [marker_node] = egraph.nodes(marker) else {
                                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                                };
                                let actual = exact_theory_pathmap_mode(&marker_node.op, state.sort)
                                    .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
                                if mode.is_some_and(|expected| expected != actual) {
                                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                                }
                                mode = Some(actual);
                                children
                                    .try_reserve(entries.len())
                                    .map_err(|_| SemanticMatchUndetermined::OutputLimitExceeded)?;
                                children.extend(entries.iter().map(|child| egraph.find(*child)));
                            }
                            let mode =
                                mode.ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
                            let marker_node = ENode::new(
                                theory_pathmap_mode_to_machine(state.sort, mode),
                                Vec::new(),
                            );
                            published_bytes = published_bytes
                                .checked_add(
                                    publication_node_bytes(&marker_node)
                                        .ok_or(SemanticMatchUndetermined::OutputLimitExceeded)?,
                                )
                                .filter(|bytes| *bytes <= limits.bytes)
                                .ok_or(SemanticMatchUndetermined::OutputLimitExceeded)?;
                            let marker = egraph
                                .try_add_with_budget(marker_node)
                                .ok_or(SemanticMatchUndetermined::EGraphNodeBudgetExhausted)?;
                            children
                                .try_reserve(1)
                                .map_err(|_| SemanticMatchUndetermined::OutputLimitExceeded)?;
                            children.insert(0, egraph.find(marker));
                        },
                        Some(_) => {
                            if state.pathmap_mode.is_some() {
                                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                            }
                            if let Some(remainder) = remainder {
                                let [node] = egraph.nodes(remainder) else {
                                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                                };
                                if node.op != state.operator {
                                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                                }
                                children
                                    .try_reserve(node.children.len())
                                    .map_err(|_| SemanticMatchUndetermined::OutputLimitExceeded)?;
                                children
                                    .extend(node.children.iter().map(|child| egraph.find(*child)));
                            }
                        },
                    }
                    let node = ENode::new(state.operator.clone(), children);
                    published_bytes = published_bytes
                        .checked_add(
                            publication_node_bytes(&node)
                                .ok_or(SemanticMatchUndetermined::OutputLimitExceeded)?,
                        )
                        .filter(|bytes| *bytes <= limits.bytes)
                        .ok_or(SemanticMatchUndetermined::OutputLimitExceeded)?;
                    let value = egraph
                        .try_add_with_budget(node)
                        .ok_or(SemanticMatchUndetermined::EGraphNodeBudgetExhausted)?;
                    if egraph.node_count().saturating_sub(initial_nodes) > limits.nodes {
                        return Err(SemanticMatchUndetermined::EGraphNodeBudgetExhausted);
                    }
                    memo[synthetic] = Some(egraph.find(value));
                    visiting[synthetic] = false;
                    values
                        .try_reserve(1)
                        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                    values.push(egraph.find(value));
                },
            }
        }
        let [value] = values.as_slice() else {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        };
        output.push((*variable, *value));
    }
    output.sort_unstable_by_key(|(variable, _)| *variable);
    output.dedup_by_key(|(variable, _)| *variable);
    Ok(output)
}

impl<C> CollectionConstructionContext<'_, '_, '_, '_, C>
where
    C: FnMut() -> bool,
{
    fn exact_value_keys(
        &mut self,
        children: &[EClassId],
    ) -> Result<Vec<(ContentKey, EClassId)>, SemanticMatchUndetermined> {
        let mut keyed = Vec::new();
        keyed
            .try_reserve_exact(children.len())
            .map_err(|_| SemanticMatchUndetermined::OutputLimitExceeded)?;
        for child in children.iter().copied() {
            let child = self.egraph.find(child);
            let key = exact_ground_key(
                self.egraph,
                child,
                self.work,
                GroundKeyLimits {
                    work: self.limits.work,
                    nodes: self.limits.nodes,
                    bytes: self.limits.bytes,
                    limit_reason: SemanticMatchUndetermined::OutputLimitExceeded,
                },
                self.is_cancelled,
            )?;
            keyed.push((key, child));
        }
        Ok(keyed)
    }

    fn exact_pair_keys(
        &mut self,
        children: &[EClassId],
        sorts: RuntimeKeyedCollectionSorts,
    ) -> Result<Vec<(ContentKey, EClassId)>, SemanticMatchUndetermined> {
        let mut keyed = Vec::new();
        keyed
            .try_reserve_exact(children.len())
            .map_err(|_| SemanticMatchUndetermined::OutputLimitExceeded)?;
        for child in children.iter().copied() {
            charge_work(self.work, self.limits.work, self.is_cancelled)?;
            let child = self.egraph.find(child);
            let [node] = self.egraph.nodes(child) else {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            };
            let exact = exact_theory_operator_bytes(&node.op)
                .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
            if exact.len() != 5
                || exact[0] != 4
                || TheorySortId(read_u32(&exact[1..])) != sorts.pair
                || node.children.len() != 2
                || self.ground_root_sort(node.children[0])? != sorts.key
                || self.ground_root_sort(node.children[1])? != sorts.value
            {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            }
            let key = exact_ground_key(
                self.egraph,
                node.children[0],
                self.work,
                GroundKeyLimits {
                    work: self.limits.work,
                    nodes: self.limits.nodes,
                    bytes: self.limits.bytes,
                    limit_reason: SemanticMatchUndetermined::OutputLimitExceeded,
                },
                self.is_cancelled,
            )?;
            keyed.push((key, child));
        }
        Ok(keyed)
    }

    fn reject_duplicate_construction_keys(
        &self,
        keyed: &[(ContentKey, EClassId)],
    ) -> Result<(), SemanticMatchUndetermined> {
        if keyed.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            Err(SemanticMatchUndetermined::InvalidImageEvidence)
        } else {
            Ok(())
        }
    }

    fn ground_root_sort(&self, root: EClassId) -> Result<TheorySortId, SemanticMatchUndetermined> {
        let root = self.egraph.find(root);
        let [node] = self.egraph.nodes(root) else {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        };
        let exact = exact_theory_operator_bytes(&node.op)
            .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
        let (&tag, payload) = exact
            .split_first()
            .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
        let sort = match tag {
            0 if payload.len() == 4 => {
                let constructor = mettail_grammar_core::TheoryConstructorId(read_u32(payload));
                self.image
                    .constructors
                    .get(constructor.0 as usize)
                    .filter(|candidate| candidate.id == constructor)
                    .map(|constructor| constructor.codomain)
                    .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?
            },
            1 if payload.len() == 4 => TheorySortId(read_u32(payload)),
            2 if payload.len() == 8 => TheorySortId(read_u32(&payload[..4])),
            3 if payload.len() == 9 => TheorySortId(read_u32(&payload[..4])),
            4 if payload.len() == 4 => TheorySortId(read_u32(payload)),
            5 if payload.len() >= 5 => TheorySortId(read_u32(&payload[..4])),
            _ => return Err(SemanticMatchUndetermined::InvalidImageEvidence),
        };
        runtime_sort_kind(self.image, sort)?;
        Ok(sort)
    }

    fn canonicalize_pathmap_children(
        &mut self,
        children: &mut Vec<EClassId>,
        sort: TheorySortId,
        sorts: RuntimeKeyedCollectionSorts,
        declared_mode: Option<PathMapModeV1>,
    ) -> Result<(), SemanticMatchUndetermined> {
        let mut marker = None;
        let mut entries = Vec::new();
        entries
            .try_reserve_exact(children.len())
            .map_err(|_| SemanticMatchUndetermined::OutputLimitExceeded)?;
        for child in children.iter().copied() {
            charge_work(self.work, self.limits.work, self.is_cancelled)?;
            let child = self.egraph.find(child);
            let [node] = self.egraph.nodes(child) else {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            };
            if node.children.is_empty() {
                if let Some(mode) = exact_theory_pathmap_mode(&node.op, sort) {
                    if marker.replace((mode, child)).is_some() {
                        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                    }
                    continue;
                }
            }
            entries.push(child);
        }

        let mode = match (declared_mode, marker.map(|(mode, _)| mode)) {
            (Some(expected), Some(actual)) if expected == actual => expected,
            (Some(_), Some(_)) => return Err(SemanticMatchUndetermined::InvalidImageEvidence),
            (Some(mode), None) | (None, Some(mode)) => mode,
            (None, None) => return Err(SemanticMatchUndetermined::InvalidImageEvidence),
        };
        if marker.is_none() {
            children
                .try_reserve_exact(1)
                .map_err(|_| SemanticMatchUndetermined::OutputLimitExceeded)?;
        }

        let mut keyed = match mode {
            PathMapModeV1::NeutralEmpty if entries.is_empty() => Vec::new(),
            PathMapModeV1::NeutralEmpty => {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            },
            PathMapModeV1::Set => {
                for entry in &entries {
                    if self.ground_root_sort(*entry)? != sorts.key {
                        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                    }
                }
                self.exact_value_keys(&entries)?
            },
            PathMapModeV1::Map => self.exact_pair_keys(&entries, sorts)?,
        };
        keyed.sort_unstable();
        self.reject_duplicate_construction_keys(&keyed)?;

        let marker = match marker {
            Some((existing_mode, marker)) if existing_mode == mode => marker,
            Some(_) => return Err(SemanticMatchUndetermined::InvalidImageEvidence),
            None => self
                .egraph
                .try_add_with_budget(ENode::new(
                    theory_pathmap_mode_to_machine(sort, mode),
                    Vec::new(),
                ))
                .ok_or(SemanticMatchUndetermined::EGraphNodeBudgetExhausted)?,
        };
        children.clear();
        children.push(self.egraph.find(marker));
        children.extend(keyed.into_iter().map(|(_, entry)| entry));
        Ok(())
    }
}

#[derive(Clone, Copy)]
enum ProjectionState {
    Visiting,
    Published(EClassId),
}

type EClassRemap = HashMap<EClassId, ProjectionState>;

/// Copy exactly the source classes reachable from the successful output and
/// substitution roots into a fresh bounded graph.  The source graph stays
/// private until the complete projection and identifier remap succeed.
fn project_reachable_egraph<C>(
    source: &EGraph<FramedSemanticOperator>,
    roots: &[EClassId],
    work: &mut u64,
    limits: ProjectionLimits,
    is_cancelled: &mut C,
) -> Result<(EGraph<FramedSemanticOperator>, EClassRemap), SemanticMatchUndetermined>
where
    C: FnMut() -> bool,
{
    let ProjectionLimits {
        work: work_limit,
        nodes: node_limit,
        bytes: byte_limit,
        limit_reason,
    } = limits;
    let mut remap = HashMap::default();
    let mut stack = Vec::new();
    stack
        .try_reserve_exact(roots.len())
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    for root in roots.iter().rev() {
        stack.push((source.find(*root), false));
    }

    let mut projected = EGraph::with_config(EGraphConfig { max_nodes: node_limit });
    let mut published_bytes = 0usize;
    while let Some((class, expanded)) = stack.pop() {
        charge_work(work, work_limit, is_cancelled)?;
        let class = source.find(class);
        if expanded {
            if !matches!(remap.get(&class), Some(ProjectionState::Visiting)) {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            }
            let [node] = source.nodes(class) else {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            };
            let mut children = Vec::new();
            children
                .try_reserve_exact(node.children.len())
                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
            for child in &node.children {
                let child = source.find(*child);
                children.push(remapped_eclass(&remap, child)?);
            }
            published_bytes = published_bytes
                .checked_add(publication_node_bytes(node).ok_or(limit_reason)?)
                .filter(|bytes| *bytes <= byte_limit)
                .ok_or(limit_reason)?;
            let target = projected
                .try_add_with_budget(ENode::new(node.op.clone(), children))
                .ok_or(limit_reason)?;
            remap.insert(class, ProjectionState::Published(projected.find(target)));
            continue;
        }
        match remap.get(&class) {
            Some(ProjectionState::Published(_)) => continue,
            Some(ProjectionState::Visiting) => {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            },
            None => {},
        }
        if remap.len() >= node_limit {
            return Err(limit_reason);
        }
        remap
            .try_reserve(1)
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        remap.insert(class, ProjectionState::Visiting);
        let [node] = source.nodes(class) else {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        };
        let additional = node.children.len().checked_add(1).ok_or(limit_reason)?;
        stack
            .try_reserve(additional)
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        stack.push((class, true));
        for child in node.children.iter().rev() {
            let child = source.find(*child);
            match remap.get(&child) {
                Some(ProjectionState::Visiting) => {
                    return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                },
                Some(ProjectionState::Published(_)) => {},
                None => stack.push((child, false)),
            }
        }
    }
    for root in roots {
        remapped_eclass(&remap, source.find(*root))?;
    }
    Ok((projected, remap))
}

fn remapped_eclass(
    remap: &HashMap<EClassId, ProjectionState>,
    class: EClassId,
) -> Result<EClassId, SemanticMatchUndetermined> {
    match remap.get(&class) {
        Some(ProjectionState::Published(target)) => Ok(*target),
        Some(ProjectionState::Visiting) | None => {
            Err(SemanticMatchUndetermined::InvalidImageEvidence)
        },
    }
}

fn publication_node_bytes(node: &ENode<FramedSemanticOperator>) -> Option<usize> {
    let mut bytes = 8usize.checked_add(std::mem::size_of::<u32>())?;
    for segment in node.op.payload_segments() {
        bytes = bytes
            .checked_add(8)
            .and_then(|total| total.checked_add(segment.len()))?;
    }
    let child_bytes = node
        .children
        .len()
        .checked_mul(8 + std::mem::size_of::<u32>())?;
    bytes.checked_add(child_bytes)
}

/// Compute a recursive exact key for a canonical, acyclic ground e-graph.
/// Each reachable e-class must contain exactly one e-node. Equality saturation
/// produces multi-node classes and therefore cannot masquerade as an input
/// term; callers must first select and re-project one canonical representative.
fn exact_ground_key<C>(
    egraph: &EGraph<FramedSemanticOperator>,
    root: EClassId,
    work: &mut u64,
    limits: GroundKeyLimits,
    is_cancelled: &mut C,
) -> Result<ContentKey, SemanticMatchUndetermined>
where
    C: FnMut() -> bool,
{
    let root = egraph.find(root);
    let mut keys = BTreeMap::new();
    let mut visiting = BTreeSet::new();
    let mut stack = vec![(root, false)];
    while let Some((class, expanded)) = stack.pop() {
        charge_work(work, limits.work, is_cancelled)?;
        let class = egraph.find(class);
        if keys.contains_key(&class) {
            continue;
        }
        let nodes = egraph.nodes(class);
        let [node] = nodes else {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        };
        if expanded {
            let mut children = Vec::new();
            children
                .try_reserve_exact(node.children.len())
                .map_err(|_| limits.limit_reason)?;
            for child in &node.children {
                children.push(
                    keys.get(&egraph.find(*child))
                        .cloned()
                        .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?,
                );
            }
            if matches!(
                StoredFieldHead::decode(&node.op, node.children.len()),
                Some(StoredFieldHead::Free { .. })
            ) {
                children.truncate(1);
            }
            let key = ContentKey::tree(&node.op, children);
            if key.len() > limits.bytes {
                return Err(limits.limit_reason);
            }
            visiting.remove(&class);
            keys.insert(class, key);
            if keys.len() > limits.nodes {
                return Err(limits.limit_reason);
            }
            continue;
        }
        if !visiting.insert(class) {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        }
        stack.push((class, true));
        for child in node.children.iter().rev() {
            let child = egraph.find(*child);
            if visiting.contains(&child) {
                return Err(SemanticMatchUndetermined::InvalidImageEvidence);
            }
            if !keys.contains_key(&child) {
                stack.push((child, false));
            }
        }
    }
    keys.remove(&root)
        .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)
}

#[cfg(test)]
mod tests {
    mod evidence;
    mod freshness_worklist;
    mod root_projection;
    mod scope_bridge;
    mod scope_bridge_properties;
    mod stored_fields;
    mod term_construction;

    use mettail_grammar_core::{
        TheoryConstructorId, TheoryConstructorImageV1, TheoryJudgmentPatternAutomatonV1,
        TheoryLiteralV1, TheoryPatternAutomatonV1, TheorySortImageV1,
        THEORY_IMAGE_COMPILER_ABI_CURRENT, THEORY_PRIMITIVE_SUBSTRATE_ABI_CURRENT,
        THEORY_SEMANTIC_IMAGE_ABI_CURRENT,
    };

    use super::*;

    #[test]
    fn exact_input_readmits_reachable_grade_leaf_only() {
        let mut graph = EGraph::<FramedSemanticOperator>::new();
        graph.add(ENode::leaf(FramedSemanticOperator::new(99, vec![])));
        let leaf = graph.add(ENode::leaf(FramedSemanticOperator::new(1, vec![])));
        let root = graph.add(ENode::new(FramedSemanticOperator::new(2, vec![]), vec![leaf]));
        let limits = SemanticInputLimits { work: 100, nodes: 8, bytes: 4096 };
        let SemanticInputDecision::Proven(input) =
            SemanticTransitionInput::admit(graph, root, limits, || false)
        else {
            panic!("exact grade tree must admit");
        };
        assert_eq!(input.egraph().class_count(), 2, "unreachable class is pruned");
        let root_token = input.root_subroot();
        assert_eq!(root_token.child_count(), Some(1));
        assert!(root_token.child(1).is_none(), "forged child index is refused");
        let child = root_token.child(0).expect("reachable child token");
        assert_eq!(child.operator().unwrap().stable_discriminant(), 1);
        assert_eq!(child.constructor(), None, "foreign operator is not a theory constructor");
        let (decision, work) = child.admit(limits, || false);
        let SemanticInputDecision::Proven(child_input) = decision else {
            panic!("reachable leaf must readmit");
        };
        assert!(work > 0);
        assert_ne!(child_input.exact_key(), input.exact_key());
        let (invalid, refused_work) =
            child.admit(SemanticInputLimits { work: 0, ..limits }, || false);
        assert!(matches!(
            invalid,
            SemanticInputDecision::Undetermined {
                reason: SemanticMatchUndetermined::WorkBudgetExhausted,
                ..
            }
        ));
        assert_eq!(refused_work, 0);

        // Numeric class IDs from another admission may overlap, but a token
        // cannot be rebound: it always borrows and reads its original input.
        let mut foreign = EGraph::<FramedSemanticOperator>::new();
        let foreign_root = foreign.add(ENode::leaf(FramedSemanticOperator::new(77, vec![])));
        let SemanticInputDecision::Proven(foreign_input) =
            SemanticTransitionInput::admit(foreign, foreign_root, limits, || false)
        else {
            panic!("foreign exact input must admit");
        };
        assert_eq!(
            foreign_input
                .root_subroot()
                .operator()
                .unwrap()
                .stable_discriminant(),
            77
        );
        assert_eq!(child.operator().unwrap().stable_discriminant(), 1);
    }

    #[test]
    fn exact_subroot_reads_the_same_constructor_tag_as_the_matcher() {
        let constructor = TheoryConstructorId(7);
        let mut graph = EGraph::<FramedSemanticOperator>::new();
        let root = graph.add(ENode::leaf(theory_operator_to_machine(
            &TheoryImageOperatorV1::Constructor(constructor),
        )));
        let limits = SemanticInputLimits { work: 100, nodes: 2, bytes: 4096 };
        let SemanticInputDecision::Proven(input) =
            SemanticTransitionInput::admit(graph, root, limits, || false)
        else {
            panic!("theory constructor must admit");
        };
        assert_eq!(input.root_subroot().constructor(), Some(constructor));
    }

    #[test]
    fn accounted_child_work_survives_diagnostic_overflow() {
        let mut work = 7;
        let mut stats = SetAutomatonStats {
            root_classes: usize::MAX,
            ..Default::default()
        };
        assert_eq!(
            absorb_matcher_accounting(
                &mut work,
                20,
                &mut stats,
                3,
                SetAutomatonStats { root_classes: 1, ..Default::default() },
            ),
            Err(SemanticMatchUndetermined::InvalidImageEvidence),
        );
        assert_eq!(work, 10, "diagnostic failure must retain the completed child");
        assert_eq!(
            absorb_matcher_accounting(&mut work, 20, &mut stats, 11, Default::default()),
            Err(SemanticMatchUndetermined::InvalidImageEvidence),
        );
        assert_eq!(work, 10, "an invalid child report is not a fabricated charge");
    }

    proptest::proptest! {
        #[test]
        fn native_carrier_retarget_preserves_exact_leaf_size(
            source_sort in proptest::prelude::any::<u32>(),
            target_sort in proptest::prelude::any::<u32>(),
            text in proptest::collection::vec(proptest::prelude::any::<char>(), 0..128),
            boolean in proptest::prelude::any::<bool>(),
        ) {
            let text: String = text.into_iter().collect();
            for value in [TheoryLiteralV1::Boolean(boolean), TheoryLiteralV1::String(text)] {
                let source = TheoryImageOperatorV1::Literal { sort: TheorySortId(source_sort), value: value.clone() };
                let target = TheoryImageOperatorV1::Literal { sort: TheorySortId(target_sort), value: value.clone() };
                let mut source_inner = Vec::new();
                let mut target_inner = Vec::new();
                source.write_content(&mut source_inner);
                target.write_content(&mut target_inner);
                proptest::prop_assert_eq!(source_inner.len(), target_inner.len());
                let source_machine = theory_operator_to_machine(&source);
                let target_machine = theory_operator_to_machine(&target);
                let mut source_frame = Vec::new();
                let mut target_frame = Vec::new();
                source_machine.write_content(&mut source_frame);
                target_machine.write_content(&mut target_frame);
                let source_key = ContentKey::tree(&source_machine, Vec::new());
                let target_key = ContentKey::tree(&target_machine, Vec::new());
                proptest::prop_assert_eq!(source_frame.len(), target_frame.len());
                proptest::prop_assert_eq!(source_key.len(), 2 * source_frame.len() + 9);
                proptest::prop_assert_eq!(target_key.len(), 2 * target_frame.len() + 9);
                proptest::prop_assert_eq!(source_key.len(), target_key.len());
                proptest::prop_assert!(target_frame.len() <= target_key.len());
                proptest::prop_assert_eq!(source_key == target_key, source_sort == target_sort);
                if let TheoryLiteralV1::String(text) = value {
                    proptest::prop_assert!(text.len() <= target_key.len());
                }
            }
        }
    }

    #[test]
    fn positional_native_encoding_matches_the_existing_writer_exactly() {
        let mut operators = vec![
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(u32::MAX)),
        ];
        for value in [
            TheoryLiteralV1::String(String::new()),
            TheoryLiteralV1::String("α\0💡".into()),
            TheoryLiteralV1::String("x".repeat(256)),
            TheoryLiteralV1::Integer(i128::MIN),
            TheoryLiteralV1::Integer(i128::MAX),
            TheoryLiteralV1::Integer(0),
            TheoryLiteralV1::BigInt(vec![0, 0x80]),
            TheoryLiteralV1::BigRat {
                numerator: vec![0xff],
                denominator: vec![3],
            },
            TheoryLiteralV1::FixedPoint { unscaled: vec![0], scale: 4 },
            TheoryLiteralV1::Boolean(false),
            TheoryLiteralV1::Boolean(true),
            TheoryLiteralV1::Bytes(Vec::new()),
            TheoryLiteralV1::Bytes(vec![0, 0xff]),
            TheoryLiteralV1::FloatBits(0),
            TheoryLiteralV1::FloatBits(f64::NAN.to_bits()),
            TheoryLiteralV1::Unit,
        ] {
            operators.push(TheoryImageOperatorV1::Literal { sort: TheorySortId(u32::MAX), value });
        }
        for operator in operators {
            let plan = TheoryPositionalNativeEncoding::new(&operator)
                .expect("representable size")
                .expect("supported operator");
            let mut original_inner = Vec::new();
            operator.write_content(&mut original_inner);
            assert_eq!(plan.inner_bytes, original_inner.len());
            let expected = theory_operator_to_machine(&operator);
            let mut expected_key = Vec::new();
            expected.write_content(&mut expected_key);
            assert_eq!(plan.framed_bytes(), expected_key.len());
            let encoded = plan.encode().expect("reserved encoder");
            assert_eq!(encoded, expected);
            assert_eq!(encoded.payload_segments()[1], original_inner);
        }
    }

    #[test]
    fn exact_literal_payloads_enforce_carrier_and_canonical_value() {
        for (value, carrier) in [
            (TheoryLiteralV1::BigInt(vec![0, 0x80]), TheoryLiteralCarrierV1::Integer),
            (
                TheoryLiteralV1::BigRat {
                    numerator: vec![0xff],
                    denominator: vec![3],
                },
                TheoryLiteralCarrierV1::Rational,
            ),
            (
                TheoryLiteralV1::FixedPoint { unscaled: vec![0], scale: 4 },
                TheoryLiteralCarrierV1::FixedPoint,
            ),
        ] {
            let mut encoded = Vec::new();
            TheoryImageOperatorV1::Literal {
                sort: TheorySortId(0),
                value: value.clone(),
            }
            .write_content(&mut encoded);
            assert!(literal_payload_matches_carrier(&encoded[5..], &carrier));
            assert!(theory_literal_matches_carrier(&value, &carrier));
            assert!(!literal_payload_matches_carrier(
                &encoded[5..],
                &TheoryLiteralCarrierV1::String
            ));
            encoded.push(0);
            assert!(!literal_payload_matches_carrier(&encoded[5..], &carrier));
        }
        for value in [
            TheoryLiteralV1::BigInt(vec![0, 0]),
            TheoryLiteralV1::BigRat { numerator: vec![2], denominator: vec![4] },
            TheoryLiteralV1::FixedPoint { unscaled: vec![0xff, 0xff], scale: 3 },
        ] {
            let mut encoded = Vec::new();
            TheoryImageOperatorV1::Literal {
                sort: TheorySortId(0),
                value: value.clone(),
            }
            .write_content(&mut encoded);
            let carrier = match value {
                TheoryLiteralV1::BigInt(_) => TheoryLiteralCarrierV1::Integer,
                TheoryLiteralV1::BigRat { .. } => TheoryLiteralCarrierV1::Rational,
                TheoryLiteralV1::FixedPoint { .. } => TheoryLiteralCarrierV1::FixedPoint,
                _ => unreachable!(),
            };
            assert!(!literal_payload_matches_carrier(&encoded[5..], &carrier));
            assert!(!theory_literal_matches_carrier(&value, &carrier));
        }
    }

    fn accounted_admission_graph(ambiguous: bool) -> (EGraph<FramedSemanticOperator>, EClassId) {
        let mut graph = EGraph::with_config(EGraphConfig { max_nodes: 8 });
        let root = graph.add(ENode::leaf(theory_operator_to_machine(
            &TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
        )));
        if ambiguous {
            let alternative = graph.add(ENode::leaf(theory_operator_to_machine(
                &TheoryImageOperatorV1::Constructor(TheoryConstructorId(1)),
            )));
            graph.merge(root, alternative);
        }
        (graph, root)
    }

    #[test]
    fn accounted_admission_retains_success_and_rejection_usage() {
        let limits = SemanticInputLimits { work: 100, nodes: 8, bytes: 1000 };
        for ambiguous in [false, true] {
            let (graph, root) = accounted_admission_graph(ambiguous);
            let (decision, used) =
                SemanticTransitionInput::admit_accounted(graph, root, limits, || false);
            let (graph, root) = accounted_admission_graph(ambiguous);
            let legacy = SemanticTransitionInput::admit(graph, root, limits, || false);
            match (decision, legacy) {
                (SemanticInputDecision::Proven(input), SemanticInputDecision::Proven(old)) => {
                    assert!(!ambiguous);
                    assert_eq!(input.exact_key(), old.exact_key());
                    assert_eq!(input.admission_work(), old.admission_work());
                    assert_eq!(input.admission_work(), used);
                    assert_eq!(used, 4, "one visit and finish in keying and projection");
                },
                (SemanticInputDecision::Refuted(reason), SemanticInputDecision::Refuted(old)) => {
                    assert!(ambiguous);
                    assert_eq!(reason, old);
                    assert_eq!(used, 1, "refutation after the first traversal charge is not free");
                },
                _ => panic!("accounting must preserve the existing decision"),
            }
        }
        let (decision, used) = SemanticTransitionInput::admit_accounted(
            EGraph::with_config(EGraphConfig { max_nodes: 8 }),
            EClassId(0),
            limits,
            || false,
        );
        assert!(matches!(
            decision,
            SemanticInputDecision::Refuted(SemanticMatchRefutation::RequestRejected)
        ));
        assert_eq!(used, 0, "invalid root fails before traversal");
    }

    #[test]
    fn accounted_admission_retains_exhaustion_and_cancellation_usage() {
        for work_limit in 0..4 {
            let (graph, root) = accounted_admission_graph(false);
            let (decision, used) = SemanticTransitionInput::admit_accounted(
                graph,
                root,
                SemanticInputLimits { work: work_limit, nodes: 8, bytes: 1000 },
                || false,
            );
            assert!(matches!(decision, SemanticInputDecision::Undetermined {
                reason: SemanticMatchUndetermined::WorkBudgetExhausted, work,
            } if work == used));
            assert_eq!(used, work_limit);
        }
        for cancel_at in 1..=4 {
            let mut calls = 0;
            let (graph, root) = accounted_admission_graph(false);
            let (decision, used) = SemanticTransitionInput::admit_accounted(
                graph,
                root,
                SemanticInputLimits { work: 100, nodes: 8, bytes: 1000 },
                || {
                    calls += 1;
                    calls == cancel_at
                },
            );
            assert!(matches!(decision, SemanticInputDecision::Undetermined {
                reason: SemanticMatchUndetermined::Cancelled, work,
            } if work == used));
            assert_eq!(used, cancel_at - 1);
        }
    }

    #[test]
    fn positional_native_encoding_leaves_other_forms_explicitly_unsupported() {
        for operator in [
            TheoryImageOperatorV1::Abstraction { sort: TheorySortId(0) },
            TheoryImageOperatorV1::PathMapMode {
                sort: TheorySortId(0),
                mode: PathMapModeV1::Map,
            },
        ] {
            assert!(TheoryPositionalNativeEncoding::new(&operator)
                .expect("unsupported is distinct from overflow")
                .is_none());
        }
    }

    #[test]
    fn positional_native_encoding_reserves_all_occurrences_and_checks_overflow() {
        let operator = TheoryImageOperatorV1::Constructor(TheoryConstructorId(2));
        let plan = TheoryPositionalNativeEncoding::new(&operator)
            .expect("size")
            .expect("constructor");
        let framed = plan.framed_bytes();
        for degree in [0, 1, 2, 10, 1000] {
            assert_eq!(
                plan.fresh_node_payload_bytes(degree).expect("small degree"),
                (degree + 4) * (framed + 4 * degree) + 4 * degree + 13
            );
        }
        for degree in [usize::MAX, usize::MAX / 4, usize::MAX / 8] {
            assert_eq!(
                plan.fresh_node_payload_bytes(degree),
                Err(SemanticMatchUndetermined::InputLimitExceeded)
            );
        }
        // The reservation must not replace the arena's duplicate-first rule.
        let mut graph = EGraph::with_config(EGraphConfig { max_nodes: 1 });
        let first = graph
            .try_add_with_budget(ENode::leaf(plan.encode().expect("encoding")))
            .expect("first node");
        let duplicate = graph
            .try_add_with_budget(ENode::leaf(theory_operator_to_machine(&operator)))
            .expect("duplicate remains admissible at the fresh-node ceiling");
        assert_eq!(first, duplicate);
        assert_eq!(graph.node_count(), 1);
    }

    fn sort(id: u32, kind: TheorySortKindImageV1) -> TheorySortImageV1 {
        TheorySortImageV1 { id: TheorySortId(id), kind }
    }

    pub(super) fn signature_image() -> TheorySemanticImageV1 {
        TheorySemanticImageV1 {
            stored_layouts: Vec::new(),
            rewrite_registrations: Vec::new(),
            abi: THEORY_SEMANTIC_IMAGE_ABI_CURRENT,
            compiler_abi: THEORY_IMAGE_COMPILER_ABI_CURRENT,
            primitive_substrate_abi: THEORY_PRIMITIVE_SUBSTRATE_ABI_CURRENT,
            language_fingerprint: [0; 32],
            grammar_fingerprint: [0; 32],
            theory_fingerprint: [0; 32],
            resource_profile: TheoryResourceProfileV1::Uncosted,
            sorts: vec![
                sort(
                    0,
                    TheorySortKindImageV1::Syntax {
                        literal: Some(TheoryLiteralCarrierV1::String),
                    },
                ),
                sort(
                    1,
                    TheorySortKindImageV1::Syntax {
                        literal: Some(TheoryLiteralCarrierV1::Integer),
                    },
                ),
                sort(2, TheorySortKindImageV1::Syntax { literal: None }),
                sort(
                    3,
                    TheorySortKindImageV1::Collection {
                        kind: CollectionKind::List,
                        key: None,
                        element: TheorySortId(2),
                    },
                ),
                sort(
                    4,
                    TheorySortKindImageV1::Product {
                        factors: vec![TheorySortId(2), TheorySortId(1)],
                    },
                ),
                sort(
                    5,
                    TheorySortKindImageV1::Collection {
                        kind: CollectionKind::List,
                        key: None,
                        element: TheorySortId(4),
                    },
                ),
                sort(
                    6,
                    TheorySortKindImageV1::Collection {
                        kind: CollectionKind::List,
                        key: None,
                        element: TheorySortId(1),
                    },
                ),
                sort(
                    7,
                    TheorySortKindImageV1::Function {
                        domain: TheorySortId(2),
                        codomain: TheorySortId(2),
                        multiple: false,
                    },
                ),
                sort(
                    8,
                    TheorySortKindImageV1::Function {
                        domain: TheorySortId(1),
                        codomain: TheorySortId(2),
                        multiple: false,
                    },
                ),
                sort(
                    9,
                    TheorySortKindImageV1::Function {
                        domain: TheorySortId(2),
                        codomain: TheorySortId(2),
                        multiple: true,
                    },
                ),
                sort(10, TheorySortKindImageV1::Opaque { abi: "test/opaque/1".into() }),
                sort(
                    11,
                    TheorySortKindImageV1::Collection {
                        kind: CollectionKind::Bag,
                        key: None,
                        element: TheorySortId(2),
                    },
                ),
                sort(
                    12,
                    TheorySortKindImageV1::Collection {
                        kind: CollectionKind::Map,
                        key: Some(TheorySortId(2)),
                        element: TheorySortId(4),
                    },
                ),
                sort(
                    13,
                    TheorySortKindImageV1::Collection {
                        kind: CollectionKind::PathMap,
                        key: Some(TheorySortId(2)),
                        element: TheorySortId(4),
                    },
                ),
                sort(
                    14,
                    TheorySortKindImageV1::Syntax {
                        literal: Some(TheoryLiteralCarrierV1::Boolean),
                    },
                ),
                sort(
                    15,
                    TheorySortKindImageV1::Collection {
                        kind: CollectionKind::List,
                        key: None,
                        element: TheorySortId(0),
                    },
                ),
            ],
            constructors: vec![
                TheoryConstructorImageV1 {
                    id: TheoryConstructorId(0),
                    domain: Vec::new(),
                    codomain: TheorySortId(2),
                    grammar: None,
                },
                TheoryConstructorImageV1 {
                    id: TheoryConstructorId(1),
                    domain: Vec::new(),
                    codomain: TheorySortId(2),
                    grammar: None,
                },
                TheoryConstructorImageV1 {
                    id: TheoryConstructorId(2),
                    domain: vec![TheorySortId(2)],
                    codomain: TheorySortId(2),
                    grammar: None,
                },
            ],
            rules: Vec::new(),
            patterns: TheoryPatternAutomatonV1 { states: Vec::new(), entries: Vec::new() },
            judgments: Vec::new(),
            judgment_rules: Vec::new(),
            judgment_patterns: TheoryJudgmentPatternAutomatonV1 {
                states: Vec::new(),
                entries: Vec::new(),
            },
            actions: Vec::new(),
        }
    }

    #[test]
    fn unary_query_admission_preserves_exact_child_and_excludes_unrelated_graph() {
        let image = signature_image();
        let mut graph = EGraph::new();
        let output = add(
            &mut graph,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
            Vec::new(),
        );
        add(
            &mut graph,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(1)),
            Vec::new(),
        );
        let bundle = ProvenSemanticRelationNormalForms {
            egraph: graph,
            normal_forms: vec![SemanticRelationNormalForm {
                output,
                output_sort: TheorySortId(2),
                receipt: SemanticRelationNormalFormReceipt {
                    language_fingerprint: [0; 32],
                    theory_fingerprint: [0; 32],
                    image_fingerprint: [0; 32],
                    relation_sort: TheorySortId(2),
                    input: Vec::new(),
                    output: Vec::new(),
                    normalization_hops: Vec::new(),
                    work: 0,
                },
            }],
            work: 0,
            stats: Default::default(),
        };
        let limits = SemanticInputLimits { work: 100, nodes: 2, bytes: 1024 };
        let (decision, charged) =
            bundle.admit_unary_query_at(0, &image, TheoryConstructorId(2), limits, || false);
        let SemanticInputDecision::Proven(input) = decision else {
            panic!("complete admitted result must admit its unary judgment")
        };
        assert_eq!(input.admission_work(), charged);
        assert_eq!(input.egraph().node_count(), 2);

        let mut reference = EGraph::new();
        let child = add(
            &mut reference,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
            Vec::new(),
        );
        let root = add(
            &mut reference,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(2)),
            vec![child],
        );
        let SemanticInputDecision::Proven(reference) =
            SemanticTransitionInput::admit(reference, root, limits, || false)
        else {
            panic!("reference term admission")
        };
        assert_eq!(input.exact_key(), reference.exact_key());

        let (decision, output_work) = bundle.admit_output_at(0, limits, || false);
        let SemanticInputDecision::Proven(output_input) = decision else {
            panic!("the relation result must be admitted for its projection")
        };
        assert_eq!(output_input.admission_work(), output_work);
        assert_eq!(output_input.egraph().node_count(), 1);
        let mut leaf_graph = EGraph::new();
        let leaf = add(
            &mut leaf_graph,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
            Vec::new(),
        );
        let SemanticInputDecision::Proven(leaf_reference) =
            SemanticTransitionInput::admit(leaf_graph, leaf, limits, || false)
        else {
            panic!("reference leaf admission")
        };
        assert_eq!(output_input.exact_key(), leaf_reference.exact_key());
        assert!(matches!(
            bundle
                .admit_unary_query_at(0, &image, TheoryConstructorId(0), limits, || false)
                .0,
            SemanticInputDecision::Undetermined {
                reason: SemanticMatchUndetermined::InvalidImageEvidence,
                ..
            }
        ));

        for limited in [
            SemanticInputLimits { nodes: 1, ..limits },
            SemanticInputLimits { bytes: 1, ..limits },
            SemanticInputLimits { work: 0, ..limits },
        ] {
            assert!(matches!(
                bundle
                    .admit_unary_query_at(0, &image, TheoryConstructorId(2), limited, || false)
                    .0,
                SemanticInputDecision::Undetermined { .. }
            ));
        }
        assert!(matches!(
            bundle
                .admit_unary_query_at(0, &image, TheoryConstructorId(2), limits, || true)
                .0,
            SemanticInputDecision::Undetermined {
                reason: SemanticMatchUndetermined::Cancelled,
                ..
            }
        ));
    }

    fn add_raw_theory_operator(
        egraph: &mut EGraph<FramedSemanticOperator>,
        exact: Vec<u8>,
        children: Vec<EClassId>,
    ) -> EClassId {
        egraph.add(ENode::new(
            FramedSemanticOperator::new(
                THEORY_OPERATOR_DISCRIMINANT,
                vec![THEORY_OPERATOR_DOMAIN.to_vec(), exact],
            ),
            children,
        ))
    }

    #[test]
    fn positional_native_view_borrows_exact_signature_and_every_child() {
        let mut image = signature_image();
        image.constructors.push(TheoryConstructorImageV1 {
            id: TheoryConstructorId(3),
            domain: vec![TheorySortId(2); 3],
            codomain: TheorySortId(2),
            grammar: Some(mettail_grammar_core::TheoryGrammarConstructorV1 {
                category: mettail_grammar_core::CategoryId(17),
                constructor: mettail_grammar_core::ConstructorId(29),
            }),
        });
        let mut egraph = EGraph::new();
        let zero =
            add(&mut egraph, TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)), vec![]);
        let one =
            add(&mut egraph, TheoryImageOperatorV1::Constructor(TheoryConstructorId(1)), vec![]);
        let root = add(
            &mut egraph,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(3)),
            vec![zero, one, zero],
        );
        let mut work = 5;
        let view = theory_positional_native_view(
            &image,
            &egraph,
            root,
            TheorySortId(2),
            &mut work,
            9,
            &mut || false,
        )
        .expect("valid positional head")
        .expect("supported constructor");
        let TheoryPositionalNativeView::Constructor { signature, children } = view else {
            panic!("constructor is not a native literal");
        };
        assert!(std::ptr::eq(signature, &image.constructors[3]));
        assert_eq!(children, &[zero, one, zero]);
        assert_eq!(children.as_ptr(), egraph.nodes(root)[0].children.as_ptr());
        assert_eq!(work, 9, "charge all three slots, including the repeated vertex");
    }

    #[test]
    fn positional_native_view_rejects_wrong_constructor_evidence() {
        let image = signature_image();
        let mut egraph = EGraph::new();
        let child =
            add(&mut egraph, TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)), vec![]);
        for (exact, children, expected) in [
            (vec![0, 2, 0, 0, 0], vec![], 2),       // wrong arity
            (vec![0, 0, 0, 0, 0], vec![], 1),       // wrong codomain
            (vec![0, 9, 0, 0, 0], vec![], 2),       // missing identifier
            (vec![0, 0, 0, 0], vec![], 2),          // short identifier
            (vec![0, 0, 0, 0, 0, 0], vec![], 2),    // trailing byte
            (vec![0, 2, 0, 0, 0], vec![child], 99), // missing expected sort
        ] {
            let root = add_raw_theory_operator(&mut egraph, exact, children);
            assert_eq!(
                theory_positional_native_view(
                    &image,
                    &egraph,
                    root,
                    TheorySortId(expected),
                    &mut 0,
                    100,
                    &mut || false
                ),
                Err(SemanticMatchUndetermined::InvalidImageEvidence)
            );
        }
        let mut changed = image.clone();
        changed.constructors[0].id = TheoryConstructorId(1);
        assert_eq!(
            theory_positional_native_view(
                &changed,
                &egraph,
                child,
                TheorySortId(2),
                &mut 0,
                100,
                &mut || false
            ),
            Err(SemanticMatchUndetermined::InvalidImageEvidence)
        );
        changed = image;
        changed.sorts[2].id = TheorySortId(1);
        assert_eq!(
            theory_positional_native_view(
                &changed,
                &egraph,
                child,
                TheorySortId(2),
                &mut 0,
                100,
                &mut || false
            ),
            Err(SemanticMatchUndetermined::InvalidImageEvidence)
        );
    }

    #[test]
    fn positional_native_view_decodes_exact_native_values_and_work() {
        let mut image = signature_image();
        image.sorts.push(sort(
            16,
            TheorySortKindImageV1::Syntax {
                literal: Some(TheoryLiteralCarrierV1::Rational),
            },
        ));
        image.sorts.push(sort(
            17,
            TheorySortKindImageV1::Syntax {
                literal: Some(TheoryLiteralCarrierV1::FixedPoint),
            },
        ));
        let mut egraph = EGraph::new();
        for (sort, value, expected, units) in [
            (0, TheoryLiteralV1::String("a💡z".into()), RuntimeLiteralRef::String("a💡z"), 7),
            (0, TheoryLiteralV1::String(String::new()), RuntimeLiteralRef::String(""), 1),
            (1, TheoryLiteralV1::Integer(i128::MIN), RuntimeLiteralRef::Integer(i128::MIN), 1),
            (1, TheoryLiteralV1::Integer(i128::MAX), RuntimeLiteralRef::Integer(i128::MAX), 1),
            (
                1,
                TheoryLiteralV1::BigInt(vec![0, 0x80]),
                RuntimeLiteralRef::BigInt(&[0, 0x80]),
                3,
            ),
            (
                16,
                TheoryLiteralV1::BigRat {
                    numerator: vec![0xff],
                    denominator: vec![3],
                },
                RuntimeLiteralRef::BigRat { numerator: &[0xff], denominator: &[3] },
                3,
            ),
            (
                17,
                TheoryLiteralV1::FixedPoint { unscaled: vec![0], scale: 4 },
                RuntimeLiteralRef::FixedPoint { unscaled: &[0], scale: 4 },
                2,
            ),
            (14, TheoryLiteralV1::Boolean(false), RuntimeLiteralRef::Boolean(false), 1),
            (14, TheoryLiteralV1::Boolean(true), RuntimeLiteralRef::Boolean(true), 1),
        ] {
            let sort = TheorySortId(sort);
            let root = add(&mut egraph, TheoryImageOperatorV1::Literal { sort, value }, vec![]);
            let mut work = 0;
            assert_eq!(
                theory_positional_native_view(
                    &image,
                    &egraph,
                    root,
                    sort,
                    &mut work,
                    units,
                    &mut || false
                ),
                Ok(Some(TheoryPositionalNativeView::Literal { sort, value: expected }))
            );
            assert_eq!(work, units);
            assert_eq!(
                theory_positional_native_view(
                    &image,
                    &egraph,
                    root,
                    TheorySortId(2),
                    &mut 0,
                    100,
                    &mut || false
                ),
                Err(SemanticMatchUndetermined::InvalidImageEvidence)
            );
        }
    }

    #[test]
    fn positional_native_view_decodes_bytes_float_and_unit_literals() {
        let mut image = signature_image();
        for (id, carrier) in [
            (16, TheoryLiteralCarrierV1::Bytes),
            (17, TheoryLiteralCarrierV1::Float),
            (18, TheoryLiteralCarrierV1::Unit),
        ] {
            image
                .sorts
                .push(sort(id, TheorySortKindImageV1::Syntax { literal: Some(carrier) }));
        }
        let mut egraph = EGraph::new();
        let nan = f64::NAN.to_bits();
        for (sort, value, expected, units) in [
            (
                16,
                TheoryLiteralV1::Bytes(vec![0, 0xff]),
                RuntimeLiteralRef::Bytes(&[0, 0xff]),
                3,
            ),
            (16, TheoryLiteralV1::Bytes(Vec::new()), RuntimeLiteralRef::Bytes(&[]), 1),
            (17, TheoryLiteralV1::FloatBits(nan), RuntimeLiteralRef::FloatBits(nan), 1),
            (18, TheoryLiteralV1::Unit, RuntimeLiteralRef::Unit, 1),
        ] {
            let sort = TheorySortId(sort);
            let root = add(&mut egraph, TheoryImageOperatorV1::Literal { sort, value }, vec![]);
            let mut work = 0;
            assert_eq!(
                theory_positional_native_view(
                    &image,
                    &egraph,
                    root,
                    sort,
                    &mut work,
                    units,
                    &mut || false
                ),
                Ok(Some(TheoryPositionalNativeView::Literal { sort, value: expected }))
            );
            assert_eq!(work, units);
            assert_eq!(
                theory_positional_native_view(
                    &image,
                    &egraph,
                    root,
                    TheorySortId(2),
                    &mut 0,
                    100,
                    &mut || false
                ),
                Err(SemanticMatchUndetermined::InvalidImageEvidence)
            );
        }
        // A Bytes frame that claims more bytes than it holds is invalid
        // evidence, as for String. A Float or Unit payload of another length
        // is no view, as for Integer.
        for (sort, exact, expected) in [
            (
                16,
                vec![5, 16, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 7],
                Err(SemanticMatchUndetermined::InvalidImageEvidence),
            ),
            (17, vec![5, 17, 0, 0, 0, 3, 0, 0, 0], Ok(None)),
            (18, vec![5, 18, 0, 0, 0, 5, 0], Ok(None)),
        ] {
            let root = add_raw_theory_operator(&mut egraph, exact, vec![]);
            assert_eq!(
                theory_positional_native_view(
                    &image,
                    &egraph,
                    root,
                    TheorySortId(sort),
                    &mut 0,
                    100,
                    &mut || false
                ),
                expected
            );
        }
    }

    #[test]
    fn positional_native_view_preserves_literal_refusal_order() {
        let image = signature_image();
        let mut egraph = EGraph::new();
        let child =
            add(&mut egraph, TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)), vec![]);
        let invalid_frame_with_child =
            egraph.add(ENode::new(FramedSemanticOperator::new(0, vec![]), vec![child]));
        let mut work = 0;
        assert_eq!(
            runtime_literal_ref(
                &image,
                &egraph,
                invalid_frame_with_child,
                TheorySortId(99),
                &mut work,
                1,
                &mut || false
            ),
            Ok(None)
        );
        assert_eq!(work, 1, "child refusal precedes framing and literal-sort validation");
        assert_eq!(
            runtime_literal_ref(&image, &egraph, child, TheorySortId(99), &mut 0, 1, &mut || false),
            Ok(None)
        );
        for (exact, sort) in [
            (vec![5, 1, 0, 0, 0, 2, 0], 1),      // short Integer
            (vec![5, 14, 0, 0, 0, 4, 2], 14),    // noncanonical Boolean
            (vec![5, 14, 0, 0, 0, 4, 1, 0], 14), // trailing Boolean
            (vec![5, 0, 0, 0, 0, 4, 1], 0),      // wrong declared carrier
        ] {
            let root = add_raw_theory_operator(&mut egraph, exact, vec![]);
            let mut work = 0;
            assert_eq!(
                runtime_literal_ref(
                    &image,
                    &egraph,
                    root,
                    TheorySortId(sort),
                    &mut work,
                    1,
                    &mut || false
                ),
                Ok(None)
            );
            assert_eq!(work, 1);
            assert_eq!(
                theory_positional_native_view(
                    &image,
                    &egraph,
                    root,
                    TheorySortId(sort),
                    &mut 0,
                    1,
                    &mut || false
                ),
                Ok(None)
            );
        }
    }

    #[test]
    fn positional_native_view_charges_string_bytes_before_utf8_validation() {
        let image = signature_image();
        let mut egraph = EGraph::new();
        let invalid_utf8 = add_raw_theory_operator(
            &mut egraph,
            vec![5, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0xff],
            vec![],
        );
        for (limit, expected, expected_work) in [
            (1, SemanticMatchUndetermined::WorkBudgetExhausted, 1),
            (2, SemanticMatchUndetermined::InvalidImageEvidence, 2),
        ] {
            let mut work = 0;
            assert_eq!(
                runtime_literal_ref(
                    &image,
                    &egraph,
                    invalid_utf8,
                    TheorySortId(0),
                    &mut work,
                    limit,
                    &mut || false
                ),
                Err(expected)
            );
            assert_eq!(work, expected_work);
            work = 0;
            assert_eq!(
                theory_positional_native_view(
                    &image,
                    &egraph,
                    invalid_utf8,
                    TheorySortId(0),
                    &mut work,
                    limit,
                    &mut || false
                ),
                Err(expected)
            );
            assert_eq!(work, expected_work);
        }
        let wrong_length = add_raw_theory_operator(
            &mut egraph,
            vec![5, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, b'a'],
            vec![],
        );
        let mut work = 0;
        assert_eq!(
            runtime_literal_ref(
                &image,
                &egraph,
                wrong_length,
                TheorySortId(0),
                &mut work,
                100,
                &mut || false
            ),
            Err(SemanticMatchUndetermined::InvalidImageEvidence)
        );
        assert_eq!(work, 1);
        let mut calls = 0;
        work = 0;
        assert_eq!(
            runtime_literal_ref(
                &image,
                &egraph,
                invalid_utf8,
                TheorySortId(0),
                &mut work,
                100,
                &mut || {
                    calls += 1;
                    calls == 2
                }
            ),
            Err(SemanticMatchUndetermined::Cancelled)
        );
        assert_eq!((work, calls), (1, 2));
    }

    #[test]
    fn positional_native_view_checks_public_root_and_resource_boundaries() {
        let image = signature_image();
        let mut egraph = EGraph::new();
        let zero =
            add(&mut egraph, TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)), vec![]);
        for (initial, limit) in [(0, 0), (2, 1), (u64::MAX, u64::MAX - 1), (u64::MAX, u64::MAX)] {
            let mut work = initial;
            assert_eq!(
                theory_positional_native_view(
                    &image,
                    &egraph,
                    zero,
                    TheorySortId(2),
                    &mut work,
                    limit,
                    &mut || false
                ),
                Err(SemanticMatchUndetermined::WorkBudgetExhausted)
            );
            assert_eq!(work, initial);
        }
        let mut work = 0;
        assert_eq!(
            theory_positional_native_view(
                &image,
                &egraph,
                zero,
                TheorySortId(2),
                &mut work,
                100,
                &mut || true
            ),
            Err(SemanticMatchUndetermined::Cancelled)
        );
        assert_eq!(work, 0);
        assert_eq!(
            theory_positional_native_view(
                &image,
                &egraph,
                EClassId(u32::MAX),
                TheorySortId(2),
                &mut 0,
                100,
                &mut || false
            ),
            Err(SemanticMatchUndetermined::InvalidImageEvidence)
        );
        let one =
            add(&mut egraph, TheoryImageOperatorV1::Constructor(TheoryConstructorId(1)), vec![]);
        egraph.merge(zero, one);
        assert_eq!(
            theory_positional_native_view(
                &image,
                &egraph,
                zero,
                TheorySortId(2),
                &mut 0,
                100,
                &mut || false
            ),
            Err(SemanticMatchUndetermined::InvalidImageEvidence)
        );
    }

    #[test]
    fn positional_native_view_keeps_unsupported_and_invalid_frames_distinct() {
        let image = signature_image();
        let mut egraph = EGraph::new();
        for (operator, sort) in [
            (TheoryImageOperatorV1::Abstraction { sort: TheorySortId(7) }, 7),
            (
                TheoryImageOperatorV1::Collection {
                    sort: TheorySortId(13),
                    element: TheorySortId(4),
                    kind: CollectionKind::PathMap,
                },
                13,
            ),
        ] {
            let root = add(&mut egraph, operator, vec![]);
            assert_eq!(
                theory_positional_native_view(
                    &image,
                    &egraph,
                    root,
                    TheorySortId(sort),
                    &mut 0,
                    100,
                    &mut || false
                ),
                Ok(None)
            );
        }
        for operator in [
            FramedSemanticOperator::new(
                0,
                vec![THEORY_OPERATOR_DOMAIN.to_vec(), vec![0, 0, 0, 0, 0]],
            ),
            FramedSemanticOperator::new(
                THEORY_OPERATOR_DISCRIMINANT,
                vec![vec![], vec![0, 0, 0, 0, 0]],
            ),
            FramedSemanticOperator::new(
                THEORY_OPERATOR_DISCRIMINANT,
                vec![THEORY_OPERATOR_DOMAIN.to_vec()],
            ),
            FramedSemanticOperator::new(
                THEORY_OPERATOR_DISCRIMINANT,
                vec![THEORY_OPERATOR_DOMAIN.to_vec(), vec![], vec![]],
            ),
            FramedSemanticOperator::new(
                THEORY_OPERATOR_DISCRIMINANT,
                vec![THEORY_OPERATOR_DOMAIN.to_vec(), vec![]],
            ),
        ] {
            let root = egraph.add(ENode::leaf(operator));
            assert_eq!(
                theory_positional_native_view(
                    &image,
                    &egraph,
                    root,
                    TheorySortId(2),
                    &mut 0,
                    100,
                    &mut || false
                ),
                Err(SemanticMatchUndetermined::InvalidImageEvidence)
            );
        }
    }

    #[test]
    fn positional_native_view_decodes_collections_and_products() {
        let image = signature_image();
        let mut egraph = EGraph::new();
        let zero =
            add(&mut egraph, TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)), vec![]);
        let seven = add(
            &mut egraph,
            TheoryImageOperatorV1::Literal {
                sort: TheorySortId(1),
                value: TheoryLiteralV1::Integer(7),
            },
            vec![],
        );
        let pair = add(
            &mut egraph,
            TheoryImageOperatorV1::Product { sort: TheorySortId(4) },
            vec![zero, seven],
        );
        let mut work = 0;
        assert_eq!(
            theory_positional_native_view(
                &image,
                &egraph,
                pair,
                TheorySortId(4),
                &mut work,
                3,
                &mut || false
            ),
            Ok(Some(TheoryPositionalNativeView::Product {
                sort: TheorySortId(4),
                children: &[zero, seven],
            }))
        );
        assert_eq!(work, 3);
        for (sort, element, kind, children) in [
            (3, 2, CollectionKind::List, vec![zero, zero]),
            (3, 2, CollectionKind::List, Vec::new()),
            (11, 2, CollectionKind::Bag, vec![zero]),
            (12, 4, CollectionKind::Map, vec![pair]),
        ] {
            let (sort, element) = (TheorySortId(sort), TheorySortId(element));
            let root = add(
                &mut egraph,
                TheoryImageOperatorV1::Collection { sort, element, kind },
                children.clone(),
            );
            let units = 1 + children.len() as u64;
            let mut work = 0;
            assert_eq!(
                theory_positional_native_view(
                    &image,
                    &egraph,
                    root,
                    sort,
                    &mut work,
                    units,
                    &mut || false
                ),
                Ok(Some(TheoryPositionalNativeView::Collection {
                    sort,
                    element,
                    kind,
                    children: children.as_slice(),
                }))
            );
            assert_eq!(work, units);
        }
        // A collection at another collection sort, a collection whose kind is
        // not the kind of its sort, and a product with a missing factor are
        // invalid evidence.
        let list = add(
            &mut egraph,
            TheoryImageOperatorV1::Collection {
                sort: TheorySortId(3),
                element: TheorySortId(2),
                kind: CollectionKind::List,
            },
            vec![zero],
        );
        let bag_at_list_sort = add(
            &mut egraph,
            TheoryImageOperatorV1::Collection {
                sort: TheorySortId(3),
                element: TheorySortId(2),
                kind: CollectionKind::Bag,
            },
            vec![zero],
        );
        let short_pair = add(
            &mut egraph,
            TheoryImageOperatorV1::Product { sort: TheorySortId(4) },
            vec![zero],
        );
        for (root, sort) in [(list, 11), (bag_at_list_sort, 3), (short_pair, 4)] {
            assert_eq!(
                theory_positional_native_view(
                    &image,
                    &egraph,
                    root,
                    TheorySortId(sort),
                    &mut 0,
                    100,
                    &mut || false
                ),
                Err(SemanticMatchUndetermined::InvalidImageEvidence)
            );
        }
    }

    fn comprehension_image() -> TheorySemanticImageV1 {
        let mut image = signature_image();
        image.constructors.push(TheoryConstructorImageV1 {
            id: TheoryConstructorId(3),
            domain: vec![TheorySortId(3)],
            codomain: TheorySortId(2),
            grammar: None,
        });
        image.constructors.push(TheoryConstructorImageV1 {
            id: TheoryConstructorId(4),
            domain: vec![TheorySortId(2), TheorySortId(2)],
            codomain: TheorySortId(2),
            grammar: None,
        });
        let variables = vec![
            mettail_grammar_core::TheoryImageVariableV1 {
                id: TheoryVariableId(0),
                sort: TheorySortId(3),
                role: mettail_grammar_core::TheoryVariableRoleV1::Input,
                context_index: None,
                binding_role:
                    mettail_grammar_core::rewrite_family::binding_roles::BindingRole::OrdinaryValue,
                dependency_scope: Vec::new(),
                local_binder: false,
            },
            mettail_grammar_core::TheoryImageVariableV1 {
                id: TheoryVariableId(1),
                sort: TheorySortId(3),
                role: mettail_grammar_core::TheoryVariableRoleV1::Derived,
                context_index: None,
                binding_role:
                    mettail_grammar_core::rewrite_family::binding_roles::BindingRole::OrdinaryValue,
                dependency_scope: Vec::new(),
                local_binder: false,
            },
            mettail_grammar_core::TheoryImageVariableV1 {
                id: TheoryVariableId(2),
                sort: TheorySortId(2),
                role: mettail_grammar_core::TheoryVariableRoleV1::Binder,
                context_index: None,
                binding_role:
                    mettail_grammar_core::rewrite_family::binding_roles::BindingRole::OrdinaryValue,
                dependency_scope: Vec::new(),
                local_binder: false,
            },
            mettail_grammar_core::TheoryImageVariableV1 {
                id: TheoryVariableId(3),
                sort: TheorySortId(2),
                role: mettail_grammar_core::TheoryVariableRoleV1::Binder,
                context_index: None,
                binding_role:
                    mettail_grammar_core::rewrite_family::binding_roles::BindingRole::OrdinaryValue,
                dependency_scope: Vec::new(),
                local_binder: false,
            },
            mettail_grammar_core::TheoryImageVariableV1 {
                id: TheoryVariableId(4),
                sort: TheorySortId(11),
                role: mettail_grammar_core::TheoryVariableRoleV1::Remainder,
                context_index: None,
                binding_role:
                    mettail_grammar_core::rewrite_family::binding_roles::BindingRole::OrdinaryValue,
                dependency_scope: Vec::new(),
                local_binder: false,
            },
        ];
        let slot = |sort, variable| mettail_grammar_core::TheoryImageTermNodeV1 {
            sort: TheorySortId(sort),
            form: TheoryImageTermFormV1::Slot(TheoryVariableId(variable)),
        };
        let apply =
            |sort, operator, arguments, remainder| mettail_grammar_core::TheoryImageTermNodeV1 {
                sort: TheorySortId(sort),
                form: TheoryImageTermFormV1::Apply {
                    operator,
                    arguments,
                    slots: Vec::new(),
                    remainder,
                    pathmap_mode: None,
                },
            };
        let bag = TheoryImageOperatorV1::Collection {
            sort: TheorySortId(11),
            element: TheorySortId(2),
            kind: CollectionKind::Bag,
        };
        let terms = vec![
            slot(3, 0),
            apply(
                2,
                TheoryImageOperatorV1::Constructor(TheoryConstructorId(3)),
                vec![mettail_grammar_core::TheoryTermId(0)],
                None,
            ),
            slot(3, 1),
            slot(2, 2),
            slot(2, 3),
            apply(
                2,
                TheoryImageOperatorV1::Constructor(TheoryConstructorId(4)),
                vec![mettail_grammar_core::TheoryTermId(3), mettail_grammar_core::TheoryTermId(4)],
                None,
            ),
            mettail_grammar_core::TheoryImageTermNodeV1 {
                sort: TheorySortId(11),
                form: TheoryImageTermFormV1::Map {
                    sources: vec![
                        mettail_grammar_core::TheoryTermId(0),
                        mettail_grammar_core::TheoryTermId(2),
                    ],
                    parameters: vec![TheoryVariableId(2), TheoryVariableId(3)],
                    body: mettail_grammar_core::TheoryTermId(5),
                },
            },
            apply(
                11,
                bag.clone(),
                vec![mettail_grammar_core::TheoryTermId(1), mettail_grammar_core::TheoryTermId(6)],
                Some(TheoryVariableId(4)),
            ),
            apply(
                2,
                TheoryImageOperatorV1::Constructor(TheoryConstructorId(2)),
                vec![mettail_grammar_core::TheoryTermId(4)],
                None,
            ),
            mettail_grammar_core::TheoryImageTermNodeV1 {
                sort: TheorySortId(11),
                form: TheoryImageTermFormV1::Map {
                    sources: vec![mettail_grammar_core::TheoryTermId(2)],
                    parameters: vec![TheoryVariableId(3)],
                    body: mettail_grammar_core::TheoryTermId(8),
                },
            },
            apply(11, bag, vec![mettail_grammar_core::TheoryTermId(9)], Some(TheoryVariableId(4))),
        ];
        image.rules.push(TheoryRuleProgramV1 {
            id: TheoryRuleProgramId(0),
            origin: TheoryRuleOriginV1::Rewrite { source: 0 },
            disposition: TheoryRuleDispositionV1::Executable,
            name: "correlated-map".into(),
            variables,
            terms,
            premises: Vec::new(),
            premise_roots: Vec::new(),
            left: mettail_grammar_core::TheoryTermId(7),
            right: mettail_grammar_core::TheoryTermId(10),
            charge: mettail_grammar_core::TheoryWorkChargeV1 {
                pattern_nodes: 11,
                template_nodes: 11,
                premise_nodes: 0,
                variable_slots: 5,
            },
        });
        image
            .actions
            .push(mettail_grammar_core::TheoryActionImageV1 {
                id: TheoryActionId(0),
                domain: vec![TheorySortId(11)],
                codomain: TheorySortId(11),
                transitions: vec![TheoryRuleProgramId(0)],
                effect: TheoryEffectId(0),
                effect_class: SemanticEffectClassV1::Pure,
                required_rights: LanguageRights::from_rights([LanguageRight::Reduce]),
                grade: TheorySortId(2),
                execution: mettail_grammar_core::TheoryActionExecutionImageV1::OneStep,
            });
        image
    }

    fn add_canonical_bag(
        image: &TheorySemanticImageV1,
        egraph: &mut EGraph<FramedSemanticOperator>,
        mut children: Vec<EClassId>,
    ) -> EClassId {
        let operator = TheoryImageOperatorV1::Collection {
            sort: TheorySortId(11),
            element: TheorySortId(2),
            kind: CollectionKind::Bag,
        };
        let mut work = 0;
        canonicalize_collection_children(
            CollectionCanonicalization {
                image,
                operator: &operator,
                pathmap_mode: None,
                limits: TermConstructionLimits {
                    work: 100_000,
                    nodes: 1_000,
                    bytes: 1 << 20,
                },
            },
            egraph,
            &mut children,
            &mut work,
            &mut || false,
        )
        .expect("canonical test bag");
        add(egraph, operator, children)
    }

    fn add(
        egraph: &mut EGraph<FramedSemanticOperator>,
        operator: TheoryImageOperatorV1,
        children: Vec<EClassId>,
    ) -> EClassId {
        egraph.add(ENode::new(theory_operator_to_machine(&operator), children))
    }

    fn add_pathmap(
        egraph: &mut EGraph<FramedSemanticOperator>,
        operator: &TheoryImageOperatorV1,
        mode: PathMapModeV1,
        entries: Vec<EClassId>,
    ) -> EClassId {
        let marker = add(
            egraph,
            TheoryImageOperatorV1::PathMapMode { sort: TheorySortId(13), mode },
            Vec::new(),
        );
        let mut children = vec![marker];
        children.extend(entries);
        add(egraph, operator.clone(), children)
    }

    fn semantic_limits() -> SemanticTransitionLimits {
        SemanticTransitionLimits {
            work: 100_000,
            normalization_steps: 1_000,
            outputs: 8,
            frontier: 64,
            proofs: 16,
            proof_nodes: 1_000,
            term_nodes: 1_000,
            term_bytes: 64 * 1024,
            output_nodes: 1_000,
            output_bytes: 64 * 1024,
        }
    }

    fn intrinsic_rule() -> TheoryRuleProgramV1 {
        use mettail_grammar_core::TheoryVariableRoleV1::{Derived, Input};
        let declarations = [
            (0, 0, Input),
            (1, 1, Input),
            (2, 1, Input),
            (3, 0, Input),
            (4, 15, Input),
            (5, 0, Derived),
            (6, 1, Derived),
            (7, 14, Derived),
            (8, 0, Derived),
            (9, 1, Derived),
            (10, 0, Derived),
            (11, 14, Derived),
            (12, 1, Input),
            (13, 1, Input),
        ];
        let variable_slots = declarations.len() as u32;
        TheoryRuleProgramV1 {
            id: TheoryRuleProgramId(0),
            origin: TheoryRuleOriginV1::Rewrite { source: 0 },
            disposition: TheoryRuleDispositionV1::Executable,
            name: "intrinsic-contract".into(),
            variables: declarations
                .into_iter()
                .map(|(id, sort, role)| mettail_grammar_core::TheoryImageVariableV1 {
                    id: TheoryVariableId(id),
                    sort: TheorySortId(sort),
                    role,
context_index: None, binding_role: mettail_grammar_core::rewrite_family::binding_roles::BindingRole::OrdinaryValue, dependency_scope: Vec::new(), local_binder: false,
})
                .collect(),
            terms: Vec::new(),
            premises: Vec::new(),
            premise_roots: Vec::new(),
            left: mettail_grammar_core::TheoryTermId(0),
            right: mettail_grammar_core::TheoryTermId(0),
            charge: mettail_grammar_core::TheoryWorkChargeV1 {
                pattern_nodes: 0,
                template_nodes: 0,
                premise_nodes: 1,
                variable_slots,
            },
        }
    }

    fn test_literal(
        egraph: &mut EGraph<FramedSemanticOperator>,
        sort: u32,
        value: TheoryLiteralV1,
    ) -> EClassId {
        add(
            egraph,
            TheoryImageOperatorV1::Literal { sort: TheorySortId(sort), value },
            Vec::new(),
        )
    }

    fn assert_intrinsic_receipt(
        receipt: &SemanticIntrinsicReceiptV1,
        opcode: SemanticIntrinsicOpcodeV1,
        inputs: usize,
        outputs: usize,
    ) {
        assert_eq!(receipt.opcode, opcode);
        assert_eq!(receipt.inputs.len(), inputs);
        assert_eq!(receipt.outputs.len(), outputs);
        assert!(receipt.inputs.iter().all(|key| !key.is_empty()));
        assert!(receipt.outputs.iter().all(|key| !key.is_empty()));
        assert!(receipt.work > 0);
    }

    fn intrinsic_output<'a>(proven: &'a ProvenIntrinsic, variable: u32) -> EClassId {
        proven
            .bindings
            .iter()
            .find(|(candidate, _)| *candidate == TheoryVariableId(variable))
            .map(|(_, value)| *value)
            .expect("declared intrinsic output")
    }

    #[test]
    fn closed_intrinsics_execute_unicode_and_exact_term_contracts() {
        let image = signature_image();
        let rule = intrinsic_rule();
        let mut egraph = EGraph::new();
        let text = test_literal(&mut egraph, 0, TheoryLiteralV1::String("a💡z".into()));
        let same_text = test_literal(&mut egraph, 0, TheoryLiteralV1::String("a💡z".into()));
        let one = test_literal(&mut egraph, 1, TheoryLiteralV1::Integer(1));
        let five = test_literal(&mut egraph, 1, TheoryLiteralV1::Integer(5));
        let six = test_literal(&mut egraph, 1, TheoryLiteralV1::Integer(6));
        let piece_a = test_literal(&mut egraph, 0, TheoryLiteralV1::String("a".into()));
        let piece_lamp = test_literal(&mut egraph, 0, TheoryLiteralV1::String("💡".into()));
        let piece_z = test_literal(&mut egraph, 0, TheoryLiteralV1::String("z".into()));
        let pieces = add(
            &mut egraph,
            TheoryImageOperatorV1::Collection {
                sort: TheorySortId(15),
                element: TheorySortId(0),
                kind: CollectionKind::List,
            },
            vec![piece_a, piece_lamp, piece_z],
        );
        let substitution = vec![
            (TheoryVariableId(0), text),
            (TheoryVariableId(1), one),
            (TheoryVariableId(2), five),
            (TheoryVariableId(3), same_text),
            (TheoryVariableId(4), pieces),
            (TheoryVariableId(12), six),
            (TheoryVariableId(13), five),
        ];
        let mut work = 0;
        let mut run = |intrinsic: TheoryImageIntrinsicV1| {
            execute_intrinsic(
                &image,
                &rule,
                &intrinsic,
                &substitution,
                &mut egraph,
                &mut work,
                semantic_limits(),
                &mut || false,
            )
            .expect("well-typed intrinsic execution")
            .expect("intrinsic premise must hold")
        };

        let at_end = run(TheoryImageIntrinsicV1::Utf8AtEnd {
            text: TheoryVariableId(0),
            cursor: TheoryVariableId(12),
            output: TheoryVariableId(7),
        });
        assert_intrinsic_receipt(&at_end.receipt, SemanticIntrinsicOpcodeV1::Utf8AtEnd, 2, 1);
        let scalar = run(TheoryImageIntrinsicV1::Utf8ScalarAt {
            text: TheoryVariableId(0),
            cursor: TheoryVariableId(1),
            scalar: TheoryVariableId(5),
            next_cursor: TheoryVariableId(6),
        });
        assert_intrinsic_receipt(&scalar.receipt, SemanticIntrinsicOpcodeV1::Utf8ScalarAt, 2, 2);
        let slice = run(TheoryImageIntrinsicV1::Utf8Slice {
            text: TheoryVariableId(0),
            start: TheoryVariableId(1),
            end: TheoryVariableId(2),
            output: TheoryVariableId(8),
        });
        assert_intrinsic_receipt(&slice.receipt, SemanticIntrinsicOpcodeV1::Utf8Slice, 3, 1);
        let sum = run(TheoryImageIntrinsicV1::CheckedNatAdd {
            left: TheoryVariableId(1),
            right: TheoryVariableId(13),
            output: TheoryVariableId(9),
        });
        assert_intrinsic_receipt(&sum.receipt, SemanticIntrinsicOpcodeV1::CheckedNatAdd, 2, 1);
        let concatenated = run(TheoryImageIntrinsicV1::Utf8ConcatMany {
            pieces: TheoryVariableId(4),
            output: TheoryVariableId(10),
        });
        assert_intrinsic_receipt(
            &concatenated.receipt,
            SemanticIntrinsicOpcodeV1::Utf8ConcatMany,
            1,
            1,
        );
        let equal = run(TheoryImageIntrinsicV1::ExactTermEq {
            left: TheoryVariableId(0),
            right: TheoryVariableId(3),
            output: TheoryVariableId(11),
        });
        assert_intrinsic_receipt(&equal.receipt, SemanticIntrinsicOpcodeV1::ExactTermEq, 2, 1);

        let mut decode_work = 0;
        let decode = |value, sort, decode_work: &mut u64| {
            runtime_literal_ref(
                &image,
                &egraph,
                value,
                TheorySortId(sort),
                decode_work,
                100_000,
                &mut || false,
            )
            .expect("canonical output literal")
            .expect("literal output")
        };
        assert!(matches!(
            decode(intrinsic_output(&at_end, 7), 14, &mut decode_work),
            RuntimeLiteralRef::Boolean(true)
        ));
        assert!(matches!(
            decode(intrinsic_output(&scalar, 5), 0, &mut decode_work),
            RuntimeLiteralRef::String("💡")
        ));
        assert!(matches!(
            decode(intrinsic_output(&scalar, 6), 1, &mut decode_work),
            RuntimeLiteralRef::Integer(5)
        ));
        assert!(matches!(
            decode(intrinsic_output(&slice, 8), 0, &mut decode_work),
            RuntimeLiteralRef::String("💡")
        ));
        assert!(matches!(
            decode(intrinsic_output(&sum, 9), 1, &mut decode_work),
            RuntimeLiteralRef::Integer(6)
        ));
        assert!(matches!(
            decode(intrinsic_output(&concatenated, 10), 0, &mut decode_work),
            RuntimeLiteralRef::String("a💡z")
        ));
        assert!(matches!(
            decode(intrinsic_output(&equal, 11), 14, &mut decode_work),
            RuntimeLiteralRef::Boolean(true)
        ));
    }

    #[test]
    fn closed_intrinsic_checked_nat_add_preserves_maximum_and_refuses_overflow() {
        let image = signature_image();
        let rule = intrinsic_rule();
        for (left, right, expected) in [
            (0, 0, Some(0)),
            (i128::MAX, 0, Some(i128::MAX)),
            (i128::MAX - 1, 1, Some(i128::MAX)),
            (i128::MAX, 1, None),
            (1, i128::MAX, None),
            (i128::MAX, i128::MAX, None),
            (-1, 0, None),
            (0, -1, None),
        ] {
            let mut graph = EGraph::new();
            let lhs = test_literal(&mut graph, 1, TheoryLiteralV1::Integer(left));
            let rhs = test_literal(&mut graph, 1, TheoryLiteralV1::Integer(right));
            let mut work = 0;
            let result = execute_intrinsic(
                &image,
                &rule,
                &TheoryImageIntrinsicV1::CheckedNatAdd {
                    left: TheoryVariableId(1),
                    right: TheoryVariableId(13),
                    output: TheoryVariableId(9),
                },
                &vec![(TheoryVariableId(1), lhs), (TheoryVariableId(13), rhs)],
                &mut graph,
                &mut work,
                semantic_limits(),
                &mut || false,
            )
            .expect("bounded arithmetic has a complete relation result");
            match (result, expected) {
                (None, None) => {},
                (Some(proven), Some(expected)) => {
                    assert_intrinsic_receipt(
                        &proven.receipt,
                        SemanticIntrinsicOpcodeV1::CheckedNatAdd,
                        2,
                        1,
                    );
                    let output = runtime_literal_ref(
                        &image,
                        &graph,
                        intrinsic_output(&proven, 9),
                        TheorySortId(1),
                        &mut work,
                        semantic_limits().work,
                        &mut || false,
                    )
                    .expect("admitted output")
                    .expect("integer output");
                    assert!(
                        matches!(output, RuntimeLiteralRef::Integer(actual) if actual == expected)
                    );
                },
                _ => panic!("checked natural addition mismatch for {left} + {right}"),
            }
        }
    }

    #[test]
    fn closed_intrinsics_refute_invalid_naturals_and_boundaries_and_fail_closed_on_limits() {
        let image = signature_image();
        let rule = intrinsic_rule();
        let mut egraph = EGraph::new();
        let text = test_literal(&mut egraph, 0, TheoryLiteralV1::String("a💡z".into()));
        let inside_scalar = test_literal(&mut egraph, 1, TheoryLiteralV1::Integer(2));
        let negative = test_literal(&mut egraph, 1, TheoryLiteralV1::Integer(-1));
        let one = test_literal(&mut egraph, 1, TheoryLiteralV1::Integer(1));
        let piece_a = test_literal(&mut egraph, 0, TheoryLiteralV1::String("ab".into()));
        let piece_b = test_literal(&mut egraph, 0, TheoryLiteralV1::String("cd".into()));
        let pieces = add(
            &mut egraph,
            TheoryImageOperatorV1::Collection {
                sort: TheorySortId(15),
                element: TheorySortId(0),
                kind: CollectionKind::List,
            },
            vec![piece_a, piece_b],
        );

        let scalar_substitution =
            vec![(TheoryVariableId(0), text), (TheoryVariableId(1), inside_scalar)];
        let mut work = 0;
        assert!(execute_intrinsic(
            &image,
            &rule,
            &TheoryImageIntrinsicV1::Utf8ScalarAt {
                text: TheoryVariableId(0),
                cursor: TheoryVariableId(1),
                scalar: TheoryVariableId(5),
                next_cursor: TheoryVariableId(6),
            },
            &scalar_substitution,
            &mut egraph,
            &mut work,
            semantic_limits(),
            &mut || false,
        )
        .expect("an interior byte is a complete semantic refutation")
        .is_none());

        let addition_substitution =
            vec![(TheoryVariableId(1), negative), (TheoryVariableId(13), one)];
        let mut work = 0;
        assert!(execute_intrinsic(
            &image,
            &rule,
            &TheoryImageIntrinsicV1::CheckedNatAdd {
                left: TheoryVariableId(1),
                right: TheoryVariableId(13),
                output: TheoryVariableId(9),
            },
            &addition_substitution,
            &mut egraph,
            &mut work,
            semantic_limits(),
            &mut || false,
        )
        .expect("negative integers are outside the natural-number relation")
        .is_none());

        let pieces_substitution = vec![(TheoryVariableId(4), pieces)];
        let mut bounded = semantic_limits();
        bounded.output_bytes = 3;
        let mut work = 0;
        assert!(matches!(
            execute_intrinsic(
                &image,
                &rule,
                &TheoryImageIntrinsicV1::Utf8ConcatMany {
                    pieces: TheoryVariableId(4),
                    output: TheoryVariableId(10),
                },
                &pieces_substitution,
                &mut egraph,
                &mut work,
                bounded,
                &mut || false,
            ),
            Err(SemanticMatchUndetermined::OutputLimitExceeded)
        ));

        let mut work = 0;
        assert!(matches!(
            execute_intrinsic(
                &image,
                &rule,
                &TheoryImageIntrinsicV1::ExactTermEq {
                    left: TheoryVariableId(0),
                    right: TheoryVariableId(0),
                    output: TheoryVariableId(11),
                },
                &vec![(TheoryVariableId(0), text)],
                &mut egraph,
                &mut work,
                semantic_limits(),
                &mut || true,
            ),
            Err(SemanticMatchUndetermined::Cancelled)
        ));

        let mut exhausted = semantic_limits();
        exhausted.work = 0;
        let mut work = 0;
        assert!(matches!(
            execute_intrinsic(
                &image,
                &rule,
                &TheoryImageIntrinsicV1::ExactTermEq {
                    left: TheoryVariableId(0),
                    right: TheoryVariableId(0),
                    output: TheoryVariableId(11),
                },
                &vec![(TheoryVariableId(0), text)],
                &mut egraph,
                &mut work,
                exhausted,
                &mut || false,
            ),
            Err(SemanticMatchUndetermined::WorkBudgetExhausted)
        ));
    }

    fn comprehension_input(
        image: &TheorySemanticImageV1,
        complete: bool,
    ) -> SemanticTransitionInput {
        let mut egraph = EGraph::new();
        let zero = add(
            &mut egraph,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
            Vec::new(),
        );
        let one = add(
            &mut egraph,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(1)),
            Vec::new(),
        );
        let wrapped_zero = add(
            &mut egraph,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(2)),
            vec![zero],
        );
        let wrapped_one = add(
            &mut egraph,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(2)),
            vec![one],
        );
        let drivers = add(
            &mut egraph,
            TheoryImageOperatorV1::Collection {
                sort: TheorySortId(3),
                element: TheorySortId(2),
                kind: CollectionKind::List,
            },
            vec![zero, one],
        );
        let driver = add(
            &mut egraph,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(3)),
            vec![drivers],
        );
        let first_pair = add(
            &mut egraph,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(4)),
            vec![zero, wrapped_zero],
        );
        let second_pair = add(
            &mut egraph,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(4)),
            vec![one, wrapped_one],
        );
        let mut elements = vec![one, driver, first_pair];
        if complete {
            elements.push(second_pair);
        }
        let root = add_canonical_bag(image, &mut egraph, elements);
        match SemanticTransitionInput::admit(
            egraph,
            root,
            SemanticInputLimits {
                work: 10_000,
                nodes: 1_000,
                bytes: 64 * 1024,
            },
            || false,
        ) {
            SemanticInputDecision::Proven(input) => input,
            _ => panic!("admit comprehension input"),
        }
    }

    fn validate(
        image: &TheorySemanticImageV1,
        egraph: &EGraph<FramedSemanticOperator>,
        root: EClassId,
        sort: TheorySortId,
        work_limit: u64,
    ) -> Result<(), SemanticMatchUndetermined> {
        HornEvaluator {
            image,
            egraph,
            work: 0,
            work_limit,
            ground_key_nodes: usize::MAX,
            ground_key_bytes: usize::MAX,
            ground_key_limit_reason: SemanticMatchUndetermined::WorkBudgetExhausted,
            is_cancelled: || false,
            synthetic_terms: Vec::new(),
            lexical_scopes: Vec::new(),
            collection_states: Vec::new(),
            comprehension_states: Vec::new(),
            derived_collections: Vec::new(),
            next_activation: 0,
            scope_openings: Default::default(),
        }
        .validate_ground_term(root, sort)
    }

    #[test]
    fn correlated_exact_zip_captures_and_rhs_map_splices() {
        let image = comprehension_image();
        let matcher = SemanticTransitionMatcher::restore(&image)
            .expect("restore generalized comprehension rule");
        let rights = LanguageRights::from_rights([LanguageRight::Reduce]);
        let decision = matcher.execute_action(
            SemanticActionExecutionRequest {
                image: &image,
                action: TheoryActionId(0),
                granted_rights: &rights,
                input: comprehension_input(&image, true),
                limits: semantic_limits(),
            },
            || false,
        );
        let SemanticTransitionDecision::Proven(proven) = decision else {
            panic!("the complete correlated collection must rewrite");
        };
        assert_eq!(proven.transitions.len(), 1);
        let (mut egraph, transitions) = proven.into_parts();
        let transition = &transitions[0];

        let zero = add(
            &mut egraph,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
            Vec::new(),
        );
        let one = add(
            &mut egraph,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(1)),
            Vec::new(),
        );
        let wrapped_zero = add(
            &mut egraph,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(2)),
            vec![zero],
        );
        let wrapped_one = add(
            &mut egraph,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(2)),
            vec![one],
        );
        let expected_derived = add(
            &mut egraph,
            TheoryImageOperatorV1::Collection {
                sort: TheorySortId(3),
                element: TheorySortId(2),
                kind: CollectionKind::List,
            },
            vec![wrapped_zero, wrapped_one],
        );
        let derived = transition
            .substitution
            .get(TheoryVariableId(1))
            .expect("the exact-zip derived source must be published");
        assert!(egraph.equiv(derived, expected_derived));

        let double_wrapped_zero = add(
            &mut egraph,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(2)),
            vec![wrapped_zero],
        );
        let double_wrapped_one = add(
            &mut egraph,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(2)),
            vec![wrapped_one],
        );
        let expected_output = add_canonical_bag(
            &image,
            &mut egraph,
            vec![one, double_wrapped_zero, double_wrapped_one],
        );
        assert!(egraph.equiv(transition.output, expected_output));
        assert!(transition.substitution.get(TheoryVariableId(2)).is_none());
        assert!(transition.substitution.get(TheoryVariableId(3)).is_none());
    }

    #[test]
    fn correlated_exact_zip_rejects_truncation_reuse_and_partial_effects() {
        let image = comprehension_image();
        let matcher = SemanticTransitionMatcher::restore(&image)
            .expect("restore generalized comprehension rule");
        let rights = LanguageRights::from_rights([LanguageRight::Reduce]);
        assert!(matches!(
            matcher.execute_action(
                SemanticActionExecutionRequest {
                    image: &image,
                    action: TheoryActionId(0),
                    granted_rights: &rights,
                    input: comprehension_input(&image, false),
                    limits: semantic_limits(),
                },
                || false,
            ),
            SemanticTransitionDecision::Refuted {
                reason: SemanticMatchRefutation::NoTransition,
                ..
            }
        ));

        assert!(matches!(
            matcher.execute_action(
                SemanticActionExecutionRequest {
                    image: &image,
                    action: TheoryActionId(0),
                    granted_rights: &rights,
                    input: comprehension_input(&image, true),
                    limits: semantic_limits(),
                },
                || true,
            ),
            SemanticTransitionDecision::Undetermined {
                reason: SemanticMatchUndetermined::Cancelled,
                ..
            }
        ));

        let input = comprehension_input(&image, true);
        let mut limits = semantic_limits();
        limits.work = input.admission_work();
        assert!(matches!(
            matcher.execute_action(
                SemanticActionExecutionRequest {
                    image: &image,
                    action: TheoryActionId(0),
                    granted_rights: &rights,
                    input,
                    limits,
                },
                || false,
            ),
            SemanticTransitionDecision::Undetermined {
                reason: SemanticMatchUndetermined::WorkBudgetExhausted,
                ..
            }
        ));
    }

    #[test]
    fn rhs_exact_zip_rejects_mismatched_source_lengths() {
        let image = comprehension_image();
        let rule = &image.rules[0];
        let mut egraph = EGraph::new();
        assert!(egraph.set_additional_node_budget(64));
        let zero = add(
            &mut egraph,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
            Vec::new(),
        );
        let one = add(
            &mut egraph,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(1)),
            Vec::new(),
        );
        let left = add(
            &mut egraph,
            TheoryImageOperatorV1::Collection {
                sort: TheorySortId(3),
                element: TheorySortId(2),
                kind: CollectionKind::List,
            },
            vec![zero, one],
        );
        let right = add(
            &mut egraph,
            TheoryImageOperatorV1::Collection {
                sort: TheorySortId(3),
                element: TheorySortId(2),
                kind: CollectionKind::List,
            },
            vec![zero],
        );
        let mut work = 0;
        assert_eq!(
            instantiate_rule_term(
                TermInstantiation {
                    image: &image,
                    terms: &rule.terms,
                    variables: &rule.variables,
                    substitution: &vec![(TheoryVariableId(0), left), (TheoryVariableId(1), right),],
                    root: mettail_grammar_core::TheoryTermId(6),
                    limits: TermConstructionLimits {
                        work: 10_000,
                        nodes: 64,
                        bytes: 64 * 1024,
                    },
                },
                &mut egraph,
                &mut work,
                &mut || false,
            ),
            Err(SemanticMatchUndetermined::InvalidImageEvidence)
        );
    }

    #[test]
    fn rhs_map_construction_is_stack_safe_for_wide_sources() {
        std::thread::Builder::new()
            .stack_size(64 * 1024)
            .spawn(|| {
                let image = comprehension_image();
                let rule = &image.rules[0];
                let mut egraph = EGraph::new();
                assert!(egraph.set_additional_node_budget(64));
                let zero = add(
                    &mut egraph,
                    TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
                    Vec::new(),
                );
                let source = add(
                    &mut egraph,
                    TheoryImageOperatorV1::Collection {
                        sort: TheorySortId(3),
                        element: TheorySortId(2),
                        kind: CollectionKind::List,
                    },
                    vec![zero; 20_000],
                );
                let mut work = 0;
                let output = instantiate_rule_term(
                    TermInstantiation {
                        image: &image,
                        terms: &rule.terms,
                        variables: &rule.variables,
                        substitution: &vec![(TheoryVariableId(1), source)],
                        root: mettail_grammar_core::TheoryTermId(9),
                        limits: TermConstructionLimits {
                            work: 500_000,
                            nodes: 64,
                            bytes: 64 * 1024 * 1024,
                        },
                    },
                    &mut egraph,
                    &mut work,
                    &mut || false,
                )
                .expect("iterative pmap construction must fit on a 64 KiB thread stack");
                let (_, elements) = concrete_collection_elements(
                    &image,
                    &egraph,
                    output,
                    TheorySortId(11),
                    &mut work,
                    500_000,
                    &mut || false,
                )
                .expect("inspect mapped bag");
                assert_eq!(elements.len(), 20_000);
            })
            .expect("spawn small-stack map test")
            .join()
            .expect("wide map construction must not overflow its stack");
    }

    fn horn_variable(activation: u64, variable: u32, sort: u32) -> HornTermRef {
        HornTermRef::Variable {
            variable: ScopedClauseVariable {
                activation,
                variable: TheoryVariableId(variable),
            },
            sort: TheorySortId(sort),
        }
    }

    fn horn_ground(class: EClassId, sort: u32) -> HornTermRef {
        HornTermRef::Ground { class, sort: TheorySortId(sort) }
    }

    #[test]
    fn reachable_projection_state_is_bounded_by_reachable_classes_only() {
        let mut source = EGraph::new();
        let root = add(
            &mut source,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
            Vec::new(),
        );
        for id in 1..=1_024 {
            add(
                &mut source,
                TheoryImageOperatorV1::Constructor(TheoryConstructorId(id)),
                Vec::new(),
            );
        }
        let mut work = 0;
        let (projected, remap) = project_reachable_egraph(
            &source,
            &[root],
            &mut work,
            ProjectionLimits {
                work: 2,
                nodes: 1,
                bytes: 1_024,
                limit_reason: SemanticMatchUndetermined::InputLimitExceeded,
            },
            &mut || false,
        )
        .expect("one reachable leaf must fit independently of unrelated classes");
        assert_eq!(work, 2);
        assert_eq!(projected.node_count(), 1);
        assert_eq!(remap.len(), 1);
        assert_eq!(
            projected
                .nodes(remapped_eclass(&remap, root).expect("root remap"))
                .len(),
            1
        );
    }

    #[test]
    fn complete_runtime_sort_signatures_validate_every_structural_operator() {
        let image = signature_image();
        let mut egraph = EGraph::new();
        let zero = add(
            &mut egraph,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
            Vec::new(),
        );
        let integer = add(
            &mut egraph,
            TheoryImageOperatorV1::Literal {
                sort: TheorySortId(1),
                value: TheoryLiteralV1::Integer(7),
            },
            Vec::new(),
        );
        let string = add(
            &mut egraph,
            TheoryImageOperatorV1::Literal {
                sort: TheorySortId(0),
                value: TheoryLiteralV1::String("seven".into()),
            },
            Vec::new(),
        );
        let abstraction = add(
            &mut egraph,
            TheoryImageOperatorV1::Abstraction { sort: TheorySortId(7) },
            vec![zero, zero],
        );
        let multiple_abstraction = add(
            &mut egraph,
            TheoryImageOperatorV1::Abstraction { sort: TheorySortId(9) },
            vec![zero, zero],
        );
        let substitution = add(
            &mut egraph,
            TheoryImageOperatorV1::Substitution {
                sort: TheorySortId(2),
                function: TheorySortId(7),
            },
            vec![abstraction, zero],
        );
        let list = add(
            &mut egraph,
            TheoryImageOperatorV1::Collection {
                sort: TheorySortId(3),
                element: TheorySortId(2),
                kind: CollectionKind::List,
            },
            vec![zero],
        );
        let pair = add(
            &mut egraph,
            TheoryImageOperatorV1::Product { sort: TheorySortId(4) },
            vec![zero, integer],
        );
        let source = add(
            &mut egraph,
            TheoryImageOperatorV1::Collection {
                sort: TheorySortId(5),
                element: TheorySortId(4),
                kind: CollectionKind::List,
            },
            vec![pair],
        );
        for (root, sort) in [
            (zero, 2),
            (integer, 1),
            (string, 0),
            (abstraction, 7),
            (multiple_abstraction, 9),
            (substitution, 2),
            (list, 3),
            (pair, 4),
            (source, 5),
        ] {
            validate(&image, &egraph, root, TheorySortId(sort), 1_000)
                .expect("declared operator signature must validate");
        }
    }

    #[test]
    fn runtime_sort_validation_rejects_forged_carriers_and_signatures() {
        let image = signature_image();
        let mut egraph = EGraph::new();
        let zero = add(
            &mut egraph,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
            Vec::new(),
        );
        let wrong_literal = add(
            &mut egraph,
            TheoryImageOperatorV1::Literal {
                sort: TheorySortId(0),
                value: TheoryLiteralV1::Integer(7),
            },
            Vec::new(),
        );
        let wrong_collection = add(
            &mut egraph,
            TheoryImageOperatorV1::Collection {
                sort: TheorySortId(3),
                element: TheorySortId(1),
                kind: CollectionKind::List,
            },
            vec![zero],
        );
        let abstraction = add(
            &mut egraph,
            TheoryImageOperatorV1::Abstraction { sort: TheorySortId(7) },
            vec![zero, zero],
        );
        let wrong_substitution = add(
            &mut egraph,
            TheoryImageOperatorV1::Substitution {
                sort: TheorySortId(2),
                function: TheorySortId(8),
            },
            vec![abstraction, wrong_literal],
        );
        let wrong_product = add(
            &mut egraph,
            TheoryImageOperatorV1::Product { sort: TheorySortId(4) },
            vec![zero, zero],
        );
        let judgment = add(
            &mut egraph,
            TheoryImageOperatorV1::Judgment { judgment: TheoryJudgmentId(0) },
            vec![zero],
        );

        for (root, sort) in [
            (wrong_literal, 0),
            (wrong_collection, 3),
            (wrong_substitution, 2),
            (wrong_product, 4),
            (judgment, 2),
        ] {
            assert_eq!(
                validate(&image, &egraph, root, TheorySortId(sort), 1_000),
                Err(SemanticMatchUndetermined::InvalidImageEvidence),
            );
        }
        assert_eq!(
            validate(&image, &egraph, zero, TheorySortId(10), 1_000),
            Err(SemanticMatchUndetermined::InvalidImageEvidence),
        );
    }

    #[test]
    fn pathmap_application_contract_is_explicit_and_mode_directed() {
        let image = signature_image();
        let pathmap = TheoryImageOperatorV1::Collection {
            sort: TheorySortId(13),
            element: TheorySortId(4),
            kind: CollectionKind::PathMap,
        };

        let neutral =
            runtime_operator_signature(&image, &pathmap, Some(PathMapModeV1::NeutralEmpty))
                .expect("neutral PathMap signature");
        assert!(matches!(
            neutral.children,
            RuntimeChildSortContract::Fixed(ref sorts) if sorts.is_empty()
        ));

        let set = runtime_operator_signature(&image, &pathmap, Some(PathMapModeV1::Set))
            .expect("set PathMap signature");
        assert!(matches!(set.children, RuntimeChildSortContract::Homogeneous(TheorySortId(2))));

        let map = runtime_operator_signature(&image, &pathmap, Some(PathMapModeV1::Map))
            .expect("map PathMap signature");
        assert!(matches!(map.children, RuntimeChildSortContract::Homogeneous(TheorySortId(4))));

        let polymorphic = runtime_operator_signature(&image, &pathmap, None)
            .expect("mode-polymorphic PathMap signature");
        assert!(matches!(polymorphic.children, RuntimeChildSortContract::RemainderOnly));

        let list = TheoryImageOperatorV1::Collection {
            sort: TheorySortId(3),
            element: TheorySortId(2),
            kind: CollectionKind::List,
        };
        assert_eq!(
            runtime_operator_signature(&image, &list, Some(PathMapModeV1::Set)).err(),
            Some(SemanticMatchUndetermined::InvalidImageEvidence),
        );
    }

    #[test]
    fn ground_pathmap_admission_preserves_all_modes_and_rejects_forgery() {
        let image = signature_image();
        let mut egraph = EGraph::new();
        let key = add(
            &mut egraph,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
            Vec::new(),
        );
        let value = add(
            &mut egraph,
            TheoryImageOperatorV1::Literal {
                sort: TheorySortId(1),
                value: TheoryLiteralV1::Integer(7),
            },
            Vec::new(),
        );
        let pair = add(
            &mut egraph,
            TheoryImageOperatorV1::Product { sort: TheorySortId(4) },
            vec![key, value],
        );
        let operator = TheoryImageOperatorV1::Collection {
            sort: TheorySortId(13),
            element: TheorySortId(4),
            kind: CollectionKind::PathMap,
        };
        let neutral = add_pathmap(&mut egraph, &operator, PathMapModeV1::NeutralEmpty, Vec::new());
        let set = add_pathmap(&mut egraph, &operator, PathMapModeV1::Set, vec![key]);
        let map = add_pathmap(&mut egraph, &operator, PathMapModeV1::Map, vec![pair]);
        for root in [neutral, set, map] {
            validate(&image, &egraph, root, TheorySortId(13), 1_000)
                .expect("each explicit PathMap mode must be admitted exactly");
        }

        let missing_marker = add(&mut egraph, operator.clone(), Vec::new());
        let duplicate_set = add_pathmap(&mut egraph, &operator, PathMapModeV1::Set, vec![key, key]);
        let malformed_map = add_pathmap(&mut egraph, &operator, PathMapModeV1::Map, vec![key]);
        let nonempty_neutral =
            add_pathmap(&mut egraph, &operator, PathMapModeV1::NeutralEmpty, vec![key]);
        for root in [missing_marker, duplicate_set, malformed_map, nonempty_neutral] {
            assert_eq!(
                validate(&image, &egraph, root, TheorySortId(13), 1_000),
                Err(SemanticMatchUndetermined::InvalidImageEvidence),
            );
        }
    }

    #[test]
    fn freshness_is_free_occurrence_with_abstraction_shielding() {
        let mut egraph = EGraph::new();
        let needle = add(
            &mut egraph,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
            Vec::new(),
        );
        let other = add(
            &mut egraph,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(1)),
            Vec::new(),
        );
        let bound = add(
            &mut egraph,
            TheoryImageOperatorV1::Abstraction { sort: TheorySortId(7) },
            vec![needle, needle],
        );
        let free = add(
            &mut egraph,
            TheoryImageOperatorV1::Abstraction { sort: TheorySortId(7) },
            vec![other, needle],
        );

        let mut work = 0;
        assert!(freshness_holds(&egraph, needle, bound, &mut work, 64, &mut || false)
            .expect("bound occurrences are shielded"));
        let mut work = 0;
        assert!(!freshness_holds(&egraph, needle, free, &mut work, 64, &mut || false)
            .expect("an unshielded occurrence is free"));
        let mut work = 0;
        assert_eq!(
            freshness_holds(&egraph, needle, free, &mut work, 64, &mut || true),
            Err(SemanticMatchUndetermined::Cancelled),
        );
    }

    #[test]
    fn wide_ground_terms_are_charged_before_child_vector_allocation() {
        let image = signature_image();
        let mut egraph = EGraph::new();
        let zero = add(
            &mut egraph,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
            Vec::new(),
        );
        let wide = add(
            &mut egraph,
            TheoryImageOperatorV1::Collection {
                sort: TheorySortId(3),
                element: TheorySortId(2),
                kind: CollectionKind::List,
            },
            vec![zero; 32],
        );
        assert_eq!(
            validate(&image, &egraph, wide, TheorySortId(3), 2),
            Err(SemanticMatchUndetermined::WorkBudgetExhausted),
        );
    }

    #[test]
    fn horn_ordered_row_unification_binds_the_exact_suffix() {
        let image = signature_image();
        let mut egraph = EGraph::new();
        let zero = add(
            &mut egraph,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
            Vec::new(),
        );
        let one = add(
            &mut egraph,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(1)),
            Vec::new(),
        );
        let operator = TheoryImageOperatorV1::Collection {
            sort: TheorySortId(3),
            element: TheorySortId(2),
            kind: CollectionKind::List,
        };
        let subject = add(&mut egraph, operator.clone(), vec![zero, one]);
        let tail = horn_variable(7, 0, 3);
        let mut evaluator = HornEvaluator {
            image: &image,
            egraph: &egraph,
            work: 0,
            work_limit: 10_000,
            ground_key_nodes: usize::MAX,
            ground_key_bytes: usize::MAX,
            ground_key_limit_reason: SemanticMatchUndetermined::WorkBudgetExhausted,
            is_cancelled: || false,
            synthetic_terms: Vec::new(),
            lexical_scopes: Vec::new(),
            collection_states: Vec::new(),
            comprehension_states: Vec::new(),
            derived_collections: Vec::new(),
            next_activation: 100,
            scope_openings: Default::default(),
        };
        let pattern = evaluator
            .synthetic_collection(
                TheorySortId(3),
                theory_operator_to_machine(&operator),
                CollectionKind::List,
                vec![horn_ground(zero, 2)],
                Some(tail),
                None,
            )
            .expect("allocate ordered row pattern");
        let solutions = evaluator
            .unify_all(&[(pattern, horn_ground(subject, 3))], &Vec::new(), 16)
            .expect("unify ordered row");
        assert_eq!(solutions.len(), 1);
        let view = evaluator
            .view(tail, &solutions[0])
            .expect("view exact suffix");
        let HornTermForm::Application { arguments, collection, remainder, .. } = view.form else {
            panic!("the ordered remainder must be a list");
        };
        assert_eq!(collection, Some(CollectionKind::List));
        assert_eq!(remainder, None);
        assert_eq!(arguments, vec![horn_ground(one, 2)]);
    }

    #[test]
    fn horn_unordered_row_unification_enumerates_selection_and_exact_complement() {
        let image = signature_image();
        let mut egraph = EGraph::new();
        let zero = add(
            &mut egraph,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
            Vec::new(),
        );
        let one = add(
            &mut egraph,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(1)),
            Vec::new(),
        );
        let operator = TheoryImageOperatorV1::Collection {
            sort: TheorySortId(11),
            element: TheorySortId(2),
            kind: CollectionKind::Bag,
        };
        let subject = add(&mut egraph, operator.clone(), vec![zero, one]);
        let selected = horn_variable(7, 0, 2);
        let remainder = horn_variable(7, 1, 11);
        let mut evaluator = HornEvaluator {
            image: &image,
            egraph: &egraph,
            work: 0,
            work_limit: 10_000,
            ground_key_nodes: usize::MAX,
            ground_key_bytes: usize::MAX,
            ground_key_limit_reason: SemanticMatchUndetermined::WorkBudgetExhausted,
            is_cancelled: || false,
            synthetic_terms: Vec::new(),
            lexical_scopes: Vec::new(),
            collection_states: Vec::new(),
            comprehension_states: Vec::new(),
            derived_collections: Vec::new(),
            next_activation: 100,
            scope_openings: Default::default(),
        };
        let pattern = evaluator
            .synthetic_collection(
                TheorySortId(11),
                theory_operator_to_machine(&operator),
                CollectionKind::Bag,
                vec![selected],
                Some(remainder),
                None,
            )
            .expect("allocate unordered row pattern");
        let solutions = evaluator
            .unify_all(&[(pattern, horn_ground(subject, 11))], &Vec::new(), 16)
            .expect("unify unordered row");
        assert_eq!(solutions.len(), 2);

        let mut selections = Vec::new();
        for solution in &solutions {
            let selected_view = evaluator.view(selected, solution).expect("view selection");
            let HornTermRef::Ground { class: selected_class, .. } = selected_view.term else {
                panic!("selection must be ground");
            };
            let remainder_view = evaluator
                .view(remainder, solution)
                .expect("view complement");
            let HornTermForm::Application {
                arguments,
                collection: Some(CollectionKind::Bag),
                remainder: None,
                ..
            } = remainder_view.form
            else {
                panic!("complement must be one closed bag");
            };
            let [complement] = arguments.as_slice() else {
                panic!("complement must preserve one occurrence");
            };
            let HornTermRef::Ground { class: complement_class, .. } = complement else {
                panic!("complement occurrence must be ground");
            };
            selections.push((selected_class, *complement_class));
        }
        selections.sort_unstable();
        assert_eq!(selections, vec![(zero, one), (one, zero)]);
    }

    #[test]
    fn horn_open_rows_share_a_fresh_non_capturing_residual() {
        let image = signature_image();
        let mut egraph = EGraph::new();
        let zero = add(
            &mut egraph,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
            Vec::new(),
        );
        let one = add(
            &mut egraph,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(1)),
            Vec::new(),
        );
        let operator = TheoryImageOperatorV1::Collection {
            sort: TheorySortId(11),
            element: TheorySortId(2),
            kind: CollectionKind::Bag,
        };
        let left_tail = horn_variable(7, 0, 11);
        let right_tail = horn_variable(8, 0, 11);
        let mut evaluator = HornEvaluator {
            image: &image,
            egraph: &egraph,
            work: 0,
            work_limit: 10_000,
            ground_key_nodes: usize::MAX,
            ground_key_bytes: usize::MAX,
            ground_key_limit_reason: SemanticMatchUndetermined::WorkBudgetExhausted,
            is_cancelled: || false,
            synthetic_terms: Vec::new(),
            lexical_scopes: Vec::new(),
            collection_states: Vec::new(),
            comprehension_states: Vec::new(),
            derived_collections: Vec::new(),
            next_activation: 100,
            scope_openings: Default::default(),
        };
        let left = evaluator
            .synthetic_collection(
                TheorySortId(11),
                theory_operator_to_machine(&operator),
                CollectionKind::Bag,
                vec![horn_ground(zero, 2)],
                Some(left_tail),
                None,
            )
            .expect("allocate left row");
        let right = evaluator
            .synthetic_collection(
                TheorySortId(11),
                theory_operator_to_machine(&operator),
                CollectionKind::Bag,
                vec![horn_ground(one, 2)],
                Some(right_tail),
                None,
            )
            .expect("allocate right row");
        let solutions = evaluator
            .unify_all(&[(left, right)], &Vec::new(), 16)
            .expect("unify two open rows");
        assert_eq!(solutions.len(), 1);

        let left_view = evaluator
            .view(left_tail, &solutions[0])
            .expect("view left tail");
        let right_view = evaluator
            .view(right_tail, &solutions[0])
            .expect("view right tail");
        let HornTermForm::Application {
            arguments: left_arguments,
            remainder: Some(left_residual),
            ..
        } = left_view.form
        else {
            panic!("left tail must retain the shared residual");
        };
        let HornTermForm::Application {
            arguments: right_arguments,
            remainder: Some(right_residual),
            ..
        } = right_view.form
        else {
            panic!("right tail must retain the shared residual");
        };
        assert_eq!(left_arguments, vec![horn_ground(one, 2)]);
        assert_eq!(right_arguments, vec![horn_ground(zero, 2)]);
        assert_eq!(left_residual, right_residual);
        let HornTermRef::Variable { variable: residual, .. } = left_residual else {
            panic!("the residual must remain a fresh row variable");
        };
        assert_ne!(residual.activation, 7);
        assert_ne!(residual.activation, 8);
    }

    #[test]
    fn horn_row_unification_bounds_branching_and_cancellation_without_partial_results() {
        let image = signature_image();
        let mut egraph = EGraph::new();
        let zero = add(
            &mut egraph,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
            Vec::new(),
        );
        let one = add(
            &mut egraph,
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(1)),
            Vec::new(),
        );
        let operator = TheoryImageOperatorV1::Collection {
            sort: TheorySortId(11),
            element: TheorySortId(2),
            kind: CollectionKind::Bag,
        };
        let subject = add(&mut egraph, operator.clone(), vec![zero, one]);
        let mut bounded = HornEvaluator {
            image: &image,
            egraph: &egraph,
            work: 0,
            work_limit: 10_000,
            ground_key_nodes: usize::MAX,
            ground_key_bytes: usize::MAX,
            ground_key_limit_reason: SemanticMatchUndetermined::WorkBudgetExhausted,
            is_cancelled: || false,
            synthetic_terms: Vec::new(),
            lexical_scopes: Vec::new(),
            collection_states: Vec::new(),
            comprehension_states: Vec::new(),
            derived_collections: Vec::new(),
            next_activation: 100,
            scope_openings: Default::default(),
        };
        let pattern = bounded
            .synthetic_collection(
                TheorySortId(11),
                theory_operator_to_machine(&operator),
                CollectionKind::Bag,
                vec![horn_variable(7, 0, 2)],
                Some(horn_variable(7, 1, 11)),
                None,
            )
            .expect("allocate bounded pattern");
        assert_eq!(
            bounded.unify_all(&[(pattern, horn_ground(subject, 11))], &Vec::new(), 1),
            Err(SemanticMatchUndetermined::FrontierLimitExceeded),
        );

        let mut cancelled = HornEvaluator {
            image: &image,
            egraph: &egraph,
            work: 0,
            work_limit: 10_000,
            ground_key_nodes: usize::MAX,
            ground_key_bytes: usize::MAX,
            ground_key_limit_reason: SemanticMatchUndetermined::WorkBudgetExhausted,
            is_cancelled: || true,
            synthetic_terms: Vec::new(),
            lexical_scopes: Vec::new(),
            collection_states: Vec::new(),
            comprehension_states: Vec::new(),
            derived_collections: Vec::new(),
            next_activation: 100,
            scope_openings: Default::default(),
        };
        assert_eq!(
            cancelled.unify_all(&[(horn_ground(zero, 2), horn_ground(zero, 2))], &Vec::new(), 16,),
            Err(SemanticMatchUndetermined::Cancelled),
        );
    }

    #[test]
    fn horn_unification_is_stack_safe_at_twenty_thousand_constructor_layers() {
        std::thread::Builder::new()
            .stack_size(64 * 1024)
            .spawn(|| {
                let image = signature_image();
                let mut egraph = EGraph::new();
                let mut root = add(
                    &mut egraph,
                    TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
                    Vec::new(),
                );
                for _ in 0..20_000 {
                    root = add(
                        &mut egraph,
                        TheoryImageOperatorV1::Constructor(TheoryConstructorId(2)),
                        vec![root],
                    );
                }
                let mut evaluator = HornEvaluator {
                    image: &image,
                    egraph: &egraph,
                    work: 0,
                    work_limit: 200_000,
                    ground_key_nodes: usize::MAX,
                    ground_key_bytes: usize::MAX,
                    ground_key_limit_reason: SemanticMatchUndetermined::WorkBudgetExhausted,
                    is_cancelled: || false,
                    synthetic_terms: Vec::new(),
                    lexical_scopes: Vec::new(),
                    collection_states: Vec::new(),
                    comprehension_states: Vec::new(),
                    derived_collections: Vec::new(),
                    next_activation: 0,
                    scope_openings: Default::default(),
                };
                assert_eq!(
                    evaluator
                        .unify_all(&[(horn_ground(root, 2), horn_ground(root, 2))], &Vec::new(), 1,)
                        .expect("unify deep ground terms")
                        .len(),
                    1,
                );
            })
            .expect("spawn small-stack unifier test")
            .join()
            .expect("small-stack unifier test must not overflow");
    }
}

#[cfg(test)]
mod graph_carrier_tests {
    use mettail_grammar_core::{TheoryImageTermNodeV1, TheoryTermId};
    use proptest::prelude::*;

    use super::*;

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(48))]

        #[test]
        fn graph_carrier_selection_observes_source_origin_and_dense_program_id(rotation in 0usize..8, upper in 0u32..9) {
            let mut image = super::tests::signature_image();
            image.sorts.push(mettail_grammar_core::TheorySortImageV1 {
                id: TheorySortId(image.sorts.len() as u32), kind: TheorySortKindImageV1::RewriteGraph {
                    endpoint: TheorySortId(0), rewrites: vec![0, 3, 7],
                },
            });
            image.rules = (0..8).map(|id| TheoryRuleProgramV1 {
                id: TheoryRuleProgramId(id as u32), origin: TheoryRuleOriginV1::Rewrite { source: ((id + rotation) % 8) as u32 },
                disposition: TheoryRuleDispositionV1::Executable, name: format!("rule{id}"),
                variables: Vec::new(), terms: vec![TheoryImageTermNodeV1 {
                    sort: TheorySortId(0), form: TheoryImageTermFormV1::Apply { operator: TheoryImageOperatorV1::Literal { sort: TheorySortId(0), value: TheoryLiteralV1::Boolean(false) }, arguments: Vec::new(), slots: Vec::new(), remainder: None, pathmap_mode: None },
                }], premises: Vec::new(), premise_roots: Vec::new(), left: TheoryTermId(0), right: TheoryTermId(0),
                charge: mettail_grammar_core::TheoryWorkChargeV1 { pattern_nodes: 1, template_nodes: 1, premise_nodes: 0, variable_slots: 0 },
            }).collect();
            let membership = restore_graph_membership(&image)
                .expect("graph membership restores")
                .expect("the image declares a rewrite graph");
            prop_assert_eq!(membership.len(), 8);
            let graph = image.sorts.last().expect("the graph sort was pushed").id;
            for source in 0u32..8 {
                let position = (source as usize + 8 - rotation) % 8;
                let program = &image.rules[position];
                let named = [0, 3, 7].contains(&source);
                prop_assert_eq!(membership[position], named.then_some(graph));
                let selection = TransitionRuleSelection::RewriteRelation { sort: TheorySortId(0), upper_exclusive: upper, membership: Some(&membership), graph: None };
                prop_assert_eq!(selection.includes(program), Ok(!named && (position as u32) < upper));
                let members = TransitionRuleSelection::RewriteRelation { sort: TheorySortId(0), upper_exclusive: upper, membership: Some(&membership), graph: Some(graph) };
                prop_assert_eq!(members.includes(program), Ok(named && (position as u32) < upper));
                let unlabeled = TransitionRuleSelection::RewriteRelation { sort: TheorySortId(0), upper_exclusive: 8, membership: None, graph: Some(graph) };
                prop_assert_eq!(unlabeled.includes(program), Err(SemanticMatchUndetermined::InvalidImageEvidence));
                prop_assert_eq!(TransitionRuleSelection::ActionRules(&[program.id]).includes(program), Ok(true));
                prop_assert_eq!(TransitionRuleSelection::SelectedPrograms(&[true; 8]).includes(program), Ok(true));
                let mut equation = program.clone();
                equation.origin = TheoryRuleOriginV1::Equation { source: 0, direction: mettail_grammar_core::TheoryRuleDirectionV1::Forward };
                prop_assert_eq!(selection.includes(&equation), Ok(false));
            }
            // A roster member without a registration is refused, and an empty roster needs none.
            prop_assert!(matches!(graph_selection::GraphSelection::restore(&image), Err(TheoryPatternRestoreError::GraphMembership)));
            let mut invalid = image.clone();
            invalid.sorts.last_mut().expect("the graph sort was pushed").kind = TheorySortKindImageV1::RewriteGraph { endpoint: TheorySortId(0), rewrites: Vec::new() };
            prop_assert!(matches!(graph_selection::GraphSelection::restore(&invalid), Ok(Some(_))));
            invalid = image.clone();
            invalid.rules[0].id = TheoryRuleProgramId(8);
            prop_assert_eq!(restore_graph_membership(&invalid), Err(TheoryPatternRestoreError::GraphMembership));
            invalid = image.clone();
            invalid.rules[0].origin = invalid.rules[1].origin;
            prop_assert_eq!(restore_graph_membership(&invalid), Err(TheoryPatternRestoreError::GraphMembership));
            invalid = image.clone();
            invalid.sorts.last_mut().unwrap().kind = TheorySortKindImageV1::RewriteGraph { endpoint: TheorySortId(0), rewrites: vec![8] };
            prop_assert_eq!(restore_graph_membership(&invalid), Err(TheoryPatternRestoreError::GraphMembership));
            invalid = image.clone();
            invalid.sorts.last_mut().expect("the graph sort was pushed").id = TheorySortId(0);
            prop_assert_eq!(restore_graph_membership(&invalid), Err(TheoryPatternRestoreError::GraphMembership));
        }
    }
}
