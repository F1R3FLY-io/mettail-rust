//! Owned atomic descriptors through the original shared classifier and helpers.
//!
//! No grammar normalization, source reconstruction, or literal evaluation takes
//! place here. Literal payloads remain the caller's existing opaque objects.
//! `AtomicClassifierProjection.v` and `UnaryPrefixReaderProjection.v` supply
//! observation/callback correspondence, not installed-parser admission.

use super::atomic::{AtomicDescriptor, AtomicUnaryPrefix};
use super::atomic_projection::{project_legacy_atomic_items, LegacyAtomicObservation};
use super::authored::AuthoredRuleReader;
use super::infix_projection::{try_project_infix_rule_in, InfixProjectionError};
use mettail_ast::grammar_shapes::classify_unary_prefix_shape_in;
use mettail_grammar_core::{
    Associativity, AuthoredLegacyItem, AuthoredNameId, AuthoredRuleId, NonTerminalKind,
};

/// Admit the complete helper domain once, then use the original lazy callbacks.
///
/// The rule handle must belong to this validated reader. Admission prepays the
/// projection, original workers, callbacks, string copies and temporary storage;
/// a no-accounting callback is not a finite runtime resource policy. The existing
/// projection's explicit nonassociativity refusal is propagated: no flags are
/// invented or silently mapped. That profile restriction is not an assertion
/// that atomic classification itself depends on associativity.
///
/// The literal resolver receives the exact retained singleton Category name
/// handle, not a reconstructed identifier or authority inferred from spelling.
/// It runs only at the original classifier's literal site. Header access and
/// native eligibility, when needed, belong to that injected existing resolver.
pub fn derive_authored_atomic<'store, E, L>(
    reader: &AuthoredRuleReader<'store>,
    rule: AuthoredRuleId,
    associativity: Associativity,
    shares_level_with_previous: bool,
    admit: impl FnOnce(&AuthoredRuleReader<'store>, AuthoredRuleId) -> Result<(), E>,
    literal: impl FnOnce(AuthoredNameId) -> Option<L>,
) -> Result<AtomicDescriptor<L>, InfixProjectionError<E>> {
    match try_derive_authored_atomic(
        reader,
        rule,
        associativity,
        shares_level_with_previous,
        admit,
        |name| Ok::<_, std::convert::Infallible>(literal(name)),
    ) {
        Ok(shape) => Ok(shape),
        Err(AuthoredAtomicError::Projection(error)) => Err(error),
        Err(AuthoredAtomicError::Literal(never)) => match never {},
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AuthoredAtomicError<E, L> {
    Projection(InfixProjectionError<E>),
    Literal(L),
}

/// Checked literal resolution at the original lazy singleton-category site.
/// A missing retained observation is an error, not an absent literal shape.
pub fn try_derive_authored_atomic<'store, E, L, F>(
    reader: &AuthoredRuleReader<'store>,
    rule: AuthoredRuleId,
    associativity: Associativity,
    shares_level_with_previous: bool,
    admit: impl FnOnce(&AuthoredRuleReader<'store>, AuthoredRuleId) -> Result<(), E>,
    literal: impl FnOnce(AuthoredNameId) -> Result<Option<L>, F>,
) -> Result<AtomicDescriptor<L>, AuthoredAtomicError<E, F>> {
    try_derive_authored_atomic_retaining(
        reader,
        rule,
        associativity,
        shares_level_with_previous,
        admit,
        literal,
        false,
    )
    .map(|(shape, _)| shape)
}

pub(crate) fn try_derive_authored_atomic_retaining<'store, E, L, F>(
    reader: &AuthoredRuleReader<'store>,
    rule: AuthoredRuleId,
    associativity: Associativity,
    shares_level_with_previous: bool,
    admit: impl FnOnce(&AuthoredRuleReader<'store>, AuthoredRuleId) -> Result<(), E>,
    literal: impl FnOnce(AuthoredNameId) -> Result<Option<L>, F>,
    retain: bool,
) -> Result<
    (AtomicDescriptor<L>, Vec<super::action_occurrence::ActionOccurrence>),
    AuthoredAtomicError<E, F>,
> {
    let view =
        try_project_infix_rule_in(reader, rule, associativity, shares_level_with_previous, admit)
            .map_err(AuthoredAtomicError::Projection)?;
    let items = project_legacy_atomic_items(&reader.rule(rule).items, |item| match item {
        AuthoredLegacyItem::NonTerminal { kind, ident } => {
            LegacyAtomicObservation::NonTerminal { kind: *kind, ident: reader.name(*ident) }
        },
        AuthoredLegacyItem::Terminal(text) => LegacyAtomicObservation::Terminal(text),
        _ => LegacyAtomicObservation::Other,
    });
    // The original name handle of a singleton Category item. The shared classifier
    // calls the literal resolver only when the projected items are exactly one
    // `Category` item, and the projection above maps each authored item to one
    // projected item, so the resolver is called only when this is `Some`.
    let singleton_category = match reader.rule(rule).items.as_slice() {
        [AuthoredLegacyItem::NonTerminal { ident, kind: NonTerminalKind::Category }] => {
            Some(*ident)
        },
        _ => None,
    };
    super::atomic::try_classify_atomic_retaining(
        &view,
        &items,
        || {
            Ok(classify_unary_prefix_shape_in(reader, rule).map(|shape| AtomicUnaryPrefix {
                trigger: shape.trigger,
                operand_category: shape.operand_category,
            }))
        },
        // A rule without a singleton Category item has no patterned-literal reading.
        |_| match singleton_category {
            Some(ident) => literal(ident),
            None => Ok(None),
        },
        retain,
    )
    .map_err(AuthoredAtomicError::Literal)
}
