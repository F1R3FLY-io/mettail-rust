//! Owned observations at the original semantic-action selection sites.
//! The classifier sequence is `collect_action_arms_by_category`'s original
//! binder, collection, atomic, infix priority. No rule syntax is reclassified.

use super::atomic::AtomicDescriptor;
use super::authored_collection::derive_authored_collection_retaining;
use super::authored_declarations::AuthoredDeclarationReader;
use super::authored_descriptors::OwnedWpdaDescriptors;
use super::authored_prefix::{with_authored_context_reader, AuthoredPrefixError};
use super::binder::ActionArgKind;
use mettail_grammar_core::{CategoryId, CollectionKind, GrammarCoreV1};
use std::convert::Infallible;

#[derive(Debug, PartialEq, Eq)]
pub enum AuthoredActionShape {
    /// One selected token, through the existing literal decoder binding.
    Literal,
    /// The original synthetic VarRule, with its native identity worker.
    Variable,
    /// Category names in the original action's operand order.
    Inputs(Vec<AuthoredActionInput>),
    /// The original keyword constructor takes one ANY_CAT argument and
    /// ignores it; its reduction has no semantic inputs.
    Keyword,
    Unsupported(&'static str),
}

#[derive(Debug, PartialEq, Eq)]
pub enum AuthoredActionInput {
    Term(String),
    Collection { category: String, kind: CollectionKind },
}

/// Retain the declaration producer's explicit category binding. Final Core
/// category names are not used as a substitute for this source relation.
pub fn authored_action_categories<P>(
    core: &GrammarCoreV1,
    descriptors: &OwnedWpdaDescriptors<P>,
) -> Result<Vec<CategoryId>, AuthoredPrefixError<Infallible>> {
    let declarations =
        AuthoredDeclarationReader::new(core).map_err(AuthoredPrefixError::Declaration)?;
    authored_synthesis_categories_with_reader(declarations, &descriptors.synthesis)
}

pub(crate) fn authored_action_categories_admitted<P>(
    admitted: mettail_grammar_core::AdmittedRuntimeGrammar<'_>,
    descriptors: &OwnedWpdaDescriptors<P>,
) -> Result<Vec<CategoryId>, AuthoredPrefixError<Infallible>> {
    let declarations = AuthoredDeclarationReader::new_admitted(admitted)
        .map_err(AuthoredPrefixError::Declaration)?;
    authored_synthesis_categories_with_reader(declarations, &descriptors.synthesis)
}

pub fn authored_synthesis_categories<P>(
    core: &GrammarCoreV1,
    synthesis: &super::authored_synthesis::AuthoredSynthesisOutput<P>,
) -> Result<Vec<CategoryId>, AuthoredPrefixError<Infallible>> {
    let declarations =
        AuthoredDeclarationReader::new(core).map_err(AuthoredPrefixError::Declaration)?;
    authored_synthesis_categories_with_reader(declarations, synthesis)
}

fn authored_synthesis_categories_with_reader<P>(
    declarations: AuthoredDeclarationReader<'_>,
    synthesis: &super::authored_synthesis::AuthoredSynthesisOutput<P>,
) -> Result<Vec<CategoryId>, AuthoredPrefixError<Infallible>> {
    synthesis
        .categories
        .iter()
        .enumerate()
        .map(|(index, name)| {
            declarations
                .header()
                .categories
                .iter()
                .enumerate()
                .find(|(_, declaration)| {
                    declarations
                        .rule_reader()
                        .name(declaration.name)
                        .to_string()
                        == *name
                })
                .and_then(|(index, _)| declarations.category_binding(index).copied())
                .ok_or(AuthoredPrefixError::MissingCategoryBinding(index))
        })
        .collect()
}

fn collection_kind(kind: &mettail_ast::types::CollectionType) -> CollectionKind {
    use mettail_ast::types::CollectionType;
    match kind {
        CollectionType::Vec => CollectionKind::List,
        CollectionType::HashBag => CollectionKind::Bag,
        CollectionType::HashSet => CollectionKind::Set,
        CollectionType::HashMap => CollectionKind::Map,
        CollectionType::PathMap => CollectionKind::PathMap,
    }
}

/// The caller prepays the complete descriptor domain, including copies, before
/// calling this projection. Unsupported rows stay in place, never disappear.
pub fn derive_authored_action_shapes<P>(
    core: &GrammarCoreV1,
    descriptors: &OwnedWpdaDescriptors<P>,
) -> Result<Vec<Vec<AuthoredActionShape>>, AuthoredPrefixError<Infallible>> {
    let declarations =
        AuthoredDeclarationReader::new(core).map_err(AuthoredPrefixError::Declaration)?;
    derive_authored_action_shapes_with_reader(declarations, descriptors)
}

pub(crate) fn derive_authored_action_shapes_admitted<P>(
    admitted: mettail_grammar_core::AdmittedRuntimeGrammar<'_>,
    descriptors: &OwnedWpdaDescriptors<P>,
) -> Result<Vec<Vec<AuthoredActionShape>>, AuthoredPrefixError<Infallible>> {
    let declarations = AuthoredDeclarationReader::new_admitted(admitted)
        .map_err(AuthoredPrefixError::Declaration)?;
    derive_authored_action_shapes_with_reader(declarations, descriptors)
}

pub type AuthoredActionLiteral<'store> = super::native_literal::LiteralPatternedPayload<
    &'store mettail_grammar_core::AuthoredCategoryDeclaration,
    String,
    (),
>;

pub struct AuthoredActionContext<'reader, 'store> {
    pub reader: &'reader super::authored::AuthoredRuleReader<'store>,
    pub selected_rule: super::authored_synthesis::AuthoredRulePayload,
    pub original_rule: Option<mettail_grammar_core::AuthoredRuleId>,
    pub category_index: usize,
    pub rule_index: usize,
}

pub enum AuthoredActionObservation<'store> {
    Binder(super::binder::BinderShape),
    Collection {
        shape: super::collection::CollectionShape<mettail_ast::types::CollectionType>,
        inputs: Vec<super::action_occurrence::ActionOccurrence>,
    },
    Atomic {
        shape: AtomicDescriptor<AuthoredActionLiteral<'store>>,
        inputs: Vec<super::action_occurrence::ActionOccurrence>,
    },
    Infix {
        shape: crate::binding_power::InfixRuleInfo,
        inputs: Vec<super::action_occurrence::ActionOccurrence>,
    },
    Unsupported(&'static str),
}

#[derive(Debug)]
pub enum AuthoredActionObservationError<E> {
    Source(AuthoredPrefixError<Infallible>),
    Admission(E),
    Observation(E),
}

pub fn try_observe_authored_actions<'store, P, T, E>(
    core: &'store GrammarCoreV1,
    descriptors: &'store OwnedWpdaDescriptors<P>,
    admit: impl FnOnce(&GrammarCoreV1, &OwnedWpdaDescriptors<P>) -> Result<(), E>,
    observe: impl FnMut(
        AuthoredActionContext<'_, 'store>,
        AuthoredActionObservation<'store>,
    ) -> Result<T, E>,
) -> Result<Vec<Vec<T>>, AuthoredActionObservationError<E>> {
    admit(core, descriptors).map_err(AuthoredActionObservationError::Admission)?;
    let declarations = AuthoredDeclarationReader::new(core)
        .map_err(AuthoredPrefixError::Declaration)
        .map_err(AuthoredActionObservationError::Source)?;
    observe_authored_actions_with_reader(declarations, descriptors, true, observe)
}

pub fn try_observe_authored_actions_admitted<'store, P, T, E>(
    admitted: mettail_grammar_core::AdmittedRuntimeGrammar<'store>,
    descriptors: &'store OwnedWpdaDescriptors<P>,
    admit: impl FnOnce(&GrammarCoreV1, &OwnedWpdaDescriptors<P>) -> Result<(), E>,
    observe: impl FnMut(
        AuthoredActionContext<'_, 'store>,
        AuthoredActionObservation<'store>,
    ) -> Result<T, E>,
) -> Result<Vec<Vec<T>>, AuthoredActionObservationError<E>> {
    admit(admitted.grammar(), descriptors).map_err(AuthoredActionObservationError::Admission)?;
    let declarations = AuthoredDeclarationReader::new_admitted(admitted)
        .map_err(AuthoredPrefixError::Declaration)
        .map_err(AuthoredActionObservationError::Source)?;
    observe_authored_actions_with_reader(declarations, descriptors, true, observe)
}

fn derive_authored_action_shapes_with_reader<P>(
    declarations: AuthoredDeclarationReader<'_>,
    descriptors: &OwnedWpdaDescriptors<P>,
) -> Result<Vec<Vec<AuthoredActionShape>>, AuthoredPrefixError<Infallible>> {
    match observe_authored_actions_with_reader(
        declarations,
        descriptors,
        false,
        |_, observation| Ok::<_, Infallible>(observation.into_shape()),
    ) {
        Ok(shapes) => Ok(shapes),
        Err(AuthoredActionObservationError::Source(error)) => Err(error),
        Err(
            AuthoredActionObservationError::Admission(never)
            | AuthoredActionObservationError::Observation(never),
        ) => match never {},
    }
}

fn observe_authored_actions_with_reader<'store, P, T, E>(
    declarations: AuthoredDeclarationReader<'store>,
    descriptors: &'store OwnedWpdaDescriptors<P>,
    retain: bool,
    mut observe: impl FnMut(
        AuthoredActionContext<'_, 'store>,
        AuthoredActionObservation<'store>,
    ) -> Result<T, E>,
) -> Result<Vec<Vec<T>>, AuthoredActionObservationError<E>> {
    use AuthoredActionObservationError as Error;
    with_authored_context_reader::<P, Infallible, _>(
        declarations,
        &descriptors.original_occurrences,
        &descriptors.synthesis,
        |reader, context| {
            descriptors
                .synthesis
                .per_category
                .iter()
                .enumerate()
                .map(|(category_index, rules)| {
                    rules
                        .iter()
                        .enumerate()
                        .map(|(rule_index, &rule)| {
                            let observation = if let Some(shape) =
                                context.binder_shape(rule).map_err(Error::Source)?
                            {
                                AuthoredActionObservation::Binder(shape)
                            } else if let Some((shape, inputs)) =
                                derive_authored_collection_retaining(
                                    reader.inner,
                                    rule.rule,
                                    |_, _, _| Ok::<_, Infallible>(()),
                                    retain,
                                )
                                .map_err(AuthoredPrefixError::Collection)
                                .map_err(Error::Source)?
                            {
                                AuthoredActionObservation::Collection { shape, inputs }
                            } else {
                                let (shape, inputs) = context
                                    .atomic_retaining(rule, retain)
                                    .map_err(Error::Source)?;
                                if matches!(shape, AtomicDescriptor::NonAtomic) {
                                    match context
                                        .infix_normalized_retaining(rule, retain)
                                        .map_err(Error::Source)?
                                    {
                                        Some((shape, inputs)) => {
                                            AuthoredActionObservation::Infix { shape, inputs }
                                        },
                                        None => AuthoredActionObservation::Unsupported(
                                            "no original action",
                                        ),
                                    }
                                } else {
                                    AuthoredActionObservation::Atomic { shape, inputs }
                                }
                            };
                            let original_rule = match rule.origin {
                                super::authored_synthesis::AuthoredRuleOrigin::User {
                                    roster_index,
                                    ..
                                } => Some(context.originals[roster_index].rule),
                                super::authored_synthesis::AuthoredRuleOrigin::Synthetic => None,
                            };
                            observe(
                                AuthoredActionContext {
                                    reader: reader.inner,
                                    selected_rule: rule,
                                    original_rule,
                                    category_index,
                                    rule_index,
                                },
                                observation,
                            )
                            .map_err(Error::Observation)
                        })
                        .collect()
                })
                .collect()
        },
    )
    .map_err(Error::Source)?
}

impl AuthoredActionObservation<'_> {
    pub fn into_shape(self) -> AuthoredActionShape {
        match self {
            Self::Binder(shape) => {
                let mut terms = Vec::with_capacity(shape.action_args.len());
                for arg in &shape.action_args {
                    match arg {
                        ActionArgKind::Term(category) => {
                            terms.push(AuthoredActionInput::Term(category.clone()))
                        },
                        ActionArgKind::CollectionDrain { elem_cat, coll_kind } => {
                            terms.push(AuthoredActionInput::Collection {
                                category: elem_cat.clone(),
                                kind: collection_kind(coll_kind),
                            })
                        },
                        _ => return AuthoredActionShape::Unsupported("non-Term binder action"),
                    }
                }
                AuthoredActionShape::Inputs(terms)
            },
            Self::Collection { shape, .. } => {
                AuthoredActionShape::Inputs(vec![AuthoredActionInput::Collection {
                    category: shape.element_cat,
                    kind: collection_kind(&shape.coll_kind),
                }])
            },
            Self::Atomic { shape, .. } => match shape {
                AtomicDescriptor::LiteralInteger
                | AtomicDescriptor::LiteralBoolean
                | AtomicDescriptor::LiteralString
                | AtomicDescriptor::LiteralFloat
                | AtomicDescriptor::LiteralPatterned(_) => AuthoredActionShape::Literal,
                AtomicDescriptor::VarRule { .. } => AuthoredActionShape::Variable,
                AtomicDescriptor::TerminalKeyword { .. } => AuthoredActionShape::Keyword,
                AtomicDescriptor::NullaryLiteralRun { .. } => {
                    AuthoredActionShape::Inputs(Vec::new())
                },
                AtomicDescriptor::CrossCatProjection { source_cat_name, .. }
                | AtomicDescriptor::CrossCatPrefixUnary { source_cat_name, .. } => {
                    AuthoredActionShape::Inputs(vec![AuthoredActionInput::Term(source_cat_name)])
                },
                _ => AuthoredActionShape::Unsupported("literal/variable semantic binding"),
            },
            Self::Infix { shape: info, .. } => {
                let mut terms = vec![AuthoredActionInput::Term(info.category.clone())];
                if !info.is_postfix {
                    if info.is_mixfix {
                        for part in &info.mixfix_parts {
                            if part.repetition.is_some() || part.capture_kind.is_some() {
                                return AuthoredActionShape::Unsupported(
                                    "capture/repetition infix action",
                                );
                            }
                            terms.push(AuthoredActionInput::Term(part.operand_category.clone()));
                        }
                    } else {
                        terms.push(AuthoredActionInput::Term(info.category.clone()));
                    }
                }
                AuthoredActionShape::Inputs(terms)
            },
            Self::Unsupported(reason) => AuthoredActionShape::Unsupported(reason),
        }
    }
}

#[cfg(test)]
#[path = "authored_action_tests.rs"]
mod tests;
