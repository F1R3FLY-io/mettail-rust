//! Owned inputs to the original synthetic-rule derivation, not another grammar
//! normalizer or parser. The caller supplies the exact original production
//! occurrence roster; auxiliary bridge productions are not inferred from flags
//! or missing authored handles. One source store copy feeds one consuming
//! normalization/materialization session and one caller-owned admission policy.
//!
//! `AuthoredSynthesisComposition.v` composes original occurrence provenance,
//! immutable source metadata, append-only materialization, and success-only
//! publication with the existing synthesis worker. Helper-specific models cover
//! the original label, collection, binder, and category-census observations.
//! This adapter does not establish native decoder parity or parser cutover.
//! `AuthoredInfixProjection.v` additionally checks write-once normalized source
//! occurrences: their explicit caller-roster ordinals are distinct from global
//! production indices and category-local indices. Finalization never reruns the
//! normalizer or reconstructs source order from grouped/synthetic rows.

use super::authored::AuthoredRuleReader;
use super::authored_declarations::{AuthoredDeclarationReader, AuthoredDeclarationReaderError};
use super::authored_normalization::{
    AuthoredNormalizationError, AuthoredNormalizationEvent, AuthoredNormalizationSession,
};
use super::synthetic::{
    try_build_per_category_rules, CollectionRecipe, SynthesisError, SynthesisEvent,
    SynthesisEventFor, SyntheticRule, TrySynthesisAdapter, TypeInput, UserInput,
};
use mettail_grammar_core::collection_declaration::{self, CollectionElementReader};
use mettail_grammar_core::constructor_labels::{
    generate_var_label, try_generate_literal_label_observed,
};
use mettail_grammar_core::term_param_walk::{
    try_declares_binder, BinderPresenceError, BinderPresenceEvent, BinderPresenceReader,
};
use mettail_grammar_core::{
    AuthoredCategoryDeclaration, AuthoredLegacyItem, AuthoredNameId, AuthoredNode, AuthoredParamId,
    AuthoredParamsId, AuthoredRuleId, AuthoredRuleStore, CollectionKind, GrammarCoreV1,
    NonTerminalKind, SourceObservation,
};
use std::cell::RefCell;

/// Source occurrence identity is independent of both the current arena handle
/// and the eventual category-local WPDA rule index.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AuthoredRuleOrigin {
    User {
        roster_index: usize,
        production_index: usize,
    },
    Synthetic,
}

/// Explicit source coordinates staged before category grouping.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AuthoredSourceOccurrence {
    pub roster_index: usize,
    pub production_index: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AuthoredRulePayload {
    pub rule: AuthoredRuleId,
    pub origin: AuthoredRuleOrigin,
    pub synthetic_role: Option<super::synthetic::SyntheticRole>,
}

pub struct AuthoredSynthesisOutput<P> {
    pub store: AuthoredRuleStore,
    pub categories: Vec<String>,
    pub per_category: Vec<Vec<AuthoredRulePayload>>,
    /// Normalized original occurrences in the exact caller-supplied order.
    /// Repeated production indices retain distinct roster ordinals.
    pub source_order: Vec<AuthoredRulePayload>,
    pub policy: P,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NativeProbe {
    ByteVector,
    Literal,
    CollectionElement,
}

/// Admission descriptions are borrowed at actual call sites. Whole-helper
/// events explicitly require prepayment of the supplied source domain, including
/// its string copies and temporary storage. They are not constant-cost tokens.
/// A production caller must provide a finite policy; GrammarLimits is not a
/// compilation-work budget. Static/test callers may use an infallible policy.
/// These events describe logical work/storage, not physical RSS or every Rust
/// allocation failure. No allocated execution trace is constructed here.
pub enum AuthoredSynthesisEvent<'a> {
    ValidateSource(&'a GrammarCoreV1),
    OriginalRosterSlots(usize),
    SourceReceiptSlots(usize),
    /// Prepay allocation and initialization of all private write-once slots.
    SourceOrderSlots(usize),
    OriginalOccurrence(usize),
    CategoryCensus {
        source: &'a GrammarCoreV1,
        rules: &'a [AuthoredRuleId],
    },
    UserInputSlots(usize),
    TypeIndexSlots(usize),
    TypeInputSlots(usize),
    TypeObservation(usize),
    StringCopy(&'a str),
    StoreCopy(&'a AuthoredRuleStore),
    NativeProbe {
        category: usize,
        probe: NativeProbe,
    },
    NativeObservation(&'a mettail_grammar_core::LiteralNativeObservation),
    LiteralToken(u32),
    CollectionDefaults(CollectionKind),
    CollectionLookup {
        source: &'a GrammarCoreV1,
        rules: &'a [AuthoredRuleId],
    },
    VarLabel(&'a str),
    CheckCategoryIndex(usize),
    CheckRuleIndex {
        category: usize,
        count: usize,
    },
    SourceOrderCheck(&'a AuthoredRulePayload),
    SourceOrderWrite(&'a AuthoredRulePayload),
    SourceOrderOutputSlots(usize),
    /// Prepay this slot read and the successful output payload copy/push.
    SourceOrderRead(usize),
    Synthesis(
        SynthesisEvent<'a, AuthoredSourceOccurrence, usize, AuthoredRulePayload, CollectionKind>,
    ),
    Normalization(AuthoredNormalizationEvent<'a>),
    Binder(BinderPresenceEvent<AuthoredRuleId, AuthoredParamId, AuthoredParamsId>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AuthoredSynthesisError<E> {
    Admission(E),
    Declaration(AuthoredDeclarationReaderError),
    InvalidOccurrence(usize),
    MissingAuthoredRule(usize),
    /// A rule handle in a synthesis bucket names no rule node of the session store.
    UnresolvedBucketRule(AuthoredRuleId),
    InvalidAuthoredRule {
        occurrence: usize,
        rule: AuthoredRuleId,
    },
    InvalidRosterIndex(usize),
    RosterProductionMismatch {
        roster_index: usize,
        expected: usize,
        actual: usize,
    },
    DuplicateNormalizedOccurrence(usize),
    MissingNormalizedOccurrence(usize),
    UnexpectedSyntheticNormalization,
    MissingCategoryBinding(usize),
    MissingCategoryRoleObservation(usize),
    UnavailableObservation {
        category: usize,
        probe: NativeProbe,
    },
    AbsentNativeObservation(usize),
    Normalization(AuthoredNormalizationError<E>),
    Binder(BinderPresenceError<E>),
    CategoryIndexOverflow,
    RuleIndexOverflow(usize),
    Allocation,
}

type Outcome<T, E> = Result<T, AuthoredSynthesisError<E>>;

fn admit<P, E>(policy: &mut P, event: AuthoredSynthesisEvent<'_>) -> Outcome<(), E>
where
    P: FnMut(AuthoredSynthesisEvent<'_>) -> Result<(), E>,
{
    policy(event).map_err(AuthoredSynthesisError::Admission)
}

fn copy<P, E>(policy: &mut P, text: &str) -> Outcome<String, E>
where
    P: FnMut(AuthoredSynthesisEvent<'_>) -> Result<(), E>,
{
    admit(policy, AuthoredSynthesisEvent::StringCopy(text))?;
    let mut result = String::new();
    result
        .try_reserve_exact(text.len())
        .map_err(|_| AuthoredSynthesisError::Allocation)?;
    result.push_str(text);
    Ok(result)
}

fn reserve<T, E>(count: usize) -> Outcome<Vec<T>, E> {
    let mut values = Vec::new();
    values
        .try_reserve_exact(count)
        .map_err(|_| AuthoredSynthesisError::Allocation)?;
    Ok(values)
}

fn record_normalized<P, E>(
    expected: &[usize],
    slots: &mut [Option<AuthoredRulePayload>],
    payload: AuthoredRulePayload,
    policy: &mut P,
) -> Outcome<(), E>
where
    P: for<'event> FnMut(AuthoredSynthesisEvent<'event>) -> Result<(), E>,
{
    use AuthoredSynthesisError as Error;
    admit(policy, AuthoredSynthesisEvent::SourceOrderCheck(&payload))?;
    let AuthoredRuleOrigin::User { roster_index, production_index } = payload.origin else {
        return Err(Error::UnexpectedSyntheticNormalization);
    };
    let expected = *expected
        .get(roster_index)
        .ok_or(Error::InvalidRosterIndex(roster_index))?;
    if production_index != expected {
        return Err(Error::RosterProductionMismatch {
            roster_index,
            expected,
            actual: production_index,
        });
    }
    let slot = slots
        .get_mut(roster_index)
        .ok_or(Error::InvalidRosterIndex(roster_index))?;
    if slot.is_some() {
        return Err(Error::DuplicateNormalizedOccurrence(roster_index));
    }
    admit(policy, AuthoredSynthesisEvent::SourceOrderWrite(&payload))?;
    *slot = Some(payload);
    Ok(())
}

fn finish_source_order<P, E>(
    slots: Vec<Option<AuthoredRulePayload>>,
    policy: &mut P,
) -> Outcome<Vec<AuthoredRulePayload>, E>
where
    P: for<'event> FnMut(AuthoredSynthesisEvent<'event>) -> Result<(), E>,
{
    admit(policy, AuthoredSynthesisEvent::SourceOrderOutputSlots(slots.len()))?;
    let mut source_order = reserve(slots.len())?;
    for index in 0..slots.len() {
        admit(policy, AuthoredSynthesisEvent::SourceOrderRead(index))?;
        let slot = slots[index];
        source_order.push(slot.ok_or(AuthoredSynthesisError::MissingNormalizedOccurrence(index))?);
    }
    Ok(source_order)
}

/// Derive category buckets through the same worker used by macro generation.
///
/// `original_occurrences` is an ordered source receipt supplied by the caller,
/// not a selection heuristic. Duplicates and an empty roster are valid. Every
/// selected occurrence must exist and name an original authored Rule. Failure
/// returns neither a partially appended store nor partial buckets or the owner.
pub fn derive_authored_rules<P, E>(
    core: &GrammarCoreV1,
    original_occurrences: &[usize],
    policy: P,
) -> Outcome<AuthoredSynthesisOutput<P>, E>
where
    P: for<'event> FnMut(AuthoredSynthesisEvent<'event>) -> Result<(), E>,
{
    derive_authored_rules_with_reader(core, original_occurrences, policy, || {
        AuthoredDeclarationReader::new(core)
    })
}

pub(crate) fn derive_authored_rules_admitted<P, E>(
    admitted: mettail_grammar_core::AdmittedRuntimeGrammar<'_>,
    original_occurrences: &[usize],
    policy: P,
) -> Outcome<AuthoredSynthesisOutput<P>, E>
where
    P: for<'event> FnMut(AuthoredSynthesisEvent<'event>) -> Result<(), E>,
{
    derive_authored_rules_with_reader(admitted.grammar(), original_occurrences, policy, || {
        AuthoredDeclarationReader::new_admitted(admitted)
    })
}

fn derive_authored_rules_with_reader<'core, P, E>(
    core: &'core GrammarCoreV1,
    original_occurrences: &[usize],
    mut policy: P,
    make_reader: impl FnOnce()
        -> Result<AuthoredDeclarationReader<'core>, AuthoredDeclarationReaderError>,
) -> Outcome<AuthoredSynthesisOutput<P>, E>
where
    P: for<'event> FnMut(AuthoredSynthesisEvent<'event>) -> Result<(), E>,
{
    use AuthoredSynthesisError as Error;
    use AuthoredSynthesisEvent as Event;
    admit(&mut policy, Event::ValidateSource(core))?;
    let mut reader = make_reader().map_err(Error::Declaration)?;
    let store = core
        .authored
        .as_ref()
        .expect("declaration reader checked source store");
    admit(&mut policy, Event::OriginalRosterSlots(original_occurrences.len()))?;
    let mut original_rules = reserve(original_occurrences.len())?;
    admit(&mut policy, Event::SourceReceiptSlots(original_occurrences.len()))?;
    let mut source_receipts = reserve(original_occurrences.len())?;
    admit(&mut policy, Event::SourceOrderSlots(original_occurrences.len()))?;
    let mut normalized_source = reserve(original_occurrences.len())?;
    normalized_source.resize(original_occurrences.len(), None);
    for (roster_index, &occurrence) in original_occurrences.iter().enumerate() {
        admit(&mut policy, Event::OriginalOccurrence(occurrence))?;
        let production = core
            .productions
            .get(occurrence)
            .ok_or(Error::InvalidOccurrence(occurrence))?;
        let rule = production
            .authored
            .ok_or(Error::MissingAuthoredRule(occurrence))?;
        if !matches!(store.get(rule.0), Some(AuthoredNode::Rule(_))) {
            return Err(Error::InvalidAuthoredRule { occurrence, rule });
        }
        original_rules.push(rule);
        source_receipts.push(AuthoredSourceOccurrence {
            roster_index,
            production_index: occurrence,
        });
    }
    admit(&mut policy, Event::CategoryCensus { source: core, rules: &original_rules })?;
    let categories = reader
        .collect_category_names(&original_rules)
        .map_err(Error::Declaration)?;
    admit(&mut policy, Event::CheckCategoryIndex(categories.len()))?;
    if categories.len() > usize::from(u16::MAX) + 1 {
        return Err(Error::CategoryIndexOverflow);
    }
    admit(&mut policy, Event::UserInputSlots(original_occurrences.len()))?;
    let mut users = reserve(original_occurrences.len())?;
    for (occurrence, rule) in source_receipts.iter().zip(&original_rules) {
        let category = reader.rule_reader().rule(*rule).category;
        users.push(UserInput {
            category: copy(&mut policy, &reader.rule_reader().name(category).payload().spelling)?,
            source: occurrence,
        });
    }
    let header = reader.header();
    admit(&mut policy, Event::TypeIndexSlots(header.categories.len()))?;
    let mut type_indices = reserve(header.categories.len())?;
    type_indices.extend(0..header.categories.len());
    admit(&mut policy, Event::TypeInputSlots(header.categories.len()))?;
    let mut types = reserve(header.categories.len())?;
    for index in &type_indices {
        admit(&mut policy, Event::TypeObservation(*index))?;
        let category = &header.categories[*index];
        types.push(TypeInput {
            name: copy(&mut policy, &reader.rule_reader().name(category.name).payload().spelling)?,
            is_data: reader
                .is_data(*index)
                .ok_or(Error::MissingCategoryRoleObservation(*index))?,
            admits_variables: reader
                .admits_variables(*index)
                .ok_or(Error::MissingCategoryBinding(*index))?,
            has_native: category.native.is_some(),
            has_collection: category.collection.is_some(),
            source: index,
        });
    }
    admit(&mut policy, Event::StoreCopy(store))?;
    let adapter = OwnedSynthesisAdapter {
        source: core,
        reader,
        original_rules: &original_rules,
        original_occurrences,
        normalized_source,
        session: AuthoredNormalizationSession::new(store.clone()),
        policy,
    };
    let (mut adapter, per_category) =
        try_build_per_category_rules(&categories, &users, &types, CollectionKind::List, adapter)
            .map_err(|error| match error {
                SynthesisError::Admission(error) | SynthesisError::Callback(error) => error,
                SynthesisError::Allocation(_) => Error::Allocation,
            })?;
    for (category, row) in per_category.iter().enumerate() {
        admit(&mut adapter.policy, Event::CheckRuleIndex { category, count: row.len() })?;
        if row.len() > usize::from(u16::MAX) + 1 {
            return Err(Error::RuleIndexOverflow(category));
        }
    }
    let source_order = finish_source_order(adapter.normalized_source, &mut adapter.policy)?;
    Ok(AuthoredSynthesisOutput {
        store: adapter.session.into_store(),
        categories,
        per_category,
        source_order,
        policy: adapter.policy,
    })
}

struct OwnedSynthesisAdapter<'core, 'rules, P> {
    source: &'core GrammarCoreV1,
    reader: AuthoredDeclarationReader<'core>,
    original_rules: &'rules [AuthoredRuleId],
    original_occurrences: &'rules [usize],
    normalized_source: Vec<Option<AuthoredRulePayload>>,
    session: AuthoredNormalizationSession,
    policy: P,
}

impl<P, E> TrySynthesisAdapter for OwnedSynthesisAdapter<'_, '_, P>
where
    P: for<'event> FnMut(AuthoredSynthesisEvent<'event>) -> Result<(), E>,
{
    type SourceUser = AuthoredSourceOccurrence;
    type SourceType = usize;
    type RulePayload = AuthoredRulePayload;
    type CollectionKind = CollectionKind;
    type Error = AuthoredSynthesisError<E>;
    type Allocation = mettail_grammar_core::allocation_policy::AllocationFailure;

    fn admit(&mut self, event: SynthesisEventFor<'_, Self>) -> Outcome<(), E> {
        admit(&mut self.policy, AuthoredSynthesisEvent::Synthesis(event))
    }

    fn clone_user(
        &mut self,
        occurrence: &AuthoredSourceOccurrence,
    ) -> Outcome<AuthoredRulePayload, E> {
        Ok(AuthoredRulePayload {
            synthetic_role: None,
            rule: self.source.productions[occurrence.production_index]
                .authored
                .expect("selected source occurrence was checked"),
            origin: AuthoredRuleOrigin::User {
                roster_index: occurrence.roster_index,
                production_index: occurrence.production_index,
            },
        })
    }

    fn normalize_user(self, rule: &mut AuthoredRulePayload) -> Outcome<Self, E> {
        let Self {
            source,
            reader,
            original_rules,
            original_occurrences,
            mut normalized_source,
            session,
            mut policy,
        } = self;
        let (session, current) = session
            .normalize(rule.rule, |event| policy(AuthoredSynthesisEvent::Normalization(event)))
            .map_err(AuthoredSynthesisError::Normalization)?;
        let updated = AuthoredRulePayload { rule: current, ..*rule };
        record_normalized(original_occurrences, &mut normalized_source, updated, &mut policy)?;
        *rule = updated;
        Ok(Self {
            source,
            reader,
            original_rules,
            original_occurrences,
            normalized_source,
            session,
            policy,
        })
    }

    fn first_item_is_var(&mut self, payload: &AuthoredRulePayload) -> Outcome<bool, E> {
        // Only checked original or materialized rule handles enter buckets.
        let Some(AuthoredNode::Rule(rule)) = self.session.store().get(payload.rule.0) else {
            return Err(AuthoredSynthesisError::UnresolvedBucketRule(payload.rule));
        };
        Ok(matches!(
            rule.items.first(),
            Some(AuthoredLegacyItem::NonTerminal { kind: NonTerminalKind::Var, .. })
        ))
    }

    fn materialize_synthetic(
        self,
        recipe: SyntheticRule<CollectionKind>,
    ) -> Outcome<(Self, AuthoredRulePayload), E> {
        let synthetic_role = recipe.role;
        let Self {
            source,
            reader,
            original_rules,
            original_occurrences,
            normalized_source,
            session,
            mut policy,
        } = self;
        let (session, rule) = session
            .materialize_synthetic(recipe, |event| {
                policy(AuthoredSynthesisEvent::Normalization(event))
            })
            .map_err(AuthoredSynthesisError::Normalization)?;
        Ok((
            Self {
                source,
                reader,
                original_rules,
                original_occurrences,
                normalized_source,
                session,
                policy,
            },
            AuthoredRulePayload {
                rule,
                origin: AuthoredRuleOrigin::Synthetic,
                synthetic_role,
            },
        ))
    }

    fn has_literal_block(&mut self, index: &usize) -> Outcome<bool, E> {
        let header = self.reader.header();
        let name = self
            .reader
            .rule_reader()
            .name(header.categories[*index].name)
            .payload();
        for position in &header.global_tokens {
            admit(&mut self.policy, AuthoredSynthesisEvent::LiteralToken(*position))?;
            let token = &header.tokens[*position as usize];
            if token.from_literals
                && token.category.is_some_and(|category| {
                    self.reader.rule_reader().name(category).payload().spelling == name.spelling
                })
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn literal_label(&mut self, index: &usize) -> Outcome<String, E> {
        let category = &self.reader.header().categories[*index];
        // The callbacks are invoked sequentially by the original selector. The
        // local cell only permits that one policy borrow across FnOnce inputs.
        let policy = RefCell::new(&mut self.policy);
        try_generate_literal_label_observed(
            || {
                admit(
                    &mut **policy.borrow_mut(),
                    AuthoredSynthesisEvent::NativeProbe {
                        category: *index,
                        probe: NativeProbe::ByteVector,
                    },
                )?;
                match category.byte_observation {
                    SourceObservation::Known(value) => Ok(value),
                    SourceObservation::Unavailable => {
                        Err(AuthoredSynthesisError::UnavailableObservation {
                            category: *index,
                            probe: NativeProbe::ByteVector,
                        })
                    },
                }
            },
            || {
                admit(
                    &mut **policy.borrow_mut(),
                    AuthoredSynthesisEvent::NativeProbe {
                        category: *index,
                        probe: NativeProbe::Literal,
                    },
                )?;
                match &category.literal_observation {
                    SourceObservation::Known(Some(observation)) => {
                        admit(
                            &mut **policy.borrow_mut(),
                            AuthoredSynthesisEvent::NativeObservation(observation),
                        )?;
                        Ok(observation.clone())
                    },
                    SourceObservation::Known(None) => {
                        Err(AuthoredSynthesisError::AbsentNativeObservation(*index))
                    },
                    SourceObservation::Unavailable => {
                        Err(AuthoredSynthesisError::UnavailableObservation {
                            category: *index,
                            probe: NativeProbe::Literal,
                        })
                    },
                }
            },
            |label| copy(&mut **policy.borrow_mut(), label),
        )
    }

    fn collection(&mut self, index: &usize) -> Outcome<CollectionRecipe<CollectionKind>, E> {
        let category = &self.reader.header().categories[*index];
        let collection = category
            .collection
            .as_ref()
            .expect("original synthesis checked collection presence");
        let defaults = if collection.open.is_none()
            || collection.close.is_none()
            || collection.separator.is_none()
        {
            admit(&mut self.policy, AuthoredSynthesisEvent::CollectionDefaults(collection.kind))?;
            Some(match collection.kind {
                CollectionKind::List => collection_declaration::list_defaults(),
                CollectionKind::Bag => collection_declaration::bag_defaults(),
                CollectionKind::Set => collection_declaration::set_defaults(),
                CollectionKind::Map => collection_declaration::map_defaults(),
                CollectionKind::PathMap => collection_declaration::pathmap_defaults(),
            })
        } else {
            None
        };
        let open = copy(
            &mut self.policy,
            collection.open.as_deref().unwrap_or_else(|| {
                &defaults
                    .as_ref()
                    .expect("missing opener selected defaults")
                    .open
            }),
        )?;
        let close = copy(
            &mut self.policy,
            collection.close.as_deref().unwrap_or_else(|| {
                &defaults
                    .as_ref()
                    .expect("missing closer selected defaults")
                    .close
            }),
        )?;
        let separator = copy(
            &mut self.policy,
            collection.separator.as_deref().unwrap_or_else(|| {
                &defaults
                    .as_ref()
                    .expect("missing separator selected defaults")
                    .sep
            }),
        )?;
        admit(
            &mut self.policy,
            AuthoredSynthesisEvent::CollectionLookup {
                source: self.source,
                rules: self.original_rules,
            },
        )?;
        let element_reader = ElementReader {
            reader: self.reader.rule_reader(),
            target: category.name,
        };
        let element = collection_declaration::collection_element_for_category(
            &element_reader,
            &self.reader.header().categories,
            self.original_rules,
        )
        .transpose()
        .map_err(|()| AuthoredSynthesisError::UnavailableObservation {
            category: *index,
            probe: NativeProbe::CollectionElement,
        })?;
        let element_category = copy(
            &mut self.policy,
            &self
                .reader
                .rule_reader()
                .name(element.unwrap_or(category.name))
                .payload()
                .spelling,
        )?;
        let value_category = if collection.kind == CollectionKind::Map {
            admit(
                &mut self.policy,
                AuthoredSynthesisEvent::CollectionLookup {
                    source: self.source,
                    rules: self.original_rules,
                },
            )?;
            let binding = self
                .source
                .authored_bindings
                .as_ref()
                .and_then(|bindings| bindings.categories.get(*index))
                .ok_or(AuthoredSynthesisError::MissingCategoryBinding(*index))?;
            let carrier = self
                .source
                .categories
                .iter()
                .find(|entry| entry.id == *binding)
                .ok_or(AuthoredSynthesisError::MissingCategoryBinding(*index))?;
            let mettail_grammar_core::Carrier::Collection(carrier) = &carrier.carrier else {
                return Err(AuthoredSynthesisError::AbsentNativeObservation(*index));
            };
            if carrier.kind != CollectionKind::Map || carrier.key != element_category {
                return Err(AuthoredSynthesisError::AbsentNativeObservation(*index));
            }
            let value = carrier
                .value
                .as_deref()
                .ok_or(AuthoredSynthesisError::AbsentNativeObservation(*index))?;
            Some(copy(&mut self.policy, value)?)
        } else {
            None
        };
        let label = copy(
            &mut self.policy,
            collection_declaration::declared_collection_literal_label(collection.kind),
        )?;
        Ok(CollectionRecipe {
            kind: collection.kind,
            label,
            element_category,
            value_category,
            open,
            close,
            separator,
        })
    }

    fn var_label(&mut self, index: &usize) -> Outcome<String, E> {
        let category = &self
            .reader
            .rule_reader()
            .name(self.reader.header().categories[*index].name)
            .payload()
            .spelling;
        admit(&mut self.policy, AuthoredSynthesisEvent::VarLabel(category))?;
        generate_var_label(category, |prefix| {
            let length = prefix
                .len()
                .checked_add(3)
                .ok_or(AuthoredSynthesisError::Allocation)?;
            let mut label = String::new();
            label
                .try_reserve_exact(length)
                .map_err(|_| AuthoredSynthesisError::Allocation)?;
            label.push_str(&prefix);
            label.push_str("Var");
            Ok(label)
        })
    }

    fn declares_binder(&mut self) -> Outcome<bool, E> {
        let policy = &mut self.policy;
        try_declares_binder(
            self.reader.rule_reader(),
            self.original_rules.iter().copied(),
            |event| policy(AuthoredSynthesisEvent::Binder(event)),
        )
        .map_err(AuthoredSynthesisError::Binder)
    }
}

struct ElementReader<'reader, 'core> {
    reader: &'reader AuthoredRuleReader<'core>,
    target: AuthoredNameId,
}

impl<'core> BinderPresenceReader<'core> for AuthoredRuleReader<'core> {
    type Rule = AuthoredRuleId;
    type Item = AuthoredLegacyItem;

    fn context(&self, rule: Self::Rule) -> Option<AuthoredParamsId> {
        self.rule(rule).term_context
    }
    fn items(&self, rule: Self::Rule) -> &'core [Self::Item] {
        &self.rule(rule).items
    }
    fn item_is_binder(&self, item: &Self::Item) -> bool {
        matches!(item, AuthoredLegacyItem::Binder { .. })
    }
}

impl<'core> CollectionElementReader<'core> for ElementReader<'_, 'core> {
    type Declaration = AuthoredCategoryDeclaration;
    type Rule = AuthoredRuleId;
    type Item = AuthoredLegacyItem;
    type Element = Result<AuthoredNameId, ()>;

    fn type_matches(&self, declaration: &'core Self::Declaration) -> bool {
        self.reader.name(declaration.name).payload().equality_class
            == self.reader.name(self.target).payload().equality_class
    }
    fn has_collection(&self, declaration: &'core Self::Declaration) -> bool {
        declaration.collection.is_some()
    }
    fn native_element(&self, declaration: &'core Self::Declaration) -> Option<Self::Element> {
        match declaration.element_observation {
            SourceObservation::Known(value) => value.map(Ok),
            SourceObservation::Unavailable => Some(Err(())),
        }
    }
    fn rule_matches(&self, rule: &'core Self::Rule) -> bool {
        self.reader
            .name(self.reader.rule(*rule).category)
            .payload()
            .equality_class
            == self.reader.name(self.target).payload().equality_class
    }
    fn items(&self, rule: &'core Self::Rule) -> &'core [Self::Item] {
        &self.reader.rule(*rule).items
    }
    fn item_element(&self, item: &'core Self::Item) -> Option<Self::Element> {
        match item {
            AuthoredLegacyItem::Collection { element, .. } => Some(Ok(*element)),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests;
