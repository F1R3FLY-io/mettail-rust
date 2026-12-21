//! Installed runtime composition of the original descriptor and WPDA workers.
//!
//! Installation owns the derived descriptor artifact once. Each parse borrows
//! its already-authorized lexical session, adapts its lattice without lexing
//! again, and runs the original walker. Publication requires complete bounded
//! realization of every accepting root; there is no legacy recognizer fallback.

use super::{
    absorption::derive_absorption_rows_admitted,
    actions::{OwnedActionProvider, OwnedTerm},
    backend_admission::PreparationBudget,
    engine::{AbsorptionRows, OwnedWpdaEngine},
    source::{OwnedTokenSource, SourceAdapterLimits},
};
use crate::runtime_backend::{RUNTIME_COMPILER_ABI, RUNTIME_UNICODE_ABI};
use crate::wpda_rule_analysis::{
    authored_action::authored_action_categories_admitted,
    authored_descriptors::{
        derive_authored_descriptors_admitted, DescriptorOptions, OwnedWpdaDescriptors,
    },
    authored_synthesis::{derive_authored_rules_admitted, AuthoredSynthesisOutput},
};
use crate::wpda_runtime::{ActionInvocationError, RealizationError, WpdaResolveResult};
use crate::wpda_walker::{WalkerResourceError, WalkerResourceLimits, WpdaWalker};
use mettail_grammar_core::{
    CategoryId, InstalledLanguage, KeywordReservation, ParseWeight, ParserImageAdmissionLimits,
    RuntimeError, RuntimeLexicalSession, RuntimeParserAdmission, RuntimeParserBackend,
    RuntimeParserFactory, RuntimePolicy, WeightedParse,
};
use std::sync::Arc;

#[derive(Debug, Default)]
pub struct SharedWpdaRuntimeFactory;

struct PreparedBackend {
    descriptors: OwnedWpdaDescriptors<()>,
    absorption: AbsorptionRows,
    categories: Vec<CategoryId>,
    primary: CategoryId,
    contextual_keywords: Vec<String>,
    admission: ParserImageAdmissionLimits,
    observation_slots: usize,
    observation_bytes: usize,
}

pub struct InstalledDescriptors<'a> {
    pub admission: RuntimeParserAdmission<'a>,
    pub descriptors: &'a OwnedWpdaDescriptors<()>,
    pub observation_slots: usize,
    pub observation_bytes: usize,
}

pub fn installed_descriptors(language: &InstalledLanguage) -> Option<InstalledDescriptors<'_>> {
    let (admission, backend) = language.runtime_parser_context()?;
    let backend = (backend as &dyn std::any::Any).downcast_ref::<PreparedBackend>()?;
    Some(InstalledDescriptors {
        admission,
        descriptors: &backend.descriptors,
        observation_slots: backend.observation_slots,
        observation_bytes: backend.observation_bytes,
    })
}

fn preparation_error(error: impl std::fmt::Debug) -> RuntimeError {
    RuntimeError::Image(format!("shared WPDA preparation: {error:?}"))
}

#[cfg(test)]
mod observation_tests {
    use super::*;
    use mettail_grammar_core::*;
    use proptest::prelude::*;

    fn grammar(category: &str) -> GrammarCoreV1 {
        let mut grammar = GrammarCoreV1::new("borrowed-backend");
        grammar.categories.push(Category {
            id: CategoryId(0),
            name: category.into(),
            carrier: Carrier::Dynamic,
            primary: true,
            admits_variables: false,
            scalar: None,
        });
        let mut store = AuthoredRuleStore::new();
        let name = AuthoredNameId(
            store
                .try_push(AuthoredNode::Name(AuthoredName {
                    spelling: category.into(),
                    equality_class: 0,
                }))
                .unwrap(),
        );
        grammar.authored = Some(
            store
                .with_declarations(AuthoredDeclarations {
                    categories: vec![AuthoredCategoryDeclaration {
                        name,
                        data_observation: SourceObservation::Known(true),
                        native: None,
                        collection: None,
                        byte_observation: SourceObservation::Known(false),
                        literal_observation: SourceObservation::Known(None),
                        element_observation: SourceObservation::Known(None),
                    }],
                    tokens: vec![],
                    global_tokens: vec![],
                    modes: vec![],
                })
                .unwrap(),
        );
        grammar.authored_bindings = Some(AuthoredDeclarationBindings {
            categories: vec![CategoryId(0)],
            tokens: vec![],
            modes: vec![],
        });
        grammar.wpda_original_occurrences = Some(vec![]);
        grammar
    }

    fn install(category: &str, factory: Arc<dyn RuntimeParserFactory>) -> Arc<InstalledLanguage> {
        let core = grammar(category);
        let image = crate::runtime_backend::compile_parser_image(&core).unwrap();
        let table = InstalledLanguageTable::with_runtime_factory(factory);
        let grant = table
            .install_runtime(
                core,
                image,
                LanguageRights::from_rights([LanguageRight::Observe]),
                RUNTIME_COMPILER_ABI,
                RUNTIME_UNICODE_ABI,
                "borrow-test/1",
                [0; 32],
            )
            .unwrap();
        table
            .authorize(&grant.handle, LanguageRight::Observe)
            .unwrap()
    }

    struct OtherBackend;

    impl RuntimeParserBackend for OtherBackend {
        fn parse(
            &self,
            _: &RuntimeLexicalSession<'_, '_, '_>,
            _: Option<CategoryId>,
            _: RuntimePolicy,
        ) -> Result<Vec<WeightedParse>, RuntimeError> {
            panic!("observation does not parse")
        }
    }

    impl RuntimeParserFactory for OtherBackend {
        fn semantic_commitment(&self) -> [u8; 32] {
            [91; 32]
        }

        fn prepare(
            &self,
            _: RuntimeParserAdmission<'_>,
        ) -> Result<Arc<dyn RuntimeParserBackend>, RuntimeError> {
            Ok(Arc::new(OtherBackend))
        }
    }

    #[test]
    fn installed_descriptors_distinguish_other_runtime_backends() {
        let language = install("Expr", Arc::new(OtherBackend));
        assert!(language.runtime_parser_context().is_some());
        assert!(installed_descriptors(&language).is_none());
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(32))]

        #[test]
        fn installed_descriptors_borrow_prepared_source_and_tariff(
            category in "[A-Z][a-z]{0,5}",
            repeats in 1usize..5,
        ) {
            let language = install(&category, Arc::new(SharedWpdaRuntimeFactory));
            let (admission, backend) = language.runtime_parser_context().unwrap();
            let prepared = (backend as &dyn std::any::Any).downcast_ref::<PreparedBackend>().unwrap();
            let mut budget = PreparationBudget::new(admission.limits());
            let expected = budget.action_observation_tariff(&prepared.descriptors).unwrap();
            for _ in 0..repeats {
                let observed = installed_descriptors(&language).unwrap();
                prop_assert!(std::ptr::eq(observed.descriptors, &prepared.descriptors));
                prop_assert!(std::ptr::eq(observed.admission.grammar(), language.core()));
                prop_assert!(std::ptr::eq(observed.admission.image(), language.parser_image().unwrap()));
                prop_assert_eq!(observed.admission.limits(), admission.limits());
                prop_assert_eq!((observed.observation_slots, observed.observation_bytes), expected);
                prop_assert_eq!(&observed.descriptors.synthesis.categories, &[category.clone()]);
            }
        }
    }
}

impl RuntimeParserFactory for SharedWpdaRuntimeFactory {
    fn semantic_commitment(&self) -> [u8; 32] {
        *blake3::hash(b"mettail-original-wpda-installed-backend/1").as_bytes()
    }

    fn prepare(
        &self,
        admission: RuntimeParserAdmission<'_>,
    ) -> Result<Arc<dyn RuntimeParserBackend>, RuntimeError> {
        let grammar = admission.grammar();
        let admitted_grammar = admission.admitted_grammar();
        let image = admission.image();
        let limits = admission.limits();
        // Admission already ran the original executable verifier. The factory
        // additionally requires its own compiler/Unicode ABI, not merely an
        // arbitrary caller-supplied ABI accepted by that verifier.
        if image.compiler_abi != RUNTIME_COMPILER_ABI
            || image.unicode_version != RUNTIME_UNICODE_ABI
        {
            return Err(RuntimeError::Image("shared WPDA compiler/Unicode ABI mismatch".into()));
        }
        let receipt = grammar.wpda_original_occurrences.as_ref().ok_or_else(|| {
            RuntimeError::Image("original production occurrence receipt is unavailable".into())
        })?;
        let mut budget = PreparationBudget::new(limits);
        budget.occurrences(receipt.len())?;
        // Exact immutable producer order, including any occurrence multiplicity.
        // There is deliberately no authored-handle or classification filtering.
        let occurrences: Vec<_> = receipt.iter().map(|id| id.0 as usize).collect();
        let synthesis = derive_authored_rules_admitted(admitted_grammar, &occurrences, |event| {
            budget.event(event)
        })
        .map_err(preparation_error)?;
        let AuthoredSynthesisOutput {
            store,
            categories,
            per_category,
            source_order,
            policy: _,
        } = synthesis;
        let synthesis = AuthoredSynthesisOutput {
            store,
            categories,
            per_category,
            source_order,
            policy: (),
        };
        budget.descriptors(&synthesis)?;
        let descriptors = derive_authored_descriptors_admitted(
            admitted_grammar,
            &occurrences,
            synthesis,
            DescriptorOptions {
                crosscat_lex_compat_gate: true,
                prefix_factoring: false,
                mixfix_factoring: false,
                accept_continue: false,
                recovery_base: 0xFE00,
                max_mixfix_slice: usize::MAX,
            },
            |_, _, _, _| Ok(()),
            |slots| budget.scope_observation_slots(slots),
            |_, _| {
                Err(RuntimeError::Image(
                    "cast source observation is unavailable in this descriptor profile".into(),
                ))
            },
        )
        .map_err(preparation_error)?;
        let (observation_slots, observation_bytes) =
            budget.action_observation_tariff(&descriptors)?;
        let absorption = derive_absorption_rows_admitted(admitted_grammar, &descriptors)
            .map_err(preparation_error)?;
        let categories = authored_action_categories_admitted(admitted_grammar, &descriptors)
            .map_err(preparation_error)?;
        let primary = grammar
            .categories
            .iter()
            .find(|category| category.primary)
            .ok_or_else(|| RuntimeError::Image("primary category is unavailable".into()))?
            .id;
        let contextual_keywords = match &grammar.parser_configuration.reservation {
            KeywordReservation::None => Vec::new(),
            KeywordReservation::Auto { contextual } => {
                budget.contextual_keywords(contextual)?;
                contextual.iter().cloned().collect()
            },
        };
        Ok(Arc::new(PreparedBackend {
            descriptors,
            absorption,
            categories,
            primary,
            contextual_keywords,
            admission: limits,
            observation_slots,
            observation_bytes,
        }))
    }
}

impl RuntimeParserBackend for PreparedBackend {
    fn parse(
        &self,
        session: &RuntimeLexicalSession<'_, '_, '_>,
        category: Option<CategoryId>,
        policy: RuntimePolicy,
    ) -> Result<Vec<WeightedParse>, RuntimeError> {
        let category = category.unwrap_or(self.primary);
        let primary = self
            .categories
            .iter()
            .position(|id| *id == category)
            .and_then(|index| u16::try_from(index).ok())
            .ok_or(RuntimeError::InvalidCategory(category))?;
        let source = OwnedTokenSource::from_admitted_session(
            session,
            SourceAdapterLimits {
                nodes: policy.max_lexer_states as usize,
                edges: policy.max_lexer_edges as usize,
                text_bytes: self.admission.max_encoded_bytes,
            },
        )
        .map_err(preparation_error)?;
        // All per-session action and routing metadata is admitted as a whole
        // before its existing constructors enter their classifier domains.
        let mut budget = PreparationBudget::new(self.admission);
        let actions =
            OwnedActionProvider::new_with_preparation(&source, &self.descriptors, |event| {
                use super::actions::OwnedActionPreparationEvent;
                let result = match event {
                    OwnedActionPreparationEvent::Domain(descriptors) => {
                        budget.selected_actions_and_routing(descriptors)
                    },
                    OwnedActionPreparationEvent::Selection { slots, bytes } => {
                        budget.selection_capacity(slots, bytes)
                    },
                };
                result.map_err(|error| {
                    super::actions::OwnedActionBuildError::Source(format!("{error:?}"))
                })
            })
            .map_err(preparation_error)?;
        budget
            .actions_and_routing(&self.descriptors)
            .map_err(preparation_error)?;
        let engine = OwnedWpdaEngine::new(
            &self.descriptors,
            &actions,
            primary,
            &self.contextual_keywords,
            &self.absorption,
            |_| Ok(()),
            |slots| {
                budget
                    .prefix_route_slots(slots)
                    .map_err(|error| super::engine::OwnedEngineError::Source(format!("{error:?}")))
            },
        )
        .map_err(preparation_error)?;
        let mut walker = WpdaWalker::new_for_category_with_limits(
            engine,
            primary,
            0,
            WalkerResourceLimits {
                parse_items: policy.max_parse_items as usize,
                forest_nodes: policy.max_forest_nodes as usize,
            },
        )
        .with_semantic_key_cache_entries(policy.max_forest_nodes as usize)
        .with_semantic_key_logical_bytes(self.admission.max_encoded_bytes);
        walker
            .run_to_end_of_input_limited(&source)
            .map_err(resource_error)?;
        let roots = match walker.resolve_at_end_of_input(&source) {
            WpdaResolveResult::Accepted { roots, .. } => roots,
            WpdaResolveResult::RealizationFailed { error, .. } => {
                return Err(realization_error(error))
            },
            _ => return Err(RuntimeError::NoParse),
        };
        let cap = policy.max_semantic_results as usize;
        let mut output = Vec::new();
        for root in roots {
            let readings = walker
                .realize_root_complete_with_weights(root, cap)
                .map_err(realization_error)?;
            let size = output
                .len()
                .checked_add(readings.len())
                .ok_or(RuntimeError::SemanticResultLimit)?;
            if size > cap {
                return Err(RuntimeError::SemanticResultLimit);
            }
            output
                .try_reserve(readings.len())
                .map_err(|_| RuntimeError::SemanticResultLimit)?;
            for (value, weight) in readings {
                let term = value.downcast_ref::<OwnedTerm>().ok_or_else(|| {
                    RuntimeError::Reduction(
                        "original walker returned a non-owned category carrier".into(),
                    )
                })?;
                if term.category != primary {
                    return Err(RuntimeError::Reduction(
                        "original walker returned a different root category".into(),
                    ));
                }
                output.push(WeightedParse {
                    source: term.source.clone(),
                    syntax: term.syntax.clone(),
                    value: term.value.clone(),
                    weight: ParseWeight::SharedWpda(weight),
                    production: term.production,
                });
            }
        }
        if output.is_empty() {
            Err(RuntimeError::NoParse)
        } else {
            Ok(output)
        }
    }
}

fn resource_error(error: WalkerResourceError) -> RuntimeError {
    match error {
        WalkerResourceError::ParseItemLimit { .. } => RuntimeError::ParseItemLimit,
        WalkerResourceError::ForestNodeLimit { .. } => RuntimeError::ForestNodeLimit,
        WalkerResourceError::LimitsNotInstalled => {
            RuntimeError::InvalidRuntimePolicy("original walker limits are not installed")
        },
    }
}

fn realization_error(error: RealizationError) -> RuntimeError {
    use mettail_semantic_key::ContentKeyCacheError as KeyError;
    match error {
        RealizationError::Resource(error) => resource_error(error),
        RealizationError::ResultOverflow { .. } => RuntimeError::SemanticResultLimit,
        RealizationError::SemanticKey(KeyError::KeyBytesExhausted { limit, requested }) => {
            RuntimeError::SemanticKeyByteLimit { limit, requested }
        },
        RealizationError::Action {
            cause: ActionInvocationError::RuntimeSemantic(error),
            ..
        } => error,
        other => RuntimeError::Reduction(format!("original WPDA realization: {other}")),
    }
}
