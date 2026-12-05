use std::any::Any;
use std::convert::Infallible;

use mettail_grammar_core as core;
use mettail_prattail::automata::{
    lex_weight::LexicographicWeight, semiring::TropicalWeight, TokenKind,
};
use mettail_prattail::gss::{WpdaGss, WpdaGssNode};
use mettail_prattail::lexer_types::{LexAlternative, LexEntry, LexStream};
use mettail_prattail::runtime_backend::{
    compile_parser_image, RUNTIME_COMPILER_ABI, RUNTIME_UNICODE_ABI,
};
use mettail_prattail::wpda_owned::absorption::derive_absorption_rows;
use mettail_prattail::wpda_owned::actions::{OwnedActionProvider, OwnedTerm};
use mettail_prattail::wpda_owned::engine::{OwnedEngineActions, OwnedEngineError, OwnedWpdaEngine};
use mettail_prattail::wpda_owned::source::{OwnedTokenSource, SourceAdapterLimits};
use mettail_prattail::wpda_rule_analysis::atomic_prefix::UnifiedDescriptor;
use mettail_prattail::wpda_rule_analysis::authored_descriptors::{
    derive_authored_descriptors, DescriptorOptions, OwnedWpdaDescriptors,
};
use mettail_prattail::wpda_rule_analysis::authored_synthesis::{
    derive_authored_rules, AuthoredSynthesisEvent,
};
use mettail_prattail::wpda_runtime::{
    ActionArg, ActionInvocationError, ActionSignature, FrameCtx, MultiTokenSource, SemanticBuilder,
    SliceTokenSource, StackSymbolV2, WpdaResolveResult, WpdaState, WpdaTokenSource,
};
use mettail_prattail::wpda_walker::{
    ForkActionKind, RealizeRequestMode, WpdaEngine, WpdaStepAction, WpdaWalker,
};
use mettail_runtime::Language;
use proptest::prelude::*;

mod fixture {
    mettail_macros::language! {
        name: OwnedLeadingTokenCapture,
        options { emit_tests: false, emit_simulator: false, emit_blockly: false },
        types { noadmit Solo noadmit Many },
        tokens { Word = "@[a-z]+"; },
        terms {
            One . |- text@Ident : Solo;
            First . |- text@Ident : Many;
            Second . |- text@Ident : Many;
            Custom . |- text@Word : Many;
        },
        equations {},
        rewrites {},
    }
}

type Policy = for<'a> fn(AuthoredSynthesisEvent<'a>) -> Result<(), Infallible>;

fn admit(_: AuthoredSynthesisEvent<'_>) -> Result<(), Infallible> {
    Ok(())
}

#[path = "fixture_host.rs"]
mod fixture_host;
use fixture_host::FixtureHost;

fn grammar() -> core::GrammarCoreV1 {
    let metadata = fixture::OwnedLeadingTokenCaptureLanguage.metadata();
    let bytes = metadata.generated_grammar_core_v1().unwrap_or_else(|| {
        panic!("original GrammarCore: {:?}", metadata.generated_grammar_core_refusal_v1())
    });
    postcard::from_bytes(bytes).unwrap()
}

fn descriptors(grammar: &core::GrammarCoreV1) -> OwnedWpdaDescriptors<Policy> {
    let occurrences: Vec<_> = grammar
        .wpda_original_occurrences
        .as_ref()
        .unwrap()
        .iter()
        .map(|id| id.0 as usize)
        .collect();
    let synthesis = derive_authored_rules(grammar, &occurrences, admit as Policy).unwrap();
    derive_authored_descriptors(
        grammar,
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
        |_, _, _, _| Ok::<_, Infallible>(()),
        |_, _| Ok::<_, Infallible>(false),
    )
    .unwrap()
}

fn with_owned<T>(
    input: &str,
    test: impl FnOnce(
        &core::GrammarCoreV1,
        &OwnedWpdaDescriptors<Policy>,
        &OwnedTokenSource<'_, '_, '_, '_>,
    ) -> T,
) -> T {
    let grammar = grammar();
    let descriptors = descriptors(&grammar);
    let image = compile_parser_image(&grammar).unwrap();
    let host = FixtureHost(grammar.fingerprint().unwrap());
    let parser = core::RuntimeParser::new(
        &grammar,
        &image,
        RUNTIME_COMPILER_ABI,
        RUNTIME_UNICODE_ABI,
        &host,
    )
    .unwrap();
    let session = parser.lexical_session(input).unwrap();
    let source = OwnedTokenSource::from_admitted_session(
        &session,
        SourceAdapterLimits {
            nodes: 1024,
            edges: 4096,
            text_bytes: 65536,
        },
    )
    .unwrap();
    test(&grammar, &descriptors, &source)
}

fn coordinate(
    descriptors: &OwnedWpdaDescriptors<Policy>,
    category: &str,
    label: &str,
) -> (u16, u16) {
    descriptors.label_index[&(category.into(), label.into())]
}

fn capture_rows(
    descriptors: &OwnedWpdaDescriptors<Policy>,
    owner: u16,
    kind: &str,
) -> Vec<(u16, u16)> {
    descriptors.prefixes[usize::from(owner)]
        .0
        .values()
        .flat_map(|bucket| &bucket.descs)
        .filter_map(|desc| match desc {
            UnifiedDescriptor::LeadingTokenKindCapture { rule_idx, body_src_idx, kind_name }
                if kind_name == kind =>
            {
                Some((*rule_idx, *body_src_idx))
            },
            _ => None,
        })
        .collect()
}

fn assert_census(descriptors: &OwnedWpdaDescriptors<Policy>) {
    assert_eq!(descriptors.synthesis.categories.len(), 2);
    let (solo, one) = coordinate(descriptors, "Solo", "One");
    let (many, first) = coordinate(descriptors, "Many", "First");
    let (_, second) = coordinate(descriptors, "Many", "Second");
    let (_, custom) = coordinate(descriptors, "Many", "Custom");
    assert_eq!(capture_rows(descriptors, solo, "Ident"), vec![(one, solo)]);
    assert_eq!(capture_rows(descriptors, many, "Ident"), vec![(first, many), (second, many)]);
    assert_eq!(capture_rows(descriptors, many, "Word"), vec![(custom, many)]);
    assert!(capture_rows(descriptors, solo, "Word").is_empty());
    for buckets in &descriptors.prefixes {
        for desc in buckets.0.values().flat_map(|bucket| &bucket.descs) {
            assert!(!matches!(desc, UnifiedDescriptor::CrossCatPrefixUnary { .. }));
        }
    }
}

fn assert_step(
    owned: &OwnedWpdaEngine<'_, Policy>,
    source: &dyn WpdaTokenSource,
    floor: u8,
    owner: u16,
) -> WpdaStepAction<LexicographicWeight> {
    let state = WpdaState::PrefixDispatch { pos: 0, cur_bp: floor };
    let gss = WpdaGss::new();
    let top = WpdaGssNode {
        pos: 0,
        symbol: StackSymbolV2::category_entry_goal(owner),
    };
    let actual = owned.step(&state, &gss, Some(&top), 0, source, FrameCtx::EMPTY);
    let expected = fixture::OwnedLeadingTokenCaptureWpdaEngine.step(
        &state,
        &gss,
        Some(&top),
        0,
        source,
        FrameCtx::EMPTY,
    );
    assert_eq!(format!("{actual:?}"), format!("{expected:?}"));
    actual
}

fn assert_realization(input: &str, category: &str, labels: &[&str], floor: u8) {
    with_owned(input, |grammar, descriptors, source| {
        assert_census(descriptors);
        let owner = coordinate(descriptors, category, labels[0]).0;
        let kind = if input.starts_with('@') {
            "Word"
        } else {
            "Ident"
        };
        let actions = OwnedActionProvider::new(source, descriptors, |_| Ok(())).unwrap();
        let absorption = derive_absorption_rows(grammar, descriptors).unwrap();
        let engine = OwnedWpdaEngine::new(
            descriptors,
            &actions,
            owner,
            &[],
            &absorption,
            |_| Ok(()),
            |_| Ok(()),
        )
        .unwrap();
        let action = assert_step(&engine, source, floor, owner);
        let WpdaStepAction::Fork { branches, consume_trigger } = action else {
            panic!("capture prefix must fork")
        };
        assert!(!consume_trigger);
        assert_eq!(branches.len(), labels.len());
        for (branch, label) in branches.iter().zip(labels) {
            let (_, rule) = coordinate(descriptors, category, label);
            assert_eq!(branch.symbol, StackSymbolV2::rule_at(owner, rule, 1, Some(floor)));
            assert_eq!(
                branch.new_state,
                WpdaState::BinderRule {
                    result_src_idx: owner,
                    rule_idx: rule,
                    body_src_idx: owner,
                    outer_bp: floor
                }
            );
            assert_eq!(branch.weight, mettail_prattail::wpda_runtime::lex_w(0.0, owner, rule));
            assert!(
                matches!(&branch.action_kind, ForkActionKind::GuardedConsumeTokenKindAndPush { kind_name } if kind_name == kind)
            );
            assert_eq!(
                engine.fork_emission_ordinal(2, owner, rule),
                fixture::OwnedLeadingTokenCaptureWpdaEngine.fork_emission_ordinal(2, owner, rule)
            );
            let signature = actions.action_signature(owner, rule).unwrap();
            assert_eq!(
                signature,
                fixture::OwnedLeadingTokenCaptureWpdaEngine
                    .action_signature(owner, rule)
                    .unwrap()
            );
            assert_eq!(signature.arity, 1);
            assert_eq!(signature.output_cat, owner);
        }
        let mut walker = WpdaWalker::new_for_category(engine, owner, 0);
        walker.run_to_end_of_input(10000, source).unwrap();
        let resolved = walker.resolve_at_end_of_input(source);
        let WpdaResolveResult::Accepted { roots, .. } = resolved else {
            panic!("owned capture {input:?}: {resolved:?}")
        };
        let mut actual = Vec::new();
        for root in roots {
            for (value, weight) in walker
                .realize_root_to_terms_with_weights(
                    root,
                    Some(32),
                    RealizeRequestMode::BoundedEnumeration,
                )
                .unwrap()
            {
                let term = value.downcast_ref::<OwnedTerm>().unwrap();
                let production = grammar
                    .productions
                    .iter()
                    .find(|production| Some(production.id) == term.production)
                    .unwrap();
                assert!(labels.contains(&production.label.as_str()));
                let (_, rule) = coordinate(descriptors, category, &production.label);
                let span = core::SourceSpan { start: 0, end: input.len() as u32 };
                assert_eq!(term.category, owner);
                assert_eq!(term.span, span);
                assert_eq!(term.syntax, term.value);
                let reduction = &grammar.reductions[production.reduction as usize];
                let expected = core::DynamicValue::Term(Box::new(core::DynamicTerm {
                    category: reduction.output_category,
                    constructor: reduction.constructor,
                    fields: vec![core::DynamicValue::Text(input.to_string())],
                    span,
                }));
                assert_eq!(term.syntax, expected);
                let retained = term.source.as_ref().unwrap();
                assert_eq!(retained.node().origin.engine_category, owner);
                assert_eq!(retained.node().origin.engine_rule, Some(rule));
                assert_eq!(retained.node().origin.span, span);
                let Some(Some(core::RuntimeSourcePayload::Text {
                    text,
                    identifier,
                    position,
                    occurrence,
                })) = retained.argument(&[0])
                else {
                    panic!("one original token capture")
                };
                assert_eq!(text, input);
                assert!(!identifier);
                assert_eq!(*position, 0);
                assert_eq!(*occurrence, WpdaTokenSource::token_occurrence(source, 0, 0));
                actual.push((production.label.clone(), text.clone(), weight));
            }
        }
        let mut generated =
            WpdaWalker::new_for_category(fixture::OwnedLeadingTokenCaptureWpdaEngine, owner, 0);
        generated.run_to_end_of_input(10000, source).unwrap();
        let resolved = generated.resolve_at_end_of_input(source);
        let WpdaResolveResult::Accepted { roots, .. } = resolved else {
            panic!("generated capture {input:?}: {resolved:?}")
        };
        let mut expected = Vec::new();
        for root in roots {
            for (value, weight) in generated
                .realize_root_to_terms_with_weights(
                    root,
                    Some(32),
                    RealizeRequestMode::BoundedEnumeration,
                )
                .unwrap()
            {
                let (label, text) = if category == "Solo" {
                    match value.downcast_ref::<fixture::Solo>().unwrap() {
                        fixture::Solo::One(text) => ("One", text),
                    }
                } else {
                    match value.downcast_ref::<fixture::Many>().unwrap() {
                        fixture::Many::First(text) => ("First", text),
                        fixture::Many::Second(text) => ("Second", text),
                        fixture::Many::Custom(text) => ("Custom", text),
                    }
                };
                assert_eq!(text, input);
                expected.push((label.to_string(), text.clone(), weight));
            }
        }
        actual.sort();
        expected.sort();
        assert_eq!(actual.len(), labels.len());
        assert_eq!(actual, expected);
    });
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn generated_owned_leading_capture_preserves_parser_observations(word in "[a-z]{1,8}", floor in any::<u8>()) {
        assert_realization(&word, "Solo", &["One"], floor);
        assert_realization(&word, "Many", &["First", "Second"], floor);
        assert_realization(&format!("@{word}"), "Many", &["Custom"], floor);
    }

    #[test]
    fn generated_owned_leading_capture_preserves_lexical_branches(word in "[a-z]{1,8}", floor in any::<u8>(), reverse in any::<bool>()) {
        with_owned(&word, |grammar, descriptors, source| {
            assert_census(descriptors);
            let owner = coordinate(descriptors, "Many", "First").0;
            let actions = OwnedActionProvider::new(source, descriptors, |_| Ok(())).unwrap();
            let absorption = derive_absorption_rows(grammar, descriptors).unwrap();
            let owned = OwnedWpdaEngine::new(descriptors, &actions, owner, &[], &absorption, |_| Ok(()), |_| Ok(())).unwrap();
            for reverse in [reverse, !reverse] {
                let ident = LexAlternative { kind: TokenKind::Ident, text: word.clone(), end_byte: word.len(), weight: TropicalWeight::new(0.0) };
                let custom = LexAlternative { kind: TokenKind::Custom("Word".into()), text: format!("@{word}"), end_byte: word.len() + 1, weight: TropicalWeight::new(1.0) };
                let alternatives = if reverse { vec![custom, ident] } else { vec![ident, custom] };
                let tokens = MultiTokenSource::new(LexStream { entries: vec![LexEntry { byte_start: 0, alternatives }] });
                let action = assert_step(&owned, &tokens, floor, owner);
                let WpdaStepAction::Fork { branches, consume_trigger } = action else { panic!("two capture readings require a fork") };
                assert!(!consume_trigger);
                let expected: Vec<_> = if reverse {
                    vec![("Custom", "Word", 0), ("First", "Ident", 1), ("Second", "Ident", 1)]
                } else {
                    vec![("First", "Ident", 0), ("Second", "Ident", 0), ("Custom", "Word", 1)]
                };
                assert_eq!(branches.len(), expected.len());
                for (branch, (label, kind_name, alternative)) in branches.iter().zip(expected) {
                    let (_, rule) = coordinate(descriptors, "Many", label);
                    assert_eq!(branch.symbol, StackSymbolV2::rule_at(owner, rule, 1, Some(floor)));
                    assert_eq!(branch.new_state, WpdaState::BinderRule { result_src_idx: owner, rule_idx: rule, body_src_idx: owner, outer_bp: floor });
                    if alternative == 0 {
                        assert!(matches!(&branch.action_kind, ForkActionKind::GuardedConsumeTokenKindAndPush { kind_name: actual } if actual == kind_name));
                        assert_eq!(branch.weight, mettail_prattail::wpda_runtime::lex_w(0.0, owner, rule));
                    } else {
                        let text = if kind_name == "Word" { format!("@{word}") } else { word.clone() };
                        let kind = if kind_name == "Word" { TokenKind::Custom("Word".into()) } else { TokenKind::Ident };
                        assert!(matches!(&branch.action_kind, ForkActionKind::ConsumeTokenKindAtAndPush { alt_idx, kind_name: actual, kind: actual_kind, text: actual_text, next_pos } if *alt_idx == 1 && actual == kind_name && actual_kind == &kind && actual_text == &text && *next_pos == tokens.next_pos(0, 1).unwrap()));
                        assert_eq!(branch.weight, mettail_prattail::wpda_runtime::lex_w_alt_with_len(text.len() as u16, 0.0, owner, rule, 1));
                    }
                    assert_eq!(owned.fork_emission_ordinal(2, owner, rule), fixture::OwnedLeadingTokenCaptureWpdaEngine.fork_emission_ordinal(2, owner, rule));
                }
            }
        });
    }
}

struct MissingAction<'a> {
    inner: &'a dyn OwnedEngineActions,
    target: (u16, u16),
}

impl OwnedEngineActions for MissingAction<'_> {
    fn action_signature(&self, category: u16, rule: u16) -> Option<ActionSignature<'_>> {
        if (category, rule) == self.target {
            None
        } else {
            self.inner.action_signature(category, rule)
        }
    }
    fn execute_action(
        &self,
        category: u16,
        rule: u16,
        builder: &mut SemanticBuilder,
        args: Vec<ActionArg>,
    ) -> Result<(), ActionInvocationError> {
        self.inner.execute_action(category, rule, builder, args)
    }
    fn term_category(&self, value: &(dyn Any + Send + Sync)) -> Option<u16> {
        self.inner.term_category(value)
    }
}

#[test]
fn owned_leading_capture_admission_preserves_refusals() {
    with_owned("word", |grammar, descriptors, source| {
        assert_census(descriptors);
        let actions = OwnedActionProvider::new(source, descriptors, |_| Ok(())).unwrap();
        let absorption = derive_absorption_rows(grammar, descriptors).unwrap();
        let owner = coordinate(descriptors, "Many", "First").0;
        let mut spent = 0;
        let admitted = OwnedWpdaEngine::new(
            descriptors,
            &actions,
            owner,
            &[],
            &absorption,
            |_| Ok(()),
            |slots| {
                spent += slots;
                Ok(())
            },
        );
        assert!(admitted.is_ok());
        let kinds = [TokenKind::Integer, TokenKind::Eof];
        let texts = ["7", ""];
        let unrelated = SliceTokenSource::with_texts(&kinds, &texts);
        let state = WpdaState::PrefixDispatch { pos: 0, cur_bp: 0 };
        let gss = WpdaGss::new();
        {
            let mut recovery = mettail_prattail::recovery::RecoveryConfig::default();
            recovery.max_recovery_depth = 0;
            let _recovery_guard =
                mettail_prattail::recovery_cohort::RecoveryConfigPinGuard::pin(&recovery);
            for category in ["Solo", "Many"] {
                let label = if category == "Solo" { "One" } else { "First" };
                let owner = coordinate(descriptors, category, label).0;
                let top = WpdaGssNode {
                    pos: 0,
                    symbol: StackSymbolV2::category_entry_goal(owner),
                };
                assert!(matches!(
                    admitted.as_ref().unwrap().step(
                        &state,
                        &gss,
                        Some(&top),
                        0,
                        &unrelated,
                        FrameCtx::EMPTY
                    ),
                    WpdaStepAction::Error(_)
                ));
                assert!(matches!(
                    fixture::OwnedLeadingTokenCaptureWpdaEngine.step(
                        &state,
                        &gss,
                        Some(&top),
                        0,
                        &unrelated,
                        FrameCtx::EMPTY
                    ),
                    WpdaStepAction::Error(_)
                ));
            }
        }
        drop(admitted);
        assert!(spent > 0);
        for capacity in [spent, spent - 1] {
            let mut left = capacity;
            let result = OwnedWpdaEngine::new(
                descriptors,
                &actions,
                owner,
                &[],
                &absorption,
                |_| Ok(()),
                |slots| {
                    left = left
                        .checked_sub(slots)
                        .ok_or_else(|| OwnedEngineError::Source("capacity".into()))?;
                    Ok(())
                },
            );
            assert_eq!(result.is_ok(), capacity == spent);
            if capacity == spent {
                assert_eq!(left, 0);
            } else {
                assert!(
                    matches!(result, Err(OwnedEngineError::Source(ref reason)) if reason == "capacity")
                );
            }
        }
        for (category, label) in
            [("Solo", "One"), ("Many", "First"), ("Many", "Second"), ("Many", "Custom")]
        {
            let target = coordinate(descriptors, category, label);
            let missing = MissingAction { inner: &actions, target };
            assert!(
                matches!(OwnedWpdaEngine::new(descriptors, &missing, owner, &[], &absorption, |_| Ok(()), |_| Ok(())), Err(OwnedEngineError::MissingAction { category, rule }) if (category, rule) == target)
            );
        }
    });
}
