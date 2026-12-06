use std::any::Any;
use std::convert::Infallible;
use std::sync::Arc;

use mettail_grammar_core as core;
use mettail_prattail::automata::{
    lex_weight::LexicographicWeight, semiring::TropicalWeight, TokenKind,
};
use mettail_prattail::gss::{WpdaGss, WpdaGssNode};
use mettail_prattail::lexer_types::{LexDag, LexDagEdge, LexDagNode};
use mettail_prattail::runtime_backend::{
    compile_parser_image, RUNTIME_COMPILER_ABI, RUNTIME_UNICODE_ABI,
};
use mettail_prattail::wpda_owned::absorption::derive_absorption_rows;
use mettail_prattail::wpda_owned::actions::{OwnedActionProvider, OwnedTerm};
use mettail_prattail::wpda_owned::engine::{OwnedEngineActions, OwnedEngineError, OwnedWpdaEngine};
use mettail_prattail::wpda_owned::semantic_keys::OwnedSemanticKeys;
use mettail_prattail::wpda_owned::source::{OwnedTokenSource, SourceAdapterLimits};
use mettail_prattail::wpda_rule_analysis::atomic_prefix::UnifiedDescriptor;
use mettail_prattail::wpda_rule_analysis::authored_descriptors::{
    derive_authored_descriptors, DescriptorOptions, OwnedWpdaDescriptors,
};
use mettail_prattail::wpda_rule_analysis::authored_synthesis::{
    derive_authored_rules, AuthoredSynthesisEvent,
};
use mettail_prattail::wpda_runtime::{
    ActionArg, ActionContext, ActionInvocationError, ActionSignature, FrameCtx, LatticeTokenSource,
    SemanticBuilder, SliceTokenSource, StackSymbolV2, WpdaResolveResult, WpdaState,
    WpdaTokenSource,
};
use mettail_prattail::wpda_walker::{
    ForkActionKind, RealizeRequestMode, WpdaEngine, WpdaStepAction, WpdaWalker,
};
use mettail_runtime::Language;
use proptest::prelude::*;

mod fixture {
    mettail_macros::language! {
        name: OwnedCrossCategoryPrefix,
        options { emit_tests: false, emit_simulator: false, emit_blockly: false },
        types { noadmit Expr noadmit Name },
        terms {
            Atom . |- "a" : Expr;
            Text . |- text@Ident : Expr;
            Word . |- text@Ident : Name;
            Single . name:Name |- "!" name : Expr;
            High . name:Name |- "~" name : Expr prefix(220);
            Fork . name:Name |- "#" name : Expr;
            Marked . name:Name |- "#" "[" name "]" : Expr;
            Union . name:Name |- "(" name : Expr;
            Quote . name:Name |- "quote" name : Expr;
            Tight . name:Name |- "tight" name : Expr prefix(220);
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
    let metadata = fixture::OwnedCrossCategoryPrefixLanguage.metadata();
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

fn coordinate(descriptors: &OwnedWpdaDescriptors<Policy>, label: &str) -> (u16, u16) {
    descriptors.label_index[&("Expr".into(), label.into())]
}

fn unary(descriptors: &OwnedWpdaDescriptors<Policy>, label: &str) -> (u16, u16, u16, u8) {
    let (owner, rule) = coordinate(descriptors, label);
    let rows: Vec<_> = descriptors.prefixes[usize::from(owner)]
        .0
        .values()
        .flat_map(|bucket| &bucket.descs)
        .filter_map(|desc| match desc {
            UnifiedDescriptor::CrossCatPrefixUnary { rule_idx, source_src_idx, operand_bp }
                if *rule_idx == rule =>
            {
                Some((owner, rule, *source_src_idx, *operand_bp))
            },
            _ => None,
        })
        .collect();
    assert_eq!(rows.len(), 1);
    assert_ne!(rows[0].0, rows[0].2);
    rows[0]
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
    let expected = fixture::OwnedCrossCategoryPrefixWpdaEngine.step(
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

fn assert_realization(input: &str, label: &str, word: &str) {
    with_owned(input, |grammar, descriptors, source| {
        let (owner, rule) = coordinate(descriptors, label);
        let actions = OwnedActionProvider::new(source, descriptors, |_| Ok(())).unwrap();
        let keys = OwnedSemanticKeys::new(source, descriptors).unwrap();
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
        let mut walker = WpdaWalker::new_for_category(engine, owner, 0);
        walker.run_to_end_of_input(10000, source).unwrap();
        let resolved = walker.resolve_at_end_of_input(source);
        let WpdaResolveResult::Accepted { roots, .. } = resolved else {
            panic!("owned {input:?}: {resolved:?}")
        };
        let mut actual = Vec::new();
        for root in roots {
            let readings = walker
                .realize_root_to_terms_with_weights(
                    root,
                    Some(32),
                    RealizeRequestMode::BoundedEnumeration,
                )
                .unwrap();
            assert!(!readings.is_empty() && readings.len() < 32);
            for (value, weight) in readings {
                let term = value.downcast_ref::<OwnedTerm>().unwrap();
                assert_eq!(term.category, owner);
                assert_eq!(term.span, core::SourceSpan { start: 0, end: input.len() as u32 });
                assert_eq!(term.syntax, term.value);
                let retained = term.source.as_ref().unwrap();
                assert_eq!(retained.node().origin.engine_rule, Some(rule));
                let Some(Some(core::RuntimeSourcePayload::Term(child))) = retained.argument(&[0])
                else {
                    panic!("one original foreign operand")
                };
                assert_ne!(child.node().origin.engine_category, owner);
                let mut child_position = source.next_pos(0, 0).unwrap();
                if label == "Marked" {
                    child_position = source.next_pos(child_position, 0).unwrap();
                }
                assert_eq!(source.peek_text(child_position), Some(word));
                let child_end = source.next_pos(child_position, 0).unwrap();
                assert_eq!(
                    child.node().origin.span,
                    core::SourceSpan {
                        start: source.position(child_position).unwrap().offset as u32,
                        end: source.position(child_end).unwrap().offset.min(input.len()) as u32
                    }
                );
                let mut cache =
                    mettail_runtime::exact_semantic_key::ContentKeyCache::with_max_entries(32);
                actual.push((
                    keys.content_key(&value, &mut cache)
                        .unwrap()
                        .unwrap()
                        .as_bytes()
                        .to_vec(),
                    weight,
                ));
            }
        }
        let mut generated =
            WpdaWalker::new_for_category(fixture::OwnedCrossCategoryPrefixWpdaEngine, owner, 0);
        generated.run_to_end_of_input(10000, source).unwrap();
        let resolved = generated.resolve_at_end_of_input(source);
        let WpdaResolveResult::Accepted { roots, .. } = resolved else {
            panic!("original {input:?}: {resolved:?}")
        };
        let mut expected = Vec::new();
        for root in roots {
            let readings = generated
                .realize_root_to_terms_with_weights(
                    root,
                    Some(32),
                    RealizeRequestMode::BoundedEnumeration,
                )
                .unwrap();
            assert!(!readings.is_empty() && readings.len() < 32);
            for (value, weight) in readings {
                let term = value.downcast_ref::<fixture::Expr>().unwrap();
                let child = Arc::new(fixture::Name::Word(word.into()));
                let original_value = match label {
                    "Single" => fixture::Expr::Single(child),
                    "High" => fixture::Expr::High(child),
                    "Fork" => fixture::Expr::Fork(child),
                    "Marked" => fixture::Expr::Marked(child),
                    "Union" => fixture::Expr::Union(child),
                    "Quote" => fixture::Expr::Quote(child),
                    "Tight" => fixture::Expr::Tight(child),
                    _ => panic!("fixture label"),
                };
                assert_eq!(term, &original_value);
                let mut cache =
                    mettail_runtime::exact_semantic_key::ContentKeyCache::with_max_entries(32);
                expected.push((
                    fixture::OwnedCrossCategoryPrefixWpdaEngine
                        .semantic_content_key(&value, &mut cache)
                        .unwrap()
                        .unwrap()
                        .as_bytes()
                        .to_vec(),
                    weight,
                ));
            }
        }
        actual.sort();
        actual.dedup();
        expected.sort();
        expected.dedup();
        assert!(!actual.is_empty());
        assert_eq!(actual, expected);
    });
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn generated_owned_cross_category_prefix_routes(word in "[A-Z]{1,6}", floor in any::<u8>()) {
        for (label, input) in [
            ("Single", format!("!{word}")), ("High", format!("~{word}")),
            ("Fork", format!("#{word}")), ("Marked", format!("#[{word}]")),
            ("Union", format!("({word}")),
        ] {
            assert_realization(&input, label, &word);
        }
        with_owned(&word, |grammar, descriptors, source| {
            let actions = OwnedActionProvider::new(source, descriptors, |_| Ok(())).unwrap();
            let absorption = derive_absorption_rows(grammar, descriptors).unwrap();
            let owner = coordinate(descriptors, "Single").0;
            let owned = OwnedWpdaEngine::new(descriptors, &actions, owner, &[], &absorption, |_| Ok(()), |_| Ok(())).unwrap();
            for (label, trigger) in [("Single", "!"), ("High", "~"), ("Fork", "#"), ("Union", "(")] {
                let (owner, rule, foreign, operand_bp) = unary(descriptors, label);
                let kinds = [TokenKind::Fixed(trigger.into()), TokenKind::Ident, TokenKind::Eof];
                let texts = [trigger, word.as_str(), ""];
                let tokens = SliceTokenSource::with_texts(&kinds, &texts);
                let action = assert_step(&owned, &tokens, floor, owner);
                assert_eq!(owned.fork_emission_ordinal(2, owner, rule), fixture::OwnedCrossCategoryPrefixWpdaEngine.fork_emission_ordinal(2, owner, rule));
                let expected_floor = mettail_prattail::binding_power::compute_prefix_bp("Name", (label == "High").then_some(220), &descriptors.binding_powers);
                assert_eq!(operand_bp, expected_floor);
                let expected_symbol = StackSymbolV2::rule_at(owner, rule, 0, Some(floor)).with_kind_return();
                let expected_state = WpdaState::CrossCatDelegate { source_src_idx: foreign, inner_cur_bp: operand_bp };
                match action {
                    WpdaStepAction::ConsumeAndPush { symbol, new_state, weight, .. } => {
                        assert!(matches!(label, "Single" | "High"));
                        assert_eq!(symbol, expected_symbol);
                        assert_eq!(new_state, expected_state);
                        assert_eq!(weight, mettail_prattail::wpda_runtime::lex_w(0.0, owner, rule));
                    },
                    WpdaStepAction::Fork { branches, .. } => {
                        assert!(matches!(label, "Fork" | "Union"));
                        let selected: Vec<_> = branches.iter().filter(|branch| branch.symbol == expected_symbol).collect();
                        assert_eq!(selected.len(), 1);
                        assert_eq!(selected[0].new_state, expected_state);
                        assert_eq!(selected[0].weight, mettail_prattail::wpda_runtime::lex_w(0.0, owner, rule));
                        assert!(branches.len() >= 2);
                    },
                    other => panic!("cross-category route {label}: {other:?}"),
                }
            }
        });
    }

    #[test]
    fn generated_owned_cross_category_lexical_variants(word in "[A-Z]{1,6}", floor in any::<u8>(), secondary in any::<bool>()) {
        for (label, trigger) in [("Quote", "quote"), ("Tight", "tight")] {
            assert_realization(&format!("{trigger} {word}"), label, &word);
            with_owned(&word, |grammar, descriptors, source| {
                let actions = OwnedActionProvider::new(source, descriptors, |_| Ok(())).unwrap();
                let absorption = derive_absorption_rows(grammar, descriptors).unwrap();
                let (owner, rule, foreign, operand_bp) = unary(descriptors, label);
                let owned = OwnedWpdaEngine::new(descriptors, &actions, owner, &[], &absorption, |_| Ok(()), |_| Ok(())).unwrap();
                for secondary in [secondary, !secondary] {
                    let ident_text = if secondary { format!("{trigger}x") } else { trigger[..trigger.len() - 1].to_owned() };
                    let ident_end = ident_text.len();
                    let fixed = LexDagEdge { kind: TokenKind::Fixed(trigger.into()), text: trigger.into(), end_byte: trigger.len(), target_node: 1, weight: TropicalWeight::new(0.0), alt_idx: u16::from(secondary) };
                    let ident = LexDagEdge { kind: TokenKind::Ident, text: ident_text, end_byte: ident_end, target_node: 2, weight: TropicalWeight::new(1.0), alt_idx: u16::from(!secondary) };
                    let edges = if secondary { vec![ident, fixed] } else { vec![fixed, ident] };
                    let tokens = LatticeTokenSource::new(LexDag {
                        nodes: vec![
                            LexDagNode { byte_start: 0, edges },
                            LexDagNode { byte_start: trigger.len(), edges: vec![] },
                            LexDagNode { byte_start: ident_end, edges: vec![] },
                        ],
                        byte_to_node: [(0, 0), (trigger.len(), 1), (ident_end, 2)].into_iter().collect(),
                        eof_node: if secondary { 2 } else { 1 },
                    });
                    let action = assert_step(&owned, &tokens, floor, owner);
                    let WpdaStepAction::Fork { branches, .. } = action else { panic!("different-length original lexical alternatives require a fork") };
                    let selected: Vec<_> = branches.iter().filter(|branch| branch.symbol.rule_index_in_category == rule).collect();
                    assert_eq!(selected.len(), 1);
                    let selected = selected[0];
                    assert_eq!(selected.symbol, StackSymbolV2::rule_at(owner, rule, 0, Some(floor)).with_kind_return());
                    assert_eq!(selected.new_state, WpdaState::CrossCatDelegate { source_src_idx: foreign, inner_cur_bp: operand_bp });
                    let alt = u16::from(secondary);
                    assert!(matches!(&selected.action_kind, ForkActionKind::LexAltCrossCatPrefixUnary { alt_idx, trigger: actual, rule_idx, next_pos } if *alt_idx == alt && actual == trigger && *rule_idx == rule && *next_pos == 1));
                    assert_eq!(owned.fork_emission_ordinal(2, owner, rule), fixture::OwnedCrossCategoryPrefixWpdaEngine.fork_emission_ordinal(2, owner, rule));
                    let expected_floor = mettail_prattail::binding_power::compute_prefix_bp("Name", (label == "Tight").then_some(220), &descriptors.binding_powers);
                    assert_eq!(operand_bp, expected_floor);
                }
            });
        }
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
fn owned_cross_category_prefix_admission_is_complete_and_bounded() {
    with_owned("!Z", |grammar, descriptors, source| {
        let actions = OwnedActionProvider::new(source, descriptors, |_| Ok(())).unwrap();
        let absorption = derive_absorption_rows(grammar, descriptors).unwrap();
        let (owner, rule, foreign, _) = unary(descriptors, "Single");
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
        let missing = MissingAction { inner: &actions, target: (owner, rule) };
        assert!(
            matches!(OwnedWpdaEngine::new(descriptors, &missing, owner, &[], &absorption, |_| Ok(()), |_| Ok(())), Err(OwnedEngineError::MissingAction { category, rule: missing_rule }) if category == owner && missing_rule == rule)
        );
        assert!(matches!(
            OwnedWpdaEngine::new(
                descriptors,
                &actions,
                u16::MAX,
                &[],
                &absorption,
                |_| Ok(()),
                |_| Ok(())
            ),
            Err(OwnedEngineError::MissingCategory(u16::MAX))
        ));
        let signature = actions.action_signature(owner, rule).unwrap();
        assert_eq!(
            signature,
            fixture::OwnedCrossCategoryPrefixWpdaEngine
                .action_signature(owner, rule)
                .unwrap()
        );
        assert_eq!(signature.expected_input_cats, &[foreign]);
        assert_eq!(signature.output_cat, owner);
        let wrong = Arc::new(OwnedTerm {
            category: owner,
            production: None,
            source: None,
            syntax: core::DynamicValue::Unit,
            value: core::DynamicValue::Unit,
            span: core::SourceSpan { start: 0, end: 1 },
        });
        let result = SemanticBuilder::invoke_selected_action_with(
            signature,
            vec![ActionArg::Term {
                value: wrong,
                type_name: std::any::type_name::<OwnedTerm>(),
            }],
            |builder, args| {
                actions.execute_action_with_context(
                    owner,
                    rule,
                    builder,
                    args,
                    ActionContext {
                        source_positions: Some((0, source.eof_node() as u32)),
                        result_category: Some(owner),
                    },
                )
            },
        )
        .unwrap();
        assert!(result.is_none());
        let mut unsupported = self::descriptors(grammar);
        let mut replaced = false;
        for bucket in unsupported.prefixes[usize::from(owner)].0.values_mut() {
            for desc in &mut bucket.descs {
                if matches!(desc, UnifiedDescriptor::CrossCatPrefixUnary { rule_idx, .. } if *rule_idx == rule)
                {
                    *desc = UnifiedDescriptor::CrossCatLhs {
                        source_src_idx: foreign,
                        sigil_leads_result_rule: false,
                    };
                    replaced = true;
                }
            }
        }
        assert!(replaced);
        assert!(matches!(
            OwnedWpdaEngine::new(
                &unsupported,
                &actions,
                owner,
                &[],
                &absorption,
                |_| Ok(()),
                |_| Ok(())
            ),
            Err(OwnedEngineError::Unsupported {
                feature: "cross-category LHS policy metadata",
                ..
            })
        ));
    });
}
