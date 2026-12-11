//! Grammar-declared opening tokens must not silently elect one prefix route.
//!
//! The generated parser has a structural collection route and an ordinary
//! constructor for each tested opener. Complete parses of the empty forms are
//! intentionally ambiguous, so losing either route is observable at the
//! `parse_via_wpda_all` boundary. The examples cover a conventional pair,
//! a compound pair, a mixed pair, and two distinct collections sharing one
//! opener. A separate unique route exercises deep nesting without making the
//! deliberately ambiguous examples grow exponentially.

#![allow(unused_imports, dead_code)]

use mettail_runtime::Language;
use std::collections::BTreeSet;

#[path = "../../languages/tests/definitions/prefix_opener_union.rs"]
mod fixture;
use fixture::*;

fn readings(source: &str) -> BTreeSet<String> {
    Expr::parse_via_wpda_all(source)
        .unwrap_or_else(|error| panic!("failed to parse {source:?}: {error}"))
        .iter()
        .map(|term| format!("{term:?}"))
        .collect()
}

fn assert_routes(source: &str, expected: &[Expr]) {
    let found = readings(source);
    let expected: BTreeSet<_> = expected.iter().map(|term| format!("{term:?}")).collect();
    assert_eq!(found, expected, "complete constructor family for {source:?}");
}

#[test]
fn square_opener_keeps_two_collections_and_the_ordinary_constructor() {
    assert_routes(
        "[]",
        &[
            Expr::SquareComma(Default::default()),
            Expr::SquareSemicolon(Default::default()),
            Expr::SquareNullary,
        ],
    );
}

#[test]
fn conventional_compound_and_mixed_pairs_keep_collection_and_ordinary_routes() {
    assert_routes("()", &[Expr::Round(Default::default()), Expr::RoundNullary]);
    assert_routes("{}", &[Expr::Curly(Default::default()), Expr::CurlyNullary]);
    assert_routes("{||}", &[Expr::Compound(Default::default()), Expr::CompoundNullary]);
    assert_routes("#{}", &[Expr::HashOpen(Default::default()), Expr::HashNullary]);
    assert_routes("Map()", &[Expr::MapRound(Default::default()), Expr::MapRoundNullary]);
    assert_routes("(]", &[Expr::Mixed(Default::default()), Expr::MixedNullary]);
}

#[test]
fn secondary_collection_opener_consumes_its_own_edge() {
    assert_routes("{|}", &[Expr::Curly([Expr::Pipe].into_iter().collect())]);
}

#[test]
fn synthetic_collection_openers_require_the_parenthesis() {
    for source in ["Map x)", "seq x)"] {
        assert!(
            Expr::parse_via_wpda_all(source).is_err(),
            "accepted malformed opener: {source:?}"
        );
    }
}

#[test]
fn unique_collection_route_is_stack_safe_under_deep_nesting() {
    let depth = 256;
    let source = format!("{}x{}", "<".repeat(depth), ">".repeat(depth));
    assert_owned_generated_parity(&[&source]);
    let found = readings(&source);
    assert_eq!(found.len(), 1, "deep collection must have one complete reading");
    assert!(found
        .iter()
        .next()
        .is_some_and(|reading| reading.starts_with("Deep")));
}

proptest::proptest! {
    #![proptest_config(proptest::prelude::ProptestConfig::with_cases(16))]

    #[test]
    fn separator_evidence_disambiguates_shared_openers_without_losing_either_route(
        count in 2usize..7,
    ) {
        let comma = format!("[{}]", vec!["x"; count].join(","));
        let semicolon = format!("[{}]", vec!["x"; count].join(";"));
        let comma_readings = readings(&comma);
        let semicolon_readings = readings(&semicolon);
        proptest::prop_assert!(comma_readings.iter().any(|reading| reading.starts_with("SquareComma")));
        proptest::prop_assert!(!comma_readings.iter().any(|reading| reading.starts_with("SquareSemicolon")));
        proptest::prop_assert!(semicolon_readings.iter().any(|reading| reading.starts_with("SquareSemicolon")));
        proptest::prop_assert!(!semicolon_readings.iter().any(|reading| reading.starts_with("SquareComma")));
    }
}

struct FixtureHost([u8; 32]);

impl mettail_grammar_core::RuntimeHost for FixtureHost {
    fn capability_manifest(
        &self,
        key: &mettail_grammar_core::RuntimeCapabilityKey,
    ) -> Option<mettail_grammar_core::RuntimeCapabilityManifest> {
        (key.language_fingerprint == self.0).then(|| {
            mettail_grammar_core::RuntimeCapabilityManifest {
                key: key.clone(),
                code_commitment: [1; 32],
                abi: "prefix-opener-parity/1".into(),
                effects: [mettail_grammar_core::RuntimeEffect::Reduce]
                    .into_iter()
                    .collect(),
                cost: mettail_grammar_core::RuntimeLogicalCost {
                    base: 1,
                    per_input_byte: 1,
                    per_value: 1,
                    maximum: 1024,
                },
            }
        })
    }

    fn decode_token(&self, _: &str, _: &str) -> Result<mettail_grammar_core::DynamicValue, String> {
        panic!("constructor-only fixture must not decode a native token")
    }

    fn evaluate(
        &self,
        _: &mettail_grammar_core::NativeEvaluation,
        _: &[mettail_grammar_core::DynamicValue],
        _: mettail_grammar_core::SourceSpan,
    ) -> Result<mettail_grammar_core::DynamicValue, String> {
        panic!("constructor-only fixture must not run native evaluation")
    }
}

#[test]
fn owned_and_generated_wpdas_preserve_the_same_weighted_collision_readings() {
    assert_owned_generated_parity(&[
        "[]", "()", "{}", "{||}", "{|}", "#{}", "Map()", "(]", "<x>", "x",
    ]);
}

proptest::proptest! {
    #![proptest_config(proptest::prelude::ProptestConfig::with_cases(24))]

    #[test]
    fn owned_collection_actions_preserve_weighted_readings(
        count in 0usize..6,
        kind in 0usize..8,
        compound_element in proptest::bool::ANY,
    ) {
        let (open, separator, close) = [
            ("[", ",", "]"), ("[", ";", "]"), ("(", ",", ")"),
            ("{", ",", "}"), ("{|", ",", "|}"), ("#{", ",", "}"),
            ("Map(", ",", ")"),
            ("seq(", ",", ")"),
        ][kind];
        let element = if compound_element { "pair(x,x)" } else { "x" };
        let source = format!("{open}{}{close}", vec![element; count].join(separator));
        assert_owned_generated_parity(&[&source, element]);
    }
}

fn assert_owned_generated_parity(source_texts: &[&str]) {
    assert_language_parity(
        PrefixOpenerUnionLanguage.metadata(),
        PrefixOpenerUnionWpdaEngine,
        0,
        source_texts,
        false,
    );
}

type FixtureTerm = std::sync::Arc<dyn std::any::Any + Send + Sync>;

enum FixtureField {
    Term(FixtureTerm),
    Collection(mettail_grammar_core::CollectionKind, Vec<FixtureTerm>),
}

impl FixtureField {
    fn term<T: std::any::Any + Send + Sync>(&self) -> std::sync::Arc<T> {
        let Self::Term(value) = self else {
            panic!("fixture field must contain a term");
        };
        value.clone().downcast().expect("fixture child category")
    }

    fn elements<T: Clone + std::any::Any + Send + Sync>(
        &self,
        expected: mettail_grammar_core::CollectionKind,
    ) -> Vec<T> {
        let Self::Collection(kind, entries) = self else {
            panic!("fixture field must contain a collection");
        };
        assert_eq!(*kind, expected, "fixture collection kind");
        entries
            .iter()
            .map(|value| {
                value
                    .downcast_ref::<T>()
                    .expect("fixture element category")
                    .clone()
            })
            .collect()
    }
}

fn fixture_constructor(category: &str, label: &str, fields: &[FixtureField]) -> FixtureTerm {
    use mettail_grammar_core::CollectionKind::{Bag, List};
    use projection_fixture::{Bare, Leaf, Root};
    use std::sync::Arc;

    match (category, label, fields) {
        ("Expr", "Atom", []) => Arc::new(Expr::Atom),
        ("Expr", "Pipe", []) => Arc::new(Expr::Pipe),
        ("Expr", "SquareComma", [xs]) => {
            Arc::new(Expr::SquareComma(xs.elements(Bag).into_iter().collect()))
        },
        ("Expr", "SquareSemicolon", [xs]) => {
            Arc::new(Expr::SquareSemicolon(xs.elements(Bag).into_iter().collect()))
        },
        ("Expr", "SquareNullary", []) => Arc::new(Expr::SquareNullary),
        ("Expr", "Round", [xs]) => Arc::new(Expr::Round(xs.elements(Bag).into_iter().collect())),
        ("Expr", "RoundNullary", []) => Arc::new(Expr::RoundNullary),
        ("Expr", "Curly", [xs]) => Arc::new(Expr::Curly(xs.elements(Bag).into_iter().collect())),
        ("Expr", "CurlyNullary", []) => Arc::new(Expr::CurlyNullary),
        ("Expr", "Compound", [xs]) => {
            Arc::new(Expr::Compound(xs.elements(Bag).into_iter().collect()))
        },
        ("Expr", "CompoundNullary", []) => Arc::new(Expr::CompoundNullary),
        ("Expr", "HashOpen", [xs]) => {
            Arc::new(Expr::HashOpen(xs.elements(Bag).into_iter().collect()))
        },
        ("Expr", "HashNullary", []) => Arc::new(Expr::HashNullary),
        ("Expr", "MapRound", [xs]) => {
            Arc::new(Expr::MapRound(xs.elements(Bag).into_iter().collect()))
        },
        ("Expr", "MapRoundNullary", []) => Arc::new(Expr::MapRoundNullary),
        ("Expr", "Mixed", [xs]) => Arc::new(Expr::Mixed(xs.elements(Bag).into_iter().collect())),
        ("Expr", "MixedNullary", []) => Arc::new(Expr::MixedNullary),
        ("Expr", "Deep", [xs]) => Arc::new(Expr::Deep(xs.elements(Bag).into_iter().collect())),
        ("Expr", "Pair", [left, right]) => Arc::new(Expr::Pair(left.term(), right.term())),
        ("Expr", "Sequence", [xs]) => Arc::new(Expr::Sequence(xs.elements(List))),
        ("Root", "RootComma", [xs]) => {
            Arc::new(Root::RootComma(xs.elements(Bag).into_iter().collect()))
        },
        ("Root", "RootSemicolon", [xs]) => {
            Arc::new(Root::RootSemicolon(xs.elements(Bag).into_iter().collect()))
        },
        ("Root", "Group", [body]) => Arc::new(Root::Group(body.term())),
        ("Root", "Unit", []) => Arc::new(Root::Unit),
        ("Root", "FromLeaf", [leaf]) => Arc::new(Root::FromLeaf(leaf.term())),
        ("Root", "OtherLeaf", [leaf]) => Arc::new(Root::OtherLeaf(leaf.term())),
        ("Bare", "BareLeaf", [leaf]) => Arc::new(Bare::BareLeaf(leaf.term())),
        ("Leaf", "Atom", []) => Arc::new(Leaf::Atom),
        ("Leaf", "LeafBag", [xs]) => {
            Arc::new(Leaf::LeafBag(xs.elements(Bag).into_iter().collect()))
        },
        _ => panic!("unexpected fixture constructor or arity: {category}.{label}/{}", fields.len()),
    }
}

// The owned provider publishes a constructor reading as a reduction source
// (`DynamicValue::Source`) since e614f1d5, so this oracle reads the value
// through its source view. Each term and each collection opens a frame, and its
// `End` event converts the frame from the values its children left. An empty
// list field reads as `Sequence(0)`, which the owned semantic-key reader also
// accepts (`prattail/src/wpda_owned/semantic_keys.rs`). Before this change the
// oracle walked `DynamicValue::Term` and `DynamicValue::Collection` values.
fn owned_fixture_term(
    grammar: &mettail_grammar_core::GrammarCoreV1,
    term: &mettail_prattail::wpda_owned::actions::OwnedTerm,
) -> FixtureTerm {
    use mettail_grammar_core::{
        CategoryId, CollectionKind, ConstructorId, RuntimeSourceHead, RuntimeSourceViewEvent,
        RuntimeSourceViewValue,
    };

    enum Frame {
        Term {
            constructor: ConstructorId,
            category: CategoryId,
            fields: usize,
        },
        Collection {
            kind: CollectionKind,
            length: usize,
        },
    }

    let mut frames = Vec::<Frame>::new();
    let mut values = Vec::<FixtureField>::new();
    for event in term.value.view() {
        match event.expect("an owned fixture reading has a complete source view") {
            RuntimeSourceViewEvent::Value(RuntimeSourceViewValue::Term {
                category,
                head: RuntimeSourceHead::Constructor(constructor),
                fields,
                ..
            }) => {
                if frames.is_empty() {
                    assert!(values.is_empty(), "a fixture reading has exactly one root");
                    assert_eq!(category.0, u32::from(term.category));
                }
                frames.push(Frame::Term { constructor, category, fields });
            },
            RuntimeSourceViewEvent::Value(RuntimeSourceViewValue::Collection { kind, length }) => {
                frames.push(Frame::Collection { kind, length });
            },
            RuntimeSourceViewEvent::Value(RuntimeSourceViewValue::Sequence(0)) => {
                frames.push(Frame::Collection { kind: CollectionKind::List, length: 0 });
            },
            RuntimeSourceViewEvent::End => {
                let frame = frames.pop().expect("an End closes an open frame");
                match frame {
                    Frame::Term { constructor, category, fields } => {
                        let production = grammar
                            .productions
                            .iter()
                            .find(|production| production.constructor == constructor)
                            .expect("fixture constructor belongs to the captured grammar");
                        assert_eq!(production.result, category);
                        let declared = grammar
                            .categories
                            .iter()
                            .find(|declared| declared.id == category)
                            .expect("fixture category belongs to the captured grammar");
                        let fields = values.split_off(
                            values
                                .len()
                                .checked_sub(fields)
                                .expect("complete fixture fields"),
                        );
                        values.push(FixtureField::Term(fixture_constructor(
                            &declared.name,
                            &production.label,
                            &fields,
                        )));
                    },
                    Frame::Collection { kind, length } => {
                        let entries = values.split_off(
                            values
                                .len()
                                .checked_sub(length)
                                .expect("complete fixture collection"),
                        );
                        let terms = entries
                            .into_iter()
                            .map(|field| {
                                let FixtureField::Term(value) = field else {
                                    panic!("fixture collection contains only terms");
                                };
                                value
                            })
                            .collect();
                        values.push(FixtureField::Collection(kind, terms));
                    },
                }
            },
            other => panic!("fixture contains only constructor terms and collections: {other:?}"),
        }
    }
    assert!(frames.is_empty(), "every fixture value is closed");
    assert_eq!(values.len(), 1, "exactly one converted fixture root");
    let FixtureField::Term(value) = values.pop().expect("fixture root") else {
        panic!("fixture root must contain a term");
    };
    value
}

fn assert_language_parity<E>(
    metadata: &dyn mettail_runtime::LanguageMetadata,
    generated_engine: E,
    category: u16,
    source_texts: &[&str],
    check_capacity: bool,
) -> Vec<
    mettail_prattail::wpda_walker::WpdaStepAction<
        mettail_prattail::automata::lex_weight::LexicographicWeight,
    >,
>
where
    E: mettail_prattail::wpda_walker::WpdaEngine<
            mettail_prattail::automata::lex_weight::LexicographicWeight,
        > + Copy,
{
    use mettail_grammar_core as core;
    use mettail_prattail::runtime_backend::{
        compile_parser_image, RUNTIME_COMPILER_ABI, RUNTIME_UNICODE_ABI,
    };
    use mettail_prattail::wpda_owned::absorption::derive_absorption_rows;
    use mettail_prattail::wpda_owned::actions::{OwnedActionProvider, OwnedTerm};
    use mettail_prattail::wpda_owned::engine::{OwnedEngineActions, OwnedWpdaEngine};
    use mettail_prattail::wpda_owned::source::{OwnedTokenSource, SourceAdapterLimits};
    use mettail_prattail::wpda_rule_analysis::authored_descriptors::{
        derive_authored_descriptors, DescriptorOptions,
    };
    use mettail_prattail::wpda_rule_analysis::authored_synthesis::derive_authored_rules;
    use mettail_prattail::wpda_runtime::WpdaResolveResult;
    use mettail_prattail::wpda_walker::{RealizeRequestMode, WpdaEngine, WpdaWalker};
    use std::convert::Infallible;

    let artifacts = metadata
        .generated_semantic_artifacts_v1()
        .unwrap_or_else(|| {
            panic!(
                "original grammar refused: {:?}",
                metadata.generated_semantic_artifact_refusal_v1()
            )
        });
    let grammar: core::GrammarCoreV1 =
        postcard::from_bytes(artifacts.grammar_core_postcard).expect("captured grammar decodes");
    let occurrences: Vec<usize> = grammar
        .wpda_original_occurrences
        .as_ref()
        .expect("macro records original authored rules")
        .iter()
        .map(|id| id.0 as usize)
        .collect();
    let synthesis = derive_authored_rules(&grammar, &occurrences, |_| Ok::<_, Infallible>(()))
        .expect("shared authored synthesis");
    let descriptors = derive_authored_descriptors(
        &grammar,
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
    .expect("shared owned descriptors");
    assert!(
        descriptors
            .collections
            .iter()
            .any(|row| !row.spec.close_resumes_via_unwinding),
        "fixture must exercise previously rejected standalone collections"
    );
    let absorption =
        derive_absorption_rows(&grammar, &descriptors).expect("original absorption observations");
    let image = compile_parser_image(&grammar).expect("original runtime lexical image");
    let host = FixtureHost(grammar.fingerprint().expect("fixture fingerprint"));
    let parser = core::RuntimeParser::new(
        &grammar,
        &image,
        RUNTIME_COMPILER_ABI,
        RUNTIME_UNICODE_ABI,
        &host,
    )
    .expect("fixture runtime parser admits original image");

    let mut steps = Vec::new();
    for &source_text in source_texts {
        let session = parser
            .lexical_session(source_text)
            .expect("shared lexical session");
        let source = OwnedTokenSource::from_admitted_session(
            &session,
            SourceAdapterLimits {
                nodes: 1024,
                edges: 4096,
                text_bytes: 65536,
            },
        )
        .expect("shared token observations");
        let actions = OwnedActionProvider::new(&source, &descriptors, |_| Ok(()))
            .expect("owned actions admit fixture");
        let engine = OwnedWpdaEngine::new(
            &descriptors,
            &actions,
            0,
            &[],
            &absorption,
            |_| Ok(()),
            |_| Ok(()),
        )
        .expect("owned routing admits standalone collections");
        if check_capacity {
            assert_prefix_capacity(&descriptors, &actions, &absorption);
        }
        for bp in [0, 1, 127, 255] {
            steps.push(assert_prefix_step(&engine, &generated_engine, category, bp, &source));
        }
        for (owner, rules) in descriptors.synthesis.per_category.iter().enumerate() {
            for rule in 0..rules.len() {
                for site in [0, 1, 2, 3, 4, 255] {
                    assert_eq!(
                        engine.fork_emission_ordinal(site, owner as u16, rule as u16),
                        generated_engine.fork_emission_ordinal(site, owner as u16, rule as u16),
                        "election ordinal for site {site}, category {owner}, rule {rule}"
                    );
                }
            }
        }
        let mut owned = WpdaWalker::new_for_category(engine, category, 0);
        owned
            .run_to_end_of_input(10000, &source)
            .expect("owned walk");
        let WpdaResolveResult::Accepted { roots, .. } = owned.resolve_at_end_of_input(&source)
        else {
            panic!("owned engine refused {source_text:?}");
        };
        assert!(!roots.is_empty(), "owned acceptance must contain roots");
        let mut owned_readings = Vec::new();
        let mut owned_keys =
            mettail_runtime::exact_semantic_key::ContentKeyCache::with_max_entries(64);
        for root in roots {
            let readings = owned
                .realize_root_to_terms_with_weights(
                    root,
                    Some(32),
                    RealizeRequestMode::BoundedEnumeration,
                )
                .expect("owned complete readings");
            assert!(!readings.is_empty() && readings.len() < 32, "owned enumeration must complete");
            for (value, weight) in readings {
                let term = value
                    .downcast_ref::<OwnedTerm>()
                    .expect("owned term carrier");
                assert_eq!(term.category, category);
                assert_eq!(term.syntax, term.value);
                let converted = owned_fixture_term(&grammar, term);
                let key = generated_engine
                    .semantic_content_key(&converted, &mut owned_keys)
                    .expect("bounded converted key construction")
                    .expect("converted fixture has an exact semantic key");
                owned_readings.push((key.as_bytes().to_vec(), weight));
            }
        }
        owned_readings.sort();
        owned_readings.dedup_by(|left, right| left.0 == right.0);

        let mut generated = WpdaWalker::new_for_category(generated_engine, category, 0);
        generated
            .run_to_end_of_input(10000, &source)
            .expect("generated walk");
        let WpdaResolveResult::Accepted { roots, .. } = generated.resolve_at_end_of_input(&source)
        else {
            panic!("generated engine refused {source_text:?}");
        };
        assert!(!roots.is_empty(), "generated acceptance must contain roots");
        let mut generated_readings = Vec::new();
        let mut generated_keys =
            mettail_runtime::exact_semantic_key::ContentKeyCache::with_max_entries(64);
        for root in roots {
            let readings = generated
                .realize_root_to_terms_with_weights(
                    root,
                    Some(32),
                    RealizeRequestMode::BoundedEnumeration,
                )
                .expect("generated complete readings");
            assert!(
                !readings.is_empty() && readings.len() < 32,
                "generated enumeration must complete"
            );
            for (value, weight) in readings {
                let key = generated_engine
                    .semantic_content_key(&value, &mut generated_keys)
                    .expect("bounded generated key construction")
                    .expect("generated category has an exact semantic key");
                generated_readings.push((key.as_bytes().to_vec(), weight));
            }
        }
        generated_readings.sort();
        generated_readings.dedup_by(|left, right| left.0 == right.0);
        assert_eq!(owned_readings, generated_readings, "weighted route parity for {source_text:?}");
    }
    steps
}

fn assert_prefix_step<A, B>(
    owned: &A,
    generated: &B,
    category: u16,
    bp: u8,
    source: &dyn mettail_prattail::wpda_runtime::WpdaTokenSource,
) -> mettail_prattail::wpda_walker::WpdaStepAction<
    mettail_prattail::automata::lex_weight::LexicographicWeight,
>
where
    A: mettail_prattail::wpda_walker::WpdaEngine<
        mettail_prattail::automata::lex_weight::LexicographicWeight,
    >,
    B: mettail_prattail::wpda_walker::WpdaEngine<
        mettail_prattail::automata::lex_weight::LexicographicWeight,
    >,
{
    use mettail_prattail::gss::{WpdaGss, WpdaGssNode};
    use mettail_prattail::wpda_runtime::{FrameCtx, StackSymbolV2, WpdaState};
    use mettail_prattail::wpda_walker::WpdaStepAction;

    let gss = WpdaGss::new();
    let top = WpdaGssNode {
        pos: 0,
        symbol: StackSymbolV2::category_entry(category),
    };
    let state = WpdaState::PrefixDispatch { pos: 0, cur_bp: bp };
    let actual = owned.step(&state, &gss, Some(&top), 0, source, FrameCtx::EMPTY);
    let expected = generated.step(&state, &gss, Some(&top), 0, source, FrameCtx::EMPTY);
    match (&actual, &expected) {
        (
            WpdaStepAction::Fork {
                branches: left,
                consume_trigger: left_consume,
            },
            WpdaStepAction::Fork {
                branches: right,
                consume_trigger: right_consume,
            },
        ) => {
            assert!(!left.is_empty());
            assert_eq!(left_consume, right_consume);
            assert_eq!(left.len(), right.len(), "complete flat route union");
            for (ordinal, (left, right)) in left.iter().zip(right).enumerate() {
                assert_eq!(left.symbol, right.symbol, "route identity at {ordinal}");
                assert_eq!(left.weight, right.weight, "route weight at {ordinal}");
                assert_eq!(left.new_state, right.new_state, "continuation at {ordinal}");
                assert_eq!(
                    format!("{:?}", left.action_kind),
                    format!("{:?}", right.action_kind),
                    "action at {ordinal}"
                );
            }
        },
        (WpdaStepAction::Error(message), _) | (_, WpdaStepAction::Error(message)) => {
            panic!("declared prefix must have a route: {message}");
        },
        _ => assert_eq!(format!("{actual:?}"), format!("{expected:?}"), "singleton route"),
    }
    actual
}

fn assert_prefix_capacity<P>(
    descriptors: &mettail_prattail::wpda_rule_analysis::authored_descriptors::OwnedWpdaDescriptors<
        P,
    >,
    actions: &dyn mettail_prattail::wpda_owned::engine::OwnedEngineActions,
    absorption: &mettail_prattail::wpda_owned::engine::AbsorptionRows,
) {
    use mettail_prattail::wpda_owned::engine::{OwnedEngineError, OwnedWpdaEngine};

    let mut charges = Vec::new();
    let measured = OwnedWpdaEngine::new(
        descriptors,
        actions,
        0,
        &[],
        absorption,
        |_| Ok(()),
        |slots| {
            charges.push(slots);
            Ok(())
        },
    )
    .expect("complete route census");
    drop(measured);
    assert!(!charges.is_empty());
    let total: usize = charges.iter().sum();
    let refused = || OwnedEngineError::Source("test prefix capacity".into());
    for available in [0, total - 1, total] {
        let mut remaining = available;
        let result = OwnedWpdaEngine::new(
            descriptors,
            actions,
            0,
            &[],
            absorption,
            |_| Ok(()),
            |slots| {
                remaining = remaining.checked_sub(slots).ok_or_else(refused)?;
                Ok(())
            },
        );
        if available == total {
            assert!(result.is_ok());
            assert_eq!(remaining, 0);
        } else {
            assert!(matches!(result, Err(error) if error == refused()));
        }
    }
    for cut in 0..charges.len() {
        let mut calls = 0;
        let result = OwnedWpdaEngine::new(
            descriptors,
            actions,
            0,
            &[],
            absorption,
            |_| Ok(()),
            |slots| {
                let index = calls;
                calls += 1;
                assert_eq!(slots, charges[index]);
                if index == cut {
                    Err(refused())
                } else {
                    Ok(())
                }
            },
        );
        assert!(matches!(result, Err(error) if error == refused()));
        assert_eq!(calls, cut + 1);
    }
}

mod projection_fixture {
    mettail_macros::language! {
        name: PrefixProjectionCensus,
        options {
            emit_tests: false,
            emit_simulator: false,
            emit_blockly: false,
            parse_only: true,
        },
        types { noadmit Root noadmit Bare noadmit Leaf },
        terms {
            RootComma . xs:HashBag(Root) |- "(" xs.*sep(",") ")" : Root;
            RootSemicolon . xs:HashBag(Root) |- "(" xs.*sep(";") ")" : Root;
            Group . body:Root |- "(" body ")" : Root;
            Unit . |- "(" ")" : Root;
            FromLeaf . leaf:Leaf |- leaf : Root;
            OtherLeaf . leaf:Leaf |- leaf : Root;
            BareLeaf . leaf:Leaf |- leaf : Bare;
            Atom . |- "leaf" : Leaf;
            LeafBag . xs:HashBag(Leaf) |- "(" xs.*sep(",") ")" : Leaf;
        },
    }
}

#[test]
fn mixed_projection_bag_preserves_generated_owned_parity() {
    assert_language_parity(
        projection_fixture::PrefixProjectionCensusLanguage.metadata(),
        projection_fixture::PrefixProjectionCensusWpdaEngine,
        0,
        &["(leaf,leaf)"],
        false,
    );
}

#[test]
fn owned_prefix_capacity_refuses_each_incomplete_census() {
    assert_language_parity(
        PrefixOpenerUnionLanguage.metadata(),
        PrefixOpenerUnionWpdaEngine,
        0,
        &["[]"],
        true,
    );
    assert_language_parity(
        projection_fixture::PrefixProjectionCensusLanguage.metadata(),
        projection_fixture::PrefixProjectionCensusWpdaEngine,
        0,
        &["()"],
        true,
    );
}

proptest::proptest! {
    #![proptest_config(proptest::prelude::ProptestConfig::with_cases(16))]

    #[test]
    fn collection_projection_specialization_requires_a_result_collection(count in 0usize..5) {
        use mettail_prattail::wpda_runtime::WpdaState;
        use mettail_prattail::wpda_walker::{ForkActionKind, WpdaStepAction};
        use projection_fixture::{PrefixProjectionCensusLanguage, PrefixProjectionCensusWpdaEngine};

        let source = format!("({})", vec!["leaf"; count].join(","));
        for (category, specialized) in [(0, true), (1, false)] {
            let steps = assert_language_parity(
                PrefixProjectionCensusLanguage.metadata(),
                PrefixProjectionCensusWpdaEngine,
                category,
                &["()", "(leaf)", &source],
                false,
            );
            for step in steps {
                let WpdaStepAction::Fork { branches, .. } = step else {
                    panic!("grouping and projection must coexist");
                };
                let projections: Vec<_> = branches.iter().filter(|branch| matches!(
                    branch.new_state,
                    WpdaState::CrossCatDelegate { source_src_idx: 2, .. }
                )).collect();
                let identities: Vec<_> = projections.iter().map(|branch| (
                    branch.symbol.category_src_idx,
                    branch.symbol.rule_index_in_category,
                )).collect();
                if specialized {
                    assert_eq!(identities, [(0, 4), (0, 5)], "both declared projection rules retain their order");
                    assert!(projections.iter().all(|branch| matches!(
                        branch.action_kind, ForkActionKind::PushProjectionInline
                    )));
                    assert_eq!(branches.len(), 7, "grouping, binder, two collections, two projections, ordinary");
                } else {
                    assert_eq!(identities, [(1, 0)]);
                    assert!(matches!(projections[0].action_kind, ForkActionKind::Push));
                    assert_eq!(branches.len(), 3, "two grouping routes and the ordinary projection");
                }
            }
        }
    }
}
