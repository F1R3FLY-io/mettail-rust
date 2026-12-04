use super::*;
use mettail_prattail::wpda_owned::engine::OwnedEngineActions;
use mettail_prattail::wpda_owned::semantic_keys::OwnedSemanticKeys;
use mettail_prattail::wpda_rule_analysis::authored_descriptors::OwnedWpdaDescriptors;
use mettail_prattail::wpda_rule_analysis::authored_synthesis::AuthoredSynthesisEvent;
use mettail_prattail::wpda_runtime::{ActionArg, ActionContext, BinderHandle, SemanticBuilder};
use mettail_prattail::wpda_walker::WpdaEngine;
use mettail_runtime::{Binder, FltNode, Scope, Var};
use proptest::prelude::*;
use std::any::Any;
use std::hash::Hash;
use std::sync::Arc;

mod fixture {
    mettail_macros::language! {
        name: OwnedGuestPredicate,
        options { emit_tests: false, emit_simulator: false, emit_blockly: false },
        types { Expr },
        tokens {
            Open = "[a-zA-Z_][a-zA-Z0-9_]*:[a-zA-Z_][a-zA-Z0-9_]*(\\.[a-zA-Z_][a-zA-Z0-9_]*)*`" push(guest_body);
            raw mode guest_body {
                Close = "`" pop;
                Hole = "\\$\\{[^}]*\\}";
                GuestChunk = "[^`$]+";
            }
        },
        terms {
            A . |- "A" : Expr;
            Guest . |- *flt(node, Open, Close) : Expr;
            Guarded . ?guard:Guard |- "guard" "(" guard ")" : Expr;
            Maybe . *opt(?guard:Guard)
                |- "maybe" *opt("(" *flt(node, Open, Close) "," guard ")") : Expr;
            Bind . ^x.body:[Expr -> Expr] |- "bind" "(" x ":" body ")" : Expr;
        },
        equations {},
        rewrites {},
    }
}

type Policy = for<'a> fn(AuthoredSynthesisEvent<'a>) -> Result<(), Infallible>;

fn admit_synthesis(_: AuthoredSynthesisEvent<'_>) -> Result<(), Infallible> {
    Ok(())
}

struct PayloadHost(FixtureHost);

impl core::RuntimeHost for PayloadHost {
    fn capability_manifest(
        &self,
        key: &core::RuntimeCapabilityKey,
    ) -> Option<core::RuntimeCapabilityManifest> {
        let mut manifest = core::RuntimeHost::capability_manifest(&self.0, key)?;
        if key.kind == core::RuntimeCapabilityKind::ForeignBridge {
            manifest.effects.insert(core::RuntimeEffect::Bridge);
        }
        Some(manifest)
    }

    fn decode_token(&self, decoder: &str, text: &str) -> Result<core::DynamicValue, String> {
        core::RuntimeHost::decode_token(&self.0, decoder, text)
    }

    fn evaluate(
        &self,
        evaluation: &core::NativeEvaluation,
        values: &[core::DynamicValue],
        span: core::SourceSpan,
    ) -> Result<core::DynamicValue, String> {
        core::RuntimeHost::evaluate(&self.0, evaluation, values, span)
    }
}

fn with_payload_source<T>(
    input: &str,
    test: impl FnOnce(
        &core::GrammarCoreV1,
        &OwnedTokenSource<'_, '_, '_, '_>,
        &OwnedWpdaDescriptors<Policy>,
    ) -> T,
) -> T {
    let metadata = fixture::OwnedGuestPredicateLanguage.metadata();
    assert!(metadata.generated_semantic_artifacts_v1().is_none());
    let semantic_refusal = metadata
        .generated_semantic_artifact_refusal_v1()
        .expect("the full guest/predicate semantic export must retain its refusal");
    assert!(
        semantic_refusal.contains("an exact installed structural codec is required"),
        "{semantic_refusal}"
    );
    let bytes = metadata.generated_grammar_core_v1().unwrap_or_else(|| {
        panic!(
            "GrammarCore artifact unavailable: {}",
            metadata
                .generated_grammar_core_refusal_v1()
                .unwrap_or("the generator supplied no refusal reason")
        )
    });
    let grammar: core::GrammarCoreV1 =
        postcard::from_bytes(bytes).expect("generated GrammarCore bytes must decode exactly");
    with_payload_grammar(&grammar, input, test)
}

fn with_payload_grammar<T>(
    grammar: &core::GrammarCoreV1,
    input: &str,
    test: impl FnOnce(
        &core::GrammarCoreV1,
        &OwnedTokenSource<'_, '_, '_, '_>,
        &OwnedWpdaDescriptors<Policy>,
    ) -> T,
) -> T {
    let occurrences: Vec<_> = grammar
        .wpda_original_occurrences
        .as_ref()
        .unwrap()
        .iter()
        .map(|id| id.0 as usize)
        .collect();
    let synthesis =
        derive_authored_rules(&grammar, &occurrences, admit_synthesis as Policy).unwrap();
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
    .unwrap();
    let image = compile_parser_image(&grammar).unwrap();
    let host = PayloadHost(FixtureHost(grammar.fingerprint().unwrap()));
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
    test(&grammar, &source, &descriptors)
}

fn invoke(
    actions: &OwnedActionProvider<'_, '_, '_, '_, '_>,
    source: &OwnedTokenSource<'_, '_, '_, '_>,
    descriptors: &OwnedWpdaDescriptors<Policy>,
    label: &str,
    args: Vec<ActionArg>,
) -> Option<OwnedTerm> {
    let &(category, rule) = &descriptors.label_index[&("Expr".into(), label.into())];
    let mut builder = SemanticBuilder::new();
    let result = actions.execute_action_with_context(
        category,
        rule,
        &mut builder,
        args,
        ActionContext {
            source_positions: Some((0, source.next_pos(0, 0).unwrap() as u32)),
            result_category: Some(category),
        },
    );
    let term = builder.take_result::<OwnedTerm>();
    if result.is_err() {
        assert!(term.is_none());
    }
    term
}

fn term_arg(term: OwnedTerm) -> ActionArg {
    ActionArg::Term {
        value: Arc::new(term),
        type_name: "OwnedTerm",
    }
}

fn capture(
    seed: u32,
    text: &str,
    holes: usize,
    typed: bool,
    repeated: bool,
) -> core::GuestBodyData {
    let mut capture = core::GuestBodyData {
        selector_name: format!("owner{seed}"),
        category: "Guest.Expr".into(),
        open_src: format!("owner{seed}:Guest.Expr`"),
        body_src: String::new(),
        holes: Vec::new(),
        pieces: Vec::new(),
        close_src: "`".into(),
        position: seed as usize,
    };
    if !text.is_empty() {
        capture.body_src.push_str(text);
        capture.pieces.push(core::GuestBodyPiece::Text {
            text: text.into(),
            range: core::GuestBodySourceRange { start: 0, end: text.len() },
        });
    }
    for id in 0..holes {
        let name = format!("hole{seed}_{id}");
        let category = typed.then(|| "Guest.Expr".to_owned());
        let syntax =
            format!("${{{name}{}}}", category.as_ref().map_or(String::new(), |c| format!(":{c}")));
        let start = capture.body_src.len();
        capture.body_src.push_str(&syntax);
        let range = core::GuestBodySourceRange { start, end: capture.body_src.len() };
        capture.holes.push(core::GuestBodyHole {
            id: id as u32,
            name,
            category,
            first_occurrence: range.clone(),
        });
        capture
            .pieces
            .push(core::GuestBodyPiece::Hole { id: id as u32, range });
        if repeated {
            let start = capture.body_src.len();
            capture.body_src.push_str(&syntax);
            capture.pieces.push(core::GuestBodyPiece::Hole {
                id: id as u32,
                range: core::GuestBodySourceRange { start, end: capture.body_src.len() },
            });
        }
    }
    capture
}

fn original(capture: &core::GuestBodyData) -> Result<FltNode, mettail_runtime::FltTemplateError> {
    use mettail_runtime::{FltHole, FltHoleId, FltSourceRange, FltTemplatePiece};
    FltNode::from_structural_parts(
        capture.selector_name.clone(),
        capture.category.clone(),
        capture.open_src.clone(),
        capture.body_src.clone(),
        capture
            .holes
            .iter()
            .map(|hole| FltHole {
                id: FltHoleId(hole.id),
                name: hole.name.clone(),
                category: hole.category.clone(),
                first_occurrence: FltSourceRange {
                    start: hole.first_occurrence.start,
                    end: hole.first_occurrence.end,
                },
            })
            .collect(),
        capture
            .pieces
            .iter()
            .map(|piece| match piece {
                core::GuestBodyPiece::Text { text, range } => FltTemplatePiece::Text {
                    text: text.clone(),
                    range: FltSourceRange { start: range.start, end: range.end },
                },
                core::GuestBodyPiece::Hole { id, range } => FltTemplatePiece::Hole {
                    id: FltHoleId(*id),
                    range: FltSourceRange { start: range.start, end: range.end },
                },
            })
            .collect(),
        capture.close_src.clone(),
        capture.position,
    )
}

#[derive(Hash)]
struct OriginalGuestHash<'a> {
    selector: &'a Var<String>,
    selector_name: &'a str,
    category: &'a str,
    open_src: &'a str,
    body_src: &'a str,
    holes: &'a [mettail_runtime::FltHole],
    pieces: &'a [mettail_runtime::FltTemplatePiece],
    close_src: &'a str,
    bounds: mettail_runtime::FltTemplateBounds,
    position: usize,
}

fn hash_bytes(value: &impl Hash) -> Vec<u8> {
    let mut hash = mettail_runtime::FramedSemanticKeyHasher::default();
    value.hash(&mut hash);
    hash.into_key()
}

fn guest_selector(selector: core::RuntimeSourceSelector<'_>) -> Var<String> {
    match selector {
        core::RuntimeSourceSelector::Free(variable) => Var::Free(variable.clone()),
        core::RuntimeSourceSelector::Bound(variable) => Var::Bound(variable),
    }
}

fn assert_guest(term: &OwnedTerm, expected: &core::GuestBodyData, original: &FltNode) {
    for projection in [core::RuntimeSourceProjection::Syntax, core::RuntimeSourceProjection::Value]
    {
        let mut count = 0;
        for event in term.source.as_ref().unwrap().view(projection) {
            if let core::RuntimeSourceViewEvent::Value(core::RuntimeSourceViewValue::GuestBody {
                capture,
                selector,
                bounds,
            }) = event.unwrap()
            {
                count += 1;
                assert_eq!(capture, expected);
                assert_eq!(bounds, original.bounds);
                let mut hash = mettail_runtime::FramedSemanticKeyHasher::default();
                core::hash_flt_structural(
                    capture,
                    &selector.as_var(),
                    bounds,
                    capture.position,
                    &mut hash,
                );
                assert_eq!(
                    hash.into_key(),
                    hash_bytes(&OriginalGuestHash {
                        selector: &original.selector.0,
                        selector_name: &original.selector_name,
                        category: &original.category,
                        open_src: &original.open_src,
                        body_src: &original.body_src,
                        holes: &original.holes,
                        pieces: &original.pieces,
                        close_src: &original.close_src,
                        bounds: original.bounds,
                        position: original.position,
                    })
                );
                assert_eq!(guest_selector(selector), original.selector.0);
            }
        }
        assert_eq!(count, 1);
    }
}

fn assert_predicate(term: &OwnedTerm, expected: &core::BehavioralPred) {
    for projection in [
        core::RuntimeSourceProjection::Syntax,
        core::RuntimeSourceProjection::Value,
        core::RuntimeSourceProjection::ReductionSyntax,
        core::RuntimeSourceProjection::ReductionValue,
    ] {
        let mut count = 0;
        for event in term.source.as_ref().unwrap().view(projection) {
            if let core::RuntimeSourceViewEvent::Value(core::RuntimeSourceViewValue::Predicate(
                value,
            )) = event.unwrap()
            {
                count += 1;
                assert_eq!(value, expected);
                assert_eq!(hash_bytes(value), hash_bytes(expected));
            }
        }
        assert_eq!(count, 1);
    }
}

fn assert_keys(keys: &OwnedSemanticKeys, term: &OwnedTerm, original: fixture::Expr) {
    let actual: Arc<dyn Any + Send + Sync> = Arc::new(term.clone());
    let original: Arc<dyn Any + Send + Sync> = Arc::new(original);
    for capacity in [0, 32] {
        let mut actual_cache =
            mettail_runtime::exact_semantic_key::ContentKeyCache::with_max_entries(capacity);
        let mut original_cache =
            mettail_runtime::exact_semantic_key::ContentKeyCache::with_max_entries(capacity);
        let expected = fixture::OwnedGuestPredicateWpdaEngine
            .semantic_content_key(&original, &mut original_cache)
            .unwrap()
            .unwrap();
        let observed = keys
            .content_key(&actual, &mut actual_cache)
            .unwrap()
            .unwrap();
        assert_eq!(observed.as_bytes(), expected.as_bytes());
        let mut exact =
            mettail_runtime::exact_semantic_key::ContentKeyCache::with_limits(32, observed.len());
        assert_eq!(observed, keys.content_key(&actual, &mut exact).unwrap().unwrap());
        let mut short = mettail_runtime::exact_semantic_key::ContentKeyCache::with_limits(
            32,
            observed.len() - 1,
        );
        assert!(matches!(
            keys.content_key(&actual, &mut short),
            Err(
                mettail_runtime::exact_semantic_key::ContentKeyCacheError::KeyBytesExhausted { .. }
            )
        ));
        assert!(short.is_empty());
        assert_eq!(
            observed,
            keys.content_key(&actual, &mut actual_cache)
                .unwrap()
                .unwrap()
        );
    }
}

fn assert_collections(first: &OwnedTerm, second: &OwnedTerm) {
    let values = vec![first.syntax.clone(), second.syntax.clone(), first.syntax.clone()];
    assert_ne!(values[0].semantic_key().unwrap(), values[1].semantic_key().unwrap());
    for (kind, expected_len) in [
        (core::CollectionKind::List, 3),
        (core::CollectionKind::Bag, 3),
        (core::CollectionKind::Set, 2),
    ] {
        let actual = core::DynamicValue::collection(kind, values.clone()).unwrap();
        let core::DynamicValue::Collection { entries, .. } = &actual else {
            panic!()
        };
        assert_eq!(entries.len(), expected_len);
        let actual_keys: Vec<_> = entries
            .iter()
            .map(|value| value.semantic_key().unwrap())
            .collect();
        let mut expected: Vec<_> = values
            .iter()
            .map(|value| value.semantic_key().unwrap())
            .collect();
        if kind != core::CollectionKind::List {
            expected.sort();
        }
        if kind == core::CollectionKind::Set {
            expected.dedup();
        }
        assert_eq!(actual_keys, expected);
        assert_eq!(actual, actual.clone());
        assert_eq!(hash_bytes(&actual), hash_bytes(&actual.clone()));
    }
    let pairs = vec![
        core::DynamicValue::Sequence(vec![first.syntax.clone(), second.syntax.clone()]),
        core::DynamicValue::Sequence(vec![second.syntax.clone(), first.syntax.clone()]),
    ];
    let mapped = core::DynamicValue::collection(core::CollectionKind::Map, pairs.clone()).unwrap();
    let mut reversed = pairs;
    reversed.reverse();
    assert_eq!(
        mapped,
        core::DynamicValue::collection(core::CollectionKind::Map, reversed).unwrap()
    );
    assert!(matches!(
        core::DynamicValue::collection(
            core::CollectionKind::Map,
            vec![
                core::DynamicValue::Sequence(vec![first.syntax.clone(), second.syntax.clone()]),
                core::DynamicValue::Sequence(vec![first.syntax.clone(), first.syntax.clone()]),
            ]
        ),
        Err(core::DynamicCollectionError::DuplicateMapKey)
    ));
    assert!(matches!(
        core::DynamicValue::collection(
            core::CollectionKind::Map,
            vec![core::DynamicValue::Sequence(vec![first.syntax.clone()]),]
        ),
        Err(core::DynamicCollectionError::InvalidMapEntry)
    ));
    assert!(postcard::to_allocvec(&first.syntax).is_err());
}

fn assert_selector_identity(term: &OwnedTerm, capture: &core::GuestBodyData, node: &FltNode) {
    let source = term.source.as_ref().unwrap();
    let Some(Some(core::RuntimeSourcePayload::Term(leaf))) = source.argument(&[0]) else {
        panic!()
    };
    let first = mettail_runtime::FreeVar::fresh_named(capture.selector_name.clone());
    let second = mettail_runtime::FreeVar::fresh_named(capture.selector_name.clone());
    let renamed = mettail_runtime::FreeVar {
        unique_id: first.unique_id,
        pretty_name: Some("different".into()),
    };
    let make = |selector| {
        core::RuntimeSource::new(core::RuntimeSourceNode {
            origin: leaf.node().origin.clone(),
            kind: core::RuntimeSourceKind::GuestBody {
                capture: Arc::new(capture.clone()),
                selector,
                bounds: node.bounds,
            },
        })
    };
    let values = [first.clone(), second, renamed]
        .into_iter()
        .map(|selector| {
            let source = make(selector.clone());
            let expected = FltNode {
                selector: mettail_runtime::OrdVar(Var::Free(selector)),
                ..node.clone()
            };
            let carrier = OwnedTerm {
                source: Some(source.clone()),
                ..term.clone()
            };
            assert_guest(&carrier, capture, &expected);
            core::DynamicValue::Source {
                source,
                projection: core::RuntimeSourceProjection::Syntax,
            }
        })
        .collect::<Vec<_>>();
    assert_ne!(values[0].semantic_key().unwrap(), values[1].semantic_key().unwrap());
    assert_eq!(values[0].semantic_key().unwrap(), values[2].semantic_key().unwrap());
}

fn assert_malformed_key(keys: &OwnedSemanticKeys, term: &OwnedTerm) {
    let original = term.source.as_ref().unwrap();
    let core::RuntimeSourceKind::Action { head, fields, .. } = &original.node().kind else {
        panic!()
    };
    let source = core::RuntimeSource::new(core::RuntimeSourceNode {
        origin: original.node().origin.clone(),
        kind: core::RuntimeSourceKind::Action {
            head: *head,
            arguments: Vec::new(),
            fields: fields.clone(),
            reduction: None,
            native_value: None,
        },
    });
    let syntax = core::DynamicValue::Source {
        source: source.clone(),
        projection: core::RuntimeSourceProjection::Syntax,
    };
    let owner: Arc<dyn Any + Send + Sync> = Arc::new(OwnedTerm {
        source: Some(source),
        syntax: syntax.clone(),
        value: syntax,
        ..term.clone()
    });
    let mut cache = mettail_runtime::exact_semantic_key::ContentKeyCache::with_max_entries(32);
    assert!(keys.content_key(&owner, &mut cache).is_err());
    assert!(cache.is_empty());
}

fn walk(
    grammar: &core::GrammarCoreV1,
    source: &OwnedTokenSource<'_, '_, '_, '_>,
    descriptors: &OwnedWpdaDescriptors<Policy>,
    actions: &OwnedActionProvider<'_, '_, '_, '_, '_>,
) -> Vec<OwnedTerm> {
    let keys = OwnedSemanticKeys::new(source, descriptors).unwrap();
    let absorption = derive_absorption_rows(grammar, descriptors).unwrap();
    let engine =
        OwnedWpdaEngine::new(descriptors, actions, 0, &[], &absorption, |_| Ok(()), |_| Ok(()))
            .unwrap();
    let mut walker = WpdaWalker::new_for_category(engine, 0, 0);
    walker.run_to_end_of_input(10_000, source).unwrap();
    let resolved = walker.resolve_at_end_of_input(source);
    let WpdaResolveResult::Accepted { roots, .. } = resolved else {
        panic!("owned payload parse: {resolved:?}")
    };
    let mut actual_keys = Vec::new();
    let mut actual = Vec::new();
    for root in roots {
        let terms = walker
            .realize_root_to_terms_with_weights(
                root,
                Some(16),
                RealizeRequestMode::BoundedEnumeration,
            )
            .unwrap();
        assert!(terms.len() < 16);
        for (term, weight) in terms {
            let mut cache =
                mettail_runtime::exact_semantic_key::ContentKeyCache::with_max_entries(32);
            actual_keys.push((
                keys.content_key(&term, &mut cache)
                    .unwrap()
                    .unwrap()
                    .as_bytes()
                    .to_vec(),
                weight,
            ));
            actual.push(term.downcast_ref::<OwnedTerm>().unwrap().clone());
        }
    }
    let mut original = WpdaWalker::new_for_category(fixture::OwnedGuestPredicateWpdaEngine, 0, 0);
    original.run_to_end_of_input(10_000, source).unwrap();
    let resolved = original.resolve_at_end_of_input(source);
    let WpdaResolveResult::Accepted { roots, .. } = resolved else {
        panic!("original payload parse: {resolved:?}")
    };
    let mut expected_keys = Vec::new();
    for root in roots {
        let terms = original
            .realize_root_to_terms_with_weights(
                root,
                Some(16),
                RealizeRequestMode::BoundedEnumeration,
            )
            .unwrap();
        assert!(terms.len() < 16);
        for (term, weight) in terms {
            let mut cache =
                mettail_runtime::exact_semantic_key::ContentKeyCache::with_max_entries(32);
            expected_keys.push((
                fixture::OwnedGuestPredicateWpdaEngine
                    .semantic_content_key(&term, &mut cache)
                    .unwrap()
                    .unwrap()
                    .as_bytes()
                    .to_vec(),
                weight,
            ));
        }
    }
    actual_keys.sort();
    actual_keys.dedup();
    expected_keys.sort();
    expected_keys.dedup();
    assert!(!actual_keys.is_empty());
    assert_eq!(actual_keys, expected_keys);
    actual
}

fn predicates(seed: u32, text: &str) -> Vec<core::BehavioralPred> {
    use self::core::{BehavioralPred as P, PredArg as A, QuantifiedDomain as D, Quantifier as Q};
    let args = vec![
        A::Var(format!("v{seed}")),
        A::IntLit(i64::from(seed) - 500),
        A::StringLit(text.into()),
    ];
    let query = P::RelationQuery {
        relation_name: format!("rel{seed}"),
        args: args.clone(),
        negated: seed % 2 == 0,
    };
    let mut rows = vec![
        query.clone(),
        P::AcMatch {
            bag: args[0].clone(),
            elements: args.clone(),
            rest: Some(format!("rest{seed}")),
        },
        P::And(Box::new(query.clone()), Box::new(P::Top)),
        P::Or(Box::new(P::Top), Box::new(query.clone())),
        P::Not(Box::new(query.clone())),
        P::Implies(Box::new(query.clone()), Box::new(P::Top)),
        P::Top,
        P::RelationQuery {
            relation_name: format!("rel{seed}"),
            args: Vec::new(),
            negated: false,
        },
        P::AcMatch {
            bag: args[0].clone(),
            elements: Vec::new(),
            rest: None,
        },
        P::AcMatch {
            bag: args[0].clone(),
            elements: args.clone(),
            rest: Some(String::new()),
        },
    ];
    for domain in [
        None,
        Some(D::Named(format!("domain{seed}"))),
        Some(D::Bounded(seed as usize)),
        Some(D::Enumerated(args)),
        Some(D::Enumerated(Vec::new())),
        Some(D::Named(String::new())),
    ] {
        for quantifier in [Q::ForAll, Q::Exists] {
            rows.push(P::Quantified {
                quantifier,
                var: format!("v{seed}"),
                domain: domain.clone(),
                body: Box::new(query.clone()),
            });
        }
    }
    rows
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn generated_owned_guest_source_matches_original_capture(
        seed in 0u32..1000, text in "[a-z]{0,8}", holes in 0usize..4,
        typed in any::<bool>(), repeated in any::<bool>(), inner_matches in any::<bool>(),
    ) {
        let capture = capture(seed, &text, holes, typed, repeated);
        let input = format!("{}{}{}", capture.open_src, capture.body_src, capture.close_src);
        with_payload_source(&input, |grammar, source, descriptors| {
            let actions = OwnedActionProvider::new(source, descriptors, |_| Ok(())).unwrap();
            let keys = OwnedSemanticKeys::new(source, descriptors).unwrap();
            let node = original(&capture).unwrap();
            let owned = invoke(&actions, source, descriptors, "Guest", vec![ActionArg::GuestBody(Arc::new(capture.clone()))]).unwrap();
            assert_guest(&owned, &capture, &node);
            assert_keys(&keys, &owned, fixture::Expr::Guest(Arc::new(node.clone())));
            assert_selector_identity(&owned, &capture, &node);
            assert_malformed_key(&keys, &owned);
            let ordinary = retained_body_named(grammar, 0, "A");
            let ActionArg::Term { value, .. } = &ordinary else { panic!() };
            assert_keys(&keys, value.downcast_ref::<OwnedTerm>().unwrap(), fixture::Expr::A);
            let name = if inner_matches { capture.selector_name.clone() } else { format!("other{seed}") };
            let binder = core::native_variable::get_or_create_var(&name);
            let closed = invoke(&actions, source, descriptors, "Bind", vec![
                ActionArg::BinderScope(BinderHandle::single(name, 1)), term_arg(owned.clone()),
            ]).unwrap();
            let expected = Scope::new::<String>(Binder(binder), Arc::new(fixture::Expr::Guest(Arc::new(node.clone()))));
            let fixture::Expr::Guest(expected_node) = expected.unsafe_body().as_ref() else { panic!() };
            assert_guest(&closed, &capture, expected_node);
            assert_keys(&keys, &closed, fixture::Expr::Bind(expected.clone()));
            let outer = invoke(&actions, source, descriptors, "Bind", vec![
                ActionArg::BinderScope(BinderHandle::single(capture.selector_name.clone(), 0)), term_arg(closed),
            ]).unwrap();
            let expected_outer = Scope::new::<String>(Binder(core::native_variable::get_or_create_var(&capture.selector_name)), Arc::new(fixture::Expr::Bind(expected)));
            let fixture::Expr::Bind(expected_inner) = expected_outer.unsafe_body().as_ref() else { panic!() };
            let fixture::Expr::Guest(expected_node) = expected_inner.unsafe_body().as_ref() else { panic!() };
            assert_guest(&outer, &capture, expected_node);
            assert_keys(&keys, &outer, fixture::Expr::Bind(expected_outer));
            let mut changed = capture.clone(); changed.position += 1;
            let other = invoke(&actions, source, descriptors, "Guest", vec![ActionArg::GuestBody(Arc::new(changed))]).unwrap();
            assert_collections(&owned, &other);
            for parsed in walk(grammar, source, descriptors, &actions) {
                let mut parsed_capture = capture.clone(); parsed_capture.position = 0;
                assert_guest(&parsed, &parsed_capture, &original(&parsed_capture).unwrap());
            }
        });
    }

    #[test]
    fn generated_owned_predicate_source_preserves_original_payload(seed in 0u32..1000, text in "[a-z]{0,8}") {
        let input = format!("guard(rel{seed}(v{seed}))");
        with_payload_source(&input, |grammar, source, descriptors| {
            let actions = OwnedActionProvider::new(source, descriptors, |_| Ok(())).unwrap();
            let keys = OwnedSemanticKeys::new(source, descriptors).unwrap();
            let rows = predicates(seed, &text);
            let mut retained = Vec::new();
            for value in &rows {
                let term = invoke(&actions, source, descriptors, "Guarded", vec![ActionArg::Predicate(Arc::new(value.clone()))]).unwrap();
                assert_predicate(&term, value);
                assert_keys(&keys, &term, fixture::Expr::Guarded(value.clone()));
                let name = format!("v{seed}");
                let closed = invoke(&actions, source, descriptors, "Bind", vec![
                    ActionArg::BinderScope(BinderHandle::single(name.clone(), 0)), term_arg(term.clone()),
                ]).unwrap();
                let original = Scope::new::<String>(Binder(core::native_variable::get_or_create_var(&name)), Arc::new(fixture::Expr::Guarded(value.clone())));
                let fixture::Expr::Guarded(expected) = original.unsafe_body().as_ref() else { panic!() };
                assert_predicate(&closed, expected);
                assert_eq!(expected, value);
                assert_keys(&keys, &closed, fixture::Expr::Bind(original));
                retained.push(term);
            }
            assert_collections(&retained[0], &retained[1]);
            assert_malformed_key(&keys, &retained[0]);
            let expected = core::BehavioralPred::RelationQuery {
                relation_name: format!("rel{seed}"), args: vec![core::PredArg::Var(format!("v{seed}"))], negated: false,
            };
            for term in walk(grammar, source, descriptors, &actions) { assert_predicate(&term, &expected); }
        });
    }

    #[test]
    fn generated_owned_payload_dispatch_preserves_refusal_boundaries(
        seed in 0u32..1000, text in "[a-z]{1,8}", present in any::<bool>(), mutation in 0u8..6,
    ) {
        let capture = capture(seed, &text, 1, true, true);
        let input = if present { format!("maybe({}{}{},rel{seed}(v{seed}))", capture.open_src, capture.body_src, capture.close_src) } else { "maybe".into() };
        with_payload_source(&input, |grammar, source, descriptors| {
            let actions = OwnedActionProvider::new(source, descriptors, |_| Ok(())).unwrap();
            let mut aliased = grammar.clone();
            for token in &mut aliased.tokens {
                token.name = format!("display/{seed}/{}", token.id.0);
            }
            with_payload_grammar(&aliased, &input, |_, alias_source, alias_descriptors| {
                let alias_actions = OwnedActionProvider::new(alias_source, alias_descriptors, |_| Ok(())).unwrap();
                let retained = invoke(&alias_actions, alias_source, alias_descriptors, "Guest",
                    vec![ActionArg::GuestBody(Arc::new(capture.clone()))]).unwrap();
                assert_guest(&retained, &capture, &original(&capture).unwrap());
            });
            let mut wrong = grammar.clone();
            let guest = wrong.productions.iter_mut().find(|production| production.label == "Guest").unwrap();
            let core::SyntaxItem::CaptureToken { token, .. } = &mut guest.syntax[0] else {
                panic!("the original macro Guest row must retain its opener capture");
            };
            *token = grammar.tokens.iter().find(|other| other.id != *token).unwrap().id;
            with_payload_grammar(&wrong, &input, |_, wrong_source, wrong_descriptors| {
                assert!(matches!(OwnedActionProvider::new(wrong_source, wrong_descriptors, |_| Ok(())),
                    Err(mettail_prattail::wpda_owned::actions::OwnedActionBuildError::Source(message))
                    if message.contains("retained guest capture token contract")));
            });
            let predicate = core::BehavioralPred::RelationQuery {
                relation_name: format!("rel{seed}"), args: vec![core::PredArg::Var(format!("v{seed}"))], negated: false,
            };
            let valid = || vec![ActionArg::GuestBody(Arc::new(capture.clone())), ActionArg::Predicate(Arc::new(predicate.clone()))];
            let term = invoke(&actions, source, descriptors, "Maybe", vec![ActionArg::Optional(present.then(valid))]).unwrap();
            let source_value = term.source.as_ref().unwrap();
            assert!(matches!(source_value.argument(&[0]), Some(Some(core::RuntimeSourcePayload::Optional { present: value })) if *value == present));
            assert_eq!(source_value.argument(&[0, 0]).is_some_and(|value| value.is_some()), present);
            assert_eq!(source_value.argument(&[0, 1]).is_some_and(|value| value.is_some()), present);
            if present {
                assert_guest(&term, &capture, &original(&capture).unwrap());
                assert_predicate(&term, &predicate);
            }
            for args in [vec![], vec![ActionArg::Optional(Some(vec![]))], vec![ActionArg::Optional(Some(vec![ActionArg::GuestBody(Arc::new(capture.clone()))]))],
                vec![ActionArg::Optional(Some(vec![ActionArg::Predicate(Arc::new(predicate.clone())), ActionArg::GuestBody(Arc::new(capture.clone()))]))],
                vec![ActionArg::Optional(Some(vec![ActionArg::GuestBody(Arc::new(capture.clone())), ActionArg::Predicate(Arc::new(17u32))]))]] {
                assert!(invoke(&actions, source, descriptors, "Maybe", args).is_none());
            }
            assert!(invoke(&actions, source, descriptors, "Guarded", vec![ActionArg::Predicate(Arc::new(17u32))]).is_none());
            let mut invalid = capture.clone();
            match mutation {
                0 => invalid.selector_name.clear(),
                1 => invalid.category = "bad category".into(),
                2 => invalid.holes[0].id = 7,
                3 => invalid.body_src.push('!'),
                4 => invalid.holes[0].first_occurrence.end += 1,
                _ => invalid.holes[0].category = Some(String::new()),
            }
            assert!(original(&invalid).is_err());
            assert!(invoke(&actions, source, descriptors, "Guest", vec![ActionArg::GuestBody(Arc::new(invalid))]).is_none());
            let complete = invoke(&actions, source, descriptors, "Maybe", vec![ActionArg::Optional(Some(valid()))]).unwrap();
            let complete_source = complete.source.as_ref().unwrap();
            let mut total = 0usize;
            let mut full = |_: core::RuntimeSourceViewSite| { total += 1; Ok::<_, &'static str>(()) };
            let mut view = complete_source.try_view(core::RuntimeSourceProjection::Syntax, &mut full).unwrap();
            let mut expected_events = 0;
            while view.try_next(&mut full).unwrap().is_some() { expected_events += 1; }
            for limit in [0, total / 2, total - 1, total] {
                let mut calls = 0;
                let mut refused = false;
                let mut admit = |_: core::RuntimeSourceViewSite| {
                    calls += 1;
                    if calls > limit { refused = true; Err("source admission") } else { Ok(()) }
                };
                let mut events = 0;
                match complete_source.try_view(core::RuntimeSourceProjection::Syntax, &mut admit) {
                    Err(core::RuntimeSourceViewAdmissionError::Admission("source admission")) => {},
                    Err(error) => panic!("unexpected initialization refusal: {error:?}"),
                    Ok(mut view) => loop {
                        match view.try_next(&mut admit) {
                            Ok(Some(_)) => events += 1,
                            Ok(None) => break,
                            Err(core::RuntimeSourceViewAdmissionError::Admission("source admission")) => {
                                assert!(view.try_next(&mut |_| -> Result<(), &'static str> { panic!("read after refusal") }).unwrap().is_none());
                                break;
                            },
                            Err(error) => panic!("unexpected view refusal: {error:?}"),
                        }
                    },
                }
                assert_eq!(refused, limit < total);
                assert!(calls <= limit + 1);
                if limit == total { assert_eq!(events, expected_events); }
            }
            for parsed in walk(grammar, source, descriptors, &actions) {
                let events: Vec<_> = parsed.source.as_ref().unwrap().view(core::RuntimeSourceProjection::Syntax).map(Result::unwrap).collect();
                assert_eq!(events.iter().filter(|event| matches!(event, core::RuntimeSourceViewEvent::Value(core::RuntimeSourceViewValue::GuestBody { .. }))).count(), usize::from(present));
                assert_eq!(events.iter().filter(|event| matches!(event, core::RuntimeSourceViewEvent::Value(core::RuntimeSourceViewValue::Predicate(_)))).count(), usize::from(present));
                if present { assert_predicate(&parsed, &predicate); }
            }
        });
    }
}
