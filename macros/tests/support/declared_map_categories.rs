use std::convert::Infallible;

use mettail_grammar_core as core;
use mettail_prattail::automata::{
    lex_weight::LexicographicWeight, semiring::TropicalWeight, TokenKind,
};
use mettail_prattail::lexer_types::{LexAlternative, LexEntry, LexStream};
use mettail_prattail::runtime_backend::{
    compile_parser_image, RUNTIME_COMPILER_ABI, RUNTIME_UNICODE_ABI,
};
use mettail_prattail::wpda_owned::source::{OwnedTokenSource, SourceAdapterLimits};
use mettail_prattail::wpda_rule_analysis::authored_descriptors::{
    derive_authored_descriptors, DescriptorOptions,
};
use mettail_prattail::wpda_rule_analysis::authored_synthesis::derive_authored_rules;
use mettail_prattail::wpda_runtime::{MultiTokenSource, WpdaResolveResult, WpdaTokenSource};
use mettail_prattail::wpda_walker::{RealizeRequestMode, WpdaEngine, WpdaWalker};
use mettail_runtime::Language;
use proptest::prelude::*;

#[path = "fixture_host.rs"]
mod fixture_host;
use fixture_host::FixtureHost;

mod fixture {
    mettail_macros::language! {
        name: DeclaredMapCategories,
        options { emit_tests: false, emit_simulator: false, emit_blockly: false },
        types {
            noadmit Key;
            noadmit Value;
            noadmit Boxed;
            ![HashMap<Key, Value>] as Map {
                open_parts: ["{"], close_parts: ["}"], sep: ",", key_val_sep: ":",
            }
        },
        terms {
            K0 . |- "k0" : Key;
            K1 . |- "k1" : Key;
            V0 . |- "v0" : Value;
            V1 . |- "v1" : Value;
            Authored . entries:HashMap(Key, Value) |- "auth" "(" entries.*sep(",") ")" : Boxed;
            KeyNested . child:Map |- "key(" child ")" : Key;
            ValueNested . child:Map |- "value(" child ")" : Value;
            ValueEntries . entries:HashMap(Key, Value) |- "nested(" entries.*sep(",") ")" : Value;
            Optional . *opt(entries:HashMap(Key, Value)) |- "optional" *opt("(" entries.*sep(",") ")") : Boxed;
            Homogeneous . entries:HashMap(Key, Key) |- "same(" entries.*sep(",") ")" : Boxed;
        },
        equations {},
        rewrites {},
    }
}

fn realize<T: Clone + 'static>(source: &dyn WpdaTokenSource, category: u16) -> Vec<T> {
    let mut walker = WpdaWalker::<LexicographicWeight, _>::new_for_category(
        fixture::DeclaredMapCategoriesWpdaEngine,
        category,
        0,
    );
    walker.run_to_end_of_input(20000, source).unwrap();
    let result = walker.resolve_at_end_of_input(source);
    let WpdaResolveResult::Accepted { roots, .. } = result else {
        panic!("original Map parse: {result:?}")
    };
    let mut values = Vec::new();
    for root in roots {
        for (value, _) in walker
            .realize_root_to_terms_with_weights(
                root,
                Some(32),
                RealizeRequestMode::BoundedEnumeration,
            )
            .unwrap()
        {
            values.push(value.downcast_ref::<T>().unwrap().clone());
        }
    }
    values
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn generated_declared_map_original_parse(entries in proptest::collection::vec((any::<bool>(), any::<bool>()), 0..7), reverse in any::<bool>()) {
        let metadata = fixture::DeclaredMapCategoriesLanguage.metadata();
        let grammar: core::GrammarCoreV1 = postcard::from_bytes(metadata.generated_grammar_core_v1().unwrap()).unwrap();
        let occurrences: Vec<_> = grammar.wpda_original_occurrences.as_ref().unwrap().iter().map(|id| id.0 as usize).collect();
        let synthesis = derive_authored_rules(&grammar, &occurrences, |_| Ok::<_, Infallible>(())).unwrap();
        let descriptors = derive_authored_descriptors(&grammar, &occurrences, synthesis, DescriptorOptions {
            crosscat_lex_compat_gate: true, prefix_factoring: false, mixfix_factoring: false,
            accept_continue: false, recovery_base: 0xFE00, max_mixfix_slice: usize::MAX,
        }, |_, _, _, _| Ok::<_, Infallible>(()), |_, _| Ok::<_, Infallible>(false)).unwrap();
        let key = descriptors.label_index[&("Key".into(), "K0".into())].0;
        let value = descriptors.label_index[&("Value".into(), "V0".into())].0;
        let mut expected = mettail_runtime::HashMapLit::new();
        let mut parts = Vec::new();
        for &(k, v) in &entries {
            expected.insert(if k { fixture::Key::K1 } else { fixture::Key::K0 }, if v { fixture::Value::V1 } else { fixture::Value::V0 });
            parts.push(format!("{}:{}", if k { "k1" } else { "k0" }, if v { "v1" } else { "v0" }));
        }
        let image = compile_parser_image(&grammar).unwrap();
        let host = FixtureHost(grammar.fingerprint().unwrap());
        let parser = core::RuntimeParser::new(&grammar, &image, RUNTIME_COMPILER_ABI, RUNTIME_UNICODE_ABI, &host).unwrap();
        for (home, label) in [("Map", "MapLit"), ("Boxed", "Authored")] {
            let (owner, rule) = descriptors.label_index[&(home.into(), label.into())];
            let owned = descriptors.collections.iter().find(|row| row.key == (owner, rule, 0)).unwrap();
            let original = fixture::DeclaredMapCategoriesWpdaEngine.collection_spec(owner, rule, 0).unwrap();
            prop_assert_eq!(owned.spec.as_borrowed(), original);
            prop_assert_eq!(original.element_src_idx, Some(key));
            prop_assert_eq!(original.value_src_idx, Some(value));
            prop_assert_ne!(key, value);
            let input = if label == "MapLit" { format!("{{{}}}", parts.join(",")) } else { format!("auth({})", parts.join(",")) };
            let session = parser.lexical_session(&input).unwrap();
            let source = OwnedTokenSource::from_admitted_session(&session, SourceAdapterLimits { nodes: 4096, edges: 8192, text_bytes: 65536 }).unwrap();
            if label == "MapLit" {
                prop_assert_eq!(realize::<fixture::Map>(&source, owner), vec![fixture::Map::MapLit(expected.clone())]);
            } else {
                prop_assert_eq!(realize::<fixture::Boxed>(&source, owner), vec![fixture::Boxed::Authored(expected.clone())]);
            }
        }
        for secondary in [reverse, !reverse] {
            let valid = LexAlternative { kind: TokenKind::Fixed("v0".into()), text: "v0".into(), end_byte: 2, weight: TropicalWeight::new(0.0) };
            let unrelated = LexAlternative { kind: TokenKind::Fixed("k0".into()), text: "k0".into(), end_byte: 2, weight: TropicalWeight::new(0.0) };
            let alternatives = if secondary { vec![unrelated, valid] } else { vec![valid, unrelated] };
            let source = MultiTokenSource::new(LexStream { entries: vec![LexEntry { byte_start: 0, alternatives }] });
            prop_assert_eq!(realize::<fixture::Value>(&source, value), vec![fixture::Value::V0]);
        }
    }
}

use std::fmt::Debug;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

use mettail_runtime::exact_semantic_key::{ContentKey, ContentKeyCache, SemanticKeyBuilder};
use mettail_runtime::{
    Binder, BindingFailure, BindingOperation, CheckedIterativeBinding, CollectionSemanticHashItem,
    CollectionSemanticHashPda, CollectionSemanticHashRole, CollectionSemanticHashStep, FreeVar,
    HashMapLit, NativeComparisonFailure, OrdVar, Var,
};
use moniker::BoundTerm;

type Pairs = HashMapLit<fixture::Key, fixture::Value>;

fn nested_pair(key: bool, value: bool, depth: usize) -> (fixture::Key, fixture::Value) {
    let mut pair = (
        if key {
            fixture::Key::K1
        } else {
            fixture::Key::K0
        },
        if value {
            fixture::Value::V1
        } else {
            fixture::Value::V0
        },
    );
    for _ in 0..depth {
        let inner: Pairs = [pair].into_iter().collect();
        pair = (
            fixture::Key::KeyNested(Arc::new(fixture::Map::MapLit(inner.clone()))),
            fixture::Value::ValueEntries(inner),
        );
    }
    pair
}

fn pairs(entries: &[(bool, bool)], depth: usize) -> Pairs {
    entries
        .iter()
        .map(|&(key, value)| nested_pair(key, value, depth))
        .collect()
}

fn raw_key<T: Hash>(value: &T) -> ContentKey {
    let mut state = SemanticKeyBuilder::default();
    value.hash(&mut state);
    state.into_key().unwrap()
}

fn tagged_raw_key<T: Hash>(tag: usize, value: &T) -> ContentKey {
    let mut state = SemanticKeyBuilder::default();
    tag.hash(&mut state);
    value.hash(&mut state);
    state.into_key().unwrap()
}

fn pair_key<K, V>(
    source: &HashMapLit<K, V>,
    tag: u8,
    primary: fn(&K, &mut SemanticKeyBuilder),
    secondary: fn(&V, &mut SemanticKeyBuilder),
) -> ContentKey {
    let rows: Vec<_> = source.iter().collect();
    let mut machine = CollectionSemanticHashPda::map(
        rows.iter()
            .map(|&(key, value)| CollectionSemanticHashItem::pair(key, value))
            .collect(),
    );
    let mut output = SemanticKeyBuilder::default();
    output.write_u8(tag);
    let mut next = 0;
    loop {
        match machine.resume() {
            CollectionSemanticHashStep::Hash { role, value, state } => {
                let (key, payload) = rows[next / 2];
                match role {
                    CollectionSemanticHashRole::Primary => {
                        assert_eq!(next % 2, 0);
                        assert_eq!(value, key as *const K as *const ());
                        primary(key, unsafe { &mut *state });
                    },
                    CollectionSemanticHashRole::Secondary => {
                        assert_eq!(next % 2, 1);
                        assert_eq!(value, payload as *const V as *const ());
                        secondary(payload, unsafe { &mut *state });
                    },
                }
                next += 1;
            },
            CollectionSemanticHashStep::WriteU8(value) => output.write_u8(value),
            CollectionSemanticHashStep::WriteUsize(value) => output.write_usize(value),
            CollectionSemanticHashStep::WriteKey(key) => output.push_framed_key(key),
            CollectionSemanticHashStep::Error(error) => panic!("original pair worker: {error:?}"),
            CollectionSemanticHashStep::Done => {
                assert_eq!(next, rows.len() * 2);
                return output.into_key().unwrap();
            },
        }
    }
}

fn semantic_key(write: impl FnOnce(&mut SemanticKeyBuilder)) -> ContentKey {
    let mut state = SemanticKeyBuilder::default();
    write(&mut state);
    state.into_key().unwrap()
}

fn binding_refusal(error: BindingFailure<usize>) -> usize {
    match error {
        BindingFailure::Reservation(stop) => stop,
        other => panic!("unexpected binding refusal: {other:?}"),
    }
}

fn comparison_refusal(error: NativeComparisonFailure<usize>) -> usize {
    match error {
        NativeComparisonFailure::Admission(error) => binding_refusal(error),
        other => panic!("unexpected comparison refusal: {other:?}"),
    }
}

fn checked_outcomes<T: Eq + Debug>(
    expected: T,
    mut run: impl FnMut(&mut dyn FnMut(usize, usize) -> Result<(), usize>) -> Result<T, usize>,
) {
    let mut trace = Vec::new();
    let actual = run(&mut |work, units| {
        trace.push((work, units));
        Ok(())
    })
    .unwrap();
    assert_eq!(actual, expected);
    assert!(!trace.is_empty());
    for stop in 1..=trace.len() {
        let mut observed = Vec::new();
        let result = run(&mut |work, units| {
            observed.push((work, units));
            if observed.len() == stop {
                Err(stop)
            } else {
                Ok(())
            }
        });
        assert_eq!(result, Err(stop));
        assert_eq!(observed, trace[..stop]);
    }
}

fn checked_term<T>(source: &T, operation: BindingOperation<'_>, expected_copy: T)
where
    T: Clone + Eq + Debug + CheckedIterativeBinding,
{
    checked_outcomes(expected_copy, |reserve| {
        source
            .try_copy_iterative(operation, &mut |w, u| reserve(w, u))
            .map_err(binding_refusal)
    });
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn generated_declared_map_term_operations_use_exact_factors(
        entries in proptest::collection::vec((any::<bool>(), any::<bool>()), 0..5),
        depth in 0usize..3,
        present in any::<bool>(),
    ) {
        let source = pairs(&entries, depth);
        let native = fixture::Map::MapLit(source.clone());
        let authored = fixture::Boxed::Authored(source.clone());
        let normalized: Pairs = source.iter().map(|(key, value)| (key.normalize(), value.normalize())).collect();
        prop_assert_eq!(native.clone(), fixture::Map::MapLit(source.clone()));
        prop_assert_eq!(authored.clone(), fixture::Boxed::Authored(source.clone()));
        prop_assert_eq!(native.normalize(), fixture::Map::MapLit(normalized.clone()));
        prop_assert_eq!(authored.normalize(), fixture::Boxed::Authored(normalized));
        let expected_depth = 1 + source.iter().map(|(key, value)| key.term_depth().max(value.term_depth())).max().unwrap_or(0);
        prop_assert_eq!(native.term_depth(), expected_depth);
        prop_assert_eq!(authored.term_depth(), expected_depth);
        let ground = source.iter().all(|(key, value)| key.is_ground() && value.is_ground());
        prop_assert_eq!(native.is_ground(), ground);
        prop_assert_eq!(authored.is_ground(), ground);
        prop_assert_eq!(format!("{native:?}"), format!("MapLit({source:?})"));
        prop_assert_eq!(format!("{authored:?}"), format!("Authored({source:?})"));
        prop_assert_eq!(native.shift_bound_scopes(1), Some(native.clone()));
        prop_assert_eq!(authored.shift_bound_scopes(1), Some(authored.clone()));
        let optional = fixture::Boxed::Optional(present.then(|| source.clone()));
        prop_assert_eq!(optional.clone(), fixture::Boxed::Optional(present.then(|| source.clone())));
        prop_assert_eq!(optional.normalize(), fixture::Boxed::Optional(present.then(|| source.clone())));
        let homogeneous: HashMapLit<_, _> = source.iter().map(|(key, _)| (key.clone(), key.clone())).collect();
        let same = fixture::Boxed::Homogeneous(homogeneous.clone());
        prop_assert_eq!(same.normalize(), fixture::Boxed::Homogeneous(homogeneous));
        prop_assert_eq!(same.shift_bound_scopes(1), Some(same.clone()));
        let key_var = FreeVar::fresh_named("map-key");
        let value_var = FreeVar::fresh_named("map-value");
        let key_child = Arc::new(fixture::Map::MVar(OrdVar(Var::Free(key_var.clone()))));
        let value_child = Arc::new(fixture::Map::MVar(OrdVar(Var::Free(value_var.clone()))));
        let variable_pairs: Pairs = [(
            fixture::Key::KeyNested(key_child.clone()),
            fixture::Value::ValueNested(value_child.clone()),
        )].into_iter().collect();
        let native_vars = fixture::Map::MapLit(variable_pairs.clone());
        let authored_vars = fixture::Boxed::Authored(variable_pairs.clone());
        prop_assert!(!native_vars.is_ground());
        prop_assert!(!authored_vars.is_ground());
        for name in ["map-key", "map-value"] {
            prop_assert_eq!(native_vars.infer_var_category(name), None);
            prop_assert_eq!(authored_vars.infer_var_category(name), Some(fixture::VarCategory::Map));
            prop_assert_eq!(authored_vars.infer_var_type(name), Some(fixture::InferredType::Base(fixture::VarCategory::Map)));
        }
        let replacement = fixture::Map::MapLit(source);
        for variable in [&key_var, &value_var] {
            let expected: Pairs = variable_pairs.iter().map(|(key, value)| (
                key.substitute_map(variable, &replacement),
                value.substitute_map(variable, &replacement),
            )).collect();
            prop_assert_eq!(native_vars.substitute(variable, &replacement), fixture::Map::MapLit(expected.clone()));
            prop_assert_eq!(authored_vars.substitute_map(variable, &replacement), fixture::Boxed::Authored(expected));
        }
        let before = (Arc::strong_count(&key_child), Arc::strong_count(&value_child));
        drop(native_vars.clone());
        drop(authored_vars.clone());
        prop_assert_eq!((Arc::strong_count(&key_child), Arc::strong_count(&value_child)), before);
    }

    #[test]
    fn generated_declared_map_keys_preserve_pair_roles(
        entries in proptest::collection::vec((any::<bool>(), any::<bool>()), 0..5),
        depth in 0usize..3,
    ) {
        let source = pairs(&entries, depth);
        let reordered: Pairs = source.iter().rev().map(|(key, value)| (key.clone(), value.clone())).collect();
        let native = fixture::Map::MapLit(source.clone());
        let authored = fixture::Boxed::Authored(source.clone());
        let reverse_native = fixture::Map::MapLit(reordered.clone());
        let reverse_authored = fixture::Boxed::Authored(reordered.clone());
        prop_assert_eq!(native.cmp(&reverse_native), source.cmp(&reordered));
        prop_assert_eq!(authored.cmp(&reverse_authored), source.cmp(&reordered));
        prop_assert_eq!(native == reverse_native, source == reordered);
        prop_assert_eq!(authored == reverse_authored, source == reordered);
        prop_assert_eq!(raw_key(&native), tagged_raw_key(1, &source));
        prop_assert_eq!(raw_key(&authored), tagged_raw_key(0, &source));
        prop_assert_eq!(raw_key(&native), raw_key(&reverse_native));
        let native_key = pair_key(&source, 1, fixture::Key::semantic_hash, fixture::Value::semantic_hash);
        let authored_key = pair_key(&source, 0, fixture::Key::semantic_hash, fixture::Value::semantic_hash);
        prop_assert_eq!(semantic_key(|state| native.semantic_hash(state)), native_key.clone());
        prop_assert_eq!(semantic_key(|state| authored.semantic_hash(state)), authored_key.clone());
        prop_assert_eq!(semantic_key(|state| reverse_native.semantic_hash(state)), native_key.clone());
        prop_assert_eq!(semantic_key(|state| reverse_authored.semantic_hash(state)), authored_key.clone());
        for capacity in [0, 1, 64] {
            let mut cache = ContentKeyCache::with_max_entries(capacity);
            let actual_native = fixture::Map::semantic_content_key(Arc::new(native.clone()), &mut cache).unwrap();
            let actual_authored = fixture::Boxed::semantic_content_key(Arc::new(authored.clone()), &mut cache).unwrap();
            prop_assert_eq!(actual_native.as_bytes(), native_key.as_bytes());
            prop_assert_eq!(actual_authored.as_bytes(), authored_key.as_bytes());
        }
        let mut left = source.clone();
        let mut right = source.clone();
        left.insert(fixture::Key::K0, fixture::Value::V0);
        right.insert(fixture::Key::K0, fixture::Value::V1);
        let left_native = fixture::Map::MapLit(left.clone());
        let right_native = fixture::Map::MapLit(right.clone());
        prop_assert_ne!(&left_native, &right_native);
        prop_assert_eq!(left_native.cmp(&right_native), left.cmp(&right));
        prop_assert_ne!(
            semantic_key(|state| left_native.semantic_hash(state)),
            semantic_key(|state| right_native.semantic_hash(state)),
        );
        let homogeneous: HashMapLit<_, _> = source.iter().map(|(key, _)| (key.clone(), key.clone())).collect();
        let same = fixture::Boxed::Homogeneous(homogeneous.clone());
        prop_assert_eq!(raw_key(&same), tagged_raw_key(2, &homogeneous));
        prop_assert_eq!(
            semantic_key(|state| same.semantic_hash(state)),
            pair_key(&homogeneous, 2, fixture::Key::semantic_hash, fixture::Key::semantic_hash),
        );
    }

    #[test]
    fn generated_declared_map_checked_operations_preserve_refusal(
        entries in proptest::collection::vec((any::<bool>(), any::<bool>()), 0..4),
        depth in 0usize..2,
        present in any::<bool>(),
    ) {
        prop_assert!(mettail_runtime::CHECKED_NATIVE_COMPARISON_PROFILE_AVAILABLE);
        prop_assert!(mettail_runtime::CHECKED_FX_PROFILE_AVAILABLE);
        let source = pairs(&entries, depth);
        let expected: Vec<_> = source.iter().map(|(key, value)| (key as *const _, value as *const _)).collect();
        let mut original_visits = Vec::new();
        let mut trace = Vec::new();
        source.try_for_each_entry(&mut |work, units| {
            trace.push((work, units)); Ok::<_, usize>(())
        }, |key, value, reserve| {
            reserve(1, 0).map_err(|error| NativeComparisonFailure::Admission(BindingFailure::Reservation(error)))?;
            original_visits.push((key as *const _, value as *const _));
            Ok(())
        }).unwrap();
        prop_assert_eq!(&original_visits, &expected);
        for stop in 1..=trace.len() {
            let mut observed = Vec::new();
            let mut visited = Vec::new();
            let result = source.try_for_each_entry(&mut |work, units| {
                observed.push((work, units));
                if observed.len() == stop { Err(stop) } else { Ok(()) }
            }, |key, value, reserve| {
                reserve(1, 0).map_err(|error| NativeComparisonFailure::Admission(BindingFailure::Reservation(error)))?;
                visited.push((key as *const _, value as *const _));
                Ok(())
            });
            prop_assert_eq!(result.map_err(comparison_refusal), Err(stop));
            prop_assert_eq!(&observed, &trace[..stop]);
            prop_assert_eq!(&visited, &expected[..visited.len()]);
        }
        let native = fixture::Map::MapLit(source.clone());
        let authored = fixture::Boxed::Authored(source.clone());
        checked_term(&native, BindingOperation::Clone, native.clone());
        checked_term(&authored, BindingOperation::Clone, authored.clone());
        let variable = FreeVar::fresh_named("checked-map");
        let roster = vec![Binder(variable.clone())];
        let variable_pairs: Pairs = [(
            fixture::Key::KeyNested(Arc::new(fixture::Map::MVar(OrdVar(Var::Free(variable.clone()))))),
            fixture::Value::ValueNested(Arc::new(fixture::Map::MVar(OrdVar(Var::Free(variable))))),
        )].into_iter().collect();
        let variables = fixture::Boxed::Authored(variable_pairs.clone());
        let state = moniker::ScopeState::new();
        let closed_pairs: Pairs = variable_pairs.iter().map(|(key, value)| {
            let (mut key, mut value) = (key.clone(), value.clone());
            key.close_term(state, &roster);
            value.close_term(state, &roster);
            (key, value)
        }).collect();
        let closed = fixture::Boxed::Authored(closed_pairs);
        checked_term(&variables, BindingOperation::Close { state, binders: &roster }, closed.clone());
        checked_term(&closed, BindingOperation::Open { state, binders: &roster }, variables.clone());
        let homogeneous: HashMapLit<_, _> = source.iter().map(|(key, _)| (key.clone(), key.clone())).collect();
        let same = fixture::Boxed::Homogeneous(homogeneous);
        checked_term(&same, BindingOperation::Clone, same.clone());
        let optional = fixture::Boxed::Optional(present.then_some(source));
        let refused = optional.try_copy_iterative(BindingOperation::Clone, &mut |_, _| Ok::<_, usize>(()));
        prop_assert!(matches!(refused, Err(BindingFailure::UnsupportedConstructor { .. })), "Optional collections keep their existing checked refusal");
    }
}
