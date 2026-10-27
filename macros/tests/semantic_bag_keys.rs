#![allow(dead_code)]

mod fixture {
    mettail_macros::language! {
        name: BagSemanticObservations,
        options {
            emit_tests: false,
            emit_simulator: false,
            emit_blockly: false,
            parse_only: true,
        },
        types { noadmit Root noadmit Leaf },
        terms {
            RootComma . xs:HashBag(Root) |- "(" xs.*sep(",") ")" : Root;
            FromLeaf . leaf:Leaf |- leaf : Root;
            OtherLeaf . leaf:Leaf |- leaf : Root;
            Atom . |- "leaf" : Leaf;
        },
    }
}

type FixtureTerm = std::sync::Arc<dyn std::any::Any + Send + Sync>;

proptest::proptest! {
    #[test]
    fn transparent_projection_bags_preserve_exact_observations(
        wrappers in proptest::collection::vec(proptest::bool::ANY, 0..32),
    ) {
        use mettail_prattail::wpda_walker::WpdaEngine;
        use mettail_runtime::exact_semantic_key::{ContentKeyCache, SemanticKeyBuilder};
        use fixture::{Leaf, Root, BagSemanticObservationsWpdaEngine};
        use std::sync::Arc;

        let mixed = Root::RootComma(wrappers.iter().map(|other| {
            if *other { Root::OtherLeaf(Arc::new(Leaf::Atom)) }
            else { Root::FromLeaf(Arc::new(Leaf::Atom)) }
        }).collect());
        let homogeneous = Root::RootComma(wrappers.iter().map(|_| {
            Root::FromLeaf(Arc::new(Leaf::Atom))
        }).collect());
        let flat = |term: &Root| {
            let mut builder = SemanticKeyBuilder::default();
            term.semantic_hash(&mut builder);
            builder.into_key().expect("flat fixture observation")
        };
        let expected = flat(&homogeneous);
        proptest::prop_assert_eq!(flat(&mixed), expected.clone());
        let mixed = Arc::new(mixed);
        let homogeneous = Arc::new(homogeneous);
        let homogeneous_value: FixtureTerm = homogeneous.clone();
        let expected_tagged = BagSemanticObservationsWpdaEngine
            .semantic_fingerprint(&homogeneous_value)
            .expect("tagged homogeneous observation");
        for owner in [mixed, homogeneous] {
            let value: FixtureTerm = owner.clone();
            proptest::prop_assert_eq!(
                BagSemanticObservationsWpdaEngine.semantic_fingerprint(&value)
                    .expect("tagged fixture observation"),
                expected_tagged.clone(),
            );
            for capacity in [0, 1, 64] {
                let mut cache = ContentKeyCache::with_max_entries(capacity);
                let local = Root::semantic_content_key(owner.clone(), &mut cache)
                    .expect("category-local compositional observation");
                proptest::prop_assert_eq!(local, expected.clone());
                let tagged = BagSemanticObservationsWpdaEngine
                    .semantic_content_key(&value, &mut cache)
                    .expect("tagged compositional observation")
                    .expect("fixture category has a semantic key");
                proptest::prop_assert_eq!(tagged.as_bytes(), expected_tagged.as_slice());
            }
        }
    }
}
