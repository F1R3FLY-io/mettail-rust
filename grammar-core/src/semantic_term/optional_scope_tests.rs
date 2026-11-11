use super::*;
use proptest::prelude::*;

fn fixture() -> (GrammarCoreV1, SemanticSignatureV1) {
    let (grammar, mut signature) = tests::fixture();
    signature.operators[3].fields = vec![SemanticFieldSchemaV1::OptionalScope {
        domain: CategoryId(0),
        body: CategoryId(0),
        minimum_arity: 0,
        maximum_arity: None,
    }];
    (grammar, signature)
}

fn scope_node(scope: Option<(CategoryId, u32, u32)>) -> SemanticNodeV1 {
    SemanticNodeV1 {
        operator: SemanticOperatorId(3),
        payload: None,
        fields: vec![SemanticFieldV1::OptionalScope(scope)],
    }
}

fn variable(depth: u32, slot: u32) -> SemanticNodeV1 {
    SemanticNodeV1 {
        operator: SemanticOperatorId(2),
        payload: None,
        fields: vec![SemanticFieldV1::Variable(SemanticVariableV1::Bound {
            scope_depth: depth,
            slot,
        })],
    }
}

fn verify(
    image: &SemanticTermImageV1,
    signature: &SemanticSignatureV1,
    grammar: &GrammarCoreV1,
    limits: SemanticTermAdmissionLimits,
) -> Result<(), SemanticTermImageError> {
    image.verify(signature, grammar, &RuntimeCapabilityBindings::default(), limits)
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn optional_scope_codec_preserves_exact_payload_presence_and_length(
        present in any::<bool>(), domain in any::<u32>(), arity in any::<u32>(), body in 0u32..u32::MAX,
    ) {
        let field = SemanticFieldV1::OptionalScope(present.then_some((CategoryId(domain), arity, body)));
        let mut bytes = Vec::new();
        encode_field(&field, &mut bytes).unwrap();
        prop_assert_eq!(bytes.len(), if present { 14 } else { 2 });
        prop_assert_eq!(encoded_field_len(&field).unwrap(), bytes.len());
        prop_assert_eq!(&bytes[..2], &[14, u8::from(present)]);
        if present {
            let mut expected = vec![14, 1];
            for value in [domain, arity, body] { expected.extend_from_slice(&value.to_le_bytes()); }
            prop_assert_eq!(&bytes, &expected);
        }
        let limits = SemanticTermAdmissionLimits { max_scope_arity: u32::MAX, ..Default::default() };
        let mut counts = AdmissionCounts::default();
        let mut reader = ImageReader::new(&bytes);
        prop_assert_eq!(decode_field(&mut reader, body + 1, 0, &mut counts, limits).unwrap(), field);
        prop_assert!(reader.is_empty());
        for end in 0..bytes.len() {
            prop_assert!(decode_field(&mut ImageReader::new(&bytes[..end]), body + 1, 0,
                &mut AdmissionCounts::default(), limits).is_err());
        }
    }

    #[test]
    fn optional_scope_images_round_trip_and_canonicalize(present in any::<bool>(), arity in 0u32..10) {
        let (grammar, signature) = fixture();
        let nodes = if present { vec![tests::leaf(42), scope_node(Some((CategoryId(0), arity, 0)))] }
            else { vec![scope_node(None)] };
        let root = nodes.len() as u32 - 1;
        let image = tests::image(&signature, nodes, vec![root]);
        let limits = SemanticTermAdmissionLimits::default();
        let bindings = RuntimeCapabilityBindings::default();
        let bytes = image.encode(&signature, &grammar, &bindings, limits).unwrap();
        prop_assert_eq!(SemanticTermImageV1::decode(&bytes, &signature, &grammar, &bindings, limits).unwrap(), image.clone());
        let mut trailing = bytes.clone(); trailing.push(0);
        prop_assert!(SemanticTermImageV1::decode(&trailing, &signature, &grammar, &bindings, limits).is_err());
        let canonical = image.canonicalize(&signature, &grammar, &bindings, limits).unwrap();
        prop_assert_eq!(canonical.canonicalize(&signature, &grammar, &bindings, limits).unwrap(), canonical);
    }

    #[test]
    fn optional_scope_frames_retain_zero_arity_and_exact_outer_depth(arity in 1u32..8, slot in 0u32..8) {
        let (grammar, signature) = fixture();
        let image = tests::image(&signature, vec![variable(1, slot),
            scope_node(Some((CategoryId(0), 0, 0))), scope_node(Some((CategoryId(0), arity, 1)))], vec![2]);
        let limits = SemanticTermAdmissionLimits::default();
        prop_assert_eq!(verify(&image, &signature, &grammar, limits).is_ok(), slot < arity);
        let mut missing = image.clone(); missing.nodes[0] = variable(0, slot);
        prop_assert!(verify(&missing, &signature, &grammar, limits).is_err());
        let mut shallow = limits; shallow.max_scope_depth = 1;
        prop_assert!(verify(&image, &signature, &grammar, shallow).is_err());
    }
}

#[test]
fn optional_scope_rejects_invalid_presence_schema_reference_and_limits() {
    for flag in 2..=255 {
        assert!(decode_field(
            &mut ImageReader::new(&[14, flag]),
            0,
            0,
            &mut AdmissionCounts::default(),
            SemanticTermAdmissionLimits::default()
        )
        .is_err());
    }
    let (grammar, signature) = fixture();
    let limits = SemanticTermAdmissionLimits::default();
    let image = tests::image(
        &signature,
        vec![tests::leaf(1), scope_node(Some((CategoryId(0), 2, 0)))],
        vec![1],
    );
    assert!(verify(&image, &signature, &grammar, limits).is_ok());
    let mut two_sort_grammar = grammar.clone();
    let mut other = two_sort_grammar.categories[0].clone();
    other.id = CategoryId(1);
    other.name = "Other".into();
    other.primary = false;
    two_sort_grammar.categories.push(other);
    let mut two_sort_signature = signature.clone();
    two_sort_signature.category_count = 2;
    two_sort_signature.grammar_fingerprint = two_sort_grammar.fingerprint().unwrap();
    two_sort_signature.operators[3].fields = vec![SemanticFieldSchemaV1::OptionalScope {
        domain: CategoryId(0),
        body: CategoryId(1),
        minimum_arity: 0,
        maximum_arity: None,
    }];
    two_sort_signature
        .validate(&two_sort_grammar, &RuntimeCapabilityBindings::default())
        .unwrap();
    let wrong_body = tests::image(&two_sort_signature, image.nodes.clone(), vec![1]);
    assert!(matches!(
        verify(&wrong_body, &two_sort_signature, &two_sort_grammar, limits),
        Err(SemanticTermImageError::Category {
            expected: CategoryId(1),
            actual: CategoryId(0),
            ..
        })
    ));
    for scope in [(CategoryId(1), 2, 0), (CategoryId(0), 2, 1), (CategoryId(0), 2, 2)] {
        let bad = tests::image(&signature, vec![tests::leaf(1), scope_node(Some(scope))], vec![1]);
        assert!(verify(&bad, &signature, &grammar, limits).is_err());
    }
    for restricted in [
        SemanticTermAdmissionLimits { max_scope_arity: 1, ..limits },
        SemanticTermAdmissionLimits { max_scope_depth: 0, ..limits },
        SemanticTermAdmissionLimits { max_scope_states: 1, ..limits },
        SemanticTermAdmissionLimits { max_references: 0, ..limits },
    ] {
        assert!(verify(&image, &signature, &grammar, restricted).is_err());
    }
    for schema in [
        SemanticFieldSchemaV1::OptionalScope {
            domain: CategoryId(0),
            body: CategoryId(0),
            minimum_arity: 3,
            maximum_arity: None,
        },
        SemanticFieldSchemaV1::OptionalScope {
            domain: CategoryId(0),
            body: CategoryId(0),
            minimum_arity: 0,
            maximum_arity: Some(1),
        },
        SemanticFieldSchemaV1::Optional { category: CategoryId(0) },
    ] {
        let mut signature = signature.clone();
        signature.operators[3].fields = vec![schema];
        let mut image = image.clone();
        image.signature_fingerprint = signature.fingerprint().unwrap();
        assert!(verify(&image, &signature, &grammar, limits).is_err());
    }
    for schema in [
        SemanticFieldSchemaV1::OptionalScope {
            domain: CategoryId(1),
            body: CategoryId(0),
            minimum_arity: 0,
            maximum_arity: None,
        },
        SemanticFieldSchemaV1::OptionalScope {
            domain: CategoryId(0),
            body: CategoryId(1),
            minimum_arity: 0,
            maximum_arity: None,
        },
        SemanticFieldSchemaV1::OptionalScope {
            domain: CategoryId(0),
            body: CategoryId(0),
            minimum_arity: 2,
            maximum_arity: Some(1),
        },
    ] {
        let mut signature = signature.clone();
        signature.operators[3].fields = vec![schema];
        let absent = tests::image(&signature, vec![scope_node(None)], vec![0]);
        assert!(verify(&absent, &signature, &grammar, limits).is_err());
    }
}

#[test]
fn optional_scope_remaps_only_the_body_and_keeps_legacy_bytes() {
    let field = SemanticFieldV1::OptionalScope(Some((CategoryId(8), 0, 1)));
    let node = SemanticNodeV1 {
        operator: SemanticOperatorId(0),
        payload: None,
        fields: vec![field],
    };
    let image = SemanticTermImageV1 {
        abi: SEMANTIC_TERM_IMAGE_ABI_V1,
        signature_fingerprint: [0; 32],
        nodes: vec![tests::leaf(2), tests::leaf(1), node],
        roots: vec![2],
    };
    let canonical =
        canonical::canonicalize_well_formed(&image, SemanticTermAdmissionLimits::default())
            .unwrap();
    let SemanticFieldV1::OptionalScope(Some((domain, arity, body))) =
        canonical.nodes.last().unwrap().fields[0]
    else {
        panic!("scope")
    };
    assert_eq!((domain, arity), (CategoryId(8), 0));
    assert_eq!(canonical.nodes[body as usize], tests::leaf(1));
    let mut bytes = Vec::new();
    encode_field(&SemanticFieldV1::Scope { domain: CategoryId(1), arity: 2, body: 3 }, &mut bytes)
        .unwrap();
    assert_eq!(bytes, vec![4, 1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0]);
    assert_eq!(
        postcard::to_allocvec(&SemanticFieldSchemaV1::Scope {
            domain: CategoryId(1),
            body: CategoryId(2),
            minimum_arity: 0,
            maximum_arity: None
        })
        .unwrap(),
        vec![6, 1, 2, 0, 0]
    );
    assert_eq!(postcard::to_allocvec(&SemanticFieldSchemaV1::Bytes).unwrap(), vec![13]);
}
