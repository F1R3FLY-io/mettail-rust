use super::*;
use crate::{SemanticAtomV1, SemanticNodeV1, SEMANTIC_TERM_IMAGE_ABI_V1};
use proptest::prelude::*;

fn template(stable_discriminant: u32) -> MachineOperatorTemplateV1 {
    MachineOperatorTemplateV1 {
        stable_discriminant,
        label: format!("scope-{stable_discriminant}"),
        fixed_payload_segments: vec![],
    }
}

fn fixture() -> (GrammarCoreV1, SemanticSignatureV1, SemanticMachineImageV1) {
    let (mut grammar, mut signature, mut machine) = tests::fixture();
    grammar.categories[0].admits_variables = true;
    signature.grammar_fingerprint = grammar.fingerprint().unwrap();
    signature.operators[1].fields = vec![SemanticFieldSchemaV1::OptionalScope {
        domain: CategoryId(0),
        body: CategoryId(0),
        minimum_arity: 0,
        maximum_arity: None,
    }];
    machine.signature_fingerprint = signature.fingerprint().unwrap();
    machine.operators[1].fields = vec![MachineFieldProjectionV1::OptionalScope {
        none: template(200),
        arity: template(201),
    }];
    (grammar, signature, machine)
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn optional_scope_projection_keeps_absence_or_arity_then_body(present in any::<bool>(), arity in 0u32..16) {
        let (grammar, signature, machine) = fixture();
        let bindings = RuntimeCapabilityBindings::default();
        let limits = SemanticMachineAdmissionLimits::default();
        let bytes = machine.encode(&signature, &grammar, &bindings, limits).unwrap();
        prop_assert_eq!(SemanticMachineImageV1::decode(&bytes, &signature, &grammar, &bindings, limits).unwrap(), machine.clone());
        let mut nodes = Vec::new();
        if present {
            nodes.push(SemanticNodeV1 { operator: SemanticOperatorId(0),
                payload: Some(SemanticAtomV1 { schema: 0, bytes: 7i32.to_le_bytes().to_vec() }),
                fields: vec![SemanticFieldV1::Unit] });
        }
        nodes.push(SemanticNodeV1 { operator: SemanticOperatorId(1), payload: None,
            fields: vec![SemanticFieldV1::OptionalScope(present.then_some((CategoryId(0), arity, 0)))] });
        let term = SemanticTermImageV1 { abi: SEMANTIC_TERM_IMAGE_ABI_V1,
            signature_fingerprint: signature.fingerprint().unwrap(), roots: vec![nodes.len() as u32 - 1], nodes };
        let projected = machine.project(&term, SemanticMachineProjectionContext::new(&signature, &grammar, &bindings, SemanticTermAdmissionLimits::default(), limits)).unwrap();
        let parent = &projected.nodes[projected.roots[0] as usize];
        prop_assert_eq!(parent.children.len(), if present { 2 } else { 1 });
        let first = &projected.nodes[parent.children[0] as usize];
        prop_assert_eq!(first.operator.stable_discriminant, if present { 201 } else { 200 });
        if present {
            prop_assert_eq!(&first.operator.payload_segments, &vec![arity.to_le_bytes().to_vec()]);
            prop_assert_eq!(projected.nodes[parent.children[1] as usize].operator.stable_discriminant, 7);
        } else { prop_assert!(first.operator.payload_segments.is_empty()); }
    }
}

#[test]
fn optional_scope_projection_tags_lengths_and_refusals_match_the_contract() {
    let projection = MachineFieldProjectionV1::OptionalScope {
        none: template(200),
        arity: template(201),
    };
    let mut bytes = Vec::new();
    encode_field_projection(&projection, &mut bytes).unwrap();
    assert_eq!(bytes[0], 17);
    assert_eq!(bytes.len(), encoded_field_projection_len(&projection).unwrap());
    for end in 0..bytes.len() {
        assert!(decode_field_projection(
            &mut ImageReader::new(&bytes[..end]),
            SEMANTIC_MACHINE_IMAGE_ABI_V1,
            &mut ValidationCounts::default(),
            SemanticMachineAdmissionLimits::default()
        )
        .is_err());
    }
    let mut old = Vec::new();
    encode_field_projection(&MachineFieldProjectionV1::Scope { arity: template(201) }, &mut old)
        .unwrap();
    let mut expected = vec![5];
    encode_template(&template(201), &mut expected).unwrap();
    assert_eq!(old, expected);
    let (grammar, signature, machine) = fixture();
    let bindings = RuntimeCapabilityBindings::default();
    let limits = SemanticMachineAdmissionLimits::default();
    assert!(machine
        .validate(&signature, &grammar, &bindings, limits)
        .is_ok());
    let mut collision = machine.clone();
    collision.operators[1].fields[0] = MachineFieldProjectionV1::OptionalScope {
        none: template(200),
        arity: template(200),
    };
    assert!(matches!(
        collision.validate(&signature, &grammar, &bindings, limits),
        Err(SemanticMachineImageError::IncompatibleTemplateReuse(200))
    ));
    let mut collision = machine.clone();
    collision.operators[1].fields[0] =
        MachineFieldProjectionV1::OptionalScope { none: template(7), arity: template(201) };
    assert!(collision
        .validate(&signature, &grammar, &bindings, limits)
        .is_err());
    let mut roles = machine.clone();
    roles.operators[4].fields[0] = MachineFieldProjectionV1::Bytes { leaf: template(200) };
    assert!(roles
        .validate(&signature, &grammar, &bindings, limits)
        .is_err());
}
