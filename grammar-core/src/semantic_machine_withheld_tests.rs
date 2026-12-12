//! Tests of machine image ABI 2: the withheld leaf, its payload frames, and
//! term nodes that occur only inside withheld subterms.
//!
//! The fixture is shared with the host-profile tests.

use super::*;
use crate::decode_subterm;
use crate::semantic_term::withheld_tests::{
    self as terms, BRANCH, CALL, DATA, HOLD, LEAF, RECORD, TERM,
};

fn template(stable_discriminant: u32) -> MachineOperatorTemplateV1 {
    MachineOperatorTemplateV1 {
        stable_discriminant,
        fixed_payload_segments: Vec::new(),
        label: format!("withheld-{stable_discriminant}"),
    }
}

fn withheld(leaf: u32, none: Option<u32>) -> MachineFieldProjectionV1 {
    MachineFieldProjectionV1::Withheld {
        leaf: template(leaf),
        none: none.map(template),
    }
}

/// The inert-edge fixture with an ABI 2 machine image. The main templates
/// carry the declaration discriminants and labels. The auxiliary templates
/// are 100 to 111:
///
/// - 103: the `Call` receiver, `Withheld(Term, Single)`
/// - 105 and 106: the leaf and none template of `Withheld(Term, Optional)`
/// - 107: `Withheld(Term, Sequence)`
/// - 108 and 109: the leaf and none template of `Withheld(Term, OptionalSequence)`
/// - 110: `Withheld(Data, Single)`
pub(crate) fn fixture() -> (GrammarCoreV1, SemanticSignatureV1, SemanticMachineImageV1) {
    let (grammar, signature) = terms::fixture();
    let field_projections = [
        vec![MachineFieldProjectionV1::Unit { leaf: template(100) }],
        vec![MachineFieldProjectionV1::Child],
        vec![MachineFieldProjectionV1::Variable { leaf: template(101) }],
        vec![MachineFieldProjectionV1::Scope { arity: template(102) }],
        vec![
            withheld(103, None),
            MachineFieldProjectionV1::Sequence {
                spine: template(104),
                child_order: MachineChildOrderV1::Ordered,
            },
        ],
        vec![
            withheld(105, Some(106)),
            withheld(107, None),
            withheld(108, Some(109)),
            withheld(110, None),
        ],
        vec![MachineFieldProjectionV1::Optional { none: template(111) }],
    ];
    let mut operators = Vec::with_capacity(signature.operators.len());
    for (declaration, fields) in signature.operators.iter().zip(field_projections) {
        operators.push(MachineOperatorProjectionV1 {
            operator: declaration.id,
            main: MachineOperatorTemplateV1 {
                stable_discriminant: declaration.stable_discriminant,
                fixed_payload_segments: Vec::new(),
                label: declaration.label.clone(),
            },
            fields,
        });
    }
    let machine = SemanticMachineImageV1 {
        abi: SEMANTIC_MACHINE_IMAGE_ABI_V2,
        signature_fingerprint: signature
            .fingerprint()
            .expect("fixture signature fingerprint"),
        operators,
    };
    machine
        .validate(
            &signature,
            &grammar,
            &RuntimeCapabilityBindings::default(),
            SemanticMachineAdmissionLimits::default(),
        )
        .expect("valid withheld machine image");
    (grammar, signature, machine)
}

/// The payload frames of a withheld leaf.
fn frames_of(node: &SemanticMachineNodeV1, shape: SemanticWithheldShapeV2) -> Vec<&[u8]> {
    let [payload] = node.operator.payload_segments.as_slice() else {
        panic!("a withheld leaf has one payload segment");
    };
    withheld_payload_frames(payload, shape).expect("withheld payload frames")
}

#[test]
fn machine_abi_is_two_exactly_when_a_field_is_withheld() {
    let (grammar, signature, machine) = fixture();
    let bindings = RuntimeCapabilityBindings::default();
    let limits = SemanticMachineAdmissionLimits::default();
    assert!(machine.requires_abi_v2());
    assert_eq!(machine.required_abi(), SEMANTIC_MACHINE_IMAGE_ABI_V2);
    for (abi, expected) in [
        (SEMANTIC_MACHINE_IMAGE_ABI_V1, SemanticMachineImageError::RequiresAbiV2),
        (3, SemanticMachineImageError::UnsupportedAbi(3)),
    ] {
        let changed = SemanticMachineImageV1 { abi, ..machine.clone() };
        assert_eq!(changed.validate(&signature, &grammar, &bindings, limits), Err(expected));
    }

    let (v1_grammar, v1_signature, v1_machine) = super::tests::fixture();
    assert!(!v1_machine.requires_abi_v2());
    assert_eq!(v1_machine.required_abi(), SEMANTIC_MACHINE_IMAGE_ABI_V1);
    let unnecessary = SemanticMachineImageV1 {
        abi: SEMANTIC_MACHINE_IMAGE_ABI_V2,
        ..v1_machine
    };
    assert_eq!(
        unnecessary.validate(&v1_signature, &v1_grammar, &bindings, limits),
        Err(SemanticMachineImageError::UnnecessaryAbiV2)
    );

    // Tag 18 round-trips under ABI 2. The ABI 1 decoder does not know it.
    let bytes = machine
        .encode(&signature, &grammar, &bindings, limits)
        .expect("encode the ABI 2 image");
    assert_eq!(
        SemanticMachineImageV1::decode(&bytes, &signature, &grammar, &bindings, limits),
        Ok(machine)
    );
    let mut as_v1 = bytes;
    let abi = SEMANTIC_MACHINE_IMAGE_MAGIC.len();
    as_v1[abi..abi + 2].copy_from_slice(&SEMANTIC_MACHINE_IMAGE_ABI_V1.to_le_bytes());
    assert_eq!(
        SemanticMachineImageV1::decode(&as_v1, &signature, &grammar, &bindings, limits),
        Err(SemanticMachineImageError::InvalidTag(18))
    );
}

#[test]
fn withheld_projections_need_withheld_schemas_and_a_distinct_none_template() {
    let (grammar, signature, machine) = fixture();
    let bindings = RuntimeCapabilityBindings::default();
    let limits = SemanticMachineAdmissionLimits::default();
    let invalid = |operator, field| SemanticMachineImageError::FieldProjection { operator, field };
    for (operator, field, projection, expected) in [
        // An optional shape needs a none template.
        (HOLD, 0, withheld(105, None), invalid(HOLD, 0)),
        // A sequence shape has none.
        (HOLD, 1, withheld(107, Some(112)), invalid(HOLD, 1)),
        // Absence differs from every payload.
        (
            HOLD,
            0,
            withheld(105, Some(105)),
            SemanticMachineImageError::IncompatibleTemplateReuse(105),
        ),
        // A leaf template names one category and one shape.
        (
            HOLD,
            3,
            withheld(103, None),
            SemanticMachineImageError::IncompatibleTemplateReuse(103),
        ),
        // A withheld projection pairs only with a withheld schema.
        (CALL, 1, withheld(113, None), invalid(CALL, 1)),
        (CALL, 0, MachineFieldProjectionV1::Child, invalid(CALL, 0)),
    ] {
        let mut changed = machine.clone();
        changed.operators[operator.0 as usize].fields[field as usize] = projection;
        assert_eq!(
            changed.validate(&signature, &grammar, &bindings, limits),
            Err(expected),
            "{operator:?} field {field}"
        );
    }
}

#[test]
fn a_withheld_leaf_has_no_child_edge_and_withheld_only_nodes_have_no_machine_node() {
    let (grammar, signature, machine) = fixture();
    let bindings = RuntimeCapabilityBindings::default();
    let context = SemanticMachineProjectionContext::new(
        &signature,
        &grammar,
        &bindings,
        SemanticTermAdmissionLimits::default(),
        SemanticMachineAdmissionLimits::default(),
    );
    // Call(withheld: Branch(Leaf 1), [Leaf 2]).
    let term = terms::canonical_image(
        &grammar,
        &signature,
        vec![
            terms::leaf(1),
            terms::node(BRANCH, vec![SemanticFieldV1::Child(0)]),
            terms::leaf(2),
            terms::node(CALL, vec![SemanticFieldV1::Child(1), SemanticFieldV1::Sequence(vec![2])]),
        ],
        vec![3],
    )
    .expect("canonical call");
    let receiver = terms::child(&term, term.roots[0], 0);
    let receiver_leaf = terms::child(&term, receiver, 0);
    let projected = machine.project(&term, context).expect("projection");
    for (source, machine_node) in projected.source_roots.iter().enumerate() {
        let source = u32::try_from(source).expect("small arena");
        let withheld_only = source == receiver || source == receiver_leaf;
        assert_eq!(
            *machine_node == SEMANTIC_MACHINE_UNPROJECTED_SOURCE,
            withheld_only,
            "source node {source}"
        );
    }

    let main = &projected.nodes[projected.roots[0] as usize];
    let leaf = &projected.nodes[main.children[0] as usize];
    assert_eq!(leaf.operator.stable_discriminant, 103);
    assert!(leaf.children.is_empty());
    // The payload is the canonical receiver subterm, and nothing more: the
    // arena index of the receiver is not recoverable.
    let frames = frames_of(leaf, SemanticWithheldShapeV2::Single);
    let receiver_bytes = term
        .subterm_canonical_bytes(
            receiver,
            &mut SemanticSubtermMemoV2::new(),
            &mut SemanticSubtermBudgetV2 {
                remaining_nodes: 16,
                remaining_bytes: 4096,
            },
        )
        .expect("receiver bytes");
    assert_eq!(frames, vec![&receiver_bytes[..]]);
    let decoded = decode_subterm(
        frames[0],
        TERM,
        &signature,
        &grammar,
        &bindings,
        SemanticTermAdmissionLimits::default(),
    )
    .expect("the receiver decodes");
    assert_eq!(decoded.nodes.len(), 2);
    assert_eq!(decoded.nodes[1].operator, BRANCH);
    assert_eq!(decoded.nodes[0].operator, LEAF);
}

#[test]
fn a_withheld_subterm_in_a_context_position_keeps_its_machine_node() {
    let (grammar, signature, machine) = fixture();
    let bindings = RuntimeCapabilityBindings::default();
    let context = SemanticMachineProjectionContext::new(
        &signature,
        &grammar,
        &bindings,
        SemanticTermAdmissionLimits::default(),
        SemanticMachineAdmissionLimits::default(),
    );
    // Call(withheld: Leaf 3, [Leaf 3]): one node is the receiver and an argument.
    let term = terms::canonical_image(
        &grammar,
        &signature,
        vec![
            terms::leaf(3),
            terms::node(CALL, vec![SemanticFieldV1::Child(0), SemanticFieldV1::Sequence(vec![0])]),
        ],
        vec![1],
    )
    .expect("canonical shared call");
    let projected = machine.project(&term, context).expect("projection");
    assert!(projected
        .source_roots
        .iter()
        .all(|machine_node| *machine_node != SEMANTIC_MACHINE_UNPROJECTED_SOURCE));
    let main = &projected.nodes[projected.roots[0] as usize];
    let leaf = &projected.nodes[main.children[0] as usize];
    assert!(leaf.children.is_empty());
    assert_eq!(frames_of(leaf, SemanticWithheldShapeV2::Single).len(), 1);
    let spine = &projected.nodes[main.children[1] as usize];
    assert_eq!(spine.children, vec![projected.source_roots[0]]);
}

#[test]
fn optional_shapes_project_absence_as_the_none_template() {
    let (grammar, signature, machine) = fixture();
    let bindings = RuntimeCapabilityBindings::default();
    let context = SemanticMachineProjectionContext::new(
        &signature,
        &grammar,
        &bindings,
        SemanticTermAdmissionLimits::default(),
        SemanticMachineAdmissionLimits::default(),
    );
    // Hold(None, [Leaf 4, Leaf 4], Some([]), Record(None)).
    let term = terms::canonical_image(
        &grammar,
        &signature,
        vec![
            terms::leaf(4),
            terms::node(RECORD, vec![SemanticFieldV1::Optional(None)]),
            terms::node(
                HOLD,
                vec![
                    SemanticFieldV1::Optional(None),
                    SemanticFieldV1::Sequence(vec![0, 0]),
                    SemanticFieldV1::OptionalSequence(Some(Vec::new())),
                    SemanticFieldV1::Child(1),
                ],
            ),
        ],
        vec![2],
    )
    .expect("canonical hold");
    let projected = machine.project(&term, context).expect("projection");
    let main = &projected.nodes[projected.roots[0] as usize];
    let mut fields = Vec::with_capacity(main.children.len());
    for child in &main.children {
        fields.push(&projected.nodes[*child as usize]);
    }
    let discriminants: Vec<u32> = fields
        .iter()
        .map(|field| field.operator.stable_discriminant)
        .collect();
    assert_eq!(discriminants, [106, 107, 108, 110]);
    assert!(fields.iter().all(|field| field.children.is_empty()));
    assert!(fields[0].operator.payload_segments.is_empty());
    let repeated = frames_of(fields[1], SemanticWithheldShapeV2::Sequence);
    assert_eq!(repeated.len(), 2);
    assert_eq!(repeated[0], repeated[1]);
    assert!(frames_of(fields[2], SemanticWithheldShapeV2::OptionalSequence).is_empty());
    let record = frames_of(fields[3], SemanticWithheldShapeV2::Single);
    assert_eq!(
        decode_subterm(
            record[0],
            DATA,
            &signature,
            &grammar,
            &bindings,
            SemanticTermAdmissionLimits::default(),
        )
        .expect("the record decodes")
        .nodes
        .len(),
        1
    );
    // Neither the leaf nor the record has a machine node.
    assert_eq!(projected.source_roots[..2], [SEMANTIC_MACHINE_UNPROJECTED_SOURCE; 2]);
}

/// Write `u32 LE count ‖ (u32 LE length ‖ bytes)*`.
fn payload(frames: &[&[u8]]) -> Vec<u8> {
    let mut output = Vec::new();
    write_u32(&mut output, u32::try_from(frames.len()).expect("small frame count"));
    for frame in frames {
        write_u32(&mut output, u32::try_from(frame.len()).expect("small frame"));
        output.extend_from_slice(frame);
    }
    output
}

#[test]
fn withheld_payload_frames_refuse_counts_that_the_shape_cannot_produce() {
    use SemanticWithheldShapeV2 as Shape;
    let empty = payload(&[]);
    let one = payload(&[b"a".as_slice()]);
    let two = payload(&[b"a".as_slice(), b"bc".as_slice()]);
    let refused = Err(SemanticMachineImageError::InvalidWithheldPayload);
    for (bytes, shape, expected) in [
        (&empty, Shape::Single, refused.clone()),
        (&empty, Shape::Optional, refused.clone()),
        (&empty, Shape::Sequence, Ok(Vec::new())),
        (&empty, Shape::OptionalSequence, Ok(Vec::new())),
        (&one, Shape::Single, Ok(vec![b"a".as_slice()])),
        (&one, Shape::Optional, Ok(vec![b"a".as_slice()])),
        (&two, Shape::Single, refused.clone()),
        (&two, Shape::Optional, refused),
        (&two, Shape::Sequence, Ok(vec![b"a".as_slice(), b"bc".as_slice()])),
    ] {
        assert_eq!(withheld_payload_frames(bytes, shape), expected, "{shape:?} {bytes:?}");
    }
    assert_eq!(
        withheld_payload_frames(&one[..one.len() - 1], Shape::Single),
        Err(SemanticMachineImageError::Codec(SemanticTermImageError::Truncated))
    );
    let mut trailing = one;
    trailing.push(0);
    assert_eq!(
        withheld_payload_frames(&trailing, Shape::Single),
        Err(SemanticMachineImageError::TrailingBytes)
    );
    // A count that the payload cannot hold is refused before allocation.
    assert_eq!(
        withheld_payload_frames(&[0xff, 0xff, 0xff, 0xff], Shape::Sequence),
        Err(SemanticMachineImageError::LimitExceeded("withheld frames"))
    );
}
