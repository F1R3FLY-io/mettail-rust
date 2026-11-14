use super::*;
use crate::rewrite_family::binding_roles::BindingRole;
use proptest::prelude::*;

fn bytes(row: &TheoryImageVariableV1) -> Vec<u8> {
    let mut bytes = Vec::new();
    let mut sink = VecSink(&mut bytes);
    write_u32(&mut sink, row.id.0).unwrap();
    write_u32(&mut sink, row.sort.0).unwrap();
    write_u8(&mut sink, encode_variable_role(row.role)).unwrap();
    encode_variable_context(&mut sink, row).unwrap();
    bytes
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn metadata_byte_framing_preserves_tuple_and_suffix(
        scope in prop::collection::vec(0u32..32, 0..16),
        position in prop::option::of(any::<u32>()),
        graph in prop::option::of(any::<u32>()),
        family in any::<bool>(), local in any::<bool>(),
        suffix in prop::collection::vec(any::<u8>(), 0..16),
    ) {
        let row = TheoryImageVariableV1 {
            id: TheoryVariableId(31), sort: TheorySortId(0), role: TheoryVariableRoleV1::Binder,
            context_index: position,
            binding_role: if family { BindingRole::EndpointFamily { graph: graph.map(TheorySortId) } } else { BindingRole::OrdinaryValue },
            dependency_scope: scope.into_iter().map(TheoryVariableId).collect(), local_binder: local,
        };
        let expected = crate::TheoryVariableV1 {
            id: row.id, name: "slot".into(), sort: "Sort".into(), role: row.role,
            context_index: position, binding_role: BindingRole::OrdinaryValue,
            dependency_scope: row.dependency_scope.clone(), local_binder: local,
        };
        let mut encoded = bytes(&row);
        let boundary = encoded.len();
        encoded.extend_from_slice(&suffix);
        let mut reader = ImageReader::new(&encoded);
        let mut totals = DecodeTotals::default();
        let decoded = decode_variable(&mut reader, &expected, 32, TheoryImageAdmissionLimits::default(), &mut totals).unwrap();
        prop_assert_eq!(decoded, row);
        prop_assert_eq!(reader.cursor, boundary);
        prop_assert_eq!(&reader.bytes[reader.cursor..], suffix.as_slice());
        prop_assert_eq!(totals.term_references, expected.dependency_scope.len());
    }
}

#[test]
fn metadata_byte_counts_tags_references_and_limits_refuse() {
    let row = TheoryImageVariableV1 {
        id: TheoryVariableId(1),
        sort: TheorySortId(0),
        role: TheoryVariableRoleV1::Binder,
        context_index: None,
        binding_role: BindingRole::OrdinaryValue,
        dependency_scope: vec![TheoryVariableId(0)],
        local_binder: true,
    };
    let expected = crate::TheoryVariableV1 {
        id: row.id,
        name: "slot".into(),
        sort: "Sort".into(),
        role: row.role,
        context_index: None,
        binding_role: BindingRole::OrdinaryValue,
        dependency_scope: row.dependency_scope.clone(),
        local_binder: true,
    };
    let original = bytes(&row);
    for (offset, replacement) in [
        (9, vec![2]),
        (10, vec![2]),
        (11, u32::MAX.to_le_bytes().to_vec()),
        (15, 2u32.to_le_bytes().to_vec()),
        (19, vec![2]),
    ] {
        let mut forged = original.clone();
        forged[offset..offset + replacement.len()].copy_from_slice(&replacement);
        let mut totals = DecodeTotals::default();
        assert!(decode_variable(
            &mut ImageReader::new(&forged),
            &expected,
            2,
            TheoryImageAdmissionLimits::default(),
            &mut totals
        )
        .is_err());
        if offset == 11 {
            assert_eq!(totals.term_references, 0);
        }
    }
    let limits = TheoryImageAdmissionLimits {
        max_total_term_references: 0,
        ..TheoryImageAdmissionLimits::default()
    };
    assert!(decode_variable(
        &mut ImageReader::new(&original),
        &expected,
        2,
        limits,
        &mut DecodeTotals::default()
    )
    .is_err());
    let mut wrong = expected;
    wrong.dependency_scope[0] = TheoryVariableId(1);
    assert!(decode_variable(
        &mut ImageReader::new(&original),
        &wrong,
        2,
        TheoryImageAdmissionLimits::default(),
        &mut DecodeTotals::default()
    )
    .is_err());
}
