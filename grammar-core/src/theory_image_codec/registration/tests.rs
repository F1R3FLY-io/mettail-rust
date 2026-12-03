use super::*;
use crate::rewrite_family::NormalizedFamily;
use crate::TheoryRewriteContextV1;
use proptest::prelude::*;

fn row(seed: u32, legacy: bool, location_kind: u8) -> TheoryRewriteRegistrationImageV1 {
    let location = match location_kind {
        0 => RewriteFamilyLocation::Pattern {
            side: RewriteSide::Left,
            occurrence: seed as usize,
            path: vec![0, 2],
        },
        1 => RewriteFamilyLocation::Context(seed as usize),
        _ => RewriteFamilyLocation::External(seed as usize),
    };
    TheoryRewriteRegistrationImageV1 {
        constructor: TheoryConstructorId(seed),
        source: seed,
        program: TheoryRuleProgramId(seed),
        graph: TheorySortId(1),
        original_premise_count: 2,
        context: vec![
            TheoryRewriteContextV1 {
                context_index: 0,
                name: "value".into(),
                original_type: [7; 32],
                value_sort: Some(TheorySortId(0)),
                call_index: Some(0),
                binding: TheoryRewriteBindingV1::Ordinary {
                    variable: TheoryVariableId(0),
                    normalized_context_index: 0,
                },
            },
            TheoryRewriteContextV1 {
                context_index: 1,
                name: "family".into(),
                original_type: [8; 32],
                value_sort: (!legacy).then_some(TheorySortId(3)),
                call_index: (!legacy).then_some(1),
                binding: TheoryRewriteBindingV1::Family {
                    source: TheoryVariableId(1),
                    target: TheoryVariableId(2),
                    premise_index: 2,
                    premise: crate::TheoryPremiseId(4),
                    domains: vec![TheorySortId(2)],
                    result: TheorySortId(0),
                    plan: NormalizedFamily {
                        context_index: 1,
                        source: "source".into(),
                        target: "target".into(),
                        graph: (!legacy).then_some(TheorySortId(1)),
                        source_location: location,
                        target_location: RewriteFamilyLocation::Pattern {
                            side: RewriteSide::Right,
                            occurrence: seed as usize,
                            path: vec![0, 2],
                        },
                        scope: vec![
                            BindingOrigin::Context { context_index: 0 },
                            BindingOrigin::Binder {
                                left_occurrence: 1,
                                right_occurrence: 2,
                                binder_index: 0,
                            },
                        ],
                        arguments: vec![BindingOrigin::Binder {
                            left_occurrence: 1,
                            right_occurrence: 2,
                            binder_index: 0,
                        }],
                    },
                },
            },
        ],
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn source_record_comparison_retains_exact_prefix_and_suffix(seed in any::<u32>(),legacy in any::<bool>(),kind in 0u8..3,suffix in prop::collection::vec(any::<u8>(),0..16)) {
        let expected=row(seed,legacy,kind);let mut bytes=Vec::new();encode(&mut VecSink(&mut bytes),&expected).unwrap();let boundary=bytes.len();bytes.extend_from_slice(&suffix);
        let mut reader=ImageReader::new(&bytes);encode(&mut SourceComparisonSink { reader: &mut reader, kind: "rewrite registration bytes" },&expected).unwrap();
        prop_assert_eq!(reader.cursor,boundary);prop_assert_eq!(&reader.bytes[reader.cursor..],suffix.as_slice());
        for offset in 0..boundary {
            let mut changed=bytes.clone();changed[offset]^=1;
            prop_assert!(encode(&mut SourceComparisonSink { reader: &mut ImageReader::new(&changed), kind: "rewrite registration bytes" },&expected).is_err(),"offset {}",offset);
        }
    }

    #[test]
    fn source_record_comparison_refuses_every_truncated_field(seed in any::<u32>(),legacy in any::<bool>(),kind in 0u8..3) {
        let expected=row(seed,legacy,kind);let mut bytes=Vec::new();encode(&mut VecSink(&mut bytes),&expected).unwrap();
        for end in 0..bytes.len() {
            prop_assert!(encode(&mut SourceComparisonSink { reader: &mut ImageReader::new(&bytes[..end]), kind: "rewrite registration bytes" },&expected).is_err(),"end {}",end);
        }
    }
}

#[test]
fn source_record_coordinates_refuse_wire_overflow() {
    if usize::BITS <= 32 {
        return;
    }
    let mut value = row(0, false, 0);
    let TheoryRewriteBindingV1::Family { plan, .. } = &mut value.context[1].binding else {
        unreachable!()
    };
    plan.context_index = u32::MAX as usize + 1;
    assert!(matches!(
        encode(&mut CountSink(0), &value),
        Err(TheoryImageError::LengthOverflow)
    ));
}
