use super::*;
use crate::language_install::{exact_list, wire_list};
use crate::semantic_service::ProjectionServiceResult;
use mettail_dovetail_runtime::{
    SemanticPremiseReceipt, SemanticProjectionEvidence, SemanticResourceReceipt,
};
use mettail_grammar_core::{
    ProjectionDirectionV1, TheoryLiteralCarrierV1, TheoryRuleProgramId, TheorySortId,
};
use mettail_rholang_codegen::DynamicReflectionError;
use models::rhoapi::{expr::ExprInstance, EList};
use models::rust::utils::new_gint_par;
use proptest::prelude::*;

fn integer(value: u8) -> Par {
    new_gint_par(value.into(), Vec::new(), false)
}

fn receipt(
    seed: [u8; 32],
    words: [u32; 6],
    input: Vec<u8>,
    output: Vec<u8>,
    work: u64,
    reverse: bool,
) -> SemanticProjectionReceipt {
    let shifted = |offset: u8| seed.map(|byte| byte.wrapping_add(offset));
    SemanticProjectionReceipt {
        projected_language_fingerprint: seed,
        base_image_fingerprint: shifted(1),
        image_fingerprint: shifted(2),
        host_signature_fingerprint: shifted(3),
        host_codec_profile_fingerprint: shifted(4),
        projection: words[0],
        direction: if reverse {
            ProjectionDirectionV1::HostToGuest
        } else {
            ProjectionDirectionV1::GuestToHost
        },
        input_sort: TheorySortId(words[1]),
        output_sort: TheorySortId(words[2]),
        evidence: SemanticProjectionEvidence::Rule {
            source_occurrence: words[3],
            rule: TheoryRuleProgramId(words[4]),
            resource: if reverse {
                SemanticResourceReceipt::Checked {
                    grade_sort: TheorySortId(words[5]),
                    grade: seed.to_vec(),
                    cost_image_fingerprint: shifted(5),
                }
            } else {
                SemanticResourceReceipt::NoSemanticGrade
            },
            premises: vec![
                SemanticPremiseReceipt::Freshness {
                    rule: TheoryRuleProgramId(words[4]),
                    premise: words[5]
                };
                2
            ],
        },
        input,
        output,
        work,
    }
}

fn result(
    rows: &[(Par, SemanticProjectionReceipt)],
    selected_index: Option<usize>,
) -> ProjectionServiceOutput {
    ProjectionServiceOutput::Selected {
        results: rows
            .iter()
            .map(|(term, receipt)| ProjectionServiceResult {
                term: term.clone(),
                receipt: receipt.clone(),
            })
            .collect(),
        selected_index,
    }
}

fn encode(
    value: ProjectionServiceOutput,
    wl: u64,
    bl: usize,
    stop: usize,
) -> (Result<Par>, u64, usize, usize) {
    let mut work = 0;
    let mut polls = 0;
    let mut cancel = || {
        polls += 1;
        polls == stop
    };
    let mut budget = ReflectedCodecBudget::new(&mut work, wl, bl, &mut cancel);
    let result = encode_projection_result_v3(value, &mut budget);
    let bytes = bl - budget.finish();
    (result, work, bytes, polls)
}

fn decode(
    value: &Par,
    wl: u64,
    bl: usize,
    stop: usize,
) -> (Result<DecodedProjectionResult<'_>>, u64, usize, usize) {
    let mut work = 0;
    let mut polls = 0;
    let mut cancel = || {
        polls += 1;
        polls == stop
    };
    let mut budget = ReflectedCodecBudget::new(&mut work, wl, bl, &mut cancel);
    let result = decode_projection_result_v3(value, &mut budget);
    let bytes = bl - budget.finish();
    (result, work, bytes, polls)
}

fn list_mut(value: &mut Par) -> &mut EList {
    let Some(ExprInstance::EListBody(list)) = value.exprs[0].expr_instance.as_mut() else {
        panic!("list")
    };
    list
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn generated_projection_wire_preserves_all_fields_and_duplicate_rows(
        seed in any::<[u8; 32]>(), words in any::<[u32; 6]>(),
        input in prop::collection::vec(any::<u8>(), 0..24),
        output in prop::collection::vec(any::<u8>(), 0..24),
        work in any::<u64>(), reverse in any::<bool>(),
        values in prop::collection::vec(any::<u8>(), 2..8), unique in any::<bool>(),
    ) {
        let receipt = receipt(seed, words, input, output, work, reverse);
        let mut rows: Vec<_> = values.iter().enumerate().map(|(index, value)| {
            let mut receipt = receipt.clone();
            let SemanticProjectionEvidence::Rule { source_occurrence, rule, .. } = &mut receipt.evidence else {
                panic!("rule evidence")
            };
            *source_occurrence = source_occurrence.wrapping_add(index as u32);
            rule.0 = rule.0.wrapping_add(index as u32);
            (integer(*value), receipt)
        }).collect();
        rows.push(rows[0].clone());
        let selected = unique.then_some(0);
        let encoded = encode(result(&rows, selected), 1_000_000, 1_000_000, 0).0.unwrap();
        let decoded = decode(&encoded, 1_000_000, 1_000_000, 0).0.unwrap();
        let DecodedProjectionResult::Selected { results, selected_index } = decoded else { panic!("Selected") };
        prop_assert_eq!(selected_index, selected);
        prop_assert_eq!(results.len(), rows.len());
        let encoded_rows = exact_list(&exact_list(&encoded).unwrap()[1]).unwrap();
        for ((actual, expected), encoded_row) in results.iter().zip(&rows).zip(encoded_rows) {
            prop_assert_eq!(actual.term, &expected.0);
            prop_assert_eq!(&actual.receipt, &expected.1);
            prop_assert!(std::ptr::eq(actual.term, &exact_list(encoded_row).unwrap()[0]));
        }
    }
}

#[test]
fn projection_wire_refuses_empty_invalid_index_and_malformed_late_rows() {
    for (value, unmapped) in [
        (ProjectionServiceOutput::Unmapped, true),
        (ProjectionServiceOutput::Ambiguous, false),
    ] {
        let encoded = encode(value, 100, 100, 0).0.unwrap();
        let decoded = decode(&encoded, 100, 100, 0).0.unwrap();
        assert!(matches!(
            (decoded, unmapped),
            (DecodedProjectionResult::Unmapped, true) | (DecodedProjectionResult::Ambiguous, false)
        ));
    }
    let receipt = receipt([9; 32], [8; 6], vec![1], vec![2], u64::MAX, true);
    let rows = vec![(integer(3), receipt.clone()), (integer(4), receipt)];
    assert!(encode(result(&[], None), 1000, 1000, 0).0.is_err());
    assert!(encode(result(&rows, Some(1)), 1000, 1000, 0).0.is_err());
    let original = encode(result(&rows, Some(0)), 1_000_000, 1_000_000, 0)
        .0
        .unwrap();
    for row in 0..rows.len() {
        let mut value = original.clone();
        list_mut(&mut list_mut(&mut value).ps[1]).ps[row] = wire_list(vec![integer(0)]);
        assert!(decode(&value, 1_000_000, 1_000_000, 0).0.is_err());
        let mut value = original.clone();
        let rows = &mut list_mut(&mut value).ps[1];
        let receipt = &mut list_mut(&mut list_mut(rows).ps[row]).ps[1];
        list_mut(receipt).ps[6] = integer(2);
        assert!(decode(&value, 1_000_000, 1_000_000, 0).0.is_err());
    }
    for replacement in [
        wire_list(vec![]),
        wire_list(vec![integer(1)]),
        wire_list(vec![integer(1), integer(1)]),
        wire_list(vec![integer(2)]),
    ] {
        let mut value = original.clone();
        list_mut(&mut value).ps[2] = replacement;
        assert!(decode(&value, 1_000_000, 1_000_000, 0).0.is_err());
    }
    let mut value = original.clone();
    list_mut(&mut value).ps[1] = wire_list(vec![]);
    assert!(decode(&value, 1_000_000, 1_000_000, 0).0.is_err());
    for fields in [vec![], vec![integer(2)], vec![integer(0), integer(0)], vec![integer(3)]] {
        assert!(decode(&wire_list(fields), 1000, 1000, 0).0.is_err());
    }
}

#[test]
fn projection_wire_has_exact_resource_and_cancellation_boundaries() {
    let receipt = receipt([1; 32], [2; 6], vec![3], vec![4], u64::MAX, true);
    let rows = vec![(integer(5), receipt.clone()), (integer(6), receipt)];
    let (encoded, ew, eb, ec) = encode(result(&rows, None), 1_000_000, 1_000_000, 0);
    let encoded = encoded.unwrap();
    assert!(encode(result(&rows, None), ew, eb, 0).0.is_ok());
    for (wl, bl, error) in [
        (ew - 1, eb, DynamicReflectionError::WorkLimit),
        (ew, eb - 1, DynamicReflectionError::PayloadByteLimit),
    ] {
        assert_eq!(
            encode(result(&rows, None), wl, bl, 0).0,
            Err(SemanticWireError::Resource(error))
        );
    }
    for stop in 1..=ec {
        assert_eq!(
            encode(result(&rows, None), ew, eb, stop).0,
            Err(SemanticWireError::Resource(DynamicReflectionError::Cancelled))
        );
    }
    let (decoded, dw, db, dc) = decode(&encoded, 1_000_000, 1_000_000, 0);
    decoded.unwrap();
    assert!(decode(&encoded, dw, db, 0).0.is_ok());
    for (wl, bl, error) in [
        (dw - 1, db, DynamicReflectionError::WorkLimit),
        (dw, db - 1, DynamicReflectionError::PayloadByteLimit),
    ] {
        assert!(
            matches!(decode(&encoded, wl, bl, 0).0, Err(SemanticWireError::Resource(actual)) if actual == error)
        );
    }
    for stop in 1..=dc {
        assert!(matches!(
            decode(&encoded, dw, db, stop).0,
            Err(SemanticWireError::Resource(DynamicReflectionError::Cancelled))
        ));
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn generated_carrier_projection_wire_preserves_mixed_evidence(
        seed in any::<[u8; 32]>(), words in any::<[u32; 6]>(),
        input in prop::collection::vec(any::<u8>(), 0..24),
        output in prop::collection::vec(any::<u8>(), 0..24),
        work in any::<u64>(), reverse in any::<bool>(),
        values in prop::collection::vec((any::<u8>(), any::<bool>()), 0..6),
    ) {
        let rule = receipt(seed, words, input, output, work, reverse);
        let mut rows = vec![(integer(0), rule.clone())];
        for (value, string) in [(1, false), (2, true)].into_iter().chain(values) {
            let mut carrier = rule.clone();
            carrier.evidence = SemanticProjectionEvidence::Carrier {
                carrier: if string { TheoryLiteralCarrierV1::String } else { TheoryLiteralCarrierV1::Boolean },
            };
            rows.push((integer(value), carrier));
        }
        rows.push(rows[0].clone());
        rows.push(rows[1].clone());
        let encoded = encode(result(&rows, None), 1_000_000, 1_000_000, 0).0.unwrap();
        let decoded = decode(&encoded, 1_000_000, 1_000_000, 0).0.unwrap();
        let DecodedProjectionResult::Selected { results, selected_index } = decoded else { panic!("Selected") };
        prop_assert_eq!(selected_index, None);
        prop_assert_eq!(results.len(), rows.len());
        for (actual, expected) in results.iter().zip(&rows) {
            prop_assert_eq!(actual.term, &expected.0);
            prop_assert_eq!(&actual.receipt, &expected.1);
        }
    }
}

#[test]
fn projection_wire_keeps_legacy_rule_and_disjoint_carrier_layouts() {
    use models::rust::utils::new_gbytearray_par;
    let bytes = |values| new_gbytearray_par(values, Vec::new(), false);
    let mut rule = receipt([1; 32], [2, 3, 4, 5, 6, 7], vec![8], vec![9], 10, false);
    let SemanticProjectionEvidence::Rule { premises, .. } = &mut rule.evidence else {
        panic!("rule evidence")
    };
    premises.clear();
    let legacy = wire_list(vec![
        bytes(vec![1; 32]),
        bytes(vec![2; 32]),
        bytes(vec![3; 32]),
        bytes(vec![4; 32]),
        bytes(vec![5; 32]),
        integer(2),
        integer(0),
        integer(3),
        integer(4),
        integer(5),
        integer(6),
        bytes(vec![8]),
        bytes(vec![9]),
        wire_list(vec![integer(0)]),
        wire_list(vec![]),
        integer(10),
    ]);
    let mut cases = vec![(rule.clone(), legacy)];
    for (kind, carrier) in
        [(0, TheoryLiteralCarrierV1::Boolean), (5, TheoryLiteralCarrierV1::String)]
    {
        let mut receipt = rule.clone();
        receipt.evidence = SemanticProjectionEvidence::Carrier { carrier };
        let carrier_wire = wire_list(vec![
            integer(1),
            bytes(vec![1; 32]),
            bytes(vec![2; 32]),
            bytes(vec![3; 32]),
            bytes(vec![4; 32]),
            bytes(vec![5; 32]),
            integer(2),
            integer(0),
            integer(3),
            integer(4),
            integer(kind),
            bytes(vec![8]),
            bytes(vec![9]),
            integer(10),
        ]);
        cases.push((receipt, carrier_wire));
    }
    for (receipt, expected) in cases {
        let expected = wire_list(vec![
            integer(2),
            wire_list(vec![wire_list(vec![integer(11), expected])]),
            wire_list(vec![integer(0)]),
        ]);
        let encoded =
            encode(result(&[(integer(11), receipt.clone())], None), 1_000_000, 1_000_000, 0)
                .0
                .unwrap();
        assert_eq!(encoded, expected);
        let DecodedProjectionResult::Selected { results, .. } =
            decode(&expected, 1_000_000, 1_000_000, 0).0.unwrap()
        else {
            panic!("Selected")
        };
        assert_eq!(results[0].receipt, receipt);
    }
}

#[test]
fn carrier_projection_wire_refuses_unknown_tags_arities_and_late_rows() {
    let rule = receipt([1; 32], [2; 6], vec![3], vec![4], 5, false);
    let mut carrier = rule.clone();
    carrier.evidence =
        SemanticProjectionEvidence::Carrier { carrier: TheoryLiteralCarrierV1::String };
    let rows = vec![(integer(6), rule), (integer(7), carrier.clone())];
    let encoded = encode(result(&rows, None), 1_000_000, 1_000_000, 0)
        .0
        .unwrap();
    for (field, invalid) in [(0, 0), (0, 2), (7, 2), (10, 1), (10, 6), (10, 255)] {
        let mut value = encoded.clone();
        let row = &mut list_mut(&mut list_mut(&mut value).ps[1]).ps[1];
        list_mut(&mut list_mut(row).ps[1]).ps[field] = integer(invalid);
        assert!(decode(&value, 1_000_000, 1_000_000, 0).0.is_err());
    }
    for length in [0, 1, 13, 15, 16, 17] {
        let mut value = encoded.clone();
        let row = &mut list_mut(&mut list_mut(&mut value).ps[1]).ps[1];
        list_mut(&mut list_mut(row).ps[1])
            .ps
            .resize(length, integer(0));
        assert!(decode(&value, 1_000_000, 1_000_000, 0).0.is_err());
    }
    for unsupported in [
        TheoryLiteralCarrierV1::Integer,
        TheoryLiteralCarrierV1::Bytes,
        TheoryLiteralCarrierV1::HostOpaque("opaque".into()),
    ] {
        carrier.evidence = SemanticProjectionEvidence::Carrier { carrier: unsupported };
        assert!(encode(result(&[(integer(6), carrier.clone())], None), 1_000_000, 1_000_000, 0)
            .0
            .is_err());
    }
}

#[test]
fn carrier_projection_wire_preserves_resource_and_cancellation_boundaries() {
    let mut receipt = receipt([1; 32], [2; 6], vec![3], vec![4], u64::MAX, false);
    receipt.evidence =
        SemanticProjectionEvidence::Carrier { carrier: TheoryLiteralCarrierV1::String };
    let rows = vec![(integer(5), receipt.clone()), (integer(6), receipt)];
    let (encoded, ew, eb, ec) = encode(result(&rows, None), 1_000_000, 1_000_000, 0);
    let encoded = encoded.unwrap();
    assert!(encode(result(&rows, None), ew, eb, 0).0.is_ok());
    for (wl, bl) in [(ew - 1, eb), (ew, eb - 1)] {
        let (out, charged_work, charged_bytes, _) = encode(result(&rows, None), wl, bl, 0);
        assert!(out.is_err());
        assert!(charged_work <= wl && charged_bytes <= bl);
    }
    for stop in 1..=ec {
        assert_eq!(
            encode(result(&rows, None), ew, eb, stop).0,
            Err(SemanticWireError::Resource(DynamicReflectionError::Cancelled))
        );
    }
    let (decoded, dw, db, dc) = decode(&encoded, 1_000_000, 1_000_000, 0);
    decoded.unwrap();
    assert!(decode(&encoded, dw, db, 0).0.is_ok());
    for (wl, bl) in [(dw - 1, db), (dw, db - 1)] {
        let (out, charged_work, charged_bytes, _) = decode(&encoded, wl, bl, 0);
        assert!(out.is_err());
        assert!(charged_work <= wl && charged_bytes <= bl);
    }
    for stop in 1..=dc {
        assert!(matches!(
            decode(&encoded, dw, db, stop).0,
            Err(SemanticWireError::Resource(DynamicReflectionError::Cancelled))
        ));
    }
}
