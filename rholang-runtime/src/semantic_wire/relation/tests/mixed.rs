use super::*;
use proptest::prelude::*;

fn list_mut(value: &mut Par) -> &mut Vec<Par> {
    let Some(ExprInstance::EListBody(list)) = value.exprs[0].expr_instance.as_mut() else {
        panic!("list");
    };
    &mut list.ps
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]
    #[test]
    fn mixed_relation_wire_preserves_every_field_order_and_duplicate(
        seeds in proptest::collection::vec(any::<u8>(), 2..5), copies in 1usize..4,
    ) {
        let expected: Vec<_> = seeds.iter().map(|seed| {
            let mut carrier = projection();
            carrier.projection = u32::from(*seed);
            carrier.input = vec![*seed, 0, *seed];
            carrier.output = vec![seed.wrapping_add(1)];
            carrier.direction = if seed % 2 == 0 { ProjectionDirectionV1::GuestToHost } else { ProjectionDirectionV1::HostToGuest };
            carrier.evidence = SemanticProjectionEvidence::Carrier { carrier: if seed % 2 == 0 {
                TheoryLiteralCarrierV1::Boolean
            } else { TheoryLiteralCarrierV1::String } };
            let mut projections = vec![projection(), carrier.clone(), projection()];
            projections.extend(std::iter::repeat_n(carrier, copies));
            (new_gint_par(i64::from(*seed), Vec::new(), false), relation(*seed), vec![relation(*seed); copies], projections)
        }).collect();
        let results = expected.iter().map(|(term, source, terminal, projections)| RelationObservationResult {
            term: term.clone(), relation_receipt: source.clone(), terminal_receipts: terminal.clone(), projection_receipts: projections.clone(),
        }).collect();
        let mut work = 0;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, 10_000_000, 10_000_000, &mut cancel);
        let encoded = encode_relation_results_v2(results, &mut budget).unwrap();
        let decoded = decode_relation_results_v2(&encoded, &mut budget).unwrap();
        prop_assert_eq!(decoded.len(), expected.len());
        for (actual, (term, source, terminal, projections)) in decoded.iter().zip(&expected) {
            prop_assert_eq!(actual.term, term);
            prop_assert_eq!(&actual.relation_receipt, source);
            prop_assert_eq!(&actual.terminal_receipts, terminal);
            prop_assert_eq!(&actual.projection_receipts, projections);
        }
        for corrupt in 0..3 {
            let mut invalid = encoded.clone();
            let last = list_mut(&mut invalid).last_mut().unwrap();
            match corrupt {
                0 => { list_mut(last).pop(); },
                1 | 2 => {
                    let projections = &mut list_mut(last)[3];
                    let receipt = list_mut(projections).last_mut().unwrap();
                    let field = if corrupt == 1 { 0 } else { 10 };
                    list_mut(receipt)[field] = new_gint_par(99, Vec::new(), false);
                },
                _ => unreachable!(),
            }
            let mut refused_work = 0;
            let mut refused_cancel = || false;
            let mut refusal_budget = ReflectedCodecBudget::new(&mut refused_work, 10_000_000, 10_000_000, &mut refused_cancel);
            prop_assert!(matches!(decode_relation_results_v2(&invalid, &mut refusal_budget), Err(SemanticWireError::Shape(_))));
        }
    }
}

#[test]
fn relation_wire_preserves_admitted_empty_rosters() {
    for empty_results in [false, true] {
        let results = if empty_results {
            Vec::new()
        } else {
            vec![RelationObservationResult {
                term: new_gint_par(0, Vec::new(), false),
                relation_receipt: relation(1),
                terminal_receipts: Vec::new(),
                projection_receipts: Vec::new(),
            }]
        };
        let mut work = 0;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, 1_000_000, 1_000_000, &mut cancel);
        let encoded = encode_relation_results_v2(results, &mut budget).unwrap();
        let decoded = decode_relation_results_v2(&encoded, &mut budget).unwrap();
        assert_eq!(decoded.len(), usize::from(!empty_results));
        if let Some(result) = decoded.first() {
            assert_eq!(result.term, &new_gint_par(0, Vec::new(), false));
            assert_eq!(result.relation_receipt, relation(1));
            assert!(result.terminal_receipts.is_empty());
            assert!(result.projection_receipts.is_empty());
        }
    }
}
