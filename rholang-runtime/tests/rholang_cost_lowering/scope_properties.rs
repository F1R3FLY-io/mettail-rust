use models::rhoapi::cost_signature::Value as CostValue;
use models::rhoapi::{CostSignature, CostSignatureCompound, CostStack, Par};
use models::rust::rholang::sorter::cost_accounting_sorter::sort_signature;
use models::rust::utils::new_boundvar_par;
use proptest::prelude::*;

fn bound(index: usize) -> Par {
    new_boundvar_par(index as i32, Vec::new(), false)
}

fn bound_signature(index: usize) -> CostSignature {
    CostSignature {
        value: Some(CostValue::BoundLevel(index as i32)),
    }
}

fn scoped_compound(index: usize) -> CostSignature {
    sort_signature(&CostSignature {
        value: Some(CostValue::Compound(CostSignatureCompound {
            elements: vec![
                bound_signature(index),
                CostSignature {
                    value: Some(CostValue::Name(bound(index))),
                },
                CostSignature {
                    value: Some(CostValue::Quote(bound(index))),
                },
            ],
        })),
    })
    .term
}

fn compound_source(name: &str) -> String {
    format!("{name} (*) @(*{name}) (*) #(*{name})")
}

fn names(prefix: &str, width: usize) -> String {
    (0..width)
        .map(|i| format!("{prefix}{i}"))
        .collect::<Vec<_>>()
        .join(", ")
}

fn assert_payloads(process: &Par, expected: &[usize]) {
    assert_eq!(process.sends.len(), 1);
    assert_eq!(process.sends[0].data, expected.iter().map(|i| bound(*i)).collect::<Vec<_>>());
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(16))]

    #[test]
    fn generated_cost_children_keep_outer_inner_and_sibling_indices(
        outer_width in 1usize..5,
        inner_width in 1usize..5,
        outer_choice in 0usize..12,
        inner_choice in 0usize..12,
    ) {
        let selected = outer_choice % outer_width;
        let inner_selected = inner_choice % inner_width;
        let outer_index = outer_width - 1 - selected;
        let name = format!("o{selected}");
        let signature = compound_source(&name);
        let source = format!(
            "new {} in {{ {{% new {} in {{ @\"inside\"!(*{name}, *i{inner_selected}) }} %}}[{signature}] | {{% @\"sibling\"!(*{name}) %}}[{name}] | {name} :: (@(*{name}) :: () | #(*{name}) :: ()) }}",
            names("o", outer_width), names("i", inner_width),
        );
        let prepared = super::source_bound_native::prepare(&source);
        let process = prepared.as_par();
        prop_assert_eq!(process.news.len(), 1);
        prop_assert_eq!(process.news[0].bind_count, outer_width as i32);
        let body = process.news[0].p.as_ref().expect("outer scope");
        prop_assert_eq!(body.cost_signed_terms.len(), 2);
        let nested = body.cost_signed_terms.iter().find(|term| !term.body.as_ref().unwrap().news.is_empty()).expect("inner new");
        prop_assert_eq!(nested.signature.as_ref(), Some(&scoped_compound(outer_index)));
        let inner = &nested.body.as_ref().unwrap().news[0];
        prop_assert_eq!(inner.bind_count, inner_width as i32);
        assert_payloads(inner.p.as_ref().unwrap(), &[outer_index + inner_width, inner_width - 1 - inner_selected]);
        let sibling = body.cost_signed_terms.iter().find(|term| !term.body.as_ref().unwrap().sends.is_empty()).expect("sibling send");
        prop_assert_eq!(sibling.signature.as_ref(), Some(&bound_signature(outer_index)));
        assert_payloads(sibling.body.as_ref().unwrap(), &[outer_index]);
        prop_assert_eq!(body.cost_stacks.len(), 1);
        let stack = &body.cost_stacks[0];
        prop_assert_eq!(&stack.cells, &vec![bound_signature(outer_index)]);
        prop_assert_eq!(stack.parallel_tail.len(), 2);
        for value in [CostValue::Name(bound(outer_index)), CostValue::Quote(bound(outer_index))] {
            let expected_branch = CostStack {
                cells: vec![CostSignature { value: Some(value) }], parallel_tail: Vec::new(),
            };
            prop_assert!(stack.parallel_tail.contains(&expected_branch));
        }
    }

    #[test]
    fn generated_signed_rows_keep_source_and_continuation_binding_indices(
        outer_width in 1usize..5,
        outer_choice in 0usize..12,
        row_count in 1usize..5,
        transfer in any::<bool>(),
    ) {
        let selected = outer_choice % outer_width;
        let outer_index = outer_width - 1 - selected;
        let name = format!("o{selected}");
        let signature = compound_source(&name);
        let rows = (0..row_count).map(|row| {
            let source = if row == 0 { name.clone() } else { format!("x{}", row - 1) };
            format!("{{% x{row} <- {source} %}}[{signature}]")
        }).collect::<Vec<_>>().join("; ");
        let annotation = if transfer { format!("{name} -o #(*{name})") } else { name.clone() };
        let source = format!(
            "new {} in {{ {{% for({rows}){{ @\"received\"!(*{name}, *x0, *x{}) }} %}}[{annotation}] }}",
            names("o", outer_width), row_count - 1,
        );
        let prepared = super::source_bound_native::prepare(&source);
        let process = prepared.as_par();
        prop_assert_eq!(process.news.len(), 1);
        let body = process.news[0].p.as_ref().unwrap();
        prop_assert_eq!(body.cost_signed_terms.len(), 1);
        let outer = &body.cost_signed_terms[0];
        prop_assert_eq!(outer.signature.as_ref(), Some(&bound_signature(outer_index)));
        let mut current = outer.body.as_ref().unwrap();
        for row in 0..row_count {
            prop_assert!(current.cost_signed_terms.is_empty());
            prop_assert_eq!(current.receives.len(), 1);
            let receive = &current.receives[0];
            prop_assert_eq!(receive.bind_count, 1);
            prop_assert_eq!(receive.binds.len(), 1);
            let bind = &receive.binds[0];
            prop_assert_eq!(bind.free_count, 1);
            prop_assert_eq!(bind.source.as_ref(), Some(&bound(if row == 0 { outer_index } else { 0 })));
            prop_assert_eq!(bind.cost_signature.as_ref(), Some(&scoped_compound(outer_index + row)));
            current = receive.body.as_ref().unwrap();
        }
        prop_assert_eq!(current.cost_signed_terms.len(), 1);
        let final_signed = &current.cost_signed_terms[0];
        let final_signature = if transfer {
            CostSignature { value: Some(CostValue::Quote(bound(outer_index + row_count))) }
        } else {
            bound_signature(outer_index + row_count)
        };
        prop_assert_eq!(final_signed.signature.as_ref(), Some(&final_signature));
        assert_payloads(final_signed.body.as_ref().unwrap(), &[outer_index + row_count, row_count - 1, 0]);
    }
}
