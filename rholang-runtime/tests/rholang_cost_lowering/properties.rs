use super::*;
use mettail_languages::rholang::{CostSig, CostStackChain};
use models::rhoapi::{CostSignature, CostSignatureCompound, CostSignedTerm, CostStack, Par};
use models::rust::rholang::sorter::cost_accounting_sorter::sort_signature;
use models::rust::utils::new_gint_par;
use std::sync::Arc;

fn principal(value: u8) -> CostSignature {
    CostSignature {
        value: Some(CostValue::Ground(
            new_gstring_par(format!("principal{value}"), Vec::new(), false).encode_to_vec(),
        )),
    }
}

fn atom(kind: u8, value: u8) -> (String, CostSignature) {
    let process = new_gint_par(i64::from(value), Vec::new(), false);
    match kind {
        0 => (format!("principal{value}"), principal(value)),
        1 => (format!("@({value})"), CostSignature { value: Some(CostValue::Name(process)) }),
        _ => (format!("#({value})"), CostSignature { value: Some(CostValue::Quote(process)) }),
    }
}

fn chain_source(values: &[u8]) -> String {
    values
        .iter()
        .rev()
        .fold("()".to_owned(), |tail, head| format!("principal{head} :: {tail}"))
}

fn chain_wire(values: &[u8]) -> CostStack {
    CostStack {
        cells: values.iter().map(|v| principal(*v)).collect(),
        parallel_tail: Vec::new(),
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(16))]

    #[test]
    fn generated_signed_compounds_preserve_complete_canonical_wire(atoms in prop::collection::vec((0u8..3, 0u8..16), 1..6)) {
        let authored = atoms.iter().map(|(kind,value)| atom(*kind,*value)).collect::<Vec<_>>();
        let signature = sort_signature(&CostSignature {
            value: Some(CostValue::Compound(CostSignatureCompound {
                elements: authored.iter().map(|(_,wire)| wire.clone()).collect(),
            })),
        }).term;
        let source_signature = authored.iter().map(|(source,_)| format!("({source})")).collect::<Vec<_>>().join(" (*) ");
        let source = format!("{{% Nil %}}[{source_signature}]");
        let actual = lower(&source).expect("closed generated signature");
        let mut expected = Par::default();
        expected.cost_signed_terms.push(CostSignedTerm { body: Some(Par::default()), signature: Some(signature) });
        prop_assert_eq!(actual.encode_to_vec(), expected.encode_to_vec());
    }

    #[test]
    fn generated_stack_cells_keep_occurrences_and_one_shared_tail(
        prefix in prop::collection::vec(0u8..8, 1..5),
        left in prop::collection::vec(0u8..8, 1..4),
        right in prop::collection::vec(0u8..8, 1..4),
    ) {
        let source = prefix.iter().rev().fold(
            format!("({} | {})", chain_source(&left), chain_source(&right)),
            |tail, head| format!("principal{head} :: {tail}"),
        );
        let mut expected = Par::default();
        expected.cost_stacks.push(CostStack {
            cells: prefix.iter().map(|v| principal(*v)).collect(),
            parallel_tail: vec![chain_wire(&left), chain_wire(&right)],
        });
        let actual = lower(&source).expect("generated shared prefix");
        prop_assert_eq!(actual.encode_to_vec(), expected.encode_to_vec());
        prop_assert!(actual.sends.is_empty());
        let prefix_source = prefix.iter().map(|v| format!("principal{v} :: ")).collect::<String>();
        let independent = format!("{prefix_source}{} | {prefix_source}{}", chain_source(&left), chain_source(&right));
        let actual_independent = lower(&independent).expect("independent authored branches");
        let independent_count = actual_independent.cost_stacks.iter().flat_map(|s| std::iter::once(s).chain(s.parallel_tail.iter())).map(|s| s.cells.len()).sum::<usize>();
        prop_assert_eq!(independent_count, 2 * prefix.len() + left.len() + right.len());
        for source in [
            format!("(principal{} -o principal{}) :: ()", prefix[0], left[0]),
            format!("{{% Nil %}}[principal{} -o principal{}]", prefix[0], left[0]),
        ] {
            prop_assert!(matches!(lower(&source), Err(RholangAstLowerError::UnfundableCostSignature)));
        }
    }
}

#[test]
fn deep_direct_cost_ast_lowers_and_drops_on_a_small_stack() {
    std::thread::Builder::new().stack_size(256 * 1024).spawn(|| {
        let leaf = Arc::new(CostSig::CostSigHash(Arc::new(Proc::PZero)));
        let mut signature = Arc::clone(&leaf);
        for _ in 0..4096 {
            signature = Arc::new(CostSig::CostSigGroup(signature));
        }
        let mut tail = Arc::new(CostStackChain::CostStackChainEmpty);
        for _ in 0..4096 {
            tail = Arc::new(CostStackChain::CostStackChainCons(Arc::clone(&leaf), tail));
        }
        let source = Proc::PCostStackCons(signature, tail);
        let mut lowered = lower_rholang_proc(&source).expect("deep cost worklist");
        assert!(lowered.sends.is_empty());
        assert_eq!(lowered.cost_stacks.len(), 1);
        let stack = lowered.cost_stacks.pop().unwrap();
        assert_eq!(stack.cells.len(), 4097);
        assert!(stack.parallel_tail.is_empty());
        for signature in &stack.cells {
            assert!(matches!(signature.value.as_ref(), Some(CostValue::Quote(body)) if body == &Par::default()));
        }
        drop(source);
    }).expect("small cost stack thread").join().expect("iterative cost traversal and cleanup");
}
