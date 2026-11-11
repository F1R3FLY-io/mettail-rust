#![cfg(feature = "dovetail-codegen")]
#![allow(non_local_definitions)]

#[path = "definitions/function_readback.rs"]
mod function_readback;

use function_readback::{
    FunctionReadbackLanguage, FunctionReadbackTerm, FunctionReadbackTermInner, Proc,
};
use mettail_runtime::{Binder, FreeVar, OrdVar, Scope, Var};
use proptest::prelude::*;
use std::sync::Arc;

fn var(name: &FreeVar<String>) -> Proc {
    Proc::PVar(OrdVar(Var::Free(name.clone())))
}

fn rebuilt(value: Proc) -> Proc {
    let input = FunctionReadbackTerm(FunctionReadbackTermInner::Proc(value));
    let output = FunctionReadbackLanguage::__mettail_dovetail_structural_roundtrip(&input, 4096)
        .unwrap_or_else(|error| {
            panic!("complete stored function must reconstruct: {input:?}: {error}")
        });
    let output = output
        .as_any()
        .downcast_ref::<FunctionReadbackTerm>()
        .unwrap();
    let FunctionReadbackTermInner::Proc(value) = &output.0 else {
        panic!("root category changed")
    };
    let FunctionReadbackTermInner::Proc(original) = &input.0 else {
        panic!("input category changed")
    };
    assert!(
        mettail_runtime::BoundTerm::<String>::term_eq(original, value),
        "stored binding structure changed: {input:?} -> {output:?}",
    );
    value.clone()
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn function_field_readback_preserves_complete_applications(bits in prop::collection::vec(any::<bool>(), 0..9)) {
        let arguments: Vec<_> = bits.iter().map(|bit| if *bit { Proc::One } else { Proc::Zero }).collect();
        let free = FreeVar::fresh_named("function");
        let apply = Proc::ApplyProc(Arc::new(var(&free)), Arc::new(Proc::One));
        let many = Proc::MApplyProc(Arc::new(var(&free)), arguments.clone());
        for stored in [apply, many] {
            rebuilt(Proc::Hold(Arc::new(stored.clone())));
            rebuilt(Proc::Nested(Arc::new(stored.clone())));
            rebuilt(Proc::Maybe(Some(Arc::new(stored))));
        }
        rebuilt(Proc::Maybe(None));
    }

    #[test]
    fn function_field_readback_retains_nested_scopes_and_outer_references(depth in 1usize..5, width in 0usize..5) {
        let captured = FreeVar::fresh_named("captured");
        let outer = FreeVar::fresh_named("outer");
        let mut body = Proc::Pair(Arc::new(var(&captured)), Arc::new(var(&outer)));
        for _ in 0..depth {
            let inner = FreeVar::fresh_named("inner");
            body = Proc::LamProc(Scope::new(Binder(inner), Arc::new(body)));
        }
        let nested = Proc::LamProc(Scope::new(Binder(outer), Arc::new(body)));
        rebuilt(Proc::Hold(Arc::new(nested)));
        let binders: Vec<_> = (0..width).map(|_| Binder(FreeVar::fresh_named("slot"))).collect();
        let body = binders.iter().fold(var(&captured), |body, binder|
            Proc::Pair(Arc::new(body), Arc::new(var(&binder.0))));
        rebuilt(Proc::Hold(Arc::new(Proc::MLamProc(Scope::new(binders, Arc::new(body))))));
    }
}

#[test]
fn function_field_readback_distinguishes_empty_repeated_and_reordered_vectors() {
    let free = FreeVar::fresh_named("function");
    for arguments in [
        vec![],
        vec![Proc::Zero, Proc::Zero],
        vec![Proc::One, Proc::Zero],
        vec![Proc::Zero, Proc::One],
    ] {
        let output = rebuilt(Proc::Hold(Arc::new(Proc::MApplyProc(
            Arc::new(var(&free)),
            arguments.clone(),
        ))));
        let Proc::Hold(value) = &output else {
            panic!("function field changed")
        };
        let Proc::MApplyProc(_, observed) = value.as_ref() else {
            panic!("application storage changed")
        };
        assert_eq!(format!("{observed:?}"), format!("{arguments:?}"));
    }
}
