use super::*;
use crate::rholang_ast::constructed_value::ConstructedValue;
use mettail_elab::ast::{Builder, TheoryDecl, TheoryExpr};
use mettail_elab::canonical::RhoValue;
use mettail_elab::wire::{decode_ddl_value, ParsedDdl};
use mettail_languages::rholang::source_profile::RholangSourceProfile;
use mettail_languages::rholang::{lex_dag, source_constructor, SourceConstructor, SourceProfile};
use mettail_prattail::automata::TokenKind;
use mettail_rholang_codegen::DynamicReflectionError;
use proptest::prelude::*;
use prost::Message;

const SCALAR_NAMES: &[&str] = &[
    "i8", "i16", "i32", "i64", "i128", "isize", "u8", "u16", "u32", "u64", "u128", "usize",
    "BigInt", "BigRat", "Fixed", "f32", "f64", "Bytes", "bool", "str", "String",
];

fn root(body: &DdlTheoryExpr) -> DdlRoot<'_> {
    DdlRoot::Theory {
        name: "CarrierTheory",
        parameters: &[],
        body,
    }
}

fn decoded(body: &DdlTheoryExpr) -> TheoryDecl {
    let wire: RhoValue = DdlLowerPlan::try_build(root(body), &mut |_, _| Ok(()))
        .unwrap()
        .try_finish_with(Vec::new(), &mut |_, _| Ok(()))
        .unwrap();
    let ParsedDdl::Theory(theory) = decode_ddl_value(wire).unwrap() else {
        panic!("expected theory wire");
    };
    theory
}

fn rows(theory: TheoryDecl) -> Vec<(String, bool, Option<String>)> {
    let TheoryExpr::Build { builder: Builder::Types(entries), .. } = theory.body else {
        panic!("expected Types builder");
    };
    entries
        .into_iter()
        .map(|entry| (entry.cat, entry.admits_variables, entry.carrier))
        .collect()
}

fn check_rows(prefix: &str, carriers: &[(&str, bool)]) {
    let expected: Vec<_> = carriers
        .iter()
        .enumerate()
        .map(|(index, (carrier, admits))| {
            (format!("{prefix}{index}"), *admits, Some((*carrier).to_owned()))
        })
        .collect();
    let declarations = expected
        .iter()
        .map(|(name, admits, carrier)| {
            let marker = if *admits { "" } else { "noadmit " };
            format!("{marker}{name} = {};", carrier.as_deref().unwrap())
        })
        .collect::<Vec<_>>()
        .join(" ");
    let source = format!("Types {{ {declarations} }}");
    let body = DdlTheoryExpr::parse_via_wpda(&source)
        .unwrap_or_else(|error| panic!("{source}: {error:?}"));
    assert_eq!(rows(decoded(&body)), expected);
    let standalone =
        mettail_elab::parse::parse_theory(&format!("Theory CarrierTheory() {{ {source} }}"))
            .unwrap();
    assert_eq!(rows(standalone), expected);
    let original = DdlLowerPlan::build(root(&body)).finish(Vec::new()).unwrap();
    let checked: ConstructedValue = DdlLowerPlan::try_build(root(&body), &mut |_, _| Ok(()))
        .unwrap()
        .try_finish_with(Vec::new(), &mut |_, _| Ok(()))
        .unwrap();
    assert_eq!(checked.par.encode_to_vec(), original.encode_to_vec());
    assert!(checked.par.locally_free.is_empty());
    assert!(!checked.par.connective_used);
}

#[test]
fn every_scalar_carrier_spelling_has_exact_generated_lowering() {
    for admits in [false, true] {
        let carriers: Vec<_> = SCALAR_NAMES.iter().map(|name| (*name, admits)).collect();
        check_rows("Scalar", &carriers);
    }
}

#[test]
fn carrier_keywords_preserve_host_reservation_and_source_admission() {
    for keyword in ["str", "bool"] {
        let dag = lex_dag(keyword).unwrap();
        assert_eq!(dag.nodes[0].edges[0].kind, TokenKind::Fixed(keyword.into()));
        assert!(!dag.nodes[0]
            .edges
            .iter()
            .any(|edge| edge.kind == TokenKind::Ident));
        assert!(Proc::parse_via_wpda(keyword).is_err());
        let parsed = DdlCarrier::parse_via_wpda(keyword).unwrap();
        assert_eq!(carrier_spelling(&parsed), keyword);
    }
    assert!(matches!(Proc::parse_via_wpda("str(Nil)").unwrap(), Proc::ToStr(_)));
    assert!(matches!(DdlCarrier::parse_via_wpda("str").unwrap(), DdlCarrier::DdlCarrierStr));
    assert!(matches!(
        DdlCarrier::parse_via_wpda("bool").unwrap(),
        DdlCarrier::DdlCarrierBool
    ));
    assert!(
        matches!(&DdlCarrier::parse_via_wpda("String").unwrap(), DdlCarrier::DdlCarrierIdent(name) if name == "String")
    );
    let fields = RholangSourceProfile
        .fields(SourceConstructor::DdlCarrier(source_constructor::DdlCarrier::DdlCarrierStr));
    assert!(fields.is_some_and(|fields| fields.is_empty()));
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(16))]

    #[test]
    fn generated_carrier_rows_preserve_names_flags_order_and_exact_wire(
        prefix in "Carrier[A-Za-z0-9_]{0,8}",
        carriers in prop::collection::vec((prop::sample::select(SCALAR_NAMES), any::<bool>()), 1..5),
    ) {
        check_rows(&prefix, &carriers);
    }

    #[test]
    fn unknown_carrier_names_still_fail_canonical_admission(name in "UnknownNative[A-Za-z0-9_]{1,8}") {
        let source = format!("Types {{ noadmit Value = {name}; }} Terms {{ Mark . |- \"mark\" : Value; }}");
        let body = DdlTheoryExpr::parse_via_wpda(&source).unwrap();
        let error = mettail_elab::elaborate_theory_ast(decoded(&body)).unwrap_err();
        prop_assert!(error.msg.contains("unknown carrier"), "{}", error.msg);
    }

    #[test]
    fn carrier_lowering_refuses_every_failed_reservation_without_a_prefix(
        category in "Carrier[A-Za-z0-9_]{0,8}",
        admits in any::<bool>(),
    ) {
        let marker = if admits { "" } else { "noadmit " };
        let body = DdlTheoryExpr::parse_via_wpda(&format!("Types {{ {marker}{category} = str; }}")).unwrap();
        let mut events = Vec::new();
        let mut record = |work, bytes| { events.push((work, bytes)); Ok(()) };
        let result = DdlLowerPlan::try_build(root(&body), &mut record).unwrap()
            .try_finish(Vec::new(), &mut record).unwrap();
        prop_assert!(result.locally_free.is_empty() && !result.connective_used);
        for cut in 0..events.len() {
            let mut seen = Vec::new();
            let mut reserve = |work, bytes| {
                let index = seen.len();
                seen.push((work, bytes));
                if index == cut { Err(RholangAstLowerError::Preparation(DynamicReflectionError::Cancelled)) }
                else { Ok(()) }
            };
            let result = DdlLowerPlan::try_build(root(&body), &mut reserve)
                .and_then(|plan| plan.try_finish(Vec::new(), &mut reserve));
            prop_assert_eq!(result.err(), Some(RholangAstLowerError::Preparation(DynamicReflectionError::Cancelled)));
            prop_assert_eq!(seen.as_slice(), &events[..=cut]);
        }
    }
}
