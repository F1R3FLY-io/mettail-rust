use super::*;
use proptest::prelude::*;

fn function(depth: usize) -> TypeExpr {
    (0..=depth).fold(TypeExpr::Base("Proc".into()), |codomain, _| {
        TypeExpr::Arrow(Box::new(TypeExpr::Base("Name".into())), Box::new(codomain))
    })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn function_parameter_canonical_category_retains_complete_signature(depth in 0usize..6, id in 0u32..100) {
        let ty = function(depth);
        let categories = BTreeMap::from([("Proc".into(), core::CategoryId(id)), ("Name".into(), core::CategoryId(id + 1))]);
        let descriptor = descriptor_for_type(&ty, &categories, "$.test").unwrap();
        prop_assert!(matches!(descriptor, ParameterDescriptor::Category(category) if category == core::CategoryId(id)));
        let mut missing = categories.clone();
        missing.remove("Proc");
        prop_assert!(descriptor_for_type(&ty, &missing, "$.test").is_err());
        let mut theory = core::TheoryCoreV1::structural();
        let mut sorts = BTreeMap::new();
        for name in ["Proc", "Name"] {
            insert_theory_sort(name.into(), core::TheorySortKindV1::Syntax { literal: None }, &mut theory, &mut sorts).unwrap();
        }

        let selected = ensure_theory_sort(&ty, &mut theory, &mut sorts).unwrap();
        let mut current = selected.as_str();
        let mut layers = 0;
        while let Some(sort) = theory.sorts.iter().find(|sort| sort.name == current) {
            match &sort.kind {
                core::TheorySortKindV1::Function { domain, codomain, multiple } => {
                    prop_assert_eq!(domain, "Name"); prop_assert!(!multiple);
                    layers += 1; current = codomain;
                },
                _ => break,
            }
        }
        prop_assert_eq!(layers, depth + 1);
        prop_assert_eq!(current, "Proc");
        prop_assert!(matches!(ty, TypeExpr::Arrow(_, _)));
    }
}

#[test]
fn function_parameter_canonical_refuses_missing_and_structural_carriers() {
    assert!(descriptor_for_type(&function(1), &BTreeMap::new(), "$.test").is_err());
    let categories = BTreeMap::from([("Proc".into(), core::CategoryId(0))]);
    let invalid = TypeExpr::Arrow(
        Box::new(TypeExpr::Base("Proc".into())),
        Box::new(TypeExpr::Collection(
            core::CollectionKind::List,
            Box::new(TypeExpr::Base("Proc".into())),
            None,
        )),
    );
    assert!(descriptor_for_type(&invalid, &categories, "$.test").is_err());
}

#[test]
fn function_parameter_canonical_flat_collection_preserves_kind_and_element() {
    let categories = BTreeMap::from([("Proc".into(), core::CategoryId(0))]);
    for kind in [core::CollectionKind::List, core::CollectionKind::Bag, core::CollectionKind::Set] {
        let ty = TypeExpr::Collection(kind, Box::new(function(2)), None);
        assert!(
            matches!(descriptor_for_type(&ty, &categories, "$.test").unwrap(), ParameterDescriptor::Collection { key: None, element, kind: actual } if element == core::CategoryId(0) && actual == kind)
        );
    }
}

#[test]
fn function_parameter_canonical_lowering_retains_authored_arrow_and_constructor_sort() {
    let string = |s: &str| RhoValue::String(s.into());
    let arrow = RhoValue::List(vec![string("arrow"), string("Name"), string("Proc")]);
    let term = RhoValue::Map(BTreeMap::from([
        ("label".into(), string("Hold")),
        ("category".into(), string("Proc")),
        (
            "context".into(),
            RhoValue::List(vec![RhoValue::List(vec![string("param"), string("value"), arrow])]),
        ),
        (
            "syntax".into(),
            RhoValue::List(vec![
                RhoValue::List(vec![string("lit"), string("hold")]),
                string("value"),
            ]),
        ),
    ]));
    let value = RhoValue::Map(BTreeMap::from([
        ("mettail".into(), string("language/2")),
        ("name".into(), string("FunctionParameter")),
        ("types".into(), RhoValue::List(vec![string("Proc"), string("Name")])),
        ("terms".into(), RhoValue::List(vec![term])),
    ]));
    let schema = decode(&value).unwrap();
    let grammar = schema.lower().unwrap();
    let proc = grammar
        .categories
        .iter()
        .find(|category| category.name == "Proc")
        .unwrap()
        .id;
    assert!(
        matches!(&grammar.productions[0].syntax[1], core::SyntaxItem::Category { category, slot } if *category == proc && slot == "value")
    );
    let store = grammar.authored.as_ref().unwrap();
    let mut arrows = 0;
    for index in 0..store.len() {
        if let Some(core::AuthoredNode::Type(core::AuthoredType::Arrow { domain, codomain })) =
            store.get(index as u32)
        {
            assert_ne!(domain, codomain);
            arrows += 1;
        }
    }
    assert_eq!(arrows, 1);
    let mut theory = core::TheoryCoreV1::structural();
    schema.complete_theory_signature(&mut theory).unwrap();
    let constructor = theory
        .constructors
        .iter()
        .find(|constructor| constructor.name == "Hold")
        .unwrap();
    assert_eq!(constructor.domain.len(), 1);
    assert!(theory.sorts.iter().any(|sort| sort.name == constructor.domain[0] && matches!(&sort.kind, core::TheorySortKindV1::Function { domain, codomain, multiple: false } if domain == "Name" && codomain == "Proc")));
}

#[test]
fn function_parameter_canonical_preserves_nonfunction_container_lowering() {
    let nested = TypeExpr::Collection(
        core::CollectionKind::List,
        Box::new(TypeExpr::Collection(
            core::CollectionKind::Bag,
            Box::new(TypeExpr::Base("Proc".into())),
            None,
        )),
        None,
    );
    let categories = BTreeMap::from([("Proc".into(), core::CategoryId(0))]);
    assert!(
        matches!(descriptor_for_type(&nested, &categories, "$.test").unwrap(), ParameterDescriptor::Collection { element, kind: core::CollectionKind::List, .. } if element == core::CategoryId(0))
    );
    let scope = TypeExpr::Arrow(Box::new(TypeExpr::Base("Proc".into())), Box::new(nested));
    assert_eq!(
        arrow_categories(&scope, &categories, "$.test").unwrap(),
        (core::CategoryId(0), core::CategoryId(0))
    );
}
