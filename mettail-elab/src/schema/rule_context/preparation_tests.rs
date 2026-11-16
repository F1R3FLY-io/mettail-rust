use super::*;
use mettail_grammar_core::rewrite_family::RewriteGraphDeclaration;
use proptest::prelude::*;

fn text(value: &str) -> RhoValue {
    RhoValue::String(value.into())
}
fn tagged(tag: &str, values: impl IntoIterator<Item = RhoValue>) -> RhoValue {
    RhoValue::List(std::iter::once(text(tag)).chain(values).collect())
}
fn alias(value: RhoValue) -> RhoValue {
    tagged("rewrite", [value])
}
fn entry(name: &str, ty: RhoValue) -> RhoValue {
    tagged("typed", [text(name), ty])
}
fn observation(ty: &TypeExpr) -> RhoValue {
    match ty {
        TypeExpr::Base(name) => text(name),
        TypeExpr::RewriteAlias(inner) => alias(observation(inner)),
        TypeExpr::Arrow(a, b) => tagged("arrow", [observation(a), observation(b)]),
        TypeExpr::Multi(inner) => tagged("multi", [observation(inner)]),
        TypeExpr::Collection(kind, key, value) => {
            let tag = match kind {
                mettail_grammar_core::CollectionKind::List => "vec",
                mettail_grammar_core::CollectionKind::Bag => "bag",
                mettail_grammar_core::CollectionKind::Set => "set",
                mettail_grammar_core::CollectionKind::Map => "map",
                mettail_grammar_core::CollectionKind::PathMap => "pathmap",
            };
            tagged(
                tag,
                std::iter::once(observation(key)).chain(value.iter().map(|v| observation(v))),
            )
        },
    }
}
fn types() -> impl Strategy<Value = (RhoValue, RhoValue, Option<&'static str>)> {
    prop::sample::select(vec![
        (text("P"), text("P"), None),
        (text("R"), text("R"), Some("R")),
        (alias(text("P")), text("R"), Some("R")),
        (alias(alias(text("P"))), text("S"), Some("S")),
    ])
    .prop_recursive(4, 40, 2, |inner| {
        prop_oneof![
            (prop::sample::select(vec!["multi", "vec", "bag", "set"]), inner.clone())
                .prop_map(|(tag, (a, b, _))| (tagged(tag, [a]), tagged(tag, [b]), None)),
            (inner.clone(), inner.clone()).prop_map(|((a, x, _), (b, y, g))| (
                tagged("arrow", [a, b]),
                tagged("arrow", [x, y]),
                g
            )),
            (prop::sample::select(vec!["map", "pathmap"]), inner.clone(), inner).prop_map(
                |(tag, (a, x, _), (b, y, _))| (tagged(tag, [a, b]), tagged(tag, [x, y]), None)
            ),
        ]
    })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn prepared_context_preserves_order_types_and_normalized_values(inputs in prop::collection::vec(types(),0..9),reverse in any::<bool>()) {
        let ordinary=["P","N"];
        let mut graphs=[RewriteGraphDeclaration{name:"R",endpoint:"P"},RewriteGraphDeclaration{name:"S",endpoint:"R"}];
        if reverse {graphs.reverse();}
        let registry=RewriteGraphRegistry::admit(&ordinary,&graphs).unwrap();
        let source=inputs.iter().enumerate().map(|(i,(ty,_,_))|entry(&format!("v{i}"),ty.clone())).collect::<Vec<_>>();
        let before=source.clone();
        let rows=prepare_rewrite_context(&source,true,&ordinary,&registry,"$.context").unwrap();
        prop_assert_eq!(rows.len(),source.len());
        let mut normalized=Vec::new();
        for (index,(row,(_,expected,graph))) in rows.iter().zip(&inputs).enumerate() {
            prop_assert_eq!(entry(&row.name,row.original_type.clone()),source[index].clone());
            prop_assert_eq!(row.context_index,index);
            prop_assert_eq!(row.value_type.as_ref().map(observation),Some(expected.clone()));
            prop_assert_eq!(&row.binding_type,&graph.map(|g|BindingType::NamedGraph(g.into())).unwrap_or(BindingType::Ordinary));
            prop_assert!(std::ptr::eq(row.declaration().original_type,&row.original_type));
            normalized.push(entry(&row.name,expected.clone()));
        }
        let repeated=prepare_rewrite_context(&normalized,true,&ordinary,&registry,"$.context").unwrap();
        for (a,b) in rows.iter().zip(&repeated) {
            prop_assert_eq!(a.value_type.as_ref().map(observation),b.value_type.as_ref().map(observation));
            prop_assert_eq!(&a.binding_type,&b.binding_type);
        }
        prop_assert_eq!(source,before);
    }

    #[test]
    fn prepared_context_alias_refusal_is_atomic(prefix in 0usize..8, reverse in any::<bool>()) {
        let ordinary=["P","N"];
        let mut graphs=[RewriteGraphDeclaration{name:"R",endpoint:"P"},RewriteGraphDeclaration{name:"S",endpoint:"P"}];
        if reverse {graphs.reverse();}
        let registry=RewriteGraphRegistry::admit(&ordinary,&graphs).unwrap();
        let explicit=prepare_rewrite_context(&[entry("r",text("R")),entry("s",text("S"))],true,&ordinary,&registry,"$.context").unwrap();
        prop_assert_eq!(&explicit[0].binding_type,&BindingType::NamedGraph("R".into()));
        prop_assert_eq!(&explicit[1].binding_type,&BindingType::NamedGraph("S".into()));
        for invalid in [alias(text("P")),tagged("arrow",[text("N"),alias(text("P"))]),tagged("vec",[alias(text("N"))]),alias(alias(text("N"))),tagged("vec",[alias(tagged("vec",[text("P")]))]),tagged("arrow",[alias(text("N")),text("R")]),text("Missing"),tagged("rewrite",[])] {
            let mut source=(0..prefix).map(|i|entry(&format!("v{i}"),text("R"))).collect::<Vec<_>>();
            source.push(entry("bad",invalid));
            let before=source.clone();
            prop_assert!(prepare_rewrite_context(&source,true,&ordinary,&registry,"$.context").is_err());
            prop_assert_eq!(source,before);
        }
    }

    #[test]
    fn prepared_context_keeps_legacy_descriptors_and_version_boundary(depth in 0usize..8, version3 in any::<bool>()) {
        let ordinary=["P","N"];
        let graphs=[RewriteGraphDeclaration{name:"R",endpoint:"P"}];
        let registry=RewriteGraphRegistry::admit(&ordinary,&graphs).unwrap();
        for result in [text("N"),tagged("vec",[text("P")]),tagged("arrow",[text("N"),text("P")]),tagged("pathmap",[text("N"),text("P")]),tagged("multi",[text("P")])] {
            let mut ty=alias(result);
            for i in 0..depth {ty=tagged("arrow",[if i%2==0 {text("N")} else {tagged("vec",[text("P")])},ty]);}
            let source=vec![entry("family",ty)];
            let rows=prepare_rewrite_context(&source,version3,&ordinary,&registry,"$.context").unwrap();
            prop_assert_eq!(entry(&rows[0].name,rows[0].original_type.clone()),source[0].clone());
            prop_assert!(rows[0].value_type.is_none());
            prop_assert_eq!(&rows[0].binding_type,&BindingType::LegacyFamily);
        }
        let source=vec![entry("f",alias(text("P"))),entry("g",text("R"))];
        let rows=prepare_rewrite_context(&source,false,&ordinary,&registry,"$.context").unwrap();
        prop_assert_eq!(&rows[0].binding_type,&BindingType::LegacyFamily);
        prop_assert_eq!(&rows[1].binding_type,&BindingType::Ordinary);
        prop_assert!(rows[0].value_type.is_none());
        prop_assert_eq!(rows[1].value_type.as_ref().map(observation),Some(text("R")));
        let nested=vec![entry("x",tagged("vec",[alias(text("P"))]))];
        prop_assert!(prepare_rewrite_context(&nested,false,&ordinary,&registry,"$.context").is_err());
    }
}

#[test]
fn prepared_context_rejects_malformed_entries_without_changing_sources() {
    let ordinary = ["P"];
    let registry = RewriteGraphRegistry::admit(&ordinary, &[]).unwrap();
    for invalid in [
        RhoValue::Nil,
        tagged("typed", []),
        tagged("typed", [text("x")]),
        tagged("other", [text("x"), text("P")]),
        entry("bad name", text("P")),
        tagged("typed", [text("x"), text("P"), text("P")]),
    ] {
        let source = vec![entry("good", text("P")), invalid];
        let before = source.clone();
        assert!(prepare_rewrite_context(&source, true, &ordinary, &registry, "$.context").is_err());
        assert_eq!(source, before);
    }
}
