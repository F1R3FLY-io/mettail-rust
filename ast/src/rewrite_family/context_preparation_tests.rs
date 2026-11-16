use super::*;
use mettail_grammar_core::rewrite_family::binding_roles::{classify_rewrite_bindings, BindingRole};
use mettail_grammar_core::rewrite_family::RewriteGraphDeclaration;
use proptest::prelude::*;

fn ident(name: &str) -> Ident {
    Ident::new(name, Span::call_site())
}
fn parameter(name: &str, ty: &str) -> TypedParam {
    TypedParam {
        name: ident(name),
        ty: syn::parse_str(ty)
            .unwrap_or_else(|cause| panic!("invalid generated context type {ty}: {cause}")),
    }
}
fn same_original(actual: &TypedParam, expected: &TypedParam) {
    assert_eq!(actual.name, expected.name);
    match (&actual.ty, &expected.ty) {
        (RuleContextType::Ordinary(a), RuleContextType::Ordinary(b)) => assert_eq!(a, b),
        (
            RuleContextType::RewriteFamily { domains: a, result: x },
            RuleContextType::RewriteFamily { domains: b, result: y },
        ) => {
            assert_eq!(a, b);
            assert_eq!(x, y);
        },
        _ => panic!("original context type changed"),
    }
}
fn types() -> impl Strategy<Value = (String, String, Option<&'static str>)> {
    prop::sample::select(vec![
        ("P".into(), "P".into(), None),
        ("R".into(), "R".into(), Some("R")),
        ("Rewrite(P)".into(), "R".into(), Some("R")),
        ("Rewrite(Rewrite(P))".into(), "S".into(), Some("S")),
    ])
    .prop_recursive(4, 40, 2, |inner| {
        prop_oneof![
            (
                prop::sample::select(vec!["Vec", "HashBag", "HashSet", "PathMap"]),
                inner.clone()
            )
                .prop_map(|(tag, (a, b, _))| (
                    format!("{tag}({a})"),
                    format!("{tag}({b})"),
                    None
                )),
            inner
                .clone()
                .prop_map(|(a, b, _)| (format!("Vec({a})*"), format!("Vec({b})*"), None)),
            (inner.clone(), inner.clone()).prop_map(|((a, x, _), (b, y, graph))| (
                format!("[{a} -> {b}]"),
                format!("[{x} -> {y}]"),
                graph
            )),
            (inner.clone(), inner).prop_map(|((a, x, _), (b, y, _))| (
                format!("HashMap({a}, {b})"),
                format!("HashMap({x}, {y})"),
                None
            )),
        ]
    })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn prepared_context_preserves_order_types_and_normalized_values(
        inputs in prop::collection::vec(types(), 0..9), reverse in any::<bool>(),
    ) {
        let ordinary=["P", "N"];
        let mut graphs=[RewriteGraphDeclaration{name:"R",endpoint:"P"},RewriteGraphDeclaration{name:"S",endpoint:"R"}];
        if reverse {graphs.reverse();}
        let registry=RewriteGraphRegistry::admit(&ordinary,&graphs).unwrap();
        let source=inputs.iter().enumerate().map(|(i,(ty,_,_))|parameter(&format!("v{i}"),ty)).collect::<Vec<_>>();
        let before=source.clone();
        let prepared=prepare_rewrite_context(&source,&registry).unwrap();
        prop_assert_eq!(prepared.len(),source.len());
        let mut normalized=Vec::new();
        for (index,(row,(_,expected,graph))) in prepared.iter().zip(&inputs).enumerate() {
            same_original(&row.original,&before[index]);
            same_original(&source[index],&before[index]);
            prop_assert_eq!(row.context_index,index);
            prop_assert_eq!(row.value_type.as_ref(),Some(&syn::parse_str::<TypeExpr>(expected).unwrap()));
            prop_assert_eq!(&row.binding_type,&graph.map(|g|BindingType::NamedGraph(g.to_owned())).unwrap_or(BindingType::Ordinary));
            let declaration=row.declaration();
            prop_assert!(std::ptr::eq(declaration.original_type,&row.original.ty));
            normalized.push(TypedParam{name:row.original.name.clone(),ty:RuleContextType::Ordinary(row.value_type.clone().unwrap())});
        }
        let repeated=prepare_rewrite_context(&normalized,&registry).unwrap();
        for (a,b) in prepared.iter().zip(&repeated) {
            prop_assert_eq!(&a.value_type,&b.value_type);
            prop_assert_eq!(&a.binding_type,&b.binding_type);
        }
    }

    #[test]
    fn prepared_context_alias_refusal_is_atomic(prefix in 0usize..8, reverse in any::<bool>()) {
        let ordinary=["P","N"];
        let mut graphs=[RewriteGraphDeclaration{name:"R",endpoint:"P"},RewriteGraphDeclaration{name:"S",endpoint:"P"}];
        if reverse {graphs.reverse();}
        let registry=RewriteGraphRegistry::admit(&ordinary,&graphs).unwrap();
        let explicit=prepare_rewrite_context(&[parameter("r","R"),parameter("s","S")],&registry).unwrap();
        prop_assert_eq!(&explicit[0].binding_type,&BindingType::NamedGraph("R".into()));
        prop_assert_eq!(&explicit[1].binding_type,&BindingType::NamedGraph("S".into()));
        for invalid in ["Rewrite(P)","[N -> Rewrite(P)]","Vec(Rewrite(N))","Rewrite(Rewrite(N))","Vec(Rewrite(Vec(P)))","[Rewrite(N) -> R]"] {
            let mut source=(0..prefix).map(|i|parameter(&format!("v{i}"),"R")).collect::<Vec<_>>();
            source.push(parameter("bad",invalid));
            let before=source.clone();
            prop_assert!(prepare_rewrite_context(&source,&registry).is_err());
            for (a,b) in source.iter().zip(&before) {same_original(a,b);}
        }
    }

    #[test]
    fn prepared_context_keeps_legacy_descriptors_and_opaque_metadata(depth in 0usize..8, salt in any::<u16>()) {
        let ordinary=["P","N"];
        let graphs=[RewriteGraphDeclaration{name:"R",endpoint:"P"}];
        let registry=RewriteGraphRegistry::admit(&ordinary,&graphs).unwrap();
        for result in ["N","Vec(P)","[N -> P]","PathMap(P)","P*"] {
            let mut ty=format!("Rewrite({result})");
            for i in 0..depth {ty=format!("[{} -> {ty}]",if i%2==0 {"N"} else {"Vec(P)"});}
            let source=vec![parameter("family",&ty)];
            let prepared=prepare_rewrite_context(&source,&registry).unwrap();
            same_original(&prepared[0].original,&source[0]);
            prop_assert!(prepared[0].value_type.is_none());
            prop_assert_eq!(&prepared[0].binding_type,&BindingType::LegacyFamily);
        }
        let source=vec![TypedParam{name:ident("value"),ty:RuleContextType::Ordinary(TypeExpr::Refined{
            var:ident(&format!("x{salt}")),base:Box::new(syn::parse_str("PathMap(Rewrite(P))").unwrap()),predicate_repr:format!("predicate{salt}"),
        })}];
        let prepared=prepare_rewrite_context(&source,&registry).unwrap();
        same_original(&prepared[0].original,&source[0]);
        prop_assert_eq!(&prepared[0].binding_type,&BindingType::Ordinary);
        prop_assert_eq!(prepared[0].value_type.as_ref(),Some(&TypeExpr::Refined{
            var:ident(&format!("x{salt}")),base:Box::new(syn::parse_str("PathMap(R)").unwrap()),predicate_repr:format!("predicate{salt}"),
        }));
    }

    #[test]
    fn prepared_context_drives_existing_classifier(salt in any::<u16>(), prefix in 0usize..6, legacy in any::<bool>(), reverse in any::<bool>()) {
        let ordinary=["P","N"];
        let graph=format!("Graph{salt}");
        let graphs=if legacy {vec![]} else {vec![RewriteGraphDeclaration{name:&graph,endpoint:"P"}]};
        let registry=RewriteGraphRegistry::admit(&ordinary,&graphs).unwrap();
        let mut context=(0..prefix).map(|i|parameter(&format!("v{i}"),"P")).collect::<Vec<_>>();
        context.push(parameter("f","[N -> Rewrite(P)]"));
        if reverse {context.reverse();}
        let prepared=prepare_rewrite_context(&context,&registry).unwrap();
        let declarations=prepared.iter().map(PreparedRewriteBinding::declaration).collect::<Vec<_>>();
        let language:syn::Result<LanguageDef>=syn::parse_str("name: Prepared, types {P N}, terms { C . p:P |- \"c\" p : P; }");
        let language=language.unwrap();
        let rules=language.terms.iter().map(Cow::Borrowed).collect::<Vec<_>>();
        let constructors=constructor_roster(&rules).unwrap();
        let reader=Reader{language:&language,constructors:&constructors,registry:&registry};
        let left:Pattern=crate::language::parse_rewrite_fragment("X . |- (C (s (f x))) ~> (C (t (f x)));").unwrap().remove(0).left;
        let right:Pattern=crate::language::parse_rewrite_fragment("X . |- (C (s (f x))) ~> (C (t (f x)));").unwrap().remove(0).right;
        let rows=classify_rewrite_bindings(&reader,&left,&right,&declarations,&[]).unwrap();
        let index=if reverse {0} else {prefix};
        prop_assert_eq!(rows[index].role,BindingRole::EndpointFamily{graph:if legacy {None} else {Some(graph.as_str())}});
        prop_assert_eq!(rows[index].declaration.context_index,index);
        prop_assert!(std::ptr::eq(rows[index].declaration.original_type,&prepared[index].original.ty));
        prop_assert_eq!(rows[index].uses.len(),2);
        let external=ident("f");
        prop_assert!(classify_rewrite_bindings(&reader,&left,&right,&declarations,&[&external]).is_err());
        let escape:Pattern=crate::language::parse_rewrite_fragment("X . |- (C f) ~> (C f);").unwrap().remove(0).left;
        prop_assert!(classify_rewrite_bindings(&reader,&left,&escape,&declarations,&[]).is_err());
        let matched=classify_rewrite_bindings(&reader,&escape,&right,&declarations,&[&external]);
        if legacy {prop_assert!(matched.is_err());}
        else {prop_assert_eq!(matched.unwrap()[index].role,BindingRole::OrdinaryValue);}
        for (row,original) in prepared.iter().zip(&context) {same_original(&row.original,original);}
    }
}
