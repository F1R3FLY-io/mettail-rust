use super::*;
use mettail_grammar_core::rewrite_family::binding_roles::*;
use proptest::prelude::*;

fn use_at(
    side: RewriteSide,
    occurrence: usize,
    payload: Option<usize>,
    kind: BindingUseKind,
) -> BindingUse {
    BindingUse {
        kind,
        location: BindingUseLocation::Pattern { side, occurrence, payload },
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn binding_reader_origins_and_coordinates(
        salt in any::<u16>(), graph in any::<u32>(), prefix in 0usize..6,
        count in 1usize..7, known in any::<bool>(),
    ) {
        let name = format!("v{salt}");
        let make = || collection((0..prefix).map(|_| var("unrelated")).chain(
            (0..count).map(|_| app(if known {"C"} else {"call"}, vec![var(&name)]))
        ).collect(), None);
        let left = make();
        let right = make();
        let external = vec![name.clone(), "unrelated".into(), name.clone()];
        let (_, actual) = observe(&left, &right, &name, BindingType::Ordinary, &external).unwrap();
        let mut expected = Vec::new();
        for side in [RewriteSide::Left, RewriteSide::Right] {
            for index in 0..count {
                let kind = if known && side == RewriteSide::Left {BindingUseKind::Matched} else {BindingUseKind::Value};
                expected.push(use_at(side, 2 + prefix + 2 * index, None, kind));
            }
        }
        expected.extend([0, 2].map(|index| BindingUse {kind: BindingUseKind::Value, location: BindingUseLocation::External(index)}));
        prop_assert_eq!(actual, expected);
        let named = observe(&left, &right, &name, BindingType::NamedGraph(graph), &external);
        if known { prop_assert_eq!(named.unwrap().0, BindingRole::OrdinaryValue); }
        else { prop_assert!(named.is_err()); }
        prop_assert!(observe(&left, &right, &name, BindingType::LegacyFamily, &external).is_err());
    }

    #[test]
    fn binding_reader_scope_is_local_to_the_body(
        salt in any::<u16>(), depth in 1usize..9, multi in any::<bool>(),
    ) {
        let name = format!("v{salt}");
        let mut body = var(&name);
        for _ in 0..depth { body = abstraction(&name, multi, body); }
        let left = collection(vec![var(&name), body, mapping(var(&name), &name, var(&name)), var(&name)], None);
        let right = var(&name);
        let (_, actual) = observe(&left, &right, &name, BindingType::Ordinary, &[]).unwrap();
        prop_assert_eq!(actual, vec![
            use_at(RewriteSide::Left, 1, None, BindingUseKind::Matched),
            use_at(RewriteSide::Left, 4 + depth, None, BindingUseKind::Value),
            use_at(RewriteSide::Left, 6 + depth, None, BindingUseKind::Matched),
            use_at(RewriteSide::Right, 0, None, BindingUseKind::Value),
        ]);
    }

    #[test]
    fn binding_reader_projection_roles_preserve_graph_and_call_arguments(
        salt in any::<u16>(), graph in any::<u32>(), arity in 0usize..7,
    ) {
        let name = format!("family{salt}");
        let projection = |selector: &str| app(selector, vec![app(&name, (0..arity).map(|_|var("arg")).collect())]);
        let left = projection("s");
        let right = projection("t");
        let (role, actual) = observe(&left, &right, &name, BindingType::NamedGraph(graph), &[]).unwrap();
        prop_assert_eq!(role, BindingRole::EndpointFamily {graph: Some(graph)});
        prop_assert_eq!(actual, vec![
            use_at(RewriteSide::Left, 1, None, BindingUseKind::SourceProjection),
            use_at(RewriteSide::Right, 1, None, BindingUseKind::TargetProjection),
        ]);
        prop_assert_eq!(observe(&left, &right, &name, BindingType::LegacyFamily, &[]).unwrap().0,
            BindingRole::EndpointFamily {graph: None});
        let (_, args) = observe(&left, &right, "arg", BindingType::Ordinary, &[]).unwrap();
        let expected = [RewriteSide::Left, RewriteSide::Right].into_iter().flat_map(|side|
            (0..arity).map(move |index|use_at(side, 2 + index, None, BindingUseKind::Value))
        ).collect::<Vec<_>>();
        prop_assert_eq!(args, expected);
        prop_assert!(observe(&left, &right, &name, BindingType::NamedGraph(graph), &[name.clone()]).is_err());
        prop_assert!(observe(&var("other"), &var("other"), &name, BindingType::NamedGraph(graph), &[]).is_err());
    }

    #[test]
    fn binding_reader_collection_payloads_and_computed_children(
        salt in any::<u16>(), graph in any::<u32>(), count in 0usize..7,
    ) {
        let name = format!("v{salt}");
        let left = collection((0..count).map(|_|var(&name)).collect(), Some(&name));
        let right = left.clone();
        let (role, actual) = observe(&left, &right, &name, BindingType::NamedGraph(graph), &[]).unwrap();
        prop_assert_eq!(role, BindingRole::OrdinaryValue);
        let expected = [RewriteSide::Left, RewriteSide::Right].into_iter().flat_map(|side| {
            let kind = if side == RewriteSide::Left {BindingUseKind::Matched} else {BindingUseKind::Value};
            std::iter::once(use_at(side, 0, Some(0), kind)).chain(
                (0..count).map(move |index|use_at(side, index + 1, None, kind)))
        }).collect::<Vec<_>>();
        prop_assert_eq!(actual, expected);
        let computed = app("call", vec![left]);
        prop_assert!(observe(&computed, &right, &name, BindingType::NamedGraph(graph), &[]).is_err());
        let (_, actual) = observe(&computed, &right, &name, BindingType::Ordinary, &[]).unwrap();
        prop_assert!(actual.iter().all(|item|item.kind == BindingUseKind::Value));
    }
}

fn var(name: &str) -> RhoValue {
    RhoValue::String(name.into())
}
fn app(name: &str, args: Vec<RhoValue>) -> RhoValue {
    RhoValue::List(std::iter::once(var(name)).chain(args).collect())
}
fn collection(elements: Vec<RhoValue>, rest: Option<&str>) -> RhoValue {
    app("coll", vec![RhoValue::List(elements), rest.map(var).unwrap_or(RhoValue::Nil)])
}
fn abstraction(name: &str, multi: bool, body: RhoValue) -> RhoValue {
    if multi {
        app("^*", vec![RhoValue::List(vec![var("unrelated"), var(name)]), body])
    } else {
        app("^", vec![var(name), body])
    }
}
fn mapping(collection: RhoValue, name: &str, body: RhoValue) -> RhoValue {
    app(
        "pmap",
        vec![collection, RhoValue::List(vec![var("unrelated"), var(name)]), body],
    )
}
fn fixture() -> Signature {
    let mut core = core::TheoryCoreV1::structural();
    core.constructors.push(core::TheoryConstructorV1 {
        name: "C".into(),
        domain: vec!["Proc".into()],
        codomain: "Proc".into(),
    });
    Signature::from_theory(&core)
}
fn observe(
    left: &RhoValue,
    right: &RhoValue,
    name: &str,
    binding_type: BindingType<u32>,
    external: &[String],
) -> Result<(BindingRole<u32>, Vec<BindingUse>), String> {
    let signature = fixture();
    let reader = Reader {
        signature: &signature,
        path: "$.reader",
        limits: core::TheoryCoreV1::structural().limits,
    };
    let original = app("arrow", vec![var("Name"), var("R")]);
    let declaration = BindingDeclaration {
        context_index: 17,
        name,
        original_type: &original,
        binding_type,
    };
    let mut rows = classify_rewrite_bindings(
        &reader,
        left,
        right,
        &[declaration],
        &external.iter().map(String::as_str).collect::<Vec<_>>(),
    )
    .map_err(|failure| format!("{failure:?}"))?;
    let row = rows.pop().unwrap();
    assert!(rows.is_empty());
    assert_eq!(row.declaration.context_index, 17);
    assert_eq!(row.declaration.name, name);
    assert!(std::ptr::eq(row.declaration.original_type, &original));
    assert_eq!(row.declaration.binding_type, binding_type);
    Ok((row.role, row.uses))
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn binding_reader_all_canonical_views(salt in any::<u16>(),graph in any::<u32>()) {
        let name=format!("v{salt}");
        let forms=vec![
            (app("eval",vec![var(&name),var(&name)]),vec![(1,None),(2,None)]),
            (app("eval",vec![var(&name),var(&name),var(&name)]),vec![(0,Some(0)),(1,None),(2,None)]),
            (app("pzip",vec![var(&name),var(&name)]),vec![(1,None),(2,None)]),
        ];
        for (left,coordinates) in forms {
            let right=left.clone();
            let (_,uses)=observe(&left,&right,&name,BindingType::Ordinary,&[]).unwrap();
            let expected=[RewriteSide::Left,RewriteSide::Right].into_iter().flat_map(|side|
                coordinates.iter().map(move |&(position,payload)|use_at(side,position,payload,BindingUseKind::Value))
            ).collect::<Vec<_>>();
            prop_assert_eq!(uses,expected);
            prop_assert!(observe(&left,&right,&name,BindingType::NamedGraph(graph),&[]).is_err());
        }
        let product=app("product",vec![var(&name),var(&name)]);
        let (_,uses)=observe(&product,&var("other"),&name,BindingType::NamedGraph(graph),&[]).unwrap();
        prop_assert_eq!(uses,vec![use_at(RewriteSide::Left,1,None,BindingUseKind::Matched),use_at(RewriteSide::Left,2,None,BindingUseKind::Matched)]);
        let typed=app("coll_typed",vec![var("Proc"),RhoValue::List(vec![var(&name)]),var(&name),RhoValue::Nil]);
        let (_,uses)=observe(&typed,&var("other"),&name,BindingType::NamedGraph(graph),&[]).unwrap();
        prop_assert_eq!(uses,vec![use_at(RewriteSide::Left,0,Some(0),BindingUseKind::Matched),use_at(RewriteSide::Left,1,None,BindingUseKind::Matched)]);
        let literal=app("lit",vec![var(&name),var(&name)]);
        prop_assert!(observe(&literal,&literal,&name,BindingType::Ordinary,&[]).unwrap().1.is_empty());
    }
}

#[test]
fn binding_reader_canonical_bounds_and_constructor_namespace() {
    let signature = fixture();
    let reader = Reader {
        signature: &signature,
        path: "$.reader",
        limits: core::TheoryCoreV1::structural().limits,
    };
    let mapped = mapping(var("x"), "x", var("x"));
    assert_eq!(reader.child_binder_count(&mapped, 0), 0);
    assert_eq!(reader.child_binder_count(&mapped, 1), 2);
    assert_eq!(reader.child_binder_at(&mapped, 1, 0), Some("unrelated"));
    assert_eq!(reader.child_binder_at(&mapped, 1, 1), Some("x"));
    assert!(reader.child_binder_at(&mapped, 1, 2).is_none());
    assert!(reader.child_binder_at(&mapped, 2, 0).is_none());
    assert_eq!(reader.child_binder_count(&mapped, 2), 0);
    assert!(reader.child_binds(&mapped, 2).is_err());
    assert!(reader.payload_role(&mapped, 2).is_err());
    assert_eq!(
        observe(&var("C"), &var("C"), "C", BindingType::Ordinary, &[])
            .unwrap()
            .1,
        vec![
            use_at(RewriteSide::Left, 0, None, BindingUseKind::Matched),
            use_at(RewriteSide::Right, 0, None, BindingUseKind::Value),
        ]
    );
}

#[test]
fn binding_reader_canonical_late_malformed_nodes_refuse_atomically() {
    let bad = vec![
        RhoValue::List(vec![]),
        app("^", vec![var("x")]),
        app("^", vec![RhoValue::Nil, var("x")]),
        app("^*", vec![RhoValue::List(vec![RhoValue::Nil]), var("x")]),
        app("coll", vec![RhoValue::List(vec![]), RhoValue::List(vec![])]),
        app("coll_typed", vec![]),
        app("lit", vec![]),
        app("eval", vec![var("x")]),
        app("eval", vec![var("x"), RhoValue::Nil, var("x")]),
        app("pmap", vec![var("x"), RhoValue::List(vec![RhoValue::Nil]), var("x")]),
        app("pmap", vec![var("x"), RhoValue::Nil, var("x")]),
        app("pzip", vec![]),
    ];
    for invalid in bad {
        let left = collection(vec![var("x"), invalid], None);
        let before = left.clone();
        assert!(observe(&left, &var("x"), "x", BindingType::Ordinary, &[]).is_err());
        assert_eq!(left, before);
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn prepared_context_drives_existing_classifier(salt in any::<u16>(),prefix in 0usize..6,legacy in any::<bool>(),reverse in any::<bool>()) {
        use crate::schema::rule_context::prepare_rewrite_context;
        use mettail_grammar_core::rewrite_family::{RewriteGraphDeclaration,RewriteGraphRegistry};
        let ordinary=["P","N"];
        let graph=format!("Graph{salt}");
        let graphs=if legacy {vec![]} else {vec![RewriteGraphDeclaration{name:&graph,endpoint:"P"}]};
        let registry=RewriteGraphRegistry::admit(&ordinary,&graphs).unwrap();
        let mut source=(0..prefix).map(|i|app("typed",vec![var(&format!("v{i}")),var("P")])).collect::<Vec<_>>();
        source.push(app("typed",vec![var("f"),app("arrow",vec![var("N"),app("rewrite",vec![var("P")])])]));
        if reverse {source.reverse();}
        let before=source.clone();
        let prepared=prepare_rewrite_context(&source,true,&ordinary,&registry,"$.context").unwrap();
        let declarations=prepared.iter().map(|row|row.declaration()).collect::<Vec<_>>();
        let signature=fixture();
        let reader=Reader{signature:&signature,path:"$.reader",limits:core::TheoryCoreV1::structural().limits};
        let left=app("C",vec![app("s",vec![app("f",vec![var("x")])])]);
        let right=app("C",vec![app("t",vec![app("f",vec![var("x")])])]);
        let rows=classify_rewrite_bindings(&reader,&left,&right,&declarations,&[]).unwrap();
        let index=if reverse {0} else {prefix};
        prop_assert_eq!(rows[index].role,BindingRole::EndpointFamily{graph:if legacy {None} else {Some(graph.as_str())}});
        prop_assert_eq!(rows[index].declaration.context_index,index);
        prop_assert!(std::ptr::eq(rows[index].declaration.original_type,&prepared[index].original_type));
        prop_assert_eq!(rows[index].uses.len(),2);
        prop_assert!(classify_rewrite_bindings(&reader,&left,&right,&declarations,&["f"]).is_err());
        let escape=app("C",vec![var("f")]);
        prop_assert!(classify_rewrite_bindings(&reader,&left,&escape,&declarations,&[]).is_err());
        let matched=classify_rewrite_bindings(&reader,&escape,&right,&declarations,&["f"]);
        if legacy {prop_assert!(matched.is_err());}
        else {prop_assert_eq!(matched.unwrap()[index].role,BindingRole::OrdinaryValue);}
        prop_assert_eq!(source,before);
    }
}
