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

fn ident(name: &str) -> Ident {
    Ident::new(name, Span::call_site())
}
fn var(name: &str) -> Pattern {
    Pattern::Term(PatternTerm::Var(ident(name)))
}
fn app(name: &str, args: Vec<Pattern>) -> Pattern {
    Pattern::Term(PatternTerm::Apply { constructor: ident(name), args })
}
fn collection(elements: Vec<Pattern>, rest: Option<&str>) -> Pattern {
    Pattern::Collection {
        coll_type: None,
        elements,
        rest: rest.map(ident),
    }
}
fn abstraction(name: &str, multi: bool, body: Pattern) -> Pattern {
    Pattern::Term(if multi {
        PatternTerm::MultiLambda {
            binders: vec![ident("unrelated"), ident(name)],
            body: Box::new(body),
        }
    } else {
        PatternTerm::Lambda {
            binder: ident(name),
            body: Box::new(body),
        }
    })
}
fn mapping(collection: Pattern, name: &str, body: Pattern) -> Pattern {
    Pattern::Map {
        collection: Box::new(collection),
        params: vec![ident("unrelated"), ident(name)],
        body: Box::new(body),
    }
}
fn fixture() -> LanguageDef {
    syn::parse_str("name: Reader, types {Proc}, terms { C . p:Proc |- \"c\" p : Proc; }").unwrap()
}
fn observe(
    left: &Pattern,
    right: &Pattern,
    name: &str,
    binding_type: BindingType<u32>,
    external: &[String],
) -> Result<(BindingRole<u32>, Vec<BindingUse>), String> {
    let language = fixture();
    let rules = language.terms.iter().map(Cow::Borrowed).collect::<Vec<_>>();
    let constructors = constructor_roster(&rules).unwrap();
    let registry = RewriteGraphRegistry::admit(&[], &[]).unwrap();
    let reader = Reader {
        language: &language,
        constructors: &constructors,
        registry: &registry,
    };
    let name = ident(name);
    let original = RuleContextType::Ordinary(TypeExpr::Base(ident("Original")));
    let declaration = BindingDeclaration {
        context_index: 17,
        name: &name,
        original_type: &original,
        binding_type,
    };
    let external = external.iter().map(|name| ident(name)).collect::<Vec<_>>();
    let mut rows = classify_rewrite_bindings(
        &reader,
        left,
        right,
        &[declaration],
        &external.iter().collect::<Vec<_>>(),
    )
    .map_err(|failure| format!("{failure:?}"))?;
    let row = rows.pop().unwrap();
    assert!(rows.is_empty());
    assert_eq!(row.declaration.context_index, 17);
    assert!(std::ptr::eq(row.declaration.name, &name));
    assert!(std::ptr::eq(row.declaration.original_type, &original));
    assert_eq!(row.declaration.binding_type, binding_type);
    Ok((row.role, row.uses))
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn binding_reader_all_ast_computation_payloads(salt in any::<u16>(), graph in any::<u32>()) {
        let name = format!("v{salt}");
        let forms = vec![
            (Pattern::Term(PatternTerm::Subst {term:Box::new(var(&name)), var:ident(&name), replacement:Box::new(var(&name))}), vec![(0,Some(0)),(1,None),(2,None)]),
            (Pattern::Term(PatternTerm::MultiSubst {scope:Box::new(var(&name)), replacements:vec![var(&name),var(&name)]}), vec![(1,None),(2,None),(3,None)]),
            (Pattern::Zip {first:Box::new(var(&name)),second:Box::new(var(&name))},vec![(1,None),(2,None)]),
        ];
        for (left, coordinates) in forms {
            let right = left.clone();
            let (_, uses) = observe(&left,&right,&name,BindingType::Ordinary,&[]).unwrap();
            let expected = [RewriteSide::Left,RewriteSide::Right].into_iter().flat_map(|side|
                coordinates.iter().map(move |&(position,payload)|use_at(side,position,payload,BindingUseKind::Value))
            ).collect::<Vec<_>>();
            prop_assert_eq!(uses,expected);
            prop_assert!(observe(&left,&right,&name,BindingType::NamedGraph(graph),&[]).is_err());
        }
        let left = Pattern::IndexedVec {collection:ident(&name),index:ident(&name),element:Box::new(var(&name))};
        let right = left.clone();
        let (role, uses) = observe(&left,&right,&name,BindingType::NamedGraph(graph),&[]).unwrap();
        prop_assert_eq!(role,BindingRole::OrdinaryValue);
        prop_assert_eq!(uses,vec![
            use_at(RewriteSide::Left,0,Some(0),BindingUseKind::Value),
            use_at(RewriteSide::Left,0,Some(1),BindingUseKind::Matched),
            use_at(RewriteSide::Left,1,None,BindingUseKind::Value),
            use_at(RewriteSide::Right,0,Some(0),BindingUseKind::Value),
            use_at(RewriteSide::Right,0,Some(1),BindingUseKind::Value),
            use_at(RewriteSide::Right,1,None,BindingUseKind::Value),
        ]);
        let indexed = Pattern::IndexedVec {collection:ident(&name),index:ident("position"),element:Box::new(var(&name))};
        prop_assert!(observe(&indexed,&right,&name,BindingType::NamedGraph(graph),&[]).is_err());
    }
}

#[test]
fn binding_reader_ast_bounds_and_constructor_namespace() {
    let language = fixture();
    let rules = language.terms.iter().map(Cow::Borrowed).collect::<Vec<_>>();
    let constructors = constructor_roster(&rules).unwrap();
    let registry = RewriteGraphRegistry::admit(&[], &[]).unwrap();
    let reader = Reader {
        language: &language,
        constructors: &constructors,
        registry: &registry,
    };
    let mapped = mapping(var("x"), "x", var("x"));
    assert_eq!(reader.child_binder_count(&mapped, 0), 0);
    assert_eq!(reader.child_binder_count(&mapped, 1), 2);
    assert_eq!(reader.child_binder_at(&mapped, 1, 0).unwrap().to_string(), "unrelated");
    assert_eq!(reader.child_binder_at(&mapped, 1, 1).unwrap().to_string(), "x");
    assert!(reader.child_binder_at(&mapped, 1, 2).is_none());
    assert!(reader.child_binder_at(&mapped, 2, 0).is_none());
    assert_eq!(reader.child_binder_count(&mapped, 2), 0);
    assert!(reader.child_binds(&mapped, 2).is_err());
    assert!(reader.payload_role(&mapped, 2).is_err());
    let left = var("C");
    let right = var("C");
    assert_eq!(
        observe(&left, &right, "C", BindingType::Ordinary, &[])
            .unwrap()
            .1,
        vec![
            use_at(RewriteSide::Left, 0, None, BindingUseKind::Application),
            use_at(RewriteSide::Right, 0, None, BindingUseKind::Application),
        ]
    );
}
