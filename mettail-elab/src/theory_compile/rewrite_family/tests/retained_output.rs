use super::*;
use mettail_grammar_core::rewrite_family::binding_roles::BindingRole;
use mettail_grammar_core::rewrite_family::BindingOrigin;

pub(super) fn graph(name: &str, endpoint: &str) -> core::TheorySortV1 {
    core::TheorySortV1 {
        name: name.into(),
        kind: core::TheorySortKindV1::RewriteGraph {
            endpoint: endpoint.into(),
            rewrites: vec![],
        },
    }
}
pub(super) fn theory() -> core::TheoryCoreV1 {
    let mut theory = core::TheoryCoreV1::structural();
    theory.profile = core::TheoryProfileV1::Oslf;
    theory.sorts = vec![
        syntax("P"),
        syntax("N"),
        graph("R", "P"),
        graph("S", "P"),
        core::TheorySortV1 {
            name: "FnN".into(),
            kind: core::TheorySortKindV1::Function {
                domain: "N".into(),
                codomain: "P".into(),
                multiple: false,
            },
        },
        core::TheorySortV1 {
            name: "FnP".into(),
            kind: core::TheorySortKindV1::Function {
                domain: "P".into(),
                codomain: "P".into(),
                multiple: false,
            },
        },
        core::TheorySortV1 {
            name: "Ps".into(),
            kind: core::TheorySortKindV1::Collection {
                kind: core::CollectionKind::List,
                key: None,
                element: "P".into(),
            },
        },
    ];
    theory.constructors = vec![
        constructor("Pair", vec!["P".into(), "P".into()], "P"),
        constructor("New", vec!["FnN".into()], "P"),
        constructor("Lam", vec!["FnP".into()], "P"),
        constructor("Carry", vec!["Ps".into()], "P"),
        constructor("Value", vec!["R".into()], "P"),
    ];
    theory
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn retained_compilation_joins_original_rows_to_actual_arena_records(
        shape in 0usize..5, depth in 1usize..5, reverse in any::<bool>(), second in any::<bool>(),
        prior in 0usize..5, source_index in 0usize..4,
    ) {
        let graph=if second {"S"} else {"R"};
        let binders=if shape==2 || shape==3 {depth} else {0};
        let domain=if shape==2 {"P"} else {"N"};
        let ty=(0..binders).fold(text(graph),|ty,_|node("arrow",[text(domain),ty]));
        let arguments=(0..binders).map(|i|format!("x{i}")).collect::<Vec<_>>();
        let wrap=|mut body|match shape {
            0=>node("Pair",[body,text("q")]),
            1=>node("Pair",[text("q"),body]),
            4=>node("Carry",[node("coll",[list([body]),RhoValue::Nil])]),
            _=>{for name in arguments.iter().rev(){body=node(if shape==2 {"Lam"} else {"New"},[node("^",[text(name),body])]);}body},
        };
        let mut context=vec![typed("f",ty.clone()),typed("q",text("P")),typed("xs",text("Ps"))];
        if reverse {context.reverse();}
        let premise=node("forall",[text("xs"),text("__mettail_rewrite_0"),node("guard",[node("true",[])])]);
        let input=rule(context,wrap(projection("s","f",&arguments)),wrap(projection("t","f",&arguments)),(0..prior).map(|i|if i==0 {premise.clone()} else {node("guard",[node("true",[])])}).collect());
        let mut inputs=(0..source_index).map(|i|{
            let mut ordinary=rule(vec![typed("q",text("P"))],text("q"),text("q"),vec![]);
            let RhoValue::Map(values)=&mut ordinary else {unreachable!()};values.insert("name".into(),text(format!("Id{i}")));ordinary
        }).collect::<Vec<_>>();
        inputs.push(input.clone());let before=inputs.clone();let mut staged=theory();
        let output=compile_surface_rules_retained(&[],&inputs,&mut staged,true).unwrap();
        let row=&output.rewrites[source_index];
        prop_assert_eq!(row.source_index,source_index);prop_assert_eq!(row.original_premise_count,prior);
        prop_assert_eq!(row.bindings.len(),3);prop_assert_eq!(row.ordinary.len(),2);
        let index=if reverse {2} else {0};
        prop_assert_eq!(&row.bindings[index].prepared.binding.original_type,&ty);
        prop_assert_eq!(&row.bindings[index].role,&BindingRole::EndpointFamily{graph:Some(graph.to_owned())});
        prop_assert_eq!(row.bindings[index].uses.len(),2);
        for ordinary in &row.ordinary {
            let original=&row.bindings[ordinary.context_index].prepared.binding;
            let actual=&row.rule.arena.variables[ordinary.variable.0 as usize];
            prop_assert_eq!(&actual.name,&original.name);
            prop_assert_eq!(actual.context_index,Some(ordinary.normalized_context_index));
            prop_assert_eq!(row.rule.arena.variables.iter().find(|v|v.name==original.name).unwrap().id,ordinary.variable);
        }
        let plan=&row.plan.families[0];let family=&row.families[0];
        prop_assert_eq!(plan.graph.as_deref(),Some(graph));prop_assert_eq!(family.context_index,index);
        prop_assert_eq!(plan.arguments.len(),binders);
        prop_assert_eq!(plan.scope.iter().filter(|origin|matches!(origin,BindingOrigin::Context{..})).count(),2);
        prop_assert_eq!(&row.rule.arena.variables[family.source.0 as usize].name,&plan.source);
        prop_assert_eq!(&row.rule.arena.variables[family.target.0 as usize].name,&plan.target);
        prop_assert_eq!(family.premise_index,prior);
        prop_assert_eq!(family.premise,row.rule.arena.premise_roots[prior]);
        prop_assert_eq!(&family.transition,&row.rule.arena.premises[family.premise.0 as usize]);
        prop_assert_eq!(&family.transition.form,&core::TheoryPremiseFormV1::Transition{source:family.source,target:family.target});
        if prior>0 {prop_assert_ne!(family.premise.0 as usize,family.premise_index);}
        let mut control_context=row.ordinary.iter().map(|association|{
            let binding=&row.bindings[association.context_index].prepared;
            typed(&binding.binding.name,text(binding.value_sort.as_ref().unwrap()))
        }).collect::<Vec<_>>();
        control_context.push(typed("source",text("P")));
        let mut premises=(0..prior).map(|i|if i==0 {premise.clone()} else {node("guard",[node("true",[])])}).collect::<Vec<_>>();premises.push(node("~>",[text("source"),text("target")]));
        let control=rule(control_context,wrap(text("source")),wrap(text("target")),premises);
        let expected=compile(&control,&Signature::from_theory(&staged)).unwrap();
        prop_assert_eq!(without_names(row.rule.clone()),without_names(expected));
        prop_assert_eq!(inputs,before);prop_assert!(staged.rewrites.is_empty());
    }

    #[test]
    fn retained_batch_preserves_ordinary_graph_values_and_refuses_partial_publication(prefix in 0usize..5) {
        let ordinary=rule(vec![typed("r",text("R"))],node("Value",[text("r")]),node("Value",[text("r")]),vec![]);
        let mut selected=rule(vec![typed("f",text("S"))],projection("s","f",&[]),projection("t","f",&[]),vec![]);
        let RhoValue::Map(values)=&mut selected else {unreachable!()};values.insert("name".into(),text("Selected"));
        let mut inputs=vec![];
        for i in 0..prefix {let mut value=ordinary.clone();let RhoValue::Map(map)=&mut value else {unreachable!()};map.insert("name".into(),text(format!("Ordinary{i}")));inputs.push(value);}
        inputs.push(selected);let mut staged=theory();let before=staged.clone();
        let result=compile_surface_rules_retained(&[],&inputs,&mut staged,true).unwrap();
        for row in &result.rewrites[..prefix] {prop_assert!(row.plan.families.is_empty());prop_assert_eq!(&row.bindings[0].role,&BindingRole::OrdinaryValue);}
        prop_assert_eq!(result.rewrites[prefix].plan.families[0].graph.as_deref(),Some("S"));
        let error=compile_surface_rules(&[],&inputs,&mut staged).unwrap_err();
        prop_assert!(error.message.contains("cannot discard named family graph metadata"));prop_assert_eq!(&staged,&before);
        let RhoValue::Map(values)=inputs.last_mut().unwrap() else {unreachable!()};values.insert("right".into(),text("missing"));
        let original=inputs.clone();
        prop_assert!(compile_surface_rules_retained(&[],&inputs,&mut staged,true).is_err());
        prop_assert_eq!(inputs,original);prop_assert_eq!(staged,before);
    }

    #[test]
    fn retained_aliases_and_legacy_families_keep_call_types(depth in 0usize..5, alias in any::<bool>()) {
        for legacy in [false,true] {
            let mut staged=theory();
            staged.sorts.retain(|sort|sort.name!="S" && (!legacy || sort.name!="R"));
            staged.constructors.retain(|constructor|constructor.name!="Value");
            let endpoint=if alias || legacy {node("rewrite",[text("P")])} else {text("R")};
            let ty=(0..depth).fold(endpoint,|ty,_|node("arrow",[text("N"),ty]));
            let arguments=(0..depth).map(|i|format!("x{i}")).collect::<Vec<_>>();
            let wrap=|mut body|{for name in arguments.iter().rev(){body=node("New",[node("^",[text(name),body])]);}body};
            let input=rule(vec![typed("f",ty.clone())],wrap(projection("s","f",&arguments)),wrap(projection("t","f",&arguments)),vec![]);
            let output=compile_surface_rules_retained(&[],&[input.clone()],&mut staged,true).unwrap();
            let row=&output.rewrites[0];
            prop_assert_eq!(&row.bindings[0].prepared.binding.original_type,&ty);
            prop_assert_eq!(row.plan.families[0].graph.as_deref(),if legacy {None} else {Some("R")});
            prop_assert_eq!(row.bindings[0].prepared.binding.value_type.is_some(),!legacy);
            prop_assert_eq!(row.bindings[0].prepared.family_domains.len(),depth);
            if legacy {compile_surface_rules(&[],&[input],&mut staged).unwrap();prop_assert_eq!(staged.rewrites.len(),1);}
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn retained_family_order_is_independent_of_occurrence_order(reverse in any::<bool>(),prior in 0usize..6) {
        let mut context=vec![typed("f",text("R")),typed("g",text("S"))];
        if reverse {context.reverse();}
        let mut input=rule(context,node("Pair",[projection("s","g",&[]),projection("s","f",&[])]),node("Pair",[projection("t","g",&[]),projection("t","f",&[])]),vec![node("guard",[node("true",[])]);prior]);
        let output=compile_surface_rules_retained(&[],&[input.clone()],&mut theory(),true).unwrap();
        let row=&output.rewrites[0];
        prop_assert_eq!(row.families.len(),2);
        for (i,(plan,actual)) in row.plan.families.iter().zip(&row.families).enumerate() {
            let expected=if (i==0)==reverse {"S"} else {"R"};
            prop_assert_eq!(plan.graph.as_deref(),Some(expected));
            prop_assert_eq!(actual.context_index,i);
            prop_assert_eq!(actual.premise_index,prior+i);
            prop_assert_eq!(row.rule.arena.premise_roots[prior+i],actual.premise);
            prop_assert_eq!(&row.rule.arena.premises[actual.premise.0 as usize],&actual.transition);
        }
        let RhoValue::Map(values)=&mut input else {unreachable!()};
        values.insert("right".into(),node("Pair",[projection("t","f",&[]),projection("t","g",&[])]));
        prop_assert!(compile_surface_rules_retained(&[],&[input],&mut theory(),true).is_err());
    }
}

#[test]
fn legacy_publication_discards_new_sorts_after_late_refusal() {
    let named = rule(
        vec![typed("f", node("arrow", [text("N"), text("R")]))],
        node("New", [node("^", [text("x"), projection("s", "f", &["x".into()])])]),
        node("New", [node("^", [text("x"), projection("t", "f", &["x".into()])])]),
        vec![],
    );
    let mut authoritative = theory();
    let before = authoritative.clone();
    let error = compile_surface_rules(&[], &[named.clone()], &mut authoritative).unwrap_err();
    assert!(error
        .message
        .contains("cannot discard named family graph metadata"));
    assert_eq!(authoritative, before);
    let mut invalid = named.clone();
    let RhoValue::Map(map) = &mut invalid else {
        unreachable!()
    };
    map.insert("name".into(), text("Bad"));
    map.insert("right".into(), text("missing"));
    assert!(compile_surface_rules(&[], &[named, invalid], &mut authoritative).is_err());
    assert_eq!(authoritative, before);
}

#[test]
fn normalized_structural_legacy_endpoints_use_registered_sort_names() {
    for ty in [node("vec", [text("P")]), node("arrow", [text("N"), text("P")])] {
        let mut staged = theory();
        staged.sorts.retain(|s| s.name != "R" && s.name != "S");
        staged.constructors.retain(|c| c.name != "Value");
        let input = rule(
            vec![typed("f", node("rewrite", [ty]))],
            projection("s", "f", &[]),
            projection("t", "f", &[]),
            vec![],
        );
        let prepared =
            crate::schema::rule_context::prepare_rewrite_sorts(&input, "$.rule", &mut staged, true)
                .unwrap();
        let signature = Signature::from_theory(&staged);
        let output =
            super::super::normalize(&input, "$.rule", &signature, limits(), prepared, 0).unwrap();
        assert!(renormalize(&output.value, "$.rule", &signature, limits())
            .unwrap()
            .is_none());
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn retained_sort_preparation_preserves_registered_products_recursively(
        pathmap in any::<bool>(), alias in any::<bool>(), depth in 1usize..5, salt in any::<u16>(),
    ) {
        let mut staged=theory();
        staged.sorts.retain(|sort|sort.name!="S");
        let entry=format!("Entry{salt}");
        let kind=if pathmap {core::CollectionKind::PathMap} else {core::CollectionKind::Map};
        let map_name=if pathmap {"PathMap(N,R)"} else {"Map(N,R)"};
        staged.sorts.push(core::TheorySortV1{name:entry.clone(),kind:core::TheorySortKindV1::Product{factors:vec!["N".into(),"R".into()]}});
        staged.sorts.push(core::TheorySortV1{name:map_name.into(),kind:core::TheorySortKindV1::Collection{kind,key:Some("N".into()),element:entry.clone()}});
        let before=staged.clone();
        let mut ty=node(if pathmap {"pathmap"} else {"map"},[text("N"),if alias {node("rewrite",[text("P")])} else {text("R")}]);
        let mut expected=map_name.to_owned();
        for _ in 0..depth {ty=node("arrow",[text("N"),ty]);expected=format!("[N -> {expected}]");}
        let input=rule(vec![typed("value",ty.clone())],text("value"),text("value"),vec![]);
        let output=compile_surface_rules_retained(&[],&[input.clone()],&mut staged,true).unwrap();
        prop_assert_eq!(&staged.sorts[..before.sorts.len()],before.sorts.as_slice());
        prop_assert_eq!(staged.sorts.len(),before.sorts.len()+depth);
        let row=&output.rewrites[0];
        prop_assert_eq!(&row.bindings[0].prepared.binding.original_type,&ty);
        prop_assert_eq!(row.bindings[0].prepared.value_sort.as_deref(),Some(expected.as_str()));
        prop_assert_eq!(&row.rule.arena.variables[0].sort,&expected);
        prop_assert!(row.families.is_empty());
        for mutation in 0..4 {
            let mut invalid=before.clone();
            match mutation {
                0=>{let core::TheorySortKindV1::Product{factors}= &mut invalid.sorts.iter_mut().find(|s|s.name==entry).unwrap().kind else {unreachable!()};factors.reverse();},
                1=>{let core::TheorySortKindV1::Collection{kind,..}= &mut invalid.sorts.iter_mut().find(|s|s.name==map_name).unwrap().kind else {unreachable!()};*kind=if pathmap {core::CollectionKind::Map} else {core::CollectionKind::PathMap};},
                2=>{let core::TheorySortKindV1::Collection{key,..}= &mut invalid.sorts.iter_mut().find(|s|s.name==map_name).unwrap().kind else {unreachable!()};*key=Some("R".into());},
                _=>{invalid.sorts.iter_mut().find(|s|s.name==entry).unwrap().kind=core::TheorySortKindV1::Syntax{literal:None};},
            }
            let unchanged=invalid.clone();
            let error=compile_surface_rules(&[],&[input.clone()],&mut invalid).unwrap_err();
            prop_assert!(error.message.contains("inconsistent definitions"),"{error}");
            prop_assert_eq!(invalid,unchanged);
        }
    }

    #[test]
    fn retained_executable_types_refuse_multiplicity_without_publication(depth in 0usize..5) {
        let mut staged=theory();staged.sorts.retain(|sort|sort.name!="S");
        for mut ty in [
            node("multi",[text("P")]),
            node("arrow",[node("multi",[text("N")]),text("R")]),
            node("rewrite",[node("multi",[text("P")])]),
            node("arrow",[node("multi",[text("P")]),node("rewrite",[text("N")])]),
            node("vec",[node("multi",[node("rewrite",[text("P")])])]),
        ] {
            for _ in 0..depth {ty=node("arrow",[text("N"),ty]);}
            let input=rule(vec![typed("f",ty)],projection("s","f",&[]),projection("t","f",&[]),vec![]);
            let before=staged.clone();
            let error=compile_surface_rules(&[],&[input],&mut staged).unwrap_err();
            prop_assert!(error.message.contains("multi types are not executable"),"{error}");
            prop_assert_eq!(&staged,&before);
        }
    }
}
