use super::retained_output::theory;
use super::*;
use crate::theory_compile::source_registration::source_position;

pub(super) fn selected(mut raw: RhoValue, name: &str, owner: Option<&str>) -> RhoValue {
    let RhoValue::Map(fields) = &mut raw else {
        unreachable!()
    };
    fields.insert("name".into(), text(name));
    if let Some(owner) = owner {
        fields.insert("graph".into(), text(owner));
    }
    raw
}

pub(super) fn identity(name: &str, owner: Option<&str>) -> RhoValue {
    selected(rule(vec![typed("p", text("P"))], text("p"), text("p"), vec![]), name, owner)
}

fn with_prefix(count: usize) -> core::TheoryCoreV1 {
    let mut owner = theory();
    let inputs = (0..count)
        .map(|i| identity(&format!("Existing{i}"), Some("R")))
        .collect::<Vec<_>>();
    compile_surface_rules(&[], &inputs, &mut owner).unwrap();
    owner
}

pub(super) fn scoped(owner: &str, prior: usize) -> RhoValue {
    let wrap = |side| node("New", [node("^", [text("x"), projection(side, "f", &["x".into()])])]);
    let nested = node("forall", [text("xs"), text("element"), node("guard", [node("true", [])])]);
    selected(
        rule(
            vec![
                typed("f", node("arrow", [text("N"), text("R")])),
                typed("q", text("P")),
                typed("xs", text("Ps")),
            ],
            wrap("s"),
            wrap("t"),
            (0..prior)
                .map(|i| {
                    if i == 0 {
                        nested.clone()
                    } else {
                        node("guard", [node("true", [])])
                    }
                })
                .collect(),
        ),
        "Scope",
        Some(owner),
    )
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn source_registration_covers_exact_selected_occurrences(
        owners in prop::collection::vec(0u8..3, 0..12), offset in 0usize..6,
    ) {
        let mut owner = with_prefix(offset);
        let inputs = owners.iter().enumerate().map(|(i, value)| identity(&format!("Rule{i}"), match value {1=>Some("R"),2=>Some("S"),_=>None})).collect::<Vec<_>>();
        let original = inputs.clone(); let before = owner.clone();
        let batch = compile_surface_rules_retained(&[], &inputs, &mut owner, true).unwrap();
        let descriptors = batch.source_registrations(&inputs, &owner).unwrap();
        let expected = owners.iter().enumerate().filter(|(_, value)| **value != 0).collect::<Vec<_>>();
        prop_assert_eq!(descriptors.len(), expected.len());
        for (descriptor, (index, graph)) in descriptors.iter().zip(expected) {
            prop_assert!(std::ptr::eq(descriptor.owner, &owner));
            prop_assert!(std::ptr::eq(descriptor.compiled, &batch.rewrites[index]));
            prop_assert_eq!(descriptor.compiled.source_index, index);
            prop_assert_eq!(descriptor.compiled.source_rule_index as usize, offset + index);
            prop_assert_eq!(descriptor.graph.name.as_str(), if *graph == 1 {"R"} else {"S"});
            prop_assert_eq!(descriptor.compiled.rule.arena.variables.len(), 1);
            prop_assert_eq!(descriptor.compiled.rule.arena.variables[0].name.as_str(), "p");
        }
        let mut expected_owner = before.clone();
        expected_owner.constructors.extend(owners.iter().enumerate().filter_map(|(i, graph)| match graph {
            1 | 2 => Some(constructor(&format!("Rule{i}"), vec!["P".into()], if *graph == 1 {"R"} else {"S"})),
            _ => None,
        }));
        prop_assert_eq!(&owner, &expected_owner); prop_assert_eq!(&inputs, &original);
        let mut owner = before;
        compile_surface_rules(&[], &inputs, &mut owner).unwrap();
        for name in ["R", "S"] {
            let core::TheorySortKindV1::RewriteGraph{rewrites,..} = &owner.sorts.iter().find(|sort|sort.name==name).unwrap().kind else {unreachable!()};
            let mut expected = if name=="R" {(0..offset as u32).collect::<Vec<_>>()} else {vec![]};
            expected.extend(owners.iter().enumerate().filter_map(|(i, graph)| (*graph==if name=="R" {1} else {2}).then_some((offset+i) as u32)));
            prop_assert_eq!(rewrites, &expected);
        }
    }

    #[test]
    fn source_registration_borrows_complete_scoped_telescope_and_ordered_premises(
        prior in 3usize..7, offset in 0usize..5, second in any::<bool>(),
    ) {
        let mut owner = with_prefix(offset);
        let inputs = vec![scoped(if second {"S"} else {"R"}, prior)];
        let batch = compile_surface_rules_retained(&[], &inputs, &mut owner, true).unwrap();
        let registrations = batch.source_registrations(&inputs, &owner).unwrap();
        let row = registrations[0].compiled;
        prop_assert!(std::ptr::eq(row, &batch.rewrites[0]));
        prop_assert!(row.rule.arena.variables.len() > row.bindings.len());
        prop_assert!(row.rule.arena.variables.iter().any(|v|v.role==core::TheoryVariableRoleV1::Binder));
        prop_assert!(row.rule.arena.variables.iter().any(|v|v.role==core::TheoryVariableRoleV1::Quantified));
        prop_assert_eq!(row.bindings[0].prepared.value_sort.as_deref(), Some("[N -> R]"));
        prop_assert_eq!(row.rule.arena.premise_roots.len(), prior+1);
        let actual = &row.families[0];
        prop_assert_eq!(actual.premise, row.rule.arena.premise_roots[prior]);
        prop_assert_ne!(actual.premise.0 as usize, prior);
        prop_assert!(matches!(row.rule.arena.premises[row.rule.arena.premise_roots[0].0 as usize].form, core::TheoryPremiseFormV1::ForAll { .. }), "expected quantified premise");
        let duplicates = &row.rule.arena.premise_roots[1..prior];
        prop_assert!(duplicates.windows(2).all(|pair| pair[0] != pair[1]));
        for root in duplicates {
            prop_assert_eq!(&row.rule.arena.premises[root.0 as usize].form, &row.rule.arena.premises[duplicates[0].0 as usize].form);
        }
        prop_assert_eq!(actual.context_index, 0);
        prop_assert_eq!(row.ordinary[0].context_index, 1);
        prop_assert_eq!(row.ordinary[0].normalized_context_index, 0);
    }

    #[test]
    fn source_registration_preserves_legacy_families_under_named_graphs(
        structural in any::<bool>(), second in any::<bool>(), prior in 0usize..5,
    ) {
        let mut owner = theory();
        let (descriptor, sort) = if structural {(node("vec", [text("P")]), "List(P)")} else {(text("N"), "N")};
        if structural {owner.sorts.push(core::TheorySortV1{name:sort.into(),kind:core::TheorySortKindV1::Collection{kind:core::CollectionKind::List,key:None,element:"P".into()}});}
        owner.constructors.push(constructor("Wrap",vec![sort.into()],"P"));
        let input = selected(rule(vec![typed("f",node("rewrite",[descriptor]))],node("Wrap",[projection("s","f",&[])]),node("Wrap",[projection("t","f",&[])]),vec![node("guard",[node("true",[])]);prior]),"Legacy",Some(if second {"S"} else {"R"}));
        let before=owner.clone();
        let batch=compile_surface_rules_retained(&[],&[input.clone()],&mut owner,true).unwrap();
        let registrations=batch.source_registrations(&[input.clone()],&owner).unwrap();
        prop_assert_eq!(registrations.len(),1);
        let row=registrations[0].compiled;
        prop_assert_eq!(row.plan.families[0].graph.as_deref(),None);
        prop_assert_eq!(row.bindings[0].prepared.value_sort.as_deref(),None);
        prop_assert_eq!(row.bindings[0].prepared.family_result.as_deref(),Some(sort));
        prop_assert_eq!(row.rule.arena.variables[row.families[0].source.0 as usize].sort.as_str(),sort);
        let mut expected_owner=before.clone();
        expected_owner.constructors.push(constructor("Legacy",vec![],if second {"S"} else {"R"}));
        prop_assert_eq!(&owner,&expected_owner);
        let mut owner=before;
        compile_surface_rules(&[],&[input],&mut owner).unwrap();
        prop_assert_eq!(owner.rewrites.len(),1);
    }

    #[test]
    fn source_registration_refuses_changed_source_and_arena_associations(prior in 1usize..5, offset in 0usize..5) {
        for mutation in 0..24 {
            let mut owner=with_prefix(offset);let inputs=vec![scoped("S",prior)];
            let mut batch=compile_surface_rules_retained(&[],&inputs,&mut owner,true).unwrap();
            let row=&mut batch.rewrites[0];
            match mutation {
                0=>row.source_index+=1,
                1=>row.source_rule_index+=1,
                2=>row.graph=Some("R".into()),
                3=>row.rule.name.push('x'),
                4=>{row.ordinary.pop();},
                5=>row.ordinary[0].context_index=0,
                6=>row.ordinary[0].normalized_context_index+=1,
                7=>row.ordinary[0].variable=core::TheoryVariableId(u32::MAX),
                8=>row.bindings[0].prepared.binding.context_index+=1,
                9=>row.bindings[0].prepared.binding.original_type=text("P"),
                10=>{row.families.pop();},
                11=>row.families[0].context_index+=1,
                12=>row.families[0].source=row.families[0].target,
                13=>row.families[0].premise_index=0,
                14=>row.families[0].premise=row.rule.arena.premise_roots[0],
                15=>row.families[0].transition.form=core::TheoryPremiseFormV1::Transition{source:row.families[0].target,target:row.families[0].source},
                16=>row.plan.families[0].graph=Some("S".into()),
                17=>row.rule.arena.variables[row.ordinary[0].variable.0 as usize].sort="N".into(),
                18=>{row.rule.arena.premise_roots.pop();},
                19=>row.rule.right=core::TheoryTermId(u32::MAX),
                20=>row.rule.arena.terms[row.rule.right.0 as usize].sort="N".into(),
                21=>row.original_premise_count+=1,
                22=>batch.source_rewrite_start+=1,
                _=>{owner.sorts.retain(|sort|sort.name!="S");},
            }
            prop_assert!(batch.source_registrations(&inputs,&owner).is_err(),"mutation {}",mutation);
        }
    }

    #[test]
    fn source_registration_refuses_incomplete_or_reordered_batches(offset in 0usize..5) {
        let owner=with_prefix(offset);
        let inputs=vec![identity("First",Some("R")),identity("Second",None),identity("Third",Some("S"))];
        for mutation in 0..4 {
            let mut owner=owner.clone();
            let mut batch=compile_surface_rules_retained(&[],&inputs,&mut owner,true).unwrap();
            match mutation {0=>{batch.rewrites.pop();},1=>batch.rewrites.swap(0,2),2=>batch.rewrites[0].graph=None,_=>{
                let core::TheorySortKindV1::RewriteGraph{rewrites,..}=&mut owner.sorts.iter_mut().find(|s|s.name=="R").unwrap().kind else {unreachable!()};
                rewrites.push(offset as u32);
            }}
            prop_assert!(batch.source_registrations(&inputs,&owner).is_err());
        }
    }

    #[test]
    fn source_registration_refuses_invalid_headers_without_publication(offset in 0usize..5) {
        for (case, invalid) in [text("Missing"),text("N"),text(""),RhoValue::Integer(1),text("R")].into_iter().enumerate() {
            let mut owner=with_prefix(offset);let before=owner.clone();
            let mut last=if case==4 {selected(rule(vec![typed("n",text("N"))],text("n"),text("n"),vec![]),"Last",Some("R"))} else {identity("Last",Some("S"))};
            let RhoValue::Map(fields)=&mut last else {unreachable!()};fields.insert("graph".into(),invalid);
            let inputs=vec![identity("First",Some("R")),last];let original=inputs.clone();
            let failure=compile_surface_rules(&[],&inputs,&mut owner).unwrap_err();
            let expected=["unknown rewrite graph", "not a rewrite graph", "non-empty", "expected string", "both rewrite endpoints"];
            prop_assert!(failure.message.contains(expected[case]), "case {}: {}", case, failure.message);
            prop_assert_eq!(&owner,&before);prop_assert_eq!(&inputs,&original);
        }
    }

    #[test]
    fn source_registration_preserves_declared_collection_remainders(elements in 0usize..5) {
        let mut owner=theory();
        let mut context=(0..elements).map(|i|typed(&format!("p{i}"),text("P"))).collect::<Vec<_>>();context.push(typed("rest",text("Ps")));
        let pattern=node("coll",[list((0..elements).map(|i|text(format!("p{i}")))),text("rest")]);
        let input=selected(rule(context,node("Carry",[pattern.clone()]),node("Carry",[pattern]),vec![]),"Remainder",Some("R"));
        let batch=compile_surface_rules_retained(&[],&[input.clone()],&mut owner,true).unwrap();
        let rows=batch.source_registrations(&[input],&owner).unwrap();
        prop_assert_eq!(rows[0].compiled.rule.arena.variables.last().unwrap().role,core::TheoryVariableRoleV1::Remainder);
        prop_assert_eq!(rows[0].compiled.ordinary.len(),elements+1);
    }

    #[test]
    fn source_registration_positions_refuse_unrepresentable_offsets(base in any::<usize>(),index in any::<usize>()) {
        let wide=base as u128+index as u128;
        let result=source_position(base,index,"$.test");
        if wide<=u32::MAX as u128 {prop_assert_eq!(result.unwrap() as u128,wide);} else {prop_assert!(result.is_err());}
        prop_assert_eq!(source_position(u32::MAX as usize,0,"$.test").unwrap(),u32::MAX);
        prop_assert!(source_position(u32::MAX as usize,1,"$.test").is_err());
        prop_assert!(source_position(usize::MAX,1,"$.test").is_err());
    }
}
