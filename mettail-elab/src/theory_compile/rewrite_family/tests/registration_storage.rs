use super::retained_output::theory;
use super::source_registration::{identity, scoped as retained_scoped, selected};
use super::*;

fn scoped(owner: &str, prior: usize) -> RhoValue {
    let mut input = retained_scoped(owner, prior);
    let RhoValue::Map(fields) = &mut input else {
        unreachable!()
    };
    for key in ["left", "right"] {
        let body = fields.remove(key).unwrap();
        fields.insert(
            key.into(),
            node("Pair", [text("q"), node("Pair", [body, node("Carry", [text("xs")])])]),
        );
    }
    input
}

fn language(theory: core::TheoryCoreV1) -> core::LanguageCoreV1 {
    let mut grammar = core::GrammarCoreV1::new("Registration");
    for (index, name) in ["P", "N"].into_iter().enumerate() {
        grammar.categories.push(core::Category {
            id: core::CategoryId(index as u32),
            name: name.into(),
            carrier: core::Carrier::Dynamic,
            primary: index == 0,
            admits_variables: true,
            scalar: None,
        });
    }
    core::LanguageCoreV1 {
        abi: core::LANGUAGE_CORE_ABI_CURRENT,
        grammar,
        theory,
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn stored_registration_keeps_original_order_and_exact_call_positions(reverse in any::<bool>(), prior in 1usize..5) {
        let mut owner=theory();
        let prefix=owner.constructors.clone();
        let mut input=scoped("S",prior);
        if reverse { let RhoValue::Map(fields)=&mut input else {unreachable!()}; let RhoValue::List(context)=fields.get_mut("context").unwrap() else {unreachable!()};context.reverse(); }
        compile_surface_rules(&[], &[input], &mut owner).unwrap();
        prop_assert_eq!(&owner.constructors[..prefix.len()],prefix.as_slice());
        let registration=&owner.rewrite_registrations[0];
        prop_assert_eq!(registration.constructor as usize,prefix.len());
        let expected=if reverse {vec!["Ps","P","[N -> R]"]} else {vec!["[N -> R]","P","Ps"]};
        prop_assert_eq!(owner.constructors.last().unwrap().domain.iter().map(String::as_str).collect::<Vec<_>>(),expected);
        for (index,row) in registration.context.iter().enumerate() {
            prop_assert_eq!(row.context_index as usize,index);
            prop_assert_eq!(row.call_index,Some(index as u32));
        }
        let family=&registration.context[if reverse {2} else {0}];
        let core::TheoryRewriteBindingV1::Family{source,target,premise_index,premise,plan,..}=&family.binding else {return Err(TestCaseError::fail("family lost"));};
        prop_assert_eq!(*premise_index as usize,prior);
        prop_assert_eq!(*premise,owner.rewrites[0].arena.premise_roots[prior]);
        prop_assert_eq!(&owner.rewrites[0].arena.variables[source.0 as usize].name,&plan.source);
        prop_assert_eq!(&owner.rewrites[0].arena.variables[target.0 as usize].name,&plan.target);
        let core=language(owner);prop_assert!(core.validate().is_ok(),"{:?}",core.validate());
        let encoded=crate::core_value::language_core_to_value(&core).unwrap();
        let decoded=crate::canonical::value_to_language_core(&encoded).unwrap();
        prop_assert_eq!(decoded,core);
    }

    #[test]
    fn legacy_registration_keeps_premise_without_a_value_slot(prior in 0usize..5, reverse in any::<bool>()) {
        let mut owner=theory(); owner.constructors.push(constructor("Wrap",vec!["N".into()],"P"));
        let mut context=vec![typed("q",text("P")),typed("f",node("rewrite",[text("N")]))];if reverse {context.reverse();}
        let side=|which|node("Pair",[text("q"),node("Wrap",[projection(which,"f",&[])])]);
        let raw=selected(rule(context,side("s"),side("t"),vec![node("guard",[node("true",[])]);prior]),"Legacy",Some("R"));
        compile_surface_rules(&[],&[raw],&mut owner).unwrap();
        let row=&owner.rewrite_registrations[0];
        prop_assert_eq!(&owner.constructors[row.constructor as usize].domain,&vec!["P".to_string()]);
        let family=&row.context[usize::from(!reverse)];
        prop_assert_eq!(family.call_index,None);prop_assert_eq!(&family.value_sort,&None);
        let core::TheoryRewriteBindingV1::Family{premise_index,plan,..}=&family.binding else {return Err(TestCaseError::fail("legacy premise lost"));};
        prop_assert_eq!(*premise_index as usize,prior);prop_assert_eq!(&plan.graph,&None);
        let core=language(owner);prop_assert!(core.validate().is_ok(),"{:?}",core.validate());
    }

    #[test]
    fn registration_refuses_changed_constructor_context_and_premise_associations(prior in 1usize..5) {
        let mut owner=theory();compile_surface_rules(&[],&[scoped("R",prior)],&mut owner).unwrap();
        let original=language(owner);prop_assert!(original.validate().is_ok(),"{:?}",original.validate());
        for mutation in 0..16 {
            let mut invalid=original.clone();let row=&mut invalid.theory.rewrite_registrations[0];
            match mutation {
                0=>row.constructor=0,1=>row.source=9,2=>row.graph="S".into(),
                3=>row.original_premise_count+=1,4=>{row.context.pop();},5=>row.context.swap(0,1),
                6=>row.context[0].call_index=None,7=>row.context[1].call_index=Some(0),
                8=>row.context[0].value_sort=Some("R".into()),9=>row.context[1].name="wrong".into(),
                10=>invalid.theory.constructors[row.constructor as usize].domain.reverse(),
                11=>invalid.theory.constructors[row.constructor as usize].codomain="S".into(),
                12=>{let core::TheoryRewriteBindingV1::Family{premise,..}=&mut row.context[0].binding else {unreachable!()};premise.0=0;},
                13=>{let core::TheoryRewriteBindingV1::Family{target,source,..}=&mut row.context[0].binding else {unreachable!()};*target=*source;},
                14=>{let core::TheoryRewriteBindingV1::Family{domains,..}=&mut row.context[0].binding else {unreachable!()};domains.clear();},
                _=>invalid.theory.rewrite_registrations.clear(),
            }
            prop_assert!(invalid.validate().is_err(),"mutation {}",mutation);
        }
    }

    #[test]
    fn original_occurrences_survive_projection_normalization(width in 16usize..48) {
        let mut owner=theory();
        let arguments=(0..width).map(|i|format!("q{i}")).collect::<Vec<_>>();
        let function=(0..width).fold(text("R"),|result,_|node("arrow",[text("P"),result]));
        let mut context=vec![typed("f",function),typed("g",text("R"))];
        context.extend(arguments.iter().map(|name|typed(name,text("P"))));
        let side=|which|node("Pair",[projection(which,"f",&arguments),projection(which,"g",&[])]);
        let raw=selected(rule(context,side("s"),side("t"),vec![]),"Wide",Some("R"));
        compile_surface_rules(&[],&[raw],&mut owner).unwrap();
        owner.limits.max_term_nodes=owner.rewrites[0].arena.terms.len() as u32;
        let core::TheoryRewriteBindingV1::Family{plan,..}=&owner.rewrite_registrations[0].context[1].binding else {unreachable!()};
        let core::rewrite_family::RewriteFamilyLocation::Pattern{occurrence,..}=&plan.source_location else {unreachable!()};
        prop_assert!(*occurrence>owner.limits.max_term_nodes as usize);
        let core=language(owner);prop_assert!(core.validate().is_ok(),"{:?}",core.validate());
        let encoded=crate::core_value::language_core_to_value(&core).unwrap();
        prop_assert_eq!(crate::canonical::value_to_language_core(&encoded).unwrap(),core);
    }

    #[test]
    fn constructor_collision_and_late_failure_publish_nothing(salt in any::<u16>()) {
        let mut owner=theory();let name=format!("Collision{salt}");
        owner.constructors.push(constructor(&name,vec![],"P"));let original=owner.clone();
        prop_assert!(compile_surface_rules(&[],&[identity(&name,Some("R"))],&mut owner).is_err());
        prop_assert_eq!(&owner,&original);
        let invalid=selected(rule(vec![],text("missing"),text("missing"),vec![]),"Bad",Some("S"));
        prop_assert!(compile_surface_rules(&[],&[identity("Reserved",Some("R")),invalid],&mut owner).is_err());
        prop_assert_eq!(&owner,&original);
    }
}
