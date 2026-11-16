use super::*;
use crate::identity::{language_definition_fingerprint, premises_identity, rewrite_identity};
use crate::language::parse_rewrite_fragment;
use mettail_grammar_core::rewrite_family::BindingOrigin;
use proptest::prelude::*;

fn language(graphs: &str, rules: &str) -> LanguageDef {
    syn::parse_str(&format!(
        "name: Retained, types {{Name; Proc}} terms {{
        Pair . a:Proc, b:Proc |- a \"|\" b : Proc;
        New . ^x.p:[Name -> Proc] |- \"new\" x p : Proc;
        Lam . ^x.p:[Proc -> Proc] |- \"lam\" x p : Proc;
        Carry . xs:Vec(Proc) |- \"carry\" xs : Proc;
        Value . r:R |- \"value\" r : Proc;
    }} {graphs} rewrites {{ {rules} }}"
    ))
    .unwrap()
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn retained_outputs_preserve_scoped_plans_and_match_ordinary_controls(
        shape in 0usize..5, depth in 1usize..5, reverse in any::<bool>(), second in any::<bool>(),
        prior in 0usize..5, source_index in 0usize..4,
    ) {
        let graph=if second {"S"} else {"R"};
        let domain=if shape==2 {"Proc"} else {"Name"};
        let binders=if shape==2 || shape==3 {depth} else {0};
        let mut ty=graph.to_owned();
        for _ in 0..binders {ty=format!("[{domain} -> {ty}]");}
        let args=(0..binders).map(|i|format!("x{i}")).collect::<Vec<_>>().join(" ");
        let projection=|side|if binders==0 {format!("({side} f)")} else {format!("({side} (f {args}))")};
        let wrap=|mut body:String| {
            match shape {
                0=>format!("(Pair {body} q)"),
                1=>format!("(Pair q {body})"),
                4=>format!("(Carry {{{body}}})"),
                _=>{for i in (0..binders).rev() {body=format!("({} ^x{i}.{body})",if shape==2 {"Lam"} else {"New"});} body},
            }
        };
        let context=if reverse {format!("q:Proc, f:{ty}")} else {format!("f:{ty}, q:Proc")};
        let mut source=language("rewrites R(Proc) {} rewrites S(Proc) {}",&format!("Step . {context} |- {} ~> {};",wrap(projection("s")),wrap(projection("t"))));
        source.rewrites[0].premises=(0..prior).map(|_|Premise::BehavioralGuard(BehavioralPred::Top)).collect();
        let before=language_definition_fingerprint(&source);
        for i in 0..source_index {
            let mut rule=parse_rewrite_fragment(&format!("Id{i} . q:Proc |- q ~> q;")).unwrap().remove(0);
            rule.name=Ident::new(&format!("Id{i}"),Span::call_site());
            source.rewrites.insert(i,rule);
        }
        let source_before=language_definition_fingerprint(&source);
        let output=normalize_rewrite_family_rules(&source).unwrap();
        let row=&output[source_index];
        prop_assert_eq!(row.source_index,source_index);
        prop_assert_eq!(row.original_premise_count,prior);
        prop_assert_eq!(row.bindings.len(),2);
        let index=usize::from(reverse);
        let family=&row.plan.families[0];
        prop_assert_eq!(family.context_index,index);
        prop_assert_eq!(family.graph.as_deref(),Some(graph));
        prop_assert_eq!(&row.bindings[index].role,&BindingRole::EndpointFamily{graph:Some(graph.to_owned())});
        prop_assert_eq!(row.bindings[index].prepared.context_index,index);
        prop_assert_eq!(row.bindings[index].prepared.original.name.to_string(),"f");
        prop_assert_eq!(row.bindings[index].uses.len(),2);
        prop_assert_eq!(family.arguments.len(),binders);
        prop_assert_eq!(family.scope.first(),Some(&BindingOrigin::Context{context_index:1-index}));
        prop_assert_eq!(&family.scope[1..],family.arguments.as_slice());
        let expected_path=match shape {0=>vec![0],1=>vec![1],4=>vec![0,0],_=>vec![0;2*binders]};
        for (location,side) in [(&family.source_location,RewriteSide::Left),(&family.target_location,RewriteSide::Right)] {
            let RewriteFamilyLocation::Pattern {side:actual,path,..}=location else {panic!("projection must retain a pattern location")};
            prop_assert_eq!(*actual,side);prop_assert_eq!(path,&expected_path);
        }
        let mut control=parse_rewrite_fragment(&format!("Step . q:Proc, {}:Proc, | {} ~> {} |- {} ~> {};",family.source,family.source,family.target,wrap(family.source.clone()),wrap(family.target.clone()))).unwrap().remove(0);
        for i in 0..prior {control.premises.insert(i,Premise::BehavioralGuard(BehavioralPred::Top));}
        prop_assert_eq!(rewrite_identity(&row.rule),rewrite_identity(&control));
        prop_assert_eq!(premises_identity(&row.rule.premises[..prior]),premises_identity(&source.rewrites[source_index].premises));
        prop_assert_eq!(language_definition_fingerprint(&source),source_before);
        let mut original=source.clone();original.rewrites.drain(..source_index);
        prop_assert_eq!(language_definition_fingerprint(&original),before);
    }

    #[test]
    fn retained_outputs_keep_matched_graph_values_and_refuse_lossy_batches(prefix in 0usize..5, reverse in any::<bool>()) {
        let mut source=language("rewrites R(Proc) {}", "Ordinary . r:R |- (Value r) ~> (Value r); Step . f:R |- (Pair (s f) (s g)) ~> (Pair (t f) (t g));");
        source.rewrites[1].type_context.push(TypedParam{name:Ident::new("g",Span::call_site()),ty:syn::parse_str("R").unwrap()});
        if reverse {source.rewrites[1].type_context.reverse();}
        for i in 0..prefix {source.rewrites.insert(i,parse_rewrite_fragment(&format!("Id{i} . q:Proc |- q ~> q;")).unwrap().remove(0));}
        let before=language_definition_fingerprint(&source);
        let rows=normalize_rewrite_family_rules(&source).unwrap();
        prop_assert!(rows[prefix].plan.families.is_empty());
        prop_assert_eq!(&rows[prefix].bindings[0].role,&BindingRole::OrdinaryValue);
        prop_assert_eq!(rows[prefix+1].plan.families.len(),2);
        for (i,family) in rows[prefix+1].plan.families.iter().enumerate() {prop_assert_eq!(family.context_index,i);}
        let error=normalize_rewrite_families(&mut source).unwrap_err().to_string();
        prop_assert!(error.contains("cannot discard named family graph metadata"));
        prop_assert_eq!(language_definition_fingerprint(&source),before.clone());
        source.rewrites.last_mut().unwrap().right=parse_rewrite_fragment("Bad . |- q ~> (Pair (t f) q);").unwrap().remove(0).right;
        let invalid=language_definition_fingerprint(&source);
        prop_assert!(normalize_rewrite_family_rules(&source).is_err());
        prop_assert_eq!(language_definition_fingerprint(&source),invalid);
    }

    #[test]
    fn retained_legacy_and_alias_forms_keep_exact_identity(depth in 0usize..5, alias in any::<bool>()) {
        for legacy in [false,true] {
            let mut ty=if alias || legacy {"Rewrite(Proc)".to_owned()} else {"R".to_owned()};
            for _ in 0..depth {ty=format!("[Name -> {ty}]");}
            let args=(0..depth).map(|i|format!("x{i}")).collect::<Vec<_>>().join(" ");
            let wrap=|side| {
                let mut result=if depth==0 {format!("({side} f)")} else {format!("({side} (f {args}))")};
                for i in (0..depth).rev() {result=format!("(New ^x{i}.{result})");}
                result
            };
            let mut source=language(if legacy {""} else {"rewrites R(Proc) {}"},&format!("Step . f:{ty} |- {} ~> {};",wrap("s"),wrap("t")));
            let rows=normalize_rewrite_family_rules(&source).unwrap();
            prop_assert_eq!(rows[0].plan.families[0].graph.as_deref(),if legacy {None} else {Some("R")});
            if legacy {
                normalize_rewrite_families(&mut source).unwrap();
                let once=language_definition_fingerprint(&source);
                normalize_rewrite_families(&mut source).unwrap();
                prop_assert_eq!(language_definition_fingerprint(&source),once);
            }
        }
    }
}
