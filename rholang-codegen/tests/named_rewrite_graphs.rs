use mettail_ast::language::LanguageDef;
use mettail_rholang_codegen::{compile_in_rho_matching_ruleset, lower_language_def, RhoNetProgram};
use proptest::prelude::*;

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]
    #[test]
    fn macro_graphs_rho_selection_keeps_original_indices(named in prop::collection::vec(any::<bool>(), 1..12)) {
        let mut body = "name: GraphRho, types { Expr } terms { A . |- \"a\" : Expr; B . |- \"b\" : Expr; }".to_string();
        for (index, selected) in named.iter().enumerate() {
            let header = if *selected { format!(" R{index}(Expr)") } else { String::new() };
            body.push_str(&format!("rewrites{header} {{ Step{index} . |- (A) ~> (B); }}"));
        }
        let def: LanguageDef = syn::parse_str(&body).unwrap();
        def.validate_rewrite_graphs().unwrap();
        let scalar = lower_language_def(&def);
        let program = RhoNetProgram::from_language_def(&def, &scalar);
        let actual: Vec<_> = program.rules.iter().filter(|rule| rule.id.starts_with("rule:rewrite:")).map(|rule| rule.id.clone()).collect();
        let expected: Vec<_> = named.iter().enumerate().filter(|(_, named)| !**named).map(|(i, _)| format!("rule:rewrite:{i}:Step{i}")).collect();
        prop_assert_eq!(actual, expected);
        let lowered = program.lower_to_par(&def, &scalar);
        prop_assert!(lowered.errors().is_empty(), "{:?}", lowered.errors());
        let ruleset = compile_in_rho_matching_ruleset(&def);
        prop_assert!(ruleset.deferred.is_empty(), "{:?}", ruleset.deferred);
        let view = ruleset.automaton.view();
        let ids: Vec<_> = (0..view.entry_count()).map(|i| view.entry_id(i).0).collect();
        prop_assert_eq!(ids, named.iter().enumerate().filter_map(|(i, n)| (!n).then_some(i)).collect::<Vec<_>>());
    }
}

#[test]
fn macro_graphs_incremental_append_preserves_full_source_roster() {
    use mettail_rholang_codegen::{
        cached_in_rho_artifacts, extend_in_rho_artifacts, splice_rewrite_into_source,
    };
    for named_last in [false, true] {
        let header = r#"name: GraphIncremental, types { Proc } terms {
            Wrap . x:Proc |- "wrap" "(" x ")" : Proc;
            S . x:Proc |- "s" "(" x ")" : Proc;
            R0 . x:Proc |- "r0" "(" x ")" : Proc;
            R1 . x:Proc |- "r1" "(" x ")" : Proc;
        } equations {}"#;
        let named = "rewrites Steps(Proc) { Named . |- (R1 (S x)) ~> (Wrap x); }";
        let unnamed = "rewrites { Default . |- (R0 (S x)) ~> (Wrap x); }";
        let source = if named_last {
            format!("{header} {unnamed} {named}")
        } else {
            format!("{header} {named} {unnamed}")
        };
        let fragment = "Appended . |- (R0 (S (S x))) ~> (Wrap x);";
        let extended = splice_rewrite_into_source(&source, fragment).unwrap();
        let batch = std::thread::spawn(move || {
            let artifacts = cached_in_rho_artifacts(&extended).unwrap();
            assert!(artifacts.installed_par().is_ok());
            (
                artifacts.ruleset().language_fingerprint.clone(),
                artifacts.ruleset().automaton.view().state_count(),
                format!("{:?}", artifacts.installed_par()),
            )
        })
        .join()
        .unwrap();
        let incremental = std::thread::spawn(move || {
            let base = cached_in_rho_artifacts(&source).unwrap();
            let outcome = extend_in_rho_artifacts(&base, fragment).unwrap();
            assert!(outcome.fallback_reason().is_none(), "{:?}", outcome.fallback_reason());
            let artifacts = outcome.artifacts();
            let graph_roster = |def: &LanguageDef| {
                def.rewrite_graphs
                    .iter()
                    .map(|graph| (graph.name.to_string(), graph.endpoint.to_string()))
                    .collect::<Vec<_>>()
            };
            assert_eq!(graph_roster(&artifacts.def), graph_roster(&base.def));
            assert_eq!(artifacts.def.rewrites.len(), 3);
            for (original, retained) in base.def.rewrites.iter().zip(&artifacts.def.rewrites) {
                assert_eq!(
                    mettail_ast::identity::rewrite_identity(original),
                    mettail_ast::identity::rewrite_identity(retained)
                );
            }
            assert_eq!(artifacts.def.rewrites[2].name, "Appended");
            assert!(artifacts.def.rewrites[2].is_default_rewrite());
            let view = artifacts.ruleset().automaton.view();
            let ids: Vec<_> = (0..view.entry_count())
                .map(|i| view.entry_id(i).0)
                .collect();
            assert_eq!(ids, [if named_last { 0 } else { 1 }, 2]);
            assert!(artifacts.installed_par().is_ok());
            (
                artifacts.ruleset().language_fingerprint.clone(),
                view.state_count(),
                format!("{:?}", artifacts.installed_par()),
            )
        })
        .join()
        .unwrap();
        assert_eq!(incremental, batch);
    }
}
