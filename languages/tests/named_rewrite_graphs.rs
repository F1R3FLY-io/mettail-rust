#![allow(dead_code, unused_imports)]
#![cfg(all(feature = "dovetail-codegen", feature = "rho-codegen"))]

use mettail_runtime::{Language, LanguageMetadata, LoweringOutcomeKind};
use proptest::prelude::*;

mettail_macros::language! {
    name: GraphPublished,
    options { emit_tests: false, emit_simulator: false, emit_blockly: false },
    types { Expr },
    terms {
        A . |- "a" : Expr;
        B . |- "b" : Expr;
        C . |- "c" : Expr;
        Wrap . p:Expr |- "wrap" "(" p ")" : Expr;
    },
    rewrites Steps(Expr) {
        Named . |- (B) ~> (C);
        NamedWithholding . | P ~/> Q |- (Wrap P) ~> (Wrap Q);
    },
    rewrites { Default . |- (A) ~> (B); },
    rewrites Higher(Steps) {},
}

#[test]
fn macro_graphs_generated_metadata_matches_reconstruction() {
    let metadata = GraphPublishedLanguage.metadata();
    let graphs: Vec<_> = metadata
        .rewrite_graphs()
        .iter()
        .map(|g| (g.name, g.endpoint))
        .collect();
    assert_eq!(graphs, [("Steps", "Expr"), ("Higher", "Steps")]);
    assert_eq!(metadata.automata_model().rewrite_graphs, metadata.rewrite_graphs());
    let rules: Vec<_> = metadata
        .rewrites()
        .iter()
        .map(|r| (r.name, r.graph))
        .collect();
    assert_eq!(
        rules,
        [
            (Some("Named"), Some("Steps")),
            (Some("NamedWithholding"), Some("Steps")),
            (Some("Default"), None)
        ]
    );
    let def =
        mettail_ast::auto_inject::reconstruct_language_def(metadata.definition_source().unwrap())
            .unwrap();
    assert_eq!(
        metadata.definition_fingerprint().unwrap(),
        mettail_ast::identity::language_definition_fingerprint(&def)
    );
    let from_ast = mettail_simulation::model::LanguageStateMachine::from_def(&def);
    let from_meta = mettail_simulation::model::LanguageStateMachine::from_metadata(metadata);
    assert_eq!(from_ast.rewrite_rules.len(), 1);
    assert_eq!(from_meta.rewrite_rules.len(), 1);
    assert_eq!(from_meta.rewrite_rules[0].name.as_deref(), Some("Default"));
    for name in ["Named", "NamedWithholding"] {
        let disposition = metadata
            .lowering_dispositions()
            .iter()
            .find(|row| row.construct == name)
            .unwrap();
        assert!(matches!(disposition.outcome, LoweringOutcomeKind::Suppressed));
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]
    #[test]
    fn macro_graphs_generated_default_execution_excludes_named_rules(depth in 0usize..8) {
        let mut text = "a".to_string();
        for _ in 0..depth { text = format!("wrap({text})"); }
        let input = GraphPublishedLanguage.parse_term(&text).unwrap();
        let report = GraphPublishedLanguage::dovetail_report_for(input.as_ref(), 32, 4096).unwrap();
        prop_assert!(report.is_complete());
        prop_assert!(report.validate_shape().is_ok());
        prop_assert!(report.rule_firings.iter().any(|row| row.count > 0 && row.label.as_ref().is_some_and(|s| s.ends_with("::rewrite::Default"))));
        prop_assert!(report.rule_firings.iter().all(|row| row.label.as_ref().is_none_or(|s| !s.ends_with("::rewrite::Named") && !s.ends_with("::rewrite::NamedWithholding"))));
        prop_assert!(report.terms.iter().all(|term| !term.op_display.ends_with("::C")));
    }
}

mod companion {
    mettail_macros::language! {
        name: GraphCompanion,
        options { emit_tests: false, emit_simulator: false, emit_blockly: false },
        types { Atom },
        terms { Z . |- "z" : Atom; },
        rewrites Steps(Atom) { Companion . |- (Z) ~> (Z); },
        rewrites Higher(Steps) {},
    }
}

mettail_macros::compose_languages! {
    name: GraphComposed,
    languages: [crate::GraphPublished, crate::companion::GraphCompanion],
}

#[test]
fn macro_graphs_composed_metadata_preserves_constituent_order() {
    let composed = GraphComposedLanguage.metadata();
    let constituents =
        [GraphPublishedLanguage.metadata(), companion::GraphCompanionLanguage.metadata()];
    let graphs: Vec<_> = constituents
        .iter()
        .flat_map(|metadata| metadata.rewrite_graphs().iter().copied())
        .collect();
    assert_eq!(composed.rewrite_graphs(), graphs);
    assert_eq!(graphs.len(), 4);
    let rule_identity =
        |rule: &mettail_runtime::RewriteDef| (rule.name, rule.graph, rule.lhs, rule.rhs);
    let rules: Vec<_> = constituents
        .iter()
        .flat_map(|metadata| metadata.rewrites().iter().map(rule_identity))
        .collect();
    assert_eq!(
        composed
            .rewrites()
            .iter()
            .map(rule_identity)
            .collect::<Vec<_>>(),
        rules
    );
    assert_eq!(rules.len(), 4);
    assert!(composed.definition_source().is_none());
}
