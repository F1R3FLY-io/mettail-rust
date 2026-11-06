use mettail_ast::auto_inject::{emit_auto_injection_rules, reconstruct_language_def_from_tokens};
use mettail_ast::identity::{language_definition_fingerprint, rewrite_identity};
use mettail_ast::language::{parse_rewrite_fragment, splice_rewrite_into_source, LanguageDef};
use mettail_ast::merge::{merge_language_defs, DuplicateStrategy};
use proptest::prelude::*;

fn parse(body: &str) -> LanguageDef {
    syn::parse_str(body).unwrap()
}

fn source(blocks: &str) -> String {
    format!("name: GraphSource, types {{ Expr }} terms {{ A . |- \"a\" : Expr; B . |- \"b\" : Expr; }} {blocks}")
}

fn roster(def: &LanguageDef) -> Vec<(String, Option<String>)> {
    def.rewrites
        .iter()
        .map(|rule| (rule.name.to_string(), rule.graph.as_ref().map(ToString::to_string)))
        .collect()
}

fn graphs(def: &LanguageDef) -> Vec<(String, String)> {
    def.rewrite_graphs
        .iter()
        .map(|graph| (graph.name.to_string(), graph.endpoint.to_string()))
        .collect()
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    #[test]
    fn macro_graphs_completed_rule_names_are_unique(
        named in prop::collection::vec(any::<bool>(), 1..12), duplicate in 0usize..12,
    ) {
        let mut blocks = String::new();
        for (index, selected) in named.iter().enumerate() {
            let header = if *selected { format!(" R{index}(Expr)") } else { String::new() };
            blocks.push_str(&format!("rewrites{header} {{ Step{index} . |- (A) ~> (B); }}"));
        }
        let original = source(&blocks);
        let mut def = parse(&original);
        def.validate_rewrite_names().unwrap();
        let index = duplicate % named.len();
        let row = def.rewrites[index].clone();
        def.rewrites.push(row);
        prop_assert!(def.validate_rewrite_names().is_err());
        let duplicate = format!("Step{index} . |- (B) ~> (A);");
        let extended = splice_rewrite_into_source(&original, &duplicate).unwrap();
        prop_assert!(reconstruct_language_def_from_tokens(extended.parse().unwrap()).is_err());
    }

    #[test]
    fn macro_graphs_keep_order_empty_blocks_and_original_indices(
        named in prop::collection::vec(any::<bool>(), 1..20), tag in 0u16..1000,
    ) {
        let mut blocks = String::new();
        let mut expected = Vec::new();
        let mut declared = Vec::new();
        for (i, named) in named.iter().enumerate() {
            let graph = format!("Graph{tag}N{i}");
            let rule = format!("Step{i}");
            if *named {
                blocks.push_str(&format!("rewrites {graph}(Expr) {{ {rule} . |- (A) ~> (B); }}"));
                declared.push((graph.clone(), "Expr".into()));
                expected.push((rule, Some(graph)));
            } else {
                blocks.push_str(&format!("rewrites {{ {rule} . |- (A) ~> (B); }}"));
                expected.push((rule, None));
            }
        }
        blocks.push_str("rewrites Empty(Expr) {}");
        declared.push(("Empty".into(), "Expr".into()));
        let def = parse(&source(&blocks));
        def.validate_rewrite_graphs().unwrap();
        prop_assert_eq!(roster(&def), expected);
        prop_assert_eq!(graphs(&def), declared);
        let selected: Vec<_> = def.rewrites.iter().enumerate().filter(|(_, r)| r.is_default_rewrite()).map(|(i, _)| i).collect();
        prop_assert_eq!(selected, named.iter().enumerate().filter_map(|(i, n)| (!n).then_some(i)).collect::<Vec<_>>());
    }

    #[test]
    fn macro_graphs_resolve_complete_forward_rosters(depth in 1usize..20, tag in 0u16..1000) {
        let mut blocks = String::new();
        for i in (0..depth).rev() {
            let endpoint = if i == 0 { "Expr".to_string() } else { format!("Graph{tag}N{}", i - 1) };
            blocks.push_str(&format!("rewrites Graph{tag}N{i}({endpoint}) {{}}"));
        }
        let def = parse(&source(&blocks));
        def.validate_rewrite_graphs().unwrap();
        prop_assert_eq!(def.rewrite_graphs.len(), depth);
        let rebuilt = reconstruct_language_def_from_tokens(source(&blocks).parse().unwrap()).unwrap();
        prop_assert_eq!(language_definition_fingerprint(&def), language_definition_fingerprint(&rebuilt));
        let mut cyclic = def.clone();
        cyclic.rewrite_graphs.last_mut().unwrap().endpoint = syn::parse_str(&format!("Graph{tag}N{}", depth-1)).unwrap();
        prop_assert!(cyclic.validate_rewrite_graphs().is_err());
    }

    #[test]
    fn macro_graphs_append_preserves_complete_source_prefix(named in prop::collection::vec(any::<bool>(), 1..12), comma in any::<bool>()) {
        let mut blocks = String::new();
        for (i, named) in named.iter().enumerate() {
            let header = if *named { format!(" R{i}(Expr)") } else { String::new() };
            blocks.push_str(&format!("rewrites{header} {{ S{i} . |- (A) ~> (B); }}{}", if comma { "," } else { "" }));
        }
        let original = source(&blocks);
        let before = parse(&original);
        let fragment = "Final . |- (B) ~> (A);";
        let extended = splice_rewrite_into_source(&original, fragment).unwrap();
        let after = parse(&extended);
        prop_assert_eq!(graphs(&after), graphs(&before));
        let mut expected = roster(&before);
        expected.push(("Final".into(), None));
        prop_assert_eq!(roster(&after), expected);
        let mut expected_def = before;
        expected_def.rewrites.extend(parse_rewrite_fragment(fragment).unwrap());
        prop_assert_eq!(language_definition_fingerprint(&after), language_definition_fingerprint(&expected_def));
    }

    #[test]
    fn macro_graphs_composition_retains_declarations_and_rejects_duplicates(tag in 0u16..1000, same in any::<bool>()) {
        let base = parse(&source(&format!("rewrites Graph{tag}(Expr) {{ Base . |- (A) ~> (B); }}")));
        let extension = parse(&format!("name: Combined, types {{}} terms {{}} rewrites Higher{tag}(Graph{tag}) {{}} rewrites {{ Local . |- (B) ~> (A); }}"));
        prop_assert!(extension.validate_rewrite_graphs().is_err());
        let merged = merge_language_defs(&base, &extension, DuplicateStrategy::Error).unwrap();
        merged.validate_rewrite_graphs().unwrap();
        prop_assert_eq!(roster(&merged), vec![("Base".into(), Some(format!("Graph{tag}"))), ("Local".into(), None)]);
        let endpoint = if same { "Expr" } else { "Other" };
        let duplicate = parse(&format!("name: Duplicate, types {{}} terms {{}} rewrites Graph{tag}({endpoint}) {{}}"));
        prop_assert!(merge_language_defs(&base, &duplicate, DuplicateStrategy::Override).is_err());
    }
}

#[test]
fn macro_graphs_reject_bad_declarations_and_membership() {
    for blocks in [
        "rewrites R(Missing) {}",
        "rewrites Expr(Expr) {}",
        "rewrites R(R) {}",
        "rewrites R(S) {} rewrites S(R) {}",
        "rewrites R(Expr) {} rewrites R(Expr) {}",
    ] {
        let def = parse(&source(blocks));
        assert!(def.validate_rewrite_graphs().is_err(), "{blocks}");
        assert!(reconstruct_language_def_from_tokens(source(blocks).parse().unwrap()).is_err());
    }
    let conflicting =
        "name: Roots, types { Expr Other } terms {} rewrites R(Expr) {} rewrites S(Other) {}";
    assert!(parse(conflicting).validate_rewrite_graphs().is_err());
    assert!(reconstruct_language_def_from_tokens(conflicting.parse().unwrap()).is_err());
    for blocks in ["rewrites R() {}", "rewrites R(Expr, Expr) {}", "rewrites R[Expr] {}"] {
        assert!(syn::parse_str::<LanguageDef>(&source(blocks)).is_err());
    }
    let mut def = parse(&source("rewrites { Step . |- (A) ~> (B); }"));
    def.rewrites[0].graph = Some(syn::parse_str("Missing").unwrap());
    assert!(def.validate_rewrite_graphs().is_err());
}

#[test]
fn macro_graphs_include_strips_graph_semantics() {
    let base = source("rewrites R(Expr) { Step . |- (A) ~> (B); }")
        .replace("GraphSource", "GraphIncludeBase");
    mettail_ast::registry::register_language("GraphIncludeBase", &base.parse().unwrap()).unwrap();
    let body = "name: GraphIncludeChild, includes: [GraphIncludeBase], types {} terms {}";
    let included = reconstruct_language_def_from_tokens(body.parse().unwrap()).unwrap();
    assert!(included.rewrite_graphs.is_empty());
    assert!(included.rewrites.is_empty());
    assert_eq!(included.terms.len(), 2);
}

#[test]
fn macro_graphs_identity_retains_graph_and_legacy_forms() {
    let unnamed = parse(&source("rewrites { First . |- (A) ~> (B); Second . |- (B) ~> (A); }"));
    let split = parse(&source(
        "rewrites { First . |- (A) ~> (B); } rewrites { Second . |- (B) ~> (A); }",
    ));
    assert_eq!(
        language_definition_fingerprint(&unnamed),
        language_definition_fingerprint(&split)
    );
    assert_eq!(
        rewrite_identity(&unnamed.rewrites[0]),
        rewrite_identity(&parse_rewrite_fragment("First . |- (A) ~> (B);").unwrap()[0])
    );
    let named =
        parse(&source("rewrites R(Expr) { First . |- (A) ~> (B); Second . |- (B) ~> (A); }"));
    assert_ne!(
        language_definition_fingerprint(&unnamed),
        language_definition_fingerprint(&named)
    );
    assert_ne!(rewrite_identity(&unnamed.rewrites[0]), rewrite_identity(&named.rewrites[0]));
    let empty = parse(&source("rewrites R(Expr) {}"));
    assert_ne!(
        language_definition_fingerprint(&empty),
        language_definition_fingerprint(&parse(&source("rewrites {}")))
    );
}

#[test]
fn macro_graphs_append_uses_top_level_groups_and_utf8_ranges() {
    let body = r###"name: UnicodeSource, types { Expr } terms {
        A . |- r#"é rewrites { }"# : Expr;
    } rewrites R /* { rewrites X(Y) {} } */ (Expr) { Named . |- (A) ~> (A); },
    logic { relation rewrites(String); rewrites("fake { }"); }"###;
    let extended = splice_rewrite_into_source(body, "Last . |- (A) ~> (A);").unwrap();
    let def = parse(&extended);
    assert_eq!(roster(&def), vec![("Named".into(), Some("R".into())), ("Last".into(), None)]);
    assert!(extended.ends_with("logic { relation rewrites(String); rewrites(\"fake { }\"); }"));
}

#[test]
fn macro_graphs_named_congruence_cannot_suppress_default_injection() {
    let body = "name: InjectionGraphs, types { ![i32] as Int ![CanonicalBigInt] as BigInt } terms {} rewrites R(BigInt) { IntToBigIntCong . | S ~> T |- (IntToBigInt S) ~> (IntToBigInt T); }";
    let mut def = parse(body);
    let generated = emit_auto_injection_rules(&def);
    assert!(generated
        .rewrites
        .iter()
        .any(|rule| rule.name == "IntToBigIntCong" && rule.is_default_rewrite()));
    def.rewrites.extend(generated.rewrites);
    assert!(def.validate_rewrite_names().is_err());
    assert!(reconstruct_language_def_from_tokens(body.parse().unwrap()).is_err());
}
