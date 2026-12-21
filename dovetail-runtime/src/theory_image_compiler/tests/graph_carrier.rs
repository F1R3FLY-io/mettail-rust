use super::*;

pub(super) fn canonical_membership_fixture(owners: &[u8], equation_count: usize) -> LanguageCoreV1 {
    use mettail_elab::canonical::RhoValue;
    use std::collections::BTreeMap;
    fn s(value: &str) -> RhoValue {
        RhoValue::String(value.into())
    }
    fn l(values: impl IntoIterator<Item = RhoValue>) -> RhoValue {
        RhoValue::List(values.into_iter().collect())
    }
    fn m(values: impl IntoIterator<Item = (&'static str, RhoValue)>) -> RhoValue {
        RhoValue::Map(
            values
                .into_iter()
                .map(|(key, value)| (key.into(), value))
                .collect(),
        )
    }
    let rewrites = owners.iter().enumerate().map(|(index, owner)| {
        let mut fields = BTreeMap::from([
            ("name".into(), s(&format!("Rule{index}"))),
            ("left".into(), l([s("Zero")])),
            ("right".into(), l([s("One")])),
        ]);
        if *owner != 0 {
            fields.insert("graph".into(), s(if *owner == 1 { "First" } else { "Second" }));
        }
        RhoValue::Map(fields)
    });
    let value = m([
        ("mettail", s("language/3")),
        ("name", s("CanonicalMembership")),
        ("types", l([s("Expr")])),
        (
            "rewrite_graphs",
            l(["First", "Second"].map(|name| m([("name", s(name)), ("endpoint", s("Expr"))]))),
        ),
        (
            "terms",
            l([
                ("Zero", "zero"),
                ("One", "one"),
                ("Marker", "marker"),
                ("OtherMarker", "othermarker"),
            ]
            .map(|(name, terminal)| {
                m([
                    ("label", s(name)),
                    ("category", s("Expr")),
                    ("syntax", l([l([s("lit"), s(terminal)])])),
                ])
            })),
        ),
        (
            "equations",
            l((0..equation_count).map(|index| {
                m([
                    ("name", s(&format!("MarkerEquation{index}"))),
                    ("left", l([s("Marker")])),
                    ("right", l([s("OtherMarker")])),
                ])
            })),
        ),
        ("rewrites", l(rewrites)),
    ]);
    mettail_elab::canonical::value_to_language_core(&value).unwrap()
}

fn graph_sort(name: &str, endpoint: &str, rewrites: Vec<u32>) -> TheorySortV1 {
    TheorySortV1 {
        name: name.into(),
        kind: TheorySortKindV1::RewriteGraph { endpoint: endpoint.into(), rewrites },
    }
}

pub(super) fn register_fixture_graphs(language: &mut LanguageCoreV1) {
    use mettail_grammar_core::{
        CanonicalValue, TheoryRewriteBindingV1, TheoryRewriteContextV1, TheoryRewriteRegistrationV1,
    };
    let mut assigned = std::collections::BTreeMap::new();
    for sort in &language.theory.sorts {
        if let TheorySortKindV1::RewriteGraph { rewrites, .. } = &sort.kind {
            for source in rewrites {
                assigned.insert(*source, sort.name.clone());
            }
        }
    }
    for (source, graph) in assigned {
        let rule = &language.theory.rewrites[source as usize];
        let mut declarations = rule
            .arena
            .variables
            .iter()
            .filter_map(|variable| variable.context_index.map(|position| (position, variable)))
            .collect::<Vec<_>>();
        declarations.sort_by_key(|(position, _)| *position);
        let context = declarations
            .iter()
            .enumerate()
            .map(|(index, (position, variable))| TheoryRewriteContextV1 {
                context_index: index as u32,
                name: variable.name.clone(),
                original_type: CanonicalValue::String(variable.sort.clone()),
                value_sort: Some(variable.sort.clone()),
                call_index: Some(index as u32),
                binding: TheoryRewriteBindingV1::Ordinary {
                    variable: variable.id,
                    normalized_context_index: *position,
                },
            })
            .collect::<Vec<_>>();
        let constructor = language.theory.constructors.len() as u32;
        language.theory.constructors.push(TheoryConstructorV1 {
            name: rule.name.clone(),
            domain: declarations
                .iter()
                .map(|(_, variable)| variable.sort.clone())
                .collect(),
            codomain: graph.clone(),
        });
        language
            .theory
            .rewrite_registrations
            .push(TheoryRewriteRegistrationV1 {
                constructor,
                source,
                graph,
                original_premise_count: rule.arena.premise_roots.len() as u32,
                context,
            });
    }
}

fn graph_fixture(owners: &[u8], equations: usize, salt: u16) -> LanguageCoreV1 {
    let mut language = fixture();
    let equation = language.theory.equations[0].clone();
    language.theory.equations = (0..equations)
        .map(|index| {
            let mut copy = equation.clone();
            copy.name = format!("equation_{index}");
            copy
        })
        .collect();
    let rewrite = language.theory.rewrites[0].clone();
    language.theory.rewrites = (0..owners.len())
        .map(|index| {
            let mut copy = rewrite.clone();
            if index != 0 {
                copy.name = format!("rule_{index}");
            }
            copy
        })
        .collect();
    let first = format!("Graph_{salt}");
    let second = format!("Other_{salt}");
    for (owner, name) in [(1, first.as_str()), (2, second.as_str())] {
        language.theory.sorts.push(graph_sort(
            name,
            "Expr",
            owners
                .iter()
                .enumerate()
                .filter_map(|(index, actual)| (*actual == owner).then_some(index as u32))
                .collect(),
        ));
    }
    language
        .theory
        .sorts
        .push(graph_sort(&format!("Higher_{salt}"), &first, Vec::new()));
    register_fixture_graphs(&mut language);
    language
}

fn default_rules(
    language: &LanguageCoreV1,
    image: &TheorySemanticImageV1,
) -> Vec<TheoryRuleProgramId> {
    let matcher = SemanticTransitionMatcher::restore(image).unwrap();
    let rights = LanguageRights::from_rights([LanguageRight::Reduce]);
    let (decision, _) = matcher.execute_rewrite_step_roster_accounted(
        SemanticRelationExecutionRequest {
            image,
            relation_sort: TheorySortId(0),
            granted_rights: &rights,
            input: normalization_input(TheoryConstructorId(0), 1),
            limits: normalization_limits(),
        },
        || false,
    );
    let SemanticTransitionDecision::ProvenSteps(roster) = decision else {
        panic!("complete default roster for {}", language.grammar.name);
    };
    roster
        .occurrences
        .iter()
        .map(|entry| entry.receipt.rule)
        .collect()
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    #[test]
    fn canonical_graph_membership_preserves_image_and_default_execution(
        owners in prop::collection::vec(0u8..3, 1..10), equations in 0usize..3,
    ) {
        let language = canonical_membership_fixture(&owners, equations);
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default()).unwrap();
        for (owner, name) in [(1, "First"), (2, "Second")] {
            let index = language.theory.sorts.iter().position(|sort| sort.name == name).unwrap();
            let sort = &image.sorts[index];
            prop_assert_eq!(sort.id, TheorySortId(index as u32));
            let expected: Vec<_> = owners.iter().enumerate().filter_map(|(index, actual)|
                (*actual == owner).then_some(index as u32)).collect();
            prop_assert_eq!(&sort.kind, &TheorySortKindImageV1::RewriteGraph {
                endpoint: TheorySortId(0), rewrites: expected,
            });
        }
        let expected: Vec<_> = image.rules.iter().filter_map(|program| match program.origin {
            TheoryRuleOriginV1::Rewrite { source } if owners[source as usize] == 0 => Some(program.id),
            _ => None,
        }).collect();
        let matcher = SemanticTransitionMatcher::restore(&image).unwrap();
        let rights = LanguageRights::from_rights([LanguageRight::Reduce]);
        let (decision, _) = matcher.execute_rewrite_step_roster_accounted(
            SemanticRelationExecutionRequest {
                image: &image, relation_sort: TheorySortId(0), granted_rights: &rights,
                input: normalization_input(TheoryConstructorId(0), 0), limits: normalization_limits(),
            }, || false,
        );
        let SemanticTransitionDecision::ProvenSteps(roster) = decision else {
            panic!("complete canonical rule roster");
        };
        let actual: Vec<_> = roster.occurrences.iter().map(|entry| entry.receipt.rule).collect();
        prop_assert_eq!(actual, expected);
    }

    #[test]
    fn graph_carrier_preserves_membership_and_default_execution(
        owners in prop::collection::vec(0u8..3, 1..8), equations in 0usize..3, salt in any::<u16>(),
    ) {
        let language = graph_fixture(&owners, equations, salt);
        prop_assert!(language.validate().is_ok());
        let limits = TheoryImageAdmissionLimits::default();
        let image = compile_theory_semantic_image(&language, limits).unwrap();
        for owner in 1..=2usize {
            let expected: Vec<_> = owners.iter().enumerate().filter_map(|(index, actual)|
                (*actual as usize == owner).then_some(index as u32)).collect();
            prop_assert_eq!(&image.sorts[owner].kind, &TheorySortKindImageV1::RewriteGraph {
                endpoint: TheorySortId(0), rewrites: expected,
            });
        }
        prop_assert_eq!(&image.sorts[3].kind, &TheorySortKindImageV1::RewriteGraph {
            endpoint: TheorySortId(1), rewrites: Vec::new(),
        });
        for (source, rule) in image.rules.iter().skip(2 * equations).enumerate() {
            prop_assert_eq!(rule.id, TheoryRuleProgramId((2 * equations + source) as u32));
            prop_assert_eq!(rule.origin, TheoryRuleOriginV1::Rewrite { source: source as u32 });
        }
        let bytes = image.encode(&language, limits).unwrap();
        let restored = TheorySemanticImageV1::decode(&bytes, &language, limits).unwrap();
        prop_assert_eq!(&restored, &image);
        prop_assert_eq!(restored.fingerprint().unwrap(), image.fingerprint().unwrap());
        let expected: Vec<_> = owners.iter().enumerate().filter_map(|(source, owner)|
            (*owner == 0).then_some(TheoryRuleProgramId((2 * equations + source) as u32))).collect();
        prop_assert_eq!(default_rules(&language, &restored), expected);
        let matcher = SemanticTransitionMatcher::restore(&restored).unwrap();
        let rights = LanguageRights::from_rights([LanguageRight::Reduce]);
        let decision = matcher.execute_action(SemanticActionExecutionRequest {
            image: &restored, action: TheoryActionId(0), granted_rights: &rights,
            input: normalization_input(TheoryConstructorId(0), 1), limits: normalization_limits(),
        }, || false);
        prop_assert!(matches!(decision, SemanticTransitionDecision::Proven(_)));
    }

    #[test]
    fn graph_carrier_rejects_invalid_source_assignments(salt in any::<u16>(), invalid in 0u8..8) {
        let mut language = graph_fixture(&[1, 2, 1], 1, salt);
        match invalid {
            0 => language.theory.sorts[1].kind = TheorySortKindV1::RewriteGraph { endpoint: "Expr".into(), rewrites: vec![0, 0] },
            1 => language.theory.sorts[1].kind = TheorySortKindV1::RewriteGraph { endpoint: "Expr".into(), rewrites: vec![2, 0] },
            2 => language.theory.sorts[2].kind = TheorySortKindV1::RewriteGraph { endpoint: "Expr".into(), rewrites: vec![0] },
            3 => language.theory.sorts[1].kind = TheorySortKindV1::RewriteGraph { endpoint: "Expr".into(), rewrites: vec![3] },
            4 => language.theory.sorts[1].kind = TheorySortKindV1::RewriteGraph { endpoint: "Missing".into(), rewrites: vec![0] },
            5 => language.theory.sorts[1].kind = TheorySortKindV1::RewriteGraph { endpoint: language.theory.sorts[2].name.clone(), rewrites: vec![0] },
            6 => language.theory.sorts[1].kind = TheorySortKindV1::RewriteGraph { endpoint: language.theory.sorts[3].name.clone(), rewrites: vec![] },
            _ => language.theory.sorts[1].name = "Expr".into(),
        }
        let errors = language.validate().unwrap_err();
        prop_assert!(errors.iter().any(|error| matches!(error,
            LanguageCoreValidationError::Theory(TheoryValidationError::InvalidRewriteGraph { .. }))), "invalid graph must be rejected");
        prop_assert!(compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default()).is_err());
    }

    #[test]
    fn graph_carrier_empty_members_preserve_legacy_selection(equations in 0usize..3, salt in any::<u16>()) {
        let graph = graph_fixture(&[0, 0], equations, salt);
        let mut legacy = graph.clone();
        legacy.theory.sorts.truncate(1);
        let limits = TheoryImageAdmissionLimits::default();
        let graph_image = compile_theory_semantic_image(&graph, limits).unwrap();
        let legacy_image = compile_theory_semantic_image(&legacy, limits).unwrap();
        prop_assert_eq!(default_rules(&graph, &graph_image), default_rules(&legacy, &legacy_image));
        prop_assert_eq!(graph_image.rules, legacy_image.rules);
        prop_assert_eq!(graph_image.patterns, legacy_image.patterns);
    }

    #[test]
    fn graph_carrier_refuses_image_substitution(salt in any::<u16>(), invalid in 0u8..5) {
        let language = graph_fixture(&[1, 2, 1], 1, salt);
        let limits = TheoryImageAdmissionLimits::default();
        let mut image = compile_theory_semantic_image(&language, limits).unwrap();
        match invalid {
            0 => image.sorts[1].kind = TheorySortKindImageV1::RewriteGraph { endpoint: TheorySortId(0), rewrites: vec![1] },
            1 => image.sorts[1].kind = TheorySortKindImageV1::RewriteGraph { endpoint: TheorySortId(2), rewrites: vec![0, 2] },
            2 => image.sorts[1].kind = TheorySortKindImageV1::RewriteGraph { endpoint: TheorySortId(0), rewrites: vec![2, 0] },
            3 => image.sorts[1].kind = TheorySortKindImageV1::RewriteGraph { endpoint: TheorySortId(0), rewrites: vec![3] },
            _ => image.sorts[1].kind = TheorySortKindImageV1::Opaque { abi: "graph".into() },
        }
        prop_assert!(image.validate(&language, limits).is_err());
        prop_assert!(image.encode(&language, limits).is_err());
    }
}

#[test]
fn graph_carrier_validates_both_actual_endpoint_nodes() {
    for right in [false, true] {
        let mut language = graph_fixture(&[1], 0, 4);
        let rule = &mut language.theory.rewrites[0];
        let id = if right { rule.right } else { rule.left };
        rule.arena.terms[id.0 as usize].sort = "Graph_4".into();
        assert!(language
            .validate()
            .unwrap_err()
            .iter()
            .any(|error| matches!(
                error,
                LanguageCoreValidationError::Theory(
                    TheoryValidationError::InvalidRewriteGraph { .. }
                )
            )));
    }
}

#[test]
fn graph_carrier_bounds_endpoint_and_rule_references() {
    let language = graph_fixture(&[1, 2, 1], 1, 0);
    let limits = TheoryImageAdmissionLimits::default();
    let image = compile_theory_semantic_image(&language, limits).unwrap();
    let bytes = image.encode(&language, limits).unwrap();
    let no_endpoints = TheoryImageAdmissionLimits { max_total_sort_references: 0, ..limits };
    assert!(compile_theory_semantic_image(&language, no_endpoints).is_err());
    assert!(TheorySemanticImageV1::decode(&bytes, &language, no_endpoints).is_err());
    let no_rules = TheoryImageAdmissionLimits { max_rules: 4, ..limits };
    assert!(compile_theory_semantic_image(&language, no_rules).is_err());
    assert!(TheorySemanticImageV1::decode(&bytes, &language, no_rules).is_err());
    let no_bytes = TheoryImageAdmissionLimits {
        max_encoded_bytes: bytes.len() - 1,
        ..limits
    };
    assert!(TheorySemanticImageV1::decode(&bytes, &language, no_bytes).is_err());
}

#[test]
fn graph_carrier_host_signature_qualifies_types_and_refuses_source_members() {
    let host = ProjectionHostSignatureV1 {
        signature_fingerprint: [1; 32],
        codec_profile_fingerprint: [2; 32],
        sorts: vec![
            TheorySortV1 {
                name: "Expr".into(),
                kind: TheorySortKindV1::Opaque { abi: "expr/1".into() },
            },
            graph_sort("R", "Expr", Vec::new()),
        ],
        constructors: Vec::new(),
    };
    let (sorts, constructors) =
        qualify_host_signature(&host, TheoryImageAdmissionLimits::default()).unwrap();
    assert!(constructors.is_empty());
    assert_eq!(sorts[1], graph_sort("host::R", "host::Expr", Vec::new()));
    let mut invalid = host.clone();
    invalid.sorts[1] = graph_sort("R", "Expr", vec![0]);
    assert!(qualify_host_signature(&invalid, TheoryImageAdmissionLimits::default()).is_err());
    invalid.sorts[1] = graph_sort("R", "Missing", Vec::new());
    assert!(qualify_host_signature(&invalid, TheoryImageAdmissionLimits::default()).is_err());
}

#[test]
fn graph_carrier_uses_the_actual_grammar_category_namespace() {
    for root_kind in [
        TheorySortKindV1::Opaque { abi: "native/1".into() },
        TheorySortKindV1::Function {
            domain: "Expr".into(),
            codomain: "Expr".into(),
            multiple: false,
        },
        TheorySortKindV1::Product { factors: vec!["Expr".into()] },
        TheorySortKindV1::Collection {
            kind: CollectionKind::List,
            key: None,
            element: "Expr".into(),
        },
    ] {
        let mut language = fixture();
        language.theory.sorts.push(TheorySortV1 {
            name: "Structural".into(),
            kind: root_kind,
        });
        language
            .theory
            .sorts
            .push(graph_sort("R", "Structural", Vec::new()));
        assert!(language
            .validate()
            .unwrap_err()
            .iter()
            .any(|error| matches!(
                error,
                LanguageCoreValidationError::Theory(
                    TheoryValidationError::InvalidRewriteGraph { .. }
                )
            )));
    }
    let mut language = fixture();
    language.grammar.categories.push(Category {
        id: CategoryId(1),
        name: "R".into(),
        carrier: Carrier::Dynamic,
        primary: false,
        admits_variables: true,
        scalar: None,
    });
    language
        .theory
        .sorts
        .push(graph_sort("R", "Expr", Vec::new()));
    assert!(language
        .validate()
        .unwrap_err()
        .iter()
        .any(|error| matches!(
            error,
            LanguageCoreValidationError::Theory(TheoryValidationError::InvalidRewriteGraph { .. })
        )));
}
