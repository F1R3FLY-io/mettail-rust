use super::*;
use mettail_grammar_core::rewrite_family::binding_roles::BindingRole;

fn context_fixture() -> LanguageCoreV1 {
    let mut language = fixture();
    language.theory.sorts.push(TheorySortV1 {
        name: "Function".into(),
        kind: TheorySortKindV1::Function {
            domain: "Expr".into(),
            codomain: "Expr".into(),
            multiple: false,
        },
    });
    language.theory.sorts.push(TheorySortV1 {
        name: "Steps".into(),
        kind: TheorySortKindV1::RewriteGraph {
            endpoint: "Expr".into(),
            rewrites: vec![0],
        },
    });
    language.theory.constructors.push(TheoryConstructorV1 {
        name: "Under".into(),
        domain: vec!["Function".into()],
        codomain: "Expr".into(),
    });
    let mut variables = vec![variable(0, "p"), variable(1, "x"), variable(2, "y")];
    variables[0].context_index = Some(0);
    for row in &mut variables[1..] {
        row.role = TheoryVariableRoleV1::Binder;
        row.local_binder = true;
    }
    variables[2].dependency_scope.push(TheoryVariableId(1));
    let arena = TheoryRuleArenaV1 {
        variables,
        terms: vec![
            term_variable(0),
            term_constructor("Wrap", vec![TheoryTermId(0)]),
            TheoryTermNodeV1 {
                sort: "Function".into(),
                form: TheoryTermFormV1::Abstraction {
                    binder: TheoryVariableId(2),
                    body: TheoryTermId(0),
                },
            },
            term_constructor("Under", vec![TheoryTermId(2)]),
            TheoryTermNodeV1 {
                sort: "Function".into(),
                form: TheoryTermFormV1::Abstraction {
                    binder: TheoryVariableId(1),
                    body: TheoryTermId(3),
                },
            },
            term_constructor("Under", vec![TheoryTermId(4)]),
        ],
        premises: Vec::new(),
        premise_roots: Vec::new(),
    };
    language.theory.rewrites[0].arena = arena.clone();
    language.theory.rewrites[0].left = TheoryTermId(1);
    language.theory.rewrites[0].right = TheoryTermId(5);
    language.theory.equations[0].arena = arena;
    language.theory.equations[0].left = TheoryTermId(1);
    language.theory.equations[0].right = TheoryTermId(5);
    super::graph_carrier::register_fixture_graphs(&mut language);
    language
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]
    #[test]
    fn generated_context_metadata_image_roundtrip(salt in any::<u16>(), selected in 0u8..3) {
        let mut language = context_fixture();
        let role = match selected { 0 => BindingRole::OrdinaryValue, 1 => BindingRole::EndpointFamily { graph: None }, _ => BindingRole::EndpointFamily { graph: Some("Steps".into()) } };
        for arena in [&mut language.theory.equations[0].arena, &mut language.theory.rewrites[0].arena] {
            arena.variables[0].name = format!("p{salt}");
            arena.variables[0].binding_role = role.clone();
        }
        language.theory.rewrite_registrations[0].context[0].name=format!("p{salt}");
        language.validate().unwrap();
        let limits = TheoryImageAdmissionLimits::default();
        let image = compile_theory_semantic_image(&language, limits).unwrap();
        let bytes = image.encode(&language, limits).unwrap();
        let decoded = TheorySemanticImageV1::decode(&bytes, &language, limits).unwrap();
        prop_assert_eq!(&decoded, &image);
        prop_assert_eq!(image.rules.len(), 3);
        for program in &image.rules {
            prop_assert_eq!(program.variables[0].context_index, Some(0));
            prop_assert!(program.variables[1].local_binder);
            prop_assert_eq!(&program.variables[2].dependency_scope, &[TheoryVariableId(1)]);
            prop_assert_eq!(program.disposition, TheoryRuleDispositionV1::Executable);
        }
        let mut judgment = judgment_fixture();
        for declaration in &mut judgment.theory.judgments {
            for rule in &mut declaration.rules {
                for (index, row) in rule.variables.iter_mut().enumerate() {
                    row.context_index = Some(index as u32);
                    row.binding_role = BindingRole::EndpointFamily { graph: None };
                }
            }
        }
        let image = compile_theory_semantic_image(&judgment, limits).unwrap();
        let bytes = image.encode(&judgment, limits).unwrap();
        prop_assert_eq!(TheorySemanticImageV1::decode(&bytes, &judgment, limits).unwrap(), image);
    }
}

#[test]
fn context_metadata_mutations_and_stale_versions_refuse() {
    let language = context_fixture();
    let limits = TheoryImageAdmissionLimits::default();
    let image = compile_theory_semantic_image(&language, limits).unwrap();
    for mutation in 0..5 {
        let mut changed = image.clone();
        let row = &mut changed.rules[0].variables[0];
        match mutation {
            0 => row.context_index = None,
            1 => row.binding_role = BindingRole::EndpointFamily { graph: None },
            2 => row.dependency_scope.push(TheoryVariableId(1)),
            3 => row.local_binder = true,
            _ => row.sort = TheorySortId(u32::MAX),
        }
        assert!(changed.validate(&language, limits).is_err());
        assert_ne!(changed.fingerprint().unwrap(), image.fingerprint().unwrap());
    }
    let mut bytes = image.encode(&language, limits).unwrap();
    bytes[8..10].copy_from_slice(&5u16.to_le_bytes());
    assert_eq!(
        TheorySemanticImageV1::decode(&bytes, &language, limits),
        Err(TheoryImageError::UnsupportedAbi(5))
    );
    let mut old = language.clone();
    old.theory.abi = 4;
    assert!(old.validate().is_err());
    let mut changed = language.clone();
    changed.theory.rewrites[0].arena.variables[0].context_index = None;
    assert_ne!(language.theory.fingerprint().unwrap(), changed.theory.fingerprint().unwrap());
}
