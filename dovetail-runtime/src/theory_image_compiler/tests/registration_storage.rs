use super::graph_carrier::canonical_membership_fixture;
use super::*;

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn registration_images_use_actual_program_origins_and_complete_source_rosters(owners in prop::collection::vec(0u8..3,1..10),equations in 0usize..4) {
        let language=canonical_membership_fixture(&owners,equations);
        let limits=TheoryImageAdmissionLimits::default();
        let image=compile_theory_semantic_image(&language,limits).unwrap();
        let expected=owners.iter().enumerate().filter(|(_,owner)|**owner!=0).collect::<Vec<_>>();
        prop_assert_eq!(image.rewrite_registrations.len(),expected.len());
        for (row,(source,owner)) in image.rewrite_registrations.iter().zip(expected) {
            prop_assert_eq!(row.source as usize,source);
            prop_assert_eq!(row.program.0 as usize,2*equations+source);
            prop_assert_eq!(image.rules[row.program.0 as usize].origin,TheoryRuleOriginV1::Rewrite{source:source as u32});
            prop_assert_eq!(language.theory.sorts[row.graph.0 as usize].name.as_str(),if *owner==1 {"First"} else {"Second"});
            prop_assert_eq!(&language.theory.constructors[row.constructor.0 as usize].name,&format!("Rule{source}"));
        }
        let bytes=image.encode(&language,limits).unwrap();
        let decoded=TheorySemanticImageV1::decode(&bytes,&language,limits).unwrap();
        prop_assert_eq!(decoded,image);
    }

    #[test]
    fn registration_images_refuse_missing_reordered_and_foreign_records(equations in 1usize..4) {
        let language=canonical_membership_fixture(&[1,0,2,1],equations);let limits=TheoryImageAdmissionLimits::default();
        let original=compile_theory_semantic_image(&language,limits).unwrap();
        for mutation in 0..11 {
            let mut image=original.clone();
            match mutation {
                0=>{image.rewrite_registrations.pop();},1=>image.rewrite_registrations.swap(0,1),
                2=>image.rewrite_registrations[0].constructor=TheoryConstructorId(0),
                3=>image.rewrite_registrations[0].source=1,4=>image.rewrite_registrations[0].program=TheoryRuleProgramId(0),
                5=>image.rewrite_registrations[0].graph=image.rewrite_registrations[1].graph,
                6=>image.rewrite_registrations[0].original_premise_count=1,
                7=>image.rewrite_registrations.push(image.rewrite_registrations[0].clone()),
                8=>image.theory_fingerprint[0]^=1,9=>image.abi=6,_=>image.compiler_abi=6,
            }
            prop_assert!(image.validate(&language,limits).is_err(),"mutation {}",mutation);
            prop_assert!(image.encode(&language,limits).is_err());
        }
        let bytes=original.encode(&language,limits).unwrap();
        for cut in 0..72 {
            prop_assert!(TheorySemanticImageV1::decode(&bytes[..bytes.len()-1-cut],&language,limits).is_err());
        }
        let mut trailing=bytes.clone();trailing.push(0);
        prop_assert!(TheorySemanticImageV1::decode(&trailing,&language,limits).is_err());
    }
}

fn scoped_fixture(prior: usize) -> LanguageCoreV1 {
    use mettail_elab::canonical::RhoValue;
    fn s(value: &str) -> RhoValue {
        RhoValue::String(value.into())
    }
    fn l(values: impl IntoIterator<Item = RhoValue>) -> RhoValue {
        RhoValue::List(values.into_iter().collect())
    }
    fn n(tag: &str, values: impl IntoIterator<Item = RhoValue>) -> RhoValue {
        l(std::iter::once(s(tag)).chain(values))
    }
    fn m(values: impl IntoIterator<Item = (&'static str, RhoValue)>) -> RhoValue {
        RhoValue::Map(
            values
                .into_iter()
                .map(|(key, value)| (key.into(), value))
                .collect(),
        )
    }
    let wrap = |side| n("New", [n("^", [s("x"), n(side, [n("f", [s("x")])])])]);
    let value = m([
        ("mettail", s("language/3")),
        ("name", s("ScopedRegistration")),
        ("types", l([s("P"), s("N")])),
        ("rewrite_graphs", l([m([("name", s("R")), ("endpoint", s("P"))])])),
        (
            "terms",
            l([m([
                ("label", s("New")),
                ("category", s("P")),
                ("context", l([n("param", [s("body"), n("arrow", [s("N"), s("P")])])])),
                ("syntax", l([n("lit", [s("new")]), s("body")])),
            ])]),
        ),
        (
            "rewrites",
            l([m([
                ("name", s("Scope")),
                ("graph", s("R")),
                (
                    "context",
                    l([
                        n("typed", [s("f"), n("arrow", [s("N"), s("R")])]),
                        n("typed", [s("q"), s("P")]),
                    ]),
                ),
                ("left", wrap("s")),
                ("right", wrap("t")),
                ("premises", l((0..prior).map(|_| n("guard", [n("true", [])])))),
            ])]),
        ),
    ]);
    mettail_elab::canonical::value_to_language_core(&value).unwrap()
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn scoped_registration_retains_committed_types_and_ordered_premises(prior in 0usize..6) {
        let language=scoped_fixture(prior);let limits=TheoryImageAdmissionLimits::default();
        let image=compile_theory_semantic_image(&language,limits).unwrap();
        let row=&image.rewrite_registrations[0];let source=&language.theory.rewrite_registrations[0];
        prop_assert_eq!(row.context.len(),2);
        for (actual,original) in row.context.iter().zip(&source.context) {
            prop_assert_eq!(actual.original_type,theory_guard_commitment_v1(&original.original_type).unwrap());
            prop_assert_eq!(&actual.name,&original.name);prop_assert_eq!(actual.call_index,original.call_index);
        }
        let mettail_grammar_core::TheoryRewriteBindingV1::Family{premise_index,premise,source:from,target:to,plan,..}=&row.context[0].binding else {return Err(TestCaseError::fail("family not transported"));};
        let program=&image.rules[row.program.0 as usize];
        prop_assert_eq!(*premise_index as usize,prior);prop_assert_eq!(program.premise_roots[prior],premise.0);
        prop_assert_eq!(&program.premises[premise.0 as usize].form,&TheoryImagePremiseFormV1::Transition{source:*from,target:*to});
        prop_assert_eq!(plan.arguments.len(),1);
        let bytes=image.encode(&language,limits).unwrap();prop_assert_eq!(TheorySemanticImageV1::decode(&bytes,&language,limits).unwrap(),image.clone());
        let mut forged=image.clone();forged.rewrite_registrations[0].context[0].original_type[0]^=1;
        prop_assert!(forged.validate(&language,limits).is_err());
        let limited=TheoryImageAdmissionLimits{max_total_guard_bytes:0,..limits};
        prop_assert!(compile_theory_semantic_image(&language,limited).is_err());
        prop_assert!(TheorySemanticImageV1::decode(&bytes,&language,limited).is_err());
    }
}

#[test]
fn projected_host_append_preserves_source_registration_identities() {
    let base = canonical_membership_fixture(&[1, 2], 1);
    let host = ProjectionHostSignatureV1 {
        signature_fingerprint: [17; 32],
        codec_profile_fingerprint: [19; 32],
        sorts: vec![TheorySortV1 {
            name: "Host".into(),
            kind: TheorySortKindV1::Syntax { literal: None },
        }],
        constructors: vec![TheoryConstructorV1 {
            name: "Value".into(),
            domain: vec![],
            codomain: "Host".into(),
        }],
    };
    let projected = ProjectedLanguageCoreV1 {
        abi: PROJECTED_LANGUAGE_CORE_ABI_V1,
        base,
        projections: vec![TheoryProjectionV1 {
            name: "toHost".into(),
            guest_category: "Expr".into(),
            host: ProjectionHostEndpointV1 {
                signature_fingerprint: host.signature_fingerprint,
                category: "Host".into(),
                codec_profile_fingerprint: host.codec_profile_fingerprint,
            },
            directions: vec![ProjectionDirectionV1::GuestToHost],
            body: ProjectionBodyV1::Rules(vec![DirectedProjectionRuleV1 {
                direction: ProjectionDirectionV1::GuestToHost,
                source_occurrence: 0,
                rule: TheoryRewriteV1 {
                    name: "zeroValue".into(),
                    arena: TheoryRuleArenaV1 {
                        variables: vec![],
                        terms: vec![
                            term_constructor("Zero", vec![]),
                            TheoryTermNodeV1 {
                                sort: "host::Host".into(),
                                form: TheoryTermFormV1::Constructor {
                                    constructor: "host::Value".into(),
                                    arguments: vec![],
                                },
                            },
                        ],
                        premises: vec![],
                        premise_roots: vec![],
                    },
                    left: TheoryTermId(0),
                    right: TheoryTermId(1),
                },
            }]),
        }],
    };
    let (base, image) = compile_projected_theory_semantic_image_with_base(
        &projected,
        &host,
        TheoryImageAdmissionLimits::default(),
    )
    .unwrap();
    assert_eq!(image.execution.rewrite_registrations, base.rewrite_registrations);
    assert_eq!(image.execution.constructors.len(), base.constructors.len() + 1);
    assert_eq!(&image.execution.rules[..base.rules.len()], &base.rules);
}
