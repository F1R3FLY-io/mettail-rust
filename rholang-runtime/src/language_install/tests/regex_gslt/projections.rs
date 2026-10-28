use super::*;
use crate::host_profile::RholangHostProfileProvider;
use crate::semantic_service::{
    predicate::PredicateCommit, InstalledSemanticError, ProjectionResultPolicy,
    ProjectionServiceOutput, ProjectionServiceRequest,
};
use mettail_grammar_core::ProjectionDirectionV1;
use mettail_prattail::algebra_tower::Sat3;
use rspace_plus_plus::rspace::{errors::RSpaceError, rspace_interface::ISpace};

fn sources() -> [(&'static str, String); 3] {
    [
        ("actions", ACTION_SOURCE.into()),
        ("data-free", DATA_FREE_SOURCE.into()),
        (
            "application",
            embedded_regex_declaration(include_str!(
                "../../../../tests/fixtures/regex_gslt_application.rho"
            )),
        ),
    ]
}

fn install(source: &str) -> (RholangLanguageRuntime, Par) {
    let runtime = RholangLanguageRuntime::new(Arc::new(LanguageInstallService::new(
        Arc::new(MemoryRegistry::default()),
        LanguageInstallPolicy::default(),
    )));
    let batch = runtime.install_all(rholang_ddl_candidate(source)).unwrap();
    (runtime, batch.exports[0].handle.clone())
}

fn project(
    runtime: &RholangLanguageRuntime,
    token: &Par,
    name: &str,
    direction: ProjectionDirectionV1,
    input: &Par,
) -> Result<ProjectionServiceOutput, InstalledSemanticError> {
    runtime
        .execute_projection(
            ProjectionServiceRequest {
                handle: token,
                projection: name,
                direction,
                input,
                result_policy: ProjectionResultPolicy::Relation,
                limits: SemanticServiceLimits::default(),
            },
            || false,
        )
        .outcome
}

fn query(runtime: &RholangLanguageRuntime, token: &Par, full_match: bool, positive: bool) -> Par {
    if full_match {
        text_computation(
            runtime,
            token,
            &["fullMatch(a(b|c)+,", ")"],
            &[if positive { "abcb" } else { "ax" }],
        )
    } else {
        computation(
            runtime,
            token,
            if positive {
                "nullable(())"
            } else {
                "nullable(a)"
            },
        )
    }
}

#[test]
fn regex_projection_matrix_preserves_direct_reverse_and_completed_boolean_domains() {
    for (name, source) in sources() {
        let (runtime, token) = install(&source);
        for value in [false, true] {
            let host = RholangHostProfileProvider::bool_to_host(value).unwrap();
            let ProjectionServiceOutput::Selected { results, selected_index } = project(
                &runtime,
                &token,
                "GuestBoolean",
                ProjectionDirectionV1::HostToGuest,
                &host,
            )
            .unwrap_or_else(|error| panic!("{name}: {error:?}")) else {
                panic!("{name}: reverse result")
            };
            assert_eq!(selected_index, None);
            assert_eq!(results.len(), 1);
            let expected = runtime
                .construct_template(
                    &token,
                    &[RuntimeTemplatePiece::Text(if value { "yes" } else { "no" }.into())],
                    &[],
                    Some("Bool"),
                    &BTreeMap::new(),
                )
                .unwrap();
            assert_eq!(results[0].term, expected, "{name}");
            assert_eq!(results[0].receipt.direction, ProjectionDirectionV1::HostToGuest);
            let ProjectionServiceOutput::Selected { results: forward, .. } = project(
                &runtime,
                &token,
                "GuestBoolean",
                ProjectionDirectionV1::GuestToHost,
                &results[0].term,
            )
            .unwrap() else {
                panic!("{name}: forward result")
            };
            assert_eq!(forward.len(), 1);
            assert_eq!(RholangHostProfileProvider::bool_from_host(&forward[0].term), Some(value));
            let completed = runtime
                .construct_template(
                    &token,
                    &[
                        RuntimeTemplatePiece::Text("doneBool(".into()),
                        RuntimeTemplatePiece::Hole(0),
                        RuntimeTemplatePiece::Text(")".into()),
                    ],
                    &[NamedRuntimeTemplateHole {
                        id: 0,
                        name: "value".into(),
                        category: Some("Bool".into()),
                    }],
                    Some("Computation"),
                    &BTreeMap::from([("value".into(), results[0].term.clone())]),
                )
                .unwrap();
            assert_eq!(
                completed,
                computation(
                    &runtime,
                    &token,
                    if value {
                        "doneBool(yes)"
                    } else {
                        "doneBool(no)"
                    }
                )
            );
            assert!(project(
                &runtime,
                &token,
                "CompletedBoolean",
                ProjectionDirectionV1::HostToGuest,
                &host
            )
            .is_err());
        }
        let wrong = RholangHostProfileProvider::string_to_host("true").unwrap();
        assert!(project(
            &runtime,
            &token,
            "GuestBoolean",
            ProjectionDirectionV1::HostToGuest,
            &wrong
        )
        .is_err());
        for full_match in [false, true] {
            for positive in [false, true] {
                let input = query(&runtime, &token, full_match, positive);
                assert!(matches!(
                    project(
                        &runtime,
                        &token,
                        "CompletedBoolean",
                        ProjectionDirectionV1::GuestToHost,
                        &input
                    )
                    .unwrap(),
                    ProjectionServiceOutput::Unmapped
                ));
                let evidence = runtime.prepare_where_predicate(
                    &token,
                    &input,
                    "Computation",
                    0,
                    0,
                    SemanticServiceLimits::default(),
                    || false,
                );
                assert_eq!(
                    evidence.verdict(),
                    if positive { Sat3::Sat } else { Sat3::Unsat },
                    "{name}: fullMatch={full_match}, positive={positive}, error={:?}",
                    evidence.error()
                );
                assert!(evidence.error().is_none());
                let report = runtime.execute_relation_observation(
                    RelationObservationRequest {
                        handle: &token,
                        relation_category: "Computation",
                        terminal_judgment: "CheckBooleanTerminal",
                        terminal_projection: "TerminalVerdict",
                        input: &input,
                        limits: SemanticServiceLimits::default(),
                    },
                    || false,
                );
                let complete = report
                    .outcome
                    .unwrap_or_else(|error| panic!("{name}: {error:?}"));
                assert_eq!(complete.len(), 1);
                let ProjectionServiceOutput::Selected { results, .. } = project(
                    &runtime,
                    &token,
                    "CompletedBoolean",
                    ProjectionDirectionV1::GuestToHost,
                    &complete[0].term,
                )
                .unwrap() else {
                    panic!("{name}: completed projection")
                };
                assert_eq!(results.len(), 1);
                assert_eq!(
                    RholangHostProfileProvider::bool_from_host(&results[0].term),
                    Some(positive)
                );
                assert_eq!(results[0].receipt.direction, ProjectionDirectionV1::GuestToHost);
            }
        }
    }
}

#[test]
fn regex_projection_matrix_refuses_mixed_unmapped_incomplete_and_exhausted_predicates() {
    for (name, source) in sources() {
        for mixed in [false, true] {
            let original = "True : (DoneBool (BTrue)) ~> true;";
            assert_eq!(source.matches(original).count(), 1);
            let replacement = if mixed {
                "True : (DoneBool (BTrue)) ~> true; Opposite : (DoneBool (BTrue)) ~> false;"
            } else {
                ""
            };
            let (runtime, token) = install(&source.replace(original, replacement));
            let completed = computation(&runtime, &token, "doneBool(yes)");
            let output = project(
                &runtime,
                &token,
                "CompletedBoolean",
                ProjectionDirectionV1::GuestToHost,
                &completed,
            )
            .unwrap();
            if mixed {
                let ProjectionServiceOutput::Selected { results, .. } = output else {
                    panic!("mixed roster")
                };
                let mut values = results
                    .iter()
                    .map(|result| RholangHostProfileProvider::bool_from_host(&result.term).unwrap())
                    .collect::<Vec<_>>();
                values.sort();
                assert_eq!(values, vec![false, true]);
            } else {
                assert!(matches!(output, ProjectionServiceOutput::Unmapped));
            }
            for full_match in [false, true] {
                let input = query(&runtime, &token, full_match, true);
                let evidence = runtime.prepare_where_predicate(
                    &token,
                    &input,
                    "Computation",
                    0,
                    0,
                    SemanticServiceLimits::default(),
                    || false,
                );
                assert_eq!(
                    evidence.verdict(),
                    Sat3::DontKnow,
                    "{name}: fullMatch={full_match}, mixed={mixed}, error={:?}",
                    evidence.error()
                );
                assert!(PredicateCommit::new(vec![evidence], None).is_none());
            }
        }
        let (runtime, token) = install(&source);
        for full_match in [false, true] {
            let input = query(&runtime, &token, full_match, true);
            for exhausted in [false, true] {
                let mut limits = SemanticServiceLimits::default();
                if exhausted {
                    limits.execution.work = 0;
                } else {
                    limits.execution.normalization_steps = 1;
                }
                let evidence = runtime.prepare_where_predicate(
                    &token,
                    &input,
                    "Computation",
                    0,
                    0,
                    limits,
                    || false,
                );
                assert_eq!(evidence.verdict(), Sat3::DontKnow, "{name}: exhausted={exhausted}");
                if exhausted {
                    assert!(matches!(
                        evidence.error(),
                        Some(InstalledSemanticError::Resource(
                            mettail_rholang_codegen::DynamicReflectionError::WorkLimit
                        ))
                    ));
                } else {
                    assert!(matches!(evidence.error(), Some(InstalledSemanticError::Undetermined(
                        mettail_dovetail_runtime::SemanticMatchUndetermined::NormalizationStepLimitExceeded))),
                        "{name}: {:?}", evidence.error());
                }
                assert!(PredicateCommit::new(vec![evidence], None).is_none());
            }
        }
    }
}

#[tokio::test]
async fn regex_projection_matrix_revocation_prevents_actual_reply_mutation() {
    use models::rhoapi::ListParWithRandom;

    for (name, source) in sources() {
        for full_match in [false, true] {
            let (runtime, token) = install(&source);
            let input = query(&runtime, &token, full_match, true);
            let evidence = runtime.prepare_where_predicate(
                &token,
                &input,
                "Computation",
                0,
                0,
                SemanticServiceLimits::default(),
                || false,
            );
            assert_eq!(evidence.verdict(), Sat3::Sat, "{name}: {:?}", evidence.error());
            let permit = PredicateCommit::new(vec![evidence], None).unwrap();
            let space = crate::speculation::publication_tests::new_space().await;
            let channel = new_gstring_par("regex-projection-publication".into(), Vec::new(), false);
            let data = ListParWithRandom {
                pars: vec![RholangHostProfileProvider::bool_to_host(true).unwrap()],
                random_state: vec![5; 32],
                ..ListParWithRandom::default()
            };
            let pending = space.produce_guarded(channel.clone(), data, false, &permit);
            runtime.revoke(&token).unwrap();
            assert_eq!(pending.await.unwrap_err(), RSpaceError::ProduceCommitDenied);
            assert!(space.get_data(&channel).await.unwrap().is_empty());
        }
    }
}
