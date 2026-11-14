use super::*;
use crate::installed_flt::InstalledFltAdapter;
use crate::language_install::tests::selected_projection::{fixture_source, revoke_fixture_host};
use mettail_dovetail_runtime::{SemanticInputDecision, SemanticProjectionEvidence};
use mettail_grammar_core::RuntimeTemplatePiece;
use proptest::prelude::*;
use std::collections::BTreeMap;

fn source(action: bool, carrier: bool, values: &[bool], empty: bool) -> String {
    let literal = if carrier { " = bool" } else { "" };
    let rewrites = if carrier {
        values
            .iter()
            .enumerate()
            .map(|(index, value)| format!("Step{index} : (Call) ~> {value};"))
            .collect::<String>()
    } else {
        String::new()
    };
    let projection = if carrier {
        "projection Boolean : Flag ~> host::Bool via carrier;".into()
    } else {
        let input = if empty { "Unknown" } else { "Call" };
        let rules = values
            .iter()
            .enumerate()
            .map(|(index, value)| format!("Project{index} : ({input}) ~> {value};"))
            .collect::<String>();
        format!("projection Boolean : Flag ~> host::Bool {{ {rules} }}")
    };
    let action_rule = if action {
        "Begin : (Start) ~> (Call);"
    } else {
        ""
    };
    let oslf = if action {
        r#", "oslf": {
          "effects":[{"name":"pure"}],
          "actions":[{"id":"begin","domain":["Flag"],"codomain":"Flag",
            "transition":["rewrite","Begin"],"effect":"pure","grade":"Flag","execution":"one_step"}],
          "observations":[{"name":"Started","action":"begin","result":"Flag"}]
        }"#
    } else {
        ""
    };
    format!(
        r#"Module CompletePredicate {{ Theory Predicate() {{
      Types {{ noadmit Flag{literal}; }}
      Terms {{ Start . |- "start" : Flag; Call . |- "call" : Flag; Unknown . |- "unknown" : Flag; }}
      Rewrites {{ {action_rule} {rewrites} {projection} }}
      Data({{"rights":["Parse","Construct","Match","Observe","ReflectAst","Reduce","Bridge"] {oslf}}})
    }} theory Predicate() }}"#
    )
}

fn term(runtime: &RholangLanguageRuntime, token: &Par, text: &str) -> Par {
    runtime
        .construct_template(
            token,
            &[RuntimeTemplatePiece::Text(text.into())],
            &[],
            Some("Flag"),
            &BTreeMap::new(),
        )
        .unwrap()
}

fn prepare(runtime: &RholangLanguageRuntime, token: &Par, input: &Par) -> PredicateEvidence {
    runtime.prepare_where_predicate(
        token,
        input,
        "Flag",
        0,
        0,
        SemanticServiceLimits::default(),
        || false,
    )
}

fn kernel_roster(
    runtime: &RholangLanguageRuntime,
    token: &Par,
    source: &Par,
    normalize: bool,
) -> Vec<(Option<SemanticRelationNormalFormReceipt>, Vec<SemanticProjectionReceipt>)> {
    let handle = runtime.resolve(token, LanguageRight::Observe).unwrap();
    let mut work = 0;
    let mut cancel = || false;
    let limits = SemanticServiceLimits::default();
    let mut budget = ReflectedCodecBudget::new(
        &mut work,
        limits.execution.work,
        limits.boundary_payload_bytes,
        &mut cancel,
    );
    let bundle = InstalledSemanticBundle::prepare(
        runtime.service().table(),
        &handle,
        &[LanguageRight::Observe, LanguageRight::Reduce],
        &mut budget,
    )
    .unwrap();
    let installed = bundle.installed();
    let adapter = InstalledFltAdapter::new(installed, &mut budget).unwrap();
    let (category, sort) = adapter.select_category("Flag", &mut budget).unwrap();
    let mut selected = select_boolean_projection(installed, sort, &mut budget)
        .unwrap()
        .unwrap();
    runtime
        .bind_boolean_carrier(installed, &mut selected, &mut budget)
        .unwrap();
    let input_limits = SemanticInputLimits {
        work: limits.execution.work,
        nodes: limits.execution.term_nodes,
        bytes: limits.execution.term_bytes,
    };
    let input = adapter
        .to_kernel(source, category, input_limits, &mut budget)
        .unwrap();
    let mut inputs = Vec::new();
    if normalize {
        let (decision, _) = bundle
            .execute_relation_accounted(sort, input, limits.execution, || false)
            .unwrap();
        let SemanticTransitionDecision::ProvenRelation(proven) = decision else {
            panic!("complete relation");
        };
        for (index, form) in proven.normal_forms().iter().enumerate() {
            let SemanticInputDecision::Proven(input) =
                proven.admit_output_at(index, input_limits, || false).0
            else {
                panic!("own normal-form input");
            };
            inputs.push((Some(form.receipt.clone()), input));
        }
    } else {
        inputs.push((None, input));
    }
    inputs
        .into_iter()
        .map(|(normalization, input)| {
            let (decision, _) = bundle.matcher.execute_rule_projection_accounted(
                SemanticProjectionExecutionRequest {
                    scalar_binding: selected.scalar_binding.as_ref(),
                    image: installed.projected_image().unwrap(),
                    projection: selected.projection,
                    direction: ProjectionDirectionV1::GuestToHost,
                    granted_rights: handle.rights(),
                    input,
                    limits: limits.execution,
                },
                || false,
            );
            let receipts = match decision {
                SemanticProjectionDecision::Proven(proven) => proven
                    .into_parts()
                    .1
                    .into_iter()
                    .map(|value| value.receipt)
                    .collect(),
                SemanticProjectionDecision::Refuted(SemanticMatchRefutation::NoTransition) => {
                    Vec::new()
                },
                _ => panic!("complete projection"),
            };
            (normalization, receipts)
        })
        .collect()
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(12))]
    #[test]
    fn named_boolean_selection_preserves_exact_identity_among_competing_relations(
        suffix in "[a-z]{0,8}", native in any::<bool>(), carrier in any::<bool>(),
    ) {
        let carrier = carrier && native;
        let first = format!("First{suffix}");
        let second = format!("Second{suffix}");
        let first_decl = format!("projection {first} : Flag ~> host::Bool {{ FirstRow : (Call) ~> false; }}");
        let second_decl = if carrier {
            format!("projection {second} : Flag ~> host::Bool via carrier;")
        } else {
            format!("projection {second} : Flag ~> host::Bool {{ SecondRow : (Call) ~> true; }}")
        };
        for reverse in [false, true] {
            let declarations = if reverse {
                format!("{second_decl} {first_decl}")
            } else {
                format!("{first_decl} {second_decl}")
            };
            let literal = if native { " = bool" } else { "" };
            let source = format!(r#"
Module NamedBooleanSelection {{ Theory Predicate() {{
  Types {{ noadmit Flag{literal}; noadmit Other; }}
  Terms {{ Call . |- "call" : Flag; OtherCall . |- "other" : Other; }}
  Rewrites {{
    projection Import : Flag <~ host::Bool {{ ImportRow : (Call) <~ true; }}
    {declarations}
    projection OtherProjection : Other ~> host::Bool {{ OtherRow : (OtherCall) ~> true; }}
  }}
  Data({{"rights":["Parse","Construct","Match","Observe","ReflectAst","Reduce","Bridge"]}})
}} theory Predicate() }}"#);
            let (runtime, token, _) = fixture_source(&source);
            let handle = runtime.resolve(&token, LanguageRight::Observe).unwrap();
            let mut work = 0;
            let mut cancel = || false;
            let limits = SemanticServiceLimits::default();
            let mut budget = ReflectedCodecBudget::new(
                &mut work, limits.execution.work, limits.boundary_payload_bytes, &mut cancel,
            );
            let bundle = InstalledSemanticBundle::prepare(
                runtime.service().table(), &handle,
                &[LanguageRight::Observe, LanguageRight::Reduce], &mut budget,
            ).unwrap();
            let installed = bundle.installed();
            let adapter = InstalledFltAdapter::new(installed, &mut budget).unwrap();
            let (_, sort) = adapter.select_category("Flag", &mut budget).unwrap();
            for (name, expected_carrier) in [(&first, false), (&second, carrier)] {
                let selected = select_named_boolean_projection(installed, sort, name, &mut budget)
                    .unwrap().unwrap();
                let core = installed.projected_core().unwrap();
                let declaration = &core.projections[selected.projection as usize];
                prop_assert_eq!(&declaration.name, name);
                prop_assert_eq!(selected.carrier, expected_carrier);
                prop_assert_eq!(selected.input_sort, sort);
                let relation = &installed.projected_image().unwrap().relations[selected.relation_index];
                prop_assert_eq!(relation.projection, selected.projection);
                prop_assert_eq!(relation.direction, ProjectionDirectionV1::GuestToHost);
                prop_assert_eq!(relation.input_sort, sort);
                prop_assert_eq!(relation.output_sort, selected.output_sort);
            }
            prop_assert!(matches!(select_boolean_projection(installed, sort, &mut budget),
                Err(InstalledSemanticError::InvalidSelection(_))));
            for missing in ["Missing", "Import", "OtherProjection"] {
                prop_assert!(select_named_boolean_projection(installed, sort, missing, &mut budget)
                    .unwrap().is_none());
            }
            let (_, other_sort) = adapter.select_category("Other", &mut budget).unwrap();
            let other = select_boolean_projection(installed, other_sort, &mut budget).unwrap().unwrap();
            prop_assert_eq!(&installed.projected_core().unwrap().projections[other.projection as usize].name,
                "OtherProjection");
        }
    }

    #[test]
    fn prepared_groups_equal_complete_kernel_rosters(
        values in proptest::collection::vec(any::<bool>(), 1..5), action in any::<bool>(),
        carrier in any::<bool>(), empty in any::<bool>(),
    ) {
        let empty = empty && !carrier;
        let (runtime, token, _) = fixture_source(&source(action, carrier, &values, empty));
        let input = term(&runtime, &token, if action { "start" } else { "call" });
        let evidence = prepare(&runtime, &token, &input);
        prop_assert!(evidence.error().is_none(), "{:?}", evidence.error());
        let expected_verdict = if empty || values.iter().any(|value| *value != values[0]) {
            Sat3::DontKnow
        } else if values[0] { Sat3::Sat } else { Sat3::Unsat };
        prop_assert_eq!(evidence.verdict(), expected_verdict);
        let groups = &evidence.0.predicate_receipts;
        if action {
            let Ok(PreparedSemanticOutput::Action(results)) = &evidence.0.outcome else { panic!("action outcome"); };
            let mut position = 0;
            for (source_index, result) in results.iter().enumerate() {
                for (normalization, projections) in kernel_roster(&runtime, &token, &result.term, carrier) {
                    let group = &groups[position];
                    prop_assert_eq!(group.source_index, source_index);
                    prop_assert_eq!(&group.normalization, &normalization);
                    prop_assert_eq!(&group.projections, &projections);
                    let key = normalization.as_ref().map_or(&result.receipt.output, |receipt| {
                        assert_eq!(receipt.input, result.receipt.output); &receipt.output
                    });
                    for receipt in &group.projections { prop_assert_eq!(&receipt.input, key); }
                    position += 1;
                }
            }
            prop_assert_eq!(groups.len(), position);
        } else {
            let Ok(PreparedSemanticOutput::PredicateRelation(receipts)) = &evidence.0.outcome else { panic!("relation outcome"); };
            let oracle = kernel_roster(&runtime, &token, &input, true);
            prop_assert_eq!(receipts.len(), oracle.len());
            prop_assert_eq!(groups.len(), oracle.len());
            for (index, (normalization, projections)) in oracle.iter().enumerate() {
                prop_assert_eq!(&receipts[index], normalization.as_ref().unwrap());
                prop_assert_eq!(groups[index].source_index, index);
                prop_assert!(groups[index].normalization.is_none());
                prop_assert_eq!(&groups[index].projections, projections);
                for receipt in projections { prop_assert_eq!(&receipt.input, &receipts[index].output); }
            }
        }
        for group in groups {
            for receipt in &group.projections {
                prop_assert_eq!(matches!(receipt.evidence, SemanticProjectionEvidence::Carrier { .. }), carrier);
            }
        }
    }

    #[test]
    fn repeated_action_sources_keep_outer_indices_and_complete_groups(
        copies in 2usize..5, values in proptest::collection::vec(any::<bool>(), 1..4),
    ) {
        let (runtime, token, _) = fixture_source(&source(true, true, &values, false));
        let input = term(&runtime, &token, "start");
        let action = runtime.execute_semantic(SemanticServiceRequest {
            handle: &token, input: &input, operation: SemanticOperation::Observe("Started"),
            limits: SemanticServiceLimits::default(),
        }, || false).outcome.unwrap();
        prop_assert_eq!(action.len(), 1);
        let repeated: Vec<_> = (0..copies).map(|_| SemanticServiceResult {
            term: action[0].term.clone(), receipt: action[0].receipt.clone(),
        }).collect();
        let expected = kernel_roster(&runtime, &token, &action[0].term, true);
        let handle = runtime.resolve(&token, LanguageRight::Observe).unwrap();
        let mut work = 0;
        let mut cancel = || false;
        let limits = SemanticServiceLimits::default();
        let mut budget = ReflectedCodecBudget::new(&mut work, limits.execution.work,
            limits.boundary_payload_bytes, &mut cancel);
        let bundle = InstalledSemanticBundle::prepare(runtime.service().table(), &handle,
            &[LanguageRight::Observe, LanguageRight::Reduce], &mut budget).unwrap();
        let (sort, _) = predicate_category_sort(bundle.installed(), "Flag", &mut budget).unwrap();
        let mut selected = select_boolean_projection(bundle.installed(), sort, &mut budget).unwrap().unwrap();
        runtime.bind_boolean_carrier(bundle.installed(), &mut selected, &mut budget).unwrap();
        let (groups, _) = prepare_projected_predicate_results(&bundle, &repeated, &selected,
            limits, &mut budget, &mut None).unwrap();
        prop_assert_eq!(groups.len(), copies * expected.len());
        let recover = |group: &PredicateReceiptGroup| repeated.get(group.source_index);
        for (index, group) in groups.iter().enumerate() {
            let source_index = index / expected.len();
            let (normalization, projections) = &expected[index % expected.len()];
            prop_assert_eq!(group.source_index, source_index);
            prop_assert_eq!(&group.normalization, normalization);
            prop_assert_eq!(&group.projections, projections);
            let recovered = recover(group).expect("stored group resolves its original source");
            prop_assert_eq!(&group.normalization.as_ref().unwrap().input, &recovered.receipt.output);
            prop_assert_eq!(&recovered.receipt, &repeated[source_index].receipt);
        }
        let absent = PredicateReceiptGroup {
            source_index: copies,
            normalization: groups[0].normalization.clone(),
            projections: groups[0].projections.clone(),
        };
        prop_assert!(recover(&absent).is_none());
    }
}

#[test]
fn carrier_preparation_keeps_no_prefix_after_late_cancellation_or_resource_failure() {
    let (runtime, token, _) = fixture_source(&source(true, true, &[true, false, true], false));
    let input = term(&runtime, &token, "start");
    let mut polls = 0;
    let success = runtime.prepare_where_predicate(
        &token,
        &input,
        "Flag",
        0,
        0,
        SemanticServiceLimits::default(),
        || {
            polls += 1;
            false
        },
    );
    assert!(success.error().is_none(), "{:?}", success.error());
    assert!(!success.0.predicate_receipts.is_empty());
    for cut in [1, polls / 2, polls - 2, polls - 1, polls] {
        let mut called = 0;
        let refused = runtime.prepare_where_predicate(
            &token,
            &input,
            "Flag",
            0,
            0,
            SemanticServiceLimits::default(),
            || {
                called += 1;
                called == cut
            },
        );
        assert!(refused.error().is_some(), "cut {cut}/{polls}");
        assert!(refused.0.predicate_receipts.is_empty());
        assert_eq!(refused.verdict(), Sat3::DontKnow);
        assert!(PredicateCommit::new(vec![refused], None).is_none());
    }
    let payload = success
        .0
        .usage
        .effective_limits
        .unwrap()
        .boundary_payload_bytes
        - success.remaining_bytes();
    for exact in [true, false] {
        let mut limits = SemanticServiceLimits::default();
        limits.execution.work = success.work();
        limits.boundary_payload_bytes = payload - usize::from(!exact);
        let result =
            runtime.prepare_where_predicate(&token, &input, "Flag", 0, 0, limits, || false);
        if exact {
            assert!(result.error().is_none(), "{:?}", result.error());
            assert_eq!(result.remaining_bytes(), 0);
            assert_eq!(result.0.predicate_receipts.len(), success.0.predicate_receipts.len());
        } else {
            assert!(matches!(
                result.error(),
                Some(InstalledSemanticError::Resource(DynamicReflectionError::PayloadByteLimit))
            ));
            assert!(result.0.predicate_receipts.is_empty());
            assert!(PredicateCommit::new(vec![result], None).is_none());
        }
    }
    for ceiling in [0, success.work() / 2, success.work() - 1] {
        let mut limits = SemanticServiceLimits::default();
        limits.execution.work = ceiling;
        let refused =
            runtime.prepare_where_predicate(&token, &input, "Flag", 0, 0, limits, || false);
        assert!(refused.error().is_some());
        assert!(refused.work() <= ceiling);
        assert!(refused.0.predicate_receipts.is_empty());
        assert!(PredicateCommit::new(vec![refused], None).is_none());
    }
}

#[test]
fn checked_carrier_predicate_rechecks_guest_and_exact_host_at_commit() {
    for revoke_host in [false, true] {
        let (mut runtime, token, _) = fixture_source(&source(true, true, &[true], false));
        let input = term(&runtime, &token, "start");
        let evidence = prepare(&runtime, &token, &input);
        assert_eq!(evidence.verdict(), Sat3::Sat, "{:?}", evidence.error());
        let publication = evidence.0.publication.as_ref().unwrap();
        assert!(publication.host_profile.is_some());
        assert!(publication.required.contains(&LanguageRight::Match));
        assert!(publication.required.contains(&LanguageRight::Construct));
        let guard = PredicateCommit::new(vec![evidence], None).unwrap();
        let mut mutations = 0;
        guard.with_commit(Box::new(|| mutations += 1)).unwrap();
        assert_eq!(mutations, 1);
        if revoke_host {
            revoke_fixture_host(&mut runtime);
        } else {
            runtime.revoke(&token).unwrap();
        }
        assert_eq!(
            guard.with_commit(Box::new(|| mutations += 1)),
            Err(RSpaceError::ProduceCommitDenied)
        );
        assert_eq!(mutations, 1);
    }
}

#[test]
fn carrier_metadata_does_not_replace_guest_or_host_rights() {
    use mettail_grammar_core::LanguageRights;
    let (runtime, token, _) = fixture_source(&source(true, true, &[true], false));
    let input = term(&runtime, &token, "start");
    for missing in [LanguageRight::Match, LanguageRight::Construct, LanguageRight::Bridge] {
        let mut evidence = prepare(&runtime, &token, &input);
        assert_eq!(evidence.verdict(), Sat3::Sat);
        let publication = evidence.0.publication.as_mut().unwrap();
        if missing == LanguageRight::Bridge {
            publication.host_profile = publication
                .host_profile
                .as_ref()
                .map(|host| host.attenuate(&LanguageRights::from_rights([])));
        } else {
            publication.handle = publication.handle.attenuate(&LanguageRights::from_rights(
                publication
                    .required
                    .iter()
                    .copied()
                    .filter(|right| *right != missing),
            ));
        }
        let guard = PredicateCommit::new(vec![evidence], None).unwrap();
        let mut mutations = 0;
        assert_eq!(
            guard.with_commit(Box::new(|| mutations += 1)),
            Err(RSpaceError::ProduceCommitDenied)
        );
        assert_eq!(mutations, 0);
    }
}

#[tokio::test]
async fn carrier_boolean_and_string_authority_guards_actual_space_mutation() {
    use models::rhoapi::{
        tagged_continuation::TaggedCont, BindPattern, ListParWithRandom, TaggedContinuation,
    };
    use models::rust::utils::{new_freevar_par, new_gint_par, new_gstring_par};
    use rspace_plus_plus::rspace::rspace_interface::ISpace;
    use std::collections::BTreeSet;
    for string in [false, true] {
        for matched in [false, true] {
            for revoke in 0..3 {
                let source = if string {
                    r#"Module CarrierText { Theory TextTheory() {
                      Types { noadmit Text = str; }
                      Terms { Mark . |- "mark" : Text; }
                      Rewrites {
                        projection Import : Text <~ host::Str via carrier;
                        projection Export : Text ~> host::Str via carrier;
                      }
                      Data({"rights":["Parse","Construct","Match","Observe","ReflectAst","Reduce","Bridge"]})
                    } theory TextTheory() }"#.to_owned()
                } else {
                    source(true, true, &[true], false)
                };
                let (mut runtime, token, _) = fixture_source(&source);
                let (guard, payload): (Box<dyn ProduceCommitGuard>, Par) = if string {
                    let host = crate::host_profile::RholangHostProfileProvider::string_to_host(
                        "λ carrier",
                    )
                    .unwrap();
                    let imported = runtime
                        .execute_projection(
                            ProjectionServiceRequest {
                                handle: &token,
                                projection: "Import",
                                direction: ProjectionDirectionV1::HostToGuest,
                                input: &host,
                                result_policy: ProjectionResultPolicy::Relation,
                                limits: SemanticServiceLimits::default(),
                            },
                            || false,
                        )
                        .outcome
                        .unwrap();
                    let ProjectionServiceOutput::Selected { results, .. } = imported else {
                        panic!("carrier import");
                    };
                    let prepared = runtime.prepare_projection(
                        ProjectionServiceRequest {
                            handle: &token,
                            projection: "Export",
                            direction: ProjectionDirectionV1::GuestToHost,
                            input: &results[0].term,
                            result_policy: ProjectionResultPolicy::Relation,
                            limits: SemanticServiceLimits::default(),
                        },
                        SemanticServicePrefix::default(),
                        || false,
                    );
                    let ProjectionServiceOutput::Selected { mut results, .. } =
                        prepared.outcome.unwrap()
                    else {
                        panic!("carrier export");
                    };
                    assert_eq!(results.len(), 1);
                    assert_eq!(results[0].term, host);
                    assert!(matches!(
                        results[0].receipt.evidence,
                        SemanticProjectionEvidence::Carrier {
                            carrier: TheoryLiteralCarrierV1::String
                        }
                    ));
                    (Box::new(prepared.publication.unwrap()), results.pop().unwrap().term)
                } else {
                    let input = term(&runtime, &token, "start");
                    let evidence = prepare(&runtime, &token, &input);
                    assert_eq!(evidence.verdict(), Sat3::Sat, "{:?}", evidence.error());
                    (
                        Box::new(PredicateCommit::new(vec![evidence], None).unwrap()),
                        new_gint_par(7, Vec::new(), false),
                    )
                };
                let space = crate::speculation::publication_tests::new_space().await;
                let channel = new_gstring_par("carrier-authority".into(), Vec::new(), false);
                let data = ListParWithRandom {
                    pars: vec![payload],
                    random_state: vec![7; 32],
                    ..ListParWithRandom::default()
                };
                if matched {
                    space
                        .consume(
                            vec![channel.clone()],
                            vec![BindPattern {
                                patterns: vec![new_freevar_par(0, Vec::new())],
                                remainder: None,
                                free_count: 1,
                            }],
                            TaggedContinuation {
                                tagged_cont: Some(TaggedCont::ScalaBodyRef(778)),
                                guard: None,
                                cost_authority: None,
                            },
                            false,
                            BTreeSet::new(),
                        )
                        .await
                        .unwrap();
                }
                let before = space
                    .get_waiting_continuations(vec![channel.clone()])
                    .await
                    .unwrap();
                let pending =
                    space.produce_guarded(channel.clone(), data.clone(), false, guard.as_ref());
                match revoke {
                    0 => (),
                    1 => runtime.revoke(&token).unwrap(),
                    2 => revoke_fixture_host(&mut runtime),
                    _ => unreachable!(),
                }
                let result = pending.await;
                let stored = space.get_data(&channel).await.unwrap();
                let waiting = space
                    .get_waiting_continuations(vec![channel.clone()])
                    .await
                    .unwrap();
                if revoke != 0 {
                    assert_eq!(result.unwrap_err(), RSpaceError::ProduceCommitDenied);
                    assert!(stored.is_empty());
                    assert_eq!(waiting, before);
                } else {
                    let result = result.unwrap();
                    assert_eq!(result.is_some(), matched);
                    assert!(waiting.is_empty());
                    if let Some((_, results, _)) = result {
                        assert_eq!(results.len(), 1);
                        assert_eq!(results[0].matched_datum, data);
                        assert!(stored.is_empty());
                    } else {
                        assert_eq!(stored.len(), 1);
                        assert_eq!(*stored[0].a, data);
                    }
                }
            }
        }
    }
}
