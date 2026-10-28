use super::*;
use crate::host_profile::RholangHostProfileProvider;
use crate::language_install::tests::selected_projection::{fixture, revoke_fixture_host};
use crate::semantic_wire::{decode_projection_result_v3, DecodedProjectionResult};

fn projection_request(
    token: &Par,
    input: Par,
    name: &str,
    reverse: bool,
    unique: bool,
    limits: SemanticServiceLimits,
) -> Vec<Par> {
    let mut work = 0;
    let mut cancel = || false;
    let mut budget = ReflectedCodecBudget::new(&mut work, 1000, 1000, &mut cancel);
    vec![wire_list(vec![
        new_gint_par(3, Vec::new(), false),
        token.clone(),
        new_gstring_par(name.into(), Vec::new(), false),
        new_gint_par(i64::from(reverse), Vec::new(), false),
        input,
        new_gint_par(i64::from(unique), Vec::new(), false),
        encode_limits_v1(limits, &mut budget).unwrap(),
        new_gstring_par("OUT".into(), Vec::new(), false),
    ])]
}

fn status(reply: &PreparedWireReply) -> (u64, SemanticWireUsage) {
    let fields = exact_list(&reply.payload[0]).unwrap();
    let mut work = 0;
    let mut cancel = || false;
    let mut budget = ReflectedCodecBudget::new(&mut work, 1000, 0, &mut cancel);
    assert_eq!(decode_u64(&fields[0], &mut budget), Ok(3));
    (
        decode_u64(&fields[1], &mut budget).unwrap(),
        decode_usage_v1(&fields[3], &mut budget).unwrap(),
    )
}

#[tokio::test]
async fn registered_projection_endpoint_roundtrips_both_directions_and_policies() {
    let (runtime, token, _) = fixture();
    let runtime = Arc::new(runtime);
    for value in [false, true] {
        let guest = runtime
            .construct_template(
                &token,
                &[RuntimeTemplatePiece::Text(if value { "on" } else { "off" }.into())],
                &[],
                Some("Flag"),
                &BTreeMap::new(),
            )
            .unwrap();
        for reverse in [false, true] {
            for unique in [false, true] {
                let host = RholangHostProfileProvider::bool_to_host(value).unwrap();
                let (input, expected) = if reverse {
                    (host, guest.clone())
                } else {
                    (guest.clone(), host)
                };
                let send = new_send_par(
                    LANGUAGE_SEMANTIC_BAND.channel(4, LANGUAGE_SEMANTIC_ABI_V3),
                    projection_request(
                        &token,
                        input,
                        if reverse { "ImportFlag" } else { "ExportFlag" },
                        reverse,
                        unique,
                        SemanticServiceLimits::default(),
                    ),
                    false,
                    Vec::new(),
                    false,
                    Vec::new(),
                    false,
                );
                let outputs =
                    crate::run::run_normalized_par_with_definitions_and_read_par_channels(
                        &send,
                        crate::language_install::language_runtime_definitions(Arc::clone(&runtime)),
                        &["OUT"],
                    )
                    .await
                    .unwrap();
                let public = outputs.get("OUT").unwrap();
                assert_eq!(public.len(), 1);
                let fields = exact_list(&public[0]).unwrap();
                let mut work = 0;
                let mut cancel = || false;
                let mut budget =
                    ReflectedCodecBudget::new(&mut work, 1_000_000, 1_000_000, &mut cancel);
                assert_eq!(decode_u64(&fields[0], &mut budget), Ok(3));
                assert_eq!(decode_u64(&fields[1], &mut budget), Ok(0));
                let DecodedProjectionResult::Selected { results, selected_index } =
                    decode_projection_result_v3(&fields[2], &mut budget).unwrap()
                else {
                    panic!("Selected")
                };
                assert_eq!(selected_index, unique.then_some(0));
                assert_eq!(results.len(), 1);
                assert_eq!(results[0].term.cmp(&expected), std::cmp::Ordering::Equal);
                assert_eq!(
                    results[0].receipt.direction,
                    if reverse {
                        ProjectionDirectionV1::HostToGuest
                    } else {
                        ProjectionDirectionV1::GuestToHost
                    }
                );
                let usage = decode_usage_v1(&fields[3], &mut budget).unwrap();
                assert!(usage.kernel_work.is_some_and(|kernel| kernel <= usage.work));
            }
        }
    }
}

#[test]
fn projection_reply_preserves_limits_cancellation_and_retained_authority() {
    for revoke_host in [false, true] {
        let (mut runtime, token, _) = fixture();
        let limits = SemanticServiceLimits::default();
        let input = RholangHostProfileProvider::bool_to_host(true).unwrap();
        let mut polls = 0;
        let reply = prepare_projection_reply(
            &runtime,
            projection_request(&token, input.clone(), "ImportFlag", true, true, limits),
            || {
                polls += 1;
                false
            },
        )
        .unwrap();
        let (code, usage) = status(&reply);
        assert_eq!(code, 0);
        let spent = usage.effective_limits.unwrap().boundary_payload_bytes
            - usage.remaining_boundary_payload_bytes;
        for (work, bytes, expected) in
            [(usage.work, spent, 0), (usage.work - 1, spent, 2), (usage.work, spent - 1, 2)]
        {
            let limits = SemanticServiceLimits {
                execution: SemanticTransitionLimits { work, ..limits.execution },
                boundary_payload_bytes: bytes,
            };
            let reply = prepare_projection_reply(
                &runtime,
                projection_request(&token, input.clone(), "ImportFlag", true, true, limits),
                || false,
            )
            .unwrap();
            let (code, usage) = status(&reply);
            assert_eq!(code, expected);
            assert!(usage.work <= work);
            assert!(usage.remaining_boundary_payload_bytes <= bytes);
        }
        for stop in [1, polls / 2, polls - 1, polls] {
            let mut seen = 0;
            let response = prepare_projection_reply(
                &runtime,
                projection_request(&token, input.clone(), "ImportFlag", true, true, limits),
                || {
                    seen += 1;
                    seen == stop
                },
            );
            if let Ok(reply) = response {
                assert_eq!(status(&reply).0, 2);
            }
        }
        if revoke_host {
            revoke_fixture_host(&mut runtime);
        } else {
            runtime.revoke(&token).unwrap();
        }
        let mut commits = 0;
        assert!(reply
            .publication
            .with_commit(Box::new(|| commits += 1))
            .is_err());
        assert_eq!(commits, 0);
    }
}

async fn construct_public(
    runtime: Arc<crate::language_install::RholangLanguageRuntime>,
    token: &Par,
    fill: Par,
) -> Result<Vec<Par>, String> {
    use crate::language_install::{encode_flt_construct_call, LANGUAGE_FLT_CONSTRUCT_ABI_V1};
    use mettail_rholang_codegen::LANGUAGE_FLT_CONSTRUCT_BAND;

    let request = encode_flt_construct_call(
        token.clone(),
        &[
            RuntimeTemplatePiece::Text("box(".into()),
            RuntimeTemplatePiece::Hole(0),
            RuntimeTemplatePiece::Text(")".into()),
        ],
        &[crate::language_install::NamedRuntimeTemplateHole {
            id: 0,
            name: "value".into(),
            category: Some("Flag".into()),
        }],
        "Holder",
        &BTreeMap::from([("value".into(), fill)]),
        new_gstring_par("CONSTRUCTED".into(), Vec::new(), false),
    );
    let send = new_send_par(
        LANGUAGE_FLT_CONSTRUCT_BAND.channel(0, LANGUAGE_FLT_CONSTRUCT_ABI_V1),
        vec![request],
        false,
        Vec::new(),
        false,
        Vec::new(),
        false,
    );
    let mut outputs = crate::run::run_normalized_par_with_definitions_and_read_par_channels(
        &send,
        crate::language_install::language_runtime_definitions(runtime),
        &["CONSTRUCTED"],
    )
    .await
    .map_err(|error| format!("{error:?}"))?;
    Ok(outputs.remove("CONSTRUCTED").unwrap_or_default())
}

#[tokio::test]
async fn projection_publication_guards_actual_matched_and_unmatched_space_mutation() {
    use crate::language_install::tests::selected_projection::{family_source, fixture_source};
    use models::rhoapi::{
        tagged_continuation::TaggedCont, BindPattern, ListParWithRandom, TaggedContinuation,
    };
    use models::rust::utils::new_freevar_par;
    use rspace_plus_plus::rspace::rspace_interface::ISpace;
    use std::collections::BTreeSet;

    let (foreign, _, foreign_installed) = fixture();
    let foreign_host = foreign_installed.projected_host_profile().unwrap();
    for matched in [false, true] {
        for revoke in 0..3 {
            for unmapped in [false, true] {
                let (mut runtime, token, _) = fixture_source(&family_source(&[false]));
                assert!(foreign
                    .service()
                    .table()
                    .authorize_host_profile(foreign_host, &[LanguageRight::Bridge])
                    .is_ok());
                assert!(runtime
                    .service()
                    .table()
                    .authorize_host_profile(foreign_host, &[LanguageRight::Bridge])
                    .is_err());
                let reply = prepare_projection_reply(
                    &runtime,
                    projection_request(
                        &token,
                        RholangHostProfileProvider::bool_to_host(unmapped).unwrap(),
                        "Choice",
                        true,
                        true,
                        SemanticServiceLimits::default(),
                    ),
                    || false,
                )
                .unwrap();
                assert_eq!(status(&reply).0, 0);
                let fields = exact_list(&reply.payload[0]).unwrap();
                let mut work = 0;
                let mut cancel = || false;
                let mut budget =
                    ReflectedCodecBudget::new(&mut work, 1_000_000, 1_000_000, &mut cancel);
                let decoded = decode_projection_result_v3(&fields[2], &mut budget).unwrap();
                assert_eq!(matches!(decoded, DecodedProjectionResult::Unmapped), unmapped);
                let space = crate::speculation::publication_tests::new_space().await;
                let channel = reply.channel;
                let data = ListParWithRandom {
                    pars: reply.payload,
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
                                tagged_cont: Some(TaggedCont::ScalaBodyRef(777)),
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
                let pending = space.produce_guarded(
                    channel.clone(),
                    data.clone(),
                    false,
                    reply.publication.as_ref(),
                );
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
                assert!(foreign
                    .service()
                    .table()
                    .authorize_host_profile(foreign_host, &[LanguageRight::Bridge])
                    .is_ok());
            }
        }
    }
}

#[tokio::test]
async fn public_projection_and_construction_recheck_their_separate_authorities() {
    for value in [false, true] {
        for revoke_host in [false, true] {
            let (runtime, token, _) = fixture();
            let mut runtime = Arc::new(runtime);
            let expected = runtime
                .construct_template(
                    &token,
                    &[RuntimeTemplatePiece::Text(
                        if value { "box(on)" } else { "box(off)" }.into(),
                    )],
                    &[],
                    Some("Holder"),
                    &BTreeMap::new(),
                )
                .unwrap();
            let host = RholangHostProfileProvider::bool_to_host(value).unwrap();
            let send = new_send_par(
                LANGUAGE_SEMANTIC_BAND.channel(4, LANGUAGE_SEMANTIC_ABI_V3),
                projection_request(
                    &token,
                    host.clone(),
                    "ImportFlag",
                    true,
                    true,
                    SemanticServiceLimits::default(),
                ),
                false,
                Vec::new(),
                false,
                Vec::new(),
                false,
            );
            let outputs = crate::run::run_normalized_par_with_definitions_and_read_par_channels(
                &send,
                crate::language_install::language_runtime_definitions(Arc::clone(&runtime)),
                &["OUT"],
            )
            .await
            .unwrap();
            let rows = outputs.get("OUT").unwrap();
            assert_eq!(rows.len(), 1);
            let fields = exact_list(&rows[0]).unwrap();
            let mut work = 0;
            let mut cancel = || false;
            let mut budget =
                ReflectedCodecBudget::new(&mut work, 1_000_000, 1_000_000, &mut cancel);
            assert_eq!(decode_u64(&fields[1], &mut budget), Ok(0));
            let DecodedProjectionResult::Selected { results, selected_index } =
                decode_projection_result_v3(&fields[2], &mut budget).unwrap()
            else {
                panic!("Selected")
            };
            assert_eq!(selected_index, Some(0));
            assert_eq!(results.len(), 1);
            let published = results[0].term.clone();
            assert!(construct_public(Arc::clone(&runtime), &token, host)
                .await
                .is_err());
            let retained = published.clone();
            let constructed = construct_public(Arc::clone(&runtime), &token, published.clone())
                .await
                .unwrap();
            assert_eq!(constructed, vec![expected]);
            if revoke_host {
                revoke_fixture_host(
                    Arc::get_mut(&mut runtime).expect("public call released its runtime"),
                );
                assert!(matches!(
                    runtime.resolve(&token, LanguageRight::Construct),
                    Err(crate::language_install::LanguageRuntimeError::Access(
                        mettail_grammar_core::LanguageAccessError::HostProfileUnavailable
                    ))
                ));
            } else {
                runtime.revoke(&token).unwrap();
                assert!(matches!(
                    runtime.resolve(&token, LanguageRight::Construct),
                    Err(crate::language_install::LanguageRuntimeError::UnknownHandle)
                ));
            }
            assert!(construct_public(runtime, &token, published.clone())
                .await
                .is_err());
            assert_eq!(published, retained);
        }
    }
}
