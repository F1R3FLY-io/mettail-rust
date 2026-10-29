use super::*;
use crate::language_install::tests::selected_projection::{family_source, fixture_source};
use mettail_grammar_core::TheoryRuleProgramId;
use proptest::prelude::*;

proptest! {
    #![proptest_config(ProptestConfig::with_cases(16))]

    #[test]
    fn generated_projection_candidate_checks_every_retained_coordinate(value in any::<bool>()) {
        let (runtime, token, installed) = fixture_source(&family_source(&[value, !value]));
        let handle = runtime.resolve(&token, LanguageRight::Match).unwrap();
        let image = installed.projected_image().unwrap();
        let host = runtime.service().table().authorize_host_profile(
            installed.projected_host_profile().unwrap(), &[LanguageRight::Bridge]).unwrap();
        let limits = SemanticTransitionLimits::from(installed.language_core().theory.limits);
        let input_limits = SemanticInputLimits {
            work: limits.work, nodes: limits.term_nodes, bytes: limits.term_bytes,
        };
        let mut work = 0;
        let mut cancelled = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, limits.work, limits.output_bytes, &mut cancelled);
        let (compiled, comparison_work) = runtime.service().compiled_scalar_host_profile().unwrap();
        let selected = select_projection(&installed, &host, compiled, comparison_work, "Choice",
            ProjectionDirectionV1::HostToGuest, &mut budget).unwrap();
        let source = RholangHostProfileProvider::bool_to_host(false).unwrap();
        let input = admit_host_input(selected.scalar, selected.relation.input_sort,
            &source, input_limits, &mut budget).unwrap();
        let expected = input.exact_key().as_bytes().to_vec();
        let matcher = SemanticTransitionMatcher::restore_projected_verified(
            installed.verified_projected_image().unwrap()).unwrap();
        let (decision, _) = matcher.execute_rule_projection_accounted(
            SemanticProjectionExecutionRequest {
                scalar_binding: None,
                image, projection: selected.relation.projection,
                direction: selected.relation.direction, granted_rights: handle.rights(),
                input, limits,
            }, || false);
        let SemanticProjectionDecision::Proven(mut proven) = decision else {
            return Err(TestCaseError::fail("complete source projection"));
        };
        prop_assert_eq!(proven.values.len(), 2);

        let output = runtime.execute_projection(ProjectionServiceRequest {
            handle: &token, projection: "Choice", direction: ProjectionDirectionV1::HostToGuest,
            input: &source, result_policy: ProjectionResultPolicy::Relation,
            limits: SemanticServiceLimits::default(),
        }, || false).outcome.unwrap();
        let ProjectionServiceOutput::Selected { results, selected_index } = output else {
            return Err(TestCaseError::fail("complete service relation"));
        };
        prop_assert_eq!(selected_index, None);
        let kernel_rows = proven.values.iter().map(|value|
            (&value.receipt.evidence, value.receipt.output.as_slice()))
            .collect::<Vec<_>>();
        let service_rows = results.iter().map(|value|
            (&value.receipt.evidence, value.receipt.output.as_slice()))
            .collect::<Vec<_>>();
        prop_assert_eq!(service_rows, kernel_rows);
        let check = |proven: &ProvenSemanticProjections, index| {
            let mut work = 0;
            let mut cancelled = || false;
            let mut budget = ReflectedCodecBudget::new(
                &mut work, limits.work, limits.output_bytes, &mut cancelled);
            check_candidate(&installed, selected.binding.relation_index(), Some(&selected.binding), proven, index, &expected, input_limits, &mut budget)
        };
        for index in 0..2 {
            let original = proven.values[index].clone();
            let sibling = proven.values[1 - index].clone();
            prop_assert!(check(&proven, index).is_ok());
            for field in 0..20 {
                let original_work = proven.work;
                let candidate = &mut proven.values[index];
                match field {
                    0 => candidate.receipt.projected_language_fingerprint[0] ^= 1,
                    1 => candidate.receipt.base_image_fingerprint[0] ^= 1,
                    2 => candidate.receipt.image_fingerprint[0] ^= 1,
                    3 => candidate.receipt.host_signature_fingerprint[0] ^= 1,
                    4 => candidate.receipt.host_codec_profile_fingerprint[0] ^= 1,
                    5 => candidate.receipt.projection = u32::MAX,
                    6 => candidate.receipt.direction = ProjectionDirectionV1::GuestToHost,
                    7 => candidate.receipt.input_sort = TheorySortId(u32::MAX),
                    8 => candidate.receipt.output_sort = TheorySortId(u32::MAX),
                    9 | 10 | 17 | 18 => {
                        let SemanticProjectionEvidence::Rule { source_occurrence, rule, .. } = &mut candidate.receipt.evidence else {
                            panic!("rule evidence")
                        };
                        let SemanticProjectionEvidence::Rule { source_occurrence: sibling_occurrence, rule: sibling_rule, .. } = &sibling.receipt.evidence else {
                            panic!("sibling rule evidence")
                        };
                        match field {
                            9 => *source_occurrence = u32::MAX,
                            10 => *rule = TheoryRuleProgramId(u32::MAX),
                            17 => *rule = *sibling_rule,
                            18 => *source_occurrence = *sibling_occurrence,
                            _ => unreachable!(),
                        }
                    },
                    11 => candidate.receipt.input.push(0),
                    12 => candidate.receipt.output = sibling.receipt.output.clone(),
                    13 => candidate.receipt.work ^= 1,
                    14 => candidate.output_sort = TheorySortId(u32::MAX),
                    15 => candidate.output = sibling.output,
                    16 => proven.work ^= 1,
                    19 => candidate.receipt.evidence = SemanticProjectionEvidence::Carrier {
                        carrier: TheoryLiteralCarrierV1::Boolean,
                    },
                    _ => unreachable!(),
                }
                prop_assert!(check(&proven, index).is_err(), "index={index}, field={field}");
                proven.work = original_work;
                prop_assert!(check(&proven, 1 - index).is_ok(), "unmodified sibling field={field}");
                proven.values[index] = original.clone();
                prop_assert!(check(&proven, index).is_ok(), "restored index={index}, field={field}");
            }
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(16))]

    #[test]
    fn checked_carrier_factory_matches_source_and_preserves_its_owner(
        category in "[A-Z][a-z]{0,10}",
        string_carrier in any::<bool>(),
        reverse_order in any::<bool>(),
        payload in prop::collection::vec(any::<char>(), 0..32),
        boolean in any::<bool>(),
    ) {
        let (native, host_sort, carrier) = if string_carrier {
            ("str", "Str", TheoryLiteralCarrierV1::String)
        } else {
            ("bool", "Bool", TheoryLiteralCarrierV1::Boolean)
        };
        let export = format!("projection Export : {category} ~> host::{host_sort} via carrier;");
        let import = format!("projection Import : {category} <~ host::{host_sort} via carrier;");
        let declarations = if reverse_order { format!("{import} {export}") }
            else { format!("{export} {import}") };
        let source = format!(r#"
Module CheckedCarrier {{
  Theory Native() {{
    Types {{ noadmit {category} = {native}; }}
    Terms {{ Mark . |- "mark" : {category}; }}
    Rewrites {{ {declarations} }}
    Data({{"rights":["Parse","Construct","Match","Observe","ReflectAst","Reduce","Bridge"]}})
  }}
  theory Native()
}}
"#);
        let (runtime, token, installed) = fixture_source(&source);
        let host = runtime.service().table().authorize_host_profile(
            installed.projected_host_profile().unwrap(), &[LanguageRight::Bridge]).unwrap();
        let (compiled, comparison_work) = runtime.service().compiled_scalar_host_profile().unwrap();
        let descriptor: mettail_grammar_core::ProjectionHostScalarCodecDescriptorV1 =
            postcard::from_bytes(&host.record().payload.codec.descriptor).unwrap();
        let expected_entry = descriptor.entries.iter().find(|entry| entry.sort == host_sort).unwrap();
        let mut retained = Vec::new();
        for (name, direction) in [("Export", ProjectionDirectionV1::GuestToHost),
            ("Import", ProjectionDirectionV1::HostToGuest)] {
            let mut events = Vec::new();
            let (binding, rights) = CheckedScalarProjectionV1::select(
                &installed, &host, compiled, comparison_work, name, direction,
                |work, bytes| { events.push((work, bytes)); Ok::<(), usize>(()) }).unwrap();
            prop_assert!(binding.is_carrier());
            prop_assert!(binding.same_image(installed.projected_image().unwrap()));
            prop_assert_eq!(binding.scalar_entry(), expected_entry);
            prop_assert_eq!(&binding.scalar_entry().carrier, &carrier);
            prop_assert_eq!(binding.semantic_key_abi(), descriptor.semantic_key_abi);
            prop_assert_eq!(rights, vec![LanguageRight::Match, LanguageRight::Construct]);
            let expected_index = usize::from((name == "Export") == reverse_order);
            prop_assert_eq!(binding.relation().projection as usize, expected_index);
            prop_assert_eq!(binding.relation().direction, direction);
            prop_assert!(binding.relation().dispatch_action.is_none());
            let guest_sort = TheorySortId(0);
            let host_index = host.record().payload.sorts.iter().position(|sort| sort.name == host_sort).unwrap();
            let host_sort_id = TheorySortId((installed.language_core().theory.sorts.len() + host_index) as u32);
            let expected_sorts = match direction {
                ProjectionDirectionV1::GuestToHost => (guest_sort, host_sort_id),
                ProjectionDirectionV1::HostToGuest => (host_sort_id, guest_sort),
            };
            prop_assert_eq!((binding.relation().input_sort, binding.relation().output_sort), expected_sorts);
            for cut in 0..events.len() {
                let mut accepted = Vec::new();
                let result = CheckedScalarProjectionV1::select(
                    &installed, &host, compiled, comparison_work, name, direction,
                    |work, bytes| {
                        if accepted.len() == cut { return Err(cut); }
                        accepted.push((work, bytes));
                        Ok(())
                    });
                prop_assert!(matches!(result, Err(ScalarProjectionSelectionError::Resource(index)) if index == cut));
                prop_assert_eq!(accepted.as_slice(), &events[..cut]);
            }
            for (wrong_name, wrong_direction) in [("Absent", direction),
                (name, match direction {
                    ProjectionDirectionV1::GuestToHost => ProjectionDirectionV1::HostToGuest,
                    ProjectionDirectionV1::HostToGuest => ProjectionDirectionV1::GuestToHost,
                })] {
                prop_assert!(CheckedScalarProjectionV1::select(
                    &installed, &host, compiled, comparison_work, wrong_name, wrong_direction,
                    |_, _| Ok::<(), ()>(())).is_err());
            }
            let copied = binding.image().clone();
            prop_assert!(!binding.same_image(&copied));
            let literal = if string_carrier {
                TheoryLiteralV1::String(payload.iter().collect())
            } else {
                TheoryLiteralV1::Boolean(boolean)
            };
            let input_operator = mettail_dovetail_runtime::theory_operator_to_machine(
                &TheoryImageOperatorV1::Literal { sort: expected_sorts.0, value: literal.clone() });
            let output_operator = mettail_dovetail_runtime::theory_operator_to_machine(
                &TheoryImageOperatorV1::Literal { sort: expected_sorts.1, value: literal });
            let expected_input = dovetail::key::ContentKey::tree(&input_operator, Vec::new());
            let expected_output = dovetail::key::ContentKey::tree(&output_operator, Vec::new());
            prop_assert_eq!(expected_input.len(), expected_output.len());
            let input_limits = SemanticInputLimits { work: 1_000_000, nodes: 1, bytes: expected_input.len() };
            let make_input = || {
                let mut graph = dovetail::egraph::EGraph::with_config(dovetail::egraph::EGraphConfig { max_nodes: 1 });
                let root = graph.add(dovetail::egraph::ENode::leaf(input_operator.clone()));
                match SemanticTransitionInput::admit(graph, root, input_limits, || false) {
                    SemanticInputDecision::Proven(input) => input,
                    _ => panic!("independent native input admission"),
                }
            };
            let limits = SemanticTransitionLimits {
                work: 1_000_000, normalization_steps: 0, outputs: 1, frontier: 0,
                proofs: 0, proof_nodes: 0, term_nodes: 1, term_bytes: expected_input.len(),
                output_nodes: 1, output_bytes: expected_output.len(),
            };
            let rights = mettail_grammar_core::LanguageRights::from_rights(
                [LanguageRight::Match, LanguageRight::Construct]);
            let matcher = SemanticTransitionMatcher::restore_projected_verified(
                installed.verified_projected_image().unwrap()).unwrap();
            let run = |limits, image: &mettail_grammar_core::ProjectedTheorySemanticImageV1,
                       matcher: &SemanticTransitionMatcher, scalar_binding: Option<&CheckedScalarProjectionV1>,
                       rights: &mettail_grammar_core::LanguageRights, cancel: &mut dyn FnMut() -> bool| {
                matcher.execute_rule_projection_accounted(SemanticProjectionExecutionRequest {
                    image, projection: binding.relation().projection, direction,
                    scalar_binding, granted_rights: rights, input: make_input(), limits,
                }, cancel)
            };
            let mut polls = 0;
            let (decision, aggregate) = run(limits, binding.image(), &matcher, Some(&binding), &rights,
                &mut || { polls += 1; false });
            let SemanticProjectionDecision::Proven(mut proven) = decision else {
                return Err(TestCaseError::fail("checked native carrier transport"));
            };
            prop_assert_eq!(proven.values.len(), 1);
            prop_assert_eq!(proven.work, aggregate);
            use dovetail::key::SemanticHash;
            let mut framed = Vec::new();
            output_operator.write_content(&mut framed);
            let text_bytes = if string_carrier { payload.iter().collect::<String>().len() } else { 0 };
            let node_reservation = 4 * framed.len() + 13;
            let expected_work = make_input().admission_work() + 4 + 2 * text_bytes as u64
                + node_reservation as u64 + 3 * expected_input.len() as u64;
            prop_assert_eq!(aggregate, expected_work);
            let mut charges = vec![0usize, 1];
            if string_carrier { charges.extend([text_bytes, text_bytes]); }
            charges.extend([node_reservation, expected_input.len(), 1, 1, 2 * expected_input.len(), 1, 0]);
            prop_assert_eq!(polls, charges.len());
            prop_assert!(matches!(run(SemanticTransitionLimits { work: expected_work, ..limits },
                binding.image(), &matcher, Some(&binding), &rights, &mut || false).0,
                SemanticProjectionDecision::Proven(_)), "exact logical work admits the complete result");
            let output = &proven.values[0];
            prop_assert_eq!(&output.receipt.input, expected_input.as_bytes());
            prop_assert_eq!(&output.receipt.output, expected_output.as_bytes());
            prop_assert_eq!(output.receipt.work, aggregate);
            prop_assert_eq!(&output.receipt.evidence, &SemanticProjectionEvidence::Carrier { carrier: carrier.clone() });
            prop_assert_eq!(output.substitution.iter().len(), 0);
            let (admitted, _) = proven.admit_output_at(0, input_limits, || false);
            let SemanticInputDecision::Proven(admitted) = admitted else {
                return Err(TestCaseError::fail("carrier output own-root admission"));
            };
            prop_assert_eq!(admitted.exact_key(), &expected_output);
            for extra in [0, 1] {
                let boundary = SemanticTransitionLimits {
                    term_bytes: expected_input.len() + extra,
                    output_bytes: expected_output.len() + extra,
                    ..limits
                };
                prop_assert!(matches!(run(boundary, binding.image(), &matcher, Some(&binding), &rights,
                    &mut || false).0, SemanticProjectionDecision::Proven(_)));
            }
            for boundary in [
                SemanticTransitionLimits { term_bytes: expected_input.len() - 1, ..limits },
                SemanticTransitionLimits { output_bytes: expected_output.len() - 1, ..limits },
                SemanticTransitionLimits { term_nodes: 0, ..limits },
                SemanticTransitionLimits { output_nodes: 0, ..limits },
                SemanticTransitionLimits { outputs: 0, ..limits },
                SemanticTransitionLimits { work: aggregate - 1, ..limits },
            ] {
                let (decision, charged) = run(boundary, binding.image(), &matcher, Some(&binding), &rights, &mut || false);
                prop_assert!(matches!(decision, SemanticProjectionDecision::Undetermined { .. }), "resource refusal is undetermined");
                prop_assert!(charged >= make_input().admission_work());
                prop_assert!(charged <= aggregate);
            }
            for cut in 0..polls {
                let mut index = 0;
                let (decision, charged) = run(limits, binding.image(), &matcher, Some(&binding), &rights,
                    &mut || { let cancel = index == cut; index += 1; cancel });
                prop_assert!(matches!(decision, SemanticProjectionDecision::Undetermined {
                    reason: SemanticMatchUndetermined::Cancelled, ..
                }), "cancellation cannot publish a result");
                prop_assert_eq!(charged, make_input().admission_work()
                    + charges[..cut].iter().map(|charge| *charge as u64).sum::<u64>());
            }
            let raw_matcher = SemanticTransitionMatcher::restore_projected(binding.image()).unwrap();
            for (image, matcher, supplied) in [
                (&copied, &matcher, Some(&binding)),
                (binding.image(), &raw_matcher, Some(&binding)),
                (binding.image(), &matcher, None),
            ] {
                prop_assert!(!matches!(run(limits, image, matcher, supplied, &rights, &mut || false).0,
                    SemanticProjectionDecision::Proven(_)));
            }
            for field in 0..10 {
                let mut changed = binding.image().clone();
                match field {
                    0 => changed.abi ^= 1,
                    1 => changed.projected_language_fingerprint[0] ^= 1,
                    2 => changed.base_image_fingerprint[0] ^= 1,
                    3 => changed.host_signature_fingerprint[0] ^= 1,
                    4 => changed.host_codec_profile_fingerprint[0] ^= 1,
                    5 => changed.relations[binding.relation_index()].input_sort.0 ^= 1,
                    6 => changed.relations[binding.relation_index()].output_sort.0 ^= 1,
                    7 => changed.relations[binding.relation_index()].projection ^= 1,
                    8 => changed.relations[binding.relation_index()].direction = match direction {
                        ProjectionDirectionV1::GuestToHost => ProjectionDirectionV1::HostToGuest,
                        ProjectionDirectionV1::HostToGuest => ProjectionDirectionV1::GuestToHost,
                    },
                    9 => changed.relations[binding.relation_index()].body = ProjectionRelationBodyImageV1::Rules(Vec::new()),
                    _ => unreachable!(),
                }
                prop_assert_eq!(&changed.execution, &binding.image().execution);
                prop_assert!(!matches!(run(limits, &changed, &matcher, Some(&binding), &rights, &mut || false).0,
                    SemanticProjectionDecision::Proven(_)));
            }
            let (other_name, other_direction) = if name == "Export" {
                ("Import", ProjectionDirectionV1::HostToGuest)
            } else { ("Export", ProjectionDirectionV1::GuestToHost) };
            let (other, _) = CheckedScalarProjectionV1::select(&installed, &host, compiled, comparison_work,
                other_name, other_direction, |_, _| Ok::<(), ()>(())).unwrap();
            prop_assert!(!matches!(run(limits, binding.image(), &matcher, Some(&other), &rights, &mut || false).0,
                SemanticProjectionDecision::Proven(_)));
            let wrong_kind = if string_carrier { TheoryLiteralV1::Boolean(boolean) }
                else { TheoryLiteralV1::String(payload.iter().collect()) };
            let mut invalid_operators: Vec<_> = [
                TheoryImageOperatorV1::Literal { sort: expected_sorts.1,
                    value: if string_carrier { TheoryLiteralV1::String(payload.iter().collect()) } else { TheoryLiteralV1::Boolean(boolean) } },
                TheoryImageOperatorV1::Literal { sort: expected_sorts.0, value: wrong_kind },
                TheoryImageOperatorV1::Literal { sort: expected_sorts.0, value: TheoryLiteralV1::Integer(i128::MIN) },
                TheoryImageOperatorV1::Literal { sort: expected_sorts.0, value: TheoryLiteralV1::Integer(i128::MAX) },
            ].iter().map(mettail_dovetail_runtime::theory_operator_to_machine).collect();
            let malformed_literal = mettail_dovetail_runtime::theory_operator_to_machine(&TheoryImageOperatorV1::Literal {
                sort: expected_sorts.0, value: if string_carrier { TheoryLiteralV1::String("x".into()) } else { TheoryLiteralV1::Boolean(false) },
            });
            let mut segments = malformed_literal.payload_segments().to_vec();
            *segments[1].last_mut().unwrap() = if string_carrier { 255 } else { 2 };
            invalid_operators.push(dovetail::key::FramedSemanticOperator::new(malformed_literal.stable_discriminant(), segments));
            for operator in invalid_operators {
                let mut graph = dovetail::egraph::EGraph::with_config(dovetail::egraph::EGraphConfig { max_nodes: 1 });
                let root = graph.add(dovetail::egraph::ENode::leaf(operator));
                let admitted = SemanticTransitionInput::admit(graph, root, SemanticInputLimits {
                    work: 1_000_000, nodes: 1, bytes: 1_000_000,
                }, || false);
                if let SemanticInputDecision::Proven(input) = admitted {
                    let decision = matcher.execute_rule_projection_accounted(SemanticProjectionExecutionRequest {
                        image: binding.image(), projection: binding.relation().projection, direction,
                        scalar_binding: Some(&binding), granted_rights: &rights, input,
                        limits: SemanticTransitionLimits { term_bytes: 1_000_000, output_bytes: 1_000_000, ..limits },
                    }, || false).0;
                    prop_assert!(matches!(decision, SemanticProjectionDecision::Refuted(_)
                        | SemanticProjectionDecision::Undetermined { reason: SemanticMatchUndetermined::InvalidImageEvidence, .. }), "invalid native input has no result");
                } else { return Err(TestCaseError::fail("closed malformed frame must reach its typed admission boundary")); }
                prop_assert!(matches!(run(limits, binding.image(), &matcher, Some(&binding), &rights, &mut || false).0,
                    SemanticProjectionDecision::Proven(_)));
            }
            for retained_right in [LanguageRight::Match, LanguageRight::Construct] {
                let rights = mettail_grammar_core::LanguageRights::from_rights([retained_right]);
                prop_assert!(matches!(run(limits, binding.image(), &matcher, Some(&binding), &rights, &mut || false).0,
                    SemanticProjectionDecision::Refuted(_)));
            }
            if direction == ProjectionDirectionV1::HostToGuest {
                let host_value = if string_carrier {
                    RholangHostProfileProvider::string_to_host(&payload.iter().collect::<String>()).unwrap()
                } else {
                    RholangHostProfileProvider::bool_to_host(boolean).unwrap()
                };
                let wrong_host = if string_carrier { RholangHostProfileProvider::bool_to_host(boolean).unwrap() }
                    else { RholangHostProfileProvider::string_to_host("wrong kind").unwrap() };
                for invalid in [wrong_host, crate::language_install::private_name(vec![3; 32]),
                    models::rust::utils::new_freevar_par(0, Vec::new()),
                    models::rust::utils::new_gint_par(i64::MIN, Vec::new(), false),
                    models::rust::utils::new_gint_par(i64::MAX, Vec::new(), false)] {
                    prop_assert!(runtime.execute_projection(ProjectionServiceRequest {
                        handle: &token, projection: "Import", direction, input: &invalid,
                        result_policy: ProjectionResultPolicy::Relation, limits: SemanticServiceLimits::default(),
                    }, || false).outcome.is_err(), "invalid public native input is refused");
                }
                let imported = runtime.execute_projection(ProjectionServiceRequest {
                    handle: &token, projection: "Import", direction,
                    input: &host_value, result_policy: ProjectionResultPolicy::Relation,
                    limits: SemanticServiceLimits::default(),
                }, || false).outcome.map_err(|error| TestCaseError::fail(format!("carrier import: {error:?}")))?;
                let ProjectionServiceOutput::Selected { results, selected_index } = imported else {
                    return Err(TestCaseError::fail("complete carrier import"));
                };
                prop_assert_eq!(selected_index, None);
                prop_assert_eq!(results.len(), 1);
                prop_assert_eq!(&results[0].receipt.input, expected_input.as_bytes());
                prop_assert_eq!(&results[0].receipt.output, expected_output.as_bytes());
                let exported = runtime.execute_projection(ProjectionServiceRequest {
                    handle: &token, projection: "Export", direction: ProjectionDirectionV1::GuestToHost,
                    input: &results[0].term, result_policy: ProjectionResultPolicy::UniqueValue,
                    limits: SemanticServiceLimits::default(),
                }, || false).outcome.map_err(|error| TestCaseError::fail(format!("carrier export: {error:?}")))?;
                let ProjectionServiceOutput::Selected { results: restored, selected_index } = exported else {
                    return Err(TestCaseError::fail("complete carrier export"));
                };
                prop_assert_eq!(restored.len(), 1);
                prop_assert_eq!(selected_index, Some(0));
                prop_assert_eq!(&restored[0].term, &host_value);
                prop_assert_eq!(&restored[0].receipt.input, &results[0].receipt.output);
                prop_assert_eq!(&restored[0].receipt.output, &results[0].receipt.input);
            }
            let mut selection_work = 0;
            let mut cancel = || false;
            let mut selection_budget = ReflectedCodecBudget::new(
                &mut selection_work, 1_000_000, 1_000_000, &mut cancel);
            let selected = select_projection(&installed, &host, compiled, comparison_work,
                name, direction, &mut selection_budget).unwrap();
            let check = |proven: &ProvenSemanticProjections| {
                let mut work = 0;
                let mut cancel = || false;
                let mut budget = ReflectedCodecBudget::new(&mut work, 1_000_000, 1_000_000, &mut cancel);
                check_candidate(&installed, selected.binding.relation_index(), Some(&selected.binding), proven, 0, expected_input.as_bytes(), input_limits, &mut budget)
            };
            prop_assert!(check(&proven).is_ok());
            let original = proven.values[0].clone();
            for field in 0..4 {
                match field {
                    0 => proven.values[0].receipt.evidence = SemanticProjectionEvidence::Carrier {
                        carrier: TheoryLiteralCarrierV1::Integer,
                    },
                    1 => proven.values[0].receipt.evidence = SemanticProjectionEvidence::Rule {
                        source_occurrence: 0, rule: TheoryRuleProgramId(0),
                        resource: mettail_dovetail_runtime::SemanticResourceReceipt::NoSemanticGrade,
                        premises: Vec::new(),
                    },
                    2 => proven.values[0].receipt.output.push(0),
                    3 => proven.values[0].receipt.input.push(0),
                    _ => unreachable!(),
                }
                prop_assert!(check(&proven).is_err(), "carrier field={field}");
                proven.values[0] = original.clone();
                prop_assert!(check(&proven).is_ok());
            }
            retained.push(binding);
        }
        drop(installed);
        drop(runtime);
        for binding in &retained {
            prop_assert!(binding.same_image(binding.image()));
            prop_assert_eq!(binding.scalar_entry(), expected_entry);
            prop_assert!(matches!(binding.relation().body, ProjectionRelationBodyImageV1::Carrier));
        }
    }
}

struct ExactTestProvider {
    record: Vec<u8>,
    descriptor: Vec<u8>,
    manifest: mettail_grammar_core::RuntimeCapabilityManifest,
}

impl mettail_grammar_core::ProjectionHostCodecProvider for ExactTestProvider {
    fn compiled_record(&self) -> &[u8] {
        &self.record
    }
    fn capability_manifest(
        &self,
        key: &mettail_grammar_core::RuntimeCapabilityKey,
    ) -> Option<mettail_grammar_core::RuntimeCapabilityManifest> {
        (key == &self.manifest.key).then(|| self.manifest.clone())
    }
    fn admits_exact_descriptor(&self, descriptor: &[u8]) -> bool {
        descriptor == self.descriptor
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(8))]
    #[test]
    fn scalar_factory_compares_complete_admitted_profile_and_manifest(nonce in 1u8..=255) {
        use mettail_grammar_core::{InstalledLanguageTable, LanguageRights,
            ProjectionHostProfileRecordV1, ProjectionHostScalarCodecDescriptorV1,
            ProjectionHostScalarDomainV1, ProjectionHostScalarRouteV1};
        let source = r#"Module ProfileBinding { Theory Native() {
          Types { noadmit Flag = bool; }
          Terms { Mark . |- "mark" : Flag; }
          Rewrites { projection Export : Flag ~> host::Bool via carrier; }
          Data({"rights":["Parse","Construct","Match","Observe","ReflectAst","Reduce","Bridge"]})
        } theory Native() }"#;
        let (runtime, _, installed) = fixture_source(source);
        let (compiled, comparison_work) = runtime.service().compiled_scalar_host_profile().unwrap();
        for mutation in 0..10 {
            let mut payload = compiled.record().payload.clone();
            let mut manifest = compiled.manifest().clone();
            let mut descriptor: ProjectionHostScalarCodecDescriptorV1 = postcard::from_bytes(&payload.codec.descriptor).unwrap();
            let index = descriptor.entries.iter().position(|entry| entry.sort == "Bool").unwrap();
            match mutation {
                0 => (),
                1 => manifest.cost.maximum ^= u64::from(nonce),
                2 => { payload.codec.implementation_commitment[0] ^= nonce; manifest.code_commitment = payload.codec.implementation_commitment; },
                3 => descriptor.semantic_key_abi = Some(descriptor.semantic_key_abi.unwrap_or(0) ^ u16::from(nonce)),
                4 => descriptor.entries[index].native_type.push_str(&nonce.to_string()),
                5 => descriptor.entries[index].domain = ProjectionHostScalarDomainV1::AllValues,
                6 => match &mut descriptor.entries[index].route {
                    ProjectionHostScalarRouteV1::ClosedData { grammar_category_id } => *grammar_category_id ^= u32::from(nonce),
                    ProjectionHostScalarRouteV1::SemanticTransit { operator_discriminant, .. } => *operator_discriminant ^= u32::from(nonce),
                },
                7 => { descriptor.entries.remove(index); },
                8 => descriptor.entries.push(descriptor.entries[index].clone()),
                9 => descriptor.entries[index].carrier = TheoryLiteralCarrierV1::String,
                _ => unreachable!(),
            }
            payload.codec.descriptor = postcard::to_allocvec(&descriptor).unwrap();
            let record = ProjectionHostProfileRecordV1::new(payload).unwrap();
            let bytes = record.canonical_bytes().unwrap();
            let provider = Arc::new(ExactTestProvider { record: bytes.clone(), descriptor: record.payload.codec.descriptor.clone(), manifest });
            let table = InstalledLanguageTable::new();
            let grant = table.install_host_profile(&bytes, provider, LanguageRights::from_rights([LanguageRight::Bridge])).unwrap();
            let snapshot = table.authorize_host_profile(&grant.handle, &[LanguageRight::Bridge]).unwrap();
            let mut events = Vec::new();
            let result = CheckedScalarProjectionV1::select(&installed, &snapshot, compiled, comparison_work,
                "Export", ProjectionDirectionV1::GuestToHost, |work, bytes| { events.push((work, bytes)); Ok::<(), ()>(()) });
            if mutation == 0 {
                prop_assert!(result.is_ok());
                prop_assert!(events.len() > 1);
            } else {
                prop_assert!(matches!(result, Err(ScalarProjectionSelectionError::InvalidSelection(
                    "selected host profile has no matching compiled scalar codec"))));
                prop_assert_eq!(events, vec![(comparison_work, 0)]);
                prop_assert!(CheckedScalarProjectionV1::select(&installed, compiled, compiled, comparison_work,
                    "Export", ProjectionDirectionV1::GuestToHost, |_, _| Ok::<(), ()>(())).is_ok());
            }
        }
    }
}

#[test]
fn carrier_service_refuses_foreign_owners_wrong_categories_and_missing_numeric_codec() {
    use mettail_grammar_core::RuntimeTemplatePiece;
    use std::collections::BTreeMap;
    for string in [false, true] {
        let (native, host) = if string {
            ("str", "Str")
        } else {
            ("bool", "Bool")
        };
        let source = format!(
            r#"Module CarrierOwners {{ Theory Native() {{
          Types {{ noadmit Value = {native}; noadmit Other; }}
          Terms {{ Mark . |- "mark" : Value; OtherMark . |- "other" : Other; }}
          Rewrites {{ projection Import : Value <~ host::{host} via carrier;
            projection Export : Value ~> host::{host} via carrier; }}
          Data({{"rights":["Parse","Construct","Match","Observe","ReflectAst","Reduce","Bridge"]}})
        }} theory Native() }}"#
        );
        let (runtime, token, installed) = fixture_source(&source);
        let (foreign, foreign_token, foreign_installed) =
            fixture_source(&source.replace("\"mark\"", "\"away\""));
        assert_ne!(
            installed.commitment().grammar_fingerprint,
            foreign_installed.commitment().grammar_fingerprint
        );
        let host_value = if string {
            RholangHostProfileProvider::string_to_host("exact λ").unwrap()
        } else {
            RholangHostProfileProvider::bool_to_host(true).unwrap()
        };
        let import = |runtime: &RholangLanguageRuntime, token: &Par| {
            let result = runtime
                .execute_projection(
                    ProjectionServiceRequest {
                        handle: token,
                        projection: "Import",
                        direction: ProjectionDirectionV1::HostToGuest,
                        input: &host_value,
                        result_policy: ProjectionResultPolicy::Relation,
                        limits: SemanticServiceLimits::default(),
                    },
                    || false,
                )
                .outcome
                .unwrap();
            let ProjectionServiceOutput::Selected { mut results, .. } = result else {
                panic!("native import");
            };
            results.pop().unwrap().term
        };
        let own = import(&runtime, &token);
        let other = import(&foreign, &foreign_token);
        let wrong_category = runtime
            .construct_template(
                &token,
                &[RuntimeTemplatePiece::Text("other".into())],
                &[],
                Some("Other"),
                &BTreeMap::new(),
            )
            .unwrap();
        for input in [&other, &wrong_category] {
            assert!(runtime
                .execute_projection(
                    ProjectionServiceRequest {
                        handle: &token,
                        projection: "Export",
                        direction: ProjectionDirectionV1::GuestToHost,
                        input,
                        result_policy: ProjectionResultPolicy::Relation,
                        limits: SemanticServiceLimits::default(),
                    },
                    || false
                )
                .outcome
                .is_err());
            assert!(runtime
                .execute_projection(
                    ProjectionServiceRequest {
                        handle: &token,
                        projection: "Export",
                        direction: ProjectionDirectionV1::GuestToHost,
                        input: &own,
                        result_policy: ProjectionResultPolicy::Relation,
                        limits: SemanticServiceLimits::default(),
                    },
                    || false
                )
                .outcome
                .is_ok());
        }
        let numeric = source
            .replace(&format!("Value = {native}"), "Value = i128")
            .replace(&format!("host::{host}"), "host::Int");
        let before = runtime.service().installed_count().unwrap();
        let error = runtime
            .install_all(crate::language_install::tests::rholang_ddl_candidate(&numeric))
            .unwrap_err();
        assert!(error.to_string().contains("host category `Int` is absent"), "{error}");
        assert_eq!(runtime.service().installed_count().unwrap(), before);
    }
}
