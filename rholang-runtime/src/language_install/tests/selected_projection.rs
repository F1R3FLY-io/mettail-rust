use super::*;
use crate::host_profile::RholangHostProfileProvider;
use crate::installed_flt::InstalledFltAdapter;
use dovetail::egraph::{EGraph, EGraphConfig, ENode};
use mettail_dovetail_runtime::SemanticProjectionEvidence;
use mettail_dovetail_runtime::{
    theory_operator_to_machine, SemanticInputDecision, SemanticInputLimits,
    SemanticProjectionDecision, SemanticProjectionExecutionRequest, SemanticTransitionInput,
    SemanticTransitionLimits, SemanticTransitionMatcher,
};
use mettail_grammar_core::{
    InstalledLanguage, ProjectionDirectionV1, ProjectionRelationBodyImageV1, TheoryImageOperatorV1,
    TheoryLiteralV1,
};
use mettail_rholang_codegen::ReflectedCodecBudget;

const FLAG_SOURCE: &str = r#"
Module SelectedProjection {
  Theory FlagTheory() {
    Types { noadmit Flag; noadmit Holder; }
    Terms {
      On . |- "on" : Flag;
      Off . |- "off" : Flag;
      Box . flag: Flag |- "box" "(" flag ")" : Holder;
    }
    Rewrites {
      projection ImportFlag : Flag <~ host::Bool {
        ImportOn : (On) <~ true;
        ImportOff : (Off) <~ false;
      }
      projection FlipFlag : Flag <~ host::Bool {
        FlipOff : (Off) <~ true;
        FlipOn : (On) <~ false;
      }
      projection ExportFlag : Flag ~> host::Bool {
        ExportOn : (On) ~> true;
        ExportOff : (Off) ~> false;
      }
    }
    Data({"rights":["Parse","Construct","Match","Observe","ReflectAst","Reduce","Bridge"]})
  }
  theory FlagTheory()
}
"#;

pub(crate) fn fixture() -> (RholangLanguageRuntime, Par, Arc<InstalledLanguage>) {
    fixture_source(FLAG_SOURCE)
}

pub(crate) fn revoke_fixture_host(runtime: &mut RholangLanguageRuntime) {
    let service = Arc::get_mut(&mut runtime.service).expect("fixture retains one service owner");
    let grant = std::mem::replace(
        &mut service.builtin_host_profile,
        Err(crate::host_profile::RholangHostProfileError::UnsupportedGeneratedFragment(
            "test authority consumed",
        )),
    )
    .expect("compiled host profile was installed");
    service
        .table()
        .revoke_host_profile(grant.revocation)
        .unwrap();
}

pub(crate) fn fixture_source(
    source: &str,
) -> (RholangLanguageRuntime, Par, Arc<InstalledLanguage>) {
    let runtime = RholangLanguageRuntime::new(Arc::new(LanguageInstallService::new(
        Arc::new(MemoryRegistry::default()),
        LanguageInstallPolicy::default(),
    )));
    let batch = runtime
        .install_all(rholang_ddl_candidate(source))
        .expect("generated inline DDL installs the non-native Flag projections");
    let token = batch.exports[0].handle.clone();
    let handle = runtime.resolve(&token, LanguageRight::Reduce).unwrap();
    let installed = runtime
        .service()
        .table()
        .authorize(&handle, LanguageRight::Reduce)
        .unwrap();
    (runtime, token, installed)
}

#[test]
fn installed_reverse_projection_kernel_uses_named_non_native_category() {
    let (runtime, token, installed) = fixture();
    let handle = runtime.resolve(&token, LanguageRight::Reduce).unwrap();
    let projected = installed.projected_core().unwrap();
    let image = installed.projected_image().unwrap();
    let matcher = SemanticTransitionMatcher::restore_projected_verified(
        installed.verified_projected_image().unwrap(),
    )
    .unwrap();
    let limits = SemanticTransitionLimits::from(installed.language_core().theory.limits);
    let input_limits = SemanticInputLimits {
        work: limits.work,
        nodes: limits.term_nodes,
        bytes: limits.term_bytes,
    };
    let mut work = 0;
    let mut cancelled = || false;
    let mut budget =
        ReflectedCodecBudget::new(&mut work, limits.work, limits.output_bytes, &mut cancelled);
    let adapter = InstalledFltAdapter::new(&installed, &mut budget).unwrap();
    let (flag_category, flag_sort) = adapter.select_category("Flag", &mut budget).unwrap();
    for (name, flip) in [("ImportFlag", false), ("FlipFlag", true)] {
        let projection = projected
            .projections
            .iter()
            .position(|declaration| declaration.name == name)
            .unwrap() as u32;
        let relation = image
            .relations
            .iter()
            .find(|relation| {
                relation.projection == projection
                    && relation.direction == ProjectionDirectionV1::HostToGuest
            })
            .unwrap();
        assert_eq!(relation.output_sort, flag_sort);
        for value in [false, true] {
            let mut graph = EGraph::with_config(EGraphConfig { max_nodes: 8 });
            let root = graph.add(ENode::leaf(theory_operator_to_machine(
                &TheoryImageOperatorV1::Literal {
                    sort: relation.input_sort,
                    value: TheoryLiteralV1::Boolean(value),
                },
            )));
            let (admitted, admission_work) =
                SemanticTransitionInput::admit_accounted(graph, root, input_limits, || false);
            let SemanticInputDecision::Proven(input) = admitted else {
                panic!("ground host Boolean admission failed");
            };
            assert_eq!(input.admission_work(), admission_work);
            let input_key = input.exact_key().as_bytes().to_vec();
            let (decision, aggregate) = matcher.execute_rule_projection_accounted(
                SemanticProjectionExecutionRequest {
                    scalar_binding: None,
                    image,
                    projection,
                    direction: ProjectionDirectionV1::HostToGuest,
                    granted_rights: handle.rights(),
                    input,
                    limits,
                },
                || false,
            );
            let proven = match decision {
                SemanticProjectionDecision::Proven(proven) => proven,
                SemanticProjectionDecision::Refuted(reason) => panic!("refuted: {reason:?}"),
                SemanticProjectionDecision::Undetermined { reason, .. } => {
                    panic!("undetermined: {reason:?}")
                },
            };
            assert_eq!(proven.values.len(), 1);
            assert_eq!(proven.work, aggregate);
            let result = &proven.values[0];
            assert_eq!(result.output_sort, flag_sort);
            let receipt = &result.receipt;
            assert_eq!(receipt.projection, projection);
            assert_eq!(receipt.direction, ProjectionDirectionV1::HostToGuest);
            assert_eq!(receipt.input_sort, relation.input_sort);
            assert_eq!(receipt.output_sort, flag_sort);
            assert_eq!(receipt.input, input_key);
            assert_eq!(receipt.work, aggregate);
            assert_eq!(
                receipt.projected_language_fingerprint,
                image.projected_language_fingerprint
            );
            assert_eq!(receipt.base_image_fingerprint, image.base_image_fingerprint);
            assert_eq!(
                Some(receipt.image_fingerprint),
                installed.commitment().semantic_image_fingerprint
            );
            assert_eq!(receipt.host_signature_fingerprint, image.host_signature_fingerprint);
            assert_eq!(
                receipt.host_codec_profile_fingerprint,
                image.host_codec_profile_fingerprint
            );
            let ProjectionRelationBodyImageV1::Rules(rows) = &relation.body else {
                panic!("the selected projection must retain its authored rule rows");
            };
            let SemanticProjectionEvidence::Rule { source_occurrence, rule, .. } =
                &receipt.evidence
            else {
                panic!("selected rule evidence")
            };
            assert!(rows.iter().any(|row| {
                row.program == *rule && row.source_occurrence == *source_occurrence
            }));
            let expected = runtime
                .construct_template(
                    &token,
                    &[RuntimeTemplatePiece::Text(if value ^ flip { "on" } else { "off" }.into())],
                    &[],
                    Some("Flag"),
                    &BTreeMap::new(),
                )
                .unwrap();
            let expected = adapter
                .to_kernel(&expected, flag_category, input_limits, &mut budget)
                .unwrap();
            let (restored, _) = proven.admit_output_at(0, input_limits, || false);
            let SemanticInputDecision::Proven(restored) = restored else {
                panic!("the selected candidate must admit its own output root");
            };
            assert_eq!(restored.exact_key(), expected.exact_key());
            assert_eq!(receipt.output, expected.exact_key().as_bytes());
            let raw_host = RholangHostProfileProvider::bool_to_host(value).unwrap();
            assert!(matches!(
                runtime.construct_template(
                    &token,
                    &[
                        RuntimeTemplatePiece::Text("box(".into()),
                        RuntimeTemplatePiece::Hole(0),
                        RuntimeTemplatePiece::Text(")".into()),
                    ],
                    &[NamedRuntimeTemplateHole {
                        id: 0,
                        name: "flag".into(),
                        category: Some("Flag".into()),
                    }],
                    Some("Holder"),
                    &BTreeMap::from([("flag".into(), raw_host)]),
                ),
                Err(LanguageFltConstructionError::FillCategoryMismatch { .. })
            ));
        }
    }
}

use crate::semantic_service::{
    ProjectionResultPolicy, ProjectionServiceOutput, ProjectionServiceReport,
    ProjectionServiceRequest,
};
use proptest::prelude::*;

fn project(
    runtime: &RholangLanguageRuntime,
    token: &Par,
    name: &str,
    direction: ProjectionDirectionV1,
    input: &Par,
    policy: ProjectionResultPolicy,
) -> ProjectionServiceReport {
    runtime.execute_projection(
        ProjectionServiceRequest {
            handle: token,
            projection: name,
            direction,
            input,
            result_policy: policy,
            limits: SemanticServiceLimits::default(),
        },
        || false,
    )
}

fn guest_flag(runtime: &RholangLanguageRuntime, token: &Par, category: &str, value: bool) -> Par {
    runtime
        .construct_template(
            token,
            &[RuntimeTemplatePiece::Text(if value { "on" } else { "off" }.into())],
            &[],
            Some(category),
            &BTreeMap::new(),
        )
        .unwrap()
}

fn fill_box(runtime: &RholangLanguageRuntime, token: &Par, category: &str, value: Par) -> Par {
    runtime
        .construct_template(
            token,
            &[
                RuntimeTemplatePiece::Text("box(".into()),
                RuntimeTemplatePiece::Hole(0),
                RuntimeTemplatePiece::Text(")".into()),
            ],
            &[NamedRuntimeTemplateHole {
                id: 0,
                name: "value".into(),
                category: Some(category.into()),
            }],
            Some("Holder"),
            &BTreeMap::from([("value".into(), value)]),
        )
        .unwrap()
}

#[test]
fn installed_projection_service_roundtrip_uses_existing_typed_hole_admission() {
    let (runtime, token, _) = fixture();
    for value in [false, true] {
        let host = RholangHostProfileProvider::bool_to_host(value).unwrap();
        let report = project(
            &runtime,
            &token,
            "ImportFlag",
            ProjectionDirectionV1::HostToGuest,
            &host,
            ProjectionResultPolicy::UniqueValue,
        );
        assert!(report.work > 0);
        assert!(report.kernel_work.is_some());
        let ProjectionServiceOutput::Selected { mut results, selected_index } =
            report.outcome.unwrap()
        else {
            panic!("reverse projection must produce a complete selected family");
        };
        assert_eq!(selected_index, Some(0));
        assert_eq!(results.len(), 1);
        let result = results.pop().unwrap();
        assert_eq!(result.term, guest_flag(&runtime, &token, "Flag", value));
        let output = project(
            &runtime,
            &token,
            "ExportFlag",
            ProjectionDirectionV1::GuestToHost,
            &result.term,
            ProjectionResultPolicy::UniqueValue,
        )
        .outcome
        .unwrap();
        let ProjectionServiceOutput::Selected { results, selected_index } = output else {
            panic!("forward projection must produce a complete selected family");
        };
        assert_eq!(selected_index, Some(0));
        assert_eq!(results.len(), 1);
        assert_eq!(RholangHostProfileProvider::bool_from_host(&results[0].term), Some(value));
        let boxed = fill_box(&runtime, &token, "Flag", result.term);
        let expected = runtime
            .construct_template(
                &token,
                &[RuntimeTemplatePiece::Text(if value { "box(on)" } else { "box(off)" }.into())],
                &[],
                Some("Holder"),
                &BTreeMap::new(),
            )
            .unwrap();
        assert_eq!(boxed, expected);
    }
}

fn reordered_flag_source(category: &str, reverse: bool) -> String {
    let source = if reverse {
        let import = FLAG_SOURCE.find("      projection ImportFlag").unwrap();
        let flip = FLAG_SOURCE.find("      projection FlipFlag").unwrap();
        let export = FLAG_SOURCE.find("      projection ExportFlag").unwrap();
        format!(
            "{}{}{}{}",
            &FLAG_SOURCE[..import],
            &FLAG_SOURCE[flip..export],
            &FLAG_SOURCE[import..flip],
            &FLAG_SOURCE[export..]
        )
    } else {
        FLAG_SOURCE.to_owned()
    };
    source.replace("Flag", category)
}

fn string_source(value: &str) -> String {
    let literal = format!("{value:?}");
    format!(
        r#"
Module ScalarControl {{
  Theory ScalarTheory() {{
    Types {{ noadmit Text; noadmit Holder; }}
    Terms {{
      Literal . |- "literal" : Text;
      Box . value: Text |- "box" "(" value ")" : Holder;
    }}
    Rewrites {{
      projection TextValue : Text <~> host::Str {{
        TextRow : (Literal) <~> {literal};
      }}
    }}
    Data({{"rights":["Parse","Construct","Match","Observe","ReflectAst","Reduce","Bridge"]}})
  }}
  theory ScalarTheory()
}}
"#
    )
}

pub(crate) fn family_source(values: &[bool]) -> String {
    let rows = values
        .iter()
        .enumerate()
        .map(|(index, value)| {
            format!("Row{index} : ({}) <~ false;", if *value { "On" } else { "Off" })
        })
        .collect::<Vec<_>>()
        .join("\n");
    format!(
        r#"
Module ProjectionFamily {{
  Theory FamilyTheory() {{
    Types {{ noadmit Flag; }}
    Terms {{ On . |- "on" : Flag; Off . |- "off" : Flag; }}
    Rewrites {{ projection Choice : Flag <~ host::Bool {{ {rows} }} }}
    Data({{"rights":["Parse","Construct","Match","Observe","ReflectAst","Reduce","Bridge"]}})
  }}
  theory FamilyTheory()
}}
"#
    )
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(24))]

    #[test]
    fn generated_named_projection_selects_only_exact_relation(
        suffix in "[a-z]{0,10}", reverse in any::<bool>(), value in any::<bool>(),
    ) {
        let category = format!("K{suffix}");
        let source = reordered_flag_source(&category, reverse);
        let (runtime, token, _) = fixture_source(&source);
        let count = runtime.service().installed_count().unwrap();
        let duplicate = source.replace(&format!("Flip{category}"), &format!("Import{category}"));
        prop_assert!(runtime.install_all(rholang_ddl_candidate(&duplicate)).is_err());
        prop_assert_eq!(runtime.service().installed_count().unwrap(), count);
        prop_assert_eq!(runtime.service().table().installed_count().unwrap(), count);
        let host = RholangHostProfileProvider::bool_to_host(value).unwrap();
        for (prefix, flipped) in [("Import", false), ("Flip", true)] {
            let name = format!("{prefix}{category}");
            let report = project(&runtime, &token, &name, ProjectionDirectionV1::HostToGuest,
                &host, ProjectionResultPolicy::Relation);
            let ProjectionServiceOutput::Selected { results, selected_index } = report.outcome.unwrap() else {
                return Err(TestCaseError::fail("the exact relation must return its complete family"));
            };
            prop_assert_eq!(selected_index, None);
            prop_assert_eq!(results.len(), 1);
            prop_assert_eq!(&results[0].term, &guest_flag(&runtime, &token, &category, value ^ flipped));
            prop_assert_eq!(results[0].receipt.direction, ProjectionDirectionV1::HostToGuest);
            prop_assert!(project(&runtime, &token, &name, ProjectionDirectionV1::GuestToHost,
                &host, ProjectionResultPolicy::Relation).outcome.is_err());
        }
        prop_assert!(project(&runtime, &token, "MissingProjection", ProjectionDirectionV1::HostToGuest,
            &host, ProjectionResultPolicy::Relation).outcome.is_err());
    }

    #[test]
    fn generated_reverse_projection_composes_with_typed_holes(value in "[a-zλ]{0,24}") {
        let (runtime, token, _) = fixture_source(&string_source(&value));
        let host = RholangHostProfileProvider::string_to_host(&value).unwrap();
        let report = project(&runtime, &token, "TextValue", ProjectionDirectionV1::HostToGuest,
            &host, ProjectionResultPolicy::UniqueValue);
        let ProjectionServiceOutput::Selected { mut results, selected_index } = report.outcome.unwrap() else {
            return Err(TestCaseError::fail("the declared String must map to the guest constructor"));
        };
        prop_assert_eq!(selected_index, Some(0));
        prop_assert_eq!(results.len(), 1);
        let result = results.pop().unwrap();
        let expected = runtime.construct_template(&token,
            &[RuntimeTemplatePiece::Text("literal".into())], &[], Some("Text"), &BTreeMap::new()).unwrap();
        prop_assert_eq!(&result.term, &expected);
        let output = project(&runtime, &token, "TextValue", ProjectionDirectionV1::GuestToHost,
            &result.term, ProjectionResultPolicy::UniqueValue).outcome.unwrap();
        let ProjectionServiceOutput::Selected { results, selected_index } = output else {
            return Err(TestCaseError::fail("the guest constructor must recover its declared String"));
        };
        prop_assert_eq!(selected_index, Some(0));
        prop_assert_eq!(results.len(), 1);
        prop_assert_eq!(RholangHostProfileProvider::string_from_host(&results[0].term), Some(value.clone()));
        let boxed = fill_box(&runtime, &token, "Text", result.term);
        let expected_box = runtime.construct_template(&token,
            &[RuntimeTemplatePiece::Text("box(literal)".into())], &[], Some("Holder"), &BTreeMap::new()).unwrap();
        prop_assert_eq!(boxed, expected_box);
        let other = RholangHostProfileProvider::string_to_host(&(value + "□")).unwrap();
        prop_assert!(matches!(project(&runtime, &token, "TextValue", ProjectionDirectionV1::HostToGuest,
            &other, ProjectionResultPolicy::Relation).outcome.unwrap(), ProjectionServiceOutput::Unmapped));
        let wrong = RholangHostProfileProvider::bool_to_host(false).unwrap();
        prop_assert!(project(&runtime, &token, "TextValue", ProjectionDirectionV1::HostToGuest,
            &wrong, ProjectionResultPolicy::Relation).outcome.is_err());
    }

    #[test]
    fn generated_projection_result_policy_preserves_complete_receipts(
        values in prop::collection::vec(any::<bool>(), 1..7),
    ) {
        let (runtime, token, _) = fixture_source(&family_source(&values));
        let input = RholangHostProfileProvider::bool_to_host(false).unwrap();
        let output = project(&runtime, &token, "Choice", ProjectionDirectionV1::HostToGuest,
            &input, ProjectionResultPolicy::Relation).outcome.unwrap();
        let ProjectionServiceOutput::Selected { results, selected_index } = output else {
            return Err(TestCaseError::fail("Relation must preserve all projected occurrences"));
        };
        prop_assert_eq!(selected_index, None);
        prop_assert_eq!(results.len(), values.len());
        let mut occurrences = std::collections::BTreeSet::new();
        for result in &results {
            let SemanticProjectionEvidence::Rule { source_occurrence, .. } = &result.receipt.evidence else {
                return Err(TestCaseError::fail("selected rule evidence"));
            };
            let source = *source_occurrence as usize;
            prop_assert!(source < values.len());
            prop_assert!(occurrences.insert(source));
            prop_assert_eq!(&result.term, &guest_flag(&runtime, &token, "Flag", values[source]));
        }
        prop_assert_eq!(occurrences.len(), values.len());
        let unique = project(&runtime, &token, "Choice", ProjectionDirectionV1::HostToGuest,
            &input, ProjectionResultPolicy::UniqueValue).outcome.unwrap();
        if values.iter().all(|value| *value == values[0]) {
            let ProjectionServiceOutput::Selected { results, selected_index } = unique else {
                return Err(TestCaseError::fail("all equal values must retain every supporting receipt"));
            };
            prop_assert_eq!(selected_index, Some(0));
            prop_assert_eq!(results.len(), values.len());
        } else {
            prop_assert!(matches!(unique, ProjectionServiceOutput::Ambiguous));
        }
        let absent = RholangHostProfileProvider::bool_to_host(true).unwrap();
        prop_assert!(matches!(project(&runtime, &token, "Choice", ProjectionDirectionV1::HostToGuest,
            &absent, ProjectionResultPolicy::UniqueValue).outcome.unwrap(), ProjectionServiceOutput::Unmapped));
    }
}

#[test]
fn installed_projection_refuses_incomplete_cancelled_and_wrong_endpoint_inputs() {
    let (runtime, token, _) = fixture_source(&family_source(&[false, true]));
    let input = RholangHostProfileProvider::bool_to_host(false).unwrap();
    for limit_kind in 0..3 {
        let mut limits = SemanticServiceLimits::default();
        match limit_kind {
            0 => limits.execution.outputs = 1,
            1 => limits.execution.work = 0,
            _ => limits.boundary_payload_bytes = 0,
        }
        let report = runtime.execute_projection(
            ProjectionServiceRequest {
                handle: &token,
                projection: "Choice",
                direction: ProjectionDirectionV1::HostToGuest,
                input: &input,
                result_policy: ProjectionResultPolicy::Relation,
                limits,
            },
            || false,
        );
        assert!(report.outcome.is_err(), "{limit_kind}: {:?}", report.outcome);
    }
    let cancelled = runtime.execute_projection(
        ProjectionServiceRequest {
            handle: &token,
            projection: "Choice",
            direction: ProjectionDirectionV1::HostToGuest,
            input: &input,
            result_policy: ProjectionResultPolicy::Relation,
            limits: SemanticServiceLimits::default(),
        },
        || true,
    );
    assert!(matches!(
        cancelled.outcome,
        Err(InstalledSemanticError::Resource(DynamicReflectionError::Cancelled))
    ));
    let wrong = RholangHostProfileProvider::string_to_host("false").unwrap();
    assert!(project(
        &runtime,
        &token,
        "Choice",
        ProjectionDirectionV1::HostToGuest,
        &wrong,
        ProjectionResultPolicy::Relation
    )
    .outcome
    .is_err());
    let mut malformed = input;
    malformed.connective_used = true;
    assert!(project(
        &runtime,
        &token,
        "Choice",
        ProjectionDirectionV1::HostToGuest,
        &malformed,
        ProjectionResultPolicy::Relation
    )
    .outcome
    .is_err());
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(24))]

    #[test]
    fn generated_projection_family_permutation_preserves_value_selection(
        values in prop::collection::vec(any::<bool>(), 1..7),
    ) {
        let mut summaries = Vec::new();
        for ordered in [values.clone(), values.iter().rev().copied().collect()] {
            let (runtime, token, installed) = fixture_source(&family_source(&ordered));
            let input = RholangHostProfileProvider::bool_to_host(false).unwrap();
            let relation = project(&runtime, &token, "Choice", ProjectionDirectionV1::HostToGuest,
                &input, ProjectionResultPolicy::Relation).outcome.unwrap();
            let ProjectionServiceOutput::Selected { results, selected_index } = relation else {
                return Err(TestCaseError::fail("complete relation"));
            };
            prop_assert_eq!(selected_index, None);
            let mut decoded = Vec::new();
            let mut occurrences = std::collections::BTreeSet::new();
            for result in results {
                let SemanticProjectionEvidence::Rule { source_occurrence, .. } = &result.receipt.evidence else {
                    return Err(TestCaseError::fail("selected rule evidence"));
                };
                let index = *source_occurrence as usize;
                prop_assert!(index < ordered.len());
                prop_assert!(occurrences.insert(index));
                prop_assert_eq!(&result.term, &guest_flag(&runtime, &token, "Flag", ordered[index]));
                prop_assert_eq!(Some(result.receipt.image_fingerprint),
                    installed.commitment().semantic_image_fingerprint);
                decoded.push(ordered[index]);
            }
            prop_assert_eq!(occurrences.len(), ordered.len());
            decoded.sort();
            let unique = project(&runtime, &token, "Choice", ProjectionDirectionV1::HostToGuest,
                &input, ProjectionResultPolicy::UniqueValue).outcome.unwrap();
            let selection = match unique {
                ProjectionServiceOutput::Ambiguous => {
                    prop_assert!(ordered.iter().any(|value| *value != ordered[0]));
                    None
                },
                ProjectionServiceOutput::Selected { results, selected_index } => {
                    prop_assert!(ordered.iter().all(|value| *value == ordered[0]));
                    prop_assert_eq!(selected_index, Some(0));
                    prop_assert_eq!(results.len(), ordered.len());
                    Some(ordered[0])
                },
                ProjectionServiceOutput::Unmapped => return Err(TestCaseError::fail("nonempty family")),
            };
            summaries.push((decoded, selection));
        }
        prop_assert_eq!(&summaries[0], &summaries[1]);
    }

    #[test]
    fn generated_projection_rejects_foreign_handles_and_wrong_guest_membership(value in any::<bool>()) {
        let (runtime, token, installed) = fixture();
        let (foreign, foreign_token, foreign_installed) =
            fixture_source(&FLAG_SOURCE.replace("\"off\"", "\"away\""));
        prop_assert_ne!(installed.commitment().grammar_fingerprint, foreign_installed.commitment().grammar_fingerprint);
        let host = RholangHostProfileProvider::bool_to_host(value).unwrap();
        prop_assert!(project(&runtime, &foreign_token, "ImportFlag",
            ProjectionDirectionV1::HostToGuest, &host, ProjectionResultPolicy::Relation).outcome.is_err());
        let own = guest_flag(&runtime, &token, "Flag", value);
        let other = guest_flag(&foreign, &foreign_token, "Flag", true);
        let holder = fill_box(&runtime, &token, "Flag", own.clone());
        for wrong in [other, holder] {
            prop_assert!(project(&runtime, &token, "ExportFlag",
                ProjectionDirectionV1::GuestToHost, &wrong, ProjectionResultPolicy::Relation).outcome.is_err());
            let result = runtime.construct_template(&token,
                &[RuntimeTemplatePiece::Text("box(".into()), RuntimeTemplatePiece::Hole(0),
                  RuntimeTemplatePiece::Text(")".into())],
                &[NamedRuntimeTemplateHole { id: 0, name: "value".into(), category: Some("Flag".into()) }],
                Some("Holder"), &BTreeMap::from([("value".into(), wrong)]));
            prop_assert!(matches!(result, Err(LanguageFltConstructionError::FillCategoryMismatch { .. })), "foreign or wrong-category fill");
        }
        prop_assert!(project(&runtime, &token, "ExportFlag",
            ProjectionDirectionV1::GuestToHost, &own, ProjectionResultPolicy::Relation).outcome.is_ok());
        let foreign_host = foreign_installed.projected_host_profile().unwrap();
        prop_assert!(foreign.service().table().authorize_host_profile(foreign_host, &[LanguageRight::Bridge]).is_ok());
        prop_assert!(runtime.service().table().authorize_host_profile(foreign_host, &[LanguageRight::Bridge]).is_err());
    }
}

#[test]
fn installed_projection_refuses_unsupported_host_endpoint_and_nonliteral_carrier_input() {
    let (runtime, _, _) = fixture();
    let count = runtime.service().installed_count().unwrap();
    let unknown = FLAG_SOURCE.replace("host::Bool", "host::UnknownScalar");
    assert!(runtime
        .install_all(rholang_ddl_candidate(&unknown))
        .is_err());
    assert_eq!(runtime.service().installed_count().unwrap(), count);
    let source = r#"
Module CarrierControl {
  Theory CarrierTheory() {
    Types { noadmit Flag = bool; }
    Terms { Call . |- "call" : Flag; }
    Rewrites { projection Carrier : Flag ~> host::Bool via carrier; }
    Data({"rights":["Parse","Construct","Match","Observe","ReflectAst","Reduce","Bridge"]})
  }
  theory CarrierTheory()
}
"#;
    let (runtime, token, _) = fixture_source(source);
    let input = runtime
        .construct_template(
            &token,
            &[RuntimeTemplatePiece::Text("call".into())],
            &[],
            Some("Flag"),
            &BTreeMap::new(),
        )
        .unwrap();
    assert!(matches!(
        project(
            &runtime,
            &token,
            "Carrier",
            ProjectionDirectionV1::GuestToHost,
            &input,
            ProjectionResultPolicy::Relation
        )
        .outcome,
        Err(InstalledSemanticError::Refuted(
            mettail_dovetail_runtime::SemanticMatchRefutation::RequestRejected
        ))
    ));
}
