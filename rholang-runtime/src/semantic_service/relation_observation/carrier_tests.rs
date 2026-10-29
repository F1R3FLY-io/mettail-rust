use super::*;
use crate::language_install::tests::selected_projection::{fixture_source, revoke_fixture_host};
use mettail_dovetail_runtime::SemanticProjectionEvidence;
use mettail_grammar_core::RuntimeTemplatePiece;
use std::collections::BTreeMap;

fn fixture(value: bool) -> (RholangLanguageRuntime, Par, Par) {
    let source = format!(
        r#"Module CarrierQuery {{ Theory Query() {{
      Types {{ noadmit Expr; noadmit Flag = bool; }}
      Terms {{ Done . |- "done" : Expr; Terminal . e: Expr |- "terminal" "(" e ")" : Flag; }}
      Rewrites {{
        Verdict : (Terminal (Done)) ~> {value};
        projection Boolean : Flag ~> host::Bool via carrier;
      }}
      Data({{"rights":["Parse","Construct","Match","Observe","ReflectAst","Reduce","Bridge"]}})
    }} theory Query() }}"#
    );
    let (runtime, token, _) = fixture_source(&source);
    let input = runtime
        .construct_template(
            &token,
            &[RuntimeTemplatePiece::Text("done".into())],
            &[],
            Some("Expr"),
            &BTreeMap::new(),
        )
        .unwrap();
    (runtime, token, input)
}

fn request<'a>(
    token: &'a Par,
    input: &'a Par,
    projection: &'a str,
) -> RelationObservationRequest<'a> {
    RelationObservationRequest {
        handle: token,
        relation_category: "Expr",
        terminal_judgment: "Terminal",
        terminal_projection: projection,
        input,
        limits: SemanticServiceLimits::default(),
    }
}

#[test]
fn named_carrier_terminal_query_retains_receipts_and_rejects_false_or_missing_selection() {
    for value in [false, true] {
        let (runtime, token, input) = fixture(value);
        let report =
            runtime.execute_relation_observation(request(&token, &input, "Boolean"), || false);
        if value {
            let results = report.outcome.unwrap();
            assert_eq!(results.len(), 1);
            assert_eq!(results[0].term, input);
            assert!(!results[0].terminal_receipts.is_empty());
            assert_eq!(results[0].projection_receipts.len(), results[0].terminal_receipts.len());
            for (terminal, projection) in results[0]
                .terminal_receipts
                .iter()
                .zip(&results[0].projection_receipts)
            {
                assert_eq!(projection.input, terminal.output);
                assert!(matches!(
                    projection.evidence,
                    SemanticProjectionEvidence::Carrier {
                        carrier: TheoryLiteralCarrierV1::Boolean,
                    }
                ));
            }
        } else {
            assert!(matches!(
                report.outcome,
                Err(InstalledSemanticError::Refuted(SemanticMatchRefutation::StuckNonterminal))
            ));
        }
        assert!(matches!(
            runtime
                .execute_relation_observation(request(&token, &input, "Missing"), || false)
                .outcome,
            Err(InstalledSemanticError::InvalidSelection(_))
        ));
    }
}

#[test]
fn carrier_terminal_publication_rechecks_exact_host_and_refuses_late_failure() {
    let (mut runtime, token, input) = fixture(true);
    let mut polls = 0;
    let prepared = runtime.prepare_relation_observation(
        request(&token, &input, "Boolean"),
        SemanticServicePrefix::default(),
        || {
            polls += 1;
            false
        },
    );
    assert!(prepared.outcome.is_ok());
    assert!(prepared
        .publication
        .as_ref()
        .unwrap()
        .host_profile
        .is_some());
    for cut in [polls / 2, polls - 1, polls] {
        let mut calls = 0;
        let refused = runtime.prepare_relation_observation(
            request(&token, &input, "Boolean"),
            SemanticServicePrefix::default(),
            || {
                calls += 1;
                calls == cut
            },
        );
        assert!(refused.outcome.is_err(), "cut {cut}/{polls}");
        assert!(refused.commit().outcome.is_err());
    }
    for ceiling in [0, prepared.usage.work / 2, prepared.usage.work - 1] {
        let mut bounded = request(&token, &input, "Boolean");
        bounded.limits.execution.work = ceiling;
        let refused =
            runtime
                .prepare_relation_observation(bounded, SemanticServicePrefix::default(), || false);
        assert!(refused.outcome.is_err());
        assert!(refused.usage.work <= ceiling);
    }
    let payload = prepared
        .usage
        .effective_limits
        .unwrap()
        .boundary_payload_bytes
        - prepared.usage.remaining_boundary_payload_bytes;
    for exact in [true, false] {
        let mut bounded = request(&token, &input, "Boolean");
        bounded.limits.execution.work = prepared.usage.work;
        bounded.limits.boundary_payload_bytes = payload - usize::from(!exact);
        let result =
            runtime
                .prepare_relation_observation(bounded, SemanticServicePrefix::default(), || false);
        if exact {
            assert!(result.outcome.is_ok(), "{:?}", result.outcome);
            assert_eq!(result.usage.remaining_boundary_payload_bytes, 0);
        } else {
            assert!(matches!(
                result.outcome,
                Err(InstalledSemanticError::Resource(DynamicReflectionError::PayloadByteLimit))
            ));
        }
    }
    revoke_fixture_host(&mut runtime);
    assert!(matches!(prepared.commit().outcome, Err(InstalledSemanticError::Access(_))));
}
