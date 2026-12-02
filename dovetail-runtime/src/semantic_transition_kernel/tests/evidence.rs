use super::*;
use proptest::prelude::*;

fn receipts(seed: u8, count: usize) -> Vec<SemanticPremiseReceipt> {
    (0..count)
        .map(|index| SemanticPremiseReceipt::Guard {
            rule: TheoryRuleProgramId(3),
            premise: (index % 2) as u32,
            guard_commitment: [seed; 32],
            evidence_commitment: [seed.wrapping_add(1); 32],
        })
        .collect()
}

fn completed(premises: Vec<SemanticPremiseReceipt>) -> CompletedActionBranch {
    CompletedActionBranch {
        rule: Some(TheoryRuleProgramId(3)),
        output: EClassId(0),
        grade: None,
        grade_trace: None,
        substitution: Vec::new(),
        premises,
        normalization_hops: Vec::new(),
    }
}

fn step(premises: Vec<SemanticPremiseReceipt>, order: usize) -> NormalizationSuccessorStep {
    NormalizationSuccessorStep {
        output: EClassId(0),
        key: vec![7],
        grade: None,
        emission_order: order,
        proof: SemanticNormalizationStepReceiptV1 {
            rule: TheoryRuleProgramId(3),
            before: vec![8],
            after: vec![7],
            premises,
        },
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn generated_step_allocation_refusal_moves_existing_evidence(seed in any::<u8>(), count in 1usize..9, phase in 0u8..3, work in 0u64..10000) {
        let prefix = receipts(seed, count);
        let original_pointer = prefix.as_ptr();
        let original_capacity = prefix.capacity();
        let expected = prefix.clone();
        let second = receipts(seed.wrapping_add(2), count + 1);
        let second_expected = second.clone();
        let third = receipts(seed.wrapping_add(4), 1);
        let third_expected = third.clone();
        let owned = match phase {
            0 => FailureEvidencePhase::Entry {
                completed: vec![completed(prefix)],
                active: Some(ActionBranch { frames: Vec::new(), premises: second }),
                fork: Some(ActionBranch { frames: Vec::new(), premises: Vec::new() }),
                frontier: VecDeque::from([ActionBranch { frames: Vec::new(), premises: third }]),
                pending: Some(receipts(seed.wrapping_add(6),1).pop().unwrap()),
                judgments: Some((TheoryRuleProgramId(3), 2, Vec::new().into_iter())),
            },
            1 => FailureEvidencePhase::Preparation {
                steps: vec![step(prefix, 0)], current: Some(completed(second)),
                remaining: vec![completed(third)].into_iter(),
            },
            _ => FailureEvidencePhase::Publication {
                occurrences: vec![SemanticRewriteStepOccurrence {
                    ordinal: 0, output: EClassId(0), output_sort: TheorySortId(0),
                    resource: SemanticResourceReceipt::NoSemanticGrade, grade_root: None,
                    receipt: step(prefix, 0).proof,
                }],
                current: Some(step(second, 1)), remaining: vec![step(third, 2)].into_iter(),
            },
        };
        let allocation = Vec::<u8>::new().try_reserve(usize::MAX);
        prop_assert!(allocation.is_err(), "the capacity overflow must return an allocation error");
        let reason = allocation.err().map(|_| SemanticMatchUndetermined::AllocationFailed).unwrap();
        let stats = SetAutomatonStats { root_classes: count, root_nodes: count + 1, ..Default::default() };
        let mut decision = SemanticTransitionDecision::Undetermined { reason, work, stats, evidence: None };
        retain_failure_evidence(&mut decision, owned);
        let SemanticTransitionDecision::Undetermined { reason: returned_reason, work: returned_work, stats: returned_stats, evidence: Some(evidence) } = decision else { panic!("owned refusal") };
        prop_assert_eq!(returned_reason, SemanticMatchUndetermined::AllocationFailed);
        prop_assert_eq!(returned_work, work);
        prop_assert_eq!(returned_stats, stats);
        let retained = match &evidence.phase {
            FailureEvidencePhase::Entry { completed, .. } => &completed[0].premises,
            FailureEvidencePhase::Preparation { steps, .. } => &steps[0].proof.premises,
            FailureEvidencePhase::Publication { occurrences, .. } => &occurrences[0].receipt.premises,
        };
        prop_assert_eq!(retained.as_ptr(), original_pointer);
        prop_assert_eq!(retained.capacity(), original_capacity);
        let mut groups = Vec::new();
        let mut steps = Vec::new();
        let mut judgments = Vec::new();
        evidence.visit_receipts(|rows| groups.push(rows.to_vec()), |row| steps.push(row.premises.clone()), |rule,premise,rows| judgments.push((rule,premise,rows.len())));
        match phase {
            0 => {
                prop_assert_eq!(groups, vec![expected,second_expected,Vec::new(),third_expected,receipts(seed.wrapping_add(6),1)]);
                prop_assert!(steps.is_empty());
                prop_assert_eq!(judgments,vec![(TheoryRuleProgramId(3),2,0)]);
            },
            1 => {
                prop_assert_eq!(steps,vec![expected]);
                prop_assert_eq!(groups,vec![second_expected,third_expected]);
                prop_assert!(judgments.is_empty());
            },
            _ => {
                prop_assert_eq!(steps,vec![expected,second_expected,third_expected]);
                prop_assert!(groups.is_empty());
                prop_assert!(judgments.is_empty());
            },
        }
        let mut branch = ActionBranch { frames: Vec::new(), premises: receipts(seed,count) };
        let pointer = branch.premises.as_ptr();
        let candidate = receipts(seed.wrapping_add(1),1).pop().unwrap();
        let expected_candidate = candidate.clone();
        let Err((reason, candidate)) = push_premise_receipt(&mut branch,candidate,count) else { panic!("exact premise limit") };
        prop_assert_eq!(reason,SemanticMatchUndetermined::ProofLimitExceeded);
        prop_assert_eq!(candidate,expected_candidate);
        prop_assert_eq!(branch.premises.as_ptr(),pointer);
        let mut frontier = VecDeque::new();
        let Err((reason, branch)) = push_action_branch(&mut frontier,branch,0) else { panic!("exact frontier limit") };
        prop_assert_eq!(reason,SemanticMatchUndetermined::FrontierLimitExceeded);
        prop_assert_eq!(branch.premises.as_ptr(),pointer);
        prop_assert!(frontier.is_empty());
    }
}
