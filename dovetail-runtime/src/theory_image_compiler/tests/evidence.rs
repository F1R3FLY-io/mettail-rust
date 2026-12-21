use super::*;
use crate::{SemanticFailureEvidence, SemanticIntrinsicOpcodeV1, SemanticPremiseReceipt};
use std::cell::Cell;

fn evidence_image(count: usize, salt: u8) -> (TheorySemanticImageV1, [u8; 32]) {
    let mut language = judgment_fixture();
    let proof = language.theory.judgments[1].rules[0].clone();
    language.theory.judgments[1].rules = (0..count)
        .map(|index| {
            let mut row = proof.clone();
            row.name = format!("reach-{salt}-{index}");
            row
        })
        .collect();
    language.grammar.categories.push(Category {
        id: CategoryId(1),
        name: "Bool".into(),
        carrier: Carrier::Builtin(BuiltinCarrier::Boolean),
        primary: false,
        admits_variables: false,
        scalar: None,
    });
    language.theory.sorts.push(TheorySortV1 {
        name: "Bool".into(),
        kind: TheorySortKindV1::Syntax {
            literal: Some(TheoryLiteralCarrierV1::Boolean),
        },
    });
    let mut derived = variable(1, "same");
    derived.sort = "Bool".into();
    derived.role = TheoryVariableRoleV1::Derived;
    let guard = CanonicalValue::String(format!("evidence-guard-{salt}"));
    let commitment = theory_guard_commitment_v1(&guard).unwrap();
    language.theory.rewrites[0] = TheoryRewriteV1 {
        name: "evidence-unwrap".into(),
        arena: TheoryRuleArenaV1 {
            variables: vec![variable(0, "value"), derived],
            terms: vec![term_variable(0), term_constructor("Wrap", vec![TheoryTermId(0)])],
            premises: vec![
                TheoryPremiseNodeV1 {
                    form: TheoryPremiseFormV1::Intrinsic(TheoryIntrinsicV1::ExactTermEq {
                        left: TheoryVariableId(0),
                        right: TheoryVariableId(0),
                        output: TheoryVariableId(1),
                    }),
                },
                TheoryPremiseNodeV1 {
                    form: TheoryPremiseFormV1::Judgment(JudgmentAtomV1 {
                        judgment: "Reach".into(),
                        terms: vec![TheoryTermId(0), TheoryTermId(0)],
                    }),
                },
                TheoryPremiseNodeV1 { form: TheoryPremiseFormV1::Guard(guard) },
            ],
            premise_roots: vec![TheoryPremiseId(0), TheoryPremiseId(1), TheoryPremiseId(2)],
        },
        left: TheoryTermId(1),
        right: TheoryTermId(0),
    };
    language.theory.actions[0].transition =
        TheoryRuleReferenceV1::Rewrite("evidence-unwrap".into());
    (
        compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default()).unwrap(),
        commitment,
    )
}

fn input(depth: usize) -> SemanticTransitionInput {
    let mut graph = EGraph::new();
    let mut root = graph.add(ENode::leaf(theory_operator_to_machine(
        &TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
    )));
    for _ in 0..depth {
        root = graph.add(ENode::new(
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(TheoryConstructorId(1))),
            vec![root],
        ));
    }
    match SemanticTransitionInput::admit(
        graph,
        root,
        SemanticInputLimits {
            work: 10_000,
            nodes: 64,
            bytes: 64 * 1024,
        },
        || false,
    ) {
        SemanticInputDecision::Proven(input) => input,
        _ => panic!("finite input admission"),
    }
}

struct Guard<'a> {
    commitment: [u8; 32],
    decision: SemanticGuardDecision,
    armed: Option<&'a Cell<bool>>,
    calls: usize,
}

impl SemanticGuardEvaluator for Guard<'_> {
    fn evaluate_guard(&mut self, request: SemanticGuardRequest<'_>) -> SemanticGuardDecision {
        assert_eq!(request.guard_commitment, self.commitment);
        assert_eq!(request.premise, 2);
        self.calls += 1;
        if let Some(armed) = self.armed {
            armed.set(true);
        }
        self.decision
    }
}

fn guard(commitment: [u8; 32], salt: u8) -> Guard<'static> {
    Guard {
        commitment,
        decision: SemanticGuardDecision::Proven { evidence_commitment: [salt; 32], work: 1 },
        armed: None,
        calls: 0,
    }
}

fn run<C: FnMut() -> bool>(
    image: &TheorySemanticImageV1,
    depth: usize,
    limits: SemanticTransitionLimits,
    evaluator: &mut Guard<'_>,
    cancelled: C,
) -> (SemanticTransitionDecision, u64) {
    let matcher = SemanticTransitionMatcher::restore(image).unwrap();
    let rights = LanguageRights::from_rights([
        LanguageRight::Reduce,
        LanguageRight::Check,
        LanguageRight::SearchProof,
    ]);
    matcher.execute_rewrite_step_roster_with_guards_accounted(
        SemanticRelationExecutionRequest {
            image,
            relation_sort: TheorySortId(0),
            granted_rights: &rights,
            input: input(depth),
            limits,
        },
        evaluator,
        cancelled,
    )
}

fn failure(decision: &SemanticTransitionDecision) -> &SemanticFailureEvidence {
    match decision {
        SemanticTransitionDecision::Refuted { evidence: Some(evidence), .. }
        | SemanticTransitionDecision::Undetermined { evidence: Some(evidence), .. } => evidence,
        _ => panic!("failure must retain evidence"),
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn generated_step_evidence_requires_exhaustive_no_successor(count in 1usize..5, salt in any::<u8>(), depth in 1usize..5) {
        let (image, commitment) = evidence_image(count, salt);
        let (decision, used) = run(&image, 0, normalization_limits(), &mut guard(commitment, salt), || false);
        let SemanticTransitionDecision::ProvenSteps(empty) = decision else { panic!("complete empty roster") };
        prop_assert!(empty.occurrences.is_empty(), "evidence invariant");
        prop_assert_eq!(empty.work, used);
        let empty_input = input(0);
        prop_assert_eq!(&empty.input, empty_input.exact_key().as_bytes());
        prop_assert_eq!(empty.image_fingerprint, image.fingerprint().unwrap());
        prop_assert_eq!(empty.relation_sort, TheorySortId(0));
        prop_assert_eq!(empty.language_fingerprint, image.language_fingerprint);
        prop_assert_eq!(empty.theory_fingerprint, image.theory_fingerprint);
        let mut evaluator = guard(commitment, salt);
        evaluator.decision = SemanticGuardDecision::Undetermined { reason: SemanticMatchUndetermined::PremiseEvaluationUnavailable, work: 1 };
        let (decision, used) = run(&image, depth, normalization_limits(), &mut evaluator, || false);
        prop_assert!(matches!(&decision, SemanticTransitionDecision::Undetermined { reason: SemanticMatchUndetermined::PremiseEvaluationUnavailable, work, .. } if *work == used), "evidence invariant");
        let mut groups = Vec::new();
        failure(&decision).visit_receipts(|group| groups.push(group.to_vec()), |_| panic!("no prepared step"), |_,_,_| panic!("judgments already forked"));
        prop_assert_eq!(groups.len(), count);
        prop_assert!(groups.iter().all(|group| matches!(group.as_slice(), [SemanticPremiseReceipt::Intrinsic { .. }, SemanticPremiseReceipt::JudgmentProof { .. }])), "evidence invariant");
        evaluator.decision = SemanticGuardDecision::Refuted { work: 1 };
        let (decision, _) = run(&image, depth, normalization_limits(), &mut evaluator, || false);
        prop_assert!(matches!(decision, SemanticTransitionDecision::ProvenSteps(roster) if roster.occurrences.is_empty()), "evidence invariant");
        let matcher = SemanticTransitionMatcher::restore(&image).unwrap();
        let rights = LanguageRights::from_rights([]);
        let (decision, _) = matcher.execute_rewrite_step_roster_accounted(SemanticRelationExecutionRequest {
            image: &image, relation_sort: TheorySortId(0), granted_rights: &rights, input: input(depth), limits: normalization_limits(),
        }, || false);
        prop_assert!(matches!(decision, SemanticTransitionDecision::Refuted { evidence: None, .. }), "evidence invariant");
    }

    #[test]
    fn generated_step_refusal_retains_owned_premise_receipts(count in 1usize..5, salt in any::<u8>(), depth in 1usize..5) {
        let (image, commitment) = evidence_image(count, salt);
        let (decision, _) = run(&image, depth, normalization_limits(), &mut guard(commitment, salt), || false);
        let SemanticTransitionDecision::ProvenSteps(roster) = decision else { panic!("complete occurrence roster") };
        prop_assert_eq!(roster.occurrences.len(), count);
        let before = input(depth).exact_key().as_bytes().to_vec();
        let after = input(depth - 1).exact_key().as_bytes().to_vec();
        let rule = image.rules.iter().find(|row| matches!(row.origin, TheoryRuleOriginV1::Rewrite { source: 0 })).unwrap().id;
        for occurrence in &roster.occurrences {
            prop_assert_eq!(occurrence.receipt.rule, rule);
            prop_assert_eq!(&occurrence.receipt.before, &before);
            prop_assert_eq!(&occurrence.receipt.after, &after);
            let [SemanticPremiseReceipt::Intrinsic { receipt, .. }, SemanticPremiseReceipt::JudgmentProof { proof, .. }, SemanticPremiseReceipt::Guard { guard_commitment, evidence_commitment, .. }] = occurrence.receipt.premises.as_slice() else { panic!("ordered evidence") };
            prop_assert_eq!(receipt.opcode, SemanticIntrinsicOpcodeV1::ExactTermEq);
            prop_assert_eq!(&receipt.inputs, &vec![after.clone(), after.clone()]);
            prop_assert_eq!(&proof.arguments, &vec![after.clone(), after.clone()]);
            prop_assert_eq!(*guard_commitment, commitment);
            prop_assert_eq!(*evidence_commitment, [salt; 32]);
        }
        let expected: Vec<_> = roster.occurrences.iter().map(|row| row.receipt.clone()).collect();
        let mut limits = normalization_limits();
        limits.outputs = 0;
        let (decision, used) = run(&image, depth, limits, &mut guard(commitment, salt), || false);
        prop_assert!(matches!(&decision, SemanticTransitionDecision::Undetermined { reason: SemanticMatchUndetermined::OutputLimitExceeded, work, .. } if *work == used), "evidence invariant");
        let mut retained = Vec::new();
        failure(&decision).visit_receipts(|_| panic!("publication stores steps"), |step| retained.push(step.clone()), |_,_,_| panic!("publication stores steps"));
        prop_assert_eq!(&retained, &expected);
        limits = normalization_limits();
        limits.proof_nodes = 2;
        let (decision, _) = run(&image, depth, limits, &mut guard(commitment, salt), || false);
        prop_assert!(matches!(&decision, SemanticTransitionDecision::Undetermined { reason: SemanticMatchUndetermined::ProofLimitExceeded, .. }), "evidence invariant");
        let mut groups = Vec::new();
        let mut returned = Vec::new();
        failure(&decision).visit_receipts(|group| groups.push(group.to_vec()), |_| panic!("entry evidence"), |r,p,proofs| { assert_eq!((r,p),(rule,1)); returned.extend_from_slice(proofs); });
        prop_assert_eq!(groups.len(), 3);
        prop_assert!(matches!(groups[0].as_slice(), [SemanticPremiseReceipt::Intrinsic { .. }]), "evidence invariant");
        prop_assert_eq!(&groups[1], &groups[0]);
        let [SemanticPremiseReceipt::JudgmentProof { proof, .. }] = groups[2].as_slice() else { panic!("pending proof") };
        let mut proofs = vec![proof.clone()];
        proofs.extend(returned);
        let expected_proofs: Vec<_> = expected.iter().map(|step| match &step.premises[1] { SemanticPremiseReceipt::JudgmentProof { proof, .. } => proof.clone(), _ => unreachable!() }).collect();
        prop_assert_eq!(proofs, expected_proofs);
        let mut evaluator = guard(commitment, salt);
        evaluator.decision = SemanticGuardDecision::Proven { evidence_commitment: [salt;32], work: u64::MAX };
        let (decision, used) = run(&image, depth, normalization_limits(), &mut evaluator, || false);
        prop_assert!(matches!(&decision, SemanticTransitionDecision::Undetermined { reason: SemanticMatchUndetermined::InvalidImageEvidence, work, .. } if *work == used), "evidence invariant");
        let mut pending_guard = false;
        failure(&decision).visit_receipts(|group| { pending_guard |= matches!(group, [SemanticPremiseReceipt::Guard { evidence_commitment, .. }] if *evidence_commitment == [salt;32]); }, |_| {}, |_,_,_| {});
        prop_assert!(pending_guard, "evidence invariant");
    }

    #[test]
    fn generated_step_cancellation_retains_owned_evidence(count in 1usize..5, salt in any::<u8>(), depth in 1usize..5) {
        let (image, commitment) = evidence_image(count, salt);
        let armed = Cell::new(false);
        let observed = Cell::new(false);
        let mut evaluator = Guard { commitment, decision: SemanticGuardDecision::Proven { evidence_commitment: [salt;32], work: 1 }, armed: Some(&armed), calls: 0 };
        let (decision, used) = run(&image, depth, normalization_limits(), &mut evaluator, || { let cancel = armed.get(); observed.set(observed.get() || cancel); cancel });
        prop_assert!(observed.get(), "evidence invariant");
        prop_assert_eq!(evaluator.calls, 1);
        prop_assert!(matches!(&decision, SemanticTransitionDecision::Undetermined { reason: SemanticMatchUndetermined::Cancelled, work, .. } if *work == used), "evidence invariant");
        let mut groups = Vec::new();
        failure(&decision).visit_receipts(|group| groups.push(group.to_vec()), |_| panic!("cancel before publication"), |_,_,_| panic!("complete proof bundle consumed"));
        prop_assert_eq!(groups.len(), count);
        let mut guards = 0;
        for group in groups {
            prop_assert!(matches!(&group[0], SemanticPremiseReceipt::Intrinsic { .. }), "evidence invariant");
            prop_assert!(matches!(&group[1], SemanticPremiseReceipt::JudgmentProof { .. }), "evidence invariant");
            if let Some(receipt) = group.get(2) {
                prop_assert!(matches!(receipt, SemanticPremiseReceipt::Guard { evidence_commitment, .. } if *evidence_commitment == [salt;32]), "evidence invariant");
                guards += 1;
            }
        }
        prop_assert_eq!(guards, 1);
    }
}
