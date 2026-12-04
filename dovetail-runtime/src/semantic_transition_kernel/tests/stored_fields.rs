use mettail_grammar_core::{
    AuthoredRuleId, CategoryId, JudgmentDecisionV1, ProductionId, SourceSemanticField,
    StoredLayout, StoredLayoutField, TheoryImageJudgmentAtomV1, TheoryImageTermNodeV1,
    TheoryImageVariableV1, TheoryJudgmentImageV1, TheoryJudgmentPatternEntryV1,
    TheoryJudgmentRuleProgramV1, TheoryPatternEntryId, TheoryPatternEntryV1,
    TheoryPatternInvocationV1, TheoryTermId, TheoryVariableRoleV1,
};
use proptest::prelude::*;

use super::*;

fn transition_diagnostic(decision: &SemanticTransitionDecision) -> String {
    match decision {
        SemanticTransitionDecision::Proven(_) => "Proven".into(),
        SemanticTransitionDecision::ProvenRelation(_) => "ProvenRelation".into(),
        SemanticTransitionDecision::ProvenSteps(_) => "ProvenSteps".into(),
        SemanticTransitionDecision::Refuted { reason, .. } => format!("Refuted({reason:?})"),
        SemanticTransitionDecision::Undetermined { reason, work, .. } => {
            format!("Undetermined({reason:?}, work={work})")
        },
    }
}

fn input_limits() -> SemanticInputLimits {
    SemanticInputLimits {
        work: 100_000,
        nodes: 2_000,
        bytes: 1 << 20,
    }
}

fn constructor(id: u32) -> TheoryImageOperatorV1 {
    TheoryImageOperatorV1::Constructor(TheoryConstructorId(id))
}

fn stored(
    graph: &mut EGraph<FramedSemanticOperator>,
    head: StoredFieldHead,
    children: Vec<EClassId>,
) -> EClassId {
    graph.add(ENode::new(head.encode().expect("stored head encoding"), children))
}

fn complete_key(graph: &EGraph<FramedSemanticOperator>, root: EClassId) -> ContentKey {
    exact_ground_key(
        graph,
        root,
        &mut 0,
        GroundKeyLimits {
            work: 100_000,
            nodes: 2_000,
            bytes: 1 << 20,
            limit_reason: SemanticMatchUndetermined::InputLimitExceeded,
        },
        &mut || false,
    )
    .expect("complete stored field key")
}

fn scope_image(function: u32) -> TheorySemanticImageV1 {
    let mut image = signature_image();
    image.sorts.push(sort(
        16,
        TheorySortKindImageV1::Function {
            domain: TheorySortId(2),
            codomain: TheorySortId(2),
            multiple: true,
        },
    ));
    for domain in [
        vec![TheorySortId(function)],
        vec![TheorySortId(function)],
        vec![TheorySortId(function), TheorySortId(function)],
        vec![TheorySortId(2), TheorySortId(1)],
        vec![TheorySortId(function), TheorySortId(2)],
    ] {
        image.constructors.push(TheoryConstructorImageV1 {
            id: TheoryConstructorId(image.constructors.len() as u32),
            domain,
            codomain: TheorySortId(2),
            grammar: None,
        });
    }
    image
}

fn forwarding_image(function: u32, positional: bool) -> TheorySemanticImageV1 {
    let mut image = scope_image(function);
    let apply = |id| TheoryImageTermNodeV1 {
        sort: TheorySortId(2),
        form: TheoryImageTermFormV1::Apply {
            operator: constructor(id),
            arguments: vec![TheoryTermId(0)],
            slots: Vec::new(),
            remainder: None,
            pathmap_mode: None,
        },
    };
    image.rules.push(TheoryRuleProgramV1 {
        id: TheoryRuleProgramId(0),
        origin: TheoryRuleOriginV1::Rewrite { source: 0 },
        disposition: TheoryRuleDispositionV1::Executable,
        name: "stored-field-forwarding".into(),
        variables: vec![TheoryImageVariableV1 {
            id: TheoryVariableId(0),
            sort: TheorySortId(function),
            role: TheoryVariableRoleV1::Input,
            context_index: None,
            binding_role:
                mettail_grammar_core::rewrite_family::binding_roles::BindingRole::OrdinaryValue,
            dependency_scope: Vec::new(),
            local_binder: false,
        }],
        terms: vec![
            TheoryImageTermNodeV1 {
                sort: TheorySortId(function),
                form: TheoryImageTermFormV1::Slot(TheoryVariableId(0)),
            },
            apply(3),
            apply(4),
        ],
        premises: Vec::new(),
        premise_roots: Vec::new(),
        left: TheoryTermId(1),
        right: TheoryTermId(2),
        charge: mettail_grammar_core::TheoryWorkChargeV1 {
            pattern_nodes: 2,
            template_nodes: 2,
            premise_nodes: 0,
            variable_slots: 1,
        },
    });
    if positional {
        image.patterns = TheoryPatternAutomatonV1 {
            states: vec![
                TheoryPatternStateV1 {
                    id: TheoryPatternStateId(0),
                    slot_count: 1,
                    form: TheoryPatternStateFormV1::Bind,
                },
                TheoryPatternStateV1 {
                    id: TheoryPatternStateId(1),
                    slot_count: 1,
                    form: TheoryPatternStateFormV1::Apply {
                        operator: constructor(3),
                        arguments: vec![TheoryPatternInvocationV1 {
                            state: TheoryPatternStateId(0),
                            parent_slots: vec![0],
                        }],
                    },
                },
            ],
            entries: vec![TheoryPatternEntryV1 {
                id: TheoryPatternEntryId(0),
                rule: TheoryRuleProgramId(0),
                root: TheoryPatternStateId(1),
                slot_variables: vec![TheoryVariableId(0)],
            }],
        };
    }
    image
        .actions
        .push(mettail_grammar_core::TheoryActionImageV1 {
            id: TheoryActionId(0),
            domain: vec![TheorySortId(2)],
            codomain: TheorySortId(2),
            transitions: vec![TheoryRuleProgramId(0)],
            effect: TheoryEffectId(0),
            effect_class: SemanticEffectClassV1::Pure,
            required_rights: LanguageRights::from_rights([LanguageRight::Reduce]),
            grade: TheorySortId(2),
            execution: TheoryActionExecutionImageV1::OneStep,
        });
    image
}

fn dispatch_image(function: u32, positional: bool, nested: bool) -> TheorySemanticImageV1 {
    let mut image = forwarding_image(function, positional);
    image.stored_layouts.push(StoredLayout {
        category: CategoryId(0),
        local_tag: 0,
        origin: StoredLayoutOrigin::Authored {
            constructor: TheoryConstructorId(3),
            occurrence: 0,
            production: ProductionId(0),
            rule: AuthoredRuleId(0),
        },
        engine: None,
        result_sort: TheorySortId(2),
        fields: vec![StoredLayoutField {
            slot: 0,
            shape: SourceSemanticField {
                kind: SourceSemanticFieldKind::Term(CategoryId(0)),
                optional: false,
            },
            nominal_sort: Some(TheorySortId(function)),
            argument_ordinal: Some(0),
        }],
    });
    if nested {
        let rule = &mut image.rules[0];
        for argument in [rule.left, rule.right] {
            rule.terms.push(TheoryImageTermNodeV1 {
                sort: TheorySortId(2),
                form: TheoryImageTermFormV1::Apply {
                    operator: constructor(2),
                    arguments: vec![argument],
                    slots: Vec::new(),
                    remainder: None,
                    pathmap_mode: None,
                },
            });
        }
        rule.left = TheoryTermId(3);
        rule.right = TheoryTermId(4);
        rule.charge.pattern_nodes += 1;
        rule.charge.template_nodes += 1;
        if positional {
            image.patterns.states.push(TheoryPatternStateV1 {
                id: TheoryPatternStateId(2),
                slot_count: 1,
                form: TheoryPatternStateFormV1::Apply {
                    operator: constructor(2),
                    arguments: vec![TheoryPatternInvocationV1 {
                        state: TheoryPatternStateId(1),
                        parent_slots: vec![0],
                    }],
                },
            });
            image.patterns.entries[0].root = TheoryPatternStateId(2);
        }
    }
    let rule = &image.rules[0];
    image.judgments.push(TheoryJudgmentImageV1 {
        id: TheoryJudgmentId(0),
        arguments: vec![TheorySortId(2)],
        decision: JudgmentDecisionV1::Exact,
        rules: vec![TheoryJudgmentRuleProgramId(0)],
    });
    image.judgment_rules.push(TheoryJudgmentRuleProgramV1 {
        id: TheoryJudgmentRuleProgramId(0),
        owner: TheoryJudgmentId(0),
        name: "stored-field-head".into(),
        variables: rule.variables.clone(),
        terms: rule.terms.clone(),
        premises: Vec::new(),
        conclusion: TheoryImageJudgmentAtomV1 {
            judgment: TheoryJudgmentId(0),
            terms: vec![rule.left],
        },
        charge: rule.charge,
    });
    if positional {
        let mut states = image.patterns.states.clone();
        let root = TheoryPatternStateId(states.len() as u32);
        states.push(TheoryPatternStateV1 {
            id: root,
            slot_count: 1,
            form: TheoryPatternStateFormV1::Apply {
                operator: TheoryImageOperatorV1::Judgment { judgment: TheoryJudgmentId(0) },
                arguments: vec![TheoryPatternInvocationV1 {
                    state: image.patterns.entries[0].root,
                    parent_slots: vec![0],
                }],
            },
        });
        image.judgment_patterns = TheoryJudgmentPatternAutomatonV1 {
            states,
            entries: vec![TheoryJudgmentPatternEntryV1 {
                id: TheoryPatternEntryId(0),
                rule: TheoryJudgmentRuleProgramId(0),
                root,
                slot_variables: vec![TheoryVariableId(0)],
            }],
        };
    }
    image
}

fn dispatch_root(
    graph: &mut EGraph<FramedSemanticOperator>,
    field: EClassId,
    complete: bool,
    nested: bool,
) -> EClassId {
    let root = if complete {
        stored(graph, StoredFieldHead::Outer { sort: TheorySortId(2), layout: 0 }, vec![field])
    } else {
        add(graph, constructor(3), vec![field])
    };
    if nested {
        add(graph, constructor(2), vec![root])
    } else {
        root
    }
}

fn judgment_limits() -> SemanticJudgmentLimits {
    SemanticJudgmentLimits {
        work: 100_000,
        frontier: 64,
        proofs: 16,
        proof_nodes: 1_000,
        term_nodes: 2_000,
        term_bytes: 1 << 20,
    }
}

fn nested_scope(
    graph: &mut EGraph<FramedSemanticOperator>,
    function: u32,
    multiple: bool,
    widths: &[u32],
    depth: u32,
    slot: u32,
    wrappers: usize,
) -> EClassId {
    let mut body =
        stored(graph, StoredFieldHead::Bound { sort: TheorySortId(2), depth, slot }, Vec::new());
    for _ in 0..wrappers {
        body = add(graph, constructor(2), vec![body]);
    }
    for (index, &arity) in widths.iter().enumerate() {
        body = stored(
            graph,
            StoredFieldHead::Scope {
                sort: TheorySortId(function),
                multiple,
                arity,
            },
            vec![body],
        );
        if index + 1 != widths.len() {
            body = add(graph, constructor(3), vec![body]);
        }
    }
    body
}

fn admit(graph: EGraph<FramedSemanticOperator>, root: EClassId) -> SemanticTransitionInput {
    let SemanticInputDecision::Proven(input) =
        SemanticTransitionInput::admit(graph, root, input_limits(), || false)
    else {
        panic!("structural input admission")
    };
    input
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn generated_stored_head_codec(
        sort in any::<u32>(),
        multiple in any::<bool>(),
        arity in any::<u32>(),
        depth in any::<u32>(),
        slot in any::<u32>(),
        degree in 0usize..16,
    ) {
        for (head, children, tag, width) in [
            (StoredFieldHead::Scope { sort: TheorySortId(sort), multiple, arity }, 1, 0, 10),
            (StoredFieldHead::Bound { sort: TheorySortId(sort), depth, slot }, 0, 1, 13),
        ] {
            let encoded = head.encode().unwrap();
            prop_assert_eq!(StoredFieldHead::decode(&encoded, children), Some(head));
            prop_assert_eq!(StoredFieldHead::decode(&encoded, 1 - children), None);
            prop_assert_eq!(encoded.stable_discriminant(), u32::MAX);
            prop_assert_eq!(encoded.payload_segments().len(), 2);
            prop_assert_eq!(&encoded.payload_segments()[0], b"mettail-theory-stored-field/1");
            let payload = &encoded.payload_segments()[1];
            prop_assert_eq!(payload.len(), width);
            prop_assert_eq!(payload[0], tag);
            prop_assert_eq!(&payload[1..5], &sort.to_le_bytes());
            if let StoredFieldHead::Scope { .. } = head {
                prop_assert_eq!(payload[5], u8::from(multiple));
                prop_assert_eq!(&payload[6..10], &arity.to_le_bytes());
            } else {
                prop_assert_eq!(&payload[5..9], &depth.to_le_bytes());
                prop_assert_eq!(&payload[9..13], &slot.to_le_bytes());
            }
            let mut exact = Vec::new();
            encoded.write_content(&mut exact);
            prop_assert_eq!(head.framed_bytes(), exact.len());
            prop_assert_eq!(head.fresh_node_payload_bytes(degree).unwrap(),
                (degree + 4) * (exact.len() + 4 * degree) + 4 * degree + 13);
            prop_assert_eq!(head.fresh_node_payload_bytes(usize::MAX),
                Err(SemanticMatchUndetermined::InputLimitExceeded));
            for size in 0..payload.len() {
                let truncated = FramedSemanticOperator::new(u32::MAX, vec![
                    encoded.payload_segments()[0].clone(), payload[..size].to_vec(),
                ]);
                prop_assert_eq!(StoredFieldHead::decode(&truncated, children), None);
            }
            let mut extra = encoded.payload_segments().to_vec();
            extra[1].push(0);
            prop_assert_eq!(StoredFieldHead::decode(&FramedSemanticOperator::new(u32::MAX, extra), children), None);
            let mut wrong_domain = encoded.payload_segments().to_vec();
            wrong_domain[0] = THEORY_OPERATOR_DOMAIN.to_vec();
            prop_assert_eq!(StoredFieldHead::decode(&FramedSemanticOperator::new(u32::MAX, wrong_domain), children), None);
            let mut wrong_tag = encoded.payload_segments().to_vec();
            wrong_tag[1][0] = 2;
            prop_assert_eq!(StoredFieldHead::decode(&FramedSemanticOperator::new(u32::MAX, wrong_tag), children), None);
            let mut extra_segment = encoded.payload_segments().to_vec();
            extra_segment.push(Vec::new());
            prop_assert_eq!(StoredFieldHead::decode(&FramedSemanticOperator::new(u32::MAX, extra_segment), children), None);
            prop_assert_eq!(StoredFieldHead::decode(&FramedSemanticOperator::new(0, encoded.payload_segments().to_vec()), children), None);
        }
        let mut invalid_mode = StoredFieldHead::Scope { sort: TheorySortId(sort), multiple, arity }.encode().unwrap().payload_segments().to_vec();
        invalid_mode[1][5] = 2;
        prop_assert_eq!(StoredFieldHead::decode(&FramedSemanticOperator::new(u32::MAX, invalid_mode), 1), None);
        let original = constructor(sort);
        let original_bytes = theory_operator_to_machine(&original);
        prop_assert_eq!(StoredFieldHead::decode(&original_bytes, 0), None);
        prop_assert_eq!(TheoryPositionalNativeEncoding::new(&original).unwrap().unwrap().encode().unwrap(), original_bytes);
    }

    #[test]
    fn generated_stored_scope_frames(
        mut widths in proptest::collection::vec(0u32..5, 1..6),
        depth_seed in any::<u8>(),
        slot_seed in any::<u8>(),
        target_width in 1u32..5,
        wrappers in 0usize..4,
    ) {
        let depth = usize::from(depth_seed) % widths.len();
        widths[depth] = target_width;
        let slot = u32::from(slot_seed) % target_width;
        let image = scope_image(9);
        let mut graph = EGraph::new();
        let root = nested_scope(&mut graph, 9, true, &widths, depth as u32, slot, wrappers);
        prop_assert_eq!(validate(&image, &graph, root, TheorySortId(9), 100_000), Ok(()));
        prop_assert_eq!(validate(&image, &graph, root, TheorySortId(7), 100_000), Err(SemanticMatchUndetermined::InvalidImageEvidence));
        for (bad_depth, bad_slot) in [(widths.len() as u32, slot), (depth as u32, target_width)] {
            let invalid = nested_scope(&mut graph, 9, true, &widths, bad_depth, bad_slot, wrappers);
            prop_assert_eq!(validate(&image, &graph, invalid, TheorySortId(9), 100_000), Err(SemanticMatchUndetermined::InvalidImageEvidence));
        }
        let shared = stored(&mut graph, StoredFieldHead::Bound { sort: TheorySortId(2), depth: 0, slot: target_width - 1 }, Vec::new());
        let valid = stored(&mut graph, StoredFieldHead::Scope { sort: TheorySortId(9), multiple: true, arity: target_width }, vec![shared]);
        let invalid = stored(&mut graph, StoredFieldHead::Scope { sort: TheorySortId(9), multiple: true, arity: target_width - 1 }, vec![shared]);
        let repeated = add(&mut graph, constructor(5), vec![valid, valid]);
        prop_assert_eq!(validate(&image, &graph, repeated, TheorySortId(2), 100_000), Ok(()));
        for children in [vec![valid, invalid], vec![invalid, valid]] {
            let pair = add(&mut graph, constructor(5), children);
            prop_assert_eq!(validate(&image, &graph, pair, TheorySortId(2), 100_000), Err(SemanticMatchUndetermined::InvalidImageEvidence));
        }
        let nominal_pair = add(&mut graph, constructor(6), vec![shared, shared]);
        let nominal_scope = stored(&mut graph, StoredFieldHead::Scope { sort: TheorySortId(9), multiple: true, arity: target_width }, vec![nominal_pair]);
        prop_assert_eq!(validate(&image, &graph, nominal_scope, TheorySortId(9), 100_000), Err(SemanticMatchUndetermined::InvalidImageEvidence));
        let naked = add(&mut graph, constructor(7), vec![valid, shared]);
        prop_assert_eq!(validate(&image, &graph, naked, TheorySortId(2), 100_000), Err(SemanticMatchUndetermined::InvalidImageEvidence));
        let changed_sort = stored(&mut graph, StoredFieldHead::Scope { sort: TheorySortId(16), multiple: true, arity: target_width }, vec![shared]);
        prop_assert_eq!(validate(&image, &graph, changed_sort, TheorySortId(16), 100_000), Ok(()));
        prop_assert_eq!(validate(&image, &graph, changed_sort, TheorySortId(9), 100_000), Err(SemanticMatchUndetermined::InvalidImageEvidence));
        let first_slot = stored(&mut graph, StoredFieldHead::Bound { sort: TheorySortId(2), depth: 0, slot: 0 }, Vec::new());
        let single = stored(&mut graph, StoredFieldHead::Scope { sort: TheorySortId(7), multiple: false, arity: 1 }, vec![first_slot]);
        prop_assert_eq!(validate(&image, &graph, single, TheorySortId(7), 100_000), Ok(()));
        for arity in [0, 2] {
            let invalid_single = stored(&mut graph, StoredFieldHead::Scope { sort: TheorySortId(7), multiple: false, arity }, vec![first_slot]);
            prop_assert_eq!(validate(&image, &graph, invalid_single, TheorySortId(7), 100_000), Err(SemanticMatchUndetermined::InvalidImageEvidence));
        }
        let empty_body = add(&mut graph, constructor(0), Vec::new());
        let empty = stored(&mut graph, StoredFieldHead::Scope { sort: TheorySortId(9), multiple: true, arity: 0 }, vec![empty_body]);
        prop_assert_eq!(validate(&image, &graph, empty, TheorySortId(9), 100_000), Ok(()));
        let outer = stored(&mut graph, StoredFieldHead::Bound { sort: TheorySortId(2), depth: 1, slot: 0 }, Vec::new());
        let inner = stored(&mut graph, StoredFieldHead::Scope { sort: TheorySortId(9), multiple: true, arity: 0 }, vec![outer]);
        let inner_body = add(&mut graph, constructor(3), vec![inner]);
        let empty_depth = stored(&mut graph, StoredFieldHead::Scope { sort: TheorySortId(9), multiple: true, arity: 1 }, vec![inner_body]);
        prop_assert_eq!(validate(&image, &graph, empty_depth, TheorySortId(9), 100_000), Ok(()));
        let wrong_domain = stored(&mut graph, StoredFieldHead::Scope { sort: TheorySortId(8), multiple: false, arity: 1 }, vec![shared]);
        prop_assert_eq!(validate(&image, &graph, wrong_domain, TheorySortId(8), 100_000), Err(SemanticMatchUndetermined::InvalidImageEvidence));
    }

    #[test]
    fn generated_stored_scope_forwarding(
        multiple in any::<bool>(),
        positional in any::<bool>(),
        width in 1u32..5,
        levels in 1usize..5,
        depth_seed in any::<u8>(),
        slot_seed in any::<u8>(),
        wrappers in 0usize..4,
    ) {
        let function = if multiple { 9 } else { 7 };
        let width = if multiple { width } else { 1 };
        let depth = u32::from(depth_seed) % levels as u32;
        let slot = u32::from(slot_seed) % width;
        for (complete, nested) in [(false, false), (true, false), (false, true), (true, true)] {
            let image = dispatch_image(function, positional, nested);
            let matcher = SemanticTransitionMatcher::restore(&image).unwrap();
            let mut graph = EGraph::new();
            let field = nested_scope(&mut graph, function, multiple, &vec![width; levels], depth, slot, wrappers);
            let field_key = complete_key(&graph, field);
            let root = dispatch_root(&mut graph, field, complete, nested);
            let root_key = complete_key(&graph, root);
            let nodes = graph.node_count();
            let proof_rights = LanguageRights::from_rights([LanguageRight::Check, LanguageRight::SearchProof]);
            let (judgment, work, stats) = matcher.prove_ground_judgment_accounted(SemanticJudgmentProofRequest {
                image: &image, judgment: TheoryJudgmentId(0), granted_rights: &proof_rights,
                egraph: &graph, arguments: &[root], limits: judgment_limits(),
            }, || false);
            let SemanticJudgmentDecision::Proven(proofs) = judgment else {
                return Err(TestCaseError::fail(format!("constructor-headed judgment complete={complete} nested={nested}: {judgment:?}")));
            };
            prop_assert_eq!(proofs.proofs.len(), 1);
            let receipt = &proofs.proofs[0];
            prop_assert_eq!(receipt.judgment, TheoryJudgmentId(0));
            prop_assert_eq!(&receipt.arguments, &vec![root_key.as_bytes().to_vec()]);
            prop_assert_eq!(receipt.steps.len(), 1);
            prop_assert_eq!(receipt.steps[0].rule, TheoryJudgmentRuleProgramId(0));
            prop_assert_eq!(receipt.steps[0].parent_activation, None);
            prop_assert_eq!(receipt.steps[0].premise_index, None);
            prop_assert_eq!(receipt.work, work);
            prop_assert_eq!(proofs.work, work);
            prop_assert_eq!(proofs.stats, stats);
            if !complete && positional { prop_assert!(stats.application_roots > 0); }
            prop_assert_eq!(graph.node_count(), nodes);
            prop_assert_eq!(complete_key(&graph, root), root_key);
            let rights = LanguageRights::from_rights([LanguageRight::Reduce]);
            let input = admit(graph, root);
            let [root_node] = input.egraph().nodes(input.root()) else { panic!("one admitted root") };
            let constructor_node = if nested {
                let [inner] = input.egraph().nodes(root_node.children[0]) else { panic!("one admitted inner constructor") };
                inner
            } else { root_node };
            let expected_retained = input.egraph().find(constructor_node.children[0]);
            let decision = matcher.execute_action(SemanticActionExecutionRequest {
                image: &image,
                action: TheoryActionId(0),
                granted_rights: &rights,
                input,
                limits: semantic_limits(),
            }, || false);
            let SemanticTransitionDecision::Proven(proven) = decision else {
                return Err(TestCaseError::fail(format!("the registered forwarding rule must publish one result complete={complete} nested={nested}: {}", transition_diagnostic(&decision))));
            };
            let (graph, transitions) = proven.into_parts();
            prop_assert_eq!(transitions.len(), 1);
            let transition = &transitions[0];
            prop_assert_eq!(transition.receipt.rule, TheoryRuleProgramId(0));
            prop_assert_eq!(transition.output_sort, TheorySortId(2));
            let retained = transition.substitution.get(TheoryVariableId(0)).unwrap();
            prop_assert_eq!(retained, expected_retained);
            prop_assert_eq!(complete_key(&graph, retained), field_key.clone());
            let [output] = graph.nodes(transition.output) else {
                return Err(TestCaseError::fail("the output must have one exact node"));
            };
            let output = if nested {
                prop_assert_eq!(&output.op, &theory_operator_to_machine(&constructor(2)));
                prop_assert_eq!(output.children.len(), 1);
                let [inner] = graph.nodes(output.children[0]) else { return Err(TestCaseError::fail("the nested output must have one exact node")); };
                inner
            } else { output };
            prop_assert_eq!(&output.op, &theory_operator_to_machine(&constructor(4)));
            prop_assert_eq!(output.children.len(), 1);
            prop_assert_eq!(graph.find(output.children[0]), expected_retained);
            prop_assert_eq!(complete_key(&graph, output.children[0]), field_key);
            prop_assert_eq!(validate(&image, &graph, transition.output, TheorySortId(2), 100_000), Ok(()));
        }
    }

    #[test]
    fn generated_stored_scope_first_refusal(
        width in 1u32..5,
        wrappers in 0usize..8,
        initial in 0u64..32,
        positional in any::<bool>(),
    ) {
        let image = forwarding_image(9, positional);
        let mut graph = EGraph::new();
        let field = nested_scope(&mut graph, 9, true, &[width], 0, width - 1, wrappers);
        let before = complete_key(&graph, field);
        let nodes = graph.node_count();
        let (result, work) = validate_ground_term_accounted(&image, &graph, field, TheorySortId(9), input_limits(), initial, || false);
        prop_assert_eq!(result, Ok(()));
        prop_assert!(work > initial);
        let exact = SemanticInputLimits { work, ..input_limits() };
        prop_assert_eq!(validate_ground_term_accounted(&image, &graph, field, TheorySortId(9), exact, initial, || false), (Ok(()), work));
        let under = SemanticInputLimits { work: work - 1, ..input_limits() };
        let (refused, charged) = validate_ground_term_accounted(&image, &graph, field, TheorySortId(9), under, initial, || false);
        prop_assert_eq!(refused, Err(SemanticMatchUndetermined::WorkBudgetExhausted));
        prop_assert!(charged >= initial && charged <= under.work);
        let (cancelled, charged) = validate_ground_term_accounted(&image, &graph, field, TheorySortId(9), input_limits(), initial, || true);
        prop_assert_eq!(cancelled, Err(SemanticMatchUndetermined::Cancelled));
        prop_assert_eq!(charged, initial);
        for limits in [SemanticInputLimits { nodes: 0, ..input_limits() }, SemanticInputLimits { bytes: 0, ..input_limits() }] {
            let mut limited_graph = EGraph::new();
            let limited_field = nested_scope(&mut limited_graph, 9, true, &[width], 0, width - 1, wrappers);
            let (refused, _) = SemanticTransitionInput::admit_accounted(limited_graph, limited_field, limits, || false);
            prop_assert!(matches!(refused, SemanticInputDecision::Undetermined { reason: SemanticMatchUndetermined::InputLimitExceeded, .. }),
                "structural admission must enforce the node and byte limits");
        }
        prop_assert_eq!(graph.node_count(), nodes);
        prop_assert_eq!(complete_key(&graph, field), before);
        let naked = stored(&mut graph, StoredFieldHead::Bound { sort: TheorySortId(2), depth: 0, slot: 0 }, Vec::new());
        prop_assert_eq!(validate_ground_term_accounted(&image, &graph, naked, TheorySortId(2), input_limits(), initial, || false).0,
            Err(SemanticMatchUndetermined::InvalidImageEvidence));
        let wrong_mode = stored(&mut graph, StoredFieldHead::Scope { sort: TheorySortId(9), multiple: false, arity: width }, vec![naked]);
        prop_assert_eq!(validate_ground_term_accounted(&image, &graph, wrong_mode, TheorySortId(9), input_limits(), initial, || false).0,
            Err(SemanticMatchUndetermined::InvalidImageEvidence));
        let mut malformed = StoredFieldHead::Scope { sort: TheorySortId(9), multiple: true, arity: width }.encode().unwrap().payload_segments().to_vec();
        malformed[1].push(0);
        let invalid = graph.add(ENode::new(FramedSemanticOperator::new(u32::MAX, malformed), vec![naked]));
        let pair = add(&mut graph, constructor(5), vec![field, invalid]);
        let late_scope = stored(&mut graph, StoredFieldHead::Scope { sort: TheorySortId(9), multiple: true, arity: width }, vec![pair]);
        let root = add(&mut graph, constructor(3), vec![late_scope]);
        let matcher = SemanticTransitionMatcher::restore(&image).unwrap();
        let rights = LanguageRights::from_rights([LanguageRight::Reduce]);
        let decision = matcher.execute_action(SemanticActionExecutionRequest {
            image: &image,
            action: TheoryActionId(0),
            granted_rights: &rights,
            input: admit(graph, root),
            limits: semantic_limits(),
        }, || false);
        prop_assert!(matches!(decision, SemanticTransitionDecision::Refuted { reason: SemanticMatchRefutation::RequestRejected, .. }),
            "a late invalid stored field must publish no successful action result");
        for nested in [false, true] {
            let image = dispatch_image(9, positional, nested);
            let matcher = SemanticTransitionMatcher::restore(&image).unwrap();
            let run = |cap: u64, cancel: &mut dyn FnMut() -> bool| {
                let mut graph = EGraph::new();
                let field = nested_scope(&mut graph, 9, true, &[width], 0, width - 1, wrappers);
                let root = dispatch_root(&mut graph, field, true, nested);
                matcher.execute_action_accounted(SemanticActionExecutionRequest {
                    image: &image, action: TheoryActionId(0), granted_rights: &rights,
                    input: admit(graph, root), limits: SemanticTransitionLimits { work: cap, ..semantic_limits() },
                }, cancel)
            };
            let mut polls = 0;
            let (expected, used) = run(100_000, &mut || { polls += 1; false });
            let SemanticTransitionDecision::Proven(expected) = expected else { return Err(TestCaseError::fail(format!("complete dispatch must finish before limit checks: {}", transition_diagnostic(&expected)))); };
            let (expected_graph, expected_rows) = expected.into_parts();
            prop_assert_eq!(expected_rows.len(), 1);
            let expected_key = complete_key(&expected_graph, expected_rows[0].output);
            prop_assert!(used > 0 && polls > 1);
            let (exact, exact_used) = run(used, &mut || false);
            let SemanticTransitionDecision::Proven(exact) = exact else { return Err(TestCaseError::fail(format!("exact complete dispatch work: {}", transition_diagnostic(&exact)))); };
            let (exact_graph, exact_rows) = exact.into_parts();
            prop_assert_eq!(exact_rows.len(), 1);
            prop_assert_eq!(complete_key(&exact_graph, exact_rows[0].output), expected_key.clone());
            prop_assert_eq!(exact_used, used);
            let (under, under_used) = run(used - 1, &mut || false);
            prop_assert!(matches!(under, SemanticTransitionDecision::Undetermined { reason: SemanticMatchUndetermined::WorkBudgetExhausted, .. }), "late action work refusal must return no result: {}", transition_diagnostic(&under));
            prop_assert!(under_used <= used - 1);
            for stop in [1, 1 + initial as usize % polls, polls] {
                let mut observed = 0;
                let mut requested = false;
                let (decision, _) = run(100_000, &mut || {
                    observed += 1;
                    let selected = observed == stop;
                    requested |= selected;
                    selected
                });
                prop_assert_eq!(matches!(&decision, SemanticTransitionDecision::Undetermined { reason: SemanticMatchUndetermined::Cancelled, .. }), requested, "every observed action cancellation must refuse");
                if requested {
                    prop_assert_eq!(observed, stop);
                } else {
                    let SemanticTransitionDecision::Proven(proven) = decision else { return Err(TestCaseError::fail(format!("unreached action cancellation must return a complete result: {}", transition_diagnostic(&decision)))); };
                    let (graph, rows) = proven.into_parts();
                    prop_assert_eq!(rows.len(), 1);
                    prop_assert_eq!(complete_key(&graph, rows[0].output), expected_key.clone());
                    prop_assert!(observed < stop);
                }
                if stop == 1 { prop_assert!(requested); }
            }
            let mut graph = EGraph::new();
            let field = nested_scope(&mut graph, 9, true, &[width], 0, width - 1, wrappers);
            let root = dispatch_root(&mut graph, field, true, nested);
            let before = complete_key(&graph, root);
            let nodes = graph.node_count();
            let proof_rights = LanguageRights::from_rights([LanguageRight::Check, LanguageRight::SearchProof]);
            let run_judgment = |cap: u64, cancel: &mut dyn FnMut() -> bool| {
                matcher.prove_ground_judgment_accounted(SemanticJudgmentProofRequest {
                    image: &image, judgment: TheoryJudgmentId(0), granted_rights: &proof_rights,
                    egraph: &graph, arguments: &[root], limits: SemanticJudgmentLimits { work: cap, ..judgment_limits() },
                }, cancel)
            };
            let mut polls = 0;
            let (expected, used, stats) = run_judgment(100_000, &mut || { polls += 1; false });
            let SemanticJudgmentDecision::Proven(proven) = &expected else { return Err(TestCaseError::fail(format!("complete judgment must finish before limit checks: {expected:?}"))); };
            prop_assert_eq!(proven.proofs.len(), 1);
            prop_assert!(used > 0 && polls > 1);
            prop_assert_eq!(run_judgment(used, &mut || false), (expected.clone(), used, stats));
            let (under, under_used, _) = run_judgment(used - 1, &mut || false);
            prop_assert!(matches!(under, SemanticJudgmentDecision::Undetermined { reason: SemanticMatchUndetermined::WorkBudgetExhausted, .. }), "late judgment work refusal must return no proof prefix: {under:?}");
            prop_assert!(under_used <= used - 1);
            for stop in [1, 1 + initial as usize % polls, polls] {
                let mut observed = 0;
                let mut requested = false;
                let (decision, _, _) = run_judgment(100_000, &mut || {
                    observed += 1;
                    let selected = observed == stop;
                    requested |= selected;
                    selected
                });
                prop_assert_eq!(matches!(&decision, SemanticJudgmentDecision::Undetermined { reason: SemanticMatchUndetermined::Cancelled, .. }), requested, "every observed judgment cancellation must refuse");
                if requested { prop_assert_eq!(observed, stop); }
                else { prop_assert_eq!(decision, expected.clone()); prop_assert!(observed < stop); }
                if stop == 1 { prop_assert!(requested); }
            }
            prop_assert_eq!(graph.node_count(), nodes);
            prop_assert_eq!(complete_key(&graph, root), before);
        }
    }
}
