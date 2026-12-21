use mettail_dovetail_runtime::{
    theory_operator_to_machine, validate_ground_term_accounted, SemanticActionExecutionRequest,
    SemanticTransitionDecision, SemanticTransitionLimits, SemanticTransitionMatcher,
    StoredFieldHead,
};
use mettail_elab::canonical::RhoValue;
use mettail_grammar_core::*;
use mettail_rholang_codegen::ReflectedStoredField;
use models::rhoapi::expr::ExprInstance::EListBody;
use proptest::prelude::*;
use prost::Message;

use super::argument_plan_tests::{
    base, complete_source_layouts, function_pair, pair_index, set_occurrences,
};
use super::*;
use crate::language_install::tests::{install_binding_core, pair_value};

const WORK: u64 = 20_000_000;
const BYTES: usize = 20_000_000;

pub(crate) fn limits() -> SemanticInputLimits {
    SemanticInputLimits { work: WORK, nodes: 10_000, bytes: BYTES }
}

pub(crate) fn sort_id(installed: &InstalledLanguage, name: &str) -> TheorySortId {
    TheorySortId(
        installed
            .language_core()
            .theory
            .sorts
            .iter()
            .position(|sort| sort.name == name)
            .unwrap() as u32,
    )
}

pub(crate) fn owner(installed: &InstalledLanguage) -> String {
    crate::language_install::grammar_fingerprint_label(installed.commitment().language_fingerprint)
}

pub(crate) fn copied(par: &Par) -> Par {
    Par::decode(par.encode_to_vec().as_slice()).unwrap()
}

pub(super) fn field<C: FnMut() -> bool>(
    context: &ReflectedPositionalContext<'_>,
    head: ReflectedStoredField,
    children: Vec<(Par, bool)>,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> (Par, bool) {
    let label = head.encode(budget).unwrap();
    context.assemble(&label, children, budget).unwrap()
}

fn tower_core(levels: usize) -> (LanguageCoreV1, Vec<String>) {
    let mut core = base();
    let mut names = Vec::new();
    for index in 0..levels {
        let name = format!("StoredScope{index}");
        core.theory.sorts.push(TheorySortV1 {
            name: name.clone(),
            kind: TheorySortKindV1::Function {
                domain: "Expr".into(),
                codomain: names.last().cloned().unwrap_or_else(|| "Expr".into()),
                multiple: true,
            },
        });
        names.push(name);
    }
    core.grammar.categories.push(Category {
        id: CategoryId(core.grammar.categories.len() as u32),
        name: "StoredBool".into(),
        carrier: Carrier::Builtin(BuiltinCarrier::Boolean),
        primary: false,
        admits_variables: false,
        scalar: None,
    });
    core.theory.sorts.push(TheorySortV1 {
        name: "StoredBool".into(),
        kind: TheorySortKindV1::Syntax {
            literal: Some(TheoryLiteralCarrierV1::Boolean),
        },
    });
    core.theory.sorts.push(TheorySortV1 {
        name: "StoredNative".into(),
        kind: TheorySortKindV1::Function {
            domain: "Expr".into(),
            codomain: "StoredBool".into(),
            multiple: false,
        },
    });
    (core, names)
}

fn reflected_tower<C: FnMut() -> bool>(
    context: &ReflectedPositionalContext<'_>,
    widths: &[u32],
    depth: u32,
    slot: u32,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> (Par, bool) {
    let mut value = field(context, ReflectedStoredField::Bound { depth, slot }, Vec::new(), budget);
    for &arity in widths {
        value = field(
            context,
            ReflectedStoredField::Scope { multiple: true, arity },
            vec![value],
            budget,
        );
    }
    value
}

fn reference_tower(
    installed: &InstalledLanguage,
    names: &[String],
    widths: &[u32],
    depth: u32,
    slot: u32,
) -> SemanticTransitionInput {
    let mut graph = EGraph::new();
    let mut root = graph.add(ENode::leaf(
        StoredFieldHead::Bound {
            sort: sort_id(installed, "Expr"),
            depth,
            slot,
        }
        .encode()
        .unwrap(),
    ));
    for (name, &arity) in names.iter().zip(widths) {
        root = graph.add(ENode::new(
            StoredFieldHead::Scope {
                sort: sort_id(installed, name),
                multiple: true,
                arity,
            }
            .encode()
            .unwrap(),
            vec![root],
        ));
    }
    let expected = sort_id(installed, names.last().unwrap());
    assert_eq!(
        validate_ground_term_accounted(
            installed.semantic_image().unwrap(),
            &graph,
            root,
            expected,
            limits(),
            0,
            || false
        )
        .0,
        Ok(())
    );
    let SemanticInputDecision::Proven(input) =
        SemanticTransitionInput::admit(graph, root, limits(), || false)
    else {
        panic!("the complete reference graph must admit")
    };
    input
}

fn mapping_core(order: &[usize], fields: Vec<FieldSource>) -> LanguageCoreV1 {
    let mut core = base();
    let (_, ty, _) = function_pair(&mut core, 0, 0, false, false);
    let index = pair_index(&core);
    let store = core.grammar.authored.as_mut().unwrap();
    let mut rule = match store
        .get(core.grammar.productions[index].authored.unwrap().0)
        .unwrap()
    {
        AuthoredNode::Rule(rule) => rule.clone(),
        _ => unreachable!(),
    };
    let mut parameters = match store.get(rule.term_context.unwrap().0).unwrap() {
        AuthoredNode::Params(parameters) => parameters.clone(),
        _ => unreachable!(),
    };
    let name = match store.get(parameters[1].0).unwrap() {
        AuthoredNode::Param(AuthoredParam::Simple { name, .. }) => *name,
        _ => unreachable!(),
    };
    parameters[1] = AuthoredParamId(
        store
            .try_push(AuthoredNode::Param(AuthoredParam::Simple { name, ty }))
            .unwrap(),
    );
    rule.term_context =
        Some(AuthoredParamsId(store.try_push(AuthoredNode::Params(parameters)).unwrap()));
    core.grammar.productions[index].authored =
        Some(AuthoredRuleId(store.try_push(AuthoredNode::Rule(rule)).unwrap()));
    core.theory.sorts.push(TheorySortV1 {
        name: "StoredOtherFunction".into(),
        kind: TheorySortKindV1::Function {
            domain: "Expr".into(),
            codomain: "Expr".into(),
            multiple: false,
        },
    });
    core.theory
        .constructors
        .iter_mut()
        .find(|row| row.name == "Pair")
        .unwrap()
        .domain[1] = "StoredOtherFunction".into();
    set_occurrences(&mut core, index, order, fields);
    complete_source_layouts(&mut core);
    core
}

pub(crate) fn forwarding_core() -> LanguageCoreV1 {
    forwarding_core_with_binder(false)
}

pub(crate) fn forwarding_core_with_binder(binder: bool) -> LanguageCoreV1 {
    let text = |value: &str| RhoValue::String(value.into());
    let mut value =
        pair_value("StoredForwarding", RhoValue::List(vec![text("Construct"), text("Reduce")]));
    let RhoValue::Map(fields) = &mut value else {
        unreachable!()
    };
    fields.insert("mettail".into(), text("language/3"));
    let RhoValue::List(terms) = fields.get_mut("terms").unwrap() else {
        unreachable!()
    };
    for label in ["C", "D"] {
        terms.push(RhoValue::Map(
            [
                ("label".into(), text(label)),
                ("category".into(), text("Expr")),
                (
                    "context".into(),
                    RhoValue::List(vec![RhoValue::List(vec![
                        text("param"),
                        text("f"),
                        RhoValue::List(vec![text("arrow"), text("Expr"), text("Expr")]),
                    ])]),
                ),
                (
                    "syntax".into(),
                    RhoValue::List(vec![
                        RhoValue::List(vec![text("lit"), text(label)]),
                        RhoValue::List(vec![text("lit"), text("(")]),
                        text("f"),
                        RhoValue::List(vec![text("lit"), text(")")]),
                    ]),
                ),
            ]
            .into_iter()
            .collect(),
        ));
    }
    if binder {
        terms.push(RhoValue::Map(
            [
                ("label".into(), text("Bind")),
                ("category".into(), text("Expr")),
                (
                    "context".into(),
                    RhoValue::List(vec![RhoValue::List(vec![
                        text("binder"),
                        text("x"),
                        text("body"),
                        RhoValue::List(vec![text("arrow"), text("Expr"), text("Expr")]),
                    ])]),
                ),
                (
                    "syntax".into(),
                    RhoValue::List(vec![
                        RhoValue::List(vec![text("lit"), text("bind")]),
                        RhoValue::List(vec![text("lit"), text("(")]),
                        text("x"),
                        RhoValue::List(vec![text("lit"), text(":")]),
                        text("body"),
                        RhoValue::List(vec![text("lit"), text(")")]),
                    ]),
                ),
            ]
            .into_iter()
            .collect(),
        ));
    }
    let mut core = mettail_elab::canonical::value_to_language_core(&value).unwrap();
    let function = core
        .theory
        .constructors
        .iter()
        .find(|row| row.name == "C")
        .unwrap()
        .domain[0]
        .clone();
    let apply = |name: &str| TheoryTermNodeV1 {
        sort: "Expr".into(),
        form: TheoryTermFormV1::Constructor {
            constructor: name.into(),
            arguments: vec![TheoryTermId(0)],
        },
    };
    core.theory.rewrites.push(TheoryRewriteV1 {
        name: "StoredForward".into(),
        arena: TheoryRuleArenaV1 {
            variables: vec![TheoryVariableV1 {
                id: TheoryVariableId(0),
                name: "f".into(),
                sort: function.clone(),
                role: TheoryVariableRoleV1::Input,
                context_index: None,
                binding_role:
                    mettail_grammar_core::rewrite_family::binding_roles::BindingRole::OrdinaryValue,
                dependency_scope: Vec::new(),
                local_binder: false,
            }],
            terms: vec![
                TheoryTermNodeV1 {
                    sort: function,
                    form: TheoryTermFormV1::Variable(TheoryVariableId(0)),
                },
                apply("C"),
                apply("D"),
            ],
            premises: Vec::new(),
            premise_roots: Vec::new(),
        },
        left: TheoryTermId(1),
        right: TheoryTermId(2),
    });
    core.theory.effects.push(EffectDeclV1 {
        name: "StoredPure".into(),
        class: SemanticEffectClassV1::Pure,
        requires: Vec::new(),
        emits: Vec::new(),
    });
    core.theory.actions.push(SemanticActionV1 {
        id: "StoredForward".into(),
        domain: vec!["Expr".into()],
        codomain: "Expr".into(),
        transition: TheoryRuleReferenceV1::Rewrite("StoredForward".into()),
        effect: "StoredPure".into(),
        effect_class: SemanticEffectClassV1::Pure,
        required_rights: LanguageRights::from_rights([LanguageRight::Reduce]),
        grade: "Expr".into(),
        execution: SemanticActionExecutionV1::OneStep,
    });
    core
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn generated_copied_scope_adoption(
        mut widths in prop::collection::vec(0u32..5, 1..5),
        depth_seed in any::<u8>(), slot_seed in any::<u8>(), width in 1u32..5,
        native in any::<bool>(),
    ) {
        let depth = usize::from(depth_seed) % widths.len();
        widths[depth] = width;
        let slot = u32::from(slot_seed) % width;
        let (core, names) = tower_core(widths.len());
        let installed = install_binding_core(&core);
        let mut work = 0;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut cancel);
        let adapter = InstalledFltAdapter::new(&installed, &mut budget).unwrap();
        let fingerprint = owner(&installed);
        let context = ReflectedPositionalContext::new(&fingerprint, &mut budget).unwrap();
        let (par, ground) = reflected_tower(&context, &widths, depth as u32, slot, &mut budget);
        prop_assert!(!ground);
        let round_trip = copied(&par);
        prop_assert_eq!(&round_trip, &par);
        let expected_sort = sort_id(&installed, names.last().unwrap());
        let input = adapter.to_kernel_at_sort(&round_trip, expected_sort, limits(), &mut budget).unwrap();
        let expected = reference_tower(&installed, &names, &widths, depth as u32, slot);
        prop_assert_eq!(input.exact_key(), expected.exact_key());
        let [root] = input.egraph().nodes(input.root()) else { panic!("exact root") };
        prop_assert_eq!(StoredFieldHead::decode(&root.op, root.children.len()), Some(StoredFieldHead::Scope { sort: expected_sort, multiple: true, arity: *widths.last().unwrap() }));
        let zero = context.assemble("Zero", Vec::new(), &mut budget).unwrap();
        let empty = field(&context, ReflectedStoredField::Scope { multiple: true, arity: 0 }, vec![zero], &mut budget).0;
        adapter.to_kernel_at_sort(&copied(&empty), sort_id(&installed, &names[0]), limits(), &mut budget).unwrap();
        let label = encode_dynamic_native_label(DynamicNativeRef::Boolean(native), &mut budget).unwrap();
        let body = context.assemble(&label, Vec::new(), &mut budget).unwrap();
        let native_scope = field(&context, ReflectedStoredField::Scope { multiple: false, arity: 1 }, vec![body], &mut budget).0;
        let input = adapter.to_kernel_at_sort(&copied(&native_scope), sort_id(&installed, "StoredNative"), limits(), &mut budget).unwrap();
        let [scope] = input.egraph().nodes(input.root()) else { panic!("native scope") };
        let [literal] = input.egraph().nodes(scope.children[0]) else { panic!("native body") };
        prop_assert_eq!(&literal.op, &theory_operator_to_machine(&TheoryImageOperatorV1::Literal { sort: sort_id(&installed, "StoredBool"), value: TheoryLiteralV1::Boolean(native) }));
    }

    #[test]
    fn generated_copied_scope_argument_mapping(
        reverse in any::<bool>(), extra in prop::collection::vec(any::<bool>(), 0..4), rotation in any::<usize>(),
    ) {
        let mut order = if reverse { vec![1, 0] } else { vec![0, 1] };
        order.extend(extra.into_iter().map(usize::from));
        let mut indices = (0..order.len()).collect::<Vec<_>>();
        let count = indices.len();
        indices.rotate_left(rotation % count);
        indices.push(indices[0]);
        let ordinals = indices.iter().map(|&index| order[index]).collect::<Vec<_>>();
        let core = mapping_core(&order, indices.iter().map(|&index| FieldSource::Input(index as u16)).collect());
        let installed = install_binding_core(&core);
        let mut work = 0;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut cancel);
        let adapter = InstalledFltAdapter::new(&installed, &mut budget).unwrap();
        let row = adapter.bindings.constructors.iter().find(|row| row.label == "Pair").unwrap();
        let plan = adapter.bindings.argument_plans[row.signature.id.0 as usize].as_ref().unwrap().whole.as_ref().unwrap();
        prop_assert_eq!(&plan.ordinals, &ordinals);
        prop_assert_ne!(row.signature.domain[0], row.signature.domain[1]);
        let fingerprint = owner(&installed);
        let context = ReflectedPositionalContext::new(&fingerprint, &mut budget).unwrap();
        let first = field(&context, ReflectedStoredField::Bound { depth: 0, slot: 0 }, Vec::new(), &mut budget);
        let first = field(&context, ReflectedStoredField::Scope { multiple: false, arity: 1 }, vec![first], &mut budget);
        let second = context.assemble("Zero", Vec::new(), &mut budget).unwrap();
        let second = field(&context, ReflectedStoredField::Scope { multiple: false, arity: 1 }, vec![second], &mut budget);
        let arguments = [first, second];
        let expected = arguments.iter().zip(&row.signature.domain).map(|((par, _), sort)| adapter.to_kernel_at_sort(&copied(par), *sort, limits(), &mut budget).unwrap()).collect::<Vec<_>>();
        let physical = ordinals.iter().map(|&ordinal| arguments[ordinal].clone()).collect();
        let par = context.assemble("Pair", physical, &mut budget).unwrap().0;
        let input = adapter.to_kernel_at_sort(&copied(&par), row.signature.codomain, limits(), &mut budget).unwrap();
        let [root] = input.egraph().nodes(input.root()) else { panic!("pair root") };
        prop_assert_eq!(root.children.len(), 2);
        for (ordinal, expected) in expected.iter().enumerate() {
            let (decision, _) = input.root_subroot().child(ordinal).unwrap().admit(limits(), || false);
            let SemanticInputDecision::Proven(actual) = decision else { panic!("mapped field") };
            prop_assert_eq!(actual.exact_key(), expected.exact_key());
        }
        let mut inconsistent = ordinals.iter().map(|&ordinal| arguments[ordinal].clone()).collect::<Vec<_>>();
        let last = inconsistent.len() - 1;
        inconsistent[last] = arguments[1 - ordinals[last]].clone();
        let wrong = context.assemble("Pair", inconsistent, &mut budget).unwrap().0;
        prop_assert!(matches!(adapter.to_kernel_at_sort(&copied(&wrong), row.signature.codomain, limits(), &mut budget), Err(InstalledFltError::UnsupportedOrMalformed("inconsistent repeated argument"))), "repeated source argument must remain exact");
    }

    #[test]
    fn generated_copied_scope_forwarding(levels in 1usize..5, outer in any::<bool>()) {
        let installed = install_binding_core(&forwarding_core());
        let mut work = 0;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut cancel);
        let adapter = InstalledFltAdapter::new(&installed, &mut budget).unwrap();
        let image = installed.semantic_image().unwrap();
        let c = adapter.bindings.constructors.iter().find(|row| row.label == "C").unwrap();
        let d = adapter.bindings.constructors.iter().find(|row| row.label == "D").unwrap();
        let function = c.signature.domain[0];
        let fingerprint = owner(&installed);
        let context = ReflectedPositionalContext::new(&fingerprint, &mut budget).unwrap();
        let mut value = field(&context, ReflectedStoredField::Bound { depth: if outer { levels as u32 - 1 } else { 0 }, slot: 0 }, Vec::new(), &mut budget);
        for index in 0..levels {
            value = field(&context, ReflectedStoredField::Scope { multiple: false, arity: 1 }, vec![value], &mut budget);
            if index + 1 != levels { value = context.assemble("C", vec![value], &mut budget).unwrap(); }
        }
        let field_input = adapter.to_kernel_at_sort(&copied(&value.0), function, limits(), &mut budget).unwrap();
        let key = field_input.exact_key().clone();
        let source = context.assemble("C", vec![value], &mut budget).unwrap().0;
        let input = adapter.to_kernel_at_sort(&copied(&source), c.signature.codomain, limits(), &mut budget).unwrap();
        let matcher = SemanticTransitionMatcher::restore(image).unwrap();
        let rights = LanguageRights::from_rights([LanguageRight::Reduce]);
        let decision = matcher.execute_action(SemanticActionExecutionRequest {
            image, action: TheoryActionId(0), granted_rights: &rights, input,
            limits: SemanticTransitionLimits { work: WORK, normalization_steps: 1_000, outputs: 8, frontier: 64, proofs: 16, proof_nodes: 1_000, term_nodes: 10_000, term_bytes: BYTES, output_nodes: 10_000, output_bytes: BYTES },
        }, || false);
        let SemanticTransitionDecision::Proven(proven) = decision else { return Err(TestCaseError::fail("copied C(f) must execute its installed forwarding rule")); };
        let (graph, transitions) = proven.into_parts();
        prop_assert_eq!(transitions.len(), 1);
        let transition = &transitions[0];
        let [node] = graph.nodes(transition.output) else { panic!("forwarded root") };
        prop_assert_eq!(&node.op, &theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(d.signature.id)));
        prop_assert_eq!(node.children.len(), 1);
        let SemanticInputDecision::Proven(output) = SemanticTransitionInput::admit(graph, transition.output, limits(), || false) else { panic!("forwarded structural result") };
        let (decision, _) = output.root_subroot().child(0).unwrap().admit(limits(), || false);
        let SemanticInputDecision::Proven(field) = decision else { panic!("complete forwarded scope") };
        prop_assert_eq!(field.exact_key(), &key);
    }

    #[test]
    fn generated_copied_scope_refusal(width in 1u32..5, seed in any::<usize>()) {
        let (core, names) = tower_core(1);
        let installed = install_binding_core(&core);
        let mut setup_work = 0;
        let mut setup_cancel = || false;
        let mut setup = ReflectedCodecBudget::new(&mut setup_work, WORK, BYTES, &mut setup_cancel);
        let adapter = InstalledFltAdapter::new(&installed, &mut setup).unwrap();
        let fingerprint = owner(&installed);
        let context = ReflectedPositionalContext::new(&fingerprint, &mut setup).unwrap();
        let root_sort = sort_id(&installed, &names[0]);
        let value = reflected_tower(&context, &[width], 0, width - 1, &mut setup).0;
        let source = copied(&value);
        let before = source.encode_to_vec();
        let mut work = 7;
        let mut calls = 0;
        let mut counter = || { calls += 1; false };
        let mut measure = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut counter);
        let expected = adapter.to_kernel_at_sort(&source, root_sort, limits(), &mut measure).unwrap();
        let exact_work = measure.work_used();
        let exact_bytes = BYTES - measure.finish();
        prop_assert!(calls > 0 && exact_bytes > 0);
        let (typed, typed_work) = validate_ground_term_accounted(
            installed.semantic_image().unwrap(), expected.egraph(), expected.root(),
            root_sort, limits(), 0, || false,
        );
        prop_assert!(typed.is_ok());
        let inner_work = expected.admission_work().checked_add(typed_work).unwrap();
        prop_assert!(typed_work > 0);
        for (work_limit, succeeds) in [(inner_work, true), (inner_work - 1, false)] {
            let mut work = 7;
            let mut cancel = || false;
            let mut budget = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut cancel);
            let result = adapter.to_kernel_at_sort(
                &source, root_sort, SemanticInputLimits { work: work_limit, ..limits() }, &mut budget,
            );
            prop_assert_eq!(result.is_ok(), succeeds);
        }
        let mut work = 7;
        let mut cancel = || false;
        let mut exact = ReflectedCodecBudget::new(&mut work, exact_work, exact_bytes, &mut cancel);
        let input = adapter.to_kernel_at_sort(&source, root_sort, limits(), &mut exact).unwrap();
        prop_assert_eq!(input.exact_key(), expected.exact_key());
        prop_assert_eq!(exact.work_used(), exact_work);
        prop_assert_eq!(exact.finish(), 0);
        for (work_limit, bytes) in [(exact_work - 1, exact_bytes), (exact_work, exact_bytes - 1)] {
            let mut work = 7;
            let mut budget = ReflectedCodecBudget::new(&mut work, work_limit, bytes, &mut cancel);
            prop_assert!(adapter.to_kernel_at_sort(&source, root_sort, limits(), &mut budget).is_err());
            prop_assert!(budget.work_used() >= 7 && budget.work_used() <= work_limit);
        }
        for stop in [1, seed % calls + 1, calls] {
            let mut count = 0;
            let mut cancelled = || { count += 1; count == stop };
            let mut work = 7;
            let mut budget = ReflectedCodecBudget::new(&mut work, exact_work, exact_bytes, &mut cancelled);
            let result = adapter.to_kernel_at_sort(&source, root_sort, limits(), &mut budget);
            budget.finish();
            prop_assert!(matches!(&result,
                Err(InstalledFltError::Resource(DynamicReflectionError::Cancelled))
                | Err(InstalledFltError::Binding(InstalledFltBindingError::Resource(DynamicReflectionError::Cancelled)))
                | Err(InstalledFltError::Kernel(SemanticMatchUndetermined::Cancelled))
            ), "cancellation must refuse: error={:?}, stop={}, count={}, calls={}", result.err(), stop, count, calls);
            prop_assert_eq!(count, stop);
        }
        prop_assert_eq!(source.encode_to_vec(), before);
        let foreign = ReflectedPositionalContext::new("foreign-owner", &mut setup).unwrap();
        let wrong_owner = reflected_tower(&foreign, &[width], 0, 0, &mut setup).0;
        let wrong_depth = reflected_tower(&context, &[width], 1, 0, &mut setup).0;
        let wrong_slot = reflected_tower(&context, &[width], 0, width, &mut setup).0;
        let naked = field(&context, ReflectedStoredField::Bound { depth: 0, slot: 0 }, Vec::new(), &mut setup).0;
        let body = context.assemble("Zero", Vec::new(), &mut setup).unwrap();
        let wrong_mode = field(&context, ReflectedStoredField::Scope { multiple: false, arity: 1 }, vec![body.clone()], &mut setup).0;
        let noncanonical = context.assemble("^scope/1/1/01", vec![body.clone()], &mut setup).unwrap().0;
        let ground = field(&context, ReflectedStoredField::Scope { multiple: true, arity: width }, vec![body], &mut setup).0;
        let mut marker = source.clone();
        let Some(EListBody(ground_fields)) = ground.exprs[0].expr_instance.as_ref() else { panic!("ground scope envelope") };
        let Some(EListBody(marker_fields)) = marker.exprs[0].expr_instance.as_mut() else { panic!("scope envelope") };
        marker_fields.ps[1] = ground_fields.ps[1].clone();
        let Some(EListBody(source_fields)) = source.exprs[0].expr_instance.as_ref() else { panic!("source scope envelope") };
        let mut ordinary_marker = context.assemble("Zero", Vec::new(), &mut setup).unwrap().0;
        let Some(EListBody(ordinary_fields)) = ordinary_marker.exprs[0].expr_instance.as_mut() else { panic!("ordinary envelope") };
        ordinary_fields.ps[1] = source_fields.ps[1].clone();
        prop_assert!(adapter.to_kernel_at_sort(&copied(&ordinary_marker), sort_id(&installed, "Expr"), limits(), &mut setup).is_err());
        let native_label = encode_dynamic_native_label(DynamicNativeRef::Boolean(seed % 2 == 0), &mut setup).unwrap();
        let mut native_marker = context.assemble(&native_label, Vec::new(), &mut setup).unwrap().0;
        let Some(EListBody(native_fields)) = native_marker.exprs[0].expr_instance.as_mut() else { panic!("native envelope") };
        native_fields.ps.push(source_fields.ps[1].clone());
        prop_assert!(adapter.to_kernel_at_sort(&copied(&native_marker), sort_id(&installed, "StoredBool"), limits(), &mut setup).is_err());
        let mut wrong_width = source.clone();
        let Some(EListBody(fields)) = wrong_width.exprs[0].expr_instance.as_mut() else { panic!("scope envelope") };
        fields.ps.pop();
        for bad in [wrong_owner, wrong_depth, wrong_slot, wrong_mode, noncanonical, marker, wrong_width] {
            prop_assert!(adapter.to_kernel_at_sort(&copied(&bad), root_sort, limits(), &mut setup).is_err());
        }
        prop_assert!(adapter.to_kernel_at_sort(&copied(&naked), sort_id(&installed, "Expr"), limits(), &mut setup).is_err());
        prop_assert!(adapter.to_kernel_at_sort(&source, sort_id(&installed, "StoredNative"), limits(), &mut setup).is_err());
        let valid = context.assemble("Zero", Vec::new(), &mut setup).unwrap();
        let bad = field(&context, ReflectedStoredField::Bound { depth: 3, slot: 0 }, Vec::new(), &mut setup);
        let late = context.assemble("Pair", vec![valid, bad], &mut setup).unwrap().0;
        prop_assert!(adapter.to_kernel_at_sort(&copied(&late), sort_id(&installed, "Expr"), limits(), &mut setup).is_err());
    }
}
