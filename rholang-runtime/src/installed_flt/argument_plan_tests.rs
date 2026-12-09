use super::argument_plan::{ComponentRole, InstalledArgumentPlan, SourceField};
use super::*;
use crate::language_install::tests::{install_binding_core, pair_value};
use mettail_elab::canonical::RhoValue;
use mettail_grammar_core::*;
use mettail_prattail::wpda_owned::backend::installed_descriptors;
use mettail_prattail::wpda_rule_analysis::authored_action::{
    try_observe_authored_actions_admitted, AuthoredActionObservationError,
};
use mettail_rholang_codegen::{reflect_ground_term_par, GroundTerm};
use proptest::prelude::*;
use std::convert::Infallible;

const WORK: u64 = 20_000_000;
const BYTES: usize = 20_000_000;

pub(super) fn base() -> LanguageCoreV1 {
    let mut value =
        pair_value("ArgumentPlan", RhoValue::List(vec![RhoValue::String("Construct".into())]));
    let RhoValue::Map(fields) = &mut value else {
        unreachable!()
    };
    fields.insert("mettail".into(), RhoValue::String("language/3".into()));
    mettail_elab::canonical::value_to_language_core(&value).unwrap()
}

pub(super) fn complete_source_layouts(core: &mut LanguageCoreV1) {
    let grammar = core.grammar.clone();
    core.theory.stored_layouts.clear();
    mettail_elab::canonical::prepare_source_stored_layouts(core)
        .expect("edited source fixture produces its complete layout table");
    assert_eq!(core.grammar, grammar);
}

fn assert_pair_layout_refusal(core: &LanguageCoreV1, expected: &str) {
    let index = core.theory.stored_layouts.iter().position(|row| {
        matches!(&row.origin, StoredLayoutOrigin::Authored { constructor, .. } if constructor == "Pair")
    }).unwrap();
    let errors = core
        .validate()
        .expect_err("changed stored source must refuse");
    let [LanguageCoreValidationError::Theory(TheoryValidationError::InvalidStoredLayout {
        source,
        reason,
    })] = errors.as_slice()
    else {
        panic!("expected exact stored-layout refusal: {errors:?}")
    };
    assert_eq!(*source, index);
    assert_eq!(reason, expected);
}

pub(super) fn pair_index(core: &LanguageCoreV1) -> usize {
    core.grammar
        .productions
        .iter()
        .position(|row| row.label == "Pair")
        .unwrap()
}

fn rule(core: &LanguageCoreV1, production: usize) -> AuthoredRule {
    let id = core.grammar.productions[production].authored.unwrap();
    match core.grammar.authored.as_ref().unwrap().get(id.0).unwrap() {
        AuthoredNode::Rule(rule) => rule.clone(),
        _ => unreachable!(),
    }
}

fn replace_rule(
    core: &mut LanguageCoreV1,
    production: usize,
    rule: AuthoredRule,
) -> AuthoredRuleId {
    let id = AuthoredRuleId(
        core.grammar
            .authored
            .as_mut()
            .unwrap()
            .try_push(AuthoredNode::Rule(rule))
            .unwrap(),
    );
    core.grammar.productions[production].authored = Some(id);
    id
}

fn pair_parameters(core: &LanguageCoreV1) -> Vec<AuthoredParamId> {
    let rule = rule(core, pair_index(core));
    match core
        .grammar
        .authored
        .as_ref()
        .unwrap()
        .get(rule.term_context.unwrap().0)
        .unwrap()
    {
        AuthoredNode::Params(params) => params.clone(),
        _ => unreachable!(),
    }
}

pub(super) fn set_occurrences(
    core: &mut LanguageCoreV1,
    production: usize,
    order: &[usize],
    fields: Vec<FieldSource>,
) {
    let mut source = rule(core, production);
    let store = core.grammar.authored.as_mut().unwrap();
    let parameters = match store.get(source.term_context.unwrap().0).unwrap() {
        AuthoredNode::Params(params) => params.clone(),
        _ => unreachable!(),
    };
    let mut syntax = vec![AuthoredSyntax::Literal("(".into())];
    let old_syntax = core.grammar.productions[production].syntax.clone();
    let mut lowered = vec![old_syntax.first().unwrap().clone()];
    for (position, &ordinal) in order.iter().enumerate() {
        let name = match store.get(parameters[ordinal].0).unwrap() {
            AuthoredNode::Param(AuthoredParam::Simple { name, .. }) => *name,
            _ => unreachable!(),
        };
        syntax.push(AuthoredSyntax::Param(name));
        lowered.push(SyntaxItem::Category {
            category: CategoryId(0),
            slot: format!("input{position}"),
        });
        if position + 1 < order.len() {
            syntax.push(AuthoredSyntax::Literal(",".into()));
            lowered.push(old_syntax[2].clone());
        }
    }
    syntax.push(AuthoredSyntax::Literal(")".into()));
    lowered.push(old_syntax.last().unwrap().clone());
    source.syntax_pattern =
        Some(AuthoredSyntaxId(store.try_push(AuthoredNode::Syntax(syntax)).unwrap()));
    replace_rule(core, production, source);
    core.grammar.productions[production].syntax = lowered;
    let reduction = core.grammar.productions[production].reduction as usize;
    core.grammar.reductions[reduction].input_arity = order.len() as u16;
    core.grammar.reductions[reduction].fields = fields;
}

fn pair_plan<'a>(
    bindings: &'a InstalledFltBindings<'_>,
) -> (&'a InstalledArgumentPlan, &'a TheoryConstructorImageV1) {
    let binding = bindings
        .constructors
        .iter()
        .find(|row| row.label == "Pair")
        .unwrap();
    (
        bindings.argument_plans[binding.signature.id.0 as usize]
            .as_ref()
            .unwrap(),
        binding.signature,
    )
}

fn input_limits() -> SemanticInputLimits {
    SemanticInputLimits { work: WORK, nodes: 10_000, bytes: BYTES }
}

fn physical_term(ordinals: &[usize]) -> GroundTerm {
    GroundTerm::new(
        "Pair",
        ordinals
            .iter()
            .map(|ordinal| GroundTerm::nullary(if *ordinal == 0 { "Zero" } else { "One" }))
            .collect(),
    )
}

fn reflected(installed: &InstalledLanguage, term: &GroundTerm) -> Par {
    reflect_ground_term_par(
        term,
        &crate::language_install::grammar_fingerprint_label(
            installed.commitment().language_fingerprint,
        ),
    )
}

fn optional_pair(core: &mut LanguageCoreV1, depth: usize) {
    let index = pair_index(core);
    let mut source = rule(core, index);
    let trigger = core.grammar.productions[index]
        .syntax
        .first()
        .unwrap()
        .clone();
    for _ in 0..depth {
        let store = core.grammar.authored.as_mut().unwrap();
        let parameter = AuthoredParamId(
            store
                .try_push(AuthoredNode::Param(AuthoredParam::Optional {
                    params: source.term_context.unwrap(),
                }))
                .unwrap(),
        );
        source.term_context = Some(AuthoredParamsId(
            store
                .try_push(AuthoredNode::Params(vec![parameter]))
                .unwrap(),
        ));
        let operation = AuthoredOperationId(
            store
                .try_push(AuthoredNode::Operation(AuthoredOperation::Opt {
                    inner: source.syntax_pattern.unwrap(),
                }))
                .unwrap(),
        );
        source.syntax_pattern = Some(AuthoredSyntaxId(
            store
                .try_push(AuthoredNode::Syntax(vec![
                    AuthoredSyntax::Literal("(".into()),
                    AuthoredSyntax::Op(operation),
                ]))
                .unwrap(),
        ));
        let inner = std::mem::take(&mut core.grammar.productions[index].syntax);
        core.grammar.productions[index].syntax = vec![trigger.clone(), SyntaxItem::Optional(inner)];
    }
    replace_rule(core, index, source);
    if depth != 0 {
        let reduction = core.grammar.productions[index].reduction as usize;
        core.grammar.reductions[reduction].fields = vec![FieldSource::Input(0)];
    }
}

fn duplicate_pair(core: &mut LanguageCoreV1, reverse: bool) -> usize {
    let index = pair_index(core);
    let mut production = core.grammar.productions[index].clone();
    let reduction = core.grammar.reductions[production.reduction as usize].clone();
    production.reduction = core.grammar.reductions.len() as u32;
    core.grammar.reductions.push(reduction);
    production.id = ProductionId(core.grammar.productions.len() as u32);
    let added = production.id.0 as usize;
    core.grammar.productions.push(production);
    core.grammar
        .wpda_original_occurrences
        .as_mut()
        .unwrap()
        .push(ProductionId(added as u32));
    let order = if reverse { [1, 0] } else { [0, 1] };
    let fields = if reverse {
        vec![FieldSource::Input(1), FieldSource::Input(0)]
    } else {
        vec![FieldSource::Input(0), FieldSource::Input(1)]
    };
    set_occurrences(core, added, &order, fields);
    added
}

fn captured_pair(core: &mut LanguageCoreV1, suffix: u8) -> String {
    let pair = pair_index(core);
    let mut source = rule(core, pair);
    let kind = format!("Word{suffix}");
    let mut token = core.grammar.tokens[0].clone();
    token.id = TokenId(core.grammar.tokens.len() as u32);
    token.name = kind.clone();
    token.pattern = TokenPattern::Literal(format!("capture{suffix}"));
    token.category = None;
    token.evaluation = None;
    token.decoder = TokenDecoder::Text;
    core.grammar.modes[token.mode.0 as usize]
        .token_ids
        .push(token.id);
    let token_id = token.id;
    core.grammar.tokens.push(token);
    core.grammar
        .wpda_token_observations
        .as_mut()
        .unwrap()
        .push(Some(WpdaTokenObservation::Custom(kind.clone())));
    let mut store = core.grammar.authored.take().unwrap();
    let equality_class = store.len() as u32;
    let name = AuthoredNameId(
        store
            .try_push(AuthoredNode::Name(AuthoredName { spelling: kind.clone(), equality_class }))
            .unwrap(),
    );
    let mut declarations = store.declarations().unwrap().clone();
    declarations
        .global_tokens
        .push(declarations.tokens.len() as u32);
    declarations.tokens.push(AuthoredTokenDeclaration {
        name,
        category: None,
        from_literals: false,
        has_evaluation: false,
        push: None,
    });
    let mut syntax = match store.get(source.syntax_pattern.unwrap().0).unwrap() {
        AuthoredNode::Syntax(syntax) => syntax.clone(),
        _ => unreachable!(),
    };
    syntax.insert(syntax.len() - 1, AuthoredSyntax::TokenKind { name, bind: None });
    source.syntax_pattern =
        Some(AuthoredSyntaxId(store.try_push(AuthoredNode::Syntax(syntax)).unwrap()));
    let nodes = (0..store.len())
        .map(|index| store.get(index as u32).unwrap().clone())
        .collect();
    core.grammar.authored = Some(
        AuthoredRuleStore::from_nodes(nodes)
            .unwrap()
            .with_declarations(declarations)
            .unwrap(),
    );
    core.grammar
        .authored_bindings
        .as_mut()
        .unwrap()
        .tokens
        .push(AuthoredTokenBinding { direct: token_id, typed_literal: None });
    replace_rule(core, pair, source);
    let syntax = &mut core.grammar.productions[pair].syntax;
    syntax.insert(
        syntax.len() - 1,
        SyntaxItem::CaptureToken {
            token: token_id,
            slot: format!("__tok_{kind}"),
        },
    );
    let reduction = core.grammar.productions[pair].reduction as usize;
    core.grammar.reductions[reduction].input_arity = 3;
    kind
}

fn refined_type(
    store: &mut AuthoredRuleStore,
    mut ty: AuthoredTypeId,
    variable: AuthoredNameId,
    depth: usize,
) -> AuthoredTypeId {
    for index in 0..depth {
        ty = AuthoredTypeId(
            store
                .try_push(AuthoredNode::Type(AuthoredType::Refined {
                    variable,
                    base: ty,
                    predicate: format!("retained-{index}"),
                }))
                .unwrap(),
        );
    }
    ty
}

pub(super) fn function_pair(
    core: &mut LanguageCoreV1,
    ordinal: usize,
    depth: usize,
    nested_domain: bool,
    nested_codomain: bool,
) -> (AuthoredParamId, AuthoredTypeId, usize) {
    let pair = pair_index(core);
    let mut source = rule(core, pair);
    let store = core.grammar.authored.as_mut().unwrap();
    let mut parameters = match store.get(source.term_context.unwrap().0).unwrap() {
        AuthoredNode::Params(parameters) => parameters.clone(),
        _ => unreachable!(),
    };
    let (name, base) = match store.get(parameters[ordinal].0).unwrap() {
        AuthoredNode::Param(AuthoredParam::Simple { name, ty }) => (*name, *ty),
        _ => unreachable!(),
    };
    let nested = AuthoredTypeId(
        store
            .try_push(AuthoredNode::Type(AuthoredType::Arrow { domain: base, codomain: base }))
            .unwrap(),
    );
    let domain = refined_type(store, if nested_domain { nested } else { base }, name, depth + 1);
    let codomain =
        refined_type(store, if nested_codomain { nested } else { base }, name, depth + 1);
    let arrow = AuthoredTypeId(
        store
            .try_push(AuthoredNode::Type(AuthoredType::Arrow { domain, codomain }))
            .unwrap(),
    );
    let ty = refined_type(store, arrow, name, depth + 1);
    let parameter = AuthoredParamId(
        store
            .try_push(AuthoredNode::Param(AuthoredParam::Simple { name, ty }))
            .unwrap(),
    );
    parameters[ordinal] = parameter;
    source.term_context =
        Some(AuthoredParamsId(store.try_push(AuthoredNode::Params(parameters)).unwrap()));
    replace_rule(core, pair, source);
    core.theory.sorts.push(TheorySortV1 {
        name: "ArgumentOther".into(),
        kind: TheorySortKindV1::Opaque { abi: "argument-other/1".into() },
    });
    core.theory.sorts.push(TheorySortV1 {
        name: "ArgumentNested".into(),
        kind: TheorySortKindV1::Function {
            domain: "Expr".into(),
            codomain: "Expr".into(),
            multiple: false,
        },
    });
    let function_sort = core.theory.sorts.len();
    core.theory.sorts.push(TheorySortV1 {
        name: "ArgumentFunction".into(),
        kind: TheorySortKindV1::Function {
            domain: if nested_domain {
                "ArgumentNested"
            } else {
                "Expr"
            }
            .into(),
            codomain: if nested_codomain {
                "ArgumentNested"
            } else {
                "Expr"
            }
            .into(),
            multiple: false,
        },
    });
    core.theory
        .constructors
        .iter_mut()
        .find(|row| row.name == "Pair")
        .unwrap()
        .domain[ordinal] = "ArgumentFunction".into();
    (parameter, ty, function_sort)
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    #[test]
    fn generated_source_argument_coordinates(
        reverse in any::<bool>(),
        extra in prop::collection::vec(any::<bool>(), 0..4),
        rotation in any::<usize>(),
        capture_suffix in any::<u8>(),
    ) {
        let mut core = base();
        let parameters = pair_parameters(&core);
        let mut order = if reverse { vec![1, 0] } else { vec![0, 1] };
        order.extend(extra.into_iter().map(usize::from));
        let mut indices: Vec<usize> = (0..order.len()).collect();
        let count = indices.len();
        indices.rotate_left(rotation % count);
        indices.push(indices[0]);
        let fields: Vec<_> = indices.iter().map(|&input| FieldSource::Input(input as u16)).collect();
        let pair = pair_index(&core);
        set_occurrences(&mut core, pair, &order, fields.clone());
        assert_pair_layout_refusal(&core, "stored layout does not identify its original production");
        complete_source_layouts(&mut core);
        let installed = install_binding_core(&core);
        let mut work = 0;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut cancel);
        let adapter = InstalledFltAdapter::new(&installed, &mut budget).unwrap();
        let (plan, signature) = pair_plan(&adapter.bindings);
        prop_assert_eq!(plan.alternatives.len(), 1);
        let alternative = &plan.alternatives[0];
        prop_assert_eq!(alternative.production, pair);
        prop_assert_eq!(alternative.roster, Some(pair));
        prop_assert_eq!(alternative.rule, installed.core().productions[pair].authored);
        prop_assert_eq!(&alternative.fields, &fields);
        prop_assert_eq!(alternative.raw_inputs.len(), order.len());
        for (input, &ordinal) in order.iter().enumerate() {
            prop_assert_eq!(alternative.raw_inputs[input], (input, 0));
            let [component] = alternative.inputs[input].as_slice() else { panic!("whole source input") };
            prop_assert_eq!(&component.path, &[input]);
            prop_assert_eq!(component.slot, input);
            prop_assert_eq!(component.argument, Some((ordinal, signature.domain[ordinal])));
            prop_assert_eq!(component.role, ComponentRole::Whole);
            prop_assert!(!component.optional);
            prop_assert!(matches!(&component.source, SourceField::Parameter { parameter, .. } if *parameter == parameters[ordinal]), "source parameter identity must match");
        }
        let ordinals: Vec<_> = indices.iter().map(|&input| order[input]).collect();
        prop_assert_eq!(&plan.whole.as_ref().unwrap().ordinals, &ordinals);
        let par = reflected(&installed, &physical_term(&ordinals));
        let input = adapter.to_kernel(&par, CategoryId(0), input_limits(), &mut budget).unwrap();
        let rendered = adapter.render_admitted_sexpr(&input, signature.codomain, BYTES, &mut budget).unwrap();
        prop_assert_eq!(rendered, "(Pair (Zero) (One))");
        let outputs = adapter.reflect_roots(input.egraph(), std::iter::once((input.root(), signature.codomain)),
            1, signature.codomain, &mut budget).unwrap();
        prop_assert_eq!(outputs, vec![par]);
        let mut inconsistent = ordinals.clone();
        let last = inconsistent.len() - 1;
        inconsistent[last] = 1 - inconsistent[last];
        let wrong = reflected(&installed, &physical_term(&inconsistent));
        prop_assert!(matches!(adapter.to_kernel(&wrong, CategoryId(0), input_limits(), &mut budget),
            Err(InstalledFltError::UnsupportedOrMalformed("inconsistent repeated argument"))));
        let mut capture_core = base();
        let kind = captured_pair(&mut capture_core, capture_suffix);
        let pair = pair_index(&capture_core);
        let reduction = capture_core.grammar.productions[pair].reduction as usize;
        let mut fields = vec![FieldSource::Input(0), FieldSource::Input(1), FieldSource::Input(2),
            FieldSource::Text(2), FieldSource::EmptySequence, FieldSource::Unit];
        let width = fields.len();
        fields.rotate_left(rotation % width);
        capture_core.grammar.reductions[reduction].fields = fields.clone();
        complete_source_layouts(&mut capture_core);
        let captured = install_binding_core(&capture_core);
        let source = captured.core().authored.as_ref().unwrap().clone();
        let mut capture_work = 0;
        let mut capture_budget = ReflectedCodecBudget::new(&mut capture_work, WORK, BYTES, &mut cancel);
        let capture_adapter = InstalledFltAdapter::new(&captured, &mut capture_budget).unwrap();
        let (capture_plan, _) = pair_plan(&capture_adapter.bindings);
        prop_assert!(capture_plan.whole.is_none());
        prop_assert_eq!(&capture_plan.alternatives[0].fields, &fields);
        prop_assert_eq!(&capture_plan.alternatives[0].raw_inputs, &[(0, 0), (1, 0), (2, 0)]);
        let [auxiliary] = capture_plan.alternatives[0].inputs[2].as_slice() else { panic!("capture source input") };
        prop_assert_eq!(&auxiliary.path, &[2]);
        prop_assert_eq!(auxiliary.slot, 2);
        prop_assert_eq!(auxiliary.argument, None);
        prop_assert!(!auxiliary.optional);
        prop_assert_eq!(&auxiliary.source, &SourceField::TokenText { kind });
        let unsupported = reflected(&captured, &GroundTerm::nullary("Pair"));
        prop_assert!(matches!(capture_adapter.to_kernel(&unsupported, CategoryId(0), input_limits(), &mut capture_budget),
            Err(InstalledFltError::UnsupportedOrMalformed("authored field carrier"))));
        prop_assert_eq!(captured.core().authored.as_ref().unwrap(), &source);
    }

    #[test]
    fn generated_original_source_authority(changed_class in 1000u32..2000, legacy in any::<bool>()) {
        let core = base();
        let pair = pair_index(&core);
        let source = rule(&core, pair);
        let original = install_binding_core(&core);
        let mut changed = core.clone();
        let old = changed.grammar.authored.take().unwrap();
        let declarations = old.declarations().unwrap().clone();
        let mut nodes: Vec<_> = (0..old.len()).map(|index| old.get(index as u32).unwrap().clone()).collect();
        let AuthoredNode::Name(label) = &mut nodes[source.label.0 as usize] else { unreachable!() };
        label.equality_class = changed_class;
        changed.grammar.authored = Some(AuthoredRuleStore::from_nodes(nodes).unwrap().with_declarations(declarations).unwrap());
        let other = install_binding_core(&changed);
        let prepared = installed_descriptors(&original).unwrap();
        let other_prepared = installed_descriptors(&other).unwrap();
        prop_assert_eq!(original.core().productions[pair].authored, other.core().productions[pair].authored);
        let mut observed = 0;
        let result = try_observe_authored_actions_admitted(
            prepared.admission.admitted_grammar(), other_prepared.descriptors,
            |_, _| Ok::<_, Infallible>(()), |_, _| { observed += 1; Ok(()) },
        );
        prop_assert!(matches!(result, Err(AuthoredActionObservationError::Source(_))));
        prop_assert_eq!(observed, 0);
        let mut candidate = core.clone();
        if legacy {
            let mut source = rule(&candidate, pair);
            source.term_context = None;
            source.syntax_pattern = None;
            source.items = vec![
                AuthoredLegacyItem::Terminal("(".into()),
                AuthoredLegacyItem::NonTerminal { ident: source.category, kind: AuthoredNonTerminalKind::Category },
                AuthoredLegacyItem::Terminal(",".into()),
                AuthoredLegacyItem::NonTerminal { ident: source.category, kind: AuthoredNonTerminalKind::Category },
                AuthoredLegacyItem::Terminal(")".into()),
            ];
            replace_rule(&mut candidate, pair, source);
        }
        complete_source_layouts(&mut candidate);
        let installed = install_binding_core(&candidate);
        let mut work = 0;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut cancel);
        let bindings = InstalledFltBindings::new(&installed, &mut budget).unwrap();
        let signature = bindings.constructors.iter().find(|row| row.label == "Pair").unwrap().signature;
        let plan = bindings.argument_plans.get(signature.id.0 as usize).and_then(Option::as_ref);
        prop_assert_eq!(plan.is_none(), legacy);
        if let Some(plan) = plan {
            prop_assert_eq!(plan.alternatives[0].rule, installed.core().productions[pair].authored);
        }
        if legacy {
            let row = candidate.theory.stored_layouts.iter().position(|row| {
                matches!(&row.origin, StoredLayoutOrigin::Authored { constructor, .. } if constructor == "Pair")
            }).unwrap();
            for mutation in 0..4 {
                let mut malformed = candidate.clone();
                let stored = &mut malformed.theory.stored_layouts[row];
                let expected = match mutation {
                    0 => {
                        stored.fields.pop();
                        "stored selected source layout"
                    },
                    1 => {
                        let mut extra = stored.fields.last().unwrap().clone();
                        extra.slot = stored.fields.len() as u32;
                        stored.fields.push(extra);
                        "stored selected source layout"
                    },
                    2 => {
                        stored.engine = None;
                        "legacy stored engine coordinate"
                    },
                    _ => {
                        stored.engine = Some((u16::MAX, u16::MAX));
                        "legacy stored engine coordinate"
                    },
                };
                prop_assert!(malformed.validate().is_ok(), "local Core checks retain their existing boundary");
                let rejected = install_binding_core(&malformed);
                let mut rejected_work = 0;
                let mut rejected_budget = ReflectedCodecBudget::new(&mut rejected_work, WORK, BYTES, &mut cancel);
                prop_assert!(matches!(InstalledFltBindings::new(&rejected, &mut rejected_budget),
                    Err(InstalledFltBindingError::InconsistentBinding(reason)) if reason == expected),
                    "complete source checks reject malformed legacy rows");
            }
        }
    }

    #[test]
    fn generated_function_and_optional_metadata(
        depth in 0usize..4,
        ordinal in 0usize..2,
        nested_domain in any::<bool>(),
        nested_codomain in any::<bool>(),
    ) {
        let mut core = base();
        let parameters = pair_parameters(&core);
        optional_pair(&mut core, depth);
        complete_source_layouts(&mut core);
        let installed = install_binding_core(&core);
        let mut work = 0;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut cancel);
        let bindings = InstalledFltBindings::new(&installed, &mut budget).unwrap();
        let (plan, signature) = pair_plan(&bindings);
        prop_assert_eq!(plan.whole.is_some(), depth == 0);
        let components: Vec<_> = plan.alternatives[0].inputs.iter().flatten().collect();
        prop_assert_eq!(components.len(), 2);
        for (ordinal, component) in components.iter().enumerate() {
            let mut path = vec![0; depth];
            path.push(ordinal);
            prop_assert_eq!(&component.path, &path);
            prop_assert_eq!(component.slot, ordinal);
            prop_assert_eq!(component.optional, depth != 0);
            prop_assert_eq!(component.role, if depth == 0 { ComponentRole::Whole } else { ComponentRole::Nested });
            prop_assert_eq!(component.argument, Some((ordinal, signature.domain[ordinal])));
            prop_assert!(matches!(&component.source, SourceField::Parameter { parameter, .. } if *parameter == parameters[ordinal]), "source parameter identity must match");
        }
        let mut function_core = base();
        let physical = function_core.grammar.productions[pair_index(&function_core)].syntax.clone();
        let (parameter, ty, function_sort) = function_pair(&mut function_core, ordinal, depth, nested_domain, nested_codomain);
        complete_source_layouts(&mut function_core);
        let function_installed = install_binding_core(&function_core);
        let source = function_installed.core().authored.as_ref().unwrap().clone();
        let mut function_work = 0;
        let mut function_budget = ReflectedCodecBudget::new(&mut function_work, WORK, BYTES, &mut cancel);
        let function_bindings = InstalledFltBindings::new(&function_installed, &mut function_budget).unwrap();
        let (function_plan, signature) = pair_plan(&function_bindings);
        prop_assert_eq!(&function_installed.core().productions[pair_index(&function_core)].syntax, &physical);
        prop_assert_eq!(signature.domain[ordinal], TheorySortId(function_sort as u32));
        let [component] = function_plan.alternatives[0].inputs[ordinal].as_slice() else { panic!("Function source input") };
        prop_assert_eq!(component.argument, Some((ordinal, signature.domain[ordinal])));
        prop_assert_eq!(&component.path, &[ordinal]);
        prop_assert_eq!(component.slot, ordinal);
        prop_assert_eq!(component.role, ComponentRole::Whole);
        prop_assert_eq!(&component.source, &SourceField::Parameter { parameter, ty: Some(ty) });
        prop_assert_eq!(function_plan.whole.as_ref().unwrap().sorts[ordinal], signature.domain[ordinal]);
        for mutation in 0..3 {
            let mut changed = function_core.clone();
            let TheorySortKindV1::Function { domain, codomain, multiple } = &mut changed.theory.sorts[function_sort].kind else { unreachable!() };
            let expected = match mutation {
                0 => { *domain = "ArgumentOther".into(); if nested_domain { "argument Function sort" } else { "argument nominal sort name" } },
                1 => { *codomain = "ArgumentOther".into(); if nested_codomain { "argument Function sort" } else { "argument nominal sort name" } },
                _ => { *multiple = true; "argument Function multiple flag" },
            };
            if mutation == 1 {
                assert_pair_layout_refusal(&changed, "stored field shape or nominal sort is invalid");
                continue;
            }
            let changed_installed = install_binding_core(&changed);
            prop_assert_eq!(changed_installed.core(), function_installed.core());
            let mut changed_work = 0;
            let mut changed_budget = ReflectedCodecBudget::new(&mut changed_work, WORK, BYTES, &mut cancel);
            match InstalledFltBindings::new(&changed_installed, &mut changed_budget) {
                Err(InstalledFltBindingError::InconsistentBinding(actual)) => prop_assert_eq!(actual, expected),
                _ => return Err(TestCaseError::fail("installed Function source mismatch must refuse")),
            }
        }
        prop_assert_eq!(function_installed.core().authored.as_ref().unwrap(), &source);
    }

    #[test]
    fn generated_alternative_agreement(reversed in prop::collection::vec(any::<bool>(), 1..5), width_conflict in any::<bool>()) {
        let mut core = base();
        let mut productions = vec![pair_index(&core)];
        for reverse in reversed { productions.push(duplicate_pair(&mut core, reverse)); }
        complete_source_layouts(&mut core);
        let installed = install_binding_core(&core);
        let mut work = 0;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut cancel);
        let bindings = InstalledFltBindings::new(&installed, &mut budget).unwrap();
        let (plan, _) = pair_plan(&bindings);
        prop_assert_eq!(plan.alternatives.len(), productions.len());
        prop_assert_eq!(plan.alternatives.iter().map(|row| row.production).collect::<Vec<_>>(), productions.clone());
        for alternative in &plan.alternatives {
            prop_assert_eq!(alternative.roster, Some(alternative.production));
            prop_assert_eq!(alternative.rule, installed.core().productions[alternative.production].authored);
        }
        prop_assert_ne!(plan.alternatives[0].rule, plan.alternatives.last().unwrap().rule);
        let last = *productions.last().unwrap();
        let mut mixed = core.clone();
        mixed.grammar.productions[last].authored = None;
        mixed.grammar.wpda_original_occurrences.as_mut().unwrap().retain(|id| id.0 as usize != last);
        complete_source_layouts(&mut mixed);
        let mixed_installed = install_binding_core(&mixed);
        let mut mixed_work = 0;
        let mut mixed_budget = ReflectedCodecBudget::new(&mut mixed_work, WORK, BYTES, &mut cancel);
        let mixed_bindings = InstalledFltBindings::new(&mixed_installed, &mut mixed_budget).unwrap();
        let (mixed_plan, _) = pair_plan(&mixed_bindings);
        prop_assert_eq!(mixed_plan.alternatives.len(), productions.len());
        prop_assert_eq!(mixed_plan.alternatives.iter().map(|row| row.production).collect::<Vec<_>>(), productions.clone());
        let positional = mixed_plan.alternatives.last().unwrap();
        prop_assert_eq!(positional.rule, None);
        prop_assert_eq!(positional.roster, None);
        prop_assert!(positional.inputs.is_empty());
        prop_assert_eq!(&mixed_plan.whole.as_ref().unwrap().ordinals, &[0, 1]);
        for &production in &productions[..productions.len() - 1] {
            let reduction = mixed.grammar.productions[production].reduction as usize;
            mixed.grammar.reductions[reduction].fields.swap(0, 1);
        }
        let mixed_conflicting = install_binding_core(&mixed);
        let mut mixed_work = 0;
        let mut mixed_budget = ReflectedCodecBudget::new(&mut mixed_work, WORK, BYTES, &mut cancel);
        prop_assert!(matches!(InstalledFltBindings::new(&mixed_conflicting, &mut mixed_budget),
            Err(InstalledFltBindingError::InconsistentBinding("conflicting positional argument mapping"))));
        let reduction = core.grammar.productions[last].reduction as usize;
        if width_conflict { core.grammar.reductions[reduction].fields.pop(); }
        else { core.grammar.reductions[reduction].fields.swap(0, 1); }
        let conflicting = install_binding_core(&core);
        let mut work = 0;
        let mut budget = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut cancel);
        prop_assert!(matches!(InstalledFltBindings::new(&conflicting, &mut budget),
            Err(InstalledFltBindingError::InconsistentBinding("conflicting source argument alternatives"))));
    }

    #[test]
    fn generated_argument_plan_first_refusal(repeats in 1usize..4, seed in any::<usize>()) {
        let mut core = base();
        for index in 0..repeats { duplicate_pair(&mut core, index % 2 == 0); }
        complete_source_layouts(&mut core);
        let installed = install_binding_core(&core);
        // Added on 2026-12-09 (F1R3Lang M1 gate G1, cluster A). The installed language retains its
        // argument plans, so the sweep after this block covers the binding index only. This block
        // keeps the first-refusal checks of the plan construction, through a direct call.
        {
            let image = installed.semantic_image().expect("installed semantic image");
            let constructors: Vec<_> = image.constructors.iter()
                .zip(&installed.language_core().theory.constructors)
                .map(|(signature, source)| InstalledFltConstructor { signature, label: &source.name })
                .collect();
            let mut work = 7;
            let mut calls = 0;
            let mut counter = || { calls += 1; false };
            let mut measured = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut counter);
            let plans = super::argument_plan::build_plans(&installed, &constructors, &mut measured)
                .expect("complete plan construction");
            prop_assert!(plans.iter().any(Option::is_some));
            let plan_bytes = BYTES - measured.finish();
            let plan_work = work;
            prop_assert!(calls > 0 && plan_bytes > 0 && plan_work > 7);
            let mut cancel = || false;
            let mut work = 7;
            let mut exact = ReflectedCodecBudget::new(&mut work, plan_work, plan_bytes, &mut cancel);
            super::argument_plan::build_plans(&installed, &constructors, &mut exact)
                .expect("plan construction at its exact allowance");
            prop_assert_eq!(exact.remaining_bytes(), 0);
            prop_assert_eq!(exact.work_used(), plan_work);
            for (work_limit, bytes, expected) in [
                (plan_work - 1, plan_bytes, DynamicReflectionError::WorkLimit),
                (plan_work, plan_bytes - 1, DynamicReflectionError::PayloadByteLimit),
            ] {
                let mut work = 7;
                let mut budget = ReflectedCodecBudget::new(&mut work, work_limit, bytes, &mut cancel);
                match super::argument_plan::build_plans(&installed, &constructors, &mut budget) {
                    Err(InstalledFltBindingError::Resource(actual)) => prop_assert_eq!(actual, expected),
                    _ => return Err(TestCaseError::fail("partial plan must not publish")),
                }
                prop_assert!(budget.work_used() >= 7 && budget.work_used() <= work_limit);
            }
            for stop in [1, seed % calls + 1, calls] {
                let mut count = 0;
                let mut cancelled = || { count += 1; count == stop };
                let mut work = 7;
                let mut budget = ReflectedCodecBudget::new(&mut work, plan_work, plan_bytes, &mut cancelled);
                prop_assert!(matches!(super::argument_plan::build_plans(&installed, &constructors, &mut budget),
                    Err(InstalledFltBindingError::Resource(DynamicReflectionError::Cancelled))));
                prop_assert!(budget.work_used() >= 7 && budget.work_used() <= plan_work);
                budget.finish();
                prop_assert_eq!(count, stop);
            }
        }
        let mut work = 7;
        let mut calls = 0;
        let mut counter = || { calls += 1; false };
        let mut measured = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut counter);
        InstalledFltBindings::new(&installed, &mut measured).unwrap();
        let spent_bytes = BYTES - measured.finish();
        let exact_work = work;
        let mut cancel = || false;
        let mut work = 7;
        let mut exact = ReflectedCodecBudget::new(&mut work, exact_work, spent_bytes, &mut cancel);
        InstalledFltBindings::new(&installed, &mut exact).unwrap();
        prop_assert_eq!(exact.remaining_bytes(), 0);
        prop_assert_eq!(exact.work_used(), exact_work);
        for (work_limit, bytes, expected) in [
            (exact_work - 1, spent_bytes, DynamicReflectionError::WorkLimit),
            (exact_work, spent_bytes - 1, DynamicReflectionError::PayloadByteLimit),
        ] {
            let mut work = 7;
            let mut budget = ReflectedCodecBudget::new(&mut work, work_limit, bytes, &mut cancel);
            match InstalledFltBindings::new(&installed, &mut budget) {
                Err(InstalledFltBindingError::Resource(actual)) => prop_assert_eq!(actual, expected),
                _ => return Err(TestCaseError::fail("partial plan must not publish")),
            }
            prop_assert!(budget.work_used() >= 7 && budget.work_used() <= work_limit);
        }
        for stop in [1, seed % calls + 1, calls] {
            let mut count = 0;
            let mut cancelled = || { count += 1; count == stop };
            let mut work = 7;
            let mut budget = ReflectedCodecBudget::new(&mut work, exact_work, spent_bytes, &mut cancelled);
            prop_assert!(matches!(InstalledFltBindings::new(&installed, &mut budget),
                Err(InstalledFltBindingError::Resource(DynamicReflectionError::Cancelled))));
            prop_assert!(budget.work_used() >= 7 && budget.work_used() <= exact_work);
            budget.finish();
            prop_assert_eq!(count, stop);
        }
        let mut work = 0;
        let mut budget = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut cancel);
        let bindings = InstalledFltBindings::new(&installed, &mut budget).unwrap();
        let (plan, _) = pair_plan(&bindings);
        let alternative = &plan.alternatives[0];
        let paths = alternative.raw_inputs.iter().map(|&(group, index)| alternative.inputs[group][index].path.clone()).collect::<Vec<_>>();
        let original = super::argument_plan::connect_raw_inputs(&alternative.inputs, paths.iter().map(Vec::as_slice), paths.len(), &mut budget).unwrap();
        prop_assert_eq!(original, alternative.raw_inputs.clone());
        let mut changed = paths.clone();
        changed.last_mut().unwrap().push(seed);
        prop_assert!(matches!(super::argument_plan::connect_raw_inputs(&alternative.inputs, changed.iter().map(Vec::as_slice), paths.len(), &mut budget), Err(InstalledFltBindingError::InconsistentBinding("missing raw source path"))));
        *changed.last_mut().unwrap() = vec![usize::MAX];
        prop_assert!(matches!(super::argument_plan::connect_raw_inputs(&alternative.inputs, changed.iter().map(Vec::as_slice), paths.len(), &mut budget), Err(InstalledFltBindingError::InconsistentBinding("raw action coordinate"))));
        prop_assert!(matches!(super::argument_plan::connect_raw_inputs(&alternative.inputs, paths.iter().take(paths.len() - 1).map(Vec::as_slice), paths.len(), &mut budget), Err(InstalledFltBindingError::InconsistentBinding("raw source input width"))));
    }
}

#[test]
fn unsupported_carriers_preserve_source() {
    for fields in [
        None,
        Some(vec![FieldSource::Text(0), FieldSource::EmptySequence, FieldSource::Unit]),
    ] {
        let mut core = base();
        if let Some(fields) = &fields {
            let pair = pair_index(&core);
            let reduction = core.grammar.productions[pair].reduction as usize;
            core.grammar.reductions[reduction].fields = fields.clone();
        } else {
            optional_pair(&mut core, 1);
        }
        complete_source_layouts(&mut core);
        let installed = install_binding_core(&core);
        let source = installed.core().authored.as_ref().unwrap().clone();
        let fingerprint = installed.core().fingerprint().unwrap();
        let mut work = 0;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut cancel);
        let adapter = InstalledFltAdapter::new(&installed, &mut budget).unwrap();
        let (plan, _) = pair_plan(&adapter.bindings);
        assert!(plan.whole.is_none());
        if let Some(fields) = fields {
            assert_eq!(plan.alternatives[0].fields, fields);
        }
        let zero = reflected(&installed, &GroundTerm::nullary("Zero"));
        adapter
            .to_kernel(&zero, CategoryId(0), input_limits(), &mut budget)
            .unwrap();
        let pair = reflected(&installed, &GroundTerm::nullary("Pair"));
        assert!(matches!(
            adapter.to_kernel(&pair, CategoryId(0), input_limits(), &mut budget),
            Err(InstalledFltError::UnsupportedOrMalformed("authored field carrier"))
        ));
        assert_eq!(installed.core().authored.as_ref().unwrap(), &source);
        assert_eq!(installed.core().fingerprint().unwrap(), fingerprint);
    }
}

fn selected_scope_pair(core: &mut LanguageCoreV1, multiple: bool) -> AuthoredParamId {
    let pair = pair_index(core);
    let mut source = rule(core, pair);
    let store = core.grammar.authored.as_mut().unwrap();
    let AuthoredNode::Params(mut parameters) =
        store.get(source.term_context.unwrap().0).unwrap().clone()
    else {
        panic!()
    };
    let AuthoredNode::Param(AuthoredParam::Simple { name: body, ty: base }) =
        store.get(parameters[0].0).unwrap().clone()
    else {
        panic!()
    };
    let binder = AuthoredNameId(
        store
            .try_push(AuthoredNode::Name(AuthoredName {
                spelling: "selected_binder".into(),
                equality_class: store.len() as u32,
            }))
            .unwrap(),
    );
    let arrow = AuthoredTypeId(
        store
            .try_push(AuthoredNode::Type(AuthoredType::Arrow { domain: base, codomain: base }))
            .unwrap(),
    );
    let parameter = AuthoredParamId(
        store
            .try_push(AuthoredNode::Param(if multiple {
                AuthoredParam::MultiAbstraction { binder, body, ty: arrow }
            } else {
                AuthoredParam::Abstraction { binder, body, ty: arrow }
            }))
            .unwrap(),
    );
    parameters[0] = parameter;
    source.term_context =
        Some(AuthoredParamsId(store.try_push(AuthoredNode::Params(parameters)).unwrap()));
    let AuthoredNode::Syntax(mut syntax) =
        store.get(source.syntax_pattern.unwrap().0).unwrap().clone()
    else {
        panic!()
    };
    let binder_syntax = if multiple {
        let separator = AuthoredOperationId(
            store
                .try_push(AuthoredNode::Operation(AuthoredOperation::Sep {
                    collection: binder,
                    separator: ",".into(),
                    source: None,
                }))
                .unwrap(),
        );
        AuthoredSyntax::Op(separator)
    } else {
        AuthoredSyntax::Param(binder)
    };
    syntax.insert(1, binder_syntax);
    syntax.insert(2, AuthoredSyntax::Literal(if multiple { ")" } else { "," }.into()));
    source.syntax_pattern =
        Some(AuthoredSyntaxId(store.try_push(AuthoredNode::Syntax(syntax)).unwrap()));
    replace_rule(core, pair, source);
    let close = if multiple {
        core.grammar.productions[pair]
            .syntax
            .last()
            .unwrap()
            .clone()
    } else {
        core.grammar.productions[pair].syntax[2].clone()
    };
    let binder_syntax = SyntaxItem::Binder {
        slot: "selected_binder".into(),
        category: CategoryId(0),
        multiple,
    };
    let binder_syntax = if multiple {
        SyntaxItem::Separated {
            source: Box::new(binder_syntax),
            separator: ",".into(),
        }
    } else {
        binder_syntax
    };
    core.grammar.productions[pair]
        .syntax
        .insert(1, binder_syntax);
    core.grammar.productions[pair].syntax.insert(2, close);
    let reduction = core.grammar.productions[pair].reduction as usize;
    core.grammar.reductions[reduction].input_arity = 3;
    core.grammar.reductions[reduction].fields =
        vec![FieldSource::Input(0), FieldSource::Input(1), FieldSource::Input(2)];
    core.theory.sorts.push(TheorySortV1 {
        name: "SelectedFunction".into(),
        kind: TheorySortKindV1::Function {
            domain: "Expr".into(),
            codomain: "Expr".into(),
            multiple,
        },
    });
    core.theory
        .constructors
        .iter_mut()
        .find(|row| row.name == "Pair")
        .unwrap()
        .domain[0] = "SelectedFunction".into();
    parameter
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn generated_selected_layout_annotations_preserve_physical_roster(
        depth in 0usize..3, multiple in any::<bool>(), capture in any::<bool>(),
        extra in prop::collection::vec(any::<bool>(), 0..4), reverse in any::<bool>(),
        suffix in any::<u8>(),
    ) {
        use super::argument_plan::SelectedArgumentComponents;
        use mettail_prattail::wpda_rule_analysis::binder_action_fields::FieldShapeTag;
        let mut core = base();
        let pair = pair_index(&core);
        let parameters = pair_parameters(&core);
        let mut order = vec![0, 1];
        order.extend(extra.into_iter().map(usize::from));
        if reverse { order.reverse(); }
        set_occurrences(&mut core, pair, &order, vec![FieldSource::Input(1), FieldSource::Input(0), FieldSource::Unit]);
        let kind = capture.then(|| captured_pair(&mut core, suffix));
        let reduction = core.grammar.productions[pair].reduction as usize;
        core.grammar.reductions[reduction].input_arity = (order.len() + usize::from(capture)) as u16;
        let raw_fields = core.grammar.reductions[reduction].fields.clone();
        optional_pair(&mut core, depth);
        core.grammar.reductions[reduction].fields = raw_fields.clone();
        complete_source_layouts(&mut core);
        let installed = install_binding_core(&core);
        let mut work = 0;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut cancel);
        let bindings = InstalledFltBindings::new(&installed, &mut budget).unwrap();
        let (plan, signature) = pair_plan(&bindings);
        let [alternative] = bindings.selected_layouts(signature.id).unwrap() else { panic!("one original alternative") };
        prop_assert!(std::ptr::eq(alternative, &plan.alternatives[0]));
        prop_assert_eq!(alternative.production, pair);
        prop_assert_eq!(alternative.rule, installed.core().productions[pair].authored);
        prop_assert!(alternative.engine.is_some());
        prop_assert_eq!(alternative.selected.len(), order.len() + usize::from(capture));
        prop_assert_eq!(alternative.raw_inputs.len(), order.len() + usize::from(capture));
        prop_assert_eq!(&alternative.fields, &raw_fields);
        for (slot, field) in alternative.selected.iter().enumerate() {
            prop_assert_eq!(field.slot, slot);
            prop_assert_eq!(field.shape.optional, depth != 0);
            let SelectedArgumentComponents::Value((input, component)) = field.components else { panic!("value field") };
            let actual = &alternative.inputs[input][component];
            prop_assert_eq!(alternative.raw_inputs[slot], (input, component));
            let mut path = vec![0; depth];
            path.push(slot);
            prop_assert_eq!(&actual.path, &path);
            prop_assert_eq!(actual.slot, slot);
            if let Some(&ordinal) = order.get(slot) {
                prop_assert_eq!(actual.argument, Some((ordinal, signature.domain[ordinal])));
                prop_assert_eq!(&field.shape.tag, &FieldShapeTag::Term("Expr".into()));
                prop_assert!(matches!(&actual.source, SourceField::Parameter { parameter, .. } if *parameter == parameters[ordinal]), "original parameter identity");
            } else {
                prop_assert_eq!(actual.argument, None);
                prop_assert_eq!(&field.shape.tag, &FieldShapeTag::TokenText);
                prop_assert_eq!(&actual.source, &SourceField::TokenText { kind: kind.clone().unwrap() });
            }
        }
        let mut scoped = base();
        let parameter = selected_scope_pair(&mut scoped, multiple);
        let scoped_parameters = pair_parameters(&scoped);
        let capture_kind = if capture {
            let kind = captured_pair(&mut scoped, suffix);
            let pair = pair_index(&scoped);
            let reduction = scoped.grammar.productions[pair].reduction as usize;
            scoped.grammar.reductions[reduction].input_arity = 4;
            Some(kind)
        } else { None };
        let scoped_pair = pair_index(&scoped);
        let scoped_reduction = scoped.grammar.productions[scoped_pair].reduction as usize;
        let scoped_raw_fields = scoped.grammar.reductions[scoped_reduction].fields.clone();
        optional_pair(&mut scoped, depth);
        scoped.grammar.reductions[scoped_reduction].fields = scoped_raw_fields.clone();
        complete_source_layouts(&mut scoped);
        let installed = install_binding_core(&scoped);
        let mut work = 0;
        let mut budget = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut cancel);
        let bindings = InstalledFltBindings::new(&installed, &mut budget).unwrap();
        let (plan, signature) = pair_plan(&bindings);
        let alternative = &plan.alternatives[0];
        prop_assert!(plan.whole.is_none());
        prop_assert_eq!(alternative.selected.len(), 2 + usize::from(capture));
        prop_assert_eq!(alternative.raw_inputs.len(), 3 + usize::from(capture));
        prop_assert_eq!(&alternative.fields, &scoped_raw_fields);
        let expected_roster = match (depth == 0, capture) {
            (true, false) => vec![FieldShapeTag::Term("Expr".into()), FieldShapeTag::Scope],
            (true, true) => vec![FieldShapeTag::Term("Expr".into()), FieldShapeTag::TokenText, FieldShapeTag::Scope],
            (false, false) => vec![FieldShapeTag::Scope, FieldShapeTag::Term("Expr".into())],
            (false, true) => vec![FieldShapeTag::Scope, FieldShapeTag::Term("Expr".into()), FieldShapeTag::TokenText],
        };
        let actual_roster = alternative.selected.iter().map(|field| field.shape.tag.clone()).collect::<Vec<_>>();
        prop_assert_eq!(&actual_roster, &expected_roster);
        let scope_index = expected_roster.iter().position(|tag| *tag == FieldShapeTag::Scope).unwrap();
        for (slot, (field, expected)) in alternative.selected.iter().zip(&expected_roster).enumerate() {
            prop_assert_eq!(field.slot, slot);
            prop_assert_eq!(field.shape.optional, depth != 0);
            let action_index = match expected {
                FieldShapeTag::Scope => continue,
                FieldShapeTag::Term(_) => 2,
                FieldShapeTag::TokenText => 3,
                _ => unreachable!(),
            };
            let SelectedArgumentComponents::Value((input, index)) = field.components else { panic!("selected value") };
            let component = &alternative.inputs[input][index];
            prop_assert_eq!(alternative.raw_inputs[action_index], (input, index));
            let mut path = vec![0; depth]; path.push(action_index);
            prop_assert_eq!(&component.path, &path);
            prop_assert_eq!(component.slot, slot);
            prop_assert_eq!(component.optional, depth != 0);
            prop_assert_eq!(component.role, if depth == 0 { ComponentRole::Whole } else { ComponentRole::Nested });
            if action_index == 2 {
                prop_assert_eq!(component.argument, Some((1, signature.domain[1])));
                prop_assert!(matches!(&component.source, SourceField::Parameter { parameter, .. } if *parameter == scoped_parameters[1]), "right field uses its original parameter");
            } else {
                prop_assert_eq!(component.argument, None);
                prop_assert_eq!(&component.source, &SourceField::TokenText { kind: capture_kind.clone().unwrap() });
            }
        }
        let scope = &alternative.selected[scope_index];
        prop_assert_eq!(scope.slot, scope_index);
        prop_assert_eq!(&scope.shape.tag, &FieldShapeTag::Scope);
        prop_assert_eq!(scope.shape.optional, depth != 0);
        let SelectedArgumentComponents::Scope { binder, body, multiple: actual_multiple } = scope.components else { panic!("selected Scope") };
        prop_assert_eq!(actual_multiple, multiple);
        for (coordinate, role, action_index) in [(binder, ComponentRole::Binder, 0), (body, ComponentRole::Body, 1)] {
            let component = &alternative.inputs[coordinate.0][coordinate.1];
            prop_assert_eq!(alternative.raw_inputs[action_index], coordinate);
            let mut path = vec![0; depth]; path.push(action_index);
            prop_assert_eq!(&component.path, &path);
            prop_assert_eq!(component.slot, scope.slot);
            prop_assert_eq!(component.role, role);
            prop_assert_eq!(component.argument, Some((0, signature.domain[0])));
            prop_assert!(matches!(&component.source, SourceField::Parameter { parameter: actual, .. } if *actual == parameter), "Scope uses its original parameter");
        }
        let mut changed = scoped.clone();
        let function = changed.theory.sorts.iter_mut().find(|sort| sort.name == "SelectedFunction").unwrap();
        let TheorySortKindV1::Function { multiple: flag, .. } = &mut function.kind else { panic!() };
        *flag = !multiple;
        assert_pair_layout_refusal(&changed, "stored field shape or nominal sort is invalid");
    }

    #[test]
    fn generated_selected_layout_alternatives_refuse_late_disagreement(
        reversed in prop::collection::vec(any::<bool>(), 1..5), width_conflict in any::<bool>(),
    ) {
        use super::argument_plan::SelectedArgumentComponents;
        let mut core = base();
        let mut productions = vec![(pair_index(&core), false)];
        for reverse in reversed { productions.push((duplicate_pair(&mut core, reverse), reverse)); }
        complete_source_layouts(&mut core);
        let installed = install_binding_core(&core);
        let mut work = 0;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut cancel);
        let bindings = InstalledFltBindings::new(&installed, &mut budget).unwrap();
        let (plan, signature) = pair_plan(&bindings);
        let alternatives = bindings.selected_layouts(signature.id).unwrap();
        prop_assert_eq!(alternatives.len(), productions.len());
        prop_assert_eq!(&plan.whole.as_ref().unwrap().ordinals, &[0, 1]);
        for (alternative, &(production, reverse)) in alternatives.iter().zip(&productions) {
            prop_assert_eq!(alternative.production, production);
            prop_assert_eq!(alternative.roster, Some(production));
            prop_assert_eq!(alternative.rule, installed.core().productions[production].authored);
            prop_assert!(alternative.engine.is_some());
            prop_assert_eq!(alternative.selected.len(), 2);
            for (position, field) in alternative.selected.iter().enumerate() {
                let SelectedArgumentComponents::Value((input, index)) = field.components else { panic!() };
                let component = &alternative.inputs[input][index];
                let ordinal = if reverse { 1 - position } else { position };
                prop_assert_eq!(field.slot, position);
                prop_assert_eq!(component.argument, Some((ordinal, signature.domain[ordinal])));
                prop_assert_eq!(&component.path, &[position]);
            }
        }
        let last = productions.last().unwrap().0;
        let reduction = core.grammar.productions[last].reduction as usize;
        if width_conflict { core.grammar.reductions[reduction].fields.pop(); }
        else { core.grammar.reductions[reduction].fields.swap(0, 1); }
        let changed = install_binding_core(&core);
        let mut work = 0;
        let mut budget = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut cancel);
        prop_assert!(matches!(InstalledFltBindings::new(&changed, &mut budget), Err(InstalledFltBindingError::InconsistentBinding("conflicting source argument alternatives"))));
    }
}
