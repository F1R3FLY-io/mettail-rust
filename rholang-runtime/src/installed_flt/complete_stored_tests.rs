use super::stored_field_tests::{copied, field, forwarding_core, limits, owner, sort_id};
use super::*;
use crate::language_install::tests::{install_binding_core, MemoryRegistry};
use crate::language_install::{InstallCandidate, LanguageInstallPolicy, LanguageInstallService};
use mettail_dovetail_runtime::{
    theory_operator_to_machine, validate_ground_term_accounted, SemanticActionExecutionRequest,
    SemanticTransitionDecision, SemanticTransitionLimits, SemanticTransitionMatcher,
    StoredFieldHead,
};
use mettail_elab::canonical::{value_to_language_core, RhoValue};
use mettail_grammar_core::*;
use mettail_rholang_codegen::ReflectedStoredField;
use mettail_runtime::{
    BehavioralPred, FltHole, FltHoleId, FltNode, FltSourceRange, FltTemplatePiece, PredArg,
    QuantifiedDomain, Quantifier,
};
use mettail_runtime::{Binder, FreeVar, Scope, Var};
use proptest::prelude::*;
use prost::Message;
use std::sync::Arc;

const WORK: u64 = 20_000_000;
const BYTES: usize = 20_000_000;

#[derive(Clone, Debug)]
pub(crate) enum Record {
    Text(String),
    Integer(i128),
    Boolean(bool),
    Stored(ReflectedStoredField, Vec<Record>),
    Constructor(&'static str, Vec<Record>),
}

fn record(tag: StoredPayloadTag, fields: impl IntoIterator<Item = Record>) -> Record {
    Record::Stored(ReflectedStoredField::Payload(tag), fields.into_iter().collect())
}

fn rows(fields: impl IntoIterator<Item = Record>) -> Record {
    record(StoredPayloadTag::Rows, fields)
}

fn optional(value: Option<Record>) -> Record {
    match value {
        Some(value) => record(StoredPayloadTag::Present, [value]),
        None => record(StoredPayloadTag::Absent, []),
    }
}

fn text(value: impl Into<String>) -> Record {
    Record::Text(value.into())
}

pub(crate) fn reflect<C: FnMut() -> bool>(
    value: &Record,
    context: &ReflectedPositionalContext<'_>,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> (Par, bool) {
    let native = match value {
        Record::Text(value) => Some(DynamicNativeRef::Text(value)),
        Record::Integer(value) => Some(DynamicNativeRef::Integer(*value)),
        Record::Boolean(value) => Some(DynamicNativeRef::Boolean(*value)),
        _ => None,
    };
    if let Some(native) = native {
        let label = encode_dynamic_native_label(native, budget).unwrap();
        return context.assemble(&label, Vec::new(), budget).unwrap();
    }
    match value {
        Record::Stored(head, children) => {
            let children = children
                .iter()
                .map(|value| reflect(value, context, budget))
                .collect();
            field(context, *head, children, budget)
        },
        Record::Constructor(label, children) => {
            let children = children
                .iter()
                .map(|value| reflect(value, context, budget))
                .collect();
            context.assemble(label, children, budget).unwrap()
        },
        _ => unreachable!(),
    }
}

fn s(value: &str) -> RhoValue {
    RhoValue::String(value.into())
}

fn l(values: impl IntoIterator<Item = RhoValue>) -> RhoValue {
    RhoValue::List(values.into_iter().collect())
}

fn tag(name: &str, values: impl IntoIterator<Item = RhoValue>) -> RhoValue {
    l(std::iter::once(s(name)).chain(values))
}

fn term(label: &str, category: &str, context: Vec<RhoValue>, syntax: Vec<RhoValue>) -> RhoValue {
    RhoValue::Map(
        [
            ("label".into(), s(label)),
            ("category".into(), s(category)),
            ("context".into(), l(context)),
            ("syntax".into(), l(syntax)),
        ]
        .into_iter()
        .collect(),
    )
}

pub(crate) fn complete_core(optional: bool, multiple: bool) -> LanguageCoreV1 {
    value_to_language_core(&complete_value(optional, multiple))
        .expect("original canonical declarations produce complete layouts")
}

pub(crate) fn complete_value(optional: bool, multiple: bool) -> RhoValue {
    let binder = |many| {
        tag(
            if many { "binders" } else { "binder" },
            [s("x"), s("body"), tag("arrow", [s("Name"), s("Expr")])],
        )
    };
    let binder_syntax = |many| {
        if many {
            tag("sep", [s("x"), s(",")])
        } else {
            s("x")
        }
    };
    let mut parameters = vec![binder(multiple), tag("param", [s("right"), s("Expr")])];
    let mut syntax = vec![
        tag("lit", [s("(")]),
        binder_syntax(multiple),
        tag("lit", [s(")")]),
        s("body"),
        tag("lit", [s(";")]),
        s("right"),
        tag("tok", [s("Word"), RhoValue::Nil]),
    ];
    if optional {
        parameters = vec![tag("optional", [l(parameters)])];
        syntax = vec![tag("opt", [l(syntax)])];
    }
    syntax.insert(0, tag("lit", [s("holder")]));
    let terms = vec![
        term("Atom", "Expr", vec![], vec![tag("lit", [s("a")])]),
        term("Other", "Expr", vec![], vec![tag("lit", [s("b")])]),
        term("NameAtom", "Name", vec![], vec![tag("lit", [s("n")])]),
        term("NameOther", "Name", vec![], vec![tag("lit", [s("m")])]),
        term(
            "Named",
            "Expr",
            vec![tag("param", [s("name"), s("Name")])],
            vec![tag("lit", [s("named")]), s("name")],
        ),
        term("Holder", "Expr", parameters, syntax),
        term(
            "Single",
            "Expr",
            vec![binder(false)],
            vec![tag("lit", [s("single")]), s("x"), s("body")],
        ),
        term(
            "Many",
            "Expr",
            vec![binder(true)],
            vec![tag("lit", [s("many")]), binder_syntax(true), tag("lit", [s(":")]), s("body")],
        ),
        term(
            "Guest",
            "Expr",
            vec![],
            vec![tag("lit", [s("guest")]), tag("flt", [s("body"), s("{|"), s("|}")])],
        ),
        term(
            "SetHolder",
            "Expr",
            vec![tag("param", [s("entries"), tag("set", [s("Name")])])],
            vec![tag("lit", [s("set")]), tag("sep", [s("entries"), s(",")])],
        ),
        term(
            "Guard",
            "Expr",
            vec![tag("guard", [s("condition")])],
            vec![tag("lit", [s("guard")]), s("condition")],
        ),
    ];
    let value = RhoValue::Map(
        [
            ("mettail".into(), s("language/3")),
            ("name".into(), s("CompleteStored")),
            ("rights".into(), l([s("Construct")])),
            ("types".into(), l([s("Expr"), s("Name")])),
            (
                "tokens".into(),
                l([RhoValue::Map(
                    [("name".into(), s("Word")), ("pattern".into(), s("[A-Z]+"))]
                        .into_iter()
                        .collect(),
                )]),
            ),
            ("terms".into(), l(terms)),
        ]
        .into_iter()
        .collect(),
    );
    value
}

struct GuestHost(RuntimeCapabilityKey);

impl RuntimeHost for GuestHost {
    fn capability_manifest(&self, key: &RuntimeCapabilityKey) -> Option<RuntimeCapabilityManifest> {
        (key == &self.0).then(|| RuntimeCapabilityManifest {
            key: key.clone(),
            code_commitment: [147; 32],
            abi: "complete-stored-test-bridge/1".into(),
            effects: [RuntimeEffect::Bridge].into_iter().collect(),
            cost: RuntimeLogicalCost {
                base: 1,
                per_input_byte: 1,
                per_value: 1,
                maximum: 100_000,
            },
        })
    }
}

fn install_complete(core: &LanguageCoreV1) -> Arc<InstalledLanguage> {
    let service = LanguageInstallService::new(
        Arc::new(MemoryRegistry::default()),
        LanguageInstallPolicy::default(),
    );
    let host = GuestHost(RuntimeCapabilityKey::foreign_bridge(
        core.grammar_fingerprint().unwrap(),
        "{|",
        "|}",
    ));
    let value = mettail_elab::core_value::language_core_to_value(core).unwrap();
    let receipt = service
        .install_with_host(InstallCandidate::Canonical(value), &host)
        .unwrap();
    service
        .table()
        .authorize(&receipt.handle, LanguageRight::Construct)
        .unwrap()
}

pub(crate) fn authored(installed: &InstalledLanguage, label: &str) -> u32 {
    let image = installed.semantic_image().unwrap();
    image
        .stored_layouts
        .iter()
        .position(|row| {
            matches!(row.origin, StoredLayoutOrigin::Authored { constructor, .. }
            if installed.language_core().theory.constructors[constructor.0 as usize].name == label)
        })
        .unwrap() as u32
}

pub(crate) fn generated(
    installed: &InstalledLanguage,
    role: StoredLayoutRole,
    home: &str,
    domain: &str,
) -> u32 {
    let grammar = &installed.language_core().grammar;
    installed.semantic_image().unwrap().stored_layouts.iter().position(|row| {
        matches!(row.origin, StoredLayoutOrigin::Generated { role: actual, home: h, domain: Some(d) }
            if actual == role && grammar.categories[h.0 as usize].name == home && grammar.categories[d.0 as usize].name == domain)
    }).unwrap() as u32
}

pub(crate) fn outer(layout: u32, children: Vec<Record>) -> Record {
    Record::Stored(ReflectedStoredField::Outer { layout }, children)
}

pub(crate) fn scope(multiple: bool, arity: u32, body: Record) -> Record {
    Record::Stored(ReflectedStoredField::Scope { multiple, arity }, vec![body])
}

pub(crate) fn bound(depth: u32, slot: u32) -> Record {
    Record::Stored(ReflectedStoredField::Bound { depth, slot }, Vec::new())
}

pub(crate) fn holder(
    installed: &InstalledLanguage,
    optional: bool,
    present: bool,
    multiple: bool,
    arity: u32,
    capture: &str,
) -> Record {
    let layout = authored(installed, "Holder");
    let row = &installed.semantic_image().unwrap().stored_layouts[layout as usize];
    assert_eq!(row.fields.len(), 3);
    let (scope_slot, term_slot, text_slot) = if optional { (0, 1, 2) } else { (2, 0, 1) };
    assert!(
        matches!(row.fields[scope_slot].shape.kind, SourceSemanticFieldKind::Scope { multiple: actual, .. } if actual == multiple)
    );
    assert!(matches!(row.fields[term_slot].shape.kind, SourceSemanticFieldKind::Term(_)));
    assert_eq!(row.fields[text_slot].shape.kind, SourceSemanticFieldKind::Text);
    assert_eq!(
        row.fields
            .iter()
            .map(|field| field.shape.optional)
            .collect::<Vec<_>>(),
        vec![optional; 3]
    );
    let mut values = vec![
        scope(
            multiple,
            arity,
            if arity == 0 {
                Record::Constructor("Atom", vec![])
            } else {
                Record::Constructor("Named", vec![bound(0, arity - 1)])
            },
        ),
        Record::Constructor("Other", vec![]),
        text(capture),
    ];
    if !optional {
        values.rotate_left(1);
    }
    outer(
        layout,
        values
            .into_iter()
            .map(|value| {
                if optional {
                    Record::Stored(
                        ReflectedStoredField::Optional { present },
                        if present { vec![value] } else { vec![] },
                    )
                } else {
                    value
                }
            })
            .collect(),
    )
}

pub(crate) fn round_trip<C: FnMut() -> bool>(
    adapter: &InstalledFltAdapter<'_>,
    source: &Par,
    sort: TheorySortId,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> SemanticTransitionInput {
    let copy = copied(source);
    assert_eq!(&copy, source);
    let input = adapter
        .to_kernel_at_sort(&copy, sort, limits(), budget)
        .unwrap();
    let output = adapter
        .reflect_roots(input.egraph(), [(input.root(), sort)].into_iter(), 1, sort, budget)
        .unwrap();
    assert_eq!(output, vec![copy]);
    input
}

pub(crate) fn free_record(sort: TheorySortId, variable: &FreeVar<String>) -> Record {
    Record::Stored(
        ReflectedStoredField::Free { sort },
        vec![
            Record::Integer(variable.unique_id.to_string().parse::<u64>().unwrap() as i128),
            optional(variable.pretty_name.clone().map(text)),
        ],
    )
}

fn range(value: FltSourceRange) -> Record {
    record(
        StoredPayloadTag::Range,
        [Record::Integer(value.start as i128), Record::Integer(value.end as i128)],
    )
}

pub(crate) fn guest_record(value: &FltNode) -> Record {
    let selector = match &value.selector.0 {
        Var::Free(variable) => record(
            StoredPayloadTag::SelectorFree,
            [
                Record::Integer(variable.unique_id.to_string().parse::<u64>().unwrap() as i128),
                optional(variable.pretty_name.clone().map(text)),
            ],
        ),
        Var::Bound(variable) => record(
            StoredPayloadTag::SelectorBound,
            [
                Record::Integer(variable.scope.0 as i128),
                Record::Integer(variable.binder.0 as i128),
                optional(variable.pretty_name.clone().map(text)),
            ],
        ),
    };
    record(
        StoredPayloadTag::Guest,
        [
            selector,
            text(&value.selector_name),
            text(&value.category),
            text(&value.open_src),
            text(&value.body_src),
            rows(value.holes.iter().map(|hole| {
                record(
                    StoredPayloadTag::Hole,
                    [
                        Record::Integer(hole.id.0 as i128),
                        text(&hole.name),
                        optional(hole.category.clone().map(text)),
                        range(hole.first_occurrence),
                    ],
                )
            })),
            rows(value.pieces.iter().map(|piece| match piece {
                FltTemplatePiece::Text { text: value, range: span } => {
                    record(StoredPayloadTag::PieceText, [text(value), range(*span)])
                },
                FltTemplatePiece::Hole { id, range: span } => record(
                    StoredPayloadTag::PieceHole,
                    [Record::Integer(id.0 as i128), range(*span)],
                ),
            })),
            text(&value.close_src),
            record(
                StoredPayloadTag::Bounds,
                [
                    value.bounds.source_bytes,
                    value.bounds.body_bytes,
                    value.bounds.piece_count,
                    value.bounds.hole_declarations,
                    value.bounds.hole_occurrences,
                ]
                .map(|value| Record::Integer(value as i128)),
            ),
            Record::Integer(value.position as i128),
        ],
    )
}

pub(crate) fn guest_fixture(
    prefix: &str,
    typed: bool,
    repetitions: usize,
    position: usize,
) -> FltNode {
    let mut body = String::new();
    let mut pieces = Vec::new();
    if !prefix.is_empty() {
        body.push_str(prefix);
        pieces.push(FltTemplatePiece::Text {
            text: prefix.into(),
            range: FltSourceRange::new(0, prefix.len()),
        });
    }
    let mut first = None;
    for _ in 0..repetitions {
        let start = body.len();
        body.push_str(if typed { "${hole:Expr}" } else { "${hole}" });
        let span = FltSourceRange::new(start, body.len());
        first.get_or_insert(span);
        pieces.push(FltTemplatePiece::Hole { id: FltHoleId(0), range: span });
    }
    let holes = first
        .into_iter()
        .map(|span| FltHole {
            id: FltHoleId(0),
            name: "hole".into(),
            category: typed.then(|| "Expr".into()),
            first_occurrence: span,
        })
        .collect();
    FltNode::from_structural_parts(
        "selector".into(),
        "Expr".into(),
        "`".into(),
        body,
        holes,
        pieces,
        "`".into(),
        position,
    )
    .unwrap()
}

fn argument(value: &PredArg) -> Record {
    match value {
        PredArg::Var(value) => record(StoredPayloadTag::ArgVar, [text(value)]),
        PredArg::IntLit(value) => {
            record(StoredPayloadTag::ArgInt, [Record::Integer(*value as i128)])
        },
        PredArg::StringLit(value) => record(StoredPayloadTag::ArgString, [text(value)]),
    }
}

pub(crate) fn predicate(value: &BehavioralPred) -> Record {
    use BehavioralPred as P;
    match value {
        P::RelationQuery { relation_name, args, negated } => record(
            StoredPayloadTag::RelationQuery,
            [text(relation_name), rows(args.iter().map(argument)), Record::Boolean(*negated)],
        ),
        P::Quantified { quantifier, var, domain, body } => record(
            StoredPayloadTag::Quantified,
            [
                record(
                    match quantifier {
                        Quantifier::ForAll => StoredPayloadTag::ForAll,
                        Quantifier::Exists => StoredPayloadTag::Exists,
                    },
                    [],
                ),
                text(var),
                optional(domain.as_ref().map(|domain| match domain {
                    QuantifiedDomain::Named(value) => {
                        record(StoredPayloadTag::DomainNamed, [text(value)])
                    },
                    QuantifiedDomain::Bounded(value) => {
                        record(StoredPayloadTag::DomainBounded, [Record::Integer(*value as i128)])
                    },
                    QuantifiedDomain::Enumerated(values) => record(
                        StoredPayloadTag::DomainEnumerated,
                        [rows(values.iter().map(argument))],
                    ),
                })),
                predicate(body),
            ],
        ),
        P::AcMatch { bag, elements, rest } => record(
            StoredPayloadTag::AcMatch,
            [
                argument(bag),
                rows(elements.iter().map(argument)),
                optional(rest.clone().map(text)),
            ],
        ),
        P::And(left, right) => record(StoredPayloadTag::And, [predicate(left), predicate(right)]),
        P::Or(left, right) => record(StoredPayloadTag::Or, [predicate(left), predicate(right)]),
        P::Not(value) => record(StoredPayloadTag::Not, [predicate(value)]),
        P::Implies(left, right) => {
            record(StoredPayloadTag::Implies, [predicate(left), predicate(right)])
        },
        P::Top => record(StoredPayloadTag::Top, []),
    }
}

fn pred_variants(name: &str, integer: i64, repeated: usize, flag: bool) -> Vec<BehavioralPred> {
    use BehavioralPred as P;
    let args = vec![
        PredArg::Var(name.into()),
        PredArg::IntLit(integer),
        PredArg::StringLit(name.into()),
    ];
    let relation = P::RelationQuery {
        relation_name: name.into(),
        args: args.iter().cloned().cycle().take(repeated).collect(),
        negated: flag,
    };
    let mut values = vec![
        P::Top,
        relation.clone(),
        P::AcMatch {
            bag: PredArg::Var(name.into()),
            elements: args.clone(),
            rest: None,
        },
        P::AcMatch {
            bag: PredArg::StringLit(name.into()),
            elements: vec![],
            rest: Some(String::new()),
        },
        P::And(Box::new(relation.clone()), Box::new(P::Top)),
        P::Or(Box::new(P::Top), Box::new(relation.clone())),
        P::Not(Box::new(relation.clone())),
        P::Implies(Box::new(relation.clone()), Box::new(P::Not(Box::new(P::Top)))),
    ];
    for quantifier in [Quantifier::ForAll, Quantifier::Exists] {
        for domain in [
            None,
            Some(QuantifiedDomain::Named(name.into())),
            Some(QuantifiedDomain::Bounded(repeated)),
            Some(QuantifiedDomain::Enumerated(vec![])),
            Some(QuantifiedDomain::Enumerated(args.clone())),
        ] {
            values.push(P::Quantified {
                quantifier: quantifier.clone(),
                var: name.into(),
                domain,
                body: Box::new(relation.clone()),
            });
        }
    }
    values
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn generated_complete_stored_adoption_preserves_nominal_fields(
        optional_fields in any::<bool>(), present in any::<bool>(), multiple in any::<bool>(),
        width in 0u32..5, capture in "[A-Z]{0,8}", order in prop::collection::vec(any::<bool>(), 0..6),
    ) {
        let installed = install_complete(&complete_core(optional_fields, multiple));
        let mut work = 0;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut cancel);
        let adapter = InstalledFltAdapter::new(&installed, &mut budget).unwrap();
        let fingerprint = owner(&installed);
        let context = ReflectedPositionalContext::new(&fingerprint, &mut budget).unwrap();
        let recipe = holder(&installed, optional_fields, present, multiple, if multiple { width } else { 1 }, &capture);
        let (source, marker) = reflect(&recipe, &context, &mut budget);
        prop_assert_eq!(marker, optional_fields && !present || multiple && width == 0);
        let input = round_trip(&adapter, &source, sort_id(&installed, "Expr"), &mut budget);
        let [root] = input.egraph().nodes(input.root()) else { panic!("single complete root") };
        prop_assert_eq!(root.children.len(), 3);
        prop_assert_eq!(StoredFieldHead::decode(&root.op, root.children.len()), Some(StoredFieldHead::Outer { sort: sort_id(&installed, "Expr"), layout: authored(&installed, "Holder") }), "complete outer retains its exact row");
        for many in [false, true] {
            let lam = generated(&installed, if many { StoredLayoutRole::MLam } else { StoredLayoutRole::Lam }, "Expr", "Name");
            let apply = generated(&installed, if many { StoredLayoutRole::MApply } else { StoredLayoutRole::Apply }, "Expr", "Name");
            let function = outer(lam, vec![scope(many, if many { width } else { 1 }, Record::Constructor("Atom", vec![]))]);
            let function_value = reflect(&function, &context, &mut budget).0;
            let function_sort = installed.semantic_image().unwrap().stored_layouts[lam as usize].result_sort;
            round_trip(&adapter, &function_value, function_sort, &mut budget);
            let arguments = if many {
                Record::Stored(ReflectedStoredField::Collection(CollectionKind::List), order.iter().map(|repeated| {
                    Record::Constructor(if *repeated { "NameAtom" } else { "NameOther" }, vec![])
                }).collect())
            } else { Record::Constructor("NameAtom", vec![]) };
            let value = reflect(&outer(apply, vec![function, arguments]), &context, &mut budget).0;
            let input = round_trip(&adapter, &value, sort_id(&installed, "Expr"), &mut budget);
            let [root] = input.egraph().nodes(input.root()) else { panic!("inert application root") };
            prop_assert_eq!(root.children.len(), 2);
            let [arguments] = input.egraph().nodes(root.children[1]) else { panic!("argument list") };
            if many {
                prop_assert_eq!(arguments.children.len(), order.len());
                for (child, repeated) in arguments.children.iter().zip(&order) {
                    let label = if *repeated { "NameAtom" } else { "NameOther" };
                    let expected = adapter.bindings.constructors.iter().find(|row| row.label == label).unwrap();
                    let [actual] = input.egraph().nodes(*child) else { panic!("ordered argument") };
                    prop_assert_eq!(&actual.op, &theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(expected.signature.id)));
                }
            }
        }
        let installed = install_binding_core(&forwarding_core());
        let adapter = InstalledFltAdapter::new(&installed, &mut budget).unwrap();
        let fingerprint = owner(&installed);
        let context = ReflectedPositionalContext::new(&fingerprint, &mut budget).unwrap();
        let c = adapter.bindings.constructors.iter().find(|row| row.label == "C").unwrap();
        let d = adapter.bindings.constructors.iter().find(|row| row.label == "D").unwrap();
        let lam = generated(&installed, StoredLayoutRole::Lam, "Expr", "Expr");
        let complete_function = outer(lam, vec![scope(false, 1, bound(0, 0))]);
        let function = reflect(&complete_function, &context, &mut budget).0;
        let expected = adapter.to_kernel_at_sort(&function, c.signature.domain[0], limits(), &mut budget).unwrap();
        let source = reflect(&outer(authored(&installed, "C"), vec![complete_function]), &context, &mut budget).0;
        let input = adapter.to_kernel_at_sort(&copied(&source), c.signature.codomain, limits(), &mut budget).unwrap();
        let image = installed.semantic_image().unwrap();
        let rights = LanguageRights::from_rights([LanguageRight::Reduce]);
        let decision = SemanticTransitionMatcher::restore(image).unwrap().execute_action(SemanticActionExecutionRequest {
            image, action: TheoryActionId(0), granted_rights: &rights, input,
            limits: SemanticTransitionLimits { work: WORK, normalization_steps: 1_000, outputs: 8, frontier: 64, proofs: 16, proof_nodes: 1_000, term_nodes: 10_000, term_bytes: BYTES, output_nodes: 10_000, output_bytes: BYTES },
        }, || false);
        let SemanticTransitionDecision::Proven(bundle) = decision else {
            let detail = match &decision {
                SemanticTransitionDecision::Refuted { reason, .. } => format!("Refuted({reason:?})"),
                SemanticTransitionDecision::Undetermined { reason, work, .. } => format!("Undetermined({reason:?}, work={work})"),
                SemanticTransitionDecision::ProvenRelation(_) => "ProvenRelation".into(),
                SemanticTransitionDecision::ProvenSteps(_) => "ProvenSteps".into(),
                SemanticTransitionDecision::Proven(_) => unreachable!(),
            };
            return Err(TestCaseError::fail(format!("complete C(f) must forward f: {detail}")));
        };
        let (graph, transitions) = bundle.into_parts();
        prop_assert_eq!(transitions.len(), 1);
        let [output] = graph.nodes(transitions[0].output) else { panic!("forwarded D root") };
        prop_assert_eq!(&output.op, &theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(d.signature.id)));
        let SemanticInputDecision::Proven(output) = SemanticTransitionInput::admit(graph, transitions[0].output, limits(), || false) else { panic!("output admits") };
        let (decision, _) = output.root_subroot().child(0).unwrap().admit(limits(), || false);
        let SemanticInputDecision::Proven(actual) = decision else { panic!("complete forwarded field") };
        prop_assert_eq!(actual.exact_key(), expected.exact_key());
        let reflected = adapter.reflect_roots(output.egraph(), [(output.root(), d.signature.codomain)].into_iter(), 1, d.signature.codomain, &mut budget).unwrap();
        let expected = context.assemble("D", vec![(function, false)], &mut budget).unwrap().0;
        prop_assert_eq!(reflected, vec![expected]);
    }

    #[test]
    fn generated_complete_stored_adoption_refuses_late_mismatch(
        multiple in any::<bool>(), width in 0u32..5, capture in "[A-Z]{1,12}",
    ) {
        let installed = install_complete(&complete_core(true, multiple));
        let mut work = 0;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut cancel);
        let adapter = InstalledFltAdapter::new(&installed, &mut budget).unwrap();
        let fingerprint = owner(&installed);
        let context = ReflectedPositionalContext::new(&fingerprint, &mut budget).unwrap();
        let recipe = holder(&installed, true, true, multiple, if multiple { width } else { 1 }, &capture);
        let source = reflect(&recipe, &context, &mut budget).0;
        let before = source.encode_to_vec();
        round_trip(&adapter, &source, sort_id(&installed, "Expr"), &mut budget);
        let Record::Stored(_, fields) = &recipe else { unreachable!() };
        let mut bad = Vec::new();
        let layout = authored(&installed, "Holder");
        let mut wrong = fields.clone();
        wrong[2] = Record::Stored(ReflectedStoredField::Optional { present: true }, vec![Record::Integer(7)]);
        bad.push(outer(layout, wrong));
        let mut wrong = fields.clone();
        wrong[1] = Record::Stored(ReflectedStoredField::Optional { present: true }, vec![Record::Constructor("NameAtom", vec![])]);
        bad.push(outer(layout, wrong));
        let mut wrong = fields.clone();
        wrong[0] = Record::Stored(ReflectedStoredField::Optional { present: true }, vec![scope(multiple, if multiple { width } else { 1 }, Record::Constructor("Named", vec![bound(0, if multiple { width } else { 1 })]))]);
        bad.push(outer(layout, wrong));
        let mut wrong = fields.clone();
        wrong[2] = Record::Stored(ReflectedStoredField::Optional { present: false }, vec![text(&capture)]);
        bad.push(outer(layout, wrong));
        bad.push(outer(layout, fields[..2].to_vec()));
        let mut extra = fields.clone(); extra.push(text(&capture));
        bad.push(outer(layout, extra));
        bad.push(outer(u32::MAX, fields.clone()));
        for recipe in bad {
            let bad = reflect(&recipe, &context, &mut budget).0;
            prop_assert!(adapter.to_kernel_at_sort(&copied(&bad), sort_id(&installed, "Expr"), limits(), &mut budget).is_err());
        }
        let foreign = ReflectedPositionalContext::new("foreign-owner", &mut budget).unwrap();
        let bad = reflect(&recipe, &foreign, &mut budget).0;
        prop_assert!(adapter.to_kernel_at_sort(&bad, sort_id(&installed, "Expr"), limits(), &mut budget).is_err());
        prop_assert!(adapter.to_kernel_at_sort(&source, sort_id(&installed, "Name"), limits(), &mut budget).is_err());
        let layout = authored(&installed, "SetHolder");
        let row = &installed.semantic_image().unwrap().stored_layouts[layout as usize];
        prop_assert_eq!(row.fields.len(), 1);
        let collection_sort = row.fields[0].nominal_sort.unwrap();
        let name_sort = sort_id(&installed, "Name");
        let mut entries = Vec::new();
        for label in ["NameAtom", "NameOther"] {
            let value = reflect(&Record::Constructor(label, vec![]), &context, &mut budget).0;
            let input = adapter.to_kernel_at_sort(&value, name_sort, limits(), &mut budget).unwrap();
            let constructor = adapter.bindings.constructors.iter().find(|row| row.label == label).unwrap().signature.id;
            entries.push((label, constructor, input.exact_key().clone()));
        }
        entries.sort_by(|left, right| left.2.as_bytes().cmp(right.2.as_bytes()));
        prop_assert_ne!(entries[0].2.as_bytes(), entries[1].2.as_bytes());
        for (indices, passes) in [(vec![0usize, 1], true), (vec![1usize, 0], false), (vec![0usize, 0], false)] {
            let recipe = outer(layout, vec![Record::Stored(ReflectedStoredField::Collection(CollectionKind::Set), indices.iter().map(|&index| Record::Constructor(entries[index].0, vec![])).collect())]);
            let par = reflect(&recipe, &context, &mut budget).0;
            let input = adapter.to_kernel_at_sort(&copied(&par), row.result_sort, limits(), &mut budget);
            prop_assert_eq!(input.is_ok(), passes, "input checks original Set canonicality");
            let mut graph = EGraph::new();
            let children = indices.iter().map(|&index| graph.add(ENode::leaf(theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(entries[index].1))))).collect();
            let collection = graph.add(ENode::new(theory_operator_to_machine(&TheoryImageOperatorV1::Collection { sort: collection_sort, element: name_sort, kind: CollectionKind::Set }), children));
            let root = graph.add(ENode::new(StoredFieldHead::Outer { sort: row.result_sort, layout }.encode().unwrap(), vec![collection]));
            let output = adapter.reflect_roots(&graph, [(root, row.result_sort)].into_iter(), 1, row.result_sort, &mut budget);
            prop_assert_eq!(output.is_ok(), passes, "direct structural readback checks the same original Set invariant");
            if passes { prop_assert_eq!(output.unwrap(), vec![par]); }
        }
        prop_assert_eq!(source.encode_to_vec(), before);
    }

    #[test]
    fn generated_guest_payload_records_preserve_original_observation(
        prefix in "[a-zλ]{0,8}", typed in any::<bool>(), repetitions in 0usize..5,
        position in any::<u32>(), pretty in any::<bool>(),
    ) {
        let installed = install_complete(&complete_core(false, false));
        let mut work = 0;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut cancel);
        let adapter = InstalledFltAdapter::new(&installed, &mut budget).unwrap();
        let fingerprint = owner(&installed);
        let context = ReflectedPositionalContext::new(&fingerprint, &mut budget).unwrap();
        let mut original = guest_fixture(&prefix, typed, repetitions, position as usize);
        let Var::Free(variable) = &mut original.selector.0 else { unreachable!() };
        variable.pretty_name = pretty.then(String::new);
        let binder = variable.clone();
        let closed = Scope::new::<String>(Binder(binder), original.clone());
        let guest_layout = authored(&installed, "Guest");
        let row = &installed.semantic_image().unwrap().stored_layouts[guest_layout as usize];
        prop_assert_eq!(row.fields.len(), 1);
        prop_assert_eq!(row.fields[0].shape.kind, SourceSemanticFieldKind::GuestBody);
        prop_assert_eq!(row.fields[0].nominal_sort, None);
        let free = outer(guest_layout, vec![guest_record(&original)]);
        let value = reflect(&free, &context, &mut budget).0;
        round_trip(&adapter, &value, sort_id(&installed, "Expr"), &mut budget);
        prop_assert_eq!(original.bounds.hole_occurrences, repetitions);
        prop_assert_eq!(original.bounds.hole_declarations, usize::from(repetitions != 0));
        let closed_guest = outer(guest_layout, vec![guest_record(closed.unsafe_body())]);
        let naked = reflect(&closed_guest, &context, &mut budget).0;
        prop_assert!(adapter.to_kernel_at_sort(&naked, sort_id(&installed, "Expr"), limits(), &mut budget).is_err());
        let lam = generated(&installed, StoredLayoutRole::Lam, "Expr", "Name");
        let value = reflect(&outer(lam, vec![scope(false, 1, closed_guest)]), &context, &mut budget).0;
        let expected_sort = installed.semantic_image().unwrap().stored_layouts[lam as usize].result_sort;
        let input = round_trip(&adapter, &value, expected_sort, &mut budget);
        let [root] = input.egraph().nodes(input.root()) else { panic!("closed guest wrapper") };
        let [scope] = input.egraph().nodes(root.children[0]) else { panic!("closed scope") };
        prop_assert_eq!(scope.children.len(), 1);
        prop_assert!(matches!(closed.unsafe_body().selector.0, Var::Bound(_)), "original Scope worker closes the selector");
    }

    #[test]
    fn generated_predicate_payload_records_preserve_original_variants(
        name in ".{0,12}", integer in any::<i64>(), repeated in 0usize..8, flag in any::<bool>(),
    ) {
        let installed = install_complete(&complete_core(false, false));
        let mut work = 0;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut cancel);
        let adapter = InstalledFltAdapter::new(&installed, &mut budget).unwrap();
        let fingerprint = owner(&installed);
        let context = ReflectedPositionalContext::new(&fingerprint, &mut budget).unwrap();
        let guard = sort_id(&installed, "mettail:sort:guard/1");
        let mut values = pred_variants(&name, integer, repeated, flag);
        for edge in [i64::MIN, i64::MAX] {
            values.push(BehavioralPred::RelationQuery { relation_name: name.clone(), args: vec![PredArg::IntLit(edge), PredArg::IntLit(edge)], negated: flag });
        }
        for original in values {
            let recipe = predicate(&original);
            let Record::Stored(ReflectedStoredField::Payload(expected_tag), fields) = &recipe else { unreachable!() };
            let value = reflect(&recipe, &context, &mut budget).0;
            let input = round_trip(&adapter, &value, guard, &mut budget);
            let [root] = input.egraph().nodes(input.root()) else { panic!("predicate root") };
            prop_assert_eq!(StoredFieldHead::decode(&root.op, root.children.len()), Some(StoredFieldHead::Payload(*expected_tag)));
            prop_assert_eq!(root.children.len(), fields.len());
            let wrapped = reflect(&outer(authored(&installed, "Guard"), vec![recipe]), &context, &mut budget).0;
            round_trip(&adapter, &wrapped, sort_id(&installed, "Expr"), &mut budget);
        }
    }

    #[test]
    fn generated_payload_records_refuse_malformed_or_unpaid_output(
        name in ".{0,12}", integer in any::<i64>(), seed in any::<usize>(),
    ) {
        let installed = install_complete(&complete_core(false, false));
        let mut setup_work = 0;
        let mut setup_cancel = || false;
        let mut setup = ReflectedCodecBudget::new(&mut setup_work, WORK, BYTES, &mut setup_cancel);
        let adapter = InstalledFltAdapter::new(&installed, &mut setup).unwrap();
        let fingerprint = owner(&installed);
        let context = ReflectedPositionalContext::new(&fingerprint, &mut setup).unwrap();
        let guard = sort_id(&installed, "mettail:sort:guard/1");
        let original = BehavioralPred::Quantified { quantifier: Quantifier::ForAll, var: name.clone(), domain: Some(QuantifiedDomain::Enumerated(vec![PredArg::IntLit(integer), PredArg::StringLit(name.clone())])), body: Box::new(BehavioralPred::Top) };
        let recipe = predicate(&original);
        let source = copied(&reflect(&recipe, &context, &mut setup).0);
        let before = source.encode_to_vec();
        let mut work = 7;
        let mut calls = 0;
        let mut counter = || { calls += 1; false };
        let mut measure = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut counter);
        let expected = adapter.to_kernel_at_sort(&source, guard, limits(), &mut measure).unwrap();
        let exact_work = measure.work_used();
        let exact_bytes = BYTES - measure.finish();
        prop_assert!(calls > 0 && exact_bytes > 0);
        let (typed, typed_work) = validate_ground_term_accounted(installed.semantic_image().unwrap(), expected.egraph(), expected.root(), guard, limits(), 0, || false);
        prop_assert!(typed.is_ok());
        let inner = expected.admission_work().checked_add(typed_work).unwrap();
        for (cap, passes) in [(inner, true), (inner - 1, false)] {
            let mut work = 7;
            let mut cancel = || false;
            let mut budget = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut cancel);
            prop_assert_eq!(adapter.to_kernel_at_sort(&source, guard, SemanticInputLimits { work: cap, ..limits() }, &mut budget).is_ok(), passes);
        }
        for (work_limit, bytes, passes) in [(exact_work, exact_bytes, true), (exact_work - 1, exact_bytes, false), (exact_work, exact_bytes - 1, false)] {
            let mut work = 7;
            let mut cancel = || false;
            let mut budget = ReflectedCodecBudget::new(&mut work, work_limit, bytes, &mut cancel);
            prop_assert_eq!(adapter.to_kernel_at_sort(&source, guard, limits(), &mut budget).is_ok(), passes);
        }
        for stop in [1, seed % calls + 1, calls] {
            let mut observed = 0;
            let mut requested = false;
            let mut cancel = || { observed += 1; let selected = observed == stop; requested |= selected; selected };
            let mut work = 7;
            let mut budget = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut cancel);
            let result = adapter.to_kernel_at_sort(&source, guard, limits(), &mut budget);
            budget.finish();
            let cancelled = matches!(&result, Err(InstalledFltError::Resource(DynamicReflectionError::Cancelled)) | Err(InstalledFltError::Binding(InstalledFltBindingError::Resource(DynamicReflectionError::Cancelled))) | Err(InstalledFltError::Kernel(SemanticMatchUndetermined::Cancelled)));
            prop_assert_eq!(cancelled, requested, "every observed cancellation must refuse");
            if requested {
                prop_assert_eq!(observed, stop);
            } else {
                let complete = result.expect("a valid run before the requested poll must finish completely");
                prop_assert_eq!(complete.exact_key(), expected.exact_key());
                prop_assert!(observed < stop);
            }
            if stop == 1 { prop_assert!(requested); }
        }
        let mut work = 0;
        let mut out_calls = 0;
        let mut count = || { out_calls += 1; false };
        let mut measure = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut count);
        let output = adapter.reflect_roots(expected.egraph(), [(expected.root(), guard)].into_iter(), 1, guard, &mut measure).unwrap();
        let output_work = measure.work_used();
        let output_bytes = BYTES - measure.finish();
        prop_assert!(out_calls > 0 && output_work > 0 && output_bytes > 0);
        prop_assert_eq!(output, vec![source.clone()]);
        prop_assert!(adapter.reflect_roots(expected.egraph(), [(expected.root(), guard), (expected.root(), sort_id(&installed, "Expr"))].into_iter(), 2, guard, &mut setup).is_err());
        for (work_limit, bytes, passes) in [(output_work, output_bytes, true), (output_work - 1, output_bytes, false), (output_work, output_bytes - 1, false)] {
            let mut work = 0;
            let mut cancel = || false;
            let mut budget = ReflectedCodecBudget::new(&mut work, work_limit, bytes, &mut cancel);
            prop_assert_eq!(adapter.reflect_roots(expected.egraph(), [(expected.root(), guard)].into_iter(), 1, guard, &mut budget).is_ok(), passes);
        }
        let mut work = 0;
        let mut observed = 0;
        let mut cancel = || { observed += 1; observed == out_calls };
        let mut budget = ReflectedCodecBudget::new(&mut work, output_work, output_bytes, &mut cancel);
        prop_assert!(adapter.reflect_roots(expected.egraph(), [(expected.root(), guard)].into_iter(), 1, guard, &mut budget).is_err());
        budget.finish();
        prop_assert_eq!(observed, out_calls);
        let Record::Stored(_, fields) = &recipe else { unreachable!() };
        let mut malformed = vec![record(StoredPayloadTag::Quantified, fields[..3].iter().cloned()), record(StoredPayloadTag::Quantified, fields.iter().cloned().chain([text("extra")]))];
        let mut wrong = fields.clone(); wrong[2] = record(StoredPayloadTag::DomainNamed, [text(&name)]);
        malformed.push(record(StoredPayloadTag::Quantified, wrong));
        let mut wrong = fields.clone(); wrong[3] = record(StoredPayloadTag::ArgString, [text(&name)]);
        malformed.push(record(StoredPayloadTag::Quantified, wrong));
        malformed.push(record(StoredPayloadTag::RelationQuery, [text(&name), rows([record(StoredPayloadTag::ArgInt, [Record::Integer(i64::MAX as i128 + 1)])]), Record::Boolean(false)]));
        malformed.push(record(StoredPayloadTag::Quantified, [record(StoredPayloadTag::ForAll, []), text(&name), optional(Some(record(StoredPayloadTag::DomainBounded, [Record::Integer(usize::MAX as i128 + 1)]))), record(StoredPayloadTag::Top, [])]));
        for value in malformed {
            let par = reflect(&value, &context, &mut setup).0;
            prop_assert!(adapter.to_kernel_at_sort(&par, guard, limits(), &mut setup).is_err());
        }
        let original_guest = guest_fixture("prefix", true, 2, seed);
        let Record::Stored(_, guest_fields) = guest_record(&original_guest) else { unreachable!() };
        let mut bad_guests = Vec::new();
        let mut wrong = guest_fields.clone(); wrong[9] = text("wrong final position type");
        bad_guests.push(wrong);
        let mut wrong = guest_fields.clone();
        wrong[0] = record(StoredPayloadTag::SelectorFree, [Record::Integer(u64::MAX as i128 + 1), optional(None)]);
        bad_guests.push(wrong);
        let mut wrong = guest_fields.clone();
        wrong[5] = rows([record(StoredPayloadTag::Hole, [Record::Integer(u32::MAX as i128 + 1), text("hole"), optional(Some(text("Expr"))), range(FltSourceRange::new(0, 1))])]);
        bad_guests.push(wrong);
        let mut wrong = guest_fields.clone();
        wrong[8] = record(StoredPayloadTag::Bounds, [Record::Integer(-1), Record::Integer(0), Record::Integer(0), Record::Integer(0), Record::Integer(0)]);
        bad_guests.push(wrong);
        let mut wrong = guest_fields.clone(); wrong[6] = rows([record(StoredPayloadTag::Top, [])]);
        bad_guests.push(wrong);
        let mut wrong = guest_fields.clone();
        wrong[0] = record(StoredPayloadTag::SelectorFree, [Record::Integer(0), record(StoredPayloadTag::Absent, [text("unexpected")])]);
        bad_guests.push(wrong);
        let mut wrong = guest_fields.clone();
        wrong[0] = record(StoredPayloadTag::SelectorFree, [Record::Integer(0), record(StoredPayloadTag::Present, [])]);
        bad_guests.push(wrong);
        for fields in bad_guests {
            let recipe = outer(authored(&installed, "Guest"), vec![record(StoredPayloadTag::Guest, fields)]);
            let par = reflect(&recipe, &context, &mut setup).0;
            prop_assert!(adapter.to_kernel_at_sort(&par, sort_id(&installed, "Expr"), limits(), &mut setup).is_err());
        }
        let invalid = context.assemble("^payload/1/27", Vec::new(), &mut setup).unwrap().0;
        prop_assert!(adapter.to_kernel_at_sort(&invalid, guard, limits(), &mut setup).is_err());
        prop_assert_eq!(source.encode_to_vec(), before);
    }

    #[test]
    fn generated_copied_free_preserves_identity_and_physical_fields(
        pretty in "[a-zλ]{0,16}", seed in any::<usize>(), multiple in any::<bool>(),
    ) {
        let installed = install_complete(&complete_core(false, multiple));
        let mut setup_work = 0;
        let mut setup_cancel = || false;
        let mut setup = ReflectedCodecBudget::new(&mut setup_work, WORK, BYTES, &mut setup_cancel);
        let adapter = InstalledFltAdapter::new(&installed, &mut setup).unwrap();
        let fingerprint = owner(&installed);
        let context = ReflectedPositionalContext::new(&fingerprint, &mut setup).unwrap();
        let sort = sort_id(&installed, "Name");
        let expression = sort_id(&installed, "Expr");
        let variable = FreeVar::fresh_named(pretty.clone());
        let different = FreeVar::fresh_named(pretty.clone());
        prop_assert_ne!(&variable, &different);
        let mut keys = Vec::new();
        let mut copies = Vec::new();
        for spelling in [None, Some(String::new()), Some(format!("{pretty}{}", "λ".repeat(128)))] {
            let mut renamed = variable.clone();
            renamed.pretty_name = spelling;
            prop_assert_eq!(&variable, &renamed);
            let recipe = free_record(sort, &renamed);
            let (source, marker) = reflect(&recipe, &context, &mut setup);
            prop_assert!(marker);
            let input = round_trip(&adapter, &source, sort, &mut setup);
            let [root] = input.egraph().nodes(input.root()) else { panic!("one copied Free root") };
            prop_assert_eq!(StoredFieldHead::decode(&root.op, root.children.len()), Some(StoredFieldHead::Free { sort }));
            prop_assert_eq!(root.children.len(), 2);
            let nested = reflect(&Record::Constructor("Named", vec![recipe.clone()]), &context, &mut setup).0;
            let nested = round_trip(&adapter, &nested, expression, &mut setup);
            let lam = generated(&installed, if multiple { StoredLayoutRole::MLam } else { StoredLayoutRole::Lam }, "Expr", "Name");
            let function_sort = installed.semantic_image().unwrap().stored_layouts[lam as usize].result_sort;
            let inside = Record::Constructor("Named", vec![recipe]);
            let scoped = reflect(&outer(lam, vec![scope(multiple, if multiple { 0 } else { 1 }, inside)]), &context, &mut setup).0;
            let scoped = round_trip(&adapter, &scoped, function_sort, &mut setup);
            keys.push((input.exact_key().clone(), nested.exact_key().clone(), scoped.exact_key().clone()));
            copies.push(source);
        }
        prop_assert_eq!(&keys[0], &keys[1]);
        prop_assert_eq!(&keys[0], &keys[2]);
        prop_assert_ne!(&copies[0], &copies[1]);
        prop_assert_ne!(&copies[1], &copies[2]);
        let other = reflect(&free_record(sort, &different), &context, &mut setup).0;
        let other = round_trip(&adapter, &other, sort, &mut setup);
        prop_assert_ne!(other.exact_key(), &keys[0].0);
        let source = copied(&copies[2]);
        let before = source.encode_to_vec();
        prop_assert!(adapter.to_kernel_at_sort(&source, expression, limits(), &mut setup).is_err());
        let foreign = ReflectedPositionalContext::new("other-free-owner", &mut setup).unwrap();
        let wrong_owner = reflect(&free_record(sort, &variable), &foreign, &mut setup).0;
        prop_assert!(adapter.to_kernel_at_sort(&wrong_owner, sort, limits(), &mut setup).is_err());
        let Record::Stored(_, children) = free_record(sort, &variable) else { unreachable!() };
        let malformed = [
            vec![], vec![children[0].clone()], vec![children[0].clone(), children[1].clone(), text("extra")],
            vec![children[1].clone(), children[0].clone()],
            vec![Record::Integer(-1), children[1].clone()],
            vec![Record::Integer(u64::MAX as i128 + 1), children[1].clone()],
            vec![text("wrong identity role"), children[1].clone()],
            vec![children[0].clone(), text("unwrapped pretty")],
            vec![children[0].clone(), record(StoredPayloadTag::Present, [])],
            vec![children[0].clone(), record(StoredPayloadTag::Absent, [text("unexpected")])],
            vec![children[0].clone(), optional(Some(Record::Integer(0)))],
        ];
        for children in malformed {
            let bad = reflect(&Record::Stored(ReflectedStoredField::Free { sort }, children), &context, &mut setup).0;
            prop_assert!(adapter.to_kernel_at_sort(&copied(&bad), sort, limits(), &mut setup).is_err());
        }
        let bad = reflect(&Record::Stored(ReflectedStoredField::Free { sort: TheorySortId(u32::MAX) }, children), &context, &mut setup).0;
        prop_assert!(adapter.to_kernel_at_sort(&bad, sort, limits(), &mut setup).is_err());
        let mut work = 7;
        let mut polls = 0;
        let mut counter = || { polls += 1; false };
        let mut budget = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut counter);
        let expected = adapter.to_kernel_at_sort(&source, sort, limits(), &mut budget).unwrap();
        let used = budget.work_used();
        let bytes = BYTES - budget.finish();
        prop_assert!(used > 7 && bytes > 0 && polls > 1);
        for (cap, payload, passes) in [(used, bytes, true), (used - 1, bytes, false), (used, bytes - 1, false)] {
            let mut work = 7;
            let mut cancel = || false;
            let mut budget = ReflectedCodecBudget::new(&mut work, cap, payload, &mut cancel);
            let result = adapter.to_kernel_at_sort(&source, sort, limits(), &mut budget);
            prop_assert_eq!(result.is_ok(), passes);
            if let Ok(input) = result { prop_assert_eq!(input.exact_key(), expected.exact_key()); }
            prop_assert!(budget.work_used() <= cap);
        }
        for stop in [1, seed % polls + 1, polls] {
            let mut observed = 0;
            let mut requested = false;
            let mut cancel = || { observed += 1; let selected = observed == stop; requested |= selected; selected };
            let mut work = 7;
            let mut budget = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut cancel);
            let result = adapter.to_kernel_at_sort(&source, sort, limits(), &mut budget);
            budget.finish();
            let cancelled = matches!(&result, Err(InstalledFltError::Resource(DynamicReflectionError::Cancelled)) | Err(InstalledFltError::Binding(InstalledFltBindingError::Resource(DynamicReflectionError::Cancelled))) | Err(InstalledFltError::Kernel(SemanticMatchUndetermined::Cancelled)));
            prop_assert_eq!(cancelled, requested, "every observed Free cancellation must refuse");
            if requested { prop_assert_eq!(observed, stop); }
            else { let complete = result.unwrap(); prop_assert_eq!(complete.exact_key(), expected.exact_key()); prop_assert!(observed < stop); }
            if stop == 1 { prop_assert!(requested); }
        }
        let mut work = 0;
        let mut polls = 0;
        let mut counter = || { polls += 1; false };
        let mut budget = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut counter);
        let reflected = adapter.reflect_roots(expected.egraph(), [(expected.root(), sort)].into_iter(), 1, sort, &mut budget).unwrap();
        let used = budget.work_used();
        let bytes = BYTES - budget.finish();
        prop_assert_eq!(reflected, vec![source.clone()]);
        prop_assert!(used > 0 && bytes > 0 && polls > 1);
        for (cap, payload, passes) in [(used, bytes, true), (used - 1, bytes, false), (used, bytes - 1, false)] {
            let mut work = 0;
            let mut cancel = || false;
            let mut budget = ReflectedCodecBudget::new(&mut work, cap, payload, &mut cancel);
            let result = adapter.reflect_roots(expected.egraph(), [(expected.root(), sort)].into_iter(), 1, sort, &mut budget);
            prop_assert_eq!(result.is_ok(), passes);
            if let Ok(output) = result { prop_assert_eq!(output, vec![source.clone()]); }
        }
        let mut observed = 0;
        let mut requested = false;
        let mut cancel = || { observed += 1; let selected = observed == polls; requested |= selected; selected };
        let mut work = 0;
        let mut budget = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut cancel);
        let result = adapter.reflect_roots(expected.egraph(), [(expected.root(), sort)].into_iter(), 1, sort, &mut budget);
        budget.finish();
        prop_assert_eq!(matches!(&result, Err(InstalledFltError::Resource(DynamicReflectionError::Cancelled)) | Err(InstalledFltError::Binding(InstalledFltBindingError::Resource(DynamicReflectionError::Cancelled))) | Err(InstalledFltError::Kernel(SemanticMatchUndetermined::Cancelled))), requested);
        if requested { prop_assert_eq!(observed, polls); }
        else { prop_assert_eq!(result.unwrap(), vec![source.clone()]); }
        prop_assert_eq!(source.encode_to_vec(), before);
    }

}
