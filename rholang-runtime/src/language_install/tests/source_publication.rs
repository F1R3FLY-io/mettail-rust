use super::*;
use crate::installed_flt::complete_stored_tests::{
    authored, bound, complete_value, free_record, generated, guest_fixture, guest_record, holder,
    outer, predicate, reflect, round_trip, scope, Record,
};
use crate::installed_flt::stored_field_tests::{
    copied, forwarding_core, forwarding_core_with_binder, limits, owner, sort_id,
};
use crate::installed_flt::InstalledFltAdapter;
use crate::semantic_service::InstalledSemanticError;
use mettail_dovetail_runtime::{
    SemanticActionExecutionRequest, SemanticInputDecision, SemanticMatchUndetermined,
    SemanticTransitionDecision, SemanticTransitionInput, SemanticTransitionLimits,
    SemanticTransitionMatcher,
};
use mettail_grammar_core::*;
use mettail_rholang_codegen::{
    DynamicReflectionError, ReflectedCodecBudget, ReflectedPositionalContext, ReflectedStoredField,
};
use mettail_runtime::{BehavioralPred, FltNode, FreeVar, PredArg};
use proptest::prelude::*;

const WORK: u64 = 50_000_000;
const BYTES: usize = 50_000_000;

struct PublicationHost([u8; 32]);

impl RuntimeHost for PublicationHost {
    fn capability_manifest(&self, key: &RuntimeCapabilityKey) -> Option<RuntimeCapabilityManifest> {
        (key.language_fingerprint == self.0).then(|| RuntimeCapabilityManifest {
            key: key.clone(),
            code_commitment: [192; 32],
            abi: "source-publication-test/1".into(),
            effects: [if key.kind == RuntimeCapabilityKind::ForeignBridge {
                RuntimeEffect::Bridge
            } else {
                RuntimeEffect::Reduce
            }]
            .into_iter()
            .collect(),
            cost: RuntimeLogicalCost {
                base: 1,
                per_input_byte: 1,
                per_value: 1,
                maximum: 100_000,
            },
        })
    }
}

struct Fixture {
    runtime: RholangLanguageRuntime,
    token: Par,
    installed: Arc<InstalledLanguage>,
}

impl Fixture {
    fn new(core: &LanguageCoreV1) -> Self {
        Self::install(core, mettail_elab::core_value::language_core_to_value(core).unwrap())
    }

    fn from_value(mut value: RhoValue) -> Self {
        let RhoValue::Map(fields) = &mut value else {
            panic!("canonical language record")
        };
        fields.insert("rights".into(), l([s("Construct"), s("Parse"), s("Reduce"), s("Bridge")]));
        let core = mettail_elab::canonical::value_to_language_core(&value).unwrap();
        Self::install(&core, value)
    }

    fn install(core: &LanguageCoreV1, value: RhoValue) -> Self {
        let host = Arc::new(PublicationHost(core.grammar_fingerprint().unwrap()));
        let runtime = RholangLanguageRuntime::with_host(
            Arc::new(LanguageInstallService::new(
                Arc::new(MemoryRegistry::default()),
                LanguageInstallPolicy::default(),
            )),
            host,
        );
        let token = runtime.install(InstallCandidate::Canonical(value)).unwrap();
        let handle = runtime.resolve(&token, LanguageRight::Construct).unwrap();
        let installed = runtime
            .service()
            .table()
            .authorize(&handle, LanguageRight::Construct)
            .unwrap();
        Self { runtime, token, installed }
    }

    fn text(&self, input: &str, category: &str) -> Par {
        self.runtime
            .construct_template(
                &self.token,
                &[RuntimeTemplatePiece::Text(input.into())],
                &[],
                Some(category),
                &BTreeMap::new(),
            )
            .unwrap_or_else(|error| panic!("public construction {input:?}: {error:?}"))
    }

    fn source(
        &self,
        pieces: &[RuntimeTemplatePiece],
        holes: &[RuntimeTemplateHole],
        category: &str,
    ) -> RuntimeSource {
        let category = resolve_required_category(self.installed.core(), category).unwrap();
        let parses = self
            .runtime
            .parse_template(
                &self.token,
                pieces,
                holes,
                Some(category),
                LanguageRight::Construct,
                self.runtime.host.as_ref(),
            )
            .unwrap();
        assert!(!parses.is_empty());
        parses[0].source.as_ref().unwrap().clone()
    }

    fn reflected(&self, recipe: &Record) -> Par {
        let mut work = 0;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut cancel);
        let fingerprint = owner(&self.installed);
        let context = ReflectedPositionalContext::new(&fingerprint, &mut budget).unwrap();
        reflect(recipe, &context, &mut budget).0
    }

    fn key(&self, value: &Par, sort: TheorySortId) -> Vec<u8> {
        let mut work = 0;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut cancel);
        let adapter = InstalledFltAdapter::new(&self.installed, &mut budget).unwrap();
        let input = round_trip(&adapter, value, sort, &mut budget);
        input.exact_key().as_bytes().to_vec()
    }

    fn fill(
        &self,
        prefix: &str,
        suffix: &str,
        category: &str,
        fill_category: &str,
        value: Par,
    ) -> Result<Par, LanguageFltConstructionError> {
        let mut pieces = Vec::with_capacity(3);
        if !prefix.is_empty() {
            pieces.push(RuntimeTemplatePiece::Text(prefix.into()));
        }
        pieces.push(RuntimeTemplatePiece::Hole(0));
        if !suffix.is_empty() {
            pieces.push(RuntimeTemplatePiece::Text(suffix.into()));
        }
        self.runtime.construct_template(
            &self.token,
            &pieces,
            &[NamedRuntimeTemplateHole {
                id: 0,
                name: "fill".into(),
                category: Some(fill_category.into()),
            }],
            Some(category),
            &BTreeMap::from([("fill".into(), value)]),
        )
    }
}

// Disabled on 2026-12-09 (F1R3Lang M1 gate G1, cluster B, repair S1). The helper rewrote each
// constructor of a recipe to the stored head of its authored row. The publisher now gives an
// exactly positional authored row the ordinary constructor label, so each recipe states its
// expected heads itself: `Record::Constructor` for a positional row, `outer(authored(..), ..)`
// for every other authored row.
// fn selected_recipe(installed: &InstalledLanguage, value: Record) -> Record {
//     match value {
//         Record::Constructor(label, fields) => outer(
//             authored(installed, label),
//             fields
//                 .into_iter()
//                 .map(|field| selected_recipe(installed, field))
//                 .collect(),
//         ),
//         Record::Stored(head, fields) => Record::Stored(
//             head,
//             fields
//                 .into_iter()
//                 .map(|field| selected_recipe(installed, field))
//                 .collect(),
//         ),
//         value => value,
//     }
// }

fn payload_value() -> RhoValue {
    let tagged = |name: &str, fields: Vec<RhoValue>| l(std::iter::once(s(name)).chain(fields));
    let value = m([
        ("mettail", s("language/3")),
        ("name", s("PublicPayload")),
        ("rights", l([s("Construct"), s("Parse"), s("Reduce"), s("Bridge")])),
        (
            "types",
            l([
                s("Expr"),
                s("Name"),
                m([
                    ("name", s("Table")),
                    ("carrier", tagged("map", vec![s("Name"), s("Expr")])),
                    ("admits_variables", RhoValue::Boolean(false)),
                    (
                        "collection",
                        m([
                            ("kind", s("map")),
                            ("open", s("[m")),
                            ("close", s("]")),
                            ("sep", s(",")),
                            ("key_val_sep", s(":")),
                        ]),
                    ),
                ]),
            ]),
        ),
        (
            "tokens",
            l([m([
                ("name", s("Open")),
                (
                    "pattern",
                    s("[a-zA-Z_][a-zA-Z0-9_]*:[a-zA-Z_][a-zA-Z0-9_]*(\\.[a-zA-Z_][a-zA-Z0-9_]*)*`"),
                ),
                ("push", s("guest_body")),
            ])]),
        ),
        (
            "modes",
            l([m([
                ("name", s("guest_body")),
                ("raw", RhoValue::Boolean(true)),
                (
                    "tokens",
                    l([
                        m([
                            ("name", s("Close")),
                            ("pattern", s("`")),
                            ("pop", RhoValue::Boolean(true)),
                        ]),
                        m([("name", s("Hole")), ("pattern", s("\\$\\{[^}]*\\}"))]),
                        m([("name", s("GuestChunk")), ("pattern", s("[^`$]+"))]),
                    ]),
                ),
            ])]),
        ),
        (
            "terms",
            l([
                m([
                    ("label", s("Atom")),
                    ("category", s("Expr")),
                    ("syntax", l([tagged("lit", vec![s("a")])])),
                ]),
                m([
                    ("label", s("Other")),
                    ("category", s("Expr")),
                    ("syntax", l([tagged("lit", vec![s("b")])])),
                ]),
                m([
                    ("label", s("NameAtom")),
                    ("category", s("Name")),
                    ("syntax", l([tagged("lit", vec![s("n")])])),
                ]),
                m([
                    ("label", s("NameOther")),
                    ("category", s("Name")),
                    ("syntax", l([tagged("lit", vec![s("m")])])),
                ]),
                m([
                    ("label", s("Guest")),
                    ("category", s("Expr")),
                    ("syntax", l([tagged("flt", vec![s("node"), s("Open"), s("Close")])])),
                ]),
                m([
                    ("label", s("Guard")),
                    ("category", s("Expr")),
                    ("context", l([tagged("guard", vec![s("condition")])])),
                    (
                        "syntax",
                        l([
                            tagged("lit", vec![s("guard")]),
                            tagged("lit", vec![s("(")]),
                            s("condition"),
                            tagged("lit", vec![s(")")]),
                        ]),
                    ),
                ]),
            ]),
        ),
    ]);
    value
}

fn replace_leaf(
    source: &RuntimeSource,
    changed: &impl Fn(&DynamicValue) -> DynamicValue,
) -> RuntimeSource {
    let node = source.node();
    let kind = match &node.kind {
        RuntimeSourceKind::Leaf { syntax, value } => RuntimeSourceKind::Leaf {
            syntax: changed(syntax),
            value: changed(value),
        },
        RuntimeSourceKind::Action {
            head,
            arguments,
            fields,
            native_value,
            reduction,
        } => RuntimeSourceKind::Action {
            head: *head,
            arguments: arguments
                .iter()
                .map(|argument| RuntimeSourceArgument {
                    path: argument.path.clone(),
                    payload: match &argument.payload {
                        RuntimeSourcePayload::Term(value) => {
                            RuntimeSourcePayload::Term(replace_leaf(value, changed))
                        },
                        other => panic!(
                            "the selected one-field fixture has only Term arguments: {other:?}"
                        ),
                    },
                })
                .collect(),
            fields: fields.clone(),
            native_value: native_value.clone(),
            reduction: reduction.clone(),
        },
        other => panic!("the selected one-field fixture has no auxiliary source: {other:?}"),
    };
    RuntimeSource::new(RuntimeSourceNode { origin: node.origin.clone(), kind })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn generated_installed_source_publication_preserves_complete_fields(
        optional in any::<bool>(), present in any::<bool>(), multiple in any::<bool>(),
        width in 0usize..5, seed in 0u32..1000, capture in "[A-Z]{1,6}",
    ) {
        let fixture = Fixture::from_value(complete_value(optional, multiple));
        let count = if multiple { width } else { 1 };
        let names: Vec<_> = (0..count).map(|index| format!("v{seed}_{index}")).collect();
        let body = names.last().map(|name| format!("named {name}")).unwrap_or_else(|| "a".into());
        let input = if optional && !present { "holder".into() } else {
            format!("holder({}){body};b {capture}", names.join(","))
        };
        let value = fixture.text(&input, "Expr");
        let expected = holder(&fixture.installed, optional, present, multiple, count as u32, &capture);
        prop_assert_eq!(&value, &fixture.reflected(&expected));
        fixture.key(&value, sort_id(&fixture.installed, "Expr"));
        let named = fixture.text(&format!("named v{seed}"), "Expr");
        let filled = fixture.fill("single x ", "", "Expr", "Expr", copied(&named)).unwrap();
        fixture.key(&filled, sort_id(&fixture.installed, "Expr"));

        let payload = Fixture::from_value(payload_value());
        let old = guest_fixture(&capture, true, width, 0);
        let original = FltNode::from_structural_parts("selector".into(), "Expr".into(), "selector:Expr`".into(), old.body_src, old.holes, old.pieces, "`".into(), 0).unwrap();
        let guest_source = format!("{}{}{}", original.open_src, original.body_src, original.close_src);
        let guest = payload.text(&guest_source, "Expr");
        prop_assert_eq!(&guest, &payload.reflected(&outer(authored(&payload.installed, "Guest"), vec![guest_record(&original)])));
        let relation = format!("rel{seed}");
        let variable = format!("v{seed}");
        let original = BehavioralPred::RelationQuery { relation_name: relation.clone(), args: vec![PredArg::Var(variable.clone())], negated: false };
        let guard = payload.text(&format!("guard({relation}({variable}))"), "Expr");
        prop_assert_eq!(&guard, &payload.reflected(&outer(authored(&payload.installed, "Guard"), vec![predicate(&original)])));
        for value in [guest, guard] { payload.key(&value, sort_id(&payload.installed, "Expr")); }
        let table = payload.text("[m n:a,m:b]", "Table");
        let reversed = payload.text("[m m:b,n:a]", "Table");
        prop_assert_eq!(&table, &reversed);
        payload.key(&table, sort_id(&payload.installed, "Table"));
        let mut work = 0;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut cancel);
        let fingerprint = owner(&payload.installed);
        let context = ReflectedPositionalContext::new(&fingerprint, &mut budget).unwrap();
        let head = context.head(&table, &mut budget).unwrap().unwrap();
        let collection = context.head(&head.children()[0], &mut budget).unwrap().unwrap();
        prop_assert_eq!(ReflectedStoredField::decode(collection.label()), Some(ReflectedStoredField::Collection(CollectionKind::Map)));
        prop_assert_eq!(collection.children().len(), 2);
        let mut observed = Vec::new();
        for entry in collection.children() {
            let pair = context.head(entry, &mut budget).unwrap().unwrap();
            prop_assert_eq!(ReflectedStoredField::decode(pair.label()), Some(ReflectedStoredField::Product));
            prop_assert_eq!(pair.children().len(), 2);
            observed.push((pair.children()[0].clone(), pair.children()[1].clone()));
        }
        let expected = [(payload.text("n", "Name"), payload.text("a", "Expr")),
            (payload.text("m", "Name"), payload.text("b", "Expr"))];
        prop_assert!(expected.iter().all(|pair| observed.contains(pair)));
    }

    #[test]
    fn generated_installed_function_publication_preserves_outer_roles(
        seed in 0u32..1000, order in prop::collection::vec(0usize..4, 0..5), reverse in any::<bool>(),
    ) {
        let fixture = Fixture::new(&forwarding_core_with_binder(true));
        let name = format!("v{seed}");
        let lambda = fixture.text(&format!("^{name}.{{{name}}}"), "Expr");
        let lam = generated(&fixture.installed, StoredLayoutRole::Lam, "Expr", "Expr");
        let function = fixture.installed.semantic_image().unwrap().stored_layouts[lam as usize].result_sort;
        prop_assert_eq!(&lambda, &fixture.reflected(&outer(lam, vec![scope(false, 1, bound(0, 0))])));
        let mut names: Vec<_> = order.into_iter().map(|value| format!("v{seed}_{value}")).collect();
        if reverse { names.reverse(); }
        for names in [vec![], vec![name.clone()], vec![name.clone(), format!("z{seed}"), name.clone()], names] {
            let mlam = generated(&fixture.installed, StoredLayoutRole::MLam, "Expr", "Expr");
            let body = if names.is_empty() { Record::Constructor("Zero", vec![]) } else {
                Record::Constructor("Pair", vec![bound(0, 0), bound(0, names.iter().position(|name| name == names.last().unwrap()).unwrap() as u32)])
            };
            let source_body = names.first().map(|first| format!("({first},{})", names.last().unwrap())).unwrap_or_else(|| "0".into());
            let value = fixture.text(&format!("^[{}].{{{source_body}}}", names.join(",")), "Expr");
            prop_assert_eq!(&value, &fixture.reflected(&outer(mlam, vec![scope(true, names.len() as u32, body)])));
            fixture.key(&value, fixture.installed.semantic_image().unwrap().stored_layouts[mlam as usize].result_sort);
        }
        let c = fixture.fill("C(", ")", "Expr", "Expr", copied(&lambda)).unwrap();
        prop_assert_eq!(&c, &fixture.text(&format!("C(^{name}.{{{name}}})"), "Expr"));
        let mut work = 0;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut cancel);
        let adapter = InstalledFltAdapter::new(&fixture.installed, &mut budget).unwrap();
        let expr = sort_id(&fixture.installed, "Expr");
        let input = adapter.to_kernel_at_sort(&copied(&c), expr, limits(), &mut budget).unwrap();
        let image = fixture.installed.semantic_image().unwrap();
        let rights = LanguageRights::from_rights([LanguageRight::Reduce]);
        let decision = SemanticTransitionMatcher::restore(image).unwrap().execute_action(SemanticActionExecutionRequest {
            image, action: TheoryActionId(0), granted_rights: &rights, input,
            limits: SemanticTransitionLimits { work: WORK, normalization_steps: 1000, outputs: 8, frontier: 64, proofs: 16, proof_nodes: 1000, term_nodes: 10000, term_bytes: BYTES, output_nodes: 10000, output_bytes: BYTES },
        }, || false);
        let SemanticTransitionDecision::Proven(proven) = decision else { return Err(TestCaseError::fail("C(f) must publish its one D(f) transition")); };
        let actual = adapter.reflect_transitions(&proven, expr, &mut budget).unwrap();
        let (graph, rows) = proven.into_parts();
        prop_assert_eq!(rows.len(), 1);
        let SemanticInputDecision::Proven(output) = SemanticTransitionInput::admit(graph, rows[0].output, limits(), || false) else { panic!("complete result") };
        let SemanticInputDecision::Proven(field) = output.root_subroot().child(0).unwrap().admit(limits(), || false).0 else { panic!("complete retained function") };
        let original_function_key = fixture.key(&lambda, function);
        prop_assert_eq!(field.exact_key().as_bytes(), original_function_key.as_slice());
        let expected = fixture.reflected(&Record::Constructor("D", vec![outer(lam, vec![scope(false, 1, bound(0, 0))])]));
        prop_assert_eq!(&actual[0], &expected);
        prop_assert_eq!(fixture.key(&actual[0], expr), fixture.key(&expected, expr));
        let source_expected = fixture.fill("D(", ")", "Expr", "Expr", lambda.clone()).unwrap();
        // `D` has an exactly positional row, so source construction and the rule output agree
        // since repair S1 of 2026-12-09. The earlier text expected the stored head of `D`.
        prop_assert_eq!(&source_expected, &expected);
        let fingerprint = owner(&fixture.installed);
        let context = ReflectedPositionalContext::new(&fingerprint, &mut budget).unwrap();
        for value in [&actual[0], &source_expected] {
            let head = context.head(value, &mut budget).unwrap().unwrap();
            prop_assert_eq!(head.children(), std::slice::from_ref(&lambda));
        }
        let free = FreeVar::fresh_named(name.clone());
        let mut renamed = free.clone();
        renamed.pretty_name = Some(format!("renamed{seed}"));
        let other = FreeVar::fresh_named(name.clone());
        let values: Vec<_> = [&free, &renamed, &other].into_iter().map(|variable| fixture.reflected(&free_record(function, variable))).collect();
        let outputs: Vec<_> = values.into_iter().map(|value| fixture.fill("C(", ")", "Expr", "Expr", copied(&value)).unwrap()).collect();
        prop_assert_ne!(&outputs[0], &outputs[1]);
        prop_assert_eq!(fixture.key(&outputs[0], expr), fixture.key(&outputs[1], expr));
        prop_assert_ne!(fixture.key(&outputs[0], expr), fixture.key(&outputs[2], expr));
        for (source, role) in [(format!("$expr(^{name}.{{{name}}},0)"), StoredLayoutRole::Apply), (format!("$$expr(^[].{{0}},0,1,0)"), StoredLayoutRole::MApply)] {
            let value = fixture.text(&source, "Expr");
            let fingerprint = owner(&fixture.installed);
            let context = ReflectedPositionalContext::new(&fingerprint, &mut budget).unwrap();
            let head = context.head(&value, &mut budget).unwrap().unwrap();
            prop_assert_eq!(ReflectedStoredField::decode(head.label()), Some(ReflectedStoredField::Outer { layout: generated(&fixture.installed, role, "Expr", "Expr") }), "the original generated role selects the outer layout");
            prop_assert_eq!(head.children().len(), 2);
            if role == StoredLayoutRole::MApply {
                let children = context.head(&head.children()[1], &mut budget).unwrap().unwrap();
                prop_assert_eq!(ReflectedStoredField::decode(children.label()), Some(ReflectedStoredField::Collection(CollectionKind::List)));
                let ordered = [fixture.text("0", "Expr"), fixture.text("1", "Expr"), fixture.text("0", "Expr")];
                prop_assert_eq!(children.children(), &ordered);
            }
            fixture.key(&value, expr);
        }
    }

    #[test]
    fn generated_installed_source_publication_rejects_wrong_context(seed in 0u32..1000) {
        let fixture = Fixture::from_value(complete_value(false, false));
        let expr = resolve_required_category(fixture.installed.core(), "Expr").unwrap();
        let name = resolve_required_category(fixture.installed.core(), "Name").unwrap();
        let pieces = [RuntimeTemplatePiece::Text("named ".into()), RuntimeTemplatePiece::Hole(0)];
        let holes = [NamedRuntimeTemplateHole { id: 0, name: "fill".into(), category: Some("Name".into()) }];
        let source = fixture.source(&pieces, &[RuntimeTemplateHole { id: 0, category: Some(name) }], "Expr");
        let fill = fixture.text("n", "Name");
        let fills = BTreeMap::from([("fill".into(), copied(&fill))]);
        prop_assert!(fixture.runtime.construct_template(&fixture.token, &pieces, &holes, Some("Expr"), &fills).is_ok());
        let wrong = fixture.text("a", "Expr");
        prop_assert!(fixture.runtime.construct_template(&fixture.token, &pieces, &holes, Some("Expr"), &BTreeMap::from([("fill".into(), wrong)])).is_err());
        let mut work = 0;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut cancel);
        let adapter = InstalledFltAdapter::new(&fixture.installed, &mut budget).unwrap();
        let handle = fixture.runtime.resolve(&fixture.token, LanguageRight::Construct).unwrap();
        let admission = fixture.runtime.admission_for(handle.fingerprint(), fixture.installed.core()).unwrap();
        let changed = replace_leaf(&source, &|value| match value {
            DynamicValue::TemplateHole { id, .. } => DynamicValue::TemplateHole { id: *id, category: expr },
            _ => value.clone(),
        });
        prop_assert!(adapter.publish_source(&changed, expr, &BTreeMap::from([(0, "fill".into())]), &fills, &admission, limits(), &mut budget).is_err());
        let free_source = fixture.source(&[RuntimeTemplatePiece::Text(format!("named v{seed}"))], &[], "Expr");
        let changed = replace_leaf(&free_source, &|value| match value {
            DynamicValue::NativeVariable { variable, .. } => DynamicValue::NativeVariable { category: expr, variable: variable.clone() },
            _ => value.clone(),
        });
        prop_assert!(adapter.publish_source(&changed, expr, &BTreeMap::new(), &BTreeMap::new(), &admission, limits(), &mut budget).is_err());
        let mut policy = LanguageInstallPolicy::default();
        policy = LanguageInstallPolicy::new(LanguageRights::from_rights([LanguageRight::Parse]), policy.runtime, LANGUAGE_CAPABILITY_ABI_V1);
        let restricted = RholangLanguageRuntime::new(Arc::new(LanguageInstallService::new(Arc::new(MemoryRegistry::default()), policy)));
        let token = restricted.install(InstallCandidate::Canonical(tiny_value("NoConstruct", l([s("Parse"), s("Construct")])))).unwrap();
        prop_assert!(matches!(restricted.construct_template(&token, &[RuntimeTemplatePiece::Text("0".into())], &[], Some("Expr"), &BTreeMap::new()), Err(LanguageFltConstructionError::Runtime(LanguageRuntimeError::Access(LanguageAccessError::MissingRight(LanguageRight::Construct))))));

        let pair = Fixture::new(&forwarding_core());
        let category = resolve_required_category(pair.installed.core(), "Expr").unwrap();
        let holes = [RuntimeTemplateHole { id: 0, category: Some(category) }, RuntimeTemplateHole { id: 1, category: Some(category) }];
        let pieces = |left, right| [RuntimeTemplatePiece::Text("(".into()), RuntimeTemplatePiece::Hole(left), RuntimeTemplatePiece::Text(",".into()), RuntimeTemplatePiece::Hole(right), RuntimeTemplatePiece::Text(")".into())];
        let left = pair.source(&pieces(0, 1), &holes, "Expr");
        let right = pair.source(&pieces(1, 0), &holes, "Expr");
        let adapter = InstalledFltAdapter::new(&pair.installed, &mut budget).unwrap();
        prop_assert!(!adapter.same_selected_source(&left, &right, &mut budget).unwrap());
        let fill = pair.text("0", "Expr");
        let named = [NamedRuntimeTemplateHole { id: 0, name: "left".into(), category: Some("Expr".into()) }, NamedRuntimeTemplateHole { id: 1, name: "right".into(), category: Some("Expr".into()) }];
        let equal = BTreeMap::from([("left".into(), fill.clone()), ("right".into(), fill)]);
        prop_assert_eq!(pair.runtime.construct_template(&pair.token, &pieces(0, 1), &named, Some("Expr"), &equal).unwrap(), pair.runtime.construct_template(&pair.token, &pieces(1, 0), &named, Some("Expr"), &equal).unwrap());
    }

    #[test]
    fn generated_installed_source_publication_accounts_all_stages(seed in 0u32..1000, extra in 1usize..6) {
        let fixture = Fixture::from_value(complete_value(true, true));
        let text = format!("holder(v{seed})named v{seed};b {}", "A".repeat(extra));
        let pieces = [RuntimeTemplatePiece::Text(text)];
        let run = |cap, bytes, cancel: &mut dyn FnMut() -> bool| {
            let mut work = 7;
            let mut check = || cancel();
            let mut budget = ReflectedCodecBudget::new(&mut work, cap, bytes, &mut check);
            let result = fixture.runtime.construct_template_with_budget(&fixture.token, &pieces, &[], Some("Expr"), &BTreeMap::new(), &mut budget);
            let work = budget.work_used();
            let remaining = budget.finish();
            (result, work, remaining)
        };
        let mut polls = 0;
        let (expected, used, remaining) = run(WORK, BYTES, &mut || { polls += 1; false });
        let expected = expected.unwrap();
        let consumed = BYTES - remaining;
        prop_assert!(used > 7 && consumed > 0 && polls > 1);
        let (exact, charged, left) = run(used, consumed, &mut || false);
        prop_assert_eq!(exact.unwrap(), expected.clone());
        prop_assert_eq!((charged, left), (used, 0));
        for (cap, bytes) in [(used - 1, consumed), (used, consumed - 1)] {
            let (result, charged, _) = run(cap, bytes, &mut || false);
            prop_assert!(result.is_err());
            prop_assert!(charged <= cap);
        }
        for stop in [1, 1 + seed as usize % polls, polls] {
            let mut observed = 0;
            let mut requested = false;
            let (result, _, _) = run(WORK, BYTES, &mut || { observed += 1; let now = observed == stop; requested |= now; now });
            if requested {
                prop_assert!(matches!(result,
                    Err(LanguageFltConstructionError::Reflection(DynamicReflectionError::Cancelled))
                    | Err(LanguageFltConstructionError::SourceAdmission(InstalledSemanticError::Resource(DynamicReflectionError::Cancelled)))
                    | Err(LanguageFltConstructionError::SourceAdmission(InstalledSemanticError::Undetermined(SemanticMatchUndetermined::Cancelled)))), "every observed cancellation must refuse without Par");
                prop_assert_eq!(observed, stop);
            } else {
                prop_assert_eq!(result.unwrap(), expected.clone());
                prop_assert!(observed < stop);
            }
            if stop == 1 { prop_assert!(requested); }
        }
        let a = "n";
        let b = "m";
        let set = fixture.text(&format!("set {a},{b},{a}"), "Expr");
        prop_assert_eq!(&set, &fixture.text(&format!("set {b},{a}"), "Expr"));
        let mut work = 0;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut cancel);
        let fingerprint = owner(&fixture.installed);
        let context = ReflectedPositionalContext::new(&fingerprint, &mut budget).unwrap();
        let head = context.head(&set, &mut budget).unwrap().unwrap();
        let collection = context.head(&head.children()[0], &mut budget).unwrap().unwrap();
        prop_assert_eq!(collection.children().len(), 2);
        let values = collection.children().to_vec();
        for entries in [vec![values[1].clone(), values[0].clone()], vec![values[0].clone(), values[0].clone()]] {
            let (bad, marker) = context.assemble(collection.label(), entries.into_iter().map(|value| (value, true)).collect(), &mut budget).unwrap();
            let bad = context.assemble(head.label(), vec![(bad, marker)], &mut budget).unwrap().0;
            prop_assert!(fixture.fill("single x ", "", "Expr", "Expr", copied(&bad)).is_err());
        }
        let mut malformed = copied(&expected);
        let models::rhoapi::expr::ExprInstance::EListBody(list) = malformed.exprs[0].expr_instance.as_mut().unwrap() else { panic!("one reflected list") };
        list.ps.pop();
        prop_assert!(fixture.fill("single x ", "", "Expr", "Expr", malformed).is_err());
    }
}

mod collection_binding;
