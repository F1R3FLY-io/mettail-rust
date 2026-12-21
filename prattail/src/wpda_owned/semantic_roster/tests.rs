use super::*;
use mettail_grammar_core as core;

fn intern_name(
    store: &mut AuthoredRuleStore,
    names: &mut BTreeMap<String, AuthoredNameId>,
    text: &str,
) -> AuthoredNameId {
    if let Some(&name) = names.get(text) {
        return name;
    }
    let name = AuthoredNameId(
        store
            .try_push(AuthoredNode::Name(core::AuthoredName {
                spelling: text.into(),
                equality_class: u32::try_from(names.len()).expect("fixture name count fits"),
            }))
            .expect("fixture name is valid"),
    );
    names.insert(text.into(), name);
    name
}

fn fixture() -> core::GrammarCoreV1 {
    let mut grammar = core::GrammarCoreV1::new("SemanticRoster");
    grammar.categories = vec![
        core::Category {
            id: CategoryId(0),
            name: "Expr".into(),
            carrier: core::Carrier::Dynamic,
            primary: true,
            admits_variables: true,
            scalar: None,
        },
        core::Category {
            id: CategoryId(1),
            name: "Text".into(),
            carrier: core::Carrier::Builtin(core::BuiltinCarrier::String),
            primary: false,
            admits_variables: false,
            scalar: None,
        },
    ];
    let mut store = AuthoredRuleStore::new();
    let mut names = BTreeMap::new();
    let expr = intern_name(&mut store, &mut names, "Expr");
    let text = intern_name(&mut store, &mut names, "Text");
    let expr_ty = core::AuthoredTypeId(
        store
            .try_push(AuthoredNode::Type(AuthoredType::Base(expr)))
            .expect("Expr type"),
    );
    let text_ty = core::AuthoredTypeId(
        store
            .try_push(AuthoredNode::Type(AuthoredType::Base(text)))
            .expect("Text type"),
    );
    let list_ty = core::AuthoredTypeId(
        store
            .try_push(AuthoredNode::Type(AuthoredType::Collection {
                kind: CollectionKind::List,
                element: text_ty,
            }))
            .expect("List(Text) type"),
    );
    for (index, (label, constructor, shape)) in
        [("Leaf", 70, 0), ("Project", 9, 1), ("Pair", 81, 2), ("Pieces", 4, 3)]
            .into_iter()
            .enumerate()
    {
        let label = intern_name(&mut store, &mut names, label);
        let inputs = match shape {
            0 => vec![],
            1 => vec![("text", text_ty, CategoryId(1), false)],
            2 => vec![
                ("left", expr_ty, CategoryId(0), false),
                ("right", text_ty, CategoryId(1), false),
            ],
            _ => vec![("pieces", list_ty, CategoryId(1), true)],
        };
        let mut params = Vec::new();
        let mut source_syntax = Vec::new();
        let mut syntax = Vec::new();
        for (slot, ty, category, list) in &inputs {
            let parameter = intern_name(&mut store, &mut names, slot);
            params.push(core::AuthoredParamId(
                store
                    .try_push(AuthoredNode::Param(AuthoredParam::Simple {
                        name: parameter,
                        ty: *ty,
                    }))
                    .expect("plain source parameter"),
            ));
            source_syntax.push(AuthoredSyntax::Param(parameter));
            syntax.push(if *list {
                SyntaxItem::Separated {
                    source: Box::new(SyntaxItem::Collection {
                        slot: (*slot).into(),
                        key: None,
                        element: *category,
                        separator: String::new(),
                        kind: CollectionKind::List,
                        key_value_separator: None,
                        trailing_separator: false,
                    }),
                    separator: "::".into(),
                }
            } else {
                SyntaxItem::Category {
                    category: *category,
                    slot: (*slot).into(),
                }
            });
        }
        if shape != 1 {
            source_syntax.insert(0, AuthoredSyntax::Literal("keyword".into()));
        }
        let params = core::AuthoredParamsId(
            store
                .try_push(AuthoredNode::Params(params))
                .expect("source context"),
        );
        let source_syntax = core::AuthoredSyntaxId(
            store
                .try_push(AuthoredNode::Syntax(source_syntax))
                .expect("source syntax"),
        );
        let authored = core::AuthoredRuleId(
            store
                .try_push(AuthoredNode::Rule(AuthoredRule {
                    label,
                    category: expr,
                    source_body_present: SourceObservation::Known(false),
                    explicit_fold: SourceObservation::Known(false),
                    term_context: Some(params),
                    syntax_pattern: Some(source_syntax),
                    items: Vec::new(),
                }))
                .expect("authored constructor"),
        );
        grammar.productions.push(core::Production {
            id: core::ProductionId(index as u32),
            constructor: ConstructorId(constructor),
            label: name(&store, label).expect("source label").into(),
            result: CategoryId(0),
            authored: Some(authored),
            syntax,
            precedence: core::Precedence::default(),
            classification: core::ProductionClass::default(),
            reduction: index as u32,
            provenance: None,
        });
        grammar.reductions.push(core::ReductionPlan {
            output_category: CategoryId(0),
            constructor: ConstructorId(constructor),
            input_arity: inputs.len() as u16,
            fields: (0..inputs.len())
                .map(|input| FieldSource::Input(input as u16))
                .collect(),
            evaluation: None,
            evaluation_mode: None,
            tier: None,
        });
    }
    grammar.authored = Some(
        store
            .with_declarations(core::AuthoredDeclarations {
                categories: [(expr, None), (text, Some(NativeKind::Str))]
                    .into_iter()
                    .map(|(name, native)| core::AuthoredCategoryDeclaration {
                        name,
                        native,
                        collection: None,
                        data_observation: SourceObservation::Known(false),
                        byte_observation: SourceObservation::Known(false),
                        literal_observation: SourceObservation::Known(native.map(|_| {
                            core::LiteralNativeObservation::ExactNativeType(core::NativeType::Str)
                        })),
                        element_observation: SourceObservation::Known(None),
                    })
                    .collect(),
                tokens: Vec::new(),
                global_tokens: Vec::new(),
                modes: Vec::new(),
            })
            .expect("retained source header"),
    );
    grammar.authored_bindings = Some(core::AuthoredDeclarationBindings {
        categories: vec![CategoryId(0), CategoryId(1)],
        tokens: Vec::new(),
        modes: Vec::new(),
    });
    grammar
}

#[test]
fn roster_uses_source_occurrence_order_not_constructor_ids_or_wpda_coordinates() {
    let grammar = fixture();
    let roster = derive_roster(&grammar, &[2, 0, 1, 3], &[CategoryId(1), CategoryId(0)])
        .expect("simple original constructor observations");
    for (constructor, tag) in [(81, 0), (70, 1), (9, 2), (4, 3)] {
        assert_eq!(
            roster.constructors[&(CategoryId(0), ConstructorId(constructor))].local_tag,
            tag
        );
    }
    let text = &roster.categories[0];
    assert_eq!(text.category, CategoryId(1));
    assert!(!text.variable);
    assert_eq!(text.literal_tag, Some(0));
    assert!(!grammar.categories[1].admits_variables);
    let project = &roster.constructors[&(CategoryId(0), ConstructorId(9))];
    assert!(project.transparent);
    assert_eq!(
        project.fields,
        [SemanticField {
            category: CategoryId(1),
            kind: SemanticFieldKind::Term
        }]
    );
    let pair = &roster.constructors[&(CategoryId(0), ConstructorId(81))];
    assert!(!pair.transparent);
    assert_eq!(
        pair.fields,
        [
            SemanticField {
                category: CategoryId(0),
                kind: SemanticFieldKind::Term
            },
            SemanticField {
                category: CategoryId(1),
                kind: SemanticFieldKind::Term
            }
        ]
    );
    assert_eq!(
        roster.constructors[&(CategoryId(0), ConstructorId(4))].fields,
        [SemanticField {
            category: CategoryId(1),
            kind: SemanticFieldKind::OrderedList
        }]
    );
}

#[test]
fn roster_refuses_nonidentity_plans_mismatched_slots_and_ranked_transparency() {
    let categories = [CategoryId(0), CategoryId(1)];
    let occurrences = [0, 1, 2, 3];
    let mut reordered = fixture();
    reordered.reductions[2].fields.swap(0, 1);
    assert!(derive_roster(&reordered, &occurrences, &categories).is_none());
    let mut wrong_category = fixture();
    let SyntaxItem::Category { category, .. } = &mut wrong_category.productions[2].syntax[1] else {
        panic!("fixture term field")
    };
    *category = CategoryId(0);
    assert!(derive_roster(&wrong_category, &occurrences, &categories).is_none());
    let mut ranked = fixture();
    ranked.productions[1].precedence.binding_power = Some(10);
    assert!(derive_roster(&ranked, &occurrences, &categories).is_none());
    let mut nested = fixture();
    let inner = nested.productions[3].syntax.remove(0);
    nested.productions[3].syntax.push(SyntaxItem::Separated {
        source: Box::new(inner),
        separator: ",".into(),
    });
    assert!(derive_roster(&nested, &occurrences, &categories).is_none());
}

#[test]
fn roster_refuses_overflow_instead_of_truncating_original_local_tags() {
    let grammar = fixture();
    // 255 authored occurrences plus implicit Var exceeds the original bound.
    assert!(derive_roster(&grammar, &vec![0; 255], &[CategoryId(0), CategoryId(1)]).is_none());
}

#[test]
fn cross_category_duplicate_label_disables_only_the_key_profile() {
    let mut grammar = fixture();
    assert!(derive_roster(&grammar, &[0, 1, 2, 3], &[CategoryId(0), CategoryId(1)]).is_some());
    let store = grammar.authored.as_mut().expect("fixture source store");
    let leaf = grammar.productions[0]
        .authored
        .expect("Leaf source identity");
    let projection = grammar.productions[1]
        .authored
        .expect("Project source identity");
    let AuthoredNode::Rule(mut other) = store.get(leaf.0).expect("Leaf rule").clone() else {
        panic!("Leaf is a source rule");
    };
    let AuthoredNode::Rule(project) = store.get(projection.0).expect("Project rule") else {
        panic!("Project is a source rule");
    };
    // A nullary Text constructor has the same source label as the transparent
    // Expr projection. The original global label set couples these two arms.
    other.label = project.label;
    other.category = store
        .declarations()
        .expect("source declarations")
        .categories[1]
        .name;
    let other = core::AuthoredRuleId(
        store
            .try_push(AuthoredNode::Rule(other))
            .expect("second category source rule"),
    );
    let mut production = grammar.productions[0].clone();
    production.id = core::ProductionId(4);
    production.constructor = ConstructorId(99);
    production.label = "Project".into();
    production.result = CategoryId(1);
    production.reduction = 4;
    production.authored = Some(other);
    grammar.productions.push(production);
    let mut plan = grammar.reductions[0].clone();
    plan.output_category = CategoryId(1);
    plan.constructor = ConstructorId(99);
    grammar.reductions.push(plan);
    let productions = grammar.productions.clone();
    let reductions = grammar.reductions.clone();
    let authored = grammar.authored.clone();
    assert!(derive_roster(&grammar, &[0, 1, 2, 3, 4], &[CategoryId(0), CategoryId(1)]).is_none());
    assert_eq!(grammar.productions, productions, "all parser rows remain available");
    assert_eq!(grammar.reductions, reductions);
    assert_eq!(grammar.authored, authored);
}

fn replace_header(
    grammar: &mut core::GrammarCoreV1,
    change: impl FnOnce(&mut core::AuthoredDeclarations),
) {
    let store = grammar.authored.take().unwrap();
    let mut header = store.declarations().unwrap().clone();
    change(&mut header);
    let nodes = (0..store.len())
        .map(|index| store.get(index as u32).unwrap().clone())
        .collect();
    grammar.authored = Some(
        AuthoredRuleStore::from_nodes(nodes)
            .unwrap()
            .with_declarations(header)
            .unwrap(),
    );
}

fn add_scope(
    grammar: &mut core::GrammarCoreV1,
    optional: bool,
    multiple: bool,
    capture: bool,
    repeated: bool,
) {
    let store = grammar.authored.as_mut().unwrap();
    let core::AuthoredNode::Rule(mut rule) = store
        .get(grammar.productions[2].authored.unwrap().0)
        .unwrap()
        .clone()
    else {
        panic!()
    };
    let core::AuthoredNode::Params(params) =
        store.get(rule.term_context.unwrap().0).unwrap().clone()
    else {
        panic!()
    };
    let core::AuthoredNode::Param(core::AuthoredParam::Simple { name: body, ty: expr }) =
        store.get(params[0].0).unwrap().clone()
    else {
        panic!()
    };
    let core::AuthoredNode::Param(core::AuthoredParam::Simple { name: value, ty: text }) =
        store.get(params[1].0).unwrap().clone()
    else {
        panic!()
    };
    let binder = core::AuthoredNameId(
        store
            .try_push(AuthoredNode::Name(core::AuthoredName {
                spelling: "scope_binder".into(),
                equality_class: store.len() as u32,
            }))
            .unwrap(),
    );
    let arrow = core::AuthoredTypeId(
        store
            .try_push(AuthoredNode::Type(AuthoredType::Arrow { domain: text, codomain: expr }))
            .unwrap(),
    );
    let scope = core::AuthoredParamId(
        store
            .try_push(AuthoredNode::Param(if multiple {
                AuthoredParam::MultiAbstraction { binder, body, ty: arrow }
            } else {
                AuthoredParam::Abstraction { binder, body, ty: arrow }
            }))
            .unwrap(),
    );
    let mut context = vec![params[1], scope];
    if optional {
        let inner =
            core::AuthoredParamsId(store.try_push(AuthoredNode::Params(vec![scope])).unwrap());
        let outer = core::AuthoredParamId(
            store
                .try_push(AuthoredNode::Param(AuthoredParam::Optional { params: inner }))
                .unwrap(),
        );
        context[1] = outer;
    }
    rule.term_context =
        Some(core::AuthoredParamsId(store.try_push(AuthoredNode::Params(context)).unwrap()));
    let mut syntax = vec![AuthoredSyntax::Param(value)];
    if repeated {
        syntax.push(AuthoredSyntax::Param(value));
    }
    if capture {
        syntax.push(AuthoredSyntax::TokenKind { name: value, bind: Some(value) });
        syntax.push(AuthoredSyntax::GuestBody {
            open: binder,
            close: value,
            bind: body,
            kind: core::AuthoredDelimitedRegionKind::Flt,
        });
    }
    if optional {
        let inner = core::AuthoredSyntaxId(
            store
                .try_push(AuthoredNode::Syntax(vec![AuthoredSyntax::Param(body)]))
                .unwrap(),
        );
        let opt = core::AuthoredOperationId(
            store
                .try_push(AuthoredNode::Operation(core::AuthoredOperation::Opt { inner }))
                .unwrap(),
        );
        syntax.push(AuthoredSyntax::Op(opt));
    } else {
        syntax.push(AuthoredSyntax::Param(body));
    }
    rule.syntax_pattern =
        Some(core::AuthoredSyntaxId(store.try_push(AuthoredNode::Syntax(syntax)).unwrap()));
    grammar.productions[2].authored =
        Some(core::AuthoredRuleId(store.try_push(AuthoredNode::Rule(rule)).unwrap()));
}

fn fixture_with_dense_constructors() -> core::GrammarCoreV1 {
    let mut grammar = fixture();
    for (production, constructor) in grammar.productions.iter_mut().zip([2, 1, 3, 0]) {
        production.constructor = ConstructorId(constructor);
        grammar.reductions[production.reduction as usize].constructor = ConstructorId(constructor);
    }
    grammar
}

fn source_output(
    grammar: &core::GrammarCoreV1,
    occurrences: &[usize],
) -> (AuthoredRuleStore, Vec<Vec<AuthoredRulePayload>>, Vec<CategoryId>) {
    grammar
        .validate()
        .expect("source synthesis fixture is valid");
    let output = crate::wpda_rule_analysis::authored_synthesis::derive_authored_rules(
        grammar,
        occurrences,
        |_| Ok::<_, Infallible>(()),
    )
    .unwrap();
    let categories = output
        .categories
        .iter()
        .map(|name| {
            grammar
                .categories
                .iter()
                .find(|category| category.name == *name)
                .unwrap()
                .id
        })
        .collect();
    (output.store, output.per_category, categories)
}

proptest::proptest! {
    #![proptest_config(proptest::test_runner::Config::with_cases(64))]

    #[test]
    fn generated_source_roster_preserves_macro_tag_order(
        offset in 0usize..4,
        reverse_domains in proptest::bool::ANY,
        text_variables in proptest::bool::ANY,
        data_text in proptest::bool::ANY,
        has_scope in proptest::bool::ANY,
    ) {
        let mut grammar = fixture_with_dense_constructors();
        grammar.categories[1].admits_variables = text_variables && !data_text;
        replace_header(&mut grammar, |header| {
            header.categories[1].data_observation = SourceObservation::Known(data_text);
            if reverse_domains { header.categories.reverse(); }
        });
        if reverse_domains { grammar.authored_bindings.as_mut().unwrap().categories.reverse(); }
        if has_scope { add_scope(&mut grammar, false, false, false, false); }
        let mut occurrences = vec![0, 1, 2, 3];
        occurrences.rotate_left(offset);
        let (store, rows, categories) = source_output(&grammar, &occurrences);
        let roster = derive_roster_in(&grammar, &occurrences, &categories, Some((&store, &rows))).unwrap();
        let header = grammar.authored.as_ref().unwrap().declarations().unwrap();
        let bindings = &grammar.authored_bindings.as_ref().unwrap().categories;
        let policy = header.categories.iter().zip(bindings).map(|(declaration, &category)| {
            let SourceObservation::Known(data) = declaration.data_observation else { panic!() };
            let original = mettail_ast::language::LangType {
                name: syn::parse_str(name(grammar.authored.as_ref().unwrap(), declaration.name).unwrap()).unwrap(),
                role: if data { mettail_ast::language::CategoryRole::Data } else { mettail_ast::language::CategoryRole::Object },
                admits_variables: grammar.categories[category.0 as usize].admits_variables,
                native_type: None,
                collection_kind: None,
            };
            (category, original.admits_variables(), data)
        }).collect::<Vec<_>>();
        let domains = policy.iter().filter(|(_, permits, _)| *permits).map(|(category, _, _)| *category).collect::<Vec<_>>();
        for (engine_category, category_rows) in rows.iter().enumerate() {
            let home = categories[engine_category];
            let (_, variables, data) = policy.iter().find(|(category, _, _)| *category == home).unwrap();
            proptest::prop_assert_eq!(roster.categories[engine_category].variable, *variables);
            let authored_count = if home == CategoryId(0) { 4 } else { 0 };
            let literal_count = usize::from(home == CategoryId(1));
            let hol_start = authored_count + usize::from(*variables) + literal_count;
            if home == CategoryId(1) { proptest::prop_assert_eq!(roster.categories[engine_category].literal_tag, Some(u8::from(*variables))); }
            for (engine_rule, payload) in category_rows.iter().enumerate() {
                let row = &roster.source_rules[&(engine_category as u16, engine_rule as u16)];
                match payload.origin {
                    AuthoredRuleOrigin::User { roster_index, .. } => proptest::prop_assert_eq!(usize::from(row.local_tag), roster_index),
                    AuthoredRuleOrigin::Synthetic => {
                        let expected = match payload.synthetic_role.unwrap() {
                            SyntheticRole::Variable => authored_count,
                            SyntheticRole::Literal => authored_count + usize::from(*variables),
                            SyntheticRole::Lam => hol_start + 4 * domains.iter().position(|category| *category == home).unwrap(),
                            SyntheticRole::MLam => hol_start + 4 * domains.iter().position(|category| *category == home).unwrap() + 1,
                            SyntheticRole::Apply | SyntheticRole::MApply => {
                                let AuthoredNode::Rule(selected) = store.get(payload.rule.0).unwrap() else { panic!() };
                                let AuthoredNode::Params(params) = store.get(selected.term_context.unwrap().0).unwrap() else { panic!() };
                                let AuthoredNode::Param(AuthoredParam::Simple { ty, .. }) = store.get(params[1].0).unwrap() else { panic!() };
                                let (domain_name, expected_kind) = match store.get(ty.0).unwrap() {
                                    AuthoredNode::Type(AuthoredType::Base(domain)) => (*domain, None),
                                    AuthoredNode::Type(AuthoredType::Collection { kind, element }) => {
                                        let AuthoredNode::Type(AuthoredType::Base(domain)) = store.get(element.0).unwrap() else { panic!() };
                                        (*domain, Some(*kind))
                                    },
                                    _ => panic!(),
                                };
                                let domain = grammar.categories.iter().find(|category| category.name == name(&store, domain_name).unwrap()).unwrap().id;
                                let expected_field = match expected_kind {
                                    None => SourceSemanticFieldKind::Term(domain),
                                    Some(kind) => SourceSemanticFieldKind::Collection { category: domain, kind },
                                };
                                proptest::prop_assert_eq!(row.fields[1], SourceSemanticField { kind: expected_field, optional: false }, "the field retains the selected source type");
                                hol_start + 4 * domains.iter().position(|category| *category == domain).unwrap() + if payload.synthetic_role == Some(SyntheticRole::Apply) { 2 } else { 3 }
                            },
                            SyntheticRole::Collection => panic!(),
                        };
                        proptest::prop_assert_eq!(usize::from(row.local_tag), expected);
                        if matches!(payload.synthetic_role, Some(SyntheticRole::Lam | SyntheticRole::MLam | SyntheticRole::Apply | SyntheticRole::MApply)) { proptest::prop_assert!(!data); }
                    },
                }
            }
        }
    }

    #[test]
    fn generated_source_roster_retains_selected_field_shapes(
        optional in proptest::bool::ANY,
        multiple in proptest::bool::ANY,
        capture in proptest::bool::ANY,
        repeated in proptest::bool::ANY,
    ) {
        let mut grammar = fixture();
        add_scope(&mut grammar, optional, multiple, capture, repeated);
        let store = grammar.authored.as_ref().unwrap();
        let reader = AuthoredRuleReader::new(store).unwrap();
        let AuthoredNode::Rule(rule) = store.get(grammar.productions[2].authored.unwrap().0).unwrap() else { panic!() };
        let categories = BTreeMap::from([("Expr", CategoryId(0)), ("Text", CategoryId(1))]);
        let actual = source_fields(store, &reader, rule, &categories).unwrap();
        let mut expected = vec![SourceSemanticField { kind: SourceSemanticFieldKind::Term(CategoryId(1)), optional: false }];
        if repeated { expected.push(expected[0]); }
        if capture {
            expected.push(SourceSemanticField { kind: SourceSemanticFieldKind::Text, optional: false });
            expected.push(SourceSemanticField { kind: SourceSemanticFieldKind::GuestBody, optional: false });
        }
        expected.push(SourceSemanticField { kind: SourceSemanticFieldKind::Scope { domain: CategoryId(1), body: CategoryId(0), multiple }, optional });
        proptest::prop_assert_eq!(actual, expected);
    }

    #[test]
    fn generated_source_roster_rejects_role_context_mismatch(offset in 0usize..4, wrong_role in 0usize..3) {
        let mut grammar = fixture_with_dense_constructors();
        add_scope(&mut grammar, false, false, false, false);
        let mut occurrences = vec![0, 1, 2, 3];
        occurrences.rotate_left(offset);
        let (store, mut rows, categories) = source_output(&grammar, &occurrences);
        proptest::prop_assert!(derive_roster_in(&grammar, &occurrences, &categories, Some((&store, &rows))).is_some());
        let payload = rows.iter_mut().flatten().find(|payload| payload.synthetic_role == Some(SyntheticRole::Lam)).unwrap();
        payload.synthetic_role = Some([SyntheticRole::Apply, SyntheticRole::MApply, SyntheticRole::Literal][wrong_role]);
        proptest::prop_assert!(derive_roster_in(&grammar, &occurrences, &categories, Some((&store, &rows))).is_none());
        let mut fresh = fixture();
        let source = fresh.authored.as_mut().unwrap();
        let mut rule = match source.get(fresh.productions[0].authored.unwrap().0).unwrap() { AuthoredNode::Rule(rule) => rule.clone(), _ => panic!() };
        let unknown = core::AuthoredNameId(source.try_push(AuthoredNode::Name(core::AuthoredName { spelling: format!("Absent{offset}"), equality_class: source.len() as u32 })).unwrap());
        rule.term_context = None;
        rule.syntax_pattern = None;
        rule.items = vec![AuthoredLegacyItem::NonTerminal { ident: unknown, kind: NonTerminalKind::Category }];
        let reader = AuthoredRuleReader::new(source).unwrap();
        let categories = BTreeMap::from([("Expr", CategoryId(0)), ("Text", CategoryId(1))]);
        proptest::prop_assert!(source_fields(source, &reader, &rule, &categories).is_none());
    }
}

proptest::proptest! {
    #![proptest_config(proptest::test_runner::Config::with_cases(64))]

    #[test]
    fn generated_selected_layouts_match_original_variant_policy(
        offset in 0usize..4,
        reverse_domains in proptest::bool::ANY,
        text_variables in proptest::bool::ANY,
        data_text in proptest::bool::ANY,
        has_scope in proptest::bool::ANY,
    ) {
        use proptest::prelude::*;
        let mut grammar = fixture_with_dense_constructors();
        grammar.categories[1].admits_variables = text_variables && !data_text;
        replace_header(&mut grammar, |header| {
            header.categories[1].data_observation = SourceObservation::Known(data_text);
            if reverse_domains { header.categories.reverse(); }
        });
        if reverse_domains { grammar.authored_bindings.as_mut().unwrap().categories.reverse(); }
        if has_scope { add_scope(&mut grammar, false, false, false, false); }
        let mut occurrences = vec![0, 1, 2, 3];
        occurrences.rotate_left(offset);
        let synthesis = crate::wpda_rule_analysis::authored_synthesis::derive_authored_rules(
            &grammar, &occurrences, |_| Ok::<_, Infallible>(()),
        ).unwrap();
        let roster = derive_from_synthesis(&grammar, &occurrences, &synthesis).unwrap();
        let store = grammar.authored.as_ref().unwrap();
        let header = store.declarations().unwrap();
        let bindings = &grammar.authored_bindings.as_ref().unwrap().categories;
        let policy = header.categories.iter().zip(bindings).map(|(declaration, &category)| {
            let SourceObservation::Known(data) = declaration.data_observation else { panic!() };
            let original = mettail_ast::language::LangType {
                name: syn::parse_str(name(store, declaration.name).unwrap()).unwrap(),
                role: if data { mettail_ast::language::CategoryRole::Data } else { mettail_ast::language::CategoryRole::Object },
                admits_variables: grammar.categories[category.0 as usize].admits_variables,
                native_type: None,
                collection_kind: None,
            };
            (category, original.admits_variables(), data)
        }).collect::<Vec<_>>();
        let domains = policy.iter().filter(|(_, variables, _)| *variables)
            .map(|(category, _, _)| *category).collect::<Vec<_>>();
        prop_assert_eq!(roster.variants.len(), roster.categories.len());
        for (category_index, category) in roster.categories.iter().enumerate() {
            let (_, variables, data) = policy.iter().find(|(id, _, _)| *id == category.category).unwrap();
            let mut expected = occurrences.iter().enumerate()
                .filter(|(_, production)| grammar.productions[**production].result == category.category)
                .map(|(occurrence, _)| SourceSemanticVariant::Authored { occurrence, role: None })
                .collect::<Vec<_>>();
            if *variables { expected.push(SourceSemanticVariant::Var); }
            if category.native.is_some() { expected.push(SourceSemanticVariant::Literal); }
            if has_scope && !data {
                for &domain in &domains {
                    expected.extend([
                        SourceSemanticVariant::Lam(domain), SourceSemanticVariant::MLam(domain),
                        SourceSemanticVariant::Apply(domain), SourceSemanticVariant::MApply(domain),
                    ]);
                }
            }
            prop_assert_eq!(&roster.variants[category_index], &expected);
            for ((engine_category, _), row) in &roster.source_rules {
                if usize::from(*engine_category) == category_index {
                    prop_assert!(usize::from(row.local_tag) < expected.len());
                }
            }
            for (tag, variant) in expected.iter().enumerate() {
                if let SourceSemanticVariant::MLam(domain) = variant {
                    prop_assert_eq!(roster.source_rules.iter().any(|((engine_category, _), row)|
                        usize::from(*engine_category) == category_index && usize::from(row.local_tag) == tag),
                        *domain == category.category);
                }
            }
        }
        let categories = authored_synthesis_categories(&grammar, &synthesis).unwrap();
        if !has_scope {
            prop_assert!(derive_roster(&grammar, &occurrences, &categories).is_some());
        }
        for copies in 1usize..=3 {
            let mut repeated = occurrences.clone();
            repeated.extend(std::iter::repeat_n(0, copies - 1));
            repeated.rotate_left(offset);
            let repeated_synthesis = crate::wpda_rule_analysis::authored_synthesis::derive_authored_rules(
                &grammar, &repeated, |_| Ok::<_, Infallible>(()),
            ).unwrap();
            let repeated_roster = derive_from_synthesis(&grammar, &repeated, &repeated_synthesis).unwrap();
            let duplicate = &grammar.productions[0];
            prop_assert_eq!(repeated_roster.constructors.contains_key(&(duplicate.result, duplicate.constructor)), copies == 1);
            prop_assert_eq!(repeated_roster.source_rules.len(), roster.source_rules.len() + copies - 1);
            if copies > 1 {
                prop_assert!(derive_roster(&grammar, &repeated, &categories).is_none());
            }
            for (engine_category, payloads) in repeated_synthesis.per_category.iter().enumerate() {
                let category = categories[engine_category];
                let expected = repeated.iter().enumerate()
                    .filter(|(_, index)| grammar.productions[**index].result == category)
                    .map(|(occurrence, _)| SourceSemanticVariant::Authored { occurrence, role: None })
                    .collect::<Vec<_>>();
                prop_assert_eq!(&repeated_roster.variants[engine_category][..expected.len()], expected.as_slice());
                for (engine_rule, payload) in payloads.iter().enumerate() {
                    let AuthoredRuleOrigin::User { roster_index, production_index } = payload.origin else { continue; };
                    prop_assert_eq!(repeated[roster_index], production_index);
                    let original_rule = synthesis.per_category[engine_category].iter().position(|original|
                        matches!(original.origin, AuthoredRuleOrigin::User { production_index: found, .. } if found == production_index)
                    ).unwrap();
                    let original = &roster.source_rules[&(engine_category as u16, original_rule as u16)];
                    let current = &repeated_roster.source_rules[&(engine_category as u16, engine_rule as u16)];
                    let tag = expected.iter().position(|variant|
                        matches!(variant, SourceSemanticVariant::Authored { occurrence, .. } if *occurrence == roster_index)
                    ).unwrap();
                    prop_assert_eq!(usize::from(current.local_tag), tag);
                    prop_assert_eq!(&current.fields, &original.fields);
                    prop_assert_eq!(current.transparent, original.transparent);
                    let production = &grammar.productions[production_index];
                    let key = (production.result, production.constructor);
                    if production_index != 0 || copies == 1 {
                        match roster.constructors.get(&key) {
                            Some(original) => {
                                let flat = repeated_roster.constructors.get(&key).unwrap();
                                prop_assert_eq!(flat.local_tag, current.local_tag);
                                prop_assert_eq!(flat.transparent, original.transparent);
                                prop_assert_eq!(&flat.fields, &original.fields);
                            },
                            None => prop_assert!(!repeated_roster.constructors.contains_key(&key)),
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn synthetic_collection_roster_preserves_exact_declared_pair() {
    for heterogeneous in [false, true] {
        let mut grammar = fixture_with_dense_constructors();
        let mut store = grammar.authored.take().unwrap();
        let mut header = store.declarations().unwrap().clone();
        let key = header.categories[0].name;
        let table = core::AuthoredNameId(
            store
                .try_push(AuthoredNode::Name(core::AuthoredName {
                    spelling: "Table".into(),
                    equality_class: store.len() as u32,
                }))
                .unwrap(),
        );
        header.categories.push(core::AuthoredCategoryDeclaration {
            name: table,
            native: Some(NativeKind::Other),
            collection: Some(core::AuthoredCollectionDeclaration {
                kind: CollectionKind::Map,
                open: Some("[m".into()),
                close: Some("]".into()),
                separator: Some(",".into()),
                key_value_separator: Some(":".into()),
            }),
            data_observation: SourceObservation::Known(false),
            byte_observation: SourceObservation::Known(false),
            literal_observation: SourceObservation::Known(Some(
                core::LiteralNativeObservation::CanonicalCollection(CollectionKind::Map),
            )),
            element_observation: SourceObservation::Known(Some(key)),
        });
        let nodes = (0..store.len())
            .map(|index| store.get(index as u32).unwrap().clone())
            .collect();
        grammar.authored = Some(
            AuthoredRuleStore::from_nodes(nodes)
                .unwrap()
                .with_declarations(header)
                .unwrap(),
        );
        grammar.categories.push(core::Category {
            id: CategoryId(2),
            name: "Table".into(),
            carrier: core::Carrier::Collection(core::CollectionCarrier {
                kind: CollectionKind::Map,
                key: "Expr".into(),
                value: Some(if heterogeneous { "Text" } else { "Expr" }.into()),
            }),
            primary: false,
            admits_variables: false,
            scalar: None,
        });
        grammar
            .authored_bindings
            .as_mut()
            .unwrap()
            .categories
            .push(CategoryId(2));
        let occurrences = [0, 1, 2, 3];
        let (store, rows, categories) = source_output(&grammar, &occurrences);
        let reader = AuthoredRuleReader::new(&store).unwrap();
        let names = grammar
            .categories
            .iter()
            .map(|category| (category.name.as_str(), category.id))
            .collect::<BTreeMap<_, _>>();
        let engine_category = categories
            .iter()
            .position(|category| *category == CategoryId(2))
            .unwrap();
        let (engine_rule, payload) = rows[engine_category]
            .iter()
            .enumerate()
            .find(|(_, payload)| payload.synthetic_role == Some(SyntheticRole::Collection))
            .unwrap();
        let expected = vec![SourceSemanticField {
            kind: SourceSemanticFieldKind::Collection {
                category: CategoryId(0),
                kind: CollectionKind::Map,
            },
            optional: false,
        }];
        let roster =
            derive_roster_in(&grammar, &occurrences, &categories, Some((&store, &rows))).unwrap();
        let selected = &roster.source_rules[&(engine_category as u16, engine_rule as u16)];
        assert_eq!(selected.local_tag, 0);
        assert_eq!(selected.fields, expected);
        assert_eq!(
            synthetic_action_fields(&grammar, &store, &reader, *payload, CategoryId(2), &names),
            Some(expected),
        );
        let AuthoredNode::Rule(rule) = store.get(payload.rule.0).unwrap() else {
            unreachable!()
        };
        if heterogeneous {
            assert!(source_fields(&store, &reader, rule, &names).is_none());
        }
        for changed_role in [SyntheticRole::Variable, SyntheticRole::Literal] {
            let mut changed = *payload;
            changed.synthetic_role = Some(changed_role);
            assert!(synthetic_action_fields(
                &grammar,
                &store,
                &reader,
                changed,
                CategoryId(2),
                &names,
            )
            .is_none());
        }
        let mut authored = *payload;
        authored.origin = AuthoredRuleOrigin::User { roster_index: 0, production_index: 0 };
        assert!(synthetic_action_fields(
            &grammar,
            &store,
            &reader,
            authored,
            CategoryId(2),
            &names,
        )
        .is_none());
        assert!(synthetic_action_fields(
            &grammar,
            &store,
            &reader,
            *payload,
            CategoryId(0),
            &names,
        )
        .is_none());
        for mutation in 0..4 {
            let mut changed = grammar.clone();
            let core::Carrier::Collection(carrier) = &mut changed.categories[2].carrier else {
                unreachable!()
            };
            match mutation {
                0 => carrier.key = "Text".into(),
                1 => carrier.value = Some(if heterogeneous { "Expr" } else { "Text" }.into()),
                2 => carrier.value = None,
                _ => carrier.kind = CollectionKind::Bag,
            }
            assert!(synthetic_action_fields(
                &changed,
                &store,
                &reader,
                *payload,
                CategoryId(2),
                &names,
            )
            .is_none());
        }
    }
}
