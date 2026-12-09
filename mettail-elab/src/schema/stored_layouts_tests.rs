use super::{core, RhoValue};
use crate::canonical::{prepare_source_stored_layouts, value_to_language_core};
use crate::core_value::{language_core_to_value, LANGUAGE_CORE_VALUE_SCHEMA_V8};
use proptest::prelude::*;

fn s(value: &str) -> RhoValue {
    RhoValue::String(value.into())
}
fn l(values: impl IntoIterator<Item = RhoValue>) -> RhoValue {
    RhoValue::List(values.into_iter().collect())
}
fn m(values: impl IntoIterator<Item = (&'static str, RhoValue)>) -> RhoValue {
    RhoValue::Map(
        values
            .into_iter()
            .map(|(key, value)| (key.into(), value))
            .collect(),
    )
}
fn tag(name: &str, values: impl IntoIterator<Item = RhoValue>) -> RhoValue {
    l(std::iter::once(s(name)).chain(values))
}
fn atom(label: &str, category: &str, text: &str) -> RhoValue {
    m([
        ("label", s(label)),
        ("category", s(category)),
        ("context", l([])),
        ("syntax", l([tag("lit", [s(text)])])),
    ])
}

fn fixture(
    seed: u16,
    optional: bool,
    multiple: bool,
    capture: bool,
    repeats: usize,
    function_argument: bool,
) -> RhoValue {
    let home = format!("Expr{seed}");
    let domain = format!("Name{seed}");
    let arrow = tag("arrow", [s(&domain), s(&home)]);
    let mut params = vec![
        tag(if multiple { "binders" } else { "binder" }, [s("x"), s("body"), arrow.clone()]),
        tag("param", [s("right"), if function_argument { arrow } else { s(&home) }]),
    ];
    let mut syntax = vec![
        tag("lit", [s("scope(")]),
        if multiple {
            tag("sep", [s("x"), s(",")])
        } else {
            s("x")
        },
        tag("lit", [s(")")]),
        s("body"),
    ];
    for _ in 0..repeats {
        syntax.extend([tag("lit", [s(";")]), s("right")]);
    }
    if capture {
        syntax.push(tag("tok", [s("Word"), RhoValue::Nil]));
    }
    if optional {
        params = vec![tag("optional", [l(params)])];
        syntax = vec![tag("opt", [l(syntax)])];
    }
    syntax.insert(0, tag("lit", [s("holder")]));
    m([
        ("mettail", s("language/3")),
        ("name", s("StoredLayouts")),
        ("types", l([s(&home), s(&domain)])),
        ("tokens", l([m([("name", s("Word")), ("pattern", s("[A-Z]+"))])])),
        (
            "terms",
            l([
                atom("Atom", &home, "a"),
                atom("NameAtom", &domain, "n"),
                m([
                    ("label", s("Holder")),
                    ("category", s(&home)),
                    ("context", l(params)),
                    ("syntax", l(syntax)),
                ]),
            ]),
        ),
    ])
}

fn bnf_fixture(seed: u16, collection: usize) -> RhoValue {
    let home = format!("Expr{seed}");
    let domain = format!("Name{seed}");
    let kind = ["list", "bag", "set", "map", "pathmap"][collection];
    m([
        ("mettail", s("language/3")),
        ("name", s("LegacyLayouts")),
        ("types", l([s(&home), s(&domain)])),
        (
            "terms",
            l([
                atom("Atom", &home, "a"),
                atom("NameAtom", &domain, "n"),
                m([
                    ("label", s("Holder")),
                    ("category", s(&home)),
                    (
                        "items",
                        l([
                            tag("lit", [s("legacy")]),
                            tag("nt", [s(&home)]),
                            tag("coll", [s(kind), s(&domain), s(","), s("["), s("]")]),
                        ]),
                    ),
                ]),
                m([
                    ("label", s("LegacyScope")),
                    ("category", s(&home)),
                    (
                        "items",
                        l([
                            tag("lit", [s("bind")]),
                            tag("bind", [s(&domain)]),
                            tag("nt", [s(&home)]),
                        ]),
                    ),
                ]),
            ]),
        ),
    ])
}

fn ident_fixture(seed: u16) -> RhoValue {
    let home = format!("Expr{seed}");
    m([
        ("mettail", s("language/3")),
        ("name", s("IdentLayouts")),
        (
            "types",
            l([
                s(&home),
                m([("name", s("Ident")), ("admits_variables", RhoValue::Boolean(false))]),
            ]),
        ),
        (
            "terms",
            l([
                atom("Atom", &home, "a"),
                m([
                    ("label", s("Holder")),
                    ("category", s(&home)),
                    ("context", l([tag("param", [s("name"), s("Ident")])])),
                    ("syntax", l([tag("lit", [s("named")]), s("name")])),
                ]),
            ]),
        ),
    ])
}

fn with_native_collections(value: &mut RhoValue, seed: u16, heterogeneous_authored_map: bool) {
    let key = format!("Name{seed}");
    let value_name = format!("Expr{seed}");
    let RhoValue::Map(values) = value else {
        unreachable!()
    };
    let RhoValue::List(types) = values.get_mut("types").unwrap() else {
        unreachable!()
    };
    for (index, (carrier, kind)) in [
        ("vec", "list"),
        ("bag", "bag"),
        ("set", "set"),
        ("map", "map"),
        ("pathmap", "pathmap"),
    ]
    .into_iter()
    .enumerate()
    {
        let mut args = vec![s(&key)];
        if index >= 3 {
            args.push(s(&value_name));
        }
        types.push(m([
            ("name", s(&format!("Collection{index}"))),
            ("carrier", tag(carrier, args)),
            ("admits_variables", RhoValue::Boolean(false)),
            (
                "collection",
                m([
                    ("kind", s(kind)),
                    ("open", s(&format!("[{index}"))),
                    ("close", s("]")),
                    ("sep", s(",")),
                    ("key_val_sep", s(":")),
                ]),
            ),
        ]));
    }
    let RhoValue::List(terms) = values.get_mut("terms").unwrap() else {
        unreachable!()
    };
    terms.push(m([
        ("label", s("TypedMap")),
        ("category", s(&value_name)),
        (
            "context",
            l([tag(
                "param",
                [
                    s("entries"),
                    tag(
                        "map",
                        [
                            s(if heterogeneous_authored_map {
                                &key
                            } else {
                                &value_name
                            }),
                            s(&value_name),
                        ],
                    ),
                ],
            )]),
        ),
        ("syntax", l([tag("lit", [s("typedmap")]), tag("sep", [s("entries"), s(",")])])),
    ]));
}

fn collection_sort(
    language: &core::LanguageCoreV1,
    sort: &str,
    expected: core::CollectionKind,
    key_name: &str,
    value: Option<&str>,
) -> bool {
    let Some(sort) = language.theory.sorts.iter().find(|row| row.name == sort) else {
        return false;
    };
    let core::TheorySortKindV1::Collection { kind, key, element } = &sort.kind else {
        return false;
    };
    if *kind != expected {
        return false;
    }
    match value {
        Some(value) => key.as_deref() == Some(key_name) && language.theory.sorts.iter().any(|row| &row.name == element && matches!(&row.kind, core::TheorySortKindV1::Product { factors } if factors == &[key_name.to_owned(), value.to_owned()])),
        None => key.is_none() && element == key_name,
    }
}

fn prepare(value: &RhoValue, extra_occurrences: usize, reverse: bool) -> core::LanguageCoreV1 {
    let mut language = value_to_language_core(value).expect("primary declaration lowers");
    assert!(!language.theory.stored_layouts.is_empty());
    language.theory.stored_layouts.clear();
    let holder = language
        .grammar
        .productions
        .iter()
        .find(|production| production.label == "Holder")
        .unwrap()
        .id;
    let occurrences = language.grammar.wpda_original_occurrences.as_mut().unwrap();
    occurrences.extend(std::iter::repeat_n(holder, extra_occurrences));
    if reverse {
        occurrences.reverse();
    }
    language
        .validate()
        .expect("original occurrence roster remains valid");
    prepare_source_stored_layouts(&mut language).expect("original source table prepares");
    language
}

fn category(language: &core::LanguageCoreV1, name: &str) -> core::CategoryId {
    language
        .grammar
        .categories
        .iter()
        .find(|category| category.name == name)
        .unwrap()
        .id
}

fn holder(row: &core::StoredLayout<String, String>) -> bool {
    matches!(&row.origin, core::StoredLayoutOrigin::Authored { constructor, .. } if constructor == "Holder")
}

fn function(
    language: &core::LanguageCoreV1,
    name: &str,
    domain: &str,
    codomain: &str,
    multiple: bool,
) -> bool {
    language.theory.sorts.iter().any(|sort| sort.name == name && matches!(&sort.kind, core::TheorySortKindV1::Function { domain: actual, codomain: result, multiple: many } if actual == domain && result == codomain && *many == multiple))
}

fn rejected(language: &core::LanguageCoreV1) -> bool {
    language.validate().is_err() && language_core_to_value(language).is_err()
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn generated_source_stored_layouts_preserve_nominal_fields(
        seed in any::<u16>(), optional in any::<bool>(), multiple in any::<bool>(),
        capture in any::<bool>(), repeats in 1usize..4, extra in 0usize..3,
        reverse in any::<bool>(), function_argument in any::<bool>(), collection in 0usize..5,
    ) {
        use core::SourceSemanticFieldKind as K;
        let value = fixture(seed, optional, multiple, capture, repeats, function_argument);
        let language = prepare(&value, extra, reverse);
        let home_name = format!("Expr{seed}");
        let domain_name = format!("Name{seed}");
        let home = category(&language, &home_name);
        let domain = category(&language, &domain_name);
        let scope = K::Scope { domain, body: home, multiple };
        let mut expected = vec![K::Term(home); repeats];
        if capture { expected.push(K::Text); }
        if optional { expected.insert(0, scope); } else { expected.push(scope); }
        let rows = language.theory.stored_layouts.iter().filter(|row| holder(row)).collect::<Vec<_>>();
        prop_assert_eq!(rows.len(), extra + 1);
        for row in rows {
            prop_assert_eq!(row.fields.iter().map(|field| field.shape.kind).collect::<Vec<_>>(), expected.clone());
            prop_assert_eq!(&row.result_sort, &home_name);
            let core::StoredLayoutOrigin::Authored { occurrence, production, rule, .. } = row.origin else { unreachable!() };
            prop_assert_eq!(language.grammar.wpda_original_occurrences.as_ref().unwrap()[occurrence as usize], production);
            prop_assert_eq!(language.grammar.productions[production.0 as usize].authored, Some(rule));
            let production_row = &language.grammar.productions[production.0 as usize];
            let mut raw_slots = vec!["x", "body"];
            raw_slots.extend(std::iter::repeat_n("right", repeats));
            if capture { raw_slots.push("__tok_Word"); }
            prop_assert_eq!(super::collect_core_slots(&production_row.syntax), raw_slots.clone());
            let reduction = &language.grammar.reductions[production_row.reduction as usize];
            prop_assert_eq!(usize::from(reduction.input_arity), raw_slots.len());
            prop_assert_eq!(&reduction.fields, &(0..raw_slots.len()).map(|index| core::FieldSource::Input(index as u16)).collect::<Vec<_>>());
            prop_assert!(row.engine.is_some());
            for (slot, field) in row.fields.iter().enumerate() {
                prop_assert_eq!(field.slot as usize, slot);
                prop_assert_eq!(field.shape.optional, optional);
                match field.shape.kind {
                    K::Scope { .. } => {
                        prop_assert_eq!(field.argument_ordinal, Some(0));
                        prop_assert!(function(&language, field.nominal_sort.as_deref().unwrap(), &domain_name, &home_name, multiple));
                    },
                    K::Term(_) => {
                        prop_assert_eq!(field.argument_ordinal, Some(1));
                        if function_argument { prop_assert!(function(&language, field.nominal_sort.as_deref().unwrap(), &domain_name, &home_name, false)); }
                        else { prop_assert_eq!(field.nominal_sort.as_deref(), Some(home_name.as_str())); }
                    },
                    K::Text => { prop_assert_eq!(&field.nominal_sort, &None); prop_assert_eq!(field.argument_ordinal, None); },
                    _ => prop_assert!(false, "unexpected selected field"),
                }
            }
        }
        let legacy = prepare(&bnf_fixture(seed, collection), extra, reverse);
        let kind = [core::CollectionKind::List, core::CollectionKind::Bag, core::CollectionKind::Set, core::CollectionKind::Map, core::CollectionKind::PathMap][collection];
        let legacy_home = category(&legacy, &home_name);
        let legacy_domain = category(&legacy, &domain_name);
        for row in legacy.theory.stored_layouts.iter().filter(|row| holder(row)) {
            prop_assert_eq!(row.fields.iter().map(|field| field.shape.kind).collect::<Vec<_>>(), vec![K::Term(legacy_home), K::Collection { category: legacy_domain, kind }]);
            prop_assert!(row.fields.iter().all(|field| field.argument_ordinal.is_none() && !field.shape.optional));
            prop_assert_eq!(row.fields[0].nominal_sort.as_deref(), Some(home_name.as_str()));
            prop_assert!(collection_sort(&legacy, row.fields[1].nominal_sort.as_deref().unwrap(), kind, &domain_name, (collection >= 3).then_some(domain_name.as_str())));
            let core::StoredLayoutOrigin::Authored { occurrence, production, rule, .. } = row.origin else { unreachable!() };
            prop_assert_eq!(legacy.grammar.wpda_original_occurrences.as_ref().unwrap()[occurrence as usize], production);
            prop_assert_eq!(legacy.grammar.productions[production.0 as usize].authored, Some(rule));
            prop_assert!(legacy.theory.constructors.iter().find(|row| row.name == "Holder").unwrap().domain.is_empty());
        }
        let legacy_scope = legacy.theory.stored_layouts.iter().find(|row| matches!(&row.origin, core::StoredLayoutOrigin::Authored { constructor, .. } if constructor == "LegacyScope")).unwrap();
        prop_assert_eq!(legacy_scope.fields.len(), 1);
        prop_assert_eq!(legacy_scope.fields[0].shape.kind, K::Scope { domain: legacy_domain, body: legacy_home, multiple: false });
        prop_assert_eq!(legacy_scope.fields[0].argument_ordinal, None);
        prop_assert!(function(&legacy, legacy_scope.fields[0].nominal_sort.as_deref().unwrap(), &domain_name, &home_name, false));
        prop_assert_eq!(value_to_language_core(&language_core_to_value(&legacy).unwrap()).unwrap(), legacy);
        let ident = prepare(&ident_fixture(seed), extra, reverse);
        let ident_rows = ident.theory.stored_layouts.iter().filter(|row| holder(row)).collect::<Vec<_>>();
        let expected_occurrences = ident.grammar.wpda_original_occurrences.as_ref().unwrap().iter().enumerate()
            .filter(|(_, production)| ident.grammar.productions[production.0 as usize].label == "Holder")
            .map(|(occurrence, _)| occurrence)
            .collect::<Vec<_>>();
        prop_assert_eq!(ident_rows.len(), extra + 1);
        prop_assert_eq!(ident_rows.len(), expected_occurrences.len());
        for (row, expected_occurrence) in ident_rows.into_iter().zip(expected_occurrences) {
            let core::StoredLayoutOrigin::Authored { occurrence, production, rule, .. } = row.origin else { unreachable!() };
            prop_assert_eq!(occurrence as usize, expected_occurrence);
            prop_assert_eq!(ident.grammar.wpda_original_occurrences.as_ref().unwrap()[expected_occurrence], production);
            prop_assert_eq!(ident.grammar.productions[production.0 as usize].authored, Some(rule));
            prop_assert!(row.engine.is_some());
            prop_assert_eq!(row.fields.len(), 1);
            prop_assert_eq!(row.fields[0].shape.kind, K::Text);
            prop_assert_eq!(row.fields[0].argument_ordinal, Some(0));
            prop_assert_eq!(row.fields[0].nominal_sort.as_deref(), Some("Ident"));
            prop_assert!(!row.fields[0].shape.optional);
        }
        prop_assert_eq!(value_to_language_core(&language_core_to_value(&ident).unwrap()).unwrap(), ident);
        let encoded = language_core_to_value(&language).unwrap();
        prop_assert_eq!(value_to_language_core(&encoded).unwrap(), language.clone());
        prop_assert_eq!(language.theory.abi, core::THEORY_CORE_ABI_V7);
        let mut changed = language.clone();
        changed.theory.stored_layouts.reverse();
        prop_assert_ne!(changed.theory_fingerprint().unwrap(), language.theory_fingerprint().unwrap());
    }

    #[test]
    fn generated_source_stored_layouts_preserve_generated_roles(seed in any::<u16>(), multiple in any::<bool>(), reverse in any::<bool>()) {
        use core::{SourceSemanticFieldKind as K, StoredLayoutRole as R};
        let mut value = fixture(seed, false, multiple, false, 1, false);
        let RhoValue::Map(values) = &mut value else { unreachable!() };
        let RhoValue::List(types) = values.get_mut("types").unwrap() else { unreachable!() };
        types.push(m([("name", s("Number")), ("carrier", s("i64")), ("admits_variables", RhoValue::Boolean(false))]));
        values.insert("literals".into(), l([m([("category", s("Number")), ("pattern", s("[0-9]+")), ("eval", tag("handler", [s("mtl:test:stored-number")]))])]));
        with_native_collections(&mut value, seed, false);
        let language = prepare(&value, 0, reverse);
        let occurrences = language.grammar.wpda_original_occurrences.as_ref().unwrap()
            .iter().map(|id| id.0 as usize).collect::<Vec<_>>();
        let synthesis = mettail_prattail::wpda_rule_analysis::authored_synthesis::derive_authored_rules(
            &language.grammar, &occurrences, |_| Ok::<_, std::convert::Infallible>(()),
        ).unwrap();
        let domains = [category(&language, &format!("Expr{seed}")), category(&language, &format!("Name{seed}"))];
        for category in &language.grammar.categories {
            let rows = language.theory.stored_layouts.iter().filter(|row| row.category == category.id).collect::<Vec<_>>();
            let mut expected = language.grammar.wpda_original_occurrences.as_ref().unwrap().iter().filter(|id| language.grammar.productions[id.0 as usize].result == category.id).count();
            if category.admits_variables { expected += 1; }
            if category.name == "Number" || matches!(category.carrier, core::Carrier::Collection(_)) { expected += 1; }
            expected += 4 * domains.len();
            prop_assert_eq!(rows.len(), expected);
            prop_assert_eq!(rows.iter().map(|row| row.local_tag as usize).collect::<Vec<_>>(), (0..expected).collect::<Vec<_>>());
            for domain in domains {
                let domain_name = &language.grammar.categories[domain.0 as usize].name;
                for role in [R::Lam, R::MLam, R::Apply, R::MApply] {
                    let row = rows.iter().find(|row| matches!(&row.origin, core::StoredLayoutOrigin::Generated { role: actual, home, domain: Some(bound) } if *actual == role && *home == category.id && *bound == domain)).unwrap();
                    let multiple = matches!(role, R::MLam | R::MApply);
                    prop_assert!(row.fields.iter().all(|field| field.argument_ordinal.is_none() && !field.shape.optional));
                    if matches!(role, R::Lam | R::MLam) {
                        prop_assert_eq!(row.fields.len(), 1);
                        prop_assert!(function(&language, &row.result_sort, domain_name, &category.name, multiple));
                        prop_assert_eq!(row.fields[0].shape.kind, K::Scope { domain, body: category.id, multiple });
                        prop_assert_eq!(&row.fields[0].nominal_sort, &Some(row.result_sort.clone()));
                        if role == R::MLam {
                            let expected_engine = if domain == category.id && category.admits_variables {
                                let engine_category = synthesis.categories.iter().position(|name| name == &category.name).unwrap();
                                let selected = &synthesis.per_category[engine_category];
                                let engine_rule = selected.len().checked_sub(1).unwrap();
                                let payload = selected[engine_rule];
                                prop_assert_eq!(payload.origin, mettail_prattail::wpda_rule_analysis::authored_synthesis::AuthoredRuleOrigin::Synthetic);
                                prop_assert_eq!(payload.synthetic_role, Some(mettail_prattail::wpda_rule_analysis::synthetic::SyntheticRole::MLam));
                                Some((u16::try_from(engine_category).unwrap(), u16::try_from(engine_rule).unwrap()))
                            } else { None };
                            prop_assert_eq!(row.engine, expected_engine);
                        }
                    } else {
                        prop_assert_eq!(&row.result_sort, &category.name);
                        prop_assert_eq!(row.fields.len(), 2);
                        prop_assert_eq!(row.fields[0].shape.kind, K::Term(category.id));
                        prop_assert!(function(&language, row.fields[0].nominal_sort.as_deref().unwrap(), domain_name, &category.name, multiple));
                        prop_assert_eq!(row.fields[1].shape.kind, if multiple { K::Collection { category: domain, kind: core::CollectionKind::List } } else { K::Term(domain) });
                        let expected_sort = if multiple { format!("List({domain_name})") } else { domain_name.clone() };
                        prop_assert_eq!(row.fields[1].nominal_sort.as_deref(), Some(expected_sort.as_str()));
                    }
                }
            }
        }
        let key_name = format!("Name{seed}");
        let value_name = format!("Expr{seed}");
        let key = category(&language, &key_name);
        let physical_value = category(&language, &value_name);
        for (index, kind) in [core::CollectionKind::List, core::CollectionKind::Bag, core::CollectionKind::Set, core::CollectionKind::Map, core::CollectionKind::PathMap].into_iter().enumerate() {
            let home = category(&language, &format!("Collection{index}"));
            let row = language.theory.stored_layouts.iter().find(|row| matches!(row.origin, core::StoredLayoutOrigin::Generated { role: R::Literal, home: actual, domain: None } if actual == home)).unwrap();
            prop_assert_eq!(row.fields.len(), 1);
            prop_assert_eq!(row.fields[0].shape.kind, K::Collection { category: key, kind });
            prop_assert_eq!(row.fields[0].argument_ordinal, None);
            prop_assert!(collection_sort(&language, row.fields[0].nominal_sort.as_deref().unwrap(), kind, &key_name, (index >= 3).then_some(value_name.as_str())));
        }
        let typed = language.theory.stored_layouts.iter().find(|row| matches!(&row.origin, core::StoredLayoutOrigin::Authored { constructor, .. } if constructor == "TypedMap")).unwrap();
        prop_assert_eq!(typed.fields.len(), 1);
        prop_assert_eq!(typed.fields[0].shape.kind, K::Collection { category: physical_value, kind: core::CollectionKind::Map });
        prop_assert_eq!(typed.fields[0].argument_ordinal, Some(0));
        prop_assert!(collection_sort(&language, typed.fields[0].nominal_sort.as_deref().unwrap(), core::CollectionKind::Map, &value_name, Some(&value_name)));
        prop_assert_eq!(value_to_language_core(&language_core_to_value(&language).unwrap()).unwrap(), language);
    }

    #[test]
    fn generated_source_stored_layouts_reject_changed_declarations(seed in any::<u16>(), optional in any::<bool>(), multiple in any::<bool>(), cut in 0usize..12) {
        let value = fixture(seed, optional, multiple, true, 2, false);
        let language = prepare(&value, 1, false);
        let index = language.theory.stored_layouts.iter().position(holder).unwrap();
        let mut bad = language.clone();
        match cut {
            0 => bad.theory.stored_layouts[index].category = core::CategoryId(u32::MAX),
            1 => { let core::StoredLayoutOrigin::Authored { occurrence, .. } = &mut bad.theory.stored_layouts[index].origin else { unreachable!() }; *occurrence = u32::MAX; },
            2 => { let core::StoredLayoutOrigin::Authored { production, .. } = &mut bad.theory.stored_layouts[index].origin else { unreachable!() }; *production = core::ProductionId(u32::MAX); },
            3 => { let core::StoredLayoutOrigin::Authored { rule, .. } = &mut bad.theory.stored_layouts[index].origin else { unreachable!() }; *rule = core::AuthoredRuleId(u32::MAX); },
            4 => bad.theory.stored_layouts[index].result_sort = format!("Name{seed}"),
            5 => bad.theory.stored_layouts[index].fields[0].slot = u32::MAX,
            6 => bad.theory.stored_layouts[index].fields.iter_mut().find(|field| field.argument_ordinal.is_some()).unwrap().argument_ordinal = Some(u32::MAX),
            7 => bad.theory.stored_layouts[index].fields.iter_mut().find(|field| field.argument_ordinal.is_some()).unwrap().nominal_sort = Some("missing".into()),
            8 => { let field = bad.theory.stored_layouts[index].fields.iter_mut().find(|field| matches!(field.shape.kind, core::SourceSemanticFieldKind::Scope { .. })).unwrap(); let core::SourceSemanticFieldKind::Scope { multiple, .. } = &mut field.shape.kind else { unreachable!() }; *multiple = !*multiple; },
            9 => { let row = bad.theory.stored_layouts.iter_mut().find(|row| matches!(row.origin, core::StoredLayoutOrigin::Generated { role: core::StoredLayoutRole::Lam, .. })).unwrap(); let core::StoredLayoutOrigin::Generated { role, .. } = &mut row.origin else { unreachable!() }; *role = core::StoredLayoutRole::Apply; },
            10 => { let row = bad.theory.stored_layouts[index].clone(); bad.theory.stored_layouts.push(row); },
            _ => bad.theory.stored_layouts.last_mut().unwrap().result_sort = "late-missing-sort".into(),
        }
        prop_assert!(rejected(&bad));
        let mut stale = language.clone(); stale.theory.abi = core::THEORY_CORE_ABI_V6;
        prop_assert!(rejected(&stale));
        let mut encoded = language_core_to_value(&language).unwrap();
        let RhoValue::Map(envelope) = &mut encoded else { unreachable!() };
        envelope.insert("core_schema".into(), s(LANGUAGE_CORE_VALUE_SCHEMA_V8));
        prop_assert!(value_to_language_core(&encoded).is_err());
        let mut legacy = prepare(&bnf_fixture(seed, 3), 0, false);
        let row = legacy.theory.stored_layouts.iter_mut().find(|row| holder(row)).unwrap();
        row.fields[0].argument_ordinal = Some(0);
        prop_assert!(rejected(&legacy));
        let mut legacy = prepare(&bnf_fixture(seed, 3), 0, false);
        let scope_sort = legacy.theory.stored_layouts.iter().find(|row| matches!(&row.origin, core::StoredLayoutOrigin::Authored { constructor, .. } if constructor == "LegacyScope")).unwrap().fields[0].nominal_sort.clone();
        legacy.theory.stored_layouts.iter_mut().find(|row| holder(row)).unwrap().fields[0].nominal_sort = scope_sort;
        prop_assert!(rejected(&legacy));
        let mut ident = prepare(&ident_fixture(seed), 0, false);
        ident.theory.stored_layouts.iter_mut().find(|row| holder(row)).unwrap().fields[0].nominal_sort = Some(format!("Expr{seed}"));
        prop_assert!(rejected(&ident));
        let mut native_value = value.clone();
        with_native_collections(&mut native_value, seed, false);
        let native = prepare(&native_value, 0, false);
        let key = category(&native, &format!("Name{seed}"));
        let physical_value = category(&native, &format!("Expr{seed}"));
        for kind in [core::CollectionKind::Map, core::CollectionKind::PathMap] {
            let mut changed = native.clone();
            let row = changed.theory.stored_layouts.iter_mut().find(|row| matches!(row.origin, core::StoredLayoutOrigin::Generated { role: core::StoredLayoutRole::Literal, .. }) && row.fields.first().is_some_and(|field| matches!(field.shape.kind, core::SourceSemanticFieldKind::Collection { kind: actual, .. } if actual == kind))).unwrap();
            row.fields[0].shape.kind = core::SourceSemanticFieldKind::Collection { category: physical_value, kind };
            prop_assert!(rejected(&changed));
        }
        let mut changed = native.clone();
        let row = changed.theory.stored_layouts.iter_mut().find(|row| matches!(&row.origin, core::StoredLayoutOrigin::Authored { constructor, .. } if constructor == "TypedMap")).unwrap();
        row.fields[0].shape.kind = core::SourceSemanticFieldKind::Collection { category: key, kind: core::CollectionKind::Map };
        prop_assert!(rejected(&changed));
        let mut heterogeneous_value = value.clone();
        with_native_collections(&mut heterogeneous_value, seed, true);
        // Changed because public lowering accepts a language whose semantic roster is
        // unavailable and publishes no source table for it. The direct preparation call
        // keeps the refusal and preserves its input, as in `9cda4d9a`. Before this change
        // the test required public lowering to refuse the language with that diagnostic.
        let mut heterogeneous = value_to_language_core(&heterogeneous_value)
            .expect("a heterogeneous authored Map language lowers without a source table");
        prop_assert!(heterogeneous.theory.stored_layouts.is_empty());
        let before_heterogeneous = heterogeneous.clone();
        let error = prepare_source_stored_layouts(&mut heterogeneous)
            .expect_err("the direct preparation call refuses an unavailable roster");
        prop_assert_eq!(error.path.as_str(), "$.oslf.stored_layouts");
        prop_assert_eq!(error.message.as_str(), "original semantic roster is unavailable");
        prop_assert_eq!(heterogeneous, before_heterogeneous);
        let before = bad.clone();
        prop_assert!(prepare_source_stored_layouts(&mut bad).is_err());
        prop_assert_eq!(bad, before);
    }
}
