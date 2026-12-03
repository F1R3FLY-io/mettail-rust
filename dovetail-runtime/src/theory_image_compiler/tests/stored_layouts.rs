use super::*;
use mettail_elab::canonical::{value_to_language_core, RhoValue};
use mettail_elab::core_value::{
    decode_language_core_data_fragment, language_core_to_data_fragment, language_core_to_value,
};
use mettail_grammar_core::{
    SourceSemanticFieldKind, StoredLayout, StoredLayoutField, StoredLayoutOrigin, StoredLayoutRole,
};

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

fn language(
    seed: u16,
    optional: bool,
    multiple: bool,
    capture: bool,
    repeats: usize,
) -> LanguageCoreV1 {
    let mut value = fixture(seed, optional, multiple, capture, repeats, true);
    let RhoValue::Map(values) = &mut value else {
        unreachable!()
    };
    let RhoValue::List(types) = values.get_mut("types").unwrap() else {
        unreachable!()
    };
    types.push(m([
        ("name", s("Entries")),
        ("carrier", tag("map", [s(&format!("Name{seed}")), s(&format!("Expr{seed}"))])),
        ("admits_variables", RhoValue::Boolean(false)),
        (
            "collection",
            m([
                ("kind", s("map")),
                ("open", s("[")),
                ("close", s("]")),
                ("sep", s(",")),
                ("key_val_sep", s(":")),
            ]),
        ),
    ]));
    let RhoValue::List(terms) = values.get_mut("terms").unwrap() else {
        unreachable!()
    };
    terms.push(m([
        ("label", s("Guarded")),
        ("category", s(&format!("Expr{seed}"))),
        ("context", l([tag("guard", [s("g")])])),
        ("syntax", l([tag("lit", [s("guarded")]), s("g")])),
    ]));
    value_to_language_core(&value).unwrap()
}

fn expected_rows(
    language: &LanguageCoreV1,
) -> Vec<StoredLayout<TheorySortId, TheoryConstructorId>> {
    let sort = |name: &str| {
        TheorySortId(
            language
                .theory
                .sorts
                .iter()
                .position(|row| row.name == name)
                .unwrap() as u32,
        )
    };
    language
        .theory
        .stored_layouts
        .iter()
        .map(|row| StoredLayout {
            category: row.category,
            local_tag: row.local_tag,
            engine: row.engine,
            result_sort: sort(&row.result_sort),
            origin: match &row.origin {
                StoredLayoutOrigin::Authored {
                    constructor,
                    occurrence,
                    production,
                    rule,
                } => StoredLayoutOrigin::Authored {
                    constructor: TheoryConstructorId(
                        language
                            .theory
                            .constructors
                            .iter()
                            .position(|row| row.name == *constructor)
                            .unwrap() as u32,
                    ),
                    occurrence: *occurrence,
                    production: *production,
                    rule: *rule,
                },
                StoredLayoutOrigin::Generated { role, home, domain } => {
                    StoredLayoutOrigin::Generated {
                        role: *role,
                        home: *home,
                        domain: *domain,
                    }
                },
            },
            fields: row
                .fields
                .iter()
                .map(|field| StoredLayoutField {
                    slot: field.slot,
                    shape: field.shape,
                    nominal_sort: field.nominal_sort.as_deref().map(sort),
                    argument_ordinal: field.argument_ordinal,
                })
                .collect(),
        })
        .collect()
}

fn projected(
    language: LanguageCoreV1,
    seed: u16,
) -> (ProjectedLanguageCoreV1, ProjectionHostSignatureV1) {
    let home = format!("Expr{seed}");
    let host = ProjectionHostSignatureV1 {
        signature_fingerprint: [7; 32],
        codec_profile_fingerprint: [9; 32],
        sorts: vec![TheorySortV1 {
            name: "Answer".into(),
            kind: TheorySortKindV1::Syntax { literal: None },
        }],
        constructors: vec![TheoryConstructorV1 {
            name: "Yes".into(),
            domain: vec![],
            codomain: "Answer".into(),
        }],
    };
    let rule = TheoryRewriteV1 {
        name: "answer".into(),
        arena: TheoryRuleArenaV1 {
            variables: vec![],
            terms: vec![
                TheoryTermNodeV1 {
                    sort: home.clone(),
                    form: TheoryTermFormV1::Constructor {
                        constructor: "Atom".into(),
                        arguments: vec![],
                    },
                },
                TheoryTermNodeV1 {
                    sort: "host::Answer".into(),
                    form: TheoryTermFormV1::Constructor {
                        constructor: "host::Yes".into(),
                        arguments: vec![],
                    },
                },
            ],
            premises: vec![],
            premise_roots: vec![],
        },
        left: TheoryTermId(0),
        right: TheoryTermId(1),
    };
    (
        ProjectedLanguageCoreV1 {
            abi: PROJECTED_LANGUAGE_CORE_ABI_V1,
            base: language,
            projections: vec![TheoryProjectionV1 {
                name: "answer".into(),
                guest_category: home,
                host: ProjectionHostEndpointV1 {
                    signature_fingerprint: host.signature_fingerprint,
                    category: "Answer".into(),
                    codec_profile_fingerprint: host.codec_profile_fingerprint,
                },
                directions: vec![ProjectionDirectionV1::GuestToHost],
                body: ProjectionBodyV1::Rules(vec![DirectedProjectionRuleV1 {
                    direction: ProjectionDirectionV1::GuestToHost,
                    source_occurrence: 0,
                    rule,
                }]),
            }],
        },
        host,
    )
}

fn sort_reference_limit(language: &LanguageCoreV1, image: &TheorySemanticImageV1) -> usize {
    let accepts = |limit| {
        let limits = TheoryImageAdmissionLimits {
            max_total_sort_references: limit,
            ..Default::default()
        };
        limits.validate_source(language).is_ok() && image.validate_resource_limits(limits).is_ok()
    };
    let (mut low, mut high) = (0, 10000);
    assert!(accepts(high));
    while low < high {
        let middle = low + (high - low) / 2;
        if accepts(middle) {
            high = middle;
        } else {
            low = middle + 1;
        }
    }
    low
}

fn row_bytes(row: &StoredLayout<TheorySortId, TheoryConstructorId>) -> usize {
    let origin = match row.origin {
        StoredLayoutOrigin::Authored { .. } => 17,
        StoredLayoutOrigin::Generated { domain, .. } => 7 + 4 * usize::from(domain.is_some()),
    };
    4 + 1
        + origin
        + 1
        + 4 * usize::from(row.engine.is_some())
        + 4
        + 4
        + row
            .fields
            .iter()
            .map(|field| {
                let shape = match field.shape.kind {
                    SourceSemanticFieldKind::Term(_) => 5,
                    SourceSemanticFieldKind::Collection { .. } => 6,
                    SourceSemanticFieldKind::Text
                    | SourceSemanticFieldKind::GuestBody
                    | SourceSemanticFieldKind::Predicate => 1,
                    SourceSemanticFieldKind::Scope { .. } => 10,
                };
                4 + shape
                    + 1
                    + 1
                    + 4 * usize::from(field.nominal_sort.is_some())
                    + 1
                    + 4 * usize::from(field.argument_ordinal.is_some())
            })
            .sum::<usize>()
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn generated_stored_layout_image_preserves_exact_source_rows(
        seed in any::<u16>(), optional in any::<bool>(), multiple in any::<bool>(),
        capture in any::<bool>(), repeats in 1usize..4,
    ) {
        let language = language(seed, optional, multiple, capture, repeats);
        let limits = TheoryImageAdmissionLimits::default();
        let expected = expected_rows(&language);
        let image = compile_theory_semantic_image(&language, limits).unwrap();
        prop_assert_eq!(&image.stored_layouts, &expected);
        for role in [StoredLayoutRole::Var, StoredLayoutRole::Literal, StoredLayoutRole::Lam, StoredLayoutRole::MLam, StoredLayoutRole::Apply, StoredLayoutRole::MApply] {
            prop_assert!(image.stored_layouts.iter().any(|row| matches!(row.origin, StoredLayoutOrigin::Generated { role: actual, .. } if actual == role)), "missing role {:?}", role);
        }
        prop_assert!(image.stored_layouts.iter().any(|row| matches!(row.origin, StoredLayoutOrigin::Generated { role: StoredLayoutRole::MLam, .. }) && row.engine.is_none()), "parserless MLam");
        prop_assert!(image.stored_layouts.iter().flat_map(|row| &row.fields).any(|field| matches!(field.shape.kind, SourceSemanticFieldKind::Predicate)), "GuardBody field");
        let holder = image.stored_layouts.iter().find(|row| matches!(row.origin, StoredLayoutOrigin::Authored { constructor, .. } if language.theory.constructors[constructor.0 as usize].name == "Holder")).unwrap();
        let scope_index = if optional { 0 } else { repeats + usize::from(capture) };
        prop_assert!(matches!(holder.fields[scope_index].shape.kind, SourceSemanticFieldKind::Scope { multiple: actual, .. } if actual == multiple), "complete scope slot");
        prop_assert!(holder.fields.iter().all(|field| field.shape.optional == optional));
        if capture {
            let field = holder.fields.iter().find(|field| field.shape.kind == SourceSemanticFieldKind::Text).unwrap();
            prop_assert_eq!(field.argument_ordinal, None);
            prop_assert_eq!(field.nominal_sort, None);
        }
        let encoded_core = language_core_to_value(&language).unwrap();
        prop_assert_eq!(value_to_language_core(&encoded_core).unwrap(), language.clone());
        let fragment = language_core_to_data_fragment(&language).unwrap();
        prop_assert_eq!(decode_language_core_data_fragment(&fragment).unwrap(), Some(language.clone()));
        let bytes = image.encode(&language, limits).unwrap();
        prop_assert_eq!(TheorySemanticImageV1::decode(&bytes, &language, limits).unwrap(), image.clone());
        let (accounted, _) = image.fingerprint_accounted(u64::MAX, || false).unwrap();
        prop_assert_eq!(accounted, image.fingerprint().unwrap());
        let mut changed = image.clone();
        changed.stored_layouts.last_mut().unwrap().local_tag ^= 1;
        prop_assert_ne!(changed.fingerprint().unwrap(), image.fingerprint().unwrap());
        prop_assert!(changed.validate(&language, limits).is_err());
    }

    #[test]
    fn generated_stored_layout_image_refuses_changed_bytes_and_limits(
        seed in any::<u16>(), optional in any::<bool>(), multiple in any::<bool>(),
        suffix in prop::collection::vec(any::<u8>(), 1..8),
    ) {
        let language = language(seed, optional, multiple, true, 2);
        let limits = TheoryImageAdmissionLimits::default();
        let image = compile_theory_semantic_image(&language, limits).unwrap();
        let bytes = image.encode(&language, limits).unwrap();
        let rows = image.stored_layouts.len();
        let fields = image.stored_layouts.iter().map(|row| row.fields.len()).sum::<usize>();
        let refs = sort_reference_limit(&language, &image);
        let exact = TheoryImageAdmissionLimits { max_stored_layouts: rows, max_total_stored_fields: fields, max_total_sort_references: refs, max_encoded_bytes: bytes.len(), ..limits };
        prop_assert_eq!(TheorySemanticImageV1::decode(&bytes, &language, exact).unwrap(), image.clone());
        for under in [
            TheoryImageAdmissionLimits { max_stored_layouts: rows - 1, ..exact },
            TheoryImageAdmissionLimits { max_total_stored_fields: fields - 1, ..exact },
            TheoryImageAdmissionLimits { max_total_sort_references: refs - 1, ..exact },
            TheoryImageAdmissionLimits { max_encoded_bytes: bytes.len() - 1, ..exact },
        ] {
            prop_assert!(TheorySemanticImageV1::decode(&bytes, &language, under).is_err());
            prop_assert_ne!(under.fingerprint(), exact.fingerprint());
        }
        let mut empty_table = image.clone(); empty_table.stored_layouts.clear();
        let (_, empty_bytes) = empty_table.fingerprint_accounted(u64::MAX, || false).unwrap();
        let prefix = empty_bytes as usize - b"mettail-theory-semantic-image/3\0".len() - 4;
        let mut cursor = prefix + 4;
        for row in &image.stored_layouts {
            let length = row_bytes(row);
            for end in [cursor, cursor + length - 1] {
                prop_assert!(TheorySemanticImageV1::decode(&bytes[..end], &language, limits).is_err(), "truncated at {}", end);
            }
            for offset in [cursor, cursor + length - 1, cursor + usize::from(seed) % length] {
                let mut changed = bytes.clone(); changed[offset] ^= 1;
                prop_assert!(TheorySemanticImageV1::decode(&changed, &language, limits).is_err(), "changed at {}", offset);
            }
            cursor += length;
        }
        prop_assert_eq!(cursor, bytes.len());
        let mut overflow = bytes.clone(); overflow[prefix..prefix+4].copy_from_slice(&u32::MAX.to_le_bytes());
        prop_assert!(TheorySemanticImageV1::decode(&overflow, &language, limits).is_err());
        let mut trailing = bytes.clone(); trailing.extend_from_slice(&suffix);
        prop_assert_eq!(TheorySemanticImageV1::decode(&trailing, &language, limits), Err(TheoryImageError::TrailingBytes));
        for offset in [8, 10] {
            let mut stale = bytes.clone(); stale[offset..offset+2].copy_from_slice(&7u16.to_le_bytes());
            prop_assert!(TheorySemanticImageV1::decode(&stale, &language, limits).is_err());
        }
    }

    #[test]
    fn generated_projected_image_preserves_guest_stored_layouts(
        seed in any::<u16>(), optional in any::<bool>(), multiple in any::<bool>(), capture in any::<bool>(),
    ) {
        let language = language(seed, optional, multiple, capture, 2);
        let (projected, host) = projected(language, seed);
        let limits = TheoryImageAdmissionLimits::default();
        let (base, image) = compile_projected_theory_semantic_image_with_base(&projected, &host, limits).unwrap();
        prop_assert_eq!(&base.stored_layouts, &expected_rows(&projected.base));
        prop_assert_eq!(&image.execution.stored_layouts, &base.stored_layouts);
        prop_assert_eq!(&image.execution.sorts[..base.sorts.len()], base.sorts.as_slice());
        prop_assert_eq!(&image.execution.constructors[..base.constructors.len()], base.constructors.as_slice());
        prop_assert_eq!(image.execution.sorts.len(), base.sorts.len() + 1);
        prop_assert_eq!(image.execution.constructors.len(), base.constructors.len() + 1);
        prop_assert_eq!(image.base_image_fingerprint, base.fingerprint().unwrap());
        for (position, row) in base.stored_layouts.iter().enumerate() {
            prop_assert_eq!(&image.execution.stored_layouts[position], row);
        }
        let mut changed = image.clone();
        changed.execution.stored_layouts.last_mut().unwrap().fields.push(StoredLayoutField {
            slot: u32::MAX, shape: mettail_grammar_core::SourceSemanticField { kind: SourceSemanticFieldKind::Text, optional: false }, nominal_sort: None, argument_ordinal: None,
        });
        prop_assert_ne!(changed.execution.fingerprint().unwrap(), image.execution.fingerprint().unwrap());
    }
}
