//! Acceptance through the existing canonical decoder and schema lowerer.
use super::{core, RhoValue};
use crate::canonical::{value_to_core, value_to_language_core};
use crate::core_value::{language_core_to_value, LANGUAGE_CORE_VALUE_SCHEMA_CURRENT};
use proptest::prelude::*;
use std::collections::{BTreeMap, BTreeSet};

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
fn language(fields: impl IntoIterator<Item = (&'static str, RhoValue)>) -> RhoValue {
    let mut values = BTreeMap::from([
        ("mettail".into(), s("language/2")),
        ("name".into(), s("RetainedDeclarations")),
    ]);
    values.extend(fields.into_iter().map(|(key, value)| (key.into(), value)));
    RhoValue::Map(values)
}
fn native_type(name: &str, carrier: &str) -> RhoValue {
    m([("name", s(name)), ("carrier", s(carrier))])
}
fn literal(category: &str) -> RhoValue {
    m([
        ("category", s(category)),
        ("pattern", s("[0-9]+")),
        ("eval", l([s("handler"), s("mtl:test:retained-literal")])),
    ])
}
fn store(grammar: &core::GrammarCoreV1) -> &core::AuthoredRuleStore {
    grammar
        .authored
        .as_ref()
        .expect("schema lowering retains an arena owner")
}
fn header(grammar: &core::GrammarCoreV1) -> &core::AuthoredDeclarations {
    store(grammar)
        .declarations()
        .expect("schema lowering retains source declarations")
}
fn bindings(grammar: &core::GrammarCoreV1) -> &core::AuthoredDeclarationBindings {
    grammar
        .authored_bindings
        .as_ref()
        .expect("source declarations have complete final-ID bindings")
}
fn name(grammar: &core::GrammarCoreV1, id: core::AuthoredNameId) -> &core::AuthoredName {
    match store(grammar).get(id.0) {
        Some(core::AuthoredNode::Name(name)) => name,
        other => panic!("retained declaration name must reference a Name node, got {other:?}"),
    }
}

#[test]
fn authored_declarations_preserve_scalar_widths_absence_and_opaque_carriers() {
    use core::NativeKind as K;
    let scalars = [
        ("i8", K::Int8),
        ("i16", K::Int16),
        ("i32", K::Int32),
        ("i64", K::Int64),
        ("i128", K::Int128),
        ("isize", K::Isize),
        ("u8", K::UInt8),
        ("u16", K::UInt16),
        ("u32", K::UInt32),
        ("u64", K::UInt64),
        ("u128", K::UInt128),
        ("usize", K::Usize),
        ("f32", K::Float32),
        ("f64", K::Float64),
        ("bool", K::Bool),
        ("str", K::Str),
        ("String", K::Str),
        ("BigInt", K::CanonicalBigInt),
        ("BigRat", K::CanonicalBigRat),
        ("Fixed", K::CanonicalFixedPoint),
    ];
    let mut types = vec![s("Expr")];
    types.extend(
        scalars
            .iter()
            .enumerate()
            .map(|(index, (symbol, _))| native_type(&format!("Scalar{index}"), symbol)),
    );
    types.push(m([("name", s("Opaque")), ("carrier", l([s("extern"), s("urn:test:opaque")]))]));
    types.push(m([
        ("name", s("Exprs")),
        ("carrier", l([s("vec"), s("Expr")])),
        ("collection", m([("kind", s("list"))])),
    ]));
    let grammar = value_to_core(&language([("types", l(types))]))
        .expect("all accepted scalar and opaque declarations lower");
    assert_eq!(header(&grammar).categories[0].native, None);
    for (index, (_, expected)) in scalars.iter().enumerate() {
        assert_eq!(header(&grammar).categories[index + 1].native, Some(*expected));
        assert_eq!(bindings(&grammar).categories[index + 1], core::CategoryId((index + 1) as u32));
    }
    assert_eq!(header(&grammar).categories[21].native, Some(K::Other));
    assert_eq!(header(&grammar).categories[22].native, Some(K::Other));
    assert!(
        matches!(&grammar.categories[21].carrier, core::Carrier::Extern { urn } if urn == "urn:test:opaque")
    );
    assert!(
        matches!(&grammar.categories[22].carrier, core::Carrier::Collection(carrier) if carrier.key == "Expr" && carrier.value.is_none())
    );
    // Canonical aliases are adapter observations, not additions to the original classifier.
    assert_eq!(K::from_last_path_segment("BigRat"), K::Other);
    assert_eq!(K::from_last_path_segment("Fixed"), K::Other);
}

#[test]
fn authored_declarations_literals_use_original_name_selector_and_keep_source_category() {
    let rows = [
        ("Tiny", "i8", "Integer"),
        ("Wide", "i64", "Integer"),
        ("Real", "f64", "Float"),
        ("Truth", "bool", "Boolean"),
        ("Text", "String", "StringLit"),
        ("Huge", "BigInt", "Huge"),
        ("Rat", "BigRat", "Rat"),
        ("Money", "Fixed", "Money"),
    ];
    let grammar = value_to_core(&language([
        (
            "types",
            l(rows
                .iter()
                .map(|(category, carrier, _)| native_type(category, carrier))),
        ),
        ("literals", l(rows.iter().map(|(category, _, _)| literal(category)))),
    ]))
    .expect("literal source observations lower through the shared selector");
    for (index, (category, _, expected_name)) in rows.iter().enumerate() {
        let row = &header(&grammar).tokens[index];
        assert_eq!(name(&grammar, row.name).spelling, *expected_name);
        assert_eq!(
            name(&grammar, row.category.expect("literal retains its source category")).spelling,
            *category
        );
        assert!(row.from_literals && row.has_evaluation);
        assert_eq!(row.push, None);
        let binding = &bindings(&grammar).tokens[index];
        assert_eq!(binding.direct, core::TokenId(index as u32 + 1));
        assert_eq!(binding.typed_literal, None, "runtime does not invent macro auxiliary routes");
        assert_eq!(
            grammar.tokens[binding.direct.0 as usize].name,
            format!("literal/{category}/{index}")
        );
    }
    let first = name(&grammar, header(&grammar).tokens[0].name);
    let second = name(&grammar, header(&grammar).tokens[1].name);
    assert_eq!(
        first.equality_class, second.equality_class,
        "equal selector names share String equality, not occurrence identity"
    );
}

fn modal_value() -> RhoValue {
    language([
        ("types", l([s("Expr"), native_type("Number", "i16")])),
        (
            "tokens",
            l([
                m([
                    ("name", s("Word")),
                    ("pattern", s("[a-z]+")),
                    ("category", s("Expr")),
                    ("push", s("Quoted")),
                ]),
                m([("name", s("Bare")), ("pattern", s("!"))]),
            ]),
        ),
        ("literals", l([literal("Number")])),
        (
            "modes",
            l([
                m([
                    ("name", s("Quoted")),
                    ("raw", RhoValue::Boolean(true)),
                    (
                        "tokens",
                        l([
                            m([
                                ("name", s("End")),
                                ("pattern", s("q")),
                                ("pop", RhoValue::Boolean(true)),
                            ]),
                            m([("name", s("Nest")), ("pattern", s("n")), ("push", s("Raw"))]),
                        ]),
                    ),
                ]),
                m([
                    ("name", s("Raw")),
                    (
                        "tokens",
                        l([m([
                            ("name", s("End")),
                            ("pattern", s("r")),
                            ("pop", RhoValue::Boolean(true)),
                        ])]),
                    ),
                ]),
            ]),
        ),
    ])
}

#[test]
fn authored_declarations_bind_source_order_to_actual_execution_ids_and_modes() {
    let grammar = value_to_core(&modal_value()).expect("modal lexer declarations lower");
    let retained = header(&grammar);
    assert_eq!(retained.global_tokens, [0, 1, 2]);
    assert_eq!(retained.modes[0].tokens, [3, 4]);
    assert_eq!(retained.modes[1].tokens, [5]);
    let names: Vec<_> = retained
        .tokens
        .iter()
        .map(|row| name(&grammar, row.name).spelling.as_str())
        .collect();
    assert_eq!(names, ["Word", "Bare", "Integer", "End", "Nest", "End"]);
    let actual: Vec<_> = bindings(&grammar)
        .tokens
        .iter()
        .map(|row| row.direct.0)
        .collect();
    assert_eq!(
        actual,
        [2, 3, 1, 4, 5, 6],
        "Identifier precedes literals, then globals, then ordered mode tokens"
    );
    assert!(bindings(&grammar)
        .tokens
        .iter()
        .all(|row| row.typed_literal.is_none()));
    assert_eq!(bindings(&grammar).modes, [core::ModeId(1), core::ModeId(2)]);
    assert_eq!(
        name(&grammar, retained.tokens[0].push.expect("Word retains authored push")).spelling,
        "Quoted"
    );
    assert!(!retained.tokens[0].from_literals && !retained.tokens[0].has_evaluation);
    assert_eq!(retained.tokens[1].category, None);
    assert_eq!(retained.tokens[1].push, None);
    assert_eq!(grammar.tokens[2].transition.push, Some(core::ModeId(1)));
    assert_eq!(grammar.tokens[5].transition.push, Some(core::ModeId(2)));
    assert!(grammar.tokens[4].transition.pop && grammar.tokens[6].transition.pop);
    assert!(grammar.modes[1].raw && !grammar.modes[2].raw);
    assert_eq!(name(&grammar, retained.modes[0].name).spelling, "Quoted");
    assert_eq!(name(&grammar, retained.modes[1].name).spelling, "Raw");
    assert_eq!(
        name(&grammar, retained.tokens[3].name).equality_class,
        name(&grammar, retained.tokens[5].name).equality_class
    );
    assert_eq!(grammar.tokens[4].name, "Quoted/End");
    assert_eq!(grammar.tokens[6].name, "Raw/End");
    grammar
        .validate()
        .expect("actual execution bindings validate");
}

#[test]
fn ddl_token_observations_follow_append_receipts_and_unqualified_mode_variants() {
    use mettail_prattail::automata::TokenKind as K;
    use mettail_prattail::wpda_owned::token_bindings::OwnedTokenBindings;
    let grammar = value_to_core(&modal_value()).expect("modal declaration source lowers");
    let observations =
        OwnedTokenBindings::new(&grammar).expect("flat DDL retains complete token observations");
    let expected = [
        K::Ident,
        K::Integer,
        K::Custom("Word".into()),
        K::Custom("Bare".into()),
        K::Custom("End".into()),
        K::Custom("Nest".into()),
        K::Custom("End".into()),
    ];
    for (index, expected) in expected.into_iter().enumerate() {
        assert_eq!(
            observations
                .resolve(core::TokenId(index as u32), "text")
                .expect("each append has its source observation"),
            expected
        );
    }
    assert_eq!(grammar.tokens[1].name, "literal/Number/0");
    assert_eq!(grammar.tokens[4].name, "Quoted/End");
}

#[test]
fn ddl_token_observations_preserve_boolean_value_and_original_variant_winner() {
    use mettail_prattail::automata::TokenKind as K;
    use mettail_prattail::wpda_owned::token_bindings::OwnedTokenBindings;
    let grammar = value_to_core(&language([
        ("types", l([native_type("Flag", "bool"), native_type("Number", "i64")])),
        ("literals", l([literal("Flag")])),
        (
            "tokens",
            l([m([
                ("name", s("Integer")),
                ("pattern", s("words")),
                ("priority", RhoValue::Integer(-300)),
            ])]),
        ),
    ]))
    .expect("DDL execution priority remains signed and unchanged");
    let observations = OwnedTokenBindings::new(&grammar)
        .expect("source projection does not fabricate an eight-bit priority");
    assert_eq!(
        observations
            .resolve(core::TokenId(1), "true")
            .expect("Boolean source receipt"),
        K::True
    );
    assert_eq!(
        observations
            .resolve(core::TokenId(1), "false")
            .expect("Boolean source receipt"),
        K::False
    );
    assert_eq!(
        observations
            .resolve(core::TokenId(1), "other")
            .expect("original Boolean text expression"),
        K::False
    );
    assert_eq!(
        observations
            .resolve(core::TokenId(2), "words")
            .expect("original builtin variant wins the Custom collision"),
        K::Integer
    );
    assert_eq!(grammar.tokens[2].priority, -300);
    assert_eq!(grammar.tokens[2].pattern, core::TokenPattern::Regex("words".into()));
}

#[test]
fn ddl_token_observations_do_not_publish_partial_collection_metadata() {
    let grammar = value_to_core(&language([(
        "types",
        l([
            s("Expr"),
            m([
                ("name", s("Exprs")),
                ("carrier", l([s("vec"), s("Expr")])),
                ("collection", m([("kind", s("list"))])),
            ]),
        ]),
    )]))
    .expect("existing collection lowering remains accepted");
    let mut expected = structural_terminal_roster();
    expected.insert("list".into());
    assert_eq!(fixed_terminal_roster(&grammar), expected);
}

#[test]
fn ddl_token_observations_reuse_original_simple_list_separator_roster() {
    use mettail_prattail::automata::TokenKind;
    use mettail_prattail::wpda_owned::token_bindings::OwnedTokenBindings;
    for separator in [";", "::", "λ", ""] {
        let value = language([
            ("types", l([s("Expr")])),
            (
                "terms",
                l([
                    m([
                        ("label", s("Atom")),
                        ("category", s("Expr")),
                        ("context", l([])),
                        ("syntax", l([l([s("lit"), s("a")])])),
                    ]),
                    m([
                        ("label", s("Pieces")),
                        ("category", s("Expr")),
                        ("context", l([l([s("param"), s("pieces"), l([s("vec"), s("Expr")])])])),
                        (
                            "syntax",
                            l([
                                l([s("lit"), s("box(")]),
                                l([s("sep"), s("pieces"), s(separator)]),
                                l([s("lit"), s(")")]),
                            ]),
                        ),
                    ]),
                ]),
            ),
        ]);
        let grammar = value_to_core(&value).expect("nonbinding typed list source lowers unchanged");
        let observations = OwnedTokenBindings::new(&grammar)
            .expect("direct List(Base) Sep has original source projection");
        let actual: std::collections::BTreeSet<_> = grammar
            .tokens
            .iter()
            .filter_map(|token| {
                let core::TokenPattern::Literal(text) = &token.pattern else {
                    return None;
                };
                assert_eq!(
                    observations
                        .resolve(token.id, text)
                        .expect("exact fixed-token append receipt"),
                    TokenKind::Fixed(text.clone())
                );
                Some(text.as_str())
            })
            .collect();
        let mut expected: std::collections::BTreeSet<_> =
            mettail_prattail::lexer::IMPLICIT_STRUCTURAL_TERMINALS
                .iter()
                .copied()
                .collect();
        expected.extend(["a", "box("]);
        if !separator.is_empty() {
            expected.insert(separator);
        }
        assert_eq!(actual, expected, "source separator {separator:?} reaches the actual Core token census, not metadata alone");
    }
}

#[test]
fn authored_declarations_keep_independent_collection_delimiters() {
    let grammar = value_to_core(&language([(
        "types",
        l([
            s("Expr"),
            m([
                ("name", s("Mapping")),
                ("carrier", l([s("map"), s("Expr"), s("Expr")])),
                (
                    "collection",
                    m([
                        ("kind", s("map")),
                        ("open", s("{")),
                        ("sep", s(";")),
                        ("key_val_sep", s("")),
                    ]),
                ),
            ]),
        ]),
    )]))
    .expect("independent optional delimiter fields retain their decoded values");
    let collection = header(&grammar).categories[1]
        .collection
        .as_ref()
        .expect("declared collection metadata is retained");
    assert_eq!(collection.kind, core::CollectionKind::Map);
    assert_eq!(collection.open.as_deref(), Some("{"));
    assert_eq!(collection.close, None);
    assert_eq!(collection.separator.as_deref(), Some(";"));
    assert_eq!(collection.key_value_separator.as_deref(), Some(""));
    assert!(
        matches!(&grammar.categories[1].carrier, core::Carrier::Collection(carrier) if carrier.key == "Expr" && carrier.value.as_deref() == Some("Expr"))
    );
}

#[test]
fn authored_declarations_survive_zero_rule_and_zero_declaration_languages() {
    for types in [l([]), l([s("Expr")])] {
        let grammar =
            value_to_core(&language([("types", types)])).expect("empty rule roster still lowers");
        assert!(grammar.productions.is_empty());
        assert!(header(&grammar).tokens.is_empty() && header(&grammar).modes.is_empty());
        assert_eq!(header(&grammar).categories.len(), grammar.categories.len());
        assert_eq!(bindings(&grammar).categories.len(), grammar.categories.len());
        assert!(bindings(&grammar).tokens.is_empty() && bindings(&grammar).modes.is_empty());
        grammar
            .validate()
            .expect("zero-rule owner and complete empty bindings validate");
    }
}

fn map_mut(value: &mut RhoValue) -> &mut BTreeMap<String, RhoValue> {
    match value {
        RhoValue::Map(fields) => fields,
        other => panic!("structural fixture component must be a map, got {other:?}"),
    }
}

#[test]
fn authored_declarations_exact_value_roundtrip_requires_header_and_binding_fields() {
    let language = value_to_language_core(&modal_value()).expect("schema yields complete language");
    let value = language_core_to_value(&language).expect("retained language encodes structurally");
    let RhoValue::Map(envelope) = &value else {
        panic!("structural language envelope must be a map")
    };
    assert_eq!(envelope.get("core_schema"), Some(&s(LANGUAGE_CORE_VALUE_SCHEMA_CURRENT)));
    let decoded = value_to_language_core(&value).expect("current exact format decodes");
    assert_eq!(decoded, language);
    assert_eq!(
        decoded
            .grammar
            .fingerprint()
            .expect("decoded grammar hashes"),
        language
            .grammar
            .fingerprint()
            .expect("original grammar hashes")
    );
    for missing_header in [false, true] {
        let mut malformed = value.clone();
        let core = map_mut(
            map_mut(&mut malformed)
                .get_mut("core")
                .expect("envelope contains core"),
        );
        let grammar = map_mut(core.get_mut("grammar").expect("language contains grammar"));
        if missing_header {
            let arena = map_mut(
                grammar
                    .get_mut("authored")
                    .expect("grammar contains authored store"),
            );
            assert!(arena.remove("declarations").is_some());
        } else {
            assert!(grammar.remove("authored_bindings").is_some());
        }
        assert!(
            value_to_language_core(&malformed).is_err(),
            "missing retained field must not become absent metadata"
        );
    }
}

#[test]
fn authored_declarations_width_changes_identity_but_omitted_defaults_do_not() {
    let narrow = value_to_core(&language([("types", l([native_type("Number", "i8")]))]))
        .expect("i8 declaration lowers");
    let wide = value_to_core(&language([("types", l([native_type("Number", "i64")]))]))
        .expect("i64 declaration lowers");
    assert_eq!(narrow.categories[0].carrier, wide.categories[0].carrier);
    assert_eq!(narrow.categories[0].scalar, None, "`i8` is not a rholang type");
    assert_eq!(
        wide.categories[0].scalar,
        Some(core::ScalarKind::Int),
        "a sort with a rholang carrier is the ground sort under another name"
    );
    assert_ne!(header(&narrow).categories[0].native, header(&wide).categories[0].native);
    assert_ne!(
        narrow.fingerprint().expect("narrow grammar hashes"),
        wide.fingerprint().expect("wide grammar hashes")
    );
    let shorthand = value_to_core(&language([("types", l([s("Expr")]))]))
        .expect("shorthand dynamic category lowers");
    let explicit = value_to_core(&language([(
        "types",
        l([m([("name", s("Expr")), ("admits_variables", RhoValue::Boolean(true))])]),
    )]))
    .expect("explicit default dynamic category lowers");
    assert_eq!(shorthand, explicit);
    assert_eq!(
        shorthand.fingerprint().expect("shorthand hashes"),
        explicit.fingerprint().expect("explicit defaults hash")
    );
}

fn tag(name: &str, values: impl IntoIterator<Item = RhoValue>) -> RhoValue {
    l(std::iter::once(s(name)).chain(values))
}

fn metadata_term(
    label: &str,
    category: &str,
    params: impl IntoIterator<Item = RhoValue>,
    syntax: impl IntoIterator<Item = RhoValue>,
) -> RhoValue {
    m([
        ("label", s(label)),
        ("category", s(category)),
        ("context", l(params)),
        ("syntax", l(syntax)),
    ])
}

fn structural_terminal_roster() -> BTreeSet<String> {
    mettail_prattail::lexer::IMPLICIT_STRUCTURAL_TERMINALS
        .iter()
        .map(|text| (*text).to_owned())
        .collect()
}

fn fixed_terminal_roster(grammar: &core::GrammarCoreV1) -> BTreeSet<String> {
    use mettail_prattail::automata::TokenKind;
    use mettail_prattail::wpda_owned::token_bindings::OwnedTokenBindings;
    let table = grammar
        .wpda_token_observations
        .as_ref()
        .expect("accepted source publishes a complete table");
    assert_eq!(table.len(), grammar.tokens.len());
    assert!(table.iter().all(Option::is_some));
    let observations = OwnedTokenBindings::new(grammar).expect("complete append receipts");
    grammar
        .tokens
        .iter()
        .filter_map(|token| {
            let core::TokenPattern::Literal(text) = &token.pattern else {
                return None;
            };
            assert_eq!(
                observations
                    .resolve(token.id, text)
                    .expect("fixed append receipt"),
                TokenKind::Fixed(text.clone())
            );
            Some(text.clone())
        })
        .collect()
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn generated_ddl_token_metadata_preserves_binding_roster(
        seed in any::<u16>(),
        has_binder in any::<bool>(),
        multiple in any::<bool>(),
        optional in any::<bool>(),
        separator in prop::sample::select(vec![";", "::", "λ", ""]),
    ) {
        let home = format!("Expr{seed}");
        let domain = format!("Name{seed}");
        let data = format!("Data{seed}");
        let prefix = format!("holder{seed}(");
        let arrow = tag("arrow", [s(&domain), s(&home)]);
        let mut params = vec![tag("param", [s("f"), arrow.clone()])];
        let mut syntax = vec![tag("lit", [s(&prefix)]), s("f")];
        if has_binder {
            params.push(tag(if multiple { "binders" } else { "binder" }, [s("x"), s("body"), arrow]));
            syntax.push(if multiple { tag("sep", [s("x"), s(separator)]) } else { s("x") });
            syntax.push(s("body"));
        } else {
            params.push(tag("param", [s("body"), s(&home)]));
            syntax.push(s("body"));
        }
        syntax.push(tag("lit", [s(")")]));
        if optional {
            params = vec![tag("optional", [l(params)])];
            syntax = vec![tag("opt", [l(syntax)])];
        }
        let value = language([
            ("types", l([
                s(&home), s(&domain),
                m([("name", s(&data)), ("admits_variables", RhoValue::Boolean(false))]),
            ])),
            ("terms", l([
                metadata_term("Atom", &home, [], [tag("lit", [s("a")])]),
                metadata_term("NameAtom", &domain, [], [tag("lit", [s("n")])]),
                metadata_term("Holder", &home, params, syntax),
            ])),
        ]);
        let lowered = value_to_language_core(&value).expect("accepted binder and Arrow source lowers");
        let mut expected = structural_terminal_roster();
        expected.extend(["a".into(), "n".into(), prefix]);
        if has_binder {
            expected.extend(["^".into(), ".".into()]);
            for category in [&home, &domain] {
                expected.insert(format!("${}", category.to_lowercase()));
                expected.insert(format!("$${}(", category.to_lowercase()));
            }
            if multiple && !separator.is_empty() {
                expected.insert(separator.into());
            }
        }
        let actual = fixed_terminal_roster(&lowered.grammar);
        prop_assert!(!actual.contains(&format!("${}", data.to_lowercase())), "data category has no generated single-application terminal");
        prop_assert!(!actual.contains(&format!("$${}(", data.to_lowercase())), "data category has no generated multiple-application terminal");
        prop_assert_eq!(actual, expected);
        let encoded = language_core_to_value(&lowered).expect("complete retained Core encodes");
        let decoded = value_to_language_core(&encoded).expect("complete retained Core decodes");
        prop_assert_eq!(decoded, lowered);
    }

    #[test]
    fn generated_ddl_token_metadata_preserves_operation_and_collection_terminals(
        seed in any::<u16>(),
        custom in any::<bool>(),
        separator in prop::sample::select(vec![";", "::", "λ", ""]),
        key_separator in prop::sample::select(vec![None, Some(":"), Some(""), Some("=>")]),
        optional in any::<bool>(),
    ) {
        let mut expected = structural_terminal_roster();
        let mut types = vec![s("Expr"), s("Name")];
        for (index, (carrier, kind, default_open)) in [
            ("vec", "list", "list"),
            ("bag", "bag", "bag"),
            ("set", "set", "Set"),
            ("map", "map", "map"),
            ("pathmap", "pathmap", "pathmap"),
        ].into_iter().enumerate() {
            let mapping = index >= 3;
            let mut collection = m([("kind", s(kind))]);
            if custom {
                let prefix = format!("c{seed}_{index}");
                let close = format!("end{seed}_{index}");
                map_mut(&mut collection).extend([
                    ("open".into(), s(&format!("{prefix}((("))),
                    ("close".into(), s(&close)),
                    ("sep".into(), s(separator)),
                ]);
                expected.extend([prefix, close]);
                if !separator.is_empty() {
                    expected.insert(separator.into());
                }
            } else {
                expected.insert(default_open.into());
            }
            if mapping {
                if let Some(text) = key_separator {
                    map_mut(&mut collection).insert("key_val_sep".into(), s(text));
                }
                expected.insert(key_separator.unwrap_or(":").into());
            }
            types.push(m([
                ("name", s(&format!("Collection{index}"))),
                ("carrier", if mapping { l([s(carrier), s("Name"), s("Expr")]) } else { l([s(carrier), s("Expr")]) }),
                ("admits_variables", RhoValue::Boolean(false)),
                ("collection", collection),
            ]));
        }
        let list_params = || vec![
            tag("param", [s("xs"), tag("vec", [s("Expr")])]),
            tag("param", [s("ys"), tag("vec", [s("Expr")])]),
        ];
        let mapped = |body| tag("map", [tag("zip", [s("xs"), s("ys")]), l([s("x"), s("y")]), l(body)]);
        let mut direct = vec![tag("lit", [s("direct")]), tag("sep", [s("xs"), s(separator)]), tag("sep", [s("ys"), s(separator)])];
        if optional {
            direct = vec![tag("opt", [l(direct)])];
        }
        let flat_body = || vec![s("x"), tag("lit", [s("pair")]), s("y")];
        let value = language([
            ("types", l(types)),
            ("terms", l([
                metadata_term("Atom", "Expr", [], [tag("lit", [s("a")])]),
                metadata_term("NameAtom", "Name", [], [tag("lit", [s("n")])]),
                metadata_term("Direct", "Expr", if optional { vec![tag("optional", [l(list_params())])] } else { list_params() }, direct),
                metadata_term("Mapped", "Expr", list_params(), [tag("lit", [s("mapped")]), mapped(flat_body())]),
                metadata_term("Chained", "Expr", list_params(), [tag("lit", [s("chained")]), tag("sep", [mapped(flat_body()), s(separator)])]),
            ])),
        ]);
        expected.extend(["a", "n", "direct", "mapped", "pair", "chained"].map(str::to_owned));
        if !separator.is_empty() {
            expected.insert(separator.into());
        }
        let grammar = value_to_core(&value).expect("supported original syntax and native collections lower");
        prop_assert_eq!(fixed_terminal_roster(&grammar), expected);
        for index in 3..5 {
            let declaration = header(&grammar).categories[index + 2].collection.as_ref().unwrap();
            prop_assert_eq!(declaration.key_value_separator.as_deref(), key_separator);
            prop_assert!(matches!(&grammar.categories[index + 2].carrier,
                core::Carrier::Collection(carrier) if carrier.key == "Name" && carrier.value.as_deref() == Some("Expr")),
                "Map and PathMap retain unequal key and value categories");
        }
        let unsupported = language([
            ("types", l([s("Expr")])),
            ("terms", l([metadata_term("Unsupported", "Expr", list_params(), [
                tag("lit", [s("retained")]),
                tag("sep", [mapped(vec![tag("opt", [l([tag("lit", [s("?")]), s("x")])]), s("y")]), s(separator)]),
            ])])),
        ]);
        let schema = super::decode(&unsupported).expect("canonical nested operation source decodes");
        let captured = super::authored_capture::capture_language(&schema).expect("original source capture");
        prop_assert!(super::token_observations::prepare(&schema, &captured.store, &captured.roots)
            .expect("source preparation is checked").is_none(), "unsupported original chain publishes no partial metadata");
        let refused = schema.lower().expect("existing Core syntax lowering supports the nested operation");
        prop_assert!(refused.wpda_token_observations.is_none());
        prop_assert!(matches!(mettail_prattail::wpda_owned::token_bindings::OwnedTokenBindings::new(&refused),
            Err(mettail_prattail::wpda_owned::token_bindings::TokenBindingError::MissingTable)),
            "unsupported original chain has no usable partial binding table");
    }

    #[test]
    fn generated_ddl_token_metadata_preserves_guest_mode_receipts(
        seed in any::<u16>(),
        explicit_alias in any::<bool>(),
        raw in any::<bool>(),
    ) {
        use mettail_prattail::automata::TokenKind as K;
        use mettail_prattail::wpda_owned::token_bindings::OwnedTokenBindings;
        let alias = format!("captured{seed}");
        let open = format!("open{seed}");
        let close = format!("close{seed}");
        let mut value = modal_value();
        let RhoValue::List(tokens) = map_mut(&mut value).get_mut("tokens").unwrap() else {
            unreachable!()
        };
        map_mut(&mut tokens[0]).insert("pattern".into(), s(&open));
        let RhoValue::List(modes) = map_mut(&mut value).get_mut("modes").unwrap() else {
            unreachable!()
        };
        map_mut(&mut modes[0]).insert("raw".into(), RhoValue::Boolean(raw));
        let RhoValue::List(tokens) = map_mut(&mut modes[0]).get_mut("tokens").unwrap() else {
            unreachable!()
        };
        map_mut(&mut tokens[0]).insert("pattern".into(), s(&close));
        map_mut(&mut value).insert("terms".into(), l([
            metadata_term("Guest", "Expr", [], [
                tag("tok", [s("Word"), if explicit_alias { s(&alias) } else { RhoValue::Nil }]),
                tag("flt", [s("body"), s(&open), s(&close)]),
            ]),
            metadata_term("Guard", "Expr", [tag("guard", [s("condition")])], [tag("lit", [s("guard")]), s("condition")]),
        ]));
        let grammar = value_to_core(&value).expect("actual guest and guard source lowers with declared modes");
        let mut expected = structural_terminal_roster();
        expected.insert("guard".into());
        prop_assert_eq!(fixed_terminal_roster(&grammar), expected);
        prop_assert_eq!(&header(&grammar).global_tokens, &[0, 1, 2]);
        prop_assert_eq!(&header(&grammar).modes[0].tokens, &[3, 4]);
        prop_assert_eq!(&header(&grammar).modes[1].tokens, &[5]);
        let execution: Vec<_> = bindings(&grammar).tokens.iter().map(|row| row.direct.0).collect();
        prop_assert_eq!(execution, vec![2, 3, 1, 4, 5, 6]);
        prop_assert_eq!(grammar.modes[1].raw, raw);
        prop_assert!(!grammar.modes[2].raw);
        prop_assert_eq!(grammar.tokens[2].transition.push, Some(core::ModeId(1)));
        prop_assert_eq!(&grammar.tokens[2].pattern, &core::TokenPattern::Regex(open.clone()));
        prop_assert_eq!(&grammar.tokens[4].pattern, &core::TokenPattern::Regex(close.clone()));
        prop_assert_eq!(grammar.tokens[5].transition.push, Some(core::ModeId(2)));
        prop_assert!(grammar.tokens[4].transition.pop && grammar.tokens[6].transition.pop);
        let guest = &grammar.productions[0];
        let expected_alias = if explicit_alias { alias.as_str() } else { "__tok_Word" };
        prop_assert!(matches!(&guest.syntax[0], core::SyntaxItem::CaptureToken { token, slot }
            if *token == core::TokenId(2) && slot == expected_alias), "capture alias remains independent of the token variant");
        prop_assert!(matches!(&guest.syntax[1], core::SyntaxItem::ForeignLanguage { slot, open: actual_open, close: actual_close }
            if slot == "body" && actual_open == &open && actual_close == &close), "actual guest delimiters and binding remain exact");
        prop_assert!(matches!(&grammar.productions[1].syntax[1], core::SyntaxItem::Guard { slot }
            if slot == "condition"), "Guard remains a sibling source field");
        let observations = OwnedTokenBindings::new(&grammar).expect("complete source token receipts");
        let kinds = [K::Ident, K::Integer, K::Custom("Word".into()), K::Custom("Bare".into()),
            K::Custom("End".into()), K::Custom("Nest".into()), K::Custom("End".into())];
        for (index, expected_kind) in kinds.iter().enumerate() {
            prop_assert_eq!(&observations.resolve(core::TokenId(index as u32), "text").unwrap(), expected_kind);
        }
        let mut relabeled = grammar.clone();
        for (index, token) in relabeled.tokens.iter_mut().enumerate() {
            token.name = format!("display{seed}_{index}");
            token.category = Some(core::CategoryId(0));
            token.decoder = core::TokenDecoder::Unit;
        }
        let relabeled_observations = OwnedTokenBindings::new(&relabeled).expect("receipt width is unchanged");
        for token in &grammar.tokens {
            prop_assert_eq!(relabeled_observations.resolve(token.id, "text").unwrap(), observations.resolve(token.id, "text").unwrap());
        }
    }
}
