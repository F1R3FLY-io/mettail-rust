use super::*;
use crate::canonical::{value_to_language_core, LanguageValueResolver};
use crate::schema::{decode, decode_composed, decode_type_expr_with_aliases, to_core_value};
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
fn fields(value: &mut RhoValue) -> &mut BTreeMap<String, RhoValue> {
    let RhoValue::Map(fields) = value else {
        panic!("map fixture")
    };
    fields
}
fn tagged(tag: &str, values: impl IntoIterator<Item = RhoValue>) -> RhoValue {
    l(std::iter::once(s(tag)).chain(values))
}
fn alias(value: RhoValue) -> RhoValue {
    tagged("rewrite", [value])
}
fn graph(name: &str, endpoint: &str) -> RhoValue {
    m([("name", s(name)), ("endpoint", s(endpoint))])
}
fn fixture() -> RhoValue {
    m([
        ("mettail", s("language/3")),
        ("name", s("Aliases")),
        ("types", l([s("Expr")])),
        ("rewrite_graphs", l([graph("First", "Expr"), graph("Second", "First")])),
    ])
}
fn observation(ty: &TypeExpr) -> RhoValue {
    match ty {
        TypeExpr::Base(name) => s(name),
        TypeExpr::RewriteAlias(endpoint) => alias(observation(endpoint)),
        TypeExpr::Arrow(domain, codomain) => {
            tagged("arrow", [observation(domain), observation(codomain)])
        },
        TypeExpr::Multi(element) => tagged("multi", [observation(element)]),
        TypeExpr::Collection(kind, key, value) => {
            let tag = match kind {
                core::CollectionKind::List => "vec",
                core::CollectionKind::Bag => "bag",
                core::CollectionKind::Set => "set",
                core::CollectionKind::Map => "map",
                core::CollectionKind::PathMap => "pathmap",
            };
            tagged(
                tag,
                std::iter::once(observation(key))
                    .chain(value.iter().map(|value| observation(value))),
            )
        },
    }
}
fn types() -> impl Strategy<Value = (RhoValue, RhoValue)> {
    prop::sample::select(vec![
        (s("Expr"), s("Expr")),
        (s("First"), s("First")),
        (alias(s("Expr")), s("First")),
        (alias(alias(s("Expr"))), s("Second")),
    ])
    .prop_recursive(4, 40, 2, |inner| {
        prop_oneof![
            (prop::sample::select(vec!["multi", "vec", "bag", "set"]), inner.clone()).prop_map(
                |(tag, (input, expected))| (tagged(tag, [input]), tagged(tag, [expected]))
            ),
            (prop::sample::select(vec!["arrow", "map", "pathmap"]), inner.clone(), inner)
                .prop_map(|(tag, (a, x), (b, y))| (tagged(tag, [a, b]), tagged(tag, [x, y]))),
        ]
    })
}
fn equation_fixture(ty: RhoValue) -> RhoValue {
    let mut value = fixture();
    fields(&mut value).insert(
        "terms".into(),
        l([m([
            ("label", s("Pair")),
            ("category", s("Expr")),
            (
                "context",
                l([tagged("param", [s("a"), s("Expr")]), tagged("param", [s("b"), s("Expr")])]),
            ),
            ("syntax", l([tagged("lit", [s("pair")]), s("a"), s("b")])),
        ])]),
    );
    let evaluate = |name: &str| tagged("eval", [s("f"), s(name)]);
    fields(&mut value).insert(
        "equations".into(),
        l([m([
            ("name", s("Swap")),
            (
                "context",
                l([
                    tagged("typed", [s("x"), ty.clone()]),
                    tagged("typed", [s("y"), ty.clone()]),
                    tagged("typed", [s("f"), tagged("arrow", [ty, s("Expr")])]),
                ]),
            ),
            ("left", tagged("Pair", [evaluate("x"), evaluate("y")])),
            ("right", tagged("Pair", [evaluate("y"), evaluate("x")])),
        ])]),
    );
    value
}
struct Values(RhoValue);
impl LanguageValueResolver for Values {
    fn resolve_language(&self, name: &str) -> Result<Option<RhoValue>, String> {
        Ok((name == "Base").then(|| self.0.clone()))
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    #[test]
    fn canonical_graph_aliases_preserve_recursive_structure((input, expected) in types()) {
        let ordinary = ["Expr"];
        let declarations = [RewriteGraphDeclaration { name: "First", endpoint: "Expr" }, RewriteGraphDeclaration { name: "Second", endpoint: "First" }];
        let registry = RewriteGraphRegistry::admit(&ordinary, &declarations).expect("registry");
        let ty = decode_type_expr_with_aliases(&input, "$.type", true).expect("type");
        let actual = normalize_type(&ty, &ordinary, &registry, "$.type").expect("normalization");
        prop_assert_eq!(observation(&actual), expected.clone());
        prop_assert_eq!(registry.normalize_type(&to_core_value(&input)).expect("shared resolver"), to_core_value(&expected));
        prop_assert_eq!(observation(&normalize_type(&actual, &ordinary, &registry, "$.type").expect("idempotence")), expected);
        prop_assert_eq!(observation(&ty), input);
    }

    #[test]
    fn canonical_graph_aliases_compile_equation_only_sorts((input, expected) in types()) {
        let value = equation_fixture(input);
        let before = value.clone();
        let schema = decode_composed(&value, None).expect("composed schema");
        prop_assert_eq!(observation(&schema.equation_context_types[0][0]), expected.clone());
        let raw = match &value { RhoValue::Map(record) => match &record["equations"] { RhoValue::List(rows) => rows, _ => unreachable!() }, _ => unreachable!() };
        prop_assert_eq!(&schema.equations, raw);
        let mut theory = schema.theory.clone();
        let prepared = schema.complete_theory_signature(&mut theory).expect("signature");
        let actual = value_to_language_core(&value).expect("valid executable equation");
        prop_assert_eq!(actual.theory.equations.len(), 1);
        prop_assert_eq!(actual.grammar.categories.len(), 1);
        let variables = &actual.theory.equations[0].arena.variables;
        prop_assert_eq!(variables.len(), 3);
        prop_assert_eq!(&variables[0].sort, &variables[1].sort);
        prop_assert!(actual.theory.sorts.iter().any(|sort| sort.name == variables[0].sort));
        let explicit = value_to_language_core(&equation_fixture(expected)).expect("explicit named counterpart");
        prop_assert_eq!(&actual, &explicit);
        let RhoValue::Map(record) = &prepared[0] else { unreachable!() };
        let RhoValue::List(context) = &record["context"] else { unreachable!() };
        for (entry, variable) in context.iter().zip(variables) {
            let RhoValue::List(entry) = entry else { unreachable!() };
            prop_assert_eq!(&entry[2], &s(&variable.sort));
        }
        prop_assert_eq!(value, before);
    }

    #[test]
    fn canonical_graph_aliases_preserve_parameter_positions((input, expected) in types(), multiple in any::<bool>()) {
        let mut value = fixture();
        let binder_tag = if multiple { "binders" } else { "binder" };
        fields(&mut value).insert("terms".into(), l([m([
            ("label", s("Holder")), ("category", s("Expr")),
            ("context", l([
                tagged("param", [s("before"), input.clone()]),
                tagged("optional", [l([
                    tagged(binder_tag, [s("x"), s("body"), tagged("arrow", [input.clone(), input.clone()])]),
                    tagged("param", [s("after"), input.clone()]),
                ])]),
            ])),
            ("syntax", l([tagged("lit", [s("holder")])])),
        ])]));
        let pending = decode(&value).expect("fragment decode");
        let Param::Plain { ty, .. } = &pending.terms[0].context[0] else { unreachable!() };
        prop_assert_eq!(observation(ty), input);
        let normalized = decode_composed(&value, None).expect("complete registry");
        let context = &normalized.terms[0].context;
        let Param::Plain { name, ty } = &context[0] else { unreachable!() };
        prop_assert_eq!(name, "before"); prop_assert_eq!(observation(ty), expected.clone());
        let Param::Optional(params) = &context[1] else { unreachable!() };
        let Param::Binder { binder, body, ty, multiple: actual_multiple } = &params[0] else { unreachable!() };
        prop_assert_eq!((binder.as_str(), body.as_str(), *actual_multiple), ("x", "body", multiple));
        prop_assert_eq!(observation(ty), tagged("arrow", [expected.clone(), expected.clone()]));
        let Param::Plain { name, ty } = &params[1] else { unreachable!() };
        prop_assert_eq!(name, "after"); prop_assert_eq!(observation(ty), expected);
        prop_assert_eq!(normalized.types.len(), 1);
    }

    #[test]
    fn canonical_graph_aliases_resolve_after_composition_and_before_exports(seed in any::<u16>()) {
        let root = format!("Renamed{seed}");
        let mut base = equation_fixture(alias(alias(s("Expr"))));
        fields(&mut base).insert("name".into(), s("Base"));
        fields(&mut base).insert("rewrite_graphs".into(), l([graph("Second", "First")]));
        let mut local = fixture();
        fields(&mut local).insert("types".into(), l([]));
        fields(&mut local).insert("rewrite_graphs".into(), l([graph("First", "Expr")]));
        fields(&mut local).insert("extends".into(), l([s("Base")]));
        fields(&mut local).insert("exports".into(), l([l([s("Expr"), s(&root)])]));
        let schema = decode_composed(&local, Some(&Values(base.clone()))).expect("forward aliases");
        prop_assert_eq!(observation(&schema.equation_context_types[0][0]), s("Second"));
        prop_assert_eq!(observation(&schema.equation_context_types[0][2]), tagged("arrow", [s("Second"), s(&root)]));
        let actual = schema.lower_language().expect("exported equation compiles");
        prop_assert_eq!(&actual.grammar.categories[0].name, &root);
        let mut unknown = equation_fixture(alias(s(&root)));
        fields(&mut unknown).insert("exports".into(), l([l([s("Expr"), s(&root)])]));
        prop_assert!(decode_composed(&unknown, None).is_err());
        fields(&mut base).insert("mettail".into(), s("language/2"));
        fields(&mut base).remove("rewrite_graphs");
        prop_assert!(decode_composed(&local, Some(&Values(base))).is_err());
    }

    #[test]
    fn canonical_graph_aliases_preserve_legacy_types((_, named) in types()) {
        let value = equation_fixture(named);
        let schema = decode_composed(&value, None).expect("named types");
        let before: Vec<_> = schema.equation_context_types[0].iter().map(observation).collect();
        let mut repeated = schema;
        repeated.normalize_graph_value_types().expect("repeat normalization");
        prop_assert_eq!(repeated.equation_context_types[0].iter().map(observation).collect::<Vec<_>>(), before);
        for tag in ["multi", "vec", "bag", "set"] {
            let plain = tagged(tag, [s("Expr")]);
            let ordinary = ["Expr"];
            let registry = RewriteGraphRegistry::admit(&ordinary, &[]).expect("legacy registry");
            let ty = super::super::decode_type_expr(&plain, "$.type").expect("legacy type");
            prop_assert_eq!(observation(&normalize_type(&ty, &ordinary, &registry, "$.type").expect("legacy normalization")), plain);
        }
    }
}

#[test]
fn canonical_graph_aliases_reject_invalid_inputs_without_reclassifying_families() {
    for input in [
        tagged("rewrite", []),
        tagged("rewrite", [s("Expr"), s("First")]),
        alias(s("Missing")),
        alias(s("Second")),
        alias(tagged("bag", [s("Expr")])),
        tagged("map", [alias(s("Expr"))]),
        tagged("arrow", [s("Expr")]),
    ] {
        assert!(value_to_language_core(&equation_fixture(input)).is_err());
    }
    let mut ambiguous = equation_fixture(alias(s("Expr")));
    fields(&mut ambiguous)
        .insert("rewrite_graphs".into(), l([graph("First", "Expr"), graph("Second", "Expr")]));
    assert!(value_to_language_core(&ambiguous).is_err());
    for rows in [l([]), l([graph("First", "Missing")]), l([graph("First", "First")])] {
        let mut invalid = equation_fixture(alias(s("Expr")));
        fields(&mut invalid).insert("rewrite_graphs".into(), rows);
        assert!(value_to_language_core(&invalid).is_err());
    }
    let family = tagged("arrow", [s("Expr"), alias(s("Expr"))]);
    assert!(matches!(
        super::super::rule_context::decode_rule_context_type(&family, "$.context", true)
            .expect("legacy family"),
        super::super::rule_context::DecodedRuleContext::RewriteFamily { .. }
    ));
    assert!(super::super::decode_type_expr(&family, "$.context").is_err());
    assert!(decode_type_expr_with_aliases(&family, "$.context", true).is_ok());
    let mut old = equation_fixture(alias(s("Expr")));
    fields(&mut old).insert("mettail".into(), s("language/2"));
    fields(&mut old).remove("rewrite_graphs");
    assert!(decode(&old).is_err());
}

#[test]
fn canonical_graph_aliases_check_exact_equation_context_rosters() {
    let value = equation_fixture(alias(s("Expr")));
    let mut schema = decode_composed(&value, None).expect("schema");
    schema.equation_context_types[0].pop();
    assert!(schema
        .complete_theory_signature(&mut schema.theory.clone())
        .is_err());
    schema.equation_context_types.clear();
    assert!(schema
        .complete_theory_signature(&mut schema.theory.clone())
        .is_err());
    let mut value = fixture();
    fields(&mut value).insert(
        "equations".into(),
        l([m([("name", s("Raw")), ("left", s("x")), ("right", s("x"))])]),
    );
    let schema = decode_composed(&value, None).expect("shape only");
    let prepared = schema
        .complete_theory_signature(&mut schema.theory.clone())
        .expect("empty context");
    assert_eq!(prepared, schema.equations);
}

#[test]
fn canonical_graph_aliases_reject_unresolved_capture_and_physical_categories() {
    let mut value = fixture();
    fields(&mut value).insert(
        "terms".into(),
        l([m([
            ("label", s("Holder")),
            ("category", s("Expr")),
            ("context", l([tagged("param", [s("r"), alias(s("Expr"))])])),
            ("syntax", l([tagged("lit", [s("holder")]), s("r")])),
        ])]),
    );
    let pending = decode(&value).expect("pending schema");
    let failure = pending
        .lower()
        .expect_err("unresolved aliases cannot reach capture");
    assert!(format!("{failure:?}").contains("before authored capture"));
    let normalized = decode_composed(&value, None).expect("normalized schema");
    assert!(normalized.lower().is_err());
    assert_eq!(normalized.types.len(), 1);
}

#[test]
fn canonical_graph_aliases_obey_depth_limits_and_clean_up_on_small_stacks() {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            let ordinary = ["Expr"];
            let declarations = [RewriteGraphDeclaration { name: "First", endpoint: "Expr" }];
            let registry = RewriteGraphRegistry::admit(&ordinary, &declarations).expect("registry");
            let mut value = alias(s("Expr"));
            for _ in 0..2048 {
                value = tagged("multi", [value]);
            }
            assert!(crate::canonical::admit_canonical_value(&value).is_err());
            let decoded =
                decode_type_expr_with_aliases(&value, "$.type", true).expect("iterative reader");
            let normalized = normalize_type(&decoded, &ordinary, &registry, "$.type")
                .expect("iterative normalization");
            let mut current = &normalized;
            let mut depth = 0;
            while let TypeExpr::Multi(element) = current {
                depth += 1;
                current = element;
            }
            assert_eq!(depth, 2048);
            assert!(matches!(current, TypeExpr::Base(name) if name == "First"));
            let too_deep = equation_fixture(value);
            assert!(value_to_language_core(&too_deep).is_err());
        })
        .expect("small stack thread")
        .join()
        .expect("iterative cleanup");
}
