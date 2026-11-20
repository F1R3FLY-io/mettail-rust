use super::*;
use crate::wpda_rule_analysis::authored::AuthoredRuleReader;
use mettail_grammar_core::{
    AuthoredDelimitedRegionKind, AuthoredName, AuthoredNameId, AuthoredNamesId, AuthoredNode,
    AuthoredOperation, AuthoredOperationId, AuthoredParam, AuthoredParamId, AuthoredParamsId,
    AuthoredRuleStore, AuthoredSyntax, AuthoredSyntaxId, AuthoredType, AuthoredTypeId,
};

fn push(store: &mut AuthoredRuleStore, node: AuthoredNode) -> u32 {
    store.try_push(node).unwrap()
}

fn name(store: &mut AuthoredRuleStore, spelling: &str, equality_class: u32) -> AuthoredNameId {
    AuthoredNameId(push(
        store,
        AuthoredNode::Name(AuthoredName {
            spelling: spelling.into(),
            equality_class,
        }),
    ))
}

struct Fixture {
    store: AuthoredRuleStore,
    params: AuthoredParamsId,
    leaves: Vec<(AuthoredParamId, bool, &'static str)>,
    selected: Option<AuthoredParamId>,
}

fn fixture(choices: &[(usize, bool)], inherited: bool) -> Fixture {
    let mut store = AuthoredRuleStore::new();
    let a = name(&mut store, "a", 1);
    let b = name(&mut store, "β", 1);
    let other_a = name(&mut store, "a", 2);
    let ty = AuthoredTypeId(push(&mut store, AuthoredNode::Type(AuthoredType::Base(a))));
    let arrow = AuthoredTypeId(push(
        &mut store,
        AuthoredNode::Type(AuthoredType::Arrow { domain: ty, codomain: ty }),
    ));
    let definitions = [
        (AuthoredParam::Simple { name: a, ty }, "a"),
        (AuthoredParam::Simple { name: b, ty }, "β"),
        (AuthoredParam::GuardBody { name: a }, "a"),
        (AuthoredParam::Abstraction { binder: a, body: b, ty: arrow }, "β"),
        (AuthoredParam::MultiAbstraction { binder: b, body: a, ty: arrow }, "a"),
        (AuthoredParam::Simple { name: other_a, ty }, "a"),
    ];
    let pool: Vec<_> = definitions
        .into_iter()
        .map(|(definition, spelling)| {
            (AuthoredParamId(push(&mut store, AuthoredNode::Param(definition))), spelling)
        })
        .collect();
    let mut roots = Vec::new();
    let mut leaves = Vec::new();
    for &(index, optional) in choices {
        let (param, spelling) = pool[index];
        leaves.push((param, inherited || optional, spelling));
        if optional {
            let children = AuthoredParamsId(push(&mut store, AuthoredNode::Params(vec![param])));
            let group = AuthoredParamId(push(
                &mut store,
                AuthoredNode::Param(AuthoredParam::Optional { params: children }),
            ));
            let nested = AuthoredParamsId(push(&mut store, AuthoredNode::Params(vec![group])));
            roots.push(AuthoredParamId(push(
                &mut store,
                AuthoredNode::Param(AuthoredParam::Optional { params: nested }),
            )));
        } else {
            roots.push(param);
        }
    }
    let selected = choices
        .iter()
        .find(|&&(index, optional)| index == 4 && !optional)
        .or_else(|| {
            choices
                .iter()
                .find(|&&(index, optional)| index == 3 && !optional)
        })
        .map(|&(index, _)| pool[index].0);
    let params = AuthoredParamsId(push(&mut store, AuthoredNode::Params(roots)));
    Fixture { store, params, leaves, selected }
}

#[derive(Clone, Copy)]
enum Query<'a> {
    Declarations(bool),
    Lookup(&'a str),
    Ordinal(AuthoredParamId, bool),
    Selected,
}

#[derive(Debug, PartialEq, Eq)]
enum Answer {
    Declarations(Vec<(AuthoredParamId, bool, String)>),
    Lookup(Option<(AuthoredParamId, bool)>),
    Ordinal(Option<usize>),
    Selected(Option<AuthoredParamId>),
}

fn run(
    fixture: &Fixture,
    query: Query<'_>,
    refuse: Option<usize>,
) -> (Result<Answer, FieldLayoutError<usize>>, Vec<String>) {
    let reader = AuthoredRuleReader::new(&fixture.store).unwrap();
    let mut calls = Vec::new();
    let mut admit = |event: LayoutEventFor<'_, AuthoredRuleReader<'_>>| {
        let index = calls.len();
        calls.push(format!("{event:?}"));
        if refuse == Some(index) {
            Err(index)
        } else {
            Ok(())
        }
    };
    let result =
        match query {
            Query::Declarations(optional) => {
                try_declaration_order_in(&reader, fixture.params, optional, Vec::new(), &mut admit)
                    .map(|slots| {
                        Answer::Declarations(
                            slots
                                .into_iter()
                                .map(|slot| {
                                    let FieldSlotSource::Param(param) = slot.source else {
                                        panic!("parameter slot")
                                    };
                                    (param, slot.optional, slot.name)
                                })
                                .collect(),
                        )
                    })
            },
            Query::Lookup(name) => {
                try_find_param_in(&reader, fixture.params, name, &mut admit).map(Answer::Lookup)
            },
            Query::Ordinal(param, optional) => try_argument_ordinal_in(
                &reader,
                fixture.params,
                &FieldSlot {
                    name: String::new(),
                    source: FieldSlotSource::Param(param),
                    optional,
                },
                &mut admit,
            )
            .map(Answer::Ordinal),
            Query::Selected => try_selected_scope_param_in(&reader, fixture.params, &mut admit)
                .map(Answer::Selected),
        };
    (result, calls)
}

fn expected(fixture: &Fixture, query: Query<'_>) -> Answer {
    match query {
        Query::Declarations(_) => Answer::Declarations(
            fixture
                .leaves
                .iter()
                .map(|&(param, optional, name)| (param, optional, name.to_owned()))
                .collect(),
        ),
        Query::Lookup(name) => Answer::Lookup(
            fixture
                .leaves
                .iter()
                .find(|(_, _, spelling)| *spelling == name)
                .map(|&(param, optional, _)| (param, optional)),
        ),
        Query::Ordinal(param, optional) => Answer::Ordinal(
            fixture
                .leaves
                .iter()
                .position(|&(candidate, _, _)| candidate == param)
                .filter(|&index| fixture.leaves[index].1 == optional),
        ),
        Query::Selected => Answer::Selected(fixture.selected),
    }
}

proptest::proptest! {
    #![proptest_config(proptest::test_runner::Config::with_cases(64))]

    #[test]
    fn admitted_parameter_callbacks_preserve_source_order_and_first_matches(
        choices in proptest::collection::vec((0usize..6, proptest::bool::ANY), 0..16),
        inherited in proptest::bool::ANY,
    ) {
        let declarations = fixture(&choices, inherited);
        let query = Query::Declarations(inherited);
        assert_eq!(run(&declarations, query, None).0, Ok(expected(&declarations, query)));
        let source = fixture(&choices, false);
        let mut queries = vec![Query::Selected, Query::Lookup("a"), Query::Lookup("β"), Query::Lookup("absent")];
        for &(param, _, _) in &source.leaves {
            queries.push(Query::Ordinal(param, false));
            queries.push(Query::Ordinal(param, true));
        }
        for query in queries {
            assert_eq!(run(&source, query, None).0, Ok(expected(&source, query)));
        }
    }

    #[test]
    fn parameter_callback_refusal_returns_no_result_or_later_callback(
        choices in proptest::collection::vec((0usize..6, proptest::bool::ANY), 0..12),
        operation in 0usize..5,
        optional in proptest::bool::ANY,
    ) {
        let source = fixture(&choices, false);
        let query = match operation {
            0 => Query::Declarations(false),
            1 => Query::Lookup("a"),
            2 => Query::Lookup("absent"),
            3 => Query::Selected,
            _ => source.leaves.last().map(|&(param, _, _)| Query::Ordinal(param, optional))
                .unwrap_or(Query::Selected),
        };
        let (result, events) = run(&source, query, None);
        assert_eq!(result, Ok(expected(&source, query)));
        for index in 0..events.len() {
            let (result, refused) = run(&source, query, Some(index));
            assert_eq!(result, Err(FieldLayoutError::Admission(index)));
            assert_eq!(refused, events[..=index]);
        }
    }
}

#[test]
fn optional_mismatch_stops_before_a_later_matching_handle() {
    let source = fixture(&[(0, false), (0, true), (1, false)], false);
    let query = Query::Ordinal(source.leaves[0].0, true);
    let (answer, events) = run(&source, query, None);
    assert_eq!(answer, Ok(Answer::Ordinal(None)));
    assert!(events.last().unwrap().starts_with("CompareOptional"));
    assert_eq!(
        events
            .iter()
            .filter(|event| event.starts_with("ReadIdentity"))
            .count(),
        2
    );
}

#[test]
fn capture_slot_needs_no_parameter_admission() {
    let source = fixture(&[(0, false)], false);
    let reader = AuthoredRuleReader::new(&source.store).unwrap();
    let kind = reader.name(AuthoredNameId(0));
    let result = try_argument_ordinal_in(
        &reader,
        source.params,
        &FieldSlot {
            name: "a".into(),
            source: FieldSlotSource::TokenText { kind },
            optional: false,
        },
        |_| Err::<(), _>("must not read parameters"),
    );
    assert_eq!(result, Ok(None));
}

#[test]
fn borrowed_spelling_reserves_before_copy_and_slot_publication() {
    let source = fixture(&[(1, false)], false);
    let (_, events) = run(&source, Query::Declarations(false), None);
    let start = events
        .iter()
        .position(|event| event.starts_with("ReadSpelling"))
        .unwrap();
    assert!(events[start + 1..].starts_with(&[
        "ReserveText(2)".into(),
        "CopyText(2)".into(),
        "ReserveSlots(1)".into(),
        "PushSlot".into(),
    ]));
}

type LayoutDescription = Vec<(String, bool, String, Option<AuthoredParamId>)>;

struct LayoutFixture {
    parameters: Fixture,
    syntax: AuthoredSyntaxId,
    expected: LayoutDescription,
}

fn describe_layout<'s>(layout: ReaderLayout<'s, AuthoredRuleReader<'s>>) -> LayoutDescription {
    layout
        .slots
        .into_iter()
        .map(|slot| {
            let (kind, param) = match slot.source {
                FieldSlotSource::Param(param) => ("parameter".into(), Some(param)),
                FieldSlotSource::TokenText { kind } => {
                    (format!("token:{}", kind.to_string()), None)
                },
                FieldSlotSource::GuestBody { open, close, kind } => {
                    (format!("guest:{}:{}:{kind:?}", open.to_string(), close.to_string()), None)
                },
            };
            (slot.name, slot.optional, kind, param)
        })
        .collect()
}

fn syntax_sequence(store: &mut AuthoredRuleStore, items: Vec<AuthoredSyntax>) -> AuthoredSyntaxId {
    AuthoredSyntaxId(push(store, AuthoredNode::Syntax(items)))
}

fn operation(store: &mut AuthoredRuleStore, item: AuthoredOperation) -> AuthoredOperationId {
    AuthoredOperationId(push(store, AuthoredNode::Operation(item)))
}

fn layout_fixture(
    parameters: &[(usize, bool)],
    syntax: &[(usize, bool)],
    absent: bool,
) -> LayoutFixture {
    let mut parameters = fixture(parameters, false);
    let store = &mut parameters.store;
    let a = name(store, "a", 50);
    let beta = name(store, "β", 51);
    let missing = name(store, "absent", 52);
    let aliases = AuthoredNamesId(push(store, AuthoredNode::Names(vec![a, beta])));
    let ignored_body =
        syntax_sequence(store, vec![AuthoredSyntax::TokenKind { name: beta, bind: None }]);
    let zip = operation(store, AuthoredOperation::Zip { left: a, right: beta });
    let map = operation(
        store,
        AuthoredOperation::Map {
            source: zip,
            params: aliases,
            body: ignored_body,
        },
    );
    let other = operation(store, AuthoredOperation::Unsupported { tag: 7 });
    let bad_map = operation(
        store,
        AuthoredOperation::Map {
            source: other,
            params: aliases,
            body: ignored_body,
        },
    );
    let mut items = Vec::new();
    let mut expected = Vec::new();
    for &(code, optional) in syntax {
        let (mut expr, query, capture) = match code {
            0 => (AuthoredSyntax::Param(a), Some("a"), None),
            1 => (AuthoredSyntax::Param(beta), Some("β"), None),
            2 => (AuthoredSyntax::Param(missing), Some("absent"), None),
            3 => (
                AuthoredSyntax::TokenKind { name: beta, bind: Some(a) },
                None,
                Some(("a", "token:β")),
            ),
            4 => (
                AuthoredSyntax::TokenKind { name: beta, bind: None },
                None,
                Some(("__tok_β", "token:β")),
            ),
            5 => (
                AuthoredSyntax::GuestBody {
                    open: a,
                    close: beta,
                    bind: a,
                    kind: AuthoredDelimitedRegionKind::Flt,
                },
                None,
                Some(("a", "guest:a:β:Flt")),
            ),
            6 => (
                AuthoredSyntax::Op(operation(
                    store,
                    AuthoredOperation::Sep {
                        collection: beta,
                        separator: ";".into(),
                        source: None,
                    },
                )),
                Some("β"),
                None,
            ),
            7 => (
                AuthoredSyntax::Op(operation(
                    store,
                    AuthoredOperation::Sep {
                        collection: missing,
                        separator: ";".into(),
                        source: Some(map),
                    },
                )),
                Some("a"),
                None,
            ),
            8 => (
                AuthoredSyntax::Op(operation(
                    store,
                    AuthoredOperation::Sep {
                        collection: a,
                        separator: ";".into(),
                        source: Some(other),
                    },
                )),
                None,
                None,
            ),
            9 => (
                AuthoredSyntax::Op(operation(
                    store,
                    AuthoredOperation::Sep {
                        collection: a,
                        separator: ";".into(),
                        source: Some(bad_map),
                    },
                )),
                None,
                None,
            ),
            10 => (AuthoredSyntax::Op(map), None, None),
            _ => (AuthoredSyntax::Literal("literal".into()), None, None),
        };
        if optional {
            for _ in 0..2 {
                let inner = syntax_sequence(store, vec![expr]);
                expr = AuthoredSyntax::Op(operation(store, AuthoredOperation::Opt { inner }));
            }
        }
        items.push(expr);
        if let Some(query) = query {
            if let Some(&(param, declared_optional, spelling)) = parameters
                .leaves
                .iter()
                .find(|(_, _, spelling)| *spelling == query)
            {
                if parameters.selected != Some(param) {
                    expected.push((
                        spelling.into(),
                        declared_optional,
                        "parameter".into(),
                        Some(param),
                    ));
                }
            }
        }
        if let Some((name, kind)) = capture {
            expected.push((name.into(), optional, kind.into(), None));
        }
    }
    let syntax = syntax_sequence(store, items);
    let declaration = |&(param, optional, spelling): &(AuthoredParamId, bool, &str)| {
        (spelling.into(), optional, "parameter".into(), Some(param))
    };
    if absent {
        expected = parameters.leaves.iter().map(declaration).collect();
    } else {
        let reached: Vec<_> = expected.iter().filter_map(|slot| slot.3).collect();
        expected.extend(
            parameters
                .leaves
                .iter()
                .filter(|(param, _, _)| {
                    parameters.selected != Some(*param) && !reached.contains(param)
                })
                .map(declaration),
        );
        if let Some(last) = parameters
            .leaves
            .iter()
            .rfind(|(param, _, _)| parameters.selected == Some(*param))
        {
            expected.push(declaration(last));
        }
    }
    LayoutFixture { parameters, syntax, expected }
}

fn run_layout(
    source: &LayoutFixture,
    absent: bool,
    refuse: Option<usize>,
) -> (Result<LayoutDescription, FieldLayoutError<usize>>, Vec<String>) {
    let reader = AuthoredRuleReader::new(&source.parameters.store).unwrap();
    let mut events = Vec::new();
    let result = try_field_layout_in(
        &reader,
        source.parameters.params,
        (!absent).then_some(source.syntax),
        |event| {
            let index = events.len();
            events.push(format!("{event:?}"));
            if refuse == Some(index) {
                Err(index)
            } else {
                Ok(())
            }
        },
    )
    .map(describe_layout);
    (result, events)
}

proptest::proptest! {
    #![proptest_config(proptest::test_runner::Config::with_cases(64))]

    #[test]
    fn admitted_layout_preserves_complete_source_behavior(
        parameters in proptest::collection::vec((0usize..6, proptest::bool::ANY), 0..12),
        syntax in proptest::collection::vec((0usize..12, proptest::bool::ANY), 0..12),
        absent in proptest::bool::ANY,
    ) {
        let source = layout_fixture(&parameters, &syntax, absent);
        let (result, events) = run_layout(&source, absent, None);
        assert_eq!(result, Ok(source.expected.clone()));
        assert_eq!(events.last().map(String::as_str), Some("PublishLayout"));
        let reader = AuthoredRuleReader::new(&source.parameters.store).unwrap();
        assert_eq!(describe_layout(field_layout_in(&reader, source.parameters.params,
            (!absent).then_some(source.syntax))), source.expected);
    }

    #[test]
    fn full_layout_refusal_returns_no_result_or_later_callback(
        parameters in proptest::collection::vec((0usize..6, proptest::bool::ANY), 0..5),
        syntax in proptest::collection::vec((0usize..12, proptest::bool::ANY), 0..5),
        absent in proptest::bool::ANY,
    ) {
        let source = layout_fixture(&parameters, &syntax, absent);
        let (result, events) = run_layout(&source, absent, None);
        assert_eq!(result, Ok(source.expected.clone()));
        for index in 0..events.len() {
            let (result, refused) = run_layout(&source, absent, Some(index));
            assert_eq!(result, Err(FieldLayoutError::Admission(index)));
            assert_eq!(refused, events[..=index]);
        }
    }
}

#[test]
fn complete_layout_covers_all_branches_and_every_refusal_site() {
    let syntax: Vec<_> = (0..12)
        .flat_map(|code| [(code, false), (code, true)])
        .collect();
    let source =
        layout_fixture(&[(4, false), (0, false), (1, true), (4, true), (2, false)], &syntax, false);
    let (result, events) = run_layout(&source, false, None);
    assert_eq!(result, Ok(source.expected.clone()));
    for site in [
        "ReadSyntaxLength",
        "ReadSyntaxIndex",
        "ReadOperation",
        "ReadMapZip",
        "ReserveWork",
        "PushWork",
        "PopWork",
        "ReserveReached",
        "InsertReached",
        "ContainsReached",
        "SetTrailing",
        "CheckTextSize",
        "PublishLayout",
    ] {
        assert!(events.iter().any(|event| event.starts_with(site)), "{site}");
    }
    for index in 0..events.len() {
        let (result, refused) = run_layout(&source, false, Some(index));
        assert_eq!(result, Err(FieldLayoutError::Admission(index)));
        assert_eq!(refused, events[..=index]);
    }
    assert!(source.expected.last().unwrap().1);
}

#[test]
fn token_prefix_uses_utf8_bytes_and_reserves_before_copy() {
    let source = layout_fixture(&[], &[(4, false)], false);
    let (result, events) = run_layout(&source, false, None);
    assert_eq!(result, Ok(source.expected));
    let index = events
        .iter()
        .position(|event| event.starts_with("CheckTextSize"))
        .unwrap();
    assert_eq!(
        &events[index..index + 6],
        &[
            "CheckTextSize { prefix: 6, bytes: 2 }",
            "ReserveText(8)",
            "CopyText(6)",
            "CopyText(2)",
            "ReserveSlots(1)",
            "PushSlot",
        ]
    );
}
