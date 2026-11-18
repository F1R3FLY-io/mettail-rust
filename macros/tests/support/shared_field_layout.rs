use super::*;
use crate::gen::runtime::wpda_codegen::authored_capture::capture_rules;
use crate::gen::term_param_walk::TermParamLeaves;
use mettail_ast::grammar::{rule_fixture, GrammarRule};
use mettail_grammar_core::AuthoredRuleId;
use mettail_prattail::wpda_rule_analysis::authored::AuthoredRuleReader;
use mettail_prattail::wpda_rule_analysis::binder::rule::BinderRuleReader;
use mettail_prattail::wpda_rule_analysis::binder::term_param::TermParamLeaves as SharedLeaves;
use proc_macro2::Span;
use proptest::prelude::*;
use syn::Ident;

fn id(text: &str) -> Ident {
    Ident::new(text, Span::call_site())
}

fn opaque_type(depth: usize) -> TypeExpr {
    let mut ty = TypeExpr::Base(id("Expr"));
    for _ in 0..depth {
        ty = TypeExpr::Arrow {
            domain: Box::new(TypeExpr::Base(id("Name"))),
            codomain: Box::new(ty),
        };
    }
    TypeExpr::Refined {
        var: id("value"),
        base: Box::new(ty),
        predicate_repr: "Accepted(value)".into(),
    }
}

fn original_layout<'a>(
    context: &'a [TermParam],
    syntax: Option<&'a [SyntaxExpr]>,
) -> FieldLayout<'a> {
    let mut declarations = Vec::new();
    recursive_oracle::push_declaration_order(context, false, &mut declarations);
    let Some(syntax) = syntax else {
        return FieldLayout { slots: declarations };
    };
    let selected = context
        .iter()
        .find(|p| matches!(p, TermParam::MultiAbstraction { .. }))
        .or_else(|| {
            context
                .iter()
                .find(|p| matches!(p, TermParam::Abstraction { .. }))
        });
    let mut slots = Vec::new();
    recursive_oracle::walk_pattern(syntax, context, selected, false, &mut slots);
    let reached: Vec<_> = slots
        .iter()
        .filter_map(|slot| match slot.source {
            FieldSlotSource::Param(param) => Some(param),
            _ => None,
        })
        .collect();
    let mut trailing = None;
    for slot in declarations {
        let FieldSlotSource::Param(param) = slot.source else {
            unreachable!()
        };
        if selected.is_some_and(|scope| std::ptr::eq(scope, param)) {
            trailing = Some(slot);
        } else if !reached.iter().any(|seen| std::ptr::eq(*seen, param)) {
            slots.push(slot);
        }
    }
    slots.extend(trailing);
    FieldLayout { slots }
}

type Description = Vec<(String, bool, String, Option<usize>)>;

fn source_kind<P, N: ToString>(source: shared::FieldSlotSource<P, N>) -> String {
    match source {
        shared::FieldSlotSource::Param(_) => "parameter".into(),
        shared::FieldSlotSource::TokenText { kind } => format!("token:{}", kind.to_string()),
        shared::FieldSlotSource::GuestBody { open, close, kind } => {
            format!("guest:{}:{}:{kind:?}", open.to_string(), close.to_string())
        },
    }
}

fn compare(rule: &GrammarRule) -> Description {
    let context = rule.term_context.as_deref().unwrap();
    let original = original_layout(context, rule.syntax_pattern.as_deref());
    let leaves: Vec<_> = TermParamLeaves::new(context, false).collect();
    let expected: Description = original
        .slots
        .iter()
        .map(|slot| {
            let ordinal = match slot.source {
                FieldSlotSource::Param(param) => leaves
                    .iter()
                    .enumerate()
                    .find(|(_, leaf)| std::ptr::eq(leaf.kind.param(), param))
                    .filter(|(_, leaf)| leaf.is_optional == slot.optional)
                    .map(|(ordinal, _)| ordinal),
                _ => None,
            };
            (slot.name.clone(), slot.optional, source_kind(slot.source), ordinal)
        })
        .collect();
    let actual = field_layout(context, rule.syntax_pattern.as_deref());
    assert_eq!(actual.slots.len(), original.slots.len());
    for (actual, original) in actual.slots.iter().zip(&original.slots) {
        if let (FieldSlotSource::Param(actual), FieldSlotSource::Param(original)) =
            (actual.source, original.source)
        {
            assert!(std::ptr::eq(actual, original));
        }
    }
    let macro_description: Description = actual
        .slots
        .iter()
        .map(|slot| {
            (
                slot.name.clone(),
                slot.optional,
                source_kind(slot.source),
                shared::argument_ordinal_in(&MacroBinderSyntaxReader, context, slot),
            )
        })
        .collect();
    assert_eq!(macro_description, expected);
    let captured = capture_rules(std::slice::from_ref(rule)).unwrap();
    let reader = AuthoredRuleReader::new(&captured.store).unwrap();
    let root = AuthoredRuleId(captured.roots[0]);
    let params = reader.term_context(root).unwrap();
    let owned = shared::field_layout_in(&reader, params, reader.syntax_pattern(root));
    let owned_leaves: Vec<_> = SharedLeaves::new(&reader, params, false).collect();
    let owned_description: Description = owned
        .slots
        .iter()
        .map(|slot| {
            let argument = shared::argument_ordinal_in(&reader, params, slot);
            if let (shared::FieldSlotSource::Param(param), Some(argument)) = (slot.source, argument)
            {
                assert_eq!(param, owned_leaves[argument].kind.param());
                assert_eq!(slot.optional, owned_leaves[argument].is_optional);
                let changed = shared::FieldSlot {
                    name: String::new(),
                    source: slot.source,
                    optional: !slot.optional,
                };
                assert_eq!(shared::argument_ordinal_in(&reader, params, &changed), None);
            }
            (slot.name.clone(), slot.optional, source_kind(slot.source), argument)
        })
        .collect();
    assert_eq!(owned_description, expected);
    for name in expected.iter().map(|row| row.0.as_str()).chain(["missing"]) {
        let expected = recursive_oracle::find_param(context, name).and_then(|(param, optional)| {
            leaves
                .iter()
                .position(|leaf| std::ptr::eq(leaf.kind.param(), param))
                .map(|index| (index, optional))
        });
        let actual = shared::find_param_in(&reader, params, name).and_then(|(param, optional)| {
            owned_leaves
                .iter()
                .position(|leaf| leaf.kind.param() == param)
                .map(|index| (index, optional))
        });
        assert_eq!(actual, expected);
    }
    expected
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn shared_layout_matches_original_and_owned_sources(
        declarations in prop::collection::vec((0u8..5, any::<bool>()), 0..9),
        syntax in prop::collection::vec((0u8..20, any::<bool>()), 0..15),
        absent in any::<bool>(), depth in 0usize..5,
    ) {
        let context = declarations.iter().map(|(name, optional)| {
            let param = TermParam::Simple { name: id(&format!("p{name}")), ty: opaque_type(depth) };
            if *optional { TermParam::Optional { params: vec![param] } } else { param }
        }).collect();
        let syntax = syntax.iter().map(|(code, optional)| {
            let name = id(&format!("p{}", code % 5));
            let expr = match code / 5 {
                0 => SyntaxExpr::Param(name),
                1 => SyntaxExpr::TokenKind { name: id("Word"), bind: Some(name) },
                2 => SyntaxExpr::GuestBody {
                    open: id("Open"), close: id("Close"), bind: name, kind: DelimitedRegionKind::Flt,
                },
                _ => SyntaxExpr::Op(PatternOp::Sep { collection: name, separator: ",".into(), source: None }),
            };
            if *optional { SyntaxExpr::Op(PatternOp::Opt { inner: vec![expr] }) } else { expr }
        }).collect();
        compare(&GrammarRule {
            term_context: Some(context), syntax_pattern: (!absent).then_some(syntax),
            ..rule_fixture(id("Layout"), id("Expr"))
        });
    }

    #[test]
    fn selected_first_match_preserves_scope_and_argument_identity(
        multiple in any::<bool>(), repeats in 2usize..7,
        later_optional in any::<bool>(), depth in 1usize..5,
    ) {
        let scope = if multiple {
            TermParam::MultiAbstraction { binder: id("xs"), body: id("same"), ty: opaque_type(depth) }
        } else {
            TermParam::Abstraction { binder: id("x"), body: id("same"), ty: opaque_type(depth) }
        };
        let later = TermParam::Simple { name: id("same"), ty: opaque_type(depth) };
        let later = if later_optional { TermParam::Optional { params: vec![later] } } else { later };
        let result = compare(&GrammarRule {
            term_context: Some(vec![scope, later]),
            syntax_pattern: Some((0..repeats).map(|_| SyntaxExpr::Param(id("same"))).collect()),
            ..rule_fixture(id("Shadow"), id("Expr"))
        });
        prop_assert_eq!(result.iter().map(|row| row.3).collect::<Vec<_>>(), vec![Some(1),Some(0)]);
        prop_assert_eq!(result[0].1, later_optional);
    }
}

#[test]
fn top_level_scope_selection_distinguishes_absent_and_empty_patterns() {
    let scope = |multiple, name: &str| {
        if multiple {
            TermParam::MultiAbstraction {
                binder: id("xs"),
                body: id(name),
                ty: opaque_type(2),
            }
        } else {
            TermParam::Abstraction {
                binder: id("x"),
                body: id(name),
                ty: opaque_type(2),
            }
        }
    };
    let context = vec![
        TermParam::Optional { params: vec![scope(true, "nested")] },
        scope(false, "single"),
        scope(true, "multiple"),
        TermParam::Simple { name: id("last"), ty: opaque_type(3) },
    ];
    for syntax in [None, Some(vec![])] {
        let present = syntax.is_some();
        let result = compare(&GrammarRule {
            term_context: Some(context.clone()),
            syntax_pattern: syntax,
            ..rule_fixture(id("Scopes"), id("Expr"))
        });
        assert_eq!(
            result.iter().map(|row| row.3).collect::<Vec<_>>(),
            if present {
                vec![Some(0), Some(1), Some(3), Some(2)]
            } else {
                vec![Some(0), Some(1), Some(2), Some(3)]
            }
        );
    }
}

#[test]
fn sourced_separators_follow_only_the_existing_map_zip_branch() {
    let zip = || PatternOp::Zip { left: id("left"), right: id("right") };
    let map = |source| PatternOp::Map {
        source: Box::new(source),
        params: vec![id("x")],
        body: vec![],
    };
    for source in [zip(), map(zip()), map(map(zip()))] {
        compare(&GrammarRule {
            term_context: Some(vec![
                TermParam::Simple { name: id("right"), ty: opaque_type(2) },
                TermParam::Simple { name: id("left"), ty: opaque_type(2) },
            ]),
            syntax_pattern: Some(vec![SyntaxExpr::Op(PatternOp::Sep {
                collection: id("ignored"),
                separator: ",".into(),
                source: Some(Box::new(source)),
            })]),
            ..rule_fixture(id("Separated"), id("Expr"))
        });
    }
}
