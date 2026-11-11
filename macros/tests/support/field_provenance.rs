use super::*;
use crate::gen::capture::FieldSlotSource;
use crate::gen::term_param_walk::TermParamLeaves;
use mettail_ast::grammar::{DelimitedRegionKind, GrammarItem, PatternOp, SyntaxExpr, TermParam};
use mettail_ast::types::TypeExpr;
use proptest::prelude::*;

fn id(name: &str) -> Ident {
    Ident::new(name, proc_macro2::Span::call_site())
}

fn language() -> LanguageDef {
    syn::parse_str(
        r#"
        name: SourceFields,
        types { Proc Name }
        terms {
            Hold . first:[Name -> Proc], second:[Proc -> Proc] |- "hold" first second : Proc;
        }
        equations {} rewrites {}
    "#,
    )
    .unwrap()
}

fn source_parameter(source: FieldSource<'_>) -> (usize, &TermParam, bool) {
    match source {
        FieldSource::Authored {
            slot: FieldSlotSource::Param(param),
            argument: Some(index),
            optional,
        } => (index, param, optional),
        other => panic!("expected an original parameter: {other:?}"),
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn field_provenance_retains_exact_handles_types_order_and_optionality(
        reverse in any::<bool>(), optional_depth in 0usize..4, function_depth in 0usize..4,
        predicate in "[a-z]{0,12}", guest in any::<bool>(),
    ) {
        let mut language = language();
        let rule = &mut language.terms[0];
        let mut params = rule.term_context.take().unwrap();
        for param in &mut params {
            let TermParam::Simple { ty, .. } = param else { unreachable!() };
            for _ in 0..function_depth {
                *ty = TypeExpr::Arrow { domain: Box::new(TypeExpr::Base(id("Name"))), codomain: Box::new(ty.clone()) };
            }
            *ty = TypeExpr::Refined { var: id("value"), base: Box::new(ty.clone()), predicate_repr: predicate.clone() };
        }
        for _ in 0..optional_depth { params = vec![TermParam::Optional { params }]; }
        rule.term_context = Some(params);
        let order = if reverse { ["second", "first"] } else { ["first", "second"] };
        let fields = order.iter().map(|name| SyntaxExpr::Param(id(name))).collect();
        let capture = if guest { SyntaxExpr::GuestBody { open: id("Open"), close: id("Close"), bind: id("raw"), kind: DelimitedRegionKind::Flt } }
            else { SyntaxExpr::TokenKind { name: id("Identifier"), bind: Some(id("raw")) } };
        let mut syntax = vec![capture];
        if optional_depth == 0 { syntax.extend(fields); }
        else { syntax.push(SyntaxExpr::Op(PatternOp::Opt { inner: fields })); }
        rule.syntax_pattern = Some(syntax);
        let original = &language.terms[0];
        let leaves: Vec<_> = TermParamLeaves::new(original.term_context.as_ref().unwrap(), false).collect();
        let layout = SemanticAdapterLayout::derive(&language).unwrap();
        let proc = layout.category(&id("Proc")).unwrap();
        let variant = proc.variant(&id("Hold")).unwrap();
        prop_assert!(std::ptr::eq(variant.provenance().rule.unwrap(), original), "source association changed");
        prop_assert_eq!(variant.fields().len(), 3);
        prop_assert!(matches!(variant.fields()[0].source(), FieldSource::Authored { argument: None, slot: FieldSlotSource::TokenText { .. } | FieldSlotSource::GuestBody { .. }, .. }), "source association changed");
        for (position, expected) in if reverse { [1, 0] } else { [0, 1] }.into_iter().enumerate() {
            let field = &variant.fields()[position + 1];
            let (argument, param, optional) = source_parameter(field.source());
            prop_assert_eq!(field.index(), position + 1);
            prop_assert_eq!(argument, expected);
            prop_assert!(std::ptr::eq(param, leaves[expected].kind.param()), "source association changed");
            prop_assert!(!std::ptr::eq(param, leaves[1 - expected].kind.param()), "source association changed");
            prop_assert_eq!(optional, optional_depth > 0);
            prop_assert_eq!(field.field().category.to_string(), "Proc");
            prop_assert_eq!(field.field().is_optional, optional_depth > 0);
            prop_assert_eq!(field.projection(), if optional { SemanticFieldProjection::OptionalChild } else { SemanticFieldProjection::Child });
            let TermParam::Simple { ty, .. } = param else { unreachable!() };
            prop_assert!(matches!(ty, TypeExpr::Refined { predicate_repr, .. } if predicate_repr == &predicate), "source association changed");
        }
        for (ordinal, generated) in proc.variants().iter().enumerate().skip(1) {
            prop_assert!(generated.provenance().rule.is_none(), "source association changed");
            prop_assert_eq!(generated.provenance().generated_ordinal, Some(ordinal));
            for field in generated.fields() {
                prop_assert!(matches!(field.source(), FieldSource::Generated { index } if index == field.index()), "source association changed");
            }
        }
    }

    #[test]
    fn field_provenance_keeps_selected_and_optional_scope_sources_distinct(
        multiple in any::<bool>(), optional in any::<bool>(), capture in 0u8..3,
    ) {
        let mut language = language();
        let rule = &mut language.terms[0];
        let ty = TypeExpr::Arrow {
            domain: Box::new(if multiple { TypeExpr::MultiBinder(Box::new(TypeExpr::Base(id("Name")))) } else { TypeExpr::Base(id("Name")) }),
            codomain: Box::new(TypeExpr::Base(id("Proc"))),
        };
        let scope = if multiple { TermParam::MultiAbstraction { binder: id("xs"), body: id("body"), ty } }
            else { TermParam::Abstraction { binder: id("x"), body: id("body"), ty } };
        let first = rule.term_context.take().unwrap().remove(0);
        rule.term_context = Some(vec![first, if optional { TermParam::Optional { params: vec![scope] } } else { scope }]);
        let captured = capture != 0 && !optional;
        rule.syntax_pattern = if captured {
            let token = if capture == 1 { SyntaxExpr::TokenKind { name: id("Identifier"), bind: Some(id("raw")) } }
                else { SyntaxExpr::GuestBody { open: id("Open"), close: id("Close"), bind: id("raw"), kind: DelimitedRegionKind::Flt } };
            Some(vec![token, SyntaxExpr::Param(id("first")), SyntaxExpr::Param(id("body"))])
        } else { None };
        let original = &language.terms[0];
        let leaves: Vec<_> = TermParamLeaves::new(original.term_context.as_ref().unwrap(), false).collect();
        let layout = SemanticAdapterLayout::derive(&language).unwrap();
        let category = layout.category(&id("Proc")).unwrap();
        let variant = category.variant(&id("Hold")).unwrap();
        let scope_source = if optional {
            prop_assert!(variant.provenance().scope.is_none(), "source association changed");
            prop_assert_eq!(variant.fields().len(), 2);
            variant.fields()[1].source()
        } else {
            prop_assert_eq!(variant.fields().len(), 1 + usize::from(captured));
            variant.provenance().scope.unwrap()
        };
        let (ordinal, param, is_optional) = source_parameter(scope_source);
        prop_assert_eq!(ordinal, 1);
        prop_assert_eq!(is_optional, optional);
        prop_assert!(std::ptr::eq(param, leaves[1].kind.param()), "source association changed");
        prop_assert_eq!(matches!(param, TermParam::MultiAbstraction { .. }), multiple);
        prop_assert!(!matches!(param, TermParam::Simple { .. }), "source association changed");
        prop_assert!(std::ptr::eq(source_parameter(variant.fields()[usize::from(captured)].source()).1, leaves[0].kind.param()), "source association changed");
    }

    #[test]
    fn field_provenance_preserves_legacy_item_positions(prefix in 0usize..5) {
        let mut language = language();
        let rule = &mut language.terms[0];
        rule.term_context = None;
        rule.syntax_pattern = None;
        rule.items = (0..prefix).map(|_| GrammarItem::Terminal("(".into())).collect();
        rule.items.push(GrammarItem::NonTerminal { ident: id("Name"), kind: NonTerminalKind::Category });
        rule.items.push(GrammarItem::Terminal(",".into()));
        rule.items.push(GrammarItem::NonTerminal { ident: id("Proc"), kind: NonTerminalKind::Category });
        let layout = SemanticAdapterLayout::derive(&language).unwrap();
        let category = layout.category(&id("Proc")).unwrap();
        let variant = category.variant(&id("Hold")).unwrap();
        prop_assert_eq!(variant.fields().len(), 2);
        for (field, expected) in variant.fields().iter().zip([prefix, prefix + 2]) {
            let FieldSource::Item { index, item } = field.source() else { panic!("legacy item source lost") };
            prop_assert_eq!(index, expected);
            prop_assert!(std::ptr::eq(item, &language.terms[0].items[expected]), "source association changed");
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn field_provenance_sequence_census_covers_generated_fields_and_preserves_authored_order(
        suffix in any::<u16>(), reverse in any::<bool>(), functions in any::<bool>(), copies in 0usize..4,
    ) {
        let first = format!("Left{suffix}");
        let second = format!("Right{suffix}");
        let types = if reverse { format!("{second} {first}") } else { format!("{first} {second}") };
        let mut terms = format!(r#"First . |- "a" : {first}; Second . |- "b" : {second};"#);
        for index in 0..copies {
            terms.push_str(&format!(r#"Batch{index} . values:Vec({second}) |- "batch{index}" "[" values.*sep(",") "]" : {first};"#));
        }
        if functions {
            terms.push_str(&format!(r#"Hold . value:[{first} -> {second}] |- "hold" value : {second};"#));
        }
        let language: LanguageDef = syn::parse_str(&format!(
            "name: SequenceCensus, types {{ {types} }}, terms {{ {terms} }}, equations {{}}, rewrites {{}},"
        )).unwrap();
        let layout = SemanticAdapterLayout::derive(&language).unwrap();
        let actual: Vec<_> = layout.ordered_sequence_elements().map(ToString::to_string).collect();
        let expected = if functions {
            if copies > 0 || reverse { vec![second.clone(), first.clone()] }
            else { vec![first.clone(), second.clone()] }
        } else if copies > 0 { vec![second.clone()] } else { vec![] };
        prop_assert_eq!(&actual, &expected);
        prop_assert_eq!(actual.iter().collect::<BTreeSet<_>>().len(), actual.len());
        for category in layout.categories() {
            for domain in [&first, &second] {
                let label = id(&format!("MApply{domain}"));
                let variant = category.variant(&label);
                prop_assert_eq!(variant.is_some(), functions);
                if let Some(variant) = variant {
                    prop_assert_eq!(variant.fields()[1].projection(), SemanticFieldProjection::OrderedSequence);
                    prop_assert_eq!(variant.fields()[1].field().category.to_string(), domain.clone());
                    prop_assert!(variant.all_fields_invertible());
                }
            }
        }
    }
}
