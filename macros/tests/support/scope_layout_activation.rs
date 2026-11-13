use super::*;
use crate::gen::term_ops::subst::{
    collect_category_variant_layouts, variant_kind_from_term_context, FieldSource, VariantKind,
};
use mettail_ast::grammar::rule_fixture;
use mettail_ast::language::LanguageDef;
use proptest::prelude::*;
use quote::format_ident;

fn id(name: &str) -> syn::Ident {
    format_ident!("{}", name)
}
fn base(name: &str) -> TypeExpr {
    TypeExpr::Base(id(name))
}
fn single(binder: &str, body: &str, category: &str) -> TermParam {
    TermParam::Abstraction {
        binder: id(binder),
        body: id(body),
        ty: TypeExpr::Arrow {
            domain: Box::new(base("Name")),
            codomain: Box::new(base(category)),
        },
    }
}
fn multiple(binder: &str, body: &str, category: &str) -> TermParam {
    TermParam::MultiAbstraction {
        binder: id(binder),
        body: id(body),
        ty: TypeExpr::Arrow {
            domain: Box::new(TypeExpr::MultiBinder(Box::new(base("Name")))),
            codomain: Box::new(base(category)),
        },
    }
}
fn context(same_sort: bool, nesting: usize, selected_last: bool) -> Vec<TermParam> {
    let mut optional = TermParam::Optional {
        params: vec![
            TermParam::Simple {
                name: id("c"),
                ty: base(if same_sort { "Term" } else { "Name" }),
            },
            multiple("ys", "d", "Term"),
        ],
    };
    for _ in 0..nesting {
        optional = TermParam::Optional { params: vec![optional] };
    }
    let mut result = vec![
        TermParam::Simple { name: id("a"), ty: base("Term") },
        single("x", "b", "Term"),
        optional,
        multiple("zs", "e", "Term"),
        TermParam::GuardBody { name: id("g") },
    ];
    if selected_last {
        result.swap(3, 4);
    }
    result
}
fn leaf_name(param: &TermParam) -> &syn::Ident {
    match param {
        TermParam::Simple { name, .. } | TermParam::GuardBody { name } => name,
        TermParam::Abstraction { body, .. } | TermParam::MultiAbstraction { body, .. } => body,
        TermParam::Optional { .. } => panic!("expected a parameter leaf"),
    }
}
fn pattern(ctx: &[TermParam], order: &[usize]) -> Vec<SyntaxExpr> {
    let leaves: Vec<_> = TermParamLeaves::new(ctx, false).collect();
    let mut result = vec![SyntaxExpr::TokenKind { name: id("Word"), bind: Some(id("a")) }];
    for &index in order {
        let leaf = &leaves[index % leaves.len()];
        let expr = SyntaxExpr::Param(leaf_name(leaf.kind.param()).clone());
        result.push(if leaf.is_optional {
            SyntaxExpr::Op(PatternOp::Opt { inner: vec![expr] })
        } else {
            expr
        });
    }
    result
}
fn source_index(ctx: &[TermParam], param: &TermParam) -> usize {
    TermParamLeaves::new(ctx, false)
        .position(|leaf| std::ptr::eq(leaf.kind.param(), param))
        .unwrap()
}
fn source_indices(ctx: &[TermParam], slots: &[FieldSlot<'_>]) -> Vec<Option<usize>> {
    slots
        .iter()
        .map(|slot| match slot.source {
            FieldSlotSource::Param(param) => Some(source_index(ctx, param)),
            _ => None,
        })
        .collect()
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]
    #[test]
    fn complete_layout_retains_occurrences_and_original_parameters(
        same_sort in any::<bool>(), nesting in 0usize..5, selected_last in any::<bool>(),
        order in prop::collection::vec(0usize..6, 0..24),
    ) {
        let ctx = context(same_sort, nesting, selected_last);
        let leaves: Vec<_> = TermParamLeaves::new(&ctx, false).collect();
        let sp = pattern(&ctx, &order);
        let layout = field_layout(&ctx, Some(&sp));
        let selected = selected_scope_param(&ctx).unwrap();
        let selected_index = source_index(&ctx, selected);
        let actual = source_indices(&ctx, &layout.slots);
        let mut occurrences = vec![None];
        occurrences.extend(order.iter().copied().filter(|&index| index != selected_index).map(Some));
        prop_assert_eq!(&actual[..occurrences.len()], occurrences.as_slice());
        prop_assert_eq!(actual.last(), Some(&Some(selected_index)));
        for (index, leaf) in leaves.iter().enumerate() {
            let actual_count = actual.iter().filter(|&&item| item == Some(index)).count();
            let observed = order.iter().filter(|&&item| item == index).count();
            prop_assert_eq!(actual_count, if index == selected_index { 1 } else { observed.max(1) });
            for slot in layout.slots.iter().filter(|slot| matches!(slot.source, FieldSlotSource::Param(param) if std::ptr::eq(param, leaf.kind.param()))) {
                prop_assert_eq!(slot.optional, leaf.is_optional);
                prop_assert_eq!(&slot.name, &leaf_name(leaf.kind.param()).to_string());
            }
        }
        prop_assert!(actual.iter().flatten().all(|&index| index < leaves.len()));
        let capture = capture_layout(&ctx, &sp).unwrap();
        prop_assert_eq!(source_indices(&ctx, &capture.slots), actual);
    }

    #[test]
    fn no_pattern_layout_keeps_source_order_and_scope_classification(
        same_sort in any::<bool>(), nesting in 0usize..5, selected_last in any::<bool>(),
    ) {
        let ctx = context(same_sort, nesting, selected_last);
        let layout = field_layout(&ctx, None);
        let count = TermParamLeaves::new(&ctx, false).count();
        prop_assert_eq!(source_indices(&ctx, &layout.slots), (0..count).map(Some).collect::<Vec<_>>());
        let kind = variant_kind_from_term_context(&id("Make"), &ctx, None);
        match kind {
            VariantKind::MultiBinder { pre_scope_fields, binder_cat, body_cat, .. } => {
                prop_assert!(selected_last);
                prop_assert_eq!(pre_scope_fields.len(), count - 1);
                prop_assert_eq!(binder_cat, id("Name"));
                prop_assert_eq!(body_cat, id("Term"));
            },
            VariantKind::Regular { fields, .. } => {
                prop_assert!(!selected_last);
                prop_assert_eq!(fields.len(), count);
                prop_assert_eq!(fields.iter().filter(|field| field.scope.is_some()).count(), 3);
            },
            other => prop_assert!(false, "unexpected classification: {:?}", other),
        }
    }

    #[test]
    fn metadata_and_enums_preserve_storage_source_associations(
        same_sort in any::<bool>(), nesting in 0usize..5,
        order in prop::collection::vec(0usize..6, 0..24),
    ) {
        let ctx = context(same_sort, nesting, false);
        let sp = pattern(&ctx, &order);
        let mut language: LanguageDef = syn::parse_str(
            "name: LayoutProbe, types { Term Name Case }, terms {}, equations {}, rewrites {}"
        ).unwrap();
        let mut rule = rule_fixture(id("Make"), id("Case"));
        rule.term_context = Some(ctx);
        rule.syntax_pattern = Some(sp);
        language.terms.push(rule);
        let ctx = language.terms[0].term_context.as_ref().unwrap();
        let layout = field_layout(ctx, language.terms[0].syntax_pattern.as_deref());
        let (kind, source) = collect_category_variant_layouts(&id("Case"), &language).into_iter()
            .find(|(kind, _)| kind.label() == &id("Make")).unwrap();
        let fields = match kind {
            VariantKind::MultiBinder { pre_scope_fields, .. } => pre_scope_fields,
            other => { prop_assert!(false, "unexpected classification: {:?}", other); unreachable!() },
        };
        prop_assert_eq!(fields.len() + 1, layout.slots.len());
        let provenance: Vec<_> = source.fields.iter().chain(source.scope.iter()).collect();
        prop_assert_eq!(provenance.len(), layout.slots.len());
        for (index, (slot, observed)) in layout.slots.iter().zip(provenance).enumerate() {
            let FieldSource::Authored { slot: observed_slot, argument, optional } = observed else { panic!("lost authored provenance") };
            prop_assert_eq!(slot.optional, *optional);
            match (slot.source, observed_slot) {
                (FieldSlotSource::Param(expected), FieldSlotSource::Param(actual)) => {
                    prop_assert!(std::ptr::eq(expected, *actual));
                    prop_assert_eq!(*argument, Some(source_index(ctx, expected)));
                    if index < fields.len() {
                        prop_assert_eq!(fields[index].is_optional, slot.optional);
                        if let TermParam::Abstraction { .. } | TermParam::MultiAbstraction { .. } = expected {
                            let scope = fields[index].scope.as_ref().unwrap();
                            prop_assert_eq!(&scope.domain, &id("Name"));
                            prop_assert_eq!(scope.multiple, matches!(expected, TermParam::MultiAbstraction { .. }));
                            prop_assert_eq!(&fields[index].category, &id("Term"));
                        }
                    }
                },
                (FieldSlotSource::TokenText { kind: expected }, FieldSlotSource::TokenText { kind: actual }) => {
                    prop_assert!(std::ptr::eq(expected, *actual));
                    prop_assert_eq!(*argument, None);
                },
                _ => prop_assert!(false, "source kind changed"),
            }
        }
        let generated: syn::File = syn::parse2(crate::gen::types::enums::generate_ast_enums(&language)).unwrap();
        let generated_case = generated.items.iter().find_map(|item| match item {
            syn::Item::Enum(item) if item.ident == "Case" => Some(item), _ => None,
        }).unwrap();
        let constructor = generated_case.variants.iter().find(|variant| variant.ident == "Make").unwrap();
        prop_assert_eq!(constructor.fields.len(), layout.slots.len());
    }

    #[test]
    fn sole_collection_classification_preserves_presence(optional in any::<bool>(), capture in any::<bool>()) {
        let param = TermParam::Simple { name: id("items"), ty: TypeExpr::Collection {
            coll_type: mettail_ast::types::CollectionType::Vec, element: Box::new(base("Term")),
        } };
        let ctx = vec![if optional { TermParam::Optional { params: vec![param] } } else { param }];
        let mut syntax = vec![SyntaxExpr::Param(id("items"))];
        if capture { syntax.insert(0, SyntaxExpr::TokenKind { name: id("Word"), bind: Some(id("word")) }); }
        let variant = variant_kind_from_term_context(&id("Items"), &ctx, Some(&syntax));
        prop_assert_eq!(matches!(variant, VariantKind::Collection { .. }), !optional && !capture);
        prop_assert_eq!(matches!(variant, VariantKind::Regular { .. }), optional || capture);
    }
}

const SURFACE_SOURCE: &str = r#"
        name: ScopeActivation,
        options { emit_tests: false, emit_simulator: false, emit_blockly: false },
        types { Term Name Case RepeatedExpr ReorderedExpr },
        tokens {
            Word = "[a-z]+";
            Open = "<" push(guest_body);
            raw mode guest_body { Close = ">" pop; GuestChunk = "[^<>]+"; }
        },
        terms {
            T . |- text@Word : Term;
            N . |- text@Word : Name;
            NameAsTerm . n:Name |- "name-as-term" "(" n ")" : Term;
            TermAsName . t:Term |- "term-as-name" "(" t ")" : Name;
            TermMaybe . *opt(^x.a:[Name -> Term]), t:Term
                |- "term-maybe" *opt("[" x ":" a "]") "(" t ")" : Term;
            DropSingle . ^x.body:[Name -> Term]
                |- "drop-single" "(" tag@Word "," x ":" body ")" : Case;
            DropMultiple . ^[xs].body:[Name* -> Term]
                |- "drop-multiple" "(" tag@Word "," xs.*sep(",") ":" body ")" : Case;
            TermRepeat . a:Term |- "term-repeat" "(" a "," a ")" : Term;
            TermScopes . ^x.a:[Name -> Term], *opt(^[ys].b:[Name* -> Term]), t:Term
                |- "term-scopes" "(" tag@Word *opt("[" ys.*sep(",") ":" b "]") "," t "," x ":" a ")" : Term;
            Pair . a:Term, b:Name |- "pair" "(" b "," a ")" : Case;
            Repeated . a:Term |- "repeat" "(" a "," a ")" : Case;
            Collision . a:Term |- "capture" "(" a@Word "," a ")" : Case;
            Captures . |- "captures" "(" a@Word "," b@Word ")" : Case;
            Interleaved . a:Term, *opt(m:Term), b:Name
                |- "interleaved" "(" b "," tag@Word *opt("[" m "]") "," a ")" : Case;
            Identifiers . text:Ident, *opt(m:Term)
                |- "identifiers" "(" tag@Word *opt("[" m "]") "," text "," text ")" : Case;
            Trailing . ^[ys].body:[Name* -> Term] |- "trailing" body "," ys.*sep(",") : Case;
            RepeatedAtom . |- text@Word : RepeatedExpr;
            RepeatedMinus . a:RepeatedExpr |- a "-" a : RepeatedExpr;
            ReorderedAtom . |- text@Word : ReorderedExpr;
            ReorderedMinus . a:ReorderedExpr, b:ReorderedExpr |- b "-" a : ReorderedExpr;
            Single . a:Term |- "single" a : Case;
            Scopes . ^x.a:[Name -> Term], ^[ys].b:[Name* -> Term], ^z.c:[Name -> Name]
                |- "scopes" "(" x ":" a "," z ":" c "," ys.*sep(",") ":" b ")" : Case;
            Optional . *opt(^x.a:[Name -> Term]), *opt(^[ys].b:[Name* -> Term]), t:Term
                |- "optional" *opt("(" x ":" a ")") *opt("[" ys.*sep(",") ":" b "]") "(" t ")" : Case;
            OptionalAfter . t:Term, *opt(^x.a:[Name -> Term])
                |- "after" "(" t ")" *opt("(" x ":" a ")") : Case;
            Nested . *opt(*opt(^x.a:[Name -> Term]))
                |- "nested" *opt("{" mark@Word *opt("(" x ":" a ")") "}") : Case;
            Guest . *opt(?guard:Guard)
                |- "guest" *opt("(" *flt(body, Open, Close) "," guard ")") : Case;
        }, equations {}, rewrites {}
    "#;

fn surface_language() -> LanguageDef {
    syn::parse_str(SURFACE_SOURCE).unwrap()
}

fn native_language() -> LanguageDef {
    let mut language: LanguageDef = syn::parse_str(r#"
        name: CaptureActivation,
        types { ![i64] as Scalar },
        tokens { Word = "[a-z]+"; },
        terms {
            Combine . a:Scalar, ^x.body:[Scalar -> Scalar], b:Scalar
                |- "combine" tag@Word b a : Scalar ![a * 100 + b + tag.len() as i64];
            OptionalSingle . ^x.body:[Scalar -> Scalar]
                |- "single" *opt(tag@Word) : Scalar ![tag.as_ref().map_or(0, |text| text.len() as i64)];
            OptionalMultiple . ^[xs].body:[Scalar* -> Scalar]
                |- "multiple" *opt(tag@Word) : Scalar ![tag.as_ref().map_or(0, |text| text.len() as i64)];
            Optional . *opt(a:Scalar)
                |- "optional" *opt(tag@Word a) : Scalar ![a.unwrap_or(0) + tag.as_ref().map_or(0, |text| text.len() as i64)];
        }, equations {}, rewrites {}
    "#).unwrap();
    for (label, multiple) in [("GuestSingle", false), ("GuestMultiple", true)] {
        let mut rule = rule_fixture(id(label), id("Scalar"));
        let ty = TypeExpr::Arrow {
            domain: Box::new(if multiple {
                TypeExpr::MultiBinder(Box::new(base("Scalar")))
            } else {
                base("Scalar")
            }),
            codomain: Box::new(base("Scalar")),
        };
        rule.term_context = Some(vec![if multiple {
            TermParam::MultiAbstraction { binder: id("xs"), body: id("body"), ty }
        } else {
            TermParam::Abstraction { binder: id("x"), body: id("body"), ty }
        }]);
        rule.syntax_pattern = Some(vec![
            SyntaxExpr::Op(PatternOp::Opt {
                inner: vec![SyntaxExpr::GuestBody {
                    open: id("Open"),
                    close: id("Close"),
                    bind: id("guest"),
                    kind: mettail_ast::grammar::DelimitedRegionKind::Flt,
                }],
            }),
            SyntaxExpr::Param(id("body")),
        ]);
        language.terms.push(rule);
    }
    language
}

fn generated_operations(language: &LanguageDef) -> proc_macro2::TokenStream {
    use crate::gen::term_ops::{
        iterative_clone, iterative_cmp, iterative_drop, iterative_hash, subst,
    };
    let enums = crate::gen::types::enums::generate_ast_enums(language);
    let clone = iterative_clone::generate_iterative_clone(language);
    let cmp = iterative_cmp::generate_iterative_cmp(language);
    let hash = iterative_hash::generate_iterative_hash(language);
    let subst = subst::generate_substitution(language);
    let debug = crate::gen::syntax::debug::generate_debug(language);
    let drop = iterative_drop::generate_iterative_drop(language);
    quote::quote! { #enums #clone #cmp #hash #subst #debug #drop }
}

#[test]
fn scope_activation_emits_executable_fixture() {
    let operations = crate::expand_language(SURFACE_SOURCE.parse().unwrap());
    assert!(!operations.to_string().contains("compile_error"), "{operations}");
    let variable = crate::gen::generate_var_label(&id("Term"));
    let case_variable = crate::gen::generate_var_label(&id("Case"));
    let name_variable = crate::gen::generate_var_label(&id("Name"));
    let native = native_language();
    let native_operations = generated_operations(&native);
    let eval = crate::gen::native::eval::generate_eval_method(&native);
    let literal = crate::gen::generate_literal_label(&syn::parse_quote!(i64));
    let native_variable = crate::gen::generate_var_label(&id("Scalar"));
    let behavior: syn::File =
        syn::parse_str(include_str!("../fixtures/scope_layout_activation.rs")).unwrap();
    let fixture: syn::File = syn::parse2(quote::quote! {
        #![allow(dead_code, unused_variables, unreachable_patterns, non_snake_case, non_camel_case_types)]
        use std::sync::Arc;
        use mettail_runtime::{Binder, BoundVar, FreeVar, OrdVar, Scope, Var};
        use proptest::prelude::*;
        #operations
        fn variable(value: OrdVar) -> Term { Term::#variable(value) }
        fn case_variable(value: OrdVar) -> Case { Case::#case_variable(value) }
        fn name_variable(value: OrdVar) -> Name { Name::#name_variable(value) }
        mod native {
            use super::*;
            #native_operations #eval
            pub fn scalar(value: i64) -> Scalar { Scalar::#literal(value) }
            pub fn variable(value: OrdVar) -> Scalar { Scalar::#native_variable(value) }
        }
        #behavior
    }).unwrap();
    if let Some(destination) = std::env::var_os("METTAIL_SCOPE_ACTIVATION_FIXTURE") {
        let destination = std::path::PathBuf::from(destination);
        std::fs::create_dir_all(destination.parent().unwrap()).unwrap();
        std::fs::write(destination, prettyplease::unparse(&fixture)).unwrap();
    }
}

#[test]
fn capture_eval_refuses_ambiguous_authored_bindings() {
    let mut language = native_language();
    let rule = &mut language.terms[0];
    let syntax = rule.syntax_pattern.as_mut().unwrap();
    if let SyntaxExpr::TokenKind { bind, .. } = &mut syntax[1] {
        *bind = Some(id("a"));
    } else {
        panic!("capture fixture")
    }
    let generated = crate::gen::native::eval::generate_eval_method(&language).to_string();
    assert!(generated.contains("compile_error"));
    assert!(generated.contains("ambiguous field binding"));
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]
    #[test]
    fn activation_completion_distinguishes_equal_names_and_nonarrow_scopes(repeats in 1usize..8, optional in any::<bool>()) {
        let second = TermParam::Simple { name: id("same"), ty: base("Name") };
        let ctx = vec![TermParam::Simple { name: id("same"), ty: base("Term") },
            if optional { TermParam::Optional { params: vec![second] } } else { second }];
        let mut syntax = vec![SyntaxExpr::TokenKind { name: id("Word"), bind: Some(id("same")) }];
        syntax.extend((0..repeats).map(|_| SyntaxExpr::Param(id("same"))));
        let layout = field_layout(&ctx, Some(&syntax));
        prop_assert_eq!(layout.slots.len(), repeats + 2);
        prop_assert_eq!(source_indices(&ctx, &layout.slots),
            std::iter::once(None).chain((0..repeats).map(|_| Some(0))).chain(std::iter::once(Some(1))).collect::<Vec<_>>());
        prop_assert_eq!(layout.slots.last().unwrap().optional, optional);
        let ctx = vec![TermParam::Abstraction { binder: id("x"), body: id("body"), ty: base("Term") }];
        let kind = variant_kind_from_term_context(&id("InvalidScope"), &ctx, None);
        prop_assert!(matches!(kind, VariantKind::Regular { ref fields, .. } if fields.len() == 1), "non-arrow scope must remain a regular field");
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]
    #[test]
    fn activated_cast_shortcut_requires_one_original_storage_slot(repeats in 1usize..8, capture in any::<bool>()) {
        let mut language: LanguageDef = syn::parse_str("name: CastLayout, types { Source Host }, terms {}, equations {}, rewrites {}").unwrap();
        let mut candidate = rule_fixture(id("Candidate"), id("Host"));
        candidate.term_context = Some(vec![TermParam::Simple { name: id("value"), ty: base("Source") }]);
        let mut syntax = vec![SyntaxExpr::Param(id("value")); repeats];
        if capture { syntax.push(SyntaxExpr::TokenKind { name: id("Word"), bind: Some(id("text")) }); }
        candidate.syntax_pattern = Some(syntax);
        let mut control = rule_fixture(id("Control"), id("Host"));
        control.term_context = Some(vec![TermParam::Simple { name: id("value"), ty: base("Source") }]);
        control.syntax_pattern = Some(vec![SyntaxExpr::Param(id("value"))]);
        language.terms = vec![candidate, control];
        let generated: String = crate::gen::term_ops::subst::generate_substitution(&language).to_string().split_whitespace().collect();
        prop_assert_eq!(generated.contains("break'findHost::Candidate("), repeats == 1 && !capture);
        prop_assert_eq!(generated.contains("break'findHost::Control("), repeats != 1 || capture);
    }
}

#[test]
fn activation_omitted_required_value_retains_layout_and_refuses_parser_action() {
    use crate::gen::runtime::wpda_codegen::binder::{classify_binder_in, constructed_field_shapes};
    let mut language = surface_language();
    let mut rule = rule_fixture(id("Omitted"), id("Case"));
    rule.term_context = Some(vec![
        TermParam::Simple { name: id("a"), ty: base("Term") },
        TermParam::Simple { name: id("b"), ty: base("Term") },
    ]);
    rule.syntax_pattern =
        Some(vec![SyntaxExpr::Literal("omit".into()), SyntaxExpr::Param(id("a"))]);
    language.terms.push(rule);
    let rule = language.terms.last().unwrap();
    let layout =
        field_layout(rule.term_context.as_deref().unwrap(), rule.syntax_pattern.as_deref());
    assert_eq!(
        layout
            .slots
            .iter()
            .map(|slot| slot.name.as_str())
            .collect::<Vec<_>>(),
        vec!["a", "b"]
    );
    for (slot, original) in layout.slots.iter().zip(rule.term_context.as_ref().unwrap()) {
        assert!(
            matches!(slot.source, FieldSlotSource::Param(actual) if std::ptr::eq(actual, original))
        );
    }
    let shape = classify_binder_in(rule, &language).unwrap();
    let error = constructed_field_shapes(rule, &layout, &shape).unwrap_err();
    assert!(error.contains("missing action occurrence") && error.contains("`b`"), "{error}");
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]
    #[test]
    fn physical_generation_checked_capture_dispatch_retains_values_and_refusals(length in 1usize..8, suffix in "[a-z]{1,6}") {
        use crate::gen::term_gen::CaptureSamplingContext;
        use crate::gen::test_gen::automaton_walk::nfa_walk::{deterministic_sample, pattern_admits};
        let mut language = surface_language();
        let pattern = format!("[a-z]{{{length}}}");
        language.token_defs.iter_mut().find(|token| token.name == "Word").unwrap().pattern = pattern.clone();
        let sampling = CaptureSamplingContext::new(&language);
        let value = sampling.sample("Word").unwrap();
        prop_assert!(!value.is_empty() && pattern_admits(&pattern, &value));
        prop_assert_eq!(Some(value.clone()), deterministic_sample(&pattern));
        prop_assert_eq!(sampling.sample("Word").unwrap(), value);
        prop_assert_eq!(sampling.sample("String").unwrap(), sampling.sample("StringLiteral").unwrap());
        let unknown = format!("Missing{suffix}");
        prop_assert!(sampling.sample(&unknown).is_err());
        let mut broken = surface_language();
        broken.token_defs.iter_mut().find(|token| token.name == "Word").unwrap().pattern = String::new();
        prop_assert!(CaptureSamplingContext::new(&broken).sample("Word").is_err());
        let mut rule = rule_fixture(id("Refused"), id("Case"));
        rule.term_context = Some(Vec::new());
        rule.syntax_pattern = Some(vec![SyntaxExpr::TokenKind { name: id(&unknown), bind: Some(id("text")) }]);
        let required = crate::gen::term_gen::capture_only_construction(&rule, &id("Case"), &id("Refused"), &sampling).unwrap();
        prop_assert!(required.to_string().contains("compile_error"));
        rule.syntax_pattern = Some(vec![SyntaxExpr::Op(PatternOp::Opt { inner: rule.syntax_pattern.take().unwrap() })]);
        let optional = crate::gen::term_gen::capture_only_construction(&rule, &id("Case"), &id("Refused"), &sampling).unwrap();
        prop_assert_eq!(optional.to_string(), quote::quote! { Case::Refused(None) }.to_string());
    }
}

#[test]
fn physical_identifier_leaf_has_no_recursive_constructor_case() {
    let language = surface_language();
    for tokens in [
        crate::gen::term_gen::generate_term_generation(&language),
        crate::gen::term_gen::generate_random_generation(&language),
    ] {
        let file = syn::parse2::<syn::File>(tokens).unwrap();
        let source = prettyplease::unparse(&file);
        assert_eq!(source.matches("Case::Identifiers(").count(), 1, "{source}");
    }
}
