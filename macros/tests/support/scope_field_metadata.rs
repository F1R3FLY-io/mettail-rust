use super::*;
use crate::gen::capture::FieldSlotSource;
use crate::gen::types::enums::generate_ast_enums;
use proptest::prelude::*;
use quote::ToTokens;

fn id(name: &str) -> Ident {
    Ident::new(name, proc_macro2::Span::call_site())
}

fn base(name: &str) -> TypeExpr {
    TypeExpr::Base(id(name))
}

fn arrow(domain: TypeExpr, codomain: TypeExpr) -> TypeExpr {
    TypeExpr::Arrow {
        domain: Box::new(domain),
        codomain: Box::new(codomain),
    }
}

fn scope(ty: TypeExpr, multiple: bool) -> TermParam {
    if multiple {
        TermParam::MultiAbstraction {
            binder: id("names"),
            body: id("body"),
            ty,
        }
    } else {
        TermParam::Abstraction { binder: id("name"), body: id("body"), ty }
    }
}

fn wrap(mut param: TermParam, depth: usize) -> TermParam {
    for _ in 0..depth {
        param = TermParam::Optional { params: vec![param] };
    }
    param
}

fn emitted_fields(language: &LanguageDef, category: &Ident) -> Vec<String> {
    let file: syn::File = syn::parse2(generate_ast_enums(language)).unwrap();
    for item in file.items {
        if let syn::Item::Enum(item) = item {
            if item.ident != *category {
                continue;
            }
            for variant in item.variants {
                if variant.ident == "Hold" {
                    return variant
                        .fields
                        .iter()
                        .map(|f| f.ty.to_token_stream().to_string())
                        .collect();
                }
            }
        }
    }
    panic!("missing Hold constructor")
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn scope_field_metadata_matches_emitted_carriers(
        suffix in any::<u16>(), multiple in any::<bool>(), optional_depth in 0usize..4,
        body_depth in 0usize..5, refined_body in any::<bool>(),
    ) {
        let domain_name = format!("Domain{suffix}");
        let body_name = format!("Body{suffix}");
        let domain = if multiple { TypeExpr::MultiBinder(Box::new(base(&domain_name))) }
            else { base(&domain_name) };
        let mut codomain = base(&body_name);
        for _ in 0..body_depth { codomain = arrow(base(&domain_name), codomain); }
        if refined_body {
            codomain = TypeExpr::Refined { var: id("value"), base: Box::new(codomain), predicate_repr: "kept(value)".into() };
        }
        let info = scope_field_info(&domain, &codomain, multiple, optional_depth > 0).unwrap();
        prop_assert_eq!(&info.category, &id(&body_name));
        prop_assert_eq!(info.scope.as_ref(), Some(&ScopeFieldInfo { domain: id(&domain_name), multiple }));
        prop_assert_eq!(info.is_optional, optional_depth > 0);
        prop_assert!(!info.is_collection && info.coll_type.is_none() && !info.is_predicate && info.opaque_leaf.is_none());

        let mut language: LanguageDef = syn::parse_str(&format!(
            "name: ScopeMetadata, types {{ {domain_name} {body_name} }}, terms {{ Hold . value:{body_name} |- value : {body_name}; }}, equations {{}}, rewrites {{}}"
        )).unwrap();
        language.terms[0].term_context = Some(vec![wrap(scope(arrow(domain, codomain), multiple), optional_depth)]);
        language.terms[0].syntax_pattern = None;
        let pattern = if multiple { quote! { Vec<mettail_runtime::Binder<String>> } }
            else { quote! { mettail_runtime::Binder<String> } };
        let body = id(&body_name);
        let required = quote! { mettail_runtime::Scope<#pattern, std::sync::Arc<#body>> };
        let expected = if optional_depth > 0 { quote! { Option<#required> } } else { required };
        let expected: syn::Type = syn::parse2(expected).unwrap();
        prop_assert_eq!(emitted_fields(&language, &body), vec![expected.to_token_stream().to_string()]);
        let variant = rule_to_variant_kind(&language.terms[0], &language);
        match variant {
            VariantKind::Regular { fields, .. } if optional_depth > 0 => {
                prop_assert_eq!(fields.len(), 1);
                prop_assert_eq!(&fields[0].scope, &info.scope);
                prop_assert_eq!(&fields[0].category, &info.category);
            },
            VariantKind::Binder { binder_cat, body_cat, pre_scope_fields, .. } if !multiple && optional_depth == 0 => {
                prop_assert_eq!(binder_cat, id(&domain_name));
                prop_assert_eq!(body_cat, body);
                prop_assert!(pre_scope_fields.is_empty());
            },
            VariantKind::MultiBinder { binder_cat, body_cat, pre_scope_fields, .. } if multiple && optional_depth == 0 => {
                prop_assert_eq!(binder_cat, id(&domain_name));
                prop_assert_eq!(body_cat, body);
                prop_assert!(pre_scope_fields.is_empty());
            },
            other => return Err(TestCaseError::fail(format!("wrong scope classification: {other:?}"))),
        }
    }

    #[test]
    fn scope_field_metadata_preserves_original_types_and_optional_ancestry(
        depth in 0usize..6, inherited in any::<bool>(), function_depth in 0usize..6,
        multiple in any::<bool>(),
    ) {
        let mut codomain = base("Body");
        for _ in 0..function_depth { codomain = arrow(base("Inner"), codomain); }
        let domain = if multiple { TypeExpr::MultiBinder(Box::new(base("Domain"))) } else { base("Domain") };
        let original = wrap(scope(arrow(domain, codomain), multiple), depth);
        let leaves: Vec<_> = TermParamLeaves::new(std::slice::from_ref(&original), inherited).collect();
        let mut sources = Vec::new();
        let fields = field_infos_from_term_param_with_source(&original, inherited, |param, optional| {
            sources.push((param, optional)); Ok(())
        }).unwrap();
        let optional = inherited || depth > 0;
        prop_assert_eq!(fields.len(), usize::from(optional));
        if optional {
            let leaf = leaves[0];
            prop_assert_eq!(sources.len(), 1);
            prop_assert!(std::ptr::eq(sources[0].0, leaf.kind.param()));
            prop_assert_eq!(sources[0].1, optional);
            prop_assert_eq!(&fields[0].category, &id("Body"));
            prop_assert_eq!(fields[0].scope.as_ref(), Some(&ScopeFieldInfo { domain: id("Domain"), multiple }));
            prop_assert!(fields[0].is_optional);
            let ty = match leaf.kind { TermParamLeafKind::Abstraction { ty, .. } | TermParamLeafKind::MultiAbstraction { ty, .. } => ty, _ => unreachable!() };
            let original_ty = match sources[0].0 { TermParam::Abstraction { ty, .. } | TermParam::MultiAbstraction { ty, .. } => ty, _ => unreachable!() };
            prop_assert!(std::ptr::eq(ty, original_ty));
        } else {
            prop_assert!(sources.is_empty());
        }
    }

    #[test]
    fn scope_field_metadata_retains_source_ordinals_and_function_distinction(
        depth in 1usize..5, multiple in any::<bool>(), body_depth in 0usize..5,
    ) {
        let mut body = base("Proc");
        for _ in 0..body_depth { body = arrow(base("Proc"), body); }
        let domain = if multiple { TypeExpr::MultiBinder(Box::new(base("Name"))) } else { base("Name") };
        let params = vec![TermParam::Simple { name: id("function"), ty: arrow(base("Name"), body.clone()) }, wrap(scope(arrow(domain, body), multiple), depth)];
        let leaves: Vec<_> = TermParamLeaves::new(&params, false).collect();
        let mut provenance = VariantProvenance::default();
        let variant = variant_kind_from_term_context_with_source(&id("Hold"), &params, None, &mut provenance);
        let VariantKind::Regular { fields, .. } = variant else { return Err(TestCaseError::fail("expected regular fields")) };
        prop_assert_eq!(fields.len(), 2);
        prop_assert_eq!(&fields[0].category, &fields[1].category);
        prop_assert!(fields[0].scope.is_none());
        prop_assert!(fields[1].scope.is_some());
        prop_assert!(!fields[0].is_optional);
        prop_assert!(fields[1].is_optional);
        prop_assert!(provenance.scope.is_none());
        for (index, source) in provenance.fields.iter().enumerate() {
            let FieldSource::Authored { slot: FieldSlotSource::Param(param), argument, optional } = source else { return Err(TestCaseError::fail("lost source parameter")) };
            prop_assert_eq!(*argument, Some(index));
            prop_assert_eq!(*optional, index == 1);
            prop_assert!(std::ptr::eq(*param, leaves[index].kind.param()));
        }
    }

    #[test]
    fn scope_field_metadata_keeps_existing_trailing_scope_roster(
        optional_prefix in any::<bool>(), multiple in any::<bool>(), capture in any::<bool>(),
    ) {
        let prefix = wrap(TermParam::Simple { name: id("prefix"), ty: base("Proc") }, usize::from(optional_prefix));
        let domain = if multiple { TypeExpr::MultiBinder(Box::new(base("Name"))) } else { base("Name") };
        let params = vec![prefix, scope(arrow(domain, base("Proc")), multiple)];
        let syntax = vec![SyntaxExpr::TokenKind { name: id("Identifier"), bind: Some(id("text")) }, if optional_prefix { SyntaxExpr::Op(mettail_ast::grammar::PatternOp::Opt { inner: vec![SyntaxExpr::Param(id("prefix"))] }) } else { SyntaxExpr::Param(id("prefix")) }, SyntaxExpr::Param(id("body"))];
        let mut provenance = VariantProvenance::default();
        let variant = variant_kind_from_term_context_with_source(&id("Hold"), &params, capture.then_some(syntax.as_slice()), &mut provenance);
        let (fields, binder_cat, body_cat, actual_multiple) = match variant {
            VariantKind::Binder { pre_scope_fields, binder_cat, body_cat, .. } => (pre_scope_fields, binder_cat, body_cat, false),
            VariantKind::MultiBinder { pre_scope_fields, binder_cat, body_cat, .. } => (pre_scope_fields, binder_cat, body_cat, true),
            other => return Err(TestCaseError::fail(format!("lost trailing scope: {other:?}"))),
        };
        prop_assert_eq!(actual_multiple, multiple);
        prop_assert_eq!(binder_cat, id("Name"));
        prop_assert_eq!(body_cat, id("Proc"));
        prop_assert_eq!(fields.len(), 1 + usize::from(capture));
        prop_assert!(fields.iter().all(|f| f.scope.is_none()));
        let FieldSource::Authored { slot: FieldSlotSource::Param(param), argument: Some(1), optional: false } = provenance.scope.unwrap() else { return Err(TestCaseError::fail("lost exact selected scope")) };
        prop_assert!(std::ptr::eq(param, &params[1]));
    }
}

#[test]
fn scope_field_metadata_does_not_admit_non_arrow_or_outer_refinement() {
    for ty in [
        base("Proc"),
        TypeExpr::Refined {
            var: id("f"),
            base: Box::new(arrow(base("Name"), base("Proc"))),
            predicate_repr: "p(f)".into(),
        },
    ] {
        for multiple in [false, true] {
            for optional in [false, true] {
                let params = vec![wrap(scope(ty.clone(), multiple), usize::from(optional))];
                let variant = variant_kind_from_term_context(&id("Hold"), &params, None);
                assert!(!matches!(
                    variant,
                    VariantKind::Binder { .. } | VariantKind::MultiBinder { .. }
                ));
                if let VariantKind::Regular { fields, .. } = variant {
                    assert!(fields.iter().all(|f| f.scope.is_none()));
                }
            }
        }
    }
}

#[test]
fn scope_field_metadata_does_not_classify_leaf_fields_as_scopes() {
    for field in [
        field_info_for_guard_slot(),
        field_info_for_token_capture(),
        field_info_for_guest_body(),
        field_info_from_type_expr(&base("Proc")).unwrap(),
        field_info_from_type_expr(&TypeExpr::Collection {
            coll_type: CollectionType::Vec,
            element: Box::new(base("Proc")),
        })
        .unwrap(),
    ] {
        assert!(field.scope.is_none());
    }
}
