//! Actual Rholang comparison census; no generated-language compilation.
//! This pins source correspondence only, not comparator factorization.
use super::*;
use crate::gen::term_ops::subst::OpaqueLeafKind;
use mettail_ast::language::NativeKindFromSynType;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

fn compact(tokens: TokenStream) -> String {
    tokens.to_string().split_whitespace().collect()
}

fn assert_original_map_factory(source: &str, left: &str, right: &str, category: &Ident) {
    let factory = format!(
        "CheckedCmpTask::StartCollection({{\
         let__cmp_left=({left}).try_comparison_roster(reserve)?;\
         let__cmp_right=({right}).try_comparison_roster(reserve)?;\
         mettail_runtime::CheckedCollectionCmpPda::try_new(\
         std::cmp::Ordering::Equal,__cmp_left,__cmp_right,reserve)?\
         }},checked_cmp_resume_collection_{},)",
        category.to_string().to_lowercase()
    );
    assert!(
        source.contains(&factory),
        "Map factory must retain both original selectors, paid paired rosters, Equal lead \
         and the element-category callback: expected {factory} in {source}"
    );
}

fn assert_original_bag_factory(source: &str, left: &str, right: &str, category: &Ident) {
    let factory = format!(
        "CheckedCmpTask::StartCollection({{\
         let__cmp_lead={{mettail_runtime::reserve_binding_parts(2usize,0,0,reserve)\
         .map_err(mettail_runtime::NativeComparisonFailure::Admission)?;\
         {left}.len().cmp(&{right}.len())}};\
         let__cmp_left=({left}).try_comparison_roster(reserve)?;\
         let__cmp_right=({right}).try_comparison_roster(reserve)?;\
         mettail_runtime::CheckedCollectionCmpPda::try_new(\
         __cmp_lead,__cmp_left,__cmp_right,reserve)?\
         }},checked_cmp_resume_collection_{},)",
        category.to_string().to_lowercase()
    );
    assert!(
        source.contains(&factory),
        "Bag factory must compare original stored totals before both paid original rosters \
         and retain the element-category callback: expected {factory} in {source}"
    );
}

// Runtime support and eligibility for the existing formal Row vocabulary are
// independent. A Bag-bearing row has no BaseField constructor in that model.
fn formal_projection_eligible(kind: &VariantKind) -> bool {
    let has_unmodeled_field = |field: &FieldInfo| {
        matches!(
            field_carrier(field),
            FieldCarrier::Scope { .. }
                | FieldCarrier::Collection { coll_type: CollectionType::HashBag }
                | FieldCarrier::OptionalCollection { coll_type: CollectionType::HashBag }
        )
    };
    match kind {
        VariantKind::Collection { coll_type, .. }
        | VariantKind::CollectionLiteral { coll_type, .. } => {
            !matches!(coll_type, CollectionType::HashBag)
        },
        VariantKind::Regular { fields, .. } => !fields.iter().any(has_unmodeled_field),
        VariantKind::Binder { pre_scope_fields, .. }
        | VariantKind::MultiBinder { pre_scope_fields, .. } => {
            !pre_scope_fields.iter().any(has_unmodeled_field)
        },
        _ => true,
    }
}

pub(in crate::gen::term_ops) fn actual_rholang() -> LanguageDef {
    let source = syn::parse_file(include_str!("../../../../languages/src/rholang.rs"))
        .expect("actual Rholang source must parse as Rust items");
    let mut inputs = source.items.into_iter().filter_map(|item| match item {
        syn::Item::Macro(item)
            if item
                .mac
                .path
                .segments
                .last()
                .is_some_and(|part| part.ident == "language") =>
        {
            Some(item.mac.tokens)
        },
        _ => None,
    });
    let input = inputs.next().expect("actual Rholang language macro");
    assert!(inputs.next().is_none(), "one Rholang language definition");
    let mut language: LanguageDef =
        syn::parse2(input).expect("actual Rholang LanguageDef must parse");
    assert!(
        language.extends_names.is_empty()
            && language.include_names.is_empty()
            && language.mixin_names.is_empty(),
        "this bounded standalone Rholang census must not silently skip composition"
    );
    // Same preparation as expand_language, before enum/comparison generation.
    let injections =
        crate::gen::runtime::wpda_codegen::auto_inject::emit_auto_injection_rules(&language);
    language.terms.extend(injections.terms);
    language.rewrites.extend(injections.rewrites);
    language
}

#[test]
fn actual_rholang_cost_host_fragment_uses_checked_adapter_without_full_signature_claim() {
    use crate::gen::runtime::dovetail_report::semantic_adapter::{
        derive_compound_host_profile_record_v2, SemanticAdapterLayout,
    };
    let language = actual_rholang();
    let layout = SemanticAdapterLayout::derive(&language).expect("actual adapter layout");
    let record = derive_compound_host_profile_record_v2(&language, &layout)
        .unwrap_or_else(|reason| panic!("actual Rholang cost fragment refused: {reason}"));
    record.validate().expect("canonical exact fragment");
    // Changed because these pins disagreed with the generator and with the
    // runtime. `derive_compound_host_profile_record_v2` emits one category
    // route per required category and refuses unless it sees all 21 required
    // routes, and rholang-runtime/src/host_profile.rs (`COMPOUND_ROUTES` and
    // its category check) accepts exactly that roster. The test now pins the
    // roster itself, not only its size. The code was:
    // assert_eq!(record.payload.codec.descriptor.operators.len(), 18);
    // assert_eq!(record.payload.codec.descriptor.categories.len(), 6);
    const EXPECTED_CATEGORIES: [&str; 7] =
        ["Proc", "CostSig", "CostStack", "CostStackChain", "Name", "InputBind", "ForRow"];
    const EXPECTED_ROUTES: [(&str, &str); 21] = [
        ("Proc", "PZero"),
        ("Proc", "PUnit"),
        ("Proc", "PCostSignedTerm"),
        ("Proc", "PCostStackCons"),
        ("Proc", "PForCostSigned"),
        ("CostSig", "CostSigTransfer"),
        ("CostSig", "CostSigCompound"),
        ("CostSig", "CostSigGround"),
        ("CostSig", "CostSigHash"),
        ("CostStack", "CostStackLift"),
        ("CostStack", "CostStackPar"),
        ("CostStackChain", "CostStackChainEmpty"),
        ("CostStackChain", "CostStackChainCons"),
        ("CostStackChain", "CostStackChainGroup"),
        ("Name", "NQuote"),
        ("InputBind", "InputBindCostSigned"),
        ("InputBind", "InputBindCostSignedEmpty"),
        ("ForRow", "ForRowWhere"),
        ("ForRow", "ForRowNoWhere"),
        ("ForRow", "ForRowSingleWhere"),
        ("ForRow", "ForRowSingleNoWhere"),
    ];
    let categories: Vec<&str> = record
        .payload
        .codec
        .descriptor
        .categories
        .iter()
        .map(|route| route.name.as_str())
        .collect();
    assert_eq!(categories, EXPECTED_CATEGORIES);
    let expected_operators: std::collections::BTreeSet<String> = EXPECTED_ROUTES
        .iter()
        .map(|(category, constructor)| format!("{}::{category}::{constructor}", language.name))
        .collect();
    let actual_operators: std::collections::BTreeSet<String> = record
        .payload
        .codec
        .descriptor
        .operators
        .iter()
        .map(|route| route.label.clone())
        .collect();
    assert_eq!(actual_operators, expected_operators);
    assert_eq!(record.payload.codec.descriptor.operators.len(), EXPECTED_ROUTES.len());
}

// Qualified source types remain in the capture. This compares carrier shape
// only, not arbitrary aliases or namespace semantics.
fn shape(ty: &syn::Type) -> String {
    let syn::Type::Path(path) = ty else {
        panic!("comparison carrier must be a named Rust type: {}", quote! { #ty });
    };
    assert!(path.qself.is_none(), "no qualified associated carrier");
    let segment = path.path.segments.last().expect("carrier path segment");
    match &segment.arguments {
        syn::PathArguments::None => segment.ident.to_string(),
        syn::PathArguments::AngleBracketed(arguments) => {
            let types = arguments
                .args
                .iter()
                .map(|argument| match argument {
                    syn::GenericArgument::Type(ty) => shape(ty),
                    _ => panic!("unexpected non-type comparison carrier parameter"),
                })
                .collect::<Vec<_>>();
            format!("{}<{}>", segment.ident, types.join(","))
        },
        _ => panic!("unexpected function-style comparison carrier"),
    }
}

fn pattern_label(pattern: &syn::Pat) -> String {
    let path = match pattern {
        syn::Pat::Path(pattern) => &pattern.path,
        syn::Pat::TupleStruct(pattern) => &pattern.path,
        _ => panic!("comparison index must match an explicit constructor"),
    };
    path.segments
        .last()
        .expect("constructor path segment")
        .ident
        .to_string()
}

fn actual_indices(category: &Ident, language: &LanguageDef) -> BTreeMap<String, usize> {
    let function = syn::parse2::<syn::ItemFn>(generate_variant_index_fn(category, language))
        .expect("actual comparison index function");
    let [syn::Stmt::Expr(syn::Expr::Match(matched), None)] = function.block.stmts.as_slice() else {
        panic!("comparison index must be one exhaustive match");
    };
    let mut indices = BTreeMap::new();
    for arm in &matched.arms {
        assert!(arm.guard.is_none(), "comparison index arm has no guard");
        let syn::Expr::Lit(syn::ExprLit { lit: syn::Lit::Int(index), .. }) = &*arm.body else {
            panic!("comparison index must be an integer constant");
        };
        assert!(
            indices
                .insert(
                    pattern_label(&arm.pat),
                    index.base10_parse().expect("comparison index fits usize")
                )
                .is_none(),
            "duplicate constructor index arm"
        );
    }
    indices
}

fn field_recipe(field: &FieldInfo) -> String {
    format!(
        "{:?}:{}:optional={}:predicate={}:opaque={:?}",
        field_carrier(field),
        field.category,
        field.is_optional,
        field.is_predicate,
        field.opaque_leaf
    )
}

fn check_supported_field(field: &FieldInfo, actual: &syn::Type) {
    let category = &field.category;
    let base = match field_carrier(field) {
        FieldCarrier::Leaf => match field.opaque_leaf {
            Some(OpaqueLeafKind::TokenText) => "String".to_owned(),
            Some(OpaqueLeafKind::GuestBody) => "Arc<FltNode>".to_owned(),
            None => panic!("supported opaque comparison field lacks a closed leaf kind"),
        },
        FieldCarrier::Scope { multiple, .. } => {
            let pattern = if multiple {
                "Vec<Binder<String>>"
            } else {
                "Binder<String>"
            };
            format!("Scope<{pattern},Arc<{category}>>")
        },
        FieldCarrier::Child | FieldCarrier::OptionalChild => format!("Arc<{category}>"),
        FieldCarrier::Collection { coll_type } | FieldCarrier::OptionalCollection { coll_type } => {
            match coll_type {
                CollectionType::Vec => format!("Vec<{category}>"),
                CollectionType::HashMap => format!("HashMapLit<{category},{category}>"),
                CollectionType::HashBag => format!("HashBag<{category}>"),
                _ => panic!("unsupported collection entered the checked comparison field census"),
            }
        },
    };
    let expected = if field.is_optional {
        format!("Option<{base}>")
    } else {
        base
    };
    assert_eq!(shape(actual), expected, "field carrier {:?}", field);
}

// Serialize the EXISTING Rocq Field constructor, not a new comparison schema.
fn formal_field(base: &str, optional: bool) -> String {
    format!("{{| field_base := {base}; field_optional := {optional} |}}")
}

// Read positional bindings from the real generated arm. This is a syntax
// check/source export, not an interpreter or a proof of Rust semantics.
fn arm_bindings(arm: TokenStream, label: &Ident) -> (String, Vec<String>, Vec<String>) {
    let expression: syn::ExprMatch = syn::parse2(quote! { match (left, right) { #arm, } })
        .expect("actual comparison arm parses");
    assert_eq!(expression.arms.len(), 1);
    let arm = &expression.arms[0];
    assert!(arm.guard.is_none());
    let syn::Pat::Tuple(pair) = &arm.pat else {
        panic!("actual comparison arm matches two original constructors");
    };
    assert_eq!(pair.elems.len(), 2);
    let bindings = |pattern: &syn::Pat| {
        assert_eq!(pattern_label(pattern), label.to_string());
        match pattern {
            syn::Pat::Path(_) => Vec::new(),
            syn::Pat::TupleStruct(tuple) => tuple
                .elems
                .iter()
                .map(|field| {
                    let syn::Pat::Ident(binding) = field else {
                        panic!("supported constructor binds every original positional field");
                    };
                    assert!(binding.subpat.is_none());
                    binding.ident.to_string()
                })
                .collect(),
            _ => unreachable!(),
        }
    };
    let pattern = &arm.pat;
    (compact(quote! { #pattern }), bindings(&pair.elems[0]), bindings(&pair.elems[1]))
}

fn inspect_variant(
    language: &LanguageDef,
    category: &Ident,
    index: usize,
    kind: &VariantKind,
    declaration: &syn::Variant,
    capture: &mut String,
    projection: &mut String,
) -> bool {
    let supported = checked_cmp_variant_supported(category, kind, language);
    let projection_eligible = formal_projection_eligible(kind);
    let label = kind.label();
    let fields = declaration
        .fields
        .iter()
        .map(|field| &field.ty)
        .collect::<Vec<_>>();
    let mut recipes = Vec::<String>::new();
    // Each entry is an existing formal Field and its two original selectors.
    // Refused and unprojected rows have no invented payload recipe.
    let mut logical = Vec::<(String, String, String)>::new();
    let checked_arm =
        generate_cmp_variant_arm(category, kind, language, &CmpEmissionNames::checked());
    let ordinary_arm =
        generate_cmp_variant_arm(category, kind, language, &CmpEmissionNames::ordinary());
    let (left, right) = if supported {
        let (pattern, left, right) = arm_bindings(checked_arm.clone(), label);
        let (ordinary_pattern, ordinary_left, ordinary_right) =
            arm_bindings(ordinary_arm.clone(), label);
        assert_eq!(pattern, ordinary_pattern, "checked mode preserves original bindings");
        assert_eq!((&left, &right), (&ordinary_left, &ordinary_right));
        assert_eq!(left.len(), fields.len());
        assert_eq!(right.len(), fields.len());
        (left, right)
    } else {
        (Vec::new(), Vec::new())
    };
    let mut scope_boundary = None;
    let mut ordinary_fields: &[FieldInfo] = &[];
    let description = match kind {
        VariantKind::Refused { .. } => {
            panic!("actual Rholang contains a compile-time refused shape")
        },
        VariantKind::Nullary { .. } => {
            assert!(fields.is_empty(), "{category}::{label} must be nullary");
            "nullary".to_owned()
        },
        VariantKind::Literal { .. } => {
            assert_eq!(fields.len(), 1, "{category}::{label} literal width");
            if supported {
                let native = language
                    .get_type(category)
                    .and_then(|ty| ty.native_type.as_ref())
                    .expect("supported literal has declared native type");
                let expected = match mettail_ast::language::NativeKind::from_syn_type(native) {
                    mettail_ast::language::NativeKind::Int64 => "i64",
                    mettail_ast::language::NativeKind::Bool => "bool",
                    mettail_ast::language::NativeKind::Str => "String",
                    _ => panic!("unsupported native literal entered checked comparison census"),
                };
                assert_eq!(shape(fields[0]), expected, "{category}::{label}");
                let atom = match expected {
                    "i64" => "Signed",
                    "bool" => "Boolean",
                    "String" => "Bytes",
                    _ => unreachable!(),
                };
                logical.push((
                    formal_field(&format!("Native {atom}"), false),
                    left[0].clone(),
                    right[0].clone(),
                ));
            }
            recipes.push("native-original-cmp".to_owned());
            "literal".to_owned()
        },
        VariantKind::Var { .. } => {
            assert_eq!(fields.len(), 1, "{category}::{label} variable width");
            assert_eq!(shape(fields[0]), "OrdVar", "{category}::{label}");
            recipes.push("ordvar-original-cmp".to_owned());
            logical.push((
                formal_field("Native VariableIdentity", false),
                left[0].clone(),
                right[0].clone(),
            ));
            "variable".to_owned()
        },
        VariantKind::Regular { fields: described, .. } => {
            assert_eq!(fields.len(), described.len(), "{category}::{label} field census");
            ordinary_fields = described;
            "regular".to_owned()
        },
        VariantKind::Binder {
            pre_scope_fields, binder_cat, body_cat, ..
        }
        | VariantKind::MultiBinder {
            pre_scope_fields, binder_cat, body_cat, ..
        } => {
            assert_eq!(
                fields.len(),
                pre_scope_fields.len() + 1,
                "{category}::{label} scope must be last"
            );
            ordinary_fields = pre_scope_fields;
            scope_boundary = Some((pre_scope_fields.len(), body_cat));
            let multi = matches!(kind, VariantKind::MultiBinder { .. });
            let pattern = if multi {
                "Vec<Binder<String>>"
            } else {
                "Binder<String>"
            };
            assert_eq!(
                shape(fields[pre_scope_fields.len()]),
                format!("Scope<{pattern},Arc<{body_cat}>>"),
                "{category}::{label}"
            );
            format!(
                "scope:{}:binder={binder_cat}:body={body_cat}",
                if multi {
                    "multi-length-then-digests"
                } else {
                    "single-digest"
                }
            )
        },
        VariantKind::Collection { element_cat, coll_type, .. }
        | VariantKind::CollectionLiteral { element_cat, coll_type, .. } => {
            assert_eq!(fields.len(), 1, "{category}::{label} collection width");
            if supported {
                let expected = match coll_type {
                    CollectionType::Vec => format!("Vec<{element_cat}>"),
                    CollectionType::HashMap => format!("HashMapLit<{element_cat},{element_cat}>"),
                    CollectionType::HashBag => format!("HashBag<{element_cat}>"),
                    _ => panic!("unsupported whole collection entered checked comparison census"),
                };
                assert_eq!(shape(fields[0]), expected, "{category}::{label}");
                if matches!(coll_type, CollectionType::HashMap) {
                    assert_original_map_factory(
                        &compact(checked_arm.clone()),
                        &left[0],
                        &right[0],
                        element_cat,
                    );
                }
                if matches!(coll_type, CollectionType::HashBag) {
                    assert_original_bag_factory(
                        &compact(checked_arm.clone()),
                        &left[0],
                        &right[0],
                        element_cat,
                    );
                }
                if projection_eligible {
                    let (base, selector) = match coll_type {
                        CollectionType::Vec => ("Vector", "iter(): original element order"),
                        CollectionType::HashMap => {
                            ("MapPairs", "iter(): original paired (key,value) entry order")
                        },
                        _ => unreachable!(),
                    };
                    logical.push((
                        formal_field(&format!("{base} {element_cat}"), false),
                        format!("{}.{selector}", left[0]),
                        format!("{}.{selector}", right[0]),
                    ));
                }
            }
            recipes.push(format!("collection:{coll_type:?}:element={element_cat}"));
            if matches!(kind, VariantKind::CollectionLiteral { .. }) {
                "collection-literal".to_owned()
            } else {
                "collection-field".to_owned()
            }
        },
        VariantKind::RecursiveNativeLiteral { .. } => {
            assert_eq!(fields.len(), 1, "{category}::{label} recursive native width");
            assert!(!supported, "recursive native must stay refused in this checked profile");
            recipes.push("recursive-native-refused".to_owned());
            "recursive-native".to_owned()
        },
    };
    for (position, field) in ordinary_fields.iter().enumerate() {
        if supported {
            check_supported_field(field, fields[position]);
            match field_carrier(field) {
                FieldCarrier::Collection { coll_type: CollectionType::HashMap } => {
                    assert_original_map_factory(
                        &compact(checked_arm.clone()),
                        &left[position],
                        &right[position],
                        &field.category,
                    );
                },
                FieldCarrier::OptionalCollection { coll_type: CollectionType::HashMap } => {
                    let source = compact(checked_arm.clone());
                    assert!(
                        source.contains(&format!(
                            "match({}.as_ref(),{}.as_ref())",
                            left[position], right[position]
                        )),
                        "optional Map must retain the original None/Some selectors"
                    );
                    assert_original_map_factory(
                        &source,
                        "__left_collection",
                        "__right_collection",
                        &field.category,
                    );
                },
                FieldCarrier::Collection { coll_type: CollectionType::HashBag } => {
                    assert_original_bag_factory(
                        &compact(checked_arm.clone()),
                        &left[position],
                        &right[position],
                        &field.category,
                    );
                },
                FieldCarrier::OptionalCollection { coll_type: CollectionType::HashBag } => {
                    let source = compact(checked_arm.clone());
                    assert!(
                        source.contains(&format!(
                            "match({}.as_ref(),{}.as_ref())",
                            left[position], right[position]
                        )),
                        "optional Bag must retain the original None/Some selectors"
                    );
                    assert_original_bag_factory(
                        &source,
                        "__left_collection",
                        "__right_collection",
                        &field.category,
                    );
                },
                _ => {},
            }
            if projection_eligible {
                let (base, selector) = match field_carrier(field) {
                    FieldCarrier::Scope { .. } => {
                        unreachable!("indexed scope has no BaseField in the existing census model")
                    },
                    FieldCarrier::Leaf => match field.opaque_leaf {
                        Some(OpaqueLeafKind::TokenText) => ("Native Bytes".to_owned(), "borrow"),
                        Some(OpaqueLeafKind::GuestBody) => {
                            ("Native GuestFlt".to_owned(), "Arc payload borrow")
                        },
                        None => unreachable!(),
                    },
                    FieldCarrier::Child | FieldCarrier::OptionalChild => {
                        (format!("Child {}", field.category), "Arc payload borrow")
                    },
                    FieldCarrier::Collection { coll_type }
                    | FieldCarrier::OptionalCollection { coll_type } => match coll_type {
                        CollectionType::Vec => {
                            (format!("Vector {}", field.category), "iter(): original element order")
                        },
                        CollectionType::HashMap => (
                            format!("MapPairs {}", field.category),
                            "iter(): original paired (key,value) entry order",
                        ),
                        _ => unreachable!(),
                    },
                };
                let option = if field.is_optional {
                    "as_ref(): preserve None/Some; "
                } else {
                    ""
                };
                logical.push((
                    formal_field(&base, field.is_optional),
                    format!("{}: {option}{selector}", left[position]),
                    format!("{}: {option}{selector}", right[position]),
                ));
            }
        }
        recipes.push(field_recipe(field));
    }
    if matches!(kind, VariantKind::Binder { .. } | VariantKind::MultiBinder { .. }) {
        recipes.push(description.clone());
        if supported {
            let (position, body_cat) = scope_boundary.expect("original scope boundary");
            if projection_eligible {
                assert_eq!(logical.len(), position, "all prefields precede the scope telescope");
                let atom = if matches!(kind, VariantKind::MultiBinder { .. }) {
                    "Native MultiPattern"
                } else {
                    "Native SinglePattern"
                };
                logical.push((
                    formal_field(atom, false),
                    format!("&{}.inner().unsafe_pattern", left[position]),
                    format!("&{}.inner().unsafe_pattern", right[position]),
                ));
                logical.push((
                    formal_field(&format!("Child {body_cat}"), false),
                    format!("&*{}.inner().unsafe_body", left[position]),
                    format!("&*{}.inner().unsafe_body", right[position]),
                ));
            }
            for arm in [&checked_arm, &ordinary_arm] {
                let source = compact(arm.clone());
                assert!(source.contains(&format!("letl_scope={}.inner();", left[position])));
                assert!(source.contains(&format!("letr_scope={}.inner();", right[position])));
                assert!(source.contains("&l_scope.unsafe_pattern"));
                assert!(source.contains("&r_scope.unsafe_pattern"));
                assert!(
                    source.contains(&format!("letl_body:*const{body_cat}=&*l_scope.unsafe_body;"))
                );
                assert!(
                    source.contains(&format!("letr_body:*const{body_cat}=&*r_scope.unsafe_body;"))
                );
            }
        }
    }
    assert_eq!(
        logical.len(),
        if supported && projection_eligible {
            fields.len() + usize::from(scope_boundary.is_some())
        } else {
            0
        },
        "one logical recipe per original field, with pattern/body scope expansion"
    );
    let variant_kind = match kind {
        VariantKind::Refused { .. } => "Refused",
        VariantKind::Nullary { .. } => "Nullary",
        VariantKind::Literal { .. } => "Literal",
        VariantKind::Var { .. } => "Var",
        VariantKind::Regular { .. } => "Regular",
        VariantKind::Binder { .. } => "Binder",
        VariantKind::MultiBinder { .. } => "MultiBinder",
        VariantKind::Collection { .. } => "Collection",
        VariantKind::CollectionLiteral { .. } => "CollectionLiteral",
        VariantKind::RecursiveNativeLiteral { .. } => "RecursiveNativeLiteral",
    };
    if projection_eligible {
        writeln!(projection, "R\t{category}\t{index}\t{label}\t{variant_kind}\tprefields={}\t{{| row_ordinal := {index}; row_admitted := {supported}; row_fields := [{}] |}}",
        scope_boundary.map_or_else(|| "-".to_owned(), |(n, _)| n.to_string()),
        logical.iter().map(|(field, _, _)| field.as_str()).collect::<Vec<_>>().join("; "))
        .expect("append existing formal Row recipe");
        for (position, (field, left, right)) in logical.iter().enumerate() {
            writeln!(projection, "L\t{category}\t{index}\t{position}\t{field}\t{left}\t{right}")
                .expect("append original-source logical projection");
        }
    } else {
        writeln!(projection, "U\t{category}\t{index}\t{label}\t{variant_kind}\toperational-supported={supported}\tBag carrier is outside the existing formal Row/BaseField vocabulary")
            .expect("record an unprojected row without inventing a formal recipe");
    }
    for (mode, arm) in [("ordinary", &ordinary_arm), ("checked", &checked_arm)] {
        writeln!(projection, "A\t{category}\t{index}\t{mode}\t{}", compact(arm.clone()))
            .expect("retain actual generated arm, not a reference comparator");
    }
    assert_eq!(
        recipes.len(),
        fields.len(),
        "{category}::{label} every positional field recorded"
    );
    writeln!(
        capture,
        "C\t{category}\t{index}\t{label}\t{}\t{description}",
        if supported {
            "supported-shallow"
        } else {
            "refused"
        }
    )
    .expect("append census row");
    for (position, (ty, recipe)) in fields.iter().zip(&recipes).enumerate() {
        writeln!(
            capture,
            "F\t{category}\t{index}\t{position}\t{recipe}\t{}",
            compact(quote! { #ty })
        )
        .expect("append positional carrier row");
    }
    if !supported {
        let refusal = compact(generate_cmp_variant_arm(
            category,
            kind,
            language,
            &CmpEmissionNames::checked(),
        ));
        assert!(
            refusal.contains("NativeComparisonFailure::UnsupportedConstructor"),
            "{category}::{label} must have a whole-arm named refusal"
        );
        assert!(
            refusal.contains(&format!("constructor:\"{label}\"")),
            "{category}::{label} refusal must retain its actual constructor name"
        );
    }
    supported
}

#[test]
fn actual_rholang_comparison_census_matches_enum_indices_and_carriers() {
    let language = actual_rholang();
    let categories = language
        .types
        .iter()
        .map(|ty| ty.name.to_string())
        .collect::<BTreeSet<_>>();
    assert_eq!(categories.len(), language.types.len(), "unique actual Rholang categories");
    let declarations =
        syn::parse2::<syn::File>(crate::gen::types::enums::generate_ast_enums(&language))
            .expect("actual Rholang enum declarations parse without compiling a language");
    let mut enums = BTreeMap::new();
    for item in declarations.items {
        if let syn::Item::Enum(item) = item {
            if categories.contains(&item.ident.to_string()) {
                assert!(
                    enums.insert(item.ident.to_string(), item).is_none(),
                    "one declaration per actual category"
                );
            }
        }
    }
    assert_eq!(enums.len(), categories.len(), "complete actual category census");
    let mut capture = String::from(
        "# Rholang comparison census; shallow support is not full-source admission\n\
         # C category comparison-index constructor supported/refused recipe\n\
         # F category comparison-index field-position carrier-recipe exact-Rust-type\n",
    );
    let mut rows = BTreeMap::new();
    let mut projection = String::from(
        "# Audited Rust source-association evidence, not a kernel-checked Rust interpretation.\n\
         # R/L recipes use existing GeneratedConstructorComparisonClasses Row/Field constructors.\n\
         # U marks a whole Bag-bearing row outside that vocabulary, not an operational refusal.\n\
         # Every row has R or U plus both A arms; C/F retain all operational carrier checks.\n\
         # Category identifiers denote the actual census categories; refused payloads have no recipe.\n\
         # R category ordinal constructor VariantKind scope-prefield-boundary formal-Row\n\
         # U category ordinal constructor VariantKind operational-supported projection-limitation\n\
         # L category ordinal logical-position formal-Field original-left-selector original-right-selector\n\
         # A category ordinal ordinary/checked actual-generated-arm\n",
    );
    let mut single_scopes = 0;
    let mut multi_scopes = 0;
    let mut maps = 0;
    let mut refused = 0;
    for language_type in &language.types {
        let category = &language_type.name;
        let declaration = enums
            .get(&category.to_string())
            .expect("actual category enum");
        let mut constructors = BTreeMap::new();
        for variant in &declaration.variants {
            assert!(
                constructors
                    .insert(variant.ident.to_string(), variant)
                    .is_none(),
                "{category} has unique constructor labels"
            );
        }
        let variants = collect_category_variants(category, &language);
        let indices = actual_indices(category, &language);
        let mut previous_ordinal = None;
        assert_eq!(constructors.len(), variants.len(), "{category} classifier covers actual enum");
        assert_eq!(indices.len(), variants.len(), "{category} classifier covers actual indices");
        for (index, kind) in variants.iter().enumerate() {
            if let Some(previous) = previous_ordinal {
                assert!(
                    previous < index,
                    "formal signature preserves strict numeric ordinal order"
                );
            }
            previous_ordinal = Some(index);
            let label = kind.label().to_string();
            let declaration = constructors
                .get(&label)
                .unwrap_or_else(|| panic!("{category}::{label} classifier lacks enum constructor"));
            assert_eq!(
                indices.get(&label),
                Some(&index),
                "{category}::{label} explicit comparison ordinal, not enum discriminant"
            );
            let supported = inspect_variant(
                &language,
                category,
                index,
                kind,
                declaration,
                &mut capture,
                &mut projection,
            );
            assert!(
                rows.insert((category.to_string(), label), supported)
                    .is_none(),
                "one census row per actual constructor"
            );
            if supported {
                match kind {
                    VariantKind::Binder { .. } => single_scopes += 1,
                    VariantKind::MultiBinder { .. } => multi_scopes += 1,
                    VariantKind::Collection { coll_type: CollectionType::HashMap, .. }
                    | VariantKind::CollectionLiteral {
                        coll_type: CollectionType::HashMap, ..
                    } => maps += 1,
                    _ => {},
                }
            } else {
                refused += 1;
            }
        }
    }
    assert_eq!(rows.len(), 2329, "bounded actual Rholang constructor snapshot");
    assert_eq!(
        capture
            .lines()
            .filter(|line| line.starts_with("C\t"))
            .count(),
        rows.len(),
        "operational census includes projected and unprojected constructors"
    );
    // Changed with the constructor snapshot above. No binder syntax was added
    // since a36d7f44, so only the higher-order families grew: 24 result
    // categories x 21 domains = 504 single scopes (one `Lam` each), and 504
    // `MLam` plus PNew and PNewUris = 506 multi scopes. The code was:
    // assert_eq!(
    //     (single_scopes, multi_scopes, refused),
    //     (441, 443, 10),
    //     "bounded scope/refusal snapshot must be reviewed if the actual language changes"
    // );
    assert_eq!(
        (single_scopes, multi_scopes, refused),
        (504, 506, 10),
        "bounded scope/refusal snapshot must be reviewed if the actual language changes"
    );
    assert_eq!(
        projection
            .lines()
            .filter(|line| line.starts_with("R\t") || line.starts_with("U\t"))
            .count(),
        rows.len()
    );
    assert_eq!(
        projection
            .lines()
            .filter(|line| line.starts_with("A\t"))
            .count(),
        2 * rows.len()
    );
    for (category, constructor, expected) in [
        ("Proc", "PNew", true),
        ("Proc", "PNewUris", true),
        ("Map", "MapLit", true),
        ("Proc", "PPar", true),
        ("Bag", "BagLit", true),
        ("Set", "SetLit", false),
        ("Pathmap", "PathmapLit", false),
    ] {
        assert_eq!(
            rows.get(&(category.to_owned(), constructor.to_owned())),
            Some(&expected),
            "required checked collection comparison boundary {category}::{constructor}"
        );
    }
    for (category, constructor) in [("Proc", "PPar"), ("Bag", "BagLit")] {
        let unprojected = projection
            .lines()
            .find(|line| {
                let columns = line.split('\t').collect::<Vec<_>>();
                columns.first() == Some(&"U")
                    && columns.get(1) == Some(&category)
                    && columns.get(3) == Some(&constructor)
            })
            .expect("operational Bag constructor must be explicitly unprojected");
        assert!(unprojected.contains("operational-supported=true"));
    }
    assert!(
        maps > 0 && refused > 0,
        "actual census must retain Map and explicitly refused alternatives"
    );
    writeln!(capture,
        "# counts: single-scopes={single_scopes} multi-scopes={multi_scopes} maps={maps} refused={refused}")
        .expect("append diagnostic census counts");
    // Ordinary tests write nothing. No arbitrary output path or full grammar
    // compilation; scope counts are diagnostics, not extra demo requirements.
    if let Ok(enabled) = std::env::var("METTAIL_CMP_CENSUS_CAPTURE") {
        assert_eq!(enabled, "1", "comparison census capture is opt-in only");
        let directory = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../target/verification/cmp-emitter");
        std::fs::create_dir_all(&directory).expect("create comparison census directory");
        std::fs::write(directory.join("rholang-census.tsv"), capture)
            .expect("write actual Rholang comparison census");
        std::fs::write(directory.join("rholang-source-projection.tsv"), projection)
            .expect("write separate logical source-projection evidence");
    }
}
