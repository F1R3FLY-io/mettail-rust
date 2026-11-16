use super::{
    decode_type_expr, decode_type_expr_with_aliases, expect_list, expect_string, identifier,
    require_len, require_tagged_len, tagged_head, TypeExpr,
};
use crate::canonical::{RhoValue, ValueDecodeError};
use mettail_grammar_core::rewrite_family::binding_roles::{BindingDeclaration, BindingType};
use mettail_grammar_core::rewrite_family::{RewriteGraphError, RewriteGraphRegistry};

#[derive(Debug)]
pub(crate) enum DecodedRuleContext<'a> {
    Ordinary(&'a RhoValue),
    RewriteFamily {
        domains: Vec<&'a RhoValue>,
        result: &'a RhoValue,
    },
}

pub(crate) fn decode_rule_context_type<'a>(
    value: &'a RhoValue,
    path: &str,
    allow_family: bool,
) -> Result<DecodedRuleContext<'a>, ValueDecodeError> {
    let ordinary_error = match decode_type_expr(value, path) {
        Ok(_) => return Ok(DecodedRuleContext::Ordinary(value)),
        Err(error) => error,
    };
    if !allow_family {
        return Err(ordinary_error);
    }
    let mut current = value;
    let mut current_path = path.to_string();
    let mut domains = Vec::new();
    loop {
        let values = expect_list(current, &current_path)?;
        match tagged_head(values, &current_path)? {
            "arrow" => {
                require_len(values, 3, &current_path)?;
                decode_type_expr(&values[1], &format!("{current_path}[1]"))?;
                domains.try_reserve(1).map_err(|_| {
                    ValueDecodeError::new(&current_path, "rewrite-family domain allocation failed")
                })?;
                domains.push(&values[1]);
                current = &values[2];
                current_path.push_str("[2]");
            },
            "rewrite" => {
                require_len(values, 2, &current_path)?;
                decode_type_expr(&values[1], &format!("{current_path}[1]"))?;
                return Ok(DecodedRuleContext::RewriteFamily { domains, result: &values[1] });
            },
            _ => return Err(ordinary_error),
        }
    }
}

#[derive(Debug)]
pub(crate) struct PreparedRewriteBinding {
    pub context_index: usize,
    pub name: String,
    pub original_type: RhoValue,
    pub value_type: Option<TypeExpr>,
    pub binding_type: BindingType<String>,
}

impl PreparedRewriteBinding {
    pub(crate) fn declaration(&self) -> BindingDeclaration<&str, &RhoValue, &str> {
        BindingDeclaration {
            context_index: self.context_index,
            name: &self.name,
            original_type: &self.original_type,
            binding_type: match &self.binding_type {
                BindingType::Ordinary => BindingType::Ordinary,
                BindingType::NamedGraph(graph) => BindingType::NamedGraph(graph.as_str()),
                BindingType::LegacyFamily => BindingType::LegacyFamily,
            },
        }
    }
}

pub(crate) fn prepare_rewrite_context(
    context: &[RhoValue],
    allow_aliases: bool,
    ordinary: &[&str],
    registry: &RewriteGraphRegistry<'_>,
    path: &str,
) -> Result<Vec<PreparedRewriteBinding>, ValueDecodeError> {
    let mut prepared = Vec::new();
    for (context_index, entry) in context.iter().enumerate() {
        let entry_path = format!("{path}[{context_index}]");
        let fields = expect_list(entry, &entry_path)?;
        require_tagged_len(fields, "typed", 3, &entry_path)?;
        let name = identifier(
            expect_string(&fields[1], &format!("{entry_path}[1]"))?,
            &format!("{entry_path}[1]"),
        )?;
        let raw_type = &fields[2];
        let type_path = format!("{entry_path}[2]");
        let legacy = decode_rule_context_type(raw_type, &type_path, true);
        let value_type = if !allow_aliases {
            match legacy? {
                DecodedRuleContext::Ordinary(_) => Some(decode_type_expr(raw_type, &type_path)?),
                DecodedRuleContext::RewriteFamily { .. } => None,
            }
        } else {
            let keep_legacy = if let Ok(DecodedRuleContext::RewriteFamily { result, .. }) = &legacy
            {
                match decode_type_expr(result, &type_path)? {
                    TypeExpr::Base(ref endpoint) => match registry.resolve_alias(endpoint) {
                        Ok(_) => false,
                        Err(RewriteGraphError::MissingAlias) => true,
                        Err(cause) => {
                            return Err(ValueDecodeError::new(
                                &type_path,
                                format!("cannot resolve rewrite alias for `{endpoint}`: {cause:?}"),
                            ));
                        },
                    },
                    _ => true,
                }
            } else {
                false
            };
            if keep_legacy {
                None
            } else {
                let ty = decode_type_expr_with_aliases(raw_type, &type_path, true)?;
                Some(super::graph_aliases::normalize_type(&ty, ordinary, registry, &type_path)?)
            }
        };
        let binding_type = if let Some(ty) = &value_type {
            let mut terminal = ty;
            while let TypeExpr::Arrow(_, codomain) = terminal {
                terminal = codomain;
            }
            match terminal {
                TypeExpr::Base(graph) if allow_aliases && registry.graph(graph).is_some() => {
                    BindingType::NamedGraph(graph.clone())
                },
                _ => BindingType::Ordinary,
            }
        } else {
            BindingType::LegacyFamily
        };
        prepared.try_reserve(1).map_err(|_| {
            ValueDecodeError::new(&entry_path, "rewrite-context preparation allocation failed")
        })?;
        prepared.push(PreparedRewriteBinding {
            context_index,
            name,
            original_type: raw_type.clone(),
            value_type,
            binding_type,
        });
    }
    Ok(prepared)
}

#[derive(Debug)]
pub(crate) struct PreparedRewriteSorts {
    pub binding: PreparedRewriteBinding,
    pub value_sort: Option<String>,
    pub family_domains: Vec<String>,
    pub family_result: Option<String>,
}

fn prepare_executable_sort(
    original: &RhoValue,
    ty: &TypeExpr,
    path: &str,
    theory: &mut mettail_grammar_core::TheoryCoreV1,
    indices: &mut std::collections::BTreeMap<String, usize>,
) -> Result<String, ValueDecodeError> {
    let mut pending = vec![ty];
    while let Some(ty) = pending.pop() {
        match ty {
            TypeExpr::Base(_) => {},
            TypeExpr::Multi(_) => {
                return Err(ValueDecodeError::new(
                    path,
                    "multi types are not executable rule context sorts",
                ));
            },
            TypeExpr::RewriteAlias(_) => {
                return Err(ValueDecodeError::new(
                    path,
                    "rewrite alias was not resolved before sort preparation",
                ));
            },
            TypeExpr::Arrow(domain, codomain) => {
                pending.push(domain);
                pending.push(codomain);
            },
            TypeExpr::Collection(_, key, value) => {
                pending.push(key);
                if let Some(value) = value {
                    pending.push(value);
                }
            },
        }
    }
    if decode_type_expr(original, path).is_ok() {
        let name = crate::theory_compile::decode_context_sort(original, path)?;
        if indices.contains_key(&name) {
            return Ok(name);
        }
    }
    super::ensure_theory_sort(ty, theory, indices)
}

pub(crate) fn prepare_rewrite_sorts(
    value: &RhoValue,
    path: &str,
    theory: &mut mettail_grammar_core::TheoryCoreV1,
    allow_aliases: bool,
) -> Result<Vec<PreparedRewriteSorts>, ValueDecodeError> {
    use mettail_grammar_core::{rewrite_family::RewriteGraphDeclaration, TheorySortKindV1};
    let values = super::expect_map(value, path)?;
    let context = match values.get("context") {
        Some(value) => expect_list(value, &format!("{path}.context"))?,
        None => &[],
    };
    let ordinary = theory
        .sorts
        .iter()
        .filter(|sort| !matches!(sort.kind, TheorySortKindV1::RewriteGraph { .. }))
        .map(|sort| sort.name.clone())
        .collect::<Vec<_>>();
    let graphs = theory
        .sorts
        .iter()
        .filter_map(|sort| match &sort.kind {
            TheorySortKindV1::RewriteGraph { endpoint, .. } => {
                Some((sort.name.clone(), endpoint.clone()))
            },
            _ => None,
        })
        .collect::<Vec<_>>();
    let ordinary = ordinary.iter().map(String::as_str).collect::<Vec<_>>();
    let declarations = graphs
        .iter()
        .map(|(name, endpoint)| RewriteGraphDeclaration { name, endpoint })
        .collect::<Vec<_>>();
    let registry = RewriteGraphRegistry::admit(&ordinary, &declarations).map_err(|cause| {
        ValueDecodeError::new(path, format!("invalid rewrite graphs: {cause:?}"))
    })?;
    let prepared = prepare_rewrite_context(
        context,
        allow_aliases,
        &ordinary,
        &registry,
        &format!("{path}.context"),
    )?;
    let mut indices = theory
        .sorts
        .iter()
        .enumerate()
        .map(|(index, sort)| (sort.name.clone(), index))
        .collect();
    let mut output = Vec::new();
    for binding in prepared {
        let value_sort = binding
            .value_type
            .as_ref()
            .map(|ty| {
                prepare_executable_sort(&binding.original_type, ty, path, theory, &mut indices)
            })
            .transpose()?;
        let mut family_domains = Vec::new();
        let family_result = match &binding.binding_type {
            BindingType::Ordinary => None,
            BindingType::NamedGraph(graph) => {
                let mut ty = binding.value_type.as_ref().ok_or_else(|| {
                    ValueDecodeError::new(path, "named binding has no value type")
                })?;
                let mut original = &binding.original_type;
                while let TypeExpr::Arrow(domain, codomain) = ty {
                    let fields = expect_list(original, path)?;
                    require_tagged_len(fields, "arrow", 3, path)?;
                    family_domains.push(prepare_executable_sort(
                        &fields[1],
                        domain,
                        path,
                        theory,
                        &mut indices,
                    )?);
                    ty = codomain;
                    original = &fields[2];
                }
                Some(
                    registry
                        .graph(graph)
                        .ok_or_else(|| {
                            ValueDecodeError::new(
                                path,
                                "selected graph is absent from the admitted registry",
                            )
                        })?
                        .declaration
                        .endpoint
                        .to_owned(),
                )
            },
            BindingType::LegacyFamily => {
                let DecodedRuleContext::RewriteFamily { domains, result } =
                    decode_rule_context_type(&binding.original_type, path, true)?
                else {
                    return Err(ValueDecodeError::new(
                        path,
                        "legacy binding has no family descriptor",
                    ));
                };
                for domain in domains {
                    family_domains.push(prepare_executable_sort(
                        domain,
                        &decode_type_expr(domain, path)?,
                        path,
                        theory,
                        &mut indices,
                    )?);
                }
                Some(prepare_executable_sort(
                    result,
                    &decode_type_expr(result, path)?,
                    path,
                    theory,
                    &mut indices,
                )?)
            },
        };
        output.try_reserve(1).map_err(|_| {
            ValueDecodeError::new(path, "rewrite sort preparation allocation failed")
        })?;
        output.push(PreparedRewriteSorts {
            binding,
            value_sort,
            family_domains,
            family_result,
        });
    }
    Ok(output)
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;
    use std::collections::BTreeMap;

    fn text(value: impl Into<String>) -> RhoValue {
        RhoValue::String(value.into())
    }

    fn tagged(tag: &str, values: impl IntoIterator<Item = RhoValue>) -> RhoValue {
        RhoValue::List(std::iter::once(text(tag)).chain(values).collect())
    }

    fn ordinary_type() -> impl Strategy<Value = RhoValue> {
        (0u16..256)
            .prop_map(|index| text(format!("Sort{index}")))
            .prop_recursive(5, 96, 3, |inner| {
                prop_oneof![
                    (prop::sample::select(vec!["multi", "bag", "set", "vec"]), inner.clone())
                        .prop_map(|(tag, value)| tagged(tag, [value])),
                    (prop::sample::select(vec!["arrow", "map", "pathmap"]), inner.clone(), inner,)
                        .prop_map(|(tag, first, second)| tagged(tag, [first, second])),
                ]
            })
    }

    fn assemble(domains: &[RhoValue], result: &RhoValue) -> RhoValue {
        domains
            .iter()
            .rev()
            .fold(tagged("rewrite", [result.clone()]), |tail, domain| {
                tagged("arrow", [domain.clone(), tail])
            })
    }

    proptest! {
        #[test]
        fn ordinary_values_retain_exact_payload(value in ordinary_type(), allow_family in any::<bool>()) {
            let DecodedRuleContext::Ordinary(decoded) =
                decode_rule_context_type(&value, "$.type", allow_family).unwrap()
            else { return Err(TestCaseError::fail("ordinary type became a rewrite family")); };
            prop_assert!(std::ptr::eq(decoded, &value));
            prop_assert_eq!(decoded, &value);
        }

        #[test]
        fn families_preserve_complete_ordered_types(
            domains in prop::collection::vec(ordinary_type(), 0..8),
            result in ordinary_type(),
        ) {
            let value = assemble(&domains, &result);
            let DecodedRuleContext::RewriteFamily { domains: actual, result: ending } =
                decode_rule_context_type(&value, "$.type", true).unwrap()
            else { return Err(TestCaseError::fail("family became an ordinary type")); };
            prop_assert_eq!(actual, domains.iter().collect::<Vec<_>>());
            prop_assert_eq!(ending, &result);
            prop_assert!(decode_rule_context_type(&value, "$.type", false).is_err());
            prop_assert!(decode_type_expr(&value, "$.type").is_err());
        }

        #[test]
        fn families_cannot_appear_inside_ordinary_domains_or_results(
            domain in ordinary_type(),
            result in ordinary_type(),
        ) {
            let invalid_domain = tagged("arrow", [tagged("rewrite", [domain]), tagged("rewrite", [result.clone()])]);
            let invalid_result = tagged("rewrite", [tagged("bag", [tagged("rewrite", [result])])]);
            prop_assert!(decode_rule_context_type(&invalid_domain, "$.type", true).is_err());
            prop_assert!(decode_rule_context_type(&invalid_result, "$.type", true).is_err());
        }
    }

    #[test]
    fn ordinary_names_and_invalid_tag_shapes_keep_existing_admission() {
        for name in ["Rewrite", "R", "rewrite"] {
            let value = text(name);
            assert!(matches!(
                decode_rule_context_type(&value, "$.type", true).unwrap(),
                DecodedRuleContext::Ordinary(_)
            ));
        }
        for value in [
            tagged("rewrite", []),
            tagged("rewrite", [text("P"), text("Q")]),
            tagged("unknown", [text("P")]),
            tagged("arrow", [text("P")]),
            tagged("rewrite", [text("not a category")]),
            tagged("bag", [tagged("rewrite", [text("P")])]),
            RhoValue::Nil,
        ] {
            assert!(decode_rule_context_type(&value, "$.type", true).is_err());
        }
    }

    #[test]
    fn semantic_rules_admit_families_only_in_rewrite_contexts() {
        let family = assemble(&[text("P")], &text("P"));
        let rule = RhoValue::Map(BTreeMap::from([
            ("name".into(), text("Under")),
            (
                "context".into(),
                RhoValue::List(vec![tagged("typed", [text("family"), family.clone()])]),
            ),
            ("left".into(), text("a")),
            ("right".into(), text("b")),
        ]));
        assert!(super::super::validate_rewrite(&rule, "$.rule").is_ok());
        assert!(super::super::validate_equation(&rule, "$.rule", false).is_err());
        let premise = tagged(
            "intrinsic",
            [RhoValue::Map(BTreeMap::from([
                ("op".into(), text("utf8_slice")),
                ("inputs".into(), RhoValue::List(vec![text("input"), text("start"), text("end")])),
                (
                    "outputs".into(),
                    RhoValue::List(vec![tagged("typed", [text("output"), family])]),
                ),
            ]))],
        );
        assert!(super::super::validate_premise(&premise, "$.premise", true).is_err());
    }

    #[test]
    fn codomain_scan_and_cleanup_use_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(|| {
                let domains = vec![text("P"); 2048];
                let value = assemble(&domains, &text("P"));
                let DecodedRuleContext::RewriteFamily { domains: actual, .. } =
                    decode_rule_context_type(&value, "$.type", true).unwrap()
                else {
                    panic!("family became an ordinary type");
                };
                assert_eq!(actual.len(), domains.len());
            })
            .unwrap()
            .join()
            .unwrap();
    }
}

#[cfg(test)]
mod preparation_tests;
