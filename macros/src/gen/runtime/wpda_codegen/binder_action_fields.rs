use super::binder::{ActionArgKind, BinderShape, FieldShape, FieldShapeTag};
use crate::gen::capture::{FieldLayout, FieldSlotSource};
use crate::gen::term_param_walk::{TermParamLeafKind, TermParamLeaves};
use mettail_ast::grammar::{GrammarRule, TermParam};
use proc_macro2::TokenStream;
use quote::quote;
use std::collections::HashMap;

pub(super) enum SelectedField {
    Value {
        path: Vec<usize>,
        shape: FieldShape,
    },
    Scope {
        binder: Vec<usize>,
        body: Vec<usize>,
        multiple: bool,
        optional: bool,
    },
}

impl SelectedField {
    pub(super) fn shape(&self) -> FieldShape {
        match self {
            Self::Value { shape, .. } => shape.clone(),
            Self::Scope { optional, .. } => FieldShape {
                tag: FieldShapeTag::Scope,
                optional: *optional,
            },
        }
    }

    pub(super) fn construct(&self, values: &HashMap<Vec<usize>, TokenStream>) -> TokenStream {
        match self {
            Self::Value { path, .. } => {
                values.get(path).expect("checked action field path").clone()
            },
            Self::Scope { binder, body, multiple, optional } => {
                let names = values.get(binder).expect("checked binder path");
                let body = values.get(body).expect("checked body path");
                let pattern = if *multiple {
                    quote! { names.into_iter().map(|name| mettail_runtime::Binder(mettail_runtime::get_or_create_var(name))).collect::<Vec<_>>() }
                } else {
                    quote! { mettail_runtime::Binder(mettail_runtime::get_or_create_var(names)) }
                };
                if *optional {
                    quote! { match (#names, #body) {
                        (None, None) => None,
                        (Some(names), Some(body)) => Some(mettail_runtime::Scope::new(#pattern, body)),
                        _ => return,
                    } }
                } else {
                    quote! {{ let names = #names; mettail_runtime::Scope::new(#pattern, #body) }}
                }
            },
        }
    }
}

pub(super) fn action_leaves(args: &[ActionArgKind]) -> Vec<(Vec<usize>, &ActionArgKind)> {
    let mut frames = vec![(args, 0)];
    let mut path = Vec::new();
    let mut leaves = Vec::new();
    while let Some((items, next)) = frames.last_mut() {
        if *next == items.len() {
            frames.pop();
            path.pop();
            continue;
        }
        let index = *next;
        *next += 1;
        path.push(index);
        match &items[index] {
            ActionArgKind::Optional(inner) => frames.push((inner, 0)),
            kind => {
                leaves.push((path.clone(), kind));
                path.pop();
            },
        }
    }
    leaves
}

fn kind_shape(kind: &ActionArgKind, optional: bool) -> Option<FieldShape> {
    let tag = match kind {
        ActionArgKind::TokenText { .. } => FieldShapeTag::TokenText,
        ActionArgKind::IdentText { .. } => FieldShapeTag::IdentText,
        ActionArgKind::GuestBody { .. } => FieldShapeTag::GuestBody,
        ActionArgKind::Term(category) => FieldShapeTag::Term(category.clone()),
        ActionArgKind::Predicate => FieldShapeTag::Predicate,
        ActionArgKind::CollectionDrain { elem_cat, coll_kind } => {
            FieldShapeTag::Collection(elem_cat.clone(), coll_kind.clone())
        },
        _ => return None,
    };
    Some(FieldShape { tag, optional })
}

pub(super) fn select_fields(
    rule: &GrammarRule,
    layout: &FieldLayout<'_>,
    shape: &BinderShape,
) -> Result<Vec<SelectedField>, String> {
    let mut owners: HashMap<String, Vec<&TermParam>> = HashMap::new();
    for leaf in TermParamLeaves::new(rule.term_context.as_deref().unwrap_or_default(), false) {
        let param = leaf.kind.param();
        match leaf.kind {
            TermParamLeafKind::Simple { name, .. } | TermParamLeafKind::GuardBody { name, .. } => {
                owners.entry(name.to_string()).or_default().push(param);
            },
            TermParamLeafKind::Abstraction { binder, body, .. }
            | TermParamLeafKind::MultiAbstraction { binder, body, .. } => {
                owners.entry(binder.to_string()).or_default().push(param);
                owners.entry(body.to_string()).or_default().push(param);
            },
        }
    }
    let leaves = action_leaves(&shape.action_args);
    let mut occurrences = HashMap::<String, usize>::new();
    let mut parameter_path = |name: &str, param: &TermParam| -> Result<Vec<usize>, String> {
        let owner = owners
            .get(name)
            .filter(|owners| owners.len() == 1)
            .and_then(|owners| owners.first())
            .ok_or_else(|| format!("ambiguous or missing parameter `{name}`"))?;
        if !std::ptr::eq(*owner, param) {
            return Err(format!("action source `{name}` belongs to another parameter"));
        }
        let mut sources = shape
            .parameter_actions
            .iter()
            .filter(|source| source.name == name);
        let source = if matches!(param, TermParam::Simple { .. } | TermParam::GuardBody { .. }) {
            let occurrence = occurrences.entry(name.to_owned()).or_default();
            let source = sources
                .nth(*occurrence)
                .ok_or_else(|| format!("missing action occurrence {} for `{name}`", *occurrence))?;
            *occurrence += 1;
            source
        } else {
            let source = sources
                .next()
                .ok_or_else(|| format!("missing action source `{name}`"))?;
            if sources.next().is_some() {
                return Err(format!("ambiguous action source `{name}`"));
            }
            source
        };
        if shape
            .parameter_actions
            .iter()
            .filter(|entry| entry.path == source.path)
            .count()
            != 1
        {
            return Err(format!("reused action path for `{name}`"));
        }
        Ok(source.path.clone())
    };
    let kind_at = |path: &[usize]| {
        leaves
            .iter()
            .find(|(key, _)| key == path)
            .map(|(_, kind)| *kind)
            .ok_or_else(|| format!("missing action path {path:?}"))
    };
    let mut selected = Vec::with_capacity(layout.slots.len());
    for slot in &layout.slots {
        match slot.source {
            FieldSlotSource::Param(
                param @ (TermParam::Abstraction { binder, body, ty }
                | TermParam::MultiAbstraction { binder, body, ty }),
            ) => {
                let multiple = matches!(param, TermParam::MultiAbstraction { .. });
                let binder_path = parameter_path(&binder.to_string(), param)?;
                let body_path = parameter_path(&body.to_string(), param)?;
                let mettail_ast::types::TypeExpr::Arrow { codomain, .. } = ty else {
                    return Err("scope arrow type required".into());
                };
                let (_, category) = codomain
                    .physical_category()
                    .map_err(|_| "scope body category required")?;
                let binder_matches = matches!(
                    (multiple, kind_at(&binder_path)?),
                    (false, ActionArgKind::BinderName) | (true, ActionArgKind::BinderList)
                );
                let body_matches = matches!(kind_at(&body_path)?, ActionArgKind::Term(actual) if actual == &category.to_string());
                if !binder_matches
                    || !body_matches
                    || (binder_path.len() > 1) != slot.optional
                    || (body_path.len() > 1) != slot.optional
                {
                    return Err(format!(
                        "scope `{}` has inconsistent binder/body actions",
                        slot.name
                    ));
                }
                selected.push(SelectedField::Scope {
                    binder: binder_path,
                    body: body_path,
                    multiple,
                    optional: slot.optional,
                });
            },
            _ => {
                let path = match slot.source {
                    FieldSlotSource::Param(param) => parameter_path(&slot.name, param)?,
                    _ => {
                        let mut matches = leaves.iter().filter(|(_, kind)| matches!(kind,
                            ActionArgKind::TokenText { param_name } | ActionArgKind::GuestBody { param_name, .. }
                            if param_name == &slot.name));
                        let (path, _) = matches
                            .next()
                            .ok_or_else(|| format!("missing capture `{}`", slot.name))?;
                        if matches.next().is_some() {
                            return Err(format!("ambiguous capture `{}`", slot.name));
                        }
                        path.clone()
                    },
                };
                let shape = kind_shape(kind_at(&path)?, path.len() > 1)
                    .ok_or_else(|| format!("invalid value action `{}`", slot.name))?;
                selected.push(SelectedField::Value { path, shape });
            },
        }
    }
    Ok(selected)
}
