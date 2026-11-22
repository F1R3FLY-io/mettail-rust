use super::binder::{BinderShape, FieldShape, FieldShapeTag};
use crate::gen::capture::FieldLayout;
use mettail_ast::grammar::GrammarRule;
use mettail_prattail::wpda_rule_analysis::binder_action_fields::{
    self as shared, ActionSelectionError, SelectedActionField,
};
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

pub(super) fn select_fields(
    rule: &GrammarRule,
    layout: &FieldLayout<'_>,
    shape: &BinderShape,
) -> Result<Vec<SelectedField>, String> {
    let selected =
        shared::select_fields_in(&super::binder::MacroBinderSyntaxReader, rule, layout, shape)
            .map_err(|error| match error {
                ActionSelectionError::Invalid(message) => message,
                ActionSelectionError::Allocation => {
                    "action field selection allocation failed".into()
                },
                ActionSelectionError::SizeOverflow => "action field selection size overflow".into(),
                ActionSelectionError::InvalidParameterIndex(index) => {
                    format!("invalid parameter index {index}")
                },
                ActionSelectionError::Admission(never) => match never {},
            })?
            .into_iter()
            .map(|field| match field {
                SelectedActionField::Value { path } => {
                    let kind = shared::action_at_path(&shape.action_args, &path)
                        .expect("checked action field path");
                    let shape = shared::value_field_shape_infallible(kind, path.len() > 1)
                        .expect("checked value action");
                    SelectedField::Value { path, shape }
                },
                SelectedActionField::Scope { binder, body, multiple, optional } => {
                    SelectedField::Scope { binder, body, multiple, optional }
                },
            })
            .collect();
    Ok(selected)
}
