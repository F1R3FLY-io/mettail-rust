use super::*;
use crate::wpda_rule_analysis::authored_action::AuthoredActionContext;
use crate::wpda_rule_analysis::binder::rule::BinderRuleReader;
use crate::wpda_rule_analysis::binder::{ActionArgKind, BinderShape};
use crate::wpda_rule_analysis::binder_action_fields::{self, SelectedActionField};
use crate::wpda_rule_analysis::field_layout;
use mettail_ast::types::CollectionType;
use mettail_grammar_core::Production;

pub(super) struct RetainedAction {
    pub expected: Vec<u16>,
    slots: Vec<SourceSlot>,
    optionals: Vec<(Vec<usize>, usize)>,
    fields: Vec<RuntimeSourceField>,
}

struct SourceSlot {
    path: Vec<usize>,
    kind: SourceKind,
}

#[derive(Clone, Copy)]
enum SourceKind {
    Term(u16),
    GuestBody,
    Predicate,
    Binder {
        projection: BinderProjection,
        multiple: bool,
    },
    Text {
        identifier: bool,
    },
    Collection {
        category: u16,
        kind: CollectionKind,
    },
}

#[derive(Clone, Copy)]
pub(super) enum BinderProjection {
    Category(CategoryId),
    IdentifierList,
}

fn invalid(message: impl Into<String>) -> OwnedActionBuildError {
    OwnedActionBuildError::Source(message.into())
}

pub(super) fn prepare(
    context: &AuthoredActionContext<'_, '_>,
    shape: &BinderShape,
    production: &Production,
    grammar: &mettail_grammar_core::GrammarCoreV1,
    categories: &[String],
    core_categories: &[CategoryId],
) -> Result<RetainedAction, OwnedActionBuildError> {
    let rule = context
        .original_rule
        .ok_or_else(|| invalid("missing original binder rule"))?;
    if production.authored != Some(rule) {
        return Err(invalid("binder source production mismatch"));
    }
    let parameters = context
        .reader
        .term_context(rule)
        .ok_or_else(|| invalid("missing original binder parameters"))?;
    let layout = field_layout::field_layout_in(
        context.reader,
        parameters,
        context.reader.syntax_pattern(rule),
    );
    let fields = binder_action_fields::select_fields_in(context.reader, rule, &layout, shape)
        .map_err(|error| invalid(format!("{error:?}")))?;
    if !binder_action_fields::try_field_shapes_agree_in(
        context.reader,
        &layout,
        shape,
        &fields,
        |_| Ok::<_, std::convert::Infallible>(()),
    )
    .map_err(|error| invalid(format!("{error:?}")))?
    {
        return Err(invalid("binder field shape mismatch"));
    }
    let lookup = |name: &str| {
        categories
            .iter()
            .position(|category| category == name)
            .and_then(|index| u16::try_from(index).ok())
            .ok_or_else(|| OwnedActionBuildError::MissingCategory(name.into()))
    };
    let expected = shape
        .action_args
        .iter()
        .map(|kind| match kind {
            ActionArgKind::Term(name) => lookup(name),
            _ => Ok(ANY_CAT),
        })
        .collect::<Result<Vec<_>, _>>()?;
    if expected.len() != usize::from(shape.action_arity) {
        return Err(invalid("binder action arity mismatch"));
    }
    let mut raw = Vec::new();
    let mut syntax: Vec<_> = production
        .syntax
        .iter()
        .rev()
        .map(|item| (item, 0usize))
        .collect();
    while let Some((item, depth)) = syntax.pop() {
        match item {
            SyntaxItem::Token(_) => {},
            SyntaxItem::Sequence(items) => {
                syntax.extend(items.iter().rev().map(|item| (item, depth)))
            },
            SyntaxItem::Optional(items) => {
                syntax.extend(items.iter().rev().map(|item| (item, depth + 1)))
            },
            SyntaxItem::Separated { source, .. } => syntax.push((source, depth)),
            SyntaxItem::Category { .. }
            | SyntaxItem::Binder { .. }
            | SyntaxItem::CaptureIdent { .. }
            | SyntaxItem::CaptureToken { .. }
            | SyntaxItem::Repeat { .. }
            | SyntaxItem::Collection { key: None, .. }
            | SyntaxItem::ForeignLanguage { .. }
            | SyntaxItem::Guard { .. } => raw.push((item, depth)),
            _ => return Err(invalid("unsupported retained source slot")),
        }
    }
    let mut leaves = Vec::new();
    let mut optionals = Vec::new();
    let mut work: Vec<_> = shape
        .action_args
        .iter()
        .enumerate()
        .rev()
        .map(|(index, kind)| (vec![index], kind))
        .collect();
    while let Some((path, kind)) = work.pop() {
        if let ActionArgKind::Optional(inner) = kind {
            optionals.push((path.clone(), inner.len()));
            work.extend(inner.iter().enumerate().rev().map(|(index, kind)| {
                let mut child = path.clone();
                child.push(index);
                (child, kind)
            }));
        } else {
            leaves.push((path, kind));
        }
    }
    if leaves.len() != raw.len() {
        return Err(invalid("retained source raw arity mismatch"));
    }
    let mut slots = Vec::with_capacity(leaves.len());
    for ((path, kind), (item, depth)) in leaves.into_iter().zip(raw) {
        if path.len() != depth + 1 {
            return Err(invalid("retained source Optional depth mismatch"));
        }
        let (name, source_kind) = match (kind, item) {
            (ActionArgKind::Term(name), SyntaxItem::Category { category, slot }) => {
                let engine = lookup(name)?;
                if core_categories[usize::from(engine)] != *category {
                    return Err(invalid("retained term category mismatch"));
                }
                (slot, SourceKind::Term(engine))
            },
            (
                ActionArgKind::BinderName,
                SyntaxItem::Binder { category, slot, multiple: false, .. },
            ) => (
                slot,
                SourceKind::Binder {
                    projection: BinderProjection::Category(*category),
                    multiple: false,
                },
            ),
            (
                ActionArgKind::BinderList,
                SyntaxItem::Binder { category, slot, multiple: true, .. },
            ) => (
                slot,
                SourceKind::Binder {
                    projection: BinderProjection::Category(*category),
                    multiple: true,
                },
            ),
            (
                ActionArgKind::BinderList,
                SyntaxItem::Repeat { body, kind: CollectionKind::List, .. },
            ) => {
                let [SyntaxItem::CaptureIdent { slot }] = body.as_slice() else {
                    return Err(invalid("retained binder repetition requires one identifier slot"));
                };
                let token = mettail_grammar_core::runtime_identifier_token(grammar)
                    .ok_or_else(|| invalid("retained binder identifier token is unavailable"))?;
                if token.decoder != mettail_grammar_core::TokenDecoder::Text
                    || token.evaluation.is_some()
                {
                    return Err(invalid(
                        "retained binder repetition requires plain identifier text",
                    ));
                }
                (
                    slot,
                    SourceKind::Binder {
                        projection: BinderProjection::IdentifierList,
                        multiple: true,
                    },
                )
            },
            (
                ActionArgKind::GuestBody { param_name, .. },
                SyntaxItem::ForeignLanguage { slot, .. },
            ) if param_name == slot => (slot, SourceKind::GuestBody),
            (ActionArgKind::Predicate, SyntaxItem::Guard { slot }) => (slot, SourceKind::Predicate),
            (ActionArgKind::IdentText { .. }, SyntaxItem::CaptureIdent { slot }) => {
                (slot, SourceKind::Text { identifier: true })
            },
            (ActionArgKind::TokenText { .. }, SyntaxItem::CaptureToken { slot, .. }) => {
                (slot, SourceKind::Text { identifier: false })
            },
            (
                ActionArgKind::CollectionDrain { elem_cat, coll_kind },
                SyntaxItem::Collection { key: None, element, kind, slot, .. },
            ) => {
                let engine = lookup(elem_cat)?;
                let expected_kind = match coll_kind {
                    CollectionType::Vec => CollectionKind::List,
                    CollectionType::HashBag => CollectionKind::Bag,
                    CollectionType::HashSet => CollectionKind::Set,
                    _ => return Err(invalid("unsupported keyed source collection")),
                };
                if core_categories[usize::from(engine)] != *element || expected_kind != *kind {
                    return Err(invalid("retained collection slot mismatch"));
                }
                (slot, SourceKind::Collection { category: engine, kind: *kind })
            },
            _ => return Err(invalid("retained source action kind mismatch")),
        };
        let named_capture = match kind {
            ActionArgKind::TokenText { param_name }
            | ActionArgKind::IdentText { param_name }
            | ActionArgKind::GuestBody { param_name, .. } => param_name == name,
            _ => false,
        };
        if !named_capture
            && !shape
                .parameter_actions
                .iter()
                .any(|action| action.path == path && action.name == *name)
        {
            return Err(invalid("retained source occurrence mismatch"));
        }
        slots.push(SourceSlot { path, kind: source_kind });
    }
    Ok(RetainedAction {
        expected,
        slots,
        optionals,
        fields: fields
            .into_iter()
            .map(|field| match field {
                SelectedActionField::Value { path } => RuntimeSourceField::Value { path },
                SelectedActionField::Scope { binder, body, multiple, optional } => {
                    RuntimeSourceField::Scope { binder, body, multiple, optional }
                },
            })
            .collect(),
    })
}

impl RetainedAction {
    pub(super) fn raw_arity(&self) -> usize {
        self.slots.len()
    }
}

fn argument<'a>(args: &'a [ActionArg], path: &[usize]) -> Option<Option<&'a ActionArg>> {
    let (first, rest) = path.split_first()?;
    let mut value = args.get(*first)?;
    for index in rest {
        match value {
            ActionArg::Optional(None) => return Some(None),
            ActionArg::Optional(Some(inner)) => value = inner.get(*index)?,
            _ => return None,
        }
    }
    Some(Some(value))
}

pub(super) fn pattern(
    names: &[String],
    multiple: bool,
    projection: BinderProjection,
    mut intern: impl FnMut(&str) -> moniker::FreeVar<String>,
) -> Option<(Vec<moniker::FreeVar<String>>, DynamicValue)> {
    if (!multiple && names.len() != 1)
        || (!multiple && matches!(projection, BinderProjection::IdentifierList))
    {
        return None;
    }
    let variables: Vec<_> = names.iter().map(|name| intern(name)).collect();
    let raw = match projection {
        BinderProjection::Category(category) => {
            let mut raw: Vec<_> = variables
                .iter()
                .map(|variable| DynamicValue::NativeVariable {
                    category,
                    variable: variable.clone(),
                })
                .collect();
            if multiple {
                DynamicValue::Sequence(raw)
            } else {
                raw.pop()?
            }
        },
        BinderProjection::IdentifierList => DynamicValue::Collection {
            kind: CollectionKind::List,
            entries: names.iter().cloned().map(DynamicValue::Text).collect(),
        },
    };
    Some((variables, raw))
}

fn wrap_optional(
    mut value: DynamicValue,
    args: &[ActionArg],
    path: &[usize],
) -> Option<DynamicValue> {
    for depth in (1..path.len()).rev() {
        value = match argument(args, &path[..depth])? {
            Some(ActionArg::Optional(Some(_))) => DynamicValue::Sequence(vec![value]),
            Some(ActionArg::Optional(None)) | None => DynamicValue::Sequence(Vec::new()),
            _ => return None,
        };
    }
    Some(value)
}

impl OwnedActionProvider<'_, '_, '_, '_, '_> {
    pub(super) fn execute_retained(
        &self,
        category: u16,
        rule: u16,
        row: &Row<'_>,
        retained: &RetainedAction,
        builder: &mut SemanticBuilder,
        args: &[ActionArg],
        span: SourceSpan,
    ) -> Result<(), ActionInvocationError> {
        let mut arguments = Vec::new();
        for (path, expected) in &retained.optionals {
            match argument(args, path) {
                Some(Some(ActionArg::Optional(inner))) => {
                    if inner.as_ref().is_some_and(|inner| inner.len() != *expected) {
                        return Ok(());
                    }
                    arguments.push(RuntimeSourceArgument {
                        path: path.clone(),
                        payload: RuntimeSourcePayload::Optional { present: inner.is_some() },
                    });
                },
                Some(None) => {},
                _ => return Ok(()),
            }
        }
        let mut values = vec![None; retained.slots.len()];
        let mut collections = Vec::new();
        let mut captures = Vec::new();
        let mut capture_paths = Vec::new();
        for (index, slot) in retained.slots.iter().enumerate() {
            let Some(arg) = argument(args, &slot.path) else {
                return Ok(());
            };
            let Some(arg) = arg else { continue };
            let payload = match (&slot.kind, arg) {
                (SourceKind::GuestBody, ActionArg::GuestBody(capture)) => {
                    use mettail_grammar_core::FltStructuralInput;
                    let selector = mettail_grammar_core::native_variable::get_or_create_var(
                        &capture.selector_name,
                    );
                    let Ok(bounds) = mettail_grammar_core::structural_flt_bounds(
                        &capture.open_src,
                        &capture.body_src,
                        capture.holes.len(),
                        capture.as_ref().pieces(),
                        &capture.close_src,
                    ) else {
                        return Ok(());
                    };
                    if mettail_grammar_core::validate_flt_structural(capture.as_ref(), bounds)
                        .is_err()
                    {
                        return Ok(());
                    }
                    let source = RuntimeSource::new(RuntimeSourceNode {
                        origin: self.source_origin(category, Some(rule), row.production, span)?,
                        kind: RuntimeSourceKind::GuestBody {
                            capture: std::sync::Arc::clone(capture),
                            selector,
                            bounds,
                        },
                    });
                    values[index] = Some(raw_term(
                        DynamicValue::Source {
                            source: source.clone(),
                            projection: RuntimeSourceProjection::ReductionSyntax,
                        },
                        span,
                    ));
                    RuntimeSourcePayload::Term(source)
                },
                (SourceKind::Predicate, ActionArg::Predicate(value)) => {
                    let Ok(predicate) = std::sync::Arc::clone(value)
                        .downcast::<mettail_grammar_core::BehavioralPred>()
                    else {
                        return Ok(());
                    };
                    let source = RuntimeSource::new(RuntimeSourceNode {
                        origin: self.source_origin(category, Some(rule), row.production, span)?,
                        kind: RuntimeSourceKind::Predicate(predicate),
                    });
                    values[index] = Some(raw_term(
                        DynamicValue::Source {
                            source: source.clone(),
                            projection: RuntimeSourceProjection::ReductionSyntax,
                        },
                        span,
                    ));
                    RuntimeSourcePayload::Term(source)
                },
                (SourceKind::Term(expected), ActionArg::Term { value, .. }) => {
                    let Some(term) = value.downcast_ref::<OwnedTerm>() else {
                        return Ok(());
                    };
                    if term.category != *expected {
                        return Ok(());
                    }
                    values[index] = Some(term.clone());
                    RuntimeSourcePayload::Term(self.source_of(term)?)
                },
                (SourceKind::Binder { multiple, .. }, ActionArg::BinderScope(handle)) => {
                    if !multiple && handle.names.len() != 1 {
                        return Ok(());
                    }
                    RuntimeSourcePayload::Binder {
                        names: handle.names.clone(),
                        variables: Vec::new(),
                        depth: handle.depth,
                        raw: None,
                    }
                },
                (SourceKind::Text { identifier: true }, ActionArg::Ident { name, pos }) => {
                    captures.push(name.clone());
                    capture_paths.push(slot.path.clone());
                    values[index] = Some(raw_term(DynamicValue::Text(name.clone()), span));
                    RuntimeSourcePayload::Text {
                        text: name.clone(),
                        identifier: true,
                        position: *pos,
                        occurrence: None,
                    }
                },
                (
                    SourceKind::Text { identifier: false },
                    ActionArg::Token { text, pos, occurrence, .. },
                ) => {
                    captures.push(text.clone());
                    capture_paths.push(slot.path.clone());
                    values[index] = Some(raw_term(DynamicValue::Text(text.clone()), span));
                    RuntimeSourcePayload::Text {
                        text: text.clone(),
                        identifier: false,
                        position: *pos,
                        occurrence: *occurrence,
                    }
                },
                (SourceKind::Collection { category, kind }, arg) => {
                    let Some(id) = arg.as_collection_id() else {
                        return Ok(());
                    };
                    collections.push((index, id, *category, *kind));
                    continue;
                },
                _ => return Ok(()),
            };
            arguments.push(RuntimeSourceArgument { path: slot.path.clone(), payload });
        }
        for (index, id, category, kind) in collections.into_iter().rev() {
            let drained = builder.drain_collection(id);
            let Some(term) = self.collection(category, kind, drained, span)? else {
                return Ok(());
            };
            arguments.push(RuntimeSourceArgument {
                path: retained.slots[index].path.clone(),
                payload: RuntimeSourcePayload::Term(self.source_of(&term)?),
            });
            values[index] = Some(term);
        }
        for field in &retained.fields {
            let RuntimeSourceField::Scope { binder, body, multiple, optional } = field else {
                continue;
            };
            let Some(binder_arg) = argument(args, binder) else {
                return Ok(());
            };
            let Some(body_arg) = argument(args, body) else {
                return Ok(());
            };
            match (binder_arg, body_arg) {
                (None, None) if *optional => continue,
                (Some(ActionArg::BinderScope(_)), Some(ActionArg::Term { .. })) => {},
                _ => return Ok(()),
            }
            let Some((index, slot)) = retained
                .slots
                .iter()
                .enumerate()
                .find(|(_, slot)| slot.path == *binder)
            else {
                return Err(ActionInvocationError::InvalidActionContext);
            };
            let SourceKind::Binder { projection, multiple: actual_multiple } = slot.kind else {
                return Err(ActionInvocationError::InvalidActionContext);
            };
            if actual_multiple != *multiple || values[index].is_some() {
                return Err(ActionInvocationError::InvalidActionContext);
            }
            let Some(source) = arguments.iter_mut().find(|arg| arg.path == *binder) else {
                return Err(ActionInvocationError::InvalidActionContext);
            };
            let RuntimeSourcePayload::Binder { names, variables, raw: retained_raw, .. } =
                &mut source.payload
            else {
                return Err(ActionInvocationError::InvalidActionContext);
            };
            let Some((identities, raw)) = pattern(names, *multiple, projection, |name| {
                mettail_grammar_core::native_variable::get_or_create_var(name)
            }) else {
                return Ok(());
            };
            *variables = identities;
            *retained_raw = Some(raw.clone());
            values[index] = Some(raw_term(raw, span));
        }
        let mut inputs = Vec::with_capacity(values.len());
        for (slot, value) in retained.slots.iter().zip(values) {
            let present = argument(args, &slot.path)
                .ok_or(ActionInvocationError::InvalidActionContext)?
                .is_some();
            let term = match value {
                Some(term) => term,
                None if !present => raw_term(DynamicValue::Sequence(Vec::new()), span),
                None => return Ok(()),
            };
            let syntax = wrap_optional(term.syntax, args, &slot.path)
                .ok_or(ActionInvocationError::InvalidActionContext)?;
            let value = wrap_optional(term.value, args, &slot.path)
                .ok_or(ActionInvocationError::InvalidActionContext)?;
            inputs.push(OwnedTerm { syntax, value, ..term });
        }
        let plan = row
            .plan
            .ok_or(ActionInvocationError::InvalidActionContext)?;
        let mut term = reduce(self.source.session(), category, plan, &inputs, &captures, span)?;
        term.production = row.production;
        arguments.sort_by(|left, right| left.path.cmp(&right.path));
        let source = RuntimeSource::new(RuntimeSourceNode {
            origin: self.source_origin(category, Some(rule), row.production, span)?,
            kind: RuntimeSourceKind::Action {
                head: mettail_grammar_core::RuntimeSourceHead::Constructor(plan.constructor),
                arguments,
                fields: retained.fields.clone(),
                native_value: plan.evaluation.as_ref().map(|_| term.value.clone()),
                reduction: Some(mettail_grammar_core::RuntimeSourceReduction {
                    input_paths: retained
                        .slots
                        .iter()
                        .map(|slot| slot.path.clone())
                        .collect(),
                    capture_paths,
                    fields: plan.fields.clone(),
                }),
            },
        });
        term.syntax = DynamicValue::Source {
            source: source.clone(),
            projection: RuntimeSourceProjection::ReductionSyntax,
        };
        if plan.evaluation.is_none() {
            term.value = DynamicValue::Source {
                source: source.clone(),
                projection: RuntimeSourceProjection::ReductionValue,
            };
        }
        term.source = Some(source);
        builder.push_term(term);
        Ok(())
    }
}

fn raw_term(value: DynamicValue, span: SourceSpan) -> OwnedTerm {
    OwnedTerm {
        source: None,
        category: ANY_CAT,
        production: None,
        syntax: value.clone(),
        value,
        span,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(64))]

        #[test]
        fn generated_owned_repeat_text_projection(
            names in proptest::collection::vec("[a-z]{1,5}", 0..8),
        ) {
            let mut calls = Vec::new();
            let mut identities = std::collections::HashMap::new();
            let (variables, raw) = pattern(&names, true, BinderProjection::IdentifierList, |name| {
                calls.push(name.to_owned());
                identities.entry(name.to_owned())
                    .or_insert_with(|| moniker::FreeVar::fresh_named(name.to_owned())).clone()
            }).unwrap();
            prop_assert_eq!(&calls, &names);
            prop_assert_eq!(variables.len(), names.len());
            for (name, variable) in names.iter().zip(&variables) {
                prop_assert_eq!(variable, identities.get(name).unwrap());
            }
            let DynamicValue::Collection { kind, entries } = &raw else { panic!() };
            prop_assert_eq!(*kind, CollectionKind::List);
            let expected: Vec<_> = names.iter().cloned().map(DynamicValue::Text).collect();
            prop_assert_eq!(entries, &expected);
            let mut calls = 0;
            let rejected = pattern(&names, false, BinderProjection::IdentifierList, |_| {
                calls += 1;
                moniker::FreeVar::fresh_named("unused".to_owned())
            });
            prop_assert!(rejected.is_none());
            prop_assert_eq!(calls, 0);
        }

        #[test]
        fn generated_owned_binder_pattern_erasure(
            names in proptest::collection::vec("[a-z]{1,5}", 0..8),
            category in 0u32..32,
        ) {
            for multiple in [false, true] {
                let mut calls = Vec::new();
                let mut identities = std::collections::HashMap::new();
                let result = pattern(&names, multiple, BinderProjection::Category(CategoryId(category)), |name| {
                    calls.push(name.to_owned());
                    identities.entry(name.to_owned())
                        .or_insert_with(|| moniker::FreeVar::fresh_named(name.to_owned())).clone()
                });
                if !multiple && names.len() != 1 {
                    prop_assert!(result.is_none());
                    prop_assert!(calls.is_empty());
                    prop_assert!(identities.is_empty());
                    continue;
                }
                let (retained, raw) = result.unwrap();
                prop_assert_eq!(&calls, &names);
                prop_assert_eq!(retained.len(), names.len());
                for (name, variable) in names.iter().zip(&retained) {
                    prop_assert_eq!(variable, identities.get(name).unwrap());
                }
                let values = if multiple {
                    let DynamicValue::Sequence(values) = &raw else { panic!() };
                    values.as_slice()
                } else {
                    std::slice::from_ref(&raw)
                };
                prop_assert_eq!(values.len(), names.len());
                for (name, raw) in names.iter().zip(values) {
                    let DynamicValue::NativeVariable { category: actual_category, variable } = raw else { panic!() };
                    prop_assert_eq!(*actual_category, CategoryId(category));
                    prop_assert_eq!(variable, identities.get(name).unwrap());
                }
            }
        }
    }
}
