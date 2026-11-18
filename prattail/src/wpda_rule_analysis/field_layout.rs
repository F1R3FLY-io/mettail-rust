use super::binder::optional::{
    BinderSyntaxObservation, BinderSyntaxReader, OptionalOperationObservation,
};
use super::binder::rule::{BinderRuleReader, MapZipObservation};
use super::binder::term_param::{
    TermParamLeafKind, TermParamLeaves, TermParamObservation, TermParamReader,
};
use mettail_ast::grammar::DelimitedRegionKind;
use std::collections::HashSet;

#[derive(Debug, Clone, Copy)]
pub enum FieldSlotSource<P, N> {
    TokenText {
        kind: N,
    },
    GuestBody {
        open: N,
        close: N,
        kind: DelimitedRegionKind,
    },
    Param(P),
}

pub struct FieldSlot<P, N> {
    pub name: String,
    pub source: FieldSlotSource<P, N>,
    pub optional: bool,
}

pub struct FieldLayout<P, N> {
    pub slots: Vec<FieldSlot<P, N>>,
}

pub type ReaderSlot<'s, R> =
    FieldSlot<<R as TermParamReader<'s>>::Param, <R as BinderSyntaxReader<'s>>::Name>;
pub type ReaderLayout<'s, R> =
    FieldLayout<<R as TermParamReader<'s>>::Param, <R as BinderSyntaxReader<'s>>::Name>;

pub fn selected_scope_param_in<'s, R: BinderRuleReader<'s>>(
    reader: &'s R,
    term_context: R::Parameters,
) -> Option<R::Param> {
    let find = |multiple| {
        (0..reader.params_len(term_context)).find_map(|index| {
            let param = reader
                .param_at(term_context, index)
                .expect("parameter index is in bounds");
            match (multiple, reader.param(param)) {
                (true, TermParamObservation::MultiAbstraction { .. })
                | (false, TermParamObservation::Abstraction { .. }) => Some(param),
                _ => None,
            }
        })
    };
    find(true).or_else(|| find(false))
}

pub fn field_layout_in<'s, R: BinderRuleReader<'s>>(
    reader: &'s R,
    term_context: R::Parameters,
    syntax_pattern: Option<R::Sequence>,
) -> ReaderLayout<'s, R> {
    let Some(syntax_pattern) = syntax_pattern else {
        let mut slots = Vec::new();
        push_declaration_order_in(reader, term_context, false, &mut slots);
        return FieldLayout { slots };
    };
    let selected = selected_scope_param_in(reader, term_context);
    let mut slots = Vec::new();
    walk_pattern_in(reader, syntax_pattern, term_context, selected, false, &mut slots);
    let reached: HashSet<R::ParamKey> = slots
        .iter()
        .filter_map(|slot| match slot.source {
            FieldSlotSource::Param(param) => Some(reader.param_key(param)),
            _ => None,
        })
        .collect();
    let mut declarations = Vec::new();
    push_declaration_order_in(reader, term_context, false, &mut declarations);
    let mut trailing = None;
    for slot in declarations {
        let FieldSlotSource::Param(param) = slot.source else {
            unreachable!()
        };
        if selected.is_some_and(|scope| reader.param_key(scope) == reader.param_key(param)) {
            trailing = Some(slot);
        } else if !reached.contains(&reader.param_key(param)) {
            slots.push(slot);
        }
    }
    slots.extend(trailing);
    FieldLayout { slots }
}

pub fn push_declaration_order_in<'s, R: BinderRuleReader<'s>>(
    reader: &'s R,
    term_context: R::Parameters,
    optional: bool,
    out: &mut Vec<ReaderSlot<'s, R>>,
) {
    for leaf in TermParamLeaves::new(reader, term_context, optional) {
        let param = leaf.kind.param();
        let name = match leaf.kind {
            TermParamLeafKind::Simple { name, .. } | TermParamLeafKind::GuardBody { name, .. } => {
                name
            },
            TermParamLeafKind::Abstraction { body, .. }
            | TermParamLeafKind::MultiAbstraction { body, .. } => body,
        };
        out.push(FieldSlot {
            name: name.to_string(),
            source: FieldSlotSource::Param(param),
            optional: leaf.is_optional,
        });
    }
}

pub fn find_param_in<'s, R: BinderRuleReader<'s>>(
    reader: &'s R,
    term_context: R::Parameters,
    name: &str,
) -> Option<(R::Param, bool)> {
    for leaf in TermParamLeaves::new(reader, term_context, false) {
        let candidate = match leaf.kind {
            TermParamLeafKind::Simple { name, .. } | TermParamLeafKind::GuardBody { name, .. } => {
                name
            },
            TermParamLeafKind::Abstraction { body, .. }
            | TermParamLeafKind::MultiAbstraction { body, .. } => body,
        };
        if reader.name_matches_spelling(candidate, name) {
            return Some((leaf.kind.param(), leaf.is_optional));
        }
    }
    None
}

fn push_named_param_in<'s, R: BinderRuleReader<'s>>(
    reader: &'s R,
    name: String,
    term_context: R::Parameters,
    selected: Option<R::Param>,
    out: &mut Vec<ReaderSlot<'s, R>>,
) {
    if let Some((param, optional)) = find_param_in(reader, term_context, &name) {
        if selected.is_some_and(|scope| reader.param_key(scope) == reader.param_key(param)) {
            return;
        }
        out.push(FieldSlot {
            name,
            source: FieldSlotSource::Param(param),
            optional,
        });
    }
}

pub fn walk_pattern_in<'s, R: BinderRuleReader<'s>>(
    reader: &'s R,
    exprs: R::Sequence,
    term_context: R::Parameters,
    selected: Option<R::Param>,
    optional: bool,
    out: &mut Vec<ReaderSlot<'s, R>>,
) {
    let mut work: Vec<_> = (0..reader.sequence_len(exprs))
        .rev()
        .map(|index| (exprs, index, optional))
        .collect();
    while let Some((sequence, index, optional)) = work.pop() {
        match reader
            .at(sequence, index)
            .expect("syntax index is in bounds")
        {
            BinderSyntaxObservation::Literal(_) => {},
            BinderSyntaxObservation::TokenKind { name, bind } => {
                let field_name = bind
                    .map(|bind| bind.to_string())
                    .unwrap_or_else(|| format!("__tok_{}", name.to_string()));
                out.push(FieldSlot {
                    name: field_name,
                    source: FieldSlotSource::TokenText { kind: name },
                    optional,
                });
            },
            BinderSyntaxObservation::Param(name) => {
                push_named_param_in(reader, name.to_string(), term_context, selected, out);
            },
            BinderSyntaxObservation::GuestBody { open, close, bind, kind } => {
                out.push(FieldSlot {
                    name: bind.to_string(),
                    source: FieldSlotSource::GuestBody { open, close, kind },
                    optional,
                });
            },
            BinderSyntaxObservation::Op(operation) => match reader.operation(operation) {
                OptionalOperationObservation::Opt { inner } => {
                    work.extend(
                        (0..reader.sequence_len(inner))
                            .rev()
                            .map(|index| (inner, index, true)),
                    );
                },
                OptionalOperationObservation::Sep { collection, source: None, .. } => {
                    push_named_param_in(
                        reader,
                        collection.to_string(),
                        term_context,
                        selected,
                        out,
                    );
                },
                OptionalOperationObservation::Sep { source: Some(source), .. } => {
                    if let MapZipObservation::Map { source: zip, .. } =
                        reader.map_zip_operation(source)
                    {
                        if let MapZipObservation::Zip { left, .. } = reader.map_zip_operation(zip) {
                            push_named_param_in(
                                reader,
                                left.to_string(),
                                term_context,
                                selected,
                                out,
                            );
                        }
                    }
                },
                OptionalOperationObservation::Other(_) => {},
            },
        }
    }
}

pub fn argument_ordinal_in<'s, R: BinderRuleReader<'s>>(
    reader: &'s R,
    term_context: R::Parameters,
    slot: &ReaderSlot<'s, R>,
) -> Option<usize> {
    let FieldSlotSource::Param(param) = slot.source else {
        return None;
    };
    TermParamLeaves::new(reader, term_context, false)
        .enumerate()
        .find(|(_, leaf)| reader.param_key(leaf.kind.param()) == reader.param_key(param))
        .filter(|(_, leaf)| leaf.is_optional == slot.optional)
        .map(|(ordinal, _)| ordinal)
}
