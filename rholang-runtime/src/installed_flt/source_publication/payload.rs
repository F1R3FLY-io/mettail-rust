use super::*;
use mettail_grammar_core::{
    BehavioralPred, FltTemplateBounds, GuestBodyData, GuestBodyHole, GuestBodyPiece,
    GuestBodySourceRange, PredArg, QuantifiedDomain, Quantifier, RuntimeSourceSelector,
};

enum Work<'a> {
    Guest(&'a GuestBodyData, RuntimeSourceSelector<'a>, FltTemplateBounds),
    Predicate(&'a BehavioralPred),
    Argument(&'a PredArg),
    Domain(&'a QuantifiedDomain),
    Hole(&'a GuestBodyHole),
    Piece(&'a GuestBodyPiece),
    Selector(RuntimeSourceSelector<'a>),
    Text(&'a str),
    Integer(i128),
    Boolean(bool),
    OptionalText(Option<&'a str>),
    OptionalDomain(Option<&'a QuantifiedDomain>),
    Arguments(&'a [PredArg]),
    Holes(&'a [GuestBodyHole]),
    Pieces(&'a [GuestBodyPiece]),
    Range(GuestBodySourceRange),
    Bounds(FltTemplateBounds),
    Finish(StoredPayloadTag, usize, usize),
}

fn finish<C: FnMut() -> bool>(
    tasks: &mut OccurrenceBuffer<Work<'_>>,
    tag: StoredPayloadTag,
    width: usize,
    base: usize,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), InstalledFltError> {
    if tag.fixed_width().is_some_and(|expected| expected != width) {
        return Err(invalid("source payload record width"));
    }
    push_occurrence(tasks, Work::Finish(tag, width, base), 64, budget)
}

fn run<'a, C: FnMut() -> bool>(
    context: &ReflectedPositionalContext<'_>,
    first: Work<'a>,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(Par, bool), InstalledFltError> {
    use StoredPayloadTag as T;
    let mut tasks = OccurrenceBuffer::new();
    let mut values = OccurrenceBuffer::new();
    push_occurrence(&mut tasks, first, 64, budget)?;
    while let Some(task) = tasks.pop() {
        budget.charge(1, 0)?;
        let base = values.len();
        match task {
            Work::Finish(tag, width, base) => {
                if values.len().checked_sub(base) != Some(width) {
                    return Err(invalid("source payload child suffix"));
                }
                let mut children = reserve_occurrences(width, REFLECTED_VALUE_SLOT_BYTES, budget)?;
                children.extend(values.drain(base..));
                let label = ReflectedStoredField::Payload(tag).encode(budget)?;
                let value = context.assemble(&label, children, budget)?;
                push_occurrence(&mut values, value, REFLECTED_VALUE_SLOT_BYTES, budget)?;
            },
            Work::Text(text) => {
                let label = encode_dynamic_native_label(DynamicNativeRef::Text(text), budget)?;
                let value = context.assemble(&label, Vec::new(), budget)?;
                push_occurrence(&mut values, value, REFLECTED_VALUE_SLOT_BYTES, budget)?;
            },
            Work::Integer(integer) => {
                let label =
                    encode_dynamic_native_label(DynamicNativeRef::Integer(integer), budget)?;
                let value = context.assemble(&label, Vec::new(), budget)?;
                push_occurrence(&mut values, value, REFLECTED_VALUE_SLOT_BYTES, budget)?;
            },
            Work::Boolean(boolean) => {
                let label =
                    encode_dynamic_native_label(DynamicNativeRef::Boolean(boolean), budget)?;
                let value = context.assemble(&label, Vec::new(), budget)?;
                push_occurrence(&mut values, value, REFLECTED_VALUE_SLOT_BYTES, budget)?;
            },
            Work::Guest(capture, selector, bounds) => {
                finish(&mut tasks, T::Guest, 10, base, budget)?;
                for child in [
                    Work::Integer(capture.position as i128),
                    Work::Bounds(bounds),
                    Work::Text(&capture.close_src),
                    Work::Pieces(&capture.pieces),
                    Work::Holes(&capture.holes),
                    Work::Text(&capture.body_src),
                    Work::Text(&capture.open_src),
                    Work::Text(&capture.category),
                    Work::Text(&capture.selector_name),
                    Work::Selector(selector),
                ] {
                    push_occurrence(&mut tasks, child, 64, budget)?;
                }
            },
            Work::Selector(selector) => match selector {
                RuntimeSourceSelector::Free(variable) => {
                    finish(&mut tasks, T::SelectorFree, 2, base, budget)?;
                    budget.charge(20, 20)?;
                    let identity = variable
                        .unique_id
                        .to_string()
                        .parse::<u64>()
                        .map_err(|_| invalid("source selector identity"))?;
                    push_occurrence(
                        &mut tasks,
                        Work::OptionalText(variable.pretty_name.as_deref()),
                        64,
                        budget,
                    )?;
                    push_occurrence(&mut tasks, Work::Integer(i128::from(identity)), 64, budget)?;
                },
                RuntimeSourceSelector::Bound(variable) => {
                    finish(&mut tasks, T::SelectorBound, 3, base, budget)?;
                    let label = variable.pretty_name.as_deref();
                    let optional = if let Some(label) = label {
                        let label =
                            encode_dynamic_native_label(DynamicNativeRef::Text(label), budget)?;
                        let child = context.assemble(&label, Vec::new(), budget)?;
                        let mut children =
                            reserve_occurrences(1, REFLECTED_VALUE_SLOT_BYTES, budget)?;
                        children.push(child);
                        let tag = ReflectedStoredField::Payload(T::Present).encode(budget)?;
                        context.assemble(&tag, children, budget)?
                    } else {
                        let tag = ReflectedStoredField::Payload(T::Absent).encode(budget)?;
                        context.assemble(&tag, Vec::new(), budget)?
                    };
                    let depth_label = encode_dynamic_native_label(
                        DynamicNativeRef::Integer(i128::from(variable.scope.0)),
                        budget,
                    )?;
                    let depth = context.assemble(&depth_label, Vec::new(), budget)?;
                    let slot_label = encode_dynamic_native_label(
                        DynamicNativeRef::Integer(i128::from(variable.binder.0)),
                        budget,
                    )?;
                    let slot = context.assemble(&slot_label, Vec::new(), budget)?;
                    for value in [depth, slot, optional] {
                        push_occurrence(&mut values, value, REFLECTED_VALUE_SLOT_BYTES, budget)?;
                    }
                },
            },
            Work::Hole(hole) => {
                finish(&mut tasks, T::Hole, 4, base, budget)?;
                for child in [
                    Work::Range(hole.first_occurrence),
                    Work::OptionalText(hole.category.as_deref()),
                    Work::Text(&hole.name),
                    Work::Integer(i128::from(hole.id)),
                ] {
                    push_occurrence(&mut tasks, child, 64, budget)?;
                }
            },
            Work::Piece(piece) => match piece {
                GuestBodyPiece::Text { text, range } => {
                    finish(&mut tasks, T::PieceText, 2, base, budget)?;
                    push_occurrence(&mut tasks, Work::Range(*range), 64, budget)?;
                    push_occurrence(&mut tasks, Work::Text(text), 64, budget)?;
                },
                GuestBodyPiece::Hole { id, range } => {
                    finish(&mut tasks, T::PieceHole, 2, base, budget)?;
                    push_occurrence(&mut tasks, Work::Range(*range), 64, budget)?;
                    push_occurrence(&mut tasks, Work::Integer(i128::from(*id)), 64, budget)?;
                },
            },
            Work::Range(range) => {
                finish(&mut tasks, T::Range, 2, base, budget)?;
                push_occurrence(&mut tasks, Work::Integer(range.end as i128), 64, budget)?;
                push_occurrence(&mut tasks, Work::Integer(range.start as i128), 64, budget)?;
            },
            Work::Bounds(bounds) => {
                finish(&mut tasks, T::Bounds, 5, base, budget)?;
                for value in [
                    bounds.hole_occurrences,
                    bounds.hole_declarations,
                    bounds.piece_count,
                    bounds.body_bytes,
                    bounds.source_bytes,
                ] {
                    push_occurrence(&mut tasks, Work::Integer(value as i128), 64, budget)?;
                }
            },
            Work::OptionalText(text) => {
                finish(
                    &mut tasks,
                    if text.is_some() {
                        T::Present
                    } else {
                        T::Absent
                    },
                    usize::from(text.is_some()),
                    base,
                    budget,
                )?;
                if let Some(text) = text {
                    push_occurrence(&mut tasks, Work::Text(text), 64, budget)?;
                }
            },
            Work::OptionalDomain(domain) => {
                finish(
                    &mut tasks,
                    if domain.is_some() {
                        T::Present
                    } else {
                        T::Absent
                    },
                    usize::from(domain.is_some()),
                    base,
                    budget,
                )?;
                if let Some(domain) = domain {
                    push_occurrence(&mut tasks, Work::Domain(domain), 64, budget)?;
                }
            },
            Work::Arguments(arguments) => {
                finish(&mut tasks, T::Rows, arguments.len(), base, budget)?;
                for argument in arguments.iter().rev() {
                    push_occurrence(&mut tasks, Work::Argument(argument), 64, budget)?;
                }
            },
            Work::Holes(holes) => {
                finish(&mut tasks, T::Rows, holes.len(), base, budget)?;
                for hole in holes.iter().rev() {
                    push_occurrence(&mut tasks, Work::Hole(hole), 64, budget)?;
                }
            },
            Work::Pieces(pieces) => {
                finish(&mut tasks, T::Rows, pieces.len(), base, budget)?;
                for piece in pieces.iter().rev() {
                    push_occurrence(&mut tasks, Work::Piece(piece), 64, budget)?;
                }
            },
            Work::Argument(argument) => {
                let (tag, value) = match argument {
                    PredArg::Var(name) => (T::ArgVar, Work::Text(name)),
                    PredArg::IntLit(value) => (T::ArgInt, Work::Integer(i128::from(*value))),
                    PredArg::StringLit(value) => (T::ArgString, Work::Text(value)),
                };
                finish(&mut tasks, tag, 1, base, budget)?;
                push_occurrence(&mut tasks, value, 64, budget)?;
            },
            Work::Domain(domain) => {
                let (tag, value) = match domain {
                    QuantifiedDomain::Named(name) => (T::DomainNamed, Work::Text(name)),
                    QuantifiedDomain::Bounded(bound) => {
                        (T::DomainBounded, Work::Integer(*bound as i128))
                    },
                    QuantifiedDomain::Enumerated(values) => {
                        (T::DomainEnumerated, Work::Arguments(values))
                    },
                };
                finish(&mut tasks, tag, 1, base, budget)?;
                push_occurrence(&mut tasks, value, 64, budget)?;
            },
            Work::Predicate(predicate) => match predicate {
                BehavioralPred::Top => finish(&mut tasks, T::Top, 0, base, budget)?,
                BehavioralPred::RelationQuery { relation_name, args, negated } => {
                    finish(&mut tasks, T::RelationQuery, 3, base, budget)?;
                    push_occurrence(&mut tasks, Work::Boolean(*negated), 64, budget)?;
                    push_occurrence(&mut tasks, Work::Arguments(args), 64, budget)?;
                    push_occurrence(&mut tasks, Work::Text(relation_name), 64, budget)?;
                },
                BehavioralPred::Quantified { quantifier, var, domain, body } => {
                    finish(&mut tasks, T::Quantified, 4, base, budget)?;
                    push_occurrence(&mut tasks, Work::Predicate(body), 64, budget)?;
                    push_occurrence(&mut tasks, Work::OptionalDomain(domain.as_ref()), 64, budget)?;
                    push_occurrence(&mut tasks, Work::Text(var), 64, budget)?;
                    let tag = match quantifier {
                        Quantifier::ForAll => T::ForAll,
                        Quantifier::Exists => T::Exists,
                    };
                    finish(&mut tasks, tag, 0, base, budget)?;
                },
                BehavioralPred::AcMatch { bag, elements, rest } => {
                    finish(&mut tasks, T::AcMatch, 3, base, budget)?;
                    push_occurrence(&mut tasks, Work::OptionalText(rest.as_deref()), 64, budget)?;
                    push_occurrence(&mut tasks, Work::Arguments(elements), 64, budget)?;
                    push_occurrence(&mut tasks, Work::Argument(bag), 64, budget)?;
                },
                BehavioralPred::Not(inner) => {
                    finish(&mut tasks, T::Not, 1, base, budget)?;
                    push_occurrence(&mut tasks, Work::Predicate(inner), 64, budget)?;
                },
                BehavioralPred::And(left, right)
                | BehavioralPred::Or(left, right)
                | BehavioralPred::Implies(left, right) => {
                    let tag = match predicate {
                        BehavioralPred::And(..) => T::And,
                        BehavioralPred::Or(..) => T::Or,
                        _ => T::Implies,
                    };
                    finish(&mut tasks, tag, 2, base, budget)?;
                    push_occurrence(&mut tasks, Work::Predicate(right), 64, budget)?;
                    push_occurrence(&mut tasks, Work::Predicate(left), 64, budget)?;
                },
            },
        }
    }
    if values.len() != 1 {
        return Err(invalid("source payload complete root"));
    }
    values
        .pop()
        .ok_or_else(|| invalid("source payload missing root"))
}

pub(super) fn guest<C: FnMut() -> bool>(
    context: &ReflectedPositionalContext<'_>,
    capture: &GuestBodyData,
    selector: RuntimeSourceSelector<'_>,
    bounds: FltTemplateBounds,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(Par, bool), InstalledFltError> {
    run(context, Work::Guest(capture, selector, bounds), budget)
}

pub(super) fn predicate<C: FnMut() -> bool>(
    context: &ReflectedPositionalContext<'_>,
    predicate: &BehavioralPred,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(Par, bool), InstalledFltError> {
    run(context, Work::Predicate(predicate), budget)
}

pub(super) fn free<C: FnMut() -> bool>(
    context: &ReflectedPositionalContext<'_>,
    variable: &mettail_runtime::FreeVar<String>,
    sort: TheorySortId,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(Par, bool), InstalledFltError> {
    budget.charge(20, 20)?;
    let identity = variable
        .unique_id
        .to_string()
        .parse::<u64>()
        .map_err(|_| invalid("source Free identity"))?;
    let identity = run(context, Work::Integer(i128::from(identity)), budget)?;
    let pretty = run(context, Work::OptionalText(variable.pretty_name.as_deref()), budget)?;
    let mut children = reserve_occurrences(2, REFLECTED_VALUE_SLOT_BYTES, budget)?;
    children.push(identity);
    children.push(pretty);
    let label = ReflectedStoredField::Free { sort }.encode(budget)?;
    context
        .assemble(&label, children, budget)
        .map_err(Into::into)
}
