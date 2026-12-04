use crate::{FltHoleRef, FltPieceRef, FltStructuralInput};
use moniker::Var;

#[derive(Clone, Copy)]
pub enum ComparisonOperation {
    Eq,
    Ne,
    Cmp,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ComparisonCostFailure<E> {
    Reservation(E),
    SizeOverflow,
}

pub fn string_execution_work(
    left: usize,
    right: usize,
    operation: ComparisonOperation,
) -> Option<usize> {
    let (fixed, extent) = match operation {
        ComparisonOperation::Eq => (6usize, if left == right { left } else { 0 }),
        ComparisonOperation::Ne => (7usize, if left == right { left } else { 0 }),
        ComparisonOperation::Cmp => (9usize, left.min(right)),
    };
    extent.checked_mul(2)?.checked_add(fixed)
}

pub fn variable_execution_work<N>(
    left: &Var<N>,
    right: &Var<N>,
    operation: ComparisonOperation,
) -> usize {
    let (equality, ordering) = match (left, right) {
        (Var::Free(_), Var::Free(_)) => (14, 68),
        (Var::Bound(_), Var::Bound(_)) => (19, 14),
        _ => (7, 5),
    };
    match operation {
        ComparisonOperation::Eq => equality,
        ComparisonOperation::Ne => equality + 1,
        ComparisonOperation::Cmp => ordering,
    }
}

pub fn binder_vector_equality_work(left: usize, right: usize, negated: bool) -> Option<usize> {
    let fixed = if negated { 8 } else { 7 };
    let extent = if left == right { left } else { 0 };
    extent.checked_mul(11)?.checked_add(fixed)
}

fn add<E>(left: usize, right: usize) -> Result<usize, ComparisonCostFailure<E>> {
    left.checked_add(right)
        .ok_or(ComparisonCostFailure::SizeOverflow)
}

fn string_work<E>(
    left: &str,
    right: &str,
    operation: ComparisonOperation,
) -> Result<usize, ComparisonCostFailure<E>> {
    string_execution_work(left.len(), right.len(), operation)
        .ok_or(ComparisonCostFailure::SizeOverflow)
}

fn hole_work<E>(
    left: FltHoleRef<'_>,
    right: FltHoleRef<'_>,
    operation: ComparisonOperation,
) -> Result<usize, ComparisonCostFailure<E>> {
    let category = match (left.category, right.category) {
        (Some(left), Some(right)) => add(6, string_work(left, right, operation)?)?,
        _ => 5,
    };
    add(add(16, string_work(left.name, right.name, operation)?)?, category)
}

fn piece_work<E>(
    left: FltPieceRef<'_>,
    right: FltPieceRef<'_>,
    operation: ComparisonOperation,
) -> Result<usize, ComparisonCostFailure<E>> {
    match (left, right) {
        (FltPieceRef::Text { text: left, .. }, FltPieceRef::Text { text: right, .. }) => {
            add(14, string_work(left, right, operation)?)
        },
        (FltPieceRef::Hole { .. }, FltPieceRef::Hole { .. }) => Ok(18),
        _ => Ok(5),
    }
}

fn inspect_vector<T, E>(
    left: impl ExactSizeIterator<Item = T>,
    right: impl ExactSizeIterator<Item = T>,
    operation: ComparisonOperation,
    mut total: usize,
    item_work: fn(T, T, ComparisonOperation) -> Result<usize, ComparisonCostFailure<E>>,
    reserve: &mut impl FnMut(usize, usize) -> Result<(), E>,
) -> Result<usize, ComparisonCostFailure<E>> {
    let step = match operation {
        ComparisonOperation::Cmp => 4,
        _ if left.len() != right.len() => return Ok(total),
        _ => 3,
    };
    let mut pairs = left.zip(right);
    loop {
        reserve(1, 0).map_err(ComparisonCostFailure::Reservation)?;
        let Some((left, right)) = pairs.next() else {
            break;
        };
        total = add(total, add(step, item_work(left, right, operation)?)?)?;
    }
    Ok(total)
}

pub fn flt_execution_work<E>(
    left: &impl FltStructuralInput,
    right: &impl FltStructuralInput,
    operation: ComparisonOperation,
    forwarding: usize,
    selector_work: usize,
    reserve: &mut impl FnMut(usize, usize) -> Result<(), E>,
) -> Result<usize, ComparisonCostFailure<E>> {
    let (base, payload_operation) = match operation {
        ComparisonOperation::Eq => (43, ComparisonOperation::Eq),
        ComparisonOperation::Ne => (44, ComparisonOperation::Eq),
        ComparisonOperation::Cmp => (51, ComparisonOperation::Cmp),
    };
    let mut total = add(base, forwarding)?;
    total = add(total, selector_work)?;
    total = add(
        total,
        string_work(left.selector_name(), right.selector_name(), payload_operation)?,
    )?;
    total = add(total, string_work(left.category(), right.category(), payload_operation)?)?;
    total = add(total, string_work(left.open_src(), right.open_src(), payload_operation)?)?;
    total = add(total, string_work(left.body_src(), right.body_src(), payload_operation)?)?;
    total = add(total, string_work(left.close_src(), right.close_src(), payload_operation)?)?;
    total =
        inspect_vector(left.holes(), right.holes(), payload_operation, total, hole_work, reserve)?;
    inspect_vector(left.pieces(), right.pieces(), payload_operation, total, piece_work, reserve)
}
