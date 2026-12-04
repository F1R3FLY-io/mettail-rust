use super::{PredArg, QuantifiedDomain};
use crate::dynamic::comparison::{add, admit, bytes_work};
use crate::{RuntimeSourceComparisonError as Error, RuntimeSourceComparisonSite as Site};

pub(super) fn argument<E>(left: &PredArg, right: &PredArg) -> Result<usize, Error<E>> {
    match (left, right) {
        (PredArg::Var(left), PredArg::Var(right))
        | (PredArg::StringLit(left), PredArg::StringLit(right)) => {
            add(2, bytes_work(left.len(), right.len())?)
        },
        (PredArg::IntLit(_), PredArg::IntLit(_)) => Ok(4),
        _ => Ok(2),
    }
}

pub(super) fn arguments<E>(
    left: &[PredArg],
    right: &[PredArg],
    reserve: &mut dyn FnMut(Site) -> Result<(), E>,
) -> Result<usize, Error<E>> {
    let mut total = 7;
    if left.len() != right.len() {
        return Ok(total);
    }
    let mut pairs = left.iter().zip(right.iter());
    loop {
        admit(reserve, Site::InspectVectorPair)?;
        let Some((left, right)) = pairs.next() else {
            return Ok(total);
        };
        total = add(total, add(3, argument(left, right)?)?)?;
    }
}

pub(super) fn optional_text<E>(
    left: &Option<String>,
    right: &Option<String>,
) -> Result<usize, Error<E>> {
    match (left, right) {
        (Some(left), Some(right)) => add(6, bytes_work(left.len(), right.len())?),
        _ => Ok(5),
    }
}

pub(super) fn domain<E>(
    left: &Option<QuantifiedDomain>,
    right: &Option<QuantifiedDomain>,
    reserve: &mut dyn FnMut(Site) -> Result<(), E>,
) -> Result<usize, Error<E>> {
    let (Some(left), Some(right)) = (left, right) else {
        return Ok(5);
    };
    add(
        6,
        match (left, right) {
            (QuantifiedDomain::Named(left), QuantifiedDomain::Named(right)) => {
                add(2, bytes_work(left.len(), right.len())?)?
            },
            (QuantifiedDomain::Bounded(_), QuantifiedDomain::Bounded(_)) => 4,
            (QuantifiedDomain::Enumerated(left), QuantifiedDomain::Enumerated(right)) => {
                add(2, arguments(left, right, reserve)?)?
            },
            _ => 2,
        },
    )
}
