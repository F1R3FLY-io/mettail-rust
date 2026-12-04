use super::*;
use crate::native_comparison::{self, ComparisonCostFailure, ComparisonOperation};
use crate::{RuntimeSourceViewAdmissionError, RuntimeSourceViewSite};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RuntimeSourceComparisonSite {
    View(RuntimeSourceViewSite),
    InspectPair,
    InspectLeaf,
    InspectVectorPair,
    NativeLeaf(usize),
    ReservePairs(usize),
    PushPair,
    PopPair,
    CompareEventTag,
    CompareStreamLength,
}

#[derive(Debug, PartialEq, Eq)]
pub enum RuntimeSourceComparisonError<E> {
    UnsupportedProfile,
    View(RuntimeSourceViewError),
    Admission(E),
    Allocation,
    SizeOverflow,
}

impl<E> From<RuntimeSourceViewAdmissionError<E>> for RuntimeSourceComparisonError<E> {
    fn from(error: RuntimeSourceViewAdmissionError<E>) -> Self {
        match error {
            RuntimeSourceViewAdmissionError::View(error) => Self::View(error),
            RuntimeSourceViewAdmissionError::Admission(error) => Self::Admission(error),
            RuntimeSourceViewAdmissionError::Allocation => Self::Allocation,
        }
    }
}

pub(crate) fn admit<E>(
    reserve: &mut (impl FnMut(RuntimeSourceComparisonSite) -> Result<(), E> + ?Sized),
    site: RuntimeSourceComparisonSite,
) -> Result<(), RuntimeSourceComparisonError<E>> {
    reserve(site).map_err(RuntimeSourceComparisonError::Admission)
}

pub(crate) fn add<E>(left: usize, right: usize) -> Result<usize, RuntimeSourceComparisonError<E>> {
    left.checked_add(right)
        .ok_or(RuntimeSourceComparisonError::SizeOverflow)
}

pub(crate) fn bytes_work<E>(
    left: usize,
    right: usize,
) -> Result<usize, RuntimeSourceComparisonError<E>> {
    native_comparison::string_execution_work(left, right, ComparisonOperation::Eq)
        .ok_or(RuntimeSourceComparisonError::SizeOverflow)
}

pub(crate) fn leaf<const ACCOUNTED: bool, T: PartialEq + ?Sized, E>(
    left: &T,
    right: &T,
    reserve: &mut impl FnMut(RuntimeSourceComparisonSite) -> Result<(), E>,
    inspect: impl FnOnce(
        &mut dyn FnMut(RuntimeSourceComparisonSite) -> Result<(), E>,
    ) -> Result<usize, RuntimeSourceComparisonError<E>>,
) -> Result<bool, RuntimeSourceComparisonError<E>> {
    if ACCOUNTED {
        admit(reserve, RuntimeSourceComparisonSite::InspectLeaf)?;
        let work = inspect(reserve)?;
        admit(reserve, RuntimeSourceComparisonSite::NativeLeaf(work))?;
    }
    Ok(left == right)
}

fn event_eq<E>(
    left: RuntimeSourceViewEvent<'_>,
    right: RuntimeSourceViewEvent<'_>,
    reserve: &mut impl FnMut(RuntimeSourceComparisonSite) -> Result<(), E>,
) -> Result<bool, RuntimeSourceComparisonError<E>> {
    use ExactViewEvent as V;
    admit(reserve, RuntimeSourceComparisonSite::CompareEventTag)?;
    let left = exact_event(Ok(left));
    let right = exact_event(Ok(right));
    if let (V::Predicate(left), V::Predicate(right)) = (&left, &right) {
        return left.try_eq_with(right, reserve);
    }
    leaf::<true, _, _>(&left, &right, reserve, |reserve| {
        Ok(match (&left, &right) {
            (V::GuestBody(left, ls, _), V::GuestBody(right, rs, _)) => add(
                2,
                native_comparison::flt_execution_work(
                    *left,
                    *right,
                    ComparisonOperation::Eq,
                    0,
                    native_comparison::variable_execution_work(
                        &ls.as_var(),
                        &rs.as_var(),
                        ComparisonOperation::Eq,
                    ),
                    &mut |_, _| reserve(RuntimeSourceComparisonSite::InspectVectorPair),
                )
                .map_err(|error| match error {
                    ComparisonCostFailure::Reservation(error) => {
                        RuntimeSourceComparisonError::Admission(error)
                    },
                    ComparisonCostFailure::SizeOverflow => {
                        RuntimeSourceComparisonError::SizeOverflow
                    },
                })?,
            )?,
            (V::Text(left), V::Text(right)) => add(2, bytes_work(left.len(), right.len())?)?,
            (V::Bytes(left), V::Bytes(right)) | (V::BigInt(left), V::BigInt(right)) => {
                add(2, bytes_work(left.len(), right.len())?)?
            },
            (V::BigRat(ln, ld), V::BigRat(rn, rd)) => {
                add(2, add(bytes_work(ln.len(), rn.len())?, bytes_work(ld.len(), rd.len())?)?)?
            },
            (V::FixedPoint(left, _), V::FixedPoint(right, _)) => {
                add(4, bytes_work(left.len(), right.len())?)?
            },
            (V::Scope(left, _), V::Scope(right, _)) => add(
                4,
                native_comparison::binder_vector_equality_work(left.len(), right.len(), false)
                    .ok_or(RuntimeSourceComparisonError::SizeOverflow)?,
            )?,
            (V::FreeVariable(_, _), V::FreeVariable(_, _)) => 18,
            (V::BoundVariable(_, _), V::BoundVariable(_, _)) => 23,
            (V::Term(..), V::Term(..)) => 14,
            (V::Collection(..), V::Collection(..)) | (V::TemplateHole(..), V::TemplateHole(..)) => {
                6
            },
            (V::Sequence(_), V::Sequence(_))
            | (V::Optional(_), V::Optional(_))
            | (V::Integer(_), V::Integer(_))
            | (V::Boolean(_), V::Boolean(_)) => 4,
            _ => 2,
        })
    })
}

impl RuntimeSourceView<'_> {
    pub fn try_eq_with<E>(
        &mut self,
        other: &mut RuntimeSourceView<'_>,
        reserve: &mut impl FnMut(RuntimeSourceComparisonSite) -> Result<(), E>,
    ) -> Result<bool, RuntimeSourceComparisonError<E>> {
        self.try_eq_with_profile(other, reserve, cfg!(mettail_checked_native_comparison_profile))
    }

    pub(crate) fn try_eq_with_profile<E>(
        &mut self,
        other: &mut RuntimeSourceView<'_>,
        reserve: &mut impl FnMut(RuntimeSourceComparisonSite) -> Result<(), E>,
        supported: bool,
    ) -> Result<bool, RuntimeSourceComparisonError<E>> {
        if !supported {
            return Err(RuntimeSourceComparisonError::UnsupportedProfile);
        }
        loop {
            let left =
                self.try_next(&mut |site| reserve(RuntimeSourceComparisonSite::View(site)))?;
            let right =
                other.try_next(&mut |site| reserve(RuntimeSourceComparisonSite::View(site)))?;
            admit(reserve, RuntimeSourceComparisonSite::CompareStreamLength)?;
            match (left, right) {
                (None, None) => return Ok(true),
                (Some(left), Some(right)) => {
                    if !event_eq(left, right, reserve)? {
                        return Ok(false);
                    }
                },
                _ => return Ok(false),
            }
        }
    }
}
