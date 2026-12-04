//! Paid flat metadata inspection for the original native FLT comparisons.
//!
//! AdmittedFltComparison.v composes the same paid-fold contract as native
//! hashing. These helpers inspect tags and actual lengths only. They do not
//! validate templates, compare payloads, hash identities, or copy source text.

use super::{
    ordvar_execution_work, sealed, BindingFailure, CheckedNativeEqualityLeaf,
    CheckedNativeOrderingLeaf, ComparisonOperation,
};
use crate::FltNode;
use std::sync::Arc;

fn node_work<E>(
    left: &FltNode,
    right: &FltNode,
    operation: ComparisonOperation,
    forwarding: usize,
    reserve: &mut impl FnMut(usize, usize) -> Result<(), E>,
) -> Result<usize, BindingFailure<E>> {
    let payload_operation = match operation {
        ComparisonOperation::Ne => ComparisonOperation::Eq,
        operation => operation,
    };
    mettail_grammar_core::native_comparison::flt_execution_work(
        left,
        right,
        operation,
        forwarding,
        ordvar_execution_work(&left.selector, &right.selector, payload_operation),
        reserve,
    )
    .map_err(|error| match error {
        mettail_grammar_core::native_comparison::ComparisonCostFailure::Reservation(error) => {
            BindingFailure::Reservation(error)
        },
        mettail_grammar_core::native_comparison::ComparisonCostFailure::SizeOverflow => {
            BindingFailure::SizeOverflow
        },
    })
}

impl sealed::Leaf for FltNode {
    fn execution_work<E>(
        &self,
        other: &Self,
        operation: ComparisonOperation,
        reserve: &mut impl FnMut(usize, usize) -> Result<(), E>,
    ) -> Result<usize, BindingFailure<E>> {
        node_work(self, other, operation, 0, reserve)
    }
}
impl CheckedNativeEqualityLeaf for FltNode {}
impl CheckedNativeOrderingLeaf for FltNode {}

impl sealed::Leaf for Arc<FltNode> {
    fn execution_work<E>(
        &self,
        other: &Self,
        operation: ComparisonOperation,
        reserve: &mut impl FnMut(usize, usize) -> Result<(), E>,
    ) -> Result<usize, BindingFailure<E>> {
        match operation {
            ComparisonOperation::Eq | ComparisonOperation::Ne if Arc::ptr_eq(self, other) => Ok(3),
            ComparisonOperation::Eq | ComparisonOperation::Ne => {
                node_work(self, other, operation, 4, reserve)
            },
            ComparisonOperation::Cmp => node_work(self, other, operation, 2, reserve),
        }
    }
}
impl CheckedNativeEqualityLeaf for Arc<FltNode> {}
impl CheckedNativeOrderingLeaf for Arc<FltNode> {}
