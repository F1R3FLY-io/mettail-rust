//! LALR(1) tables for an installed theory.
//!
//! This crate holds the table type a shift-reduce driver runs on. The
//! tables are a cache rebuilt from the stored theory; they are never
//! stored. Every map is ordered, so two builds of one grammar give the
//! same bytes.

mod build;
mod table;

pub mod monoid;

pub use build::{
    build, build_with, Built, Claim, Conflict, Counts, Options, Refusal, HELPER_FIRST, HELPER_NEXT,
    HELPER_PAIR, HELPER_TRAILING, HELPER_WHOLE, MAX_KERNEL_ITEMS, MAX_SET_UNIONS, MAX_STATES,
};
pub use table::{
    Action, Lookahead, Rule, RuleId, RuleKind, StateId, Symbol, Table, TableError, TABLE_MAGIC,
};
