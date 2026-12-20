//! LALR(1) tables for an installed theory.
//!
//! This crate holds the table type a shift-reduce driver runs on. The
//! tables are a cache rebuilt from the stored theory; they are never
//! stored. Every map is ordered, so two builds of one grammar give the
//! same bytes.

mod table;

pub mod monoid;

pub use table::{
    Action, Lookahead, Rule, RuleId, RuleKind, StateId, Symbol, Table, TableError, TABLE_MAGIC,
};
