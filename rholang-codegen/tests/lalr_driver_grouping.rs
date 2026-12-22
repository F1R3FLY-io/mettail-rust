//! A production marked `grouping` leaves no node in what the driver reads:
//! `(t)` and `t` are the same term.
//!
//!     cargo test -p rholang-codegen --test lalr_driver_grouping

use std::collections::{BTreeMap, BTreeSet};

use mettail_grammar_core::{GrammarCoreV1, RuntimeTemplateHole, RuntimeTemplatePiece};
use mettail_lalr::Table;
use mettail_lalr_driver::{parse_template, DriverError};
use mettail_rholang_codegen::{
    dynamic_syntax_to_ground_term_with_slots, BinderTable, GroundTerm, ReflectedCodecBudget,
};

fn theory(group: &str) -> String {
    format!(
        "Theory T() {{ Types {{ E; }} Exports {{ E; }} Terms {{\n    N . |- \"n\" : E;\n    Add . x:E, y:E |- x \"+\" y : E left prefix(10);\n    Group . e:E |- \"(\" e \")\" : E{group};\n }} }}"
    )
}

fn built(source: &str) -> (GrammarCoreV1, Table) {
    let core = mettail_elab::elaborate_theory_language(source)
        .unwrap_or_else(|diagnostic| panic!("elaborates: {}", diagnostic.msg))
        .grammar_core;
    let table = mettail_lalr::build(&core).expect("a table").table;
    (core, table)
}

fn show(term: &GroundTerm) -> String {
    if term.children.is_empty() {
        return term.constructor.clone();
    }
    let children: Vec<String> = term.children.iter().map(show).collect();
    format!("{}({})", term.constructor, children.join(", "))
}

/// The ground term of `text`, where `$` is a hole of sort `E`.
fn read(core: &GrammarCoreV1, table: &Table, text: &str) -> String {
    let sort = core.categories[0].id;
    let mut pieces = Vec::new();
    let mut holes = Vec::new();
    for (index, part) in text.split('$').enumerate() {
        if index > 0 {
            let id = index as u32 - 1;
            pieces.push(RuntimeTemplatePiece::Hole(id));
            holes.push(RuntimeTemplateHole { id, category: Some(sort) });
        }
        if !part.is_empty() {
            pieces.push(RuntimeTemplatePiece::Text(part.to_string()));
        }
    }
    let parsed = match parse_template(table, core, sort, &pieces, &holes) {
        Ok(parsed) => parsed,
        Err(DriverError::Syntax { at, .. }) => return format!("refused at {}", at.start),
        Err(error) => return format!("{error:?}"),
    };
    let names: BTreeMap<u32, String> = holes
        .iter()
        .map(|hole| (hole.id, format!("h{}", hole.id)))
        .collect();
    let binders = BinderTable::new(core, &[]).expect("no binders");
    let mut work = 0;
    let mut cancelled = || false;
    let mut budget = ReflectedCodecBudget::new(&mut work, 1_000_000, 1_000_000, &mut cancelled);
    match dynamic_syntax_to_ground_term_with_slots(
        &parsed.term,
        core,
        &names,
        &binders,
        &BTreeSet::new(),
        &mut budget,
    ) {
        Ok(term) => show(&term),
        Err(error) => format!("no ground term: {error:?}"),
    }
}

const TERMS: [&str; 11] = [
    "n",
    "(n)",
    "((n))",
    "n + n + n",
    "n + (n + n)",
    "(n + n) + n",
    "((n) + (n))",
    "$",
    "($)",
    "($ + n)",
    "()",
];

/// With the mark, a group is what is inside it. It still decides how the
/// term is read: `n + (n + n)` is not `n + n + n`.
#[test]
fn a_marked_grouping_production_leaves_no_node() {
    let (core, table) = built(&theory(" grouping"));
    let seen: Vec<String> = TERMS
        .iter()
        .map(|text| format!("{text} => {}", read(&core, &table, text)))
        .collect();
    assert_eq!(
        seen,
        [
            "n => N",
            "(n) => N",
            "((n)) => N",
            "n + n + n => Add(Add(N, N), N)",
            "n + (n + n) => Add(N, Add(N, N))",
            "(n + n) + n => Add(Add(N, N), N)",
            "((n) + (n)) => Add(N, N)",
            "$ => ^free(h0)",
            "($) => ^free(h0)",
            "($ + n) => Add(^free(h0), N)",
            "() => refused at 1",
        ]
    );
    for (grouped, plain) in
        [("(n)", "n"), ("((n))", "n"), ("(n + n) + n", "n + n + n"), ("($)", "$")]
    {
        assert_eq!(read(&core, &table, grouped), read(&core, &table, plain), "{grouped}");
    }
}

/// Without the mark the same production is an ordinary one, on the same
/// table, and leaves its node.
#[test]
fn the_same_production_unmarked_leaves_its_node() {
    let (core, table) = built(&theory(""));
    let (_, marked) = built(&theory(" grouping"));
    assert_eq!(table.to_bytes(), marked.to_bytes(), "the table does not read the mark");
    let seen: Vec<String> = TERMS
        .iter()
        .map(|text| format!("{text} => {}", read(&core, &table, text)))
        .collect();
    assert_eq!(
        seen,
        [
            "n => N",
            "(n) => Group(N)",
            "((n)) => Group(Group(N))",
            "n + n + n => Add(Add(N, N), N)",
            "n + (n + n) => Add(N, Group(Add(N, N)))",
            "(n + n) + n => Add(Group(Add(N, N)), N)",
            "((n) + (n)) => Group(Add(Group(N), Group(N)))",
            "$ => ^free(h0)",
            "($) => Group(^free(h0))",
            "($ + n) => Group(Add(^free(h0), N))",
            "() => refused at 1",
        ]
    );
}
