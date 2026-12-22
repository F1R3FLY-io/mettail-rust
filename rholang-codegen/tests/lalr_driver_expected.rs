//! What the driver says it expected at a syntax refusal, and the sorts it
//! offers for a hole with no written sort: only what is taken once the
//! reductions it sets off are made.
//!
//!     cargo test -p rholang-codegen --test lalr_driver_expected

use mettail_grammar_core::{
    CategoryId, DynamicValue, GrammarCoreV1, RuntimeTemplateHole, RuntimeTemplatePiece,
    TokenPattern,
};
use mettail_lalr::{Lookahead, Table};
use mettail_lalr_driver::{DriverError, Lexer, Parse, Stopped};

fn built(theory: &str) -> (GrammarCoreV1, Table) {
    let core = mettail_elab::elaborate_theory_language(theory)
        .unwrap_or_else(|diagnostic| panic!("elaborates: {}", diagnostic.msg))
        .grammar_core;
    let table = mettail_lalr::build(&core).expect("a table").table;
    (core, table)
}

fn name(core: &GrammarCoreV1, sort: CategoryId) -> String {
    core.categories
        .iter()
        .find(|category| category.id == sort)
        .map_or_else(|| "?".to_string(), |category| category.name.clone())
}

fn lookahead(core: &GrammarCoreV1, lookahead: Lookahead) -> String {
    match lookahead {
        Lookahead::End => "the end".to_string(),
        Lookahead::Hole(sort) => format!("a hole of {}", name(core, sort)),
        Lookahead::Literal(sort) => format!("a literal of {}", name(core, sort)),
        Lookahead::Token(token) => core
            .tokens
            .iter()
            .find(|known| known.id == token)
            .map_or_else(
                || "?".to_string(),
                |known| match &known.pattern {
                    TokenPattern::Literal(text) => format!("`{text}`"),
                    other => format!("{other:?}"),
                },
            ),
    }
}

/// The template `text`, where `$` is a hole with no written sort, read at
/// the sort `T`: the constructor at the root and the sort each hole was
/// read at, or where it stopped.
fn read(core: &GrammarCoreV1, table: &Table, text: &str) -> String {
    read_at(core, table, "T", text)
}

fn read_at(core: &GrammarCoreV1, table: &Table, root: &str, text: &str) -> String {
    let mut pieces = Vec::new();
    let mut holes = Vec::new();
    for (index, part) in text.split('$').enumerate() {
        if index > 0 {
            let id = index as u32 - 1;
            pieces.push(RuntimeTemplatePiece::Hole(id));
            holes.push(RuntimeTemplateHole { id, category: None });
        }
        if !part.is_empty() {
            pieces.push(RuntimeTemplatePiece::Text(part.to_string()));
        }
    }
    let sort = core
        .categories
        .iter()
        .find(|category| category.name == root)
        .expect("the root sort")
        .id;
    let lexer = match Lexer::new(table, core, &pieces, &holes) {
        Ok(lexer) => lexer,
        Err(error) => return format!("{error:?}"),
    };
    let mut parse = match Parse::new(table, core, &lexer, sort) {
        Ok(parse) => parse,
        Err(error) => return format!("{error:?}"),
    };
    match parse.step_to_choice() {
        Stopped::Done(parsed) => {
            let label = match &parsed.term {
                DynamicValue::Term(term) => core
                    .productions
                    .iter()
                    .find(|production| production.constructor == term.constructor)
                    .map_or_else(|| "?".to_string(), |production| production.label.clone()),
                _ => "?".to_string(),
            };
            format!("read as {label}")
        },
        Stopped::Choice { sorts, .. } => format!(
            "a choice of {}",
            sorts
                .iter()
                .map(|sort| name(core, *sort))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Stopped::Refused(DriverError::Syntax { at, expected }) => format!(
            "refused at {}, expected {}",
            at.start,
            expected
                .iter()
                .map(|expected| lookahead(core, *expected))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Stopped::Refused(other) => format!("{other:?}"),
    }
}

/// An `a` is an `E`, which stands before an `F` in `tag` and at the end in
/// `last`. The state that makes the `a` an `E` lists both; what is said to
/// be expected is only what the place takes.
const TWO_PLACES: &str = r#"Theory X() { Types { T; noadmit E; noadmit F; } Exports { T; } Terms {
    Tag . x:E, y:F |- "tag" x y : T;
    Last . y:F, x:E |- "last" y x : T;
    A . |- "a" : E;
    B . |- "b" : F; } }"#;

#[test]
fn what_was_expected_is_what_the_place_takes() {
    let (core, table) = built(TWO_PLACES);
    let seen: Vec<String> =
        ["tag a a", "tag a", "last b a a", "last b", "tag", "a", "tag a b b", ""]
            .iter()
            .map(|text| format!("`{text}`: {}", read(&core, &table, text)))
            .collect();
    assert_eq!(
        seen,
        [
            "`tag a a`: refused at 6, expected `b`, a hole of F",
            "`tag a`: refused at 5, expected `b`, a hole of F",
            "`last b a a`: refused at 9, expected the end",
            "`last b`: refused at 6, expected `a`, a hole of E",
            "`tag`: refused at 3, expected `a`, a hole of E",
            "`a`: refused at 0, expected `last`, `tag`, a hole of T",
            "`tag a b b`: refused at 8, expected the end",
            "``: refused at 0, expected `last`, `tag`, a hole of T",
        ]
    );
}

/// The same for a hole with no written sort. An `a` is an `E` or a `G`.
/// After `s a` the element sort is listed by the state, from `r`, and is
/// not taken; the hole is offered the two sorts that are. After `r a` the
/// element sort is taken, and so is `K`, which it does not hold: both are
/// offered, and the scalars the element sort holds are not offered beside
/// it. After `p a` only the element sort and what it holds are taken, and
/// the hole is read at it.
const TWO_SORTS: &str = r#"Theory Y() { Types { T; noadmit E; noadmit G; noadmit K; noadmit M; noadmit N; }
  Exports { T; } Terms {
    R1 . x:E, y:F1r3langTerm |- "r" x y : T;
    R2 . x:G, y:K |- "r" x y : T;
    S1 . x:E, y:M |- "s" x y : T;
    S2 . x:G, y:N |- "s" x y : T;
    P . x:E, y:F1r3langTerm |- "p" x y : T;
    Q . x:E, y:Int |- "q" x y : T;
    U1 . y:F1r3langTerm |- "u" y : T;
    U2 . y:K |- "u" y : T;
    A . |- "a" : E;
    A2 . |- "a" : G;
    KZ . |- "k" : K;
    MZ . |- "m" : M;
    NZ . |- "n" : N; } }"#;

#[test]
fn a_hole_is_offered_the_sorts_the_place_takes() {
    let (core, table) = built(TWO_SORTS);
    let seen: Vec<String> = [
        "s a $", "r a $", "p a $", "q a $", "u $", "s a m", "s a n", "r a k", "r a 1", "s a 1",
    ]
    .iter()
    .map(|text| format!("`{text}`: {}", read(&core, &table, text)))
    .collect();
    assert_eq!(
        seen,
        [
            "`s a $`: a choice of M, N",
            "`r a $`: a choice of K, F1r3langTerm",
            "`p a $`: read as P",
            "`q a $`: read as Q",
            "`u $`: a choice of K, F1r3langTerm",
            "`s a m`: read as S1",
            "`s a n`: read as S2",
            "`r a k`: read as R2",
            "`r a 1`: read as R1",
            "`s a 1`: refused at 4, expected `m`, `n`, a hole of M, a hole of N",
        ]
    );
}

/// Session S's case (`rholang/tests/f1r3lang_hole_forks.rs` on the node,
/// theory `MINUS`): `tag a a` stops at byte 6, after `tag a`, where an
/// `Int` must follow. The end of the term was listed there and is not
/// taken: `tag a` is no term.
const MINUS: &str = r#"Theory Minus() { Types { noadmit Int = i64; A; T; E; S; } Exports { S; } Terms {
  AOne . |- "a" : A;
  Num . n:Int |- n : T;
  Var . |- "e" : T;
  Lift . t:T |- t : E;
  Sub . l:E, r:T |- l "-" r : E;
  Tag . x:A, n:Int |- "tag" x n : S;
  Wrap . y:E |- "tag" y : S;
} }"#;

#[test]
fn the_end_is_not_expected_after_tag_a() {
    let (core, table) = built(MINUS);
    let seen: Vec<String> =
        ["tag a a", "tag a", "tag a 1", "tag e", "tag e e", "tag e - e e", "tag 1 1"]
            .iter()
            .map(|text| format!("`{text}`: {}", read_at(&core, &table, "S", text)))
            .collect();
    assert_eq!(
        seen,
        [
            "`tag a a`: refused at 6, expected a hole of Int, a literal of Int",
            "`tag a`: refused at 5, expected a hole of Int, a literal of Int",
            "`tag a 1`: read as Tag",
            "`tag e`: read as Wrap",
            "`tag e e`: refused at 6, expected `-`, the end",
            "`tag e - e e`: refused at 10, expected `-`, the end",
            "`tag 1 1`: refused at 6, expected `-`, the end",
        ]
    );
}
