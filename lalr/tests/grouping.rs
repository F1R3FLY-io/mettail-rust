//! A production marked `grouping` leaves no node: a term read by it is its
//! argument. The mark travels from the theory's text to the stored value
//! and to the grammar core, where the driver reads it. The table is the
//! one the same production gives unmarked.

use mettail_elab::canonical::RhoValue;
use mettail_elab::elaborate_theory_language;
use mettail_lalr::build;

fn theory(terms: &str, rest: &str) -> String {
    format!(
        "Theory T() {{ Types {{ E; T; }} Exports {{ E; }} Terms {{\n    N . |- \"n\" : E;\n    Add . x:E, y:E |- x \"+\" y : E left prefix(10);\n{terms} }}\n{rest} }}"
    )
}

const GROUP: &str = "    Group . e:E |- \"(\" e \")\" : E grouping;\n";

fn refusal(source: &str) -> String {
    elaborate_theory_language(source).expect_err("refused").msg
}

#[test]
fn the_mark_reaches_the_grammar_core_and_only_the_marked_production() {
    let language = elaborate_theory_language(&theory(GROUP, "")).expect("elaborates");
    let marked: Vec<(&str, bool)> = language
        .grammar_core
        .productions
        .iter()
        .map(|production| (production.label.as_str(), production.classification.grouping))
        .collect();
    assert_eq!(marked, [("N", false), ("Add", false), ("Group", true)]);
}

#[test]
fn the_stored_theory_holds_the_mark_on_the_production_and_nowhere_else() {
    let language = elaborate_theory_language(&theory(GROUP, "")).expect("elaborates");
    let RhoValue::Map(fields) = &language.canonical_value else {
        panic!("a map")
    };
    let Some(RhoValue::List(terms)) = fields.get("terms") else {
        panic!("terms")
    };
    let marks: Vec<Option<&RhoValue>> = terms
        .iter()
        .map(|term| match term {
            RhoValue::Map(term) => term.get("grouping"),
            _ => panic!("a term"),
        })
        .collect();
    assert_eq!(marks, [None, None, Some(&RhoValue::Boolean(true))]);

    let unmarked = elaborate_theory_language(&theory(&GROUP.replace(" grouping", ""), ""))
        .expect("elaborates");
    assert_ne!(
        language.canonical_value.canonical_bytes(),
        unmarked.canonical_value.canonical_bytes(),
        "the mark is part of the theory"
    );
}

#[test]
fn a_theory_with_no_mark_is_stored_as_before() {
    let language = elaborate_theory_language(&theory("", "")).expect("elaborates");
    assert!(!format!("{:?}", language.canonical_value).contains("grouping"));
}

#[test]
fn the_table_is_the_one_the_unmarked_production_gives() {
    let marked = elaborate_theory_language(&theory(GROUP, "")).expect("elaborates");
    let unmarked = elaborate_theory_language(&theory(&GROUP.replace(" grouping", ""), ""))
        .expect("elaborates");
    let marked = build(&marked.grammar_core).expect("builds");
    let unmarked = build(&unmarked.grammar_core).expect("builds");
    assert_eq!(marked.counts, unmarked.counts);
    assert_eq!(marked.table.to_bytes(), unmarked.table.to_bytes());
}

#[test]
fn a_grouping_production_must_have_the_shape_of_one() {
    for (terms, label, sort) in [
        ("    A . |- \"t\" : T;\n    G . t:T |- \"(\" t \")\" : E grouping;\n", "G", "E"),
        ("    G . x:E, y:E |- \"(\" x y \")\" : E grouping;\n", "G", "E"),
        ("    G . e:E |- e : E grouping;\n", "G", "E"),
        ("    G . e:E |- \"!\" e : E grouping;\n", "G", "E"),
        ("    G . e:E |- e \"!\" : E grouping;\n", "G", "E"),
        ("    G . |- \"(\" \")\" : E grouping;\n", "G", "E"),
        ("    G . es:List(E) |- \"(\" es.*sep(\",\") \")\" : E grouping;\n", "G", "E"),
        ("    G . ^x.b:[E -> E] |- \"(\" x b \")\" : E grouping;\n", "G", "E"),
    ] {
        assert_eq!(
            refusal(&theory(terms, "")),
            format!(
                "term `{label}` is marked grouping; a grouping production takes one argument of its own sort `{sort}` and writes it once, between tokens"
            ),
            "{terms}"
        );
    }
}

#[test]
fn two_grouping_productions_with_their_own_tokens_build() {
    let terms = format!("{GROUP}    Brackets . e:E |- \"[\" e \"]\" : E grouping;\n");
    let language = elaborate_theory_language(&theory(&terms, "")).expect("elaborates");
    build(&language.grammar_core).expect("builds");
}

#[test]
fn two_grouping_productions_written_alike_are_refused_by_the_table_naming_both() {
    let terms = format!("{GROUP}    Again . e:E |- \"(\" e \")\" : E grouping;\n");
    let language = elaborate_theory_language(&theory(&terms, "")).expect("elaborates");
    let refusal = build(&language.grammar_core)
        .expect_err("refused")
        .to_string();
    assert!(
        refusal.starts_with("the grammar is not LALR(1): reduce-reduce conflict in state")
            && refusal.contains("between Group and Again; no declaration resolves it"),
        "{refusal}"
    );
}

#[test]
fn a_grouping_production_cannot_stand_in_an_equation_or_a_rewrite() {
    assert_eq!(
        refusal(&theory(GROUP, "  Equations { (Group X) == X; }")),
        "`Equations` mentions `Group`, a grouping production, which builds no term"
    );
    assert_eq!(
        refusal(&theory(GROUP, "  Rewrites { Drop : (Group X) ~> X; }")),
        "`Rewrites` mentions `Group`, a grouping production, which builds no term"
    );
}

#[test]
fn the_mark_is_written_once() {
    let terms = "    Group . e:E |- \"(\" e \")\" : E grouping grouping;\n";
    assert!(refusal(&theory(terms, "")).contains("duplicate grouping"));
}
