//! A rewrite family with domains reaches the elaborator's label check
//! (F1R3Lang M1, batch MS3, deviation D3 of the MS3 notes).
//!
//! `graph_family_bindings` recognized only a binding whose type is a plain
//! graph name (`r:R`). For `f:[Name -> R]` it returned no family, so
//! `Ast::labels` read `s` and `f` in `(s (f x))` as constructor labels and
//! `check_known` refused the rule with `ForwardReference`. Module text and
//! inline DDL both reach `Interp::run`, so both refused the `Body` and
//! `Scope` rules, in the graph spelling `f:[Name -> R]` and in the marker
//! spelling `f:[Name -> Rewrite(Proc)]`. Before the repair the first two tests
//! fail with `ForwardReference`; after it the rules elaborate, and labels that
//! are not family projections are still checked.

use crate::diag::DiagKind;

/// The two context rules of report 04 over one graph: `Scope` with a name
/// argument and `Body` with a process argument.
const SCOPE_AND_BODY: &str = r#"
    Theory FamilyLabels() {
      Types { Proc; Name; }
      Terms {
        Zero . |- "0" : Proc;
        Mark . p:Proc |- "mark" "(" p ")" : Proc;
        Use . n:Name |- "use" "(" n ")" : Proc;
        New . ^x.p:[Name -> Proc] |- "new" x "." p : Proc;
        Lam . ^x.p:[Proc -> Proc] |- "lam" x "." p : Proc;
      }
      Rewrites R(Proc) {
        First(p:Proc): (Mark p) ~> p;
        Scope(f:[Name -> R]): (New ^x.(s (f x))) ~> (New ^x.(t (f x)));
        Body(f:[Proc -> R]): (Lam ^x.(s (f x))) ~> (Lam ^x.(t (f x)));
      }
    }
"#;

#[test]
fn scope_and_body_families_pass_the_label_check() {
    let language = crate::elaborate_theory_language(SCOPE_AND_BODY)
        .unwrap_or_else(|error| panic!("{:?}: {}", error.kind, error.msg));
    let names = language
        .presentation
        .rewrites
        .iter()
        .map(|entry| entry.rw.name.as_str())
        .collect::<Vec<_>>();
    assert_eq!(names, ["First", "Scope", "Body"]);
}

#[test]
fn the_rewrite_marker_spelling_of_a_family_passes_the_label_check() {
    // rewrite-families.md writes the same family as `f:[Name -> Rewrite(Proc)]`;
    // with the graph `R(Proc)` declared, the composed schema resolves it to `R`.
    let source = SCOPE_AND_BODY.replace("Scope(f:[Name -> R])", "Scope(f:[Name -> Rewrite(Proc)])");
    let language = crate::elaborate_theory_language(&source)
        .unwrap_or_else(|error| panic!("{:?}: {}", error.kind, error.msg));
    assert_eq!(language.presentation.rewrites.len(), 3);
}

#[test]
fn an_undeclared_label_around_a_family_projection_is_still_refused() {
    let source = SCOPE_AND_BODY.replace("~> (New ^x.(t (f x)));", "~> (New ^x.(Ghost (t (f x))));");
    let error = crate::elaborate_theory_language(&source)
        .expect_err("`Ghost` is not a label of the theory");
    assert_eq!(error.kind, DiagKind::ForwardReference, "{}", error.msg);
    assert!(error.msg.contains("`Ghost`"), "{}", error.msg);
}

#[test]
fn a_projection_of_a_binding_that_is_not_a_family_is_read_as_labels() {
    let source = SCOPE_AND_BODY.replace("Scope(f:[Name -> R])", "Scope(f:[Name -> Proc])");
    let error = crate::elaborate_theory_language(&source)
        .expect_err("`f:[Name -> Proc]` is not a family, so `s` is a label");
    assert_eq!(error.kind, DiagKind::ForwardReference, "{}", error.msg);
}
