//! A rewrite graph that a term field stores is a generated carrier category
//! (F1R3Lang M1, rewrite syntax design, batch 2c, leaf 12366 macro part).
//!
//! `MakeXForm . xform:[Steps -> Steps]` stores a transformer over derivations
//! of the graph `Steps`. The carrier of a function field is the generated enum
//! of its physical category. The macro declares `Steps` as an object category
//! after the graph passes (`LanguageDef::declare_graph_carrier_categories`), so
//! the field stores `Arc<Steps>` and `Steps` has the HOL variants of its
//! demanded pairs. Derivation constructors of `Steps` are outside this slice.
//!
//! A graph lambda has no concrete syntax here. The generated lambda syntax
//! `^x.{body}` parses only at the primary category (`Proc`), and the lexer
//! has the `^` token only when a term rule has a binder (prattail
//! `pipeline/codegen.rs`). The display of a graph lambda therefore does not
//! parse back. The tests build a transformer value from the generated
//! constructors. A variable of the carrier parses.

#![allow(unused_imports, dead_code)]

use mettail_runtime::{Binder, BoundTerm, FreeVar, OrdVar, Scope, Var};
use std::sync::Arc;

mettail_macros::language! {
    name: GraphTransformerCarrier,
    options { emit_tests: false, emit_simulator: false, emit_blockly: false },
    types { Proc noadmit RewriteTransformer },
    terms {
        Zero . |- "0" : Proc;
        Mark . p:Proc |- "mark" "(" p ")" : Proc;
        MakeXForm . xform:[Steps -> Steps] |- "K" "<" xform ">" : RewriteTransformer;
    },
    equations {},
    rewrites Steps(Proc) {
        Peel . |- (Mark P) ~> P;
    },
}

/// The field carrier is the generated graph enum. This function fails to
/// compile when the carrier is any other type.
fn transformer(xform: Arc<Steps>) -> RewriteTransformer {
    RewriteTransformer::MakeXForm(xform)
}

/// The identity transformer `(MakeXForm ^r.r)`, with the binder spelled `name`.
fn identity(name: &str) -> RewriteTransformer {
    let bound = FreeVar::fresh_named(name);
    let body = Steps::SVar(OrdVar(Var::Free(bound.clone())));
    let lambda = Steps::LamSteps(Scope::new(Binder(bound), Arc::new(body)));
    transformer(Arc::new(lambda))
}

#[test]
fn identity_transformer_is_stored_in_the_graph_carrier() {
    let term = identity("r");
    let RewriteTransformer::MakeXForm(xform) = &term else {
        panic!("MakeXForm expected, found {term:?}");
    };
    let Steps::LamSteps(scope) = xform.as_ref() else {
        panic!("the field holds a graph lambda: {xform:?}");
    };
    assert!(
        matches!(scope.unsafe_body().as_ref(), Steps::SVar(OrdVar(Var::Bound(_)))),
        "the lambda body is its bound variable: {scope:?}"
    );
    assert!(
        BoundTerm::<String>::term_eq(&term, &identity("s")),
        "binder spellings do not distinguish transformers"
    );
    // Pinned gap (module documentation; MS2 notes, open point 1): the display
    // `^r.{r}` of a graph lambda does not parse back.
    assert!(RewriteTransformer::parse(&term.to_string()).is_err(), "{term}");
}

#[test]
fn carrier_variables_parse_and_round_trip_display() {
    let term = RewriteTransformer::parse("K < r >").expect("a carrier variable parses");
    let RewriteTransformer::MakeXForm(xform) = &term else {
        panic!("MakeXForm expected, found {term:?}");
    };
    assert!(matches!(xform.as_ref(), Steps::SVar(_)), "a Steps variable: {xform:?}");
    let shown = term.to_string();
    let reparsed = RewriteTransformer::parse(&shown).expect("displayed transformer parses");
    assert_eq!(reparsed, term);
}
