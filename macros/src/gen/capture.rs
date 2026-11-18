//! **The ONE source of truth for a rule's variant field ORDER.**
//!
//! # Why this module exists
//!
//! A generated AST variant is written in two places that must agree
//! POSITIONALLY and that used to derive their order from two different lists:
//!
//! ```text
//!            ┌──────────────────────── the DEFINITION ─────────────────────────┐
//!            │  gen/types/enums.rs::generate_variant_from_term_context         │
//!            │      `Cat::Label(FieldTy₀, FieldTy₁, …)`                        │
//!            └─────────────────────────────────────────────────────────────────┘
//!            ┌──────────────────────── the CONSTRUCTION ───────────────────────┐
//!            │  gen/runtime/wpda_codegen/binder.rs::emit_binder_action_entry   │
//!            │      `Cat::Label(field_names…, scope?)`                          │
//!            └─────────────────────────────────────────────────────────────────┘
//! ```
//!
//! The constructor orders its arguments by **syntax-pattern encounter** (its
//! `field_names` are pushed while walking `action_args`, which
//! `classify_binder_in` builds by walking `syntax_pattern`). Before task #139
//! the definition ordered its fields by **term-context declaration**, and the
//! two coincided only by accident:
//!
//! * for a rule containing a `v@Tok` / `*flt(…)` capture the definition took
//!   the branch below and walked the SYNTAX PATTERN, agreeing by construction;
//! * for every other rule it walked `term_context`, agreeing only when the
//!   author happened to declare parameters in the order the surface mentions
//!   them.
//!
//! ★ The divergence is not merely a compile error in the generated crate. Two
//! same-typed parameters whose surface order differs from their declaration
//! order —
//!
//! ```text
//!   Sub . a:Proc, b:Proc |- "sub" "(" b "," a ")" : Proc ;
//! ```
//!
//! — make the constructor emit `Sub(Arc::new(b), Arc::new(a))` against a
//! definition `Sub(Arc<Proc>, Arc<Proc>)`. That **type-checks**, transposes the
//! operands, and produces no diagnostic anywhere. The same shape is what makes
//! a capture `String` and a `StringLiteral`-typed param field swappable in
//! silence: they are the SAME Rust type.
//!
//! The repair is not a special case for the shapes that were noticed. It is to
//! compute the order ONCE, here, and have the definition consume it — so the
//! definition FOLLOWS the constructor rather than agreeing with it by luck.
//!
//! # The order
//!
//! [`field_layout`] is TOTAL: it answers for every rule, capture-bearing or
//! not. It reproduces exactly what `binder.rs` constructs:
//!
//! 1. Walk `syntax_pattern` in order. A leading `sp[0]` capture is interned
//!    first by the prefix dispatch and is `sp[0]`, so an in-order walk is the
//!    right one. Each encountered element contributes at most one slot:
//!    a `v@Tok` capture → [`FieldSlotSource::TokenText`]; a `*flt(…)` guest
//!    body → [`FieldSlotSource::GuestBody`]; a `Param`, a `coll.*sep(…)` and
//!    the names accumulator of a `*zip(ns,xs).*map(…).*sep(…)` chain → the
//!    named term-context parameter ([`FieldSlotSource::Param`]); a `#opt(…)`
//!    group recurses. Literals and the multi-binder side of a chain contribute
//!    nothing.
//! 2. Append any declared parameter the walk did not reach, in declaration
//!    order. Measured EMPTY over the whole bundled corpus (51 languages, 561
//!    rules); it exists so that a pattern form this walk does not yet
//!    understand can never make a field silently DISAPPEAR, which would shift
//!    every later field left.
//! 3. Append the binder `Scope` LAST, exactly as `binder.rs` does
//!    (`binder.rs`'s two `#(#field_names,)* scope` sites). A multi-abstraction
//!    wins over a single one, mirroring `variant_kind_from_term_context`.
//!
use crate::gen::runtime::wpda_codegen::binder::MacroBinderSyntaxReader;
#[cfg(test)]
use crate::gen::term_param_walk::TermParamLeaves;
use mettail_ast::grammar::{SyntaxExpr, TermParam};
use mettail_prattail::wpda_rule_analysis::field_layout as shared;

#[cfg(test)]
use mettail_ast::grammar::{DelimitedRegionKind, PatternOp};
#[cfg(test)]
use mettail_ast::types::TypeExpr;

pub(crate) type FieldSlotSource<'a> = shared::FieldSlotSource<&'a TermParam, &'a syn::Ident>;
pub(crate) type FieldSlot<'a> = shared::FieldSlot<&'a TermParam, &'a syn::Ident>;
pub(crate) type FieldLayout<'a> = shared::FieldLayout<&'a TermParam, &'a syn::Ident>;

pub(crate) fn selected_scope_param(term_context: &[TermParam]) -> Option<&TermParam> {
    shared::selected_scope_param_in(&MacroBinderSyntaxReader, term_context)
}

pub(crate) fn field_layout<'a>(
    term_context: &'a [TermParam],
    syntax_pattern: Option<&'a [SyntaxExpr]>,
) -> FieldLayout<'a> {
    shared::field_layout_in(&MacroBinderSyntaxReader, term_context, syntax_pattern)
}

pub(crate) fn capture_layout<'a>(
    term_context: &'a [TermParam],
    syntax_pattern: &'a [SyntaxExpr],
) -> Option<FieldLayout<'a>> {
    let layout = field_layout(term_context, Some(syntax_pattern));
    layout
        .slots
        .iter()
        .any(|slot| {
            matches!(
                slot.source,
                FieldSlotSource::TokenText { .. } | FieldSlotSource::GuestBody { .. }
            )
        })
        .then_some(layout)
}

#[cfg(test)]
fn push_declaration_order<'a>(
    context: &'a [TermParam],
    optional: bool,
    out: &mut Vec<FieldSlot<'a>>,
) {
    shared::push_declaration_order_in(&MacroBinderSyntaxReader, context, optional, out)
}

#[cfg(test)]
fn find_param<'a>(context: &'a [TermParam], name: &str) -> Option<(&'a TermParam, bool)> {
    shared::find_param_in(&MacroBinderSyntaxReader, context, name)
}

#[cfg(test)]
fn walk_pattern<'a>(
    syntax: &'a [SyntaxExpr],
    context: &'a [TermParam],
    selected: Option<&'a TermParam>,
    optional: bool,
    out: &mut Vec<FieldSlot<'a>>,
) {
    shared::walk_pattern_in(&MacroBinderSyntaxReader, syntax, context, selected, optional, out)
}

/// ★ THE BUNDLED CORPUS, derived — the shared subject of every whole-corpus gate
/// in this crate.
///
/// # Why it lives here, and why it is derived rather than listed
///
/// Two gates range over "every rule in every bundled language": the field-order
/// gate (`gen/runtime/wpda_codegen/binder.rs`) and the reflection anti-vacuity
/// gate (`gen/runtime/metadata.rs`). A subject written out twice is a subject
/// that can be narrowed once, so it is written out here, once, and both read it.
///
/// It derives the subject from `mettail_ast::language_scan` — the SAME
/// manifest-declared walk the three inventory audits use — and reconstructs each
/// body with `mettail_ast::auto_inject::reconstruct_language_def_from_tokens`,
/// so it can neither omit a definition (there is no entry to keep in step) nor
/// be handed the wrong bytes (it parses the macro's OWN token stream, never a
/// slice of source text).
///
/// A test-only module inside `gen/capture.rs` rather than a file of its own:
/// `gen/mod.rs` declares the module list, and a `#[cfg(test)]` helper does not
/// belong in a production module list. `capture.rs` is its first consumer's
/// home.
#[cfg(test)]
pub(crate) mod bundled_corpus {
    use mettail_ast::auto_inject::reconstruct_language_def_from_tokens;
    use mettail_ast::language::LanguageDef;
    use mettail_ast::language_scan;
    use std::path::Path;
    use syn::Item;

    /// One bundled language: where it is declared, and the macro-time augmented
    /// definition the generator would see for it.
    pub(crate) struct BundledLanguage {
        /// Repository-relative and language-qualified: `languages/src/monoid.rs::Monoid`.
        pub(crate) tag: String,
        pub(crate) def: LanguageDef,
    }

    fn collect(items: &[Item], path: &str, out: &mut Vec<(String, proc_macro2::TokenStream)>) {
        for item in items {
            match item {
                Item::Macro(item_macro) => {
                    if item_macro.mac.path.is_ident("language") {
                        let tokens = item_macro.mac.tokens.clone();
                        // Parsed once here only to learn the declared NAME for the
                        // tag; the reconstruction below re-reads the same tokens.
                        if let Ok(def) = syn::parse2::<LanguageDef>(tokens.clone()) {
                            out.push((format!("{path}::{}", def.name), tokens));
                        }
                    }
                },
                // Inline `mod { … }` bodies count: `x2_lookahead_bracket_probe.rs`
                // declares three languages, one in each of three inline modules.
                Item::Mod(item_mod) => {
                    if let Some((_, nested)) = &item_mod.content {
                        collect(nested, path, out);
                    }
                },
                _ => {},
            }
        }
    }

    /// Every bundled language that can be reconstructed outside the macro.
    ///
    /// The three composed definitions in `languages/src/composition/` cannot be
    /// (their bases live in a runtime registry the macro populates), so they are
    /// absent here and covered instead by the build itself, which runs the same
    /// generator over them. Callers derive their expected work directly from the
    /// reconstructed definitions and assert exact visitation rather than retaining a
    /// grammar-size floor.
    pub(crate) fn bundled_languages() -> Vec<BundledLanguage> {
        let root =
            mettail_ast::manifest::find_workspace_root(Path::new(env!("CARGO_MANIFEST_DIR")))
                .expect("`macros` is a workspace member, so some ancestor declares [workspace]");
        let files = language_scan::language_files(&root).expect(
            "the subject IS this scan, so it must not continue with a guess: a narrowed \
             root list would make every gate over this corpus pass over nothing",
        );

        let mut bodies = Vec::new();
        for path in files {
            let source = std::fs::read_to_string(&path)
                .unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
            // A declaration necessarily spells `language!` followed by a
            // delimiter, so this gate cannot hide one; it only spares `syn` the
            // generated hosts and simulator binaries the walk also reaches.
            if !language_scan::mentions_language_invocation(&source) {
                continue;
            }
            let file = syn::parse_file(&source)
                .unwrap_or_else(|e| panic!("parse {}: {e}", path.display()));
            collect(&file.items, &language_scan::repo_relative(&root, &path), &mut bodies);
        }

        let mut out = Vec::with_capacity(bodies.len());
        for (tag, tokens) in bodies {
            if let Ok(def) = reconstruct_language_def_from_tokens(tokens) {
                out.push(BundledLanguage { tag, def });
            }
        }
        out
    }

    /// The one bundled language whose declared name is `name`.
    pub(crate) fn bundled_language(name: &str) -> BundledLanguage {
        let mut matches: Vec<BundledLanguage> = bundled_languages()
            .into_iter()
            .filter(|l| l.def.name == name)
            .collect();
        assert_eq!(
            matches.len(),
            1,
            "expected exactly one bundled language named `{name}`; found {}. A cell that \
             names a shipped spec must resolve to that spec and not to a same-named twin.",
            matches.len(),
        );
        matches.remove(0)
    }
}

#[cfg(test)]
#[path = "../../tests/support/capture_recursive_oracle.rs"]
mod recursive_oracle;

#[cfg(test)]
mod tests {
    use super::*;
    use mettail_ast::grammar::SyntaxExpr;
    use mettail_ast::types::TypeExpr;
    use proc_macro2::Span;
    use std::ptr;
    use syn::Ident;

    fn id(s: &str) -> Ident {
        Ident::new(s, Span::call_site())
    }

    fn assert_same_slots(actual: &[FieldSlot<'_>], expected: &[FieldSlot<'_>]) {
        assert_eq!(actual.len(), expected.len());
        for (actual, expected) in actual.iter().zip(expected) {
            assert_eq!(actual.name, expected.name);
            assert_eq!(actual.optional, expected.optional);
            match (&actual.source, &expected.source) {
                (
                    FieldSlotSource::TokenText { kind: actual },
                    FieldSlotSource::TokenText { kind: expected },
                ) => assert_eq!(actual, expected),
                (
                    FieldSlotSource::GuestBody {
                        open: actual_open,
                        close: actual_close,
                        kind: actual_kind,
                    },
                    FieldSlotSource::GuestBody {
                        open: expected_open,
                        close: expected_close,
                        kind: expected_kind,
                    },
                ) => {
                    assert_eq!(*actual_open, *expected_open);
                    assert_eq!(*actual_close, *expected_close);
                    assert_eq!(*actual_kind, *expected_kind);
                },
                (FieldSlotSource::Param(actual), FieldSlotSource::Param(expected)) => {
                    assert!(ptr::eq(*actual, *expected));
                },
                _ => panic!("field-slot source changed during iterative conversion"),
            }
        }
    }

    fn nested_term_context_fixture() -> Vec<TermParam> {
        vec![
            TermParam::Simple {
                name: id("head"),
                ty: TypeExpr::Base(id("Proc")),
            },
            TermParam::Optional {
                params: vec![
                    TermParam::GuardBody { name: id("guard") },
                    TermParam::Optional {
                        params: vec![TermParam::Simple {
                            name: id("nested"),
                            ty: TypeExpr::Base(id("Name")),
                        }],
                    },
                ],
            },
            TermParam::Abstraction {
                binder: id("x"),
                body: id("body"),
                ty: TypeExpr::Arrow {
                    domain: Box::new(TypeExpr::Base(id("Name"))),
                    codomain: Box::new(TypeExpr::Base(id("Proc"))),
                },
            },
        ]
    }

    #[test]
    fn iterative_capture_walkers_match_recursive_oracles() {
        let term_context = nested_term_context_fixture();

        let mut actual_declarations = Vec::new();
        push_declaration_order(&term_context, false, &mut actual_declarations);
        let mut expected_declarations = Vec::new();
        recursive_oracle::push_declaration_order(&term_context, false, &mut expected_declarations);
        assert_same_slots(&actual_declarations, &expected_declarations);

        for name in ["head", "guard", "nested", "body", "missing"] {
            let actual = find_param(&term_context, name);
            let expected = recursive_oracle::find_param(&term_context, name);
            assert_eq!(
                actual.map(|(_, optional)| optional),
                expected.map(|(_, optional)| optional)
            );
            match (actual, expected) {
                (Some((actual, _)), Some((expected, _))) => assert!(ptr::eq(actual, expected)),
                (None, None) => {},
                _ => panic!("find_param result changed during iterative conversion"),
            }
        }

        let syntax_pattern = vec![
            SyntaxExpr::Literal("prefix".into()),
            SyntaxExpr::Param(id("head")),
            SyntaxExpr::Op(PatternOp::Opt {
                inner: vec![
                    SyntaxExpr::TokenKind { name: id("Word"), bind: Some(id("word")) },
                    SyntaxExpr::Param(id("nested")),
                    SyntaxExpr::GuestBody {
                        open: id("Open"),
                        close: id("Close"),
                        bind: id("guest"),
                        kind: DelimitedRegionKind::Flt,
                    },
                ],
            }),
        ];
        let mut actual_pattern = Vec::new();
        walk_pattern(&syntax_pattern, &term_context, None, false, &mut actual_pattern);
        let mut expected_pattern = Vec::new();
        recursive_oracle::walk_pattern(
            &syntax_pattern,
            &term_context,
            None,
            false,
            &mut expected_pattern,
        );
        assert_same_slots(&actual_pattern, &expected_pattern);
    }

    #[test]
    fn capture_walkers_handle_20k_nesting_on_a_256k_stack() {
        std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(|| {
                let mut nested_param = TermParam::Simple {
                    name: id("leaf"),
                    ty: TypeExpr::Base(id("Proc")),
                };
                for _ in 0..20_000 {
                    nested_param = TermParam::Optional { params: vec![nested_param] };
                }
                let term_context = vec![nested_param];

                let mut declarations = Vec::new();
                push_declaration_order(&term_context, false, &mut declarations);
                assert_eq!(declarations.len(), 1);
                assert!(declarations[0].optional);
                assert!(matches!(find_param(&term_context, "leaf"), Some((_, true))));

                let mut nested_pattern =
                    SyntaxExpr::TokenKind { name: id("Word"), bind: Some(id("leaf")) };
                for _ in 0..20_000 {
                    nested_pattern = SyntaxExpr::Op(PatternOp::Opt { inner: vec![nested_pattern] });
                }
                let syntax_pattern = [nested_pattern];
                let mut slots = Vec::new();
                walk_pattern(&syntax_pattern, &[], None, false, &mut slots);
                assert_eq!(slots.len(), 1);
                assert!(slots[0].optional);
            })
            .expect("spawn low-stack capture-walker gate")
            .join()
            .expect("capture walkers must not consume nesting-proportional call stack");
    }

    #[test]
    fn no_capture_returns_none() {
        // A capture-free rule keeps every seam on its byte-identical path.
        let tc = vec![TermParam::Simple {
            name: id("a"),
            ty: TypeExpr::Base(id("Num")),
        }];
        let sp = vec![SyntaxExpr::Param(id("a"))];
        assert!(capture_layout(&tc, &sp).is_none());
    }

    #[test]
    fn captures_only_are_in_syntax_order() {
        // `"tag" w@Word` → one TokenText field named `w`.
        let sp = vec![
            SyntaxExpr::Literal("tag".into()),
            SyntaxExpr::TokenKind { name: id("Word"), bind: Some(id("w")) },
        ];
        let layout = capture_layout(&[], &sp).expect("has a capture");
        assert_eq!(layout.slots.len(), 1);
        assert_eq!(layout.slots[0].name, "w");
        assert!(matches!(layout.slots[0].source, FieldSlotSource::TokenText { .. }));
    }

    #[test]
    fn token_provenance_preserves_order_and_optional_shape() {
        let pattern = vec![
            SyntaxExpr::TokenKind {
                name: id("Ident"),
                bind: Some(id("name")),
            },
            SyntaxExpr::Op(PatternOp::Opt {
                inner: vec![SyntaxExpr::TokenKind {
                    name: id("StringLiteral"),
                    bind: Some(id("text")),
                }],
            }),
            SyntaxExpr::TokenKind {
                name: id("Ident"),
                bind: Some(id("again")),
            },
        ];
        let layout = field_layout(&[], Some(&pattern));
        let actual: Vec<_> = layout
            .slots
            .iter()
            .map(|slot| {
                let FieldSlotSource::TokenText { kind } = slot.source else {
                    panic!("token capture lost its provenance");
                };
                (slot.name.as_str(), kind.to_string(), slot.optional)
            })
            .collect();
        assert_eq!(
            actual,
            vec![
                ("name", "Ident".to_owned(), false),
                ("text", "StringLiteral".to_owned(), true),
                ("again", "Ident".to_owned(), false),
            ]
        );
    }

    #[test]
    fn capture_adjacent_to_string_param_does_not_swap() {
        // F.1 no-swap: `w@Word s` where `s:StringLiteral` — BOTH fields lower to
        // `String`. The layout MUST bind strictly by syntax position: `w`
        // (capture, from the pattern) first, then `s` (param, from the context).
        let tc = vec![TermParam::Simple {
            name: id("s"),
            ty: TypeExpr::Base(id("StringLiteral")),
        }];
        let sp = vec![
            SyntaxExpr::TokenKind { name: id("Word"), bind: Some(id("w")) },
            SyntaxExpr::Param(id("s")),
        ];
        let layout = capture_layout(&tc, &sp).expect("has a capture");
        assert_eq!(layout.slots.len(), 2);
        // Position 0 is the capture `w`; position 1 is the param `s`. A swap
        // would reverse these (and be silent, since both are `String`).
        assert_eq!(layout.slots[0].name, "w");
        assert!(matches!(layout.slots[0].source, FieldSlotSource::TokenText { .. }));
        assert_eq!(layout.slots[1].name, "s");
        assert!(matches!(
            layout.slots[1].source,
            FieldSlotSource::Param(TermParam::Simple { .. })
        ));
    }

    #[test]
    fn guest_body_is_an_opaque_capture_leaf() {
        // L9-4: `*flt(node, FltOpenBacktick, FltCloseBacktick)` → one GuestBody
        // field named `node`, carrying the opener/closer kinds.
        let sp = vec![SyntaxExpr::GuestBody {
            open: id("FltOpenBacktick"),
            close: id("FltCloseBacktick"),
            bind: id("node"),
            kind: DelimitedRegionKind::Flt,
        }];
        let layout = capture_layout(&[], &sp).expect("has a capture");
        assert_eq!(layout.slots.len(), 1);
        assert_eq!(layout.slots[0].name, "node");
        match &layout.slots[0].source {
            FieldSlotSource::GuestBody { open, close, kind } => {
                assert_eq!(open.to_string(), "FltOpenBacktick");
                assert_eq!(close.to_string(), "FltCloseBacktick");
                assert_eq!(*kind, DelimitedRegionKind::Flt);
            },
            _ => panic!("expected GuestBody kind"),
        }
    }

    #[test]
    fn capture_with_abstraction_puts_scope_last() {
        // F.1 full-support: `"lam" w@Word x . body` with `^x.body:[Num -> Num]`
        // → non-scope [TokenText w], trailing Scope (binder x + body fold in).
        let tc = vec![TermParam::Abstraction {
            binder: id("x"),
            body: id("body"),
            ty: TypeExpr::Arrow {
                domain: Box::new(TypeExpr::Base(id("Num"))),
                codomain: Box::new(TypeExpr::Base(id("Num"))),
            },
        }];
        let sp = vec![
            SyntaxExpr::Literal("lam".into()),
            SyntaxExpr::TokenKind { name: id("Word"), bind: Some(id("w")) },
            SyntaxExpr::Param(id("x")),
            SyntaxExpr::Literal(".".into()),
            SyntaxExpr::Param(id("body")),
        ];
        let layout = capture_layout(&tc, &sp).expect("has a capture");
        assert_eq!(layout.slots.len(), 2, "the capture precedes the selected scope");
        assert_eq!(layout.slots[0].name, "w");
        assert!(matches!(
            layout.slots[1].source,
            FieldSlotSource::Param(TermParam::Abstraction { .. })
        ));
    }
}

#[cfg(test)]
#[path = "../../tests/support/scope_layout_activation.rs"]
mod activation_tests;

#[cfg(test)]
#[path = "../../tests/support/shared_field_layout.rs"]
mod shared_tests;
