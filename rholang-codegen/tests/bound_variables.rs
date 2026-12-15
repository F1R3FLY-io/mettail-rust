//! Bound variables in a stored term are de Bruijn indices.
//!
//!     cargo test -p rholang-codegen --test bound_variables

use std::collections::BTreeMap;
use std::sync::Arc;

use mettail_grammar_core::{
    CategoryId, DefaultRuntimeHost, GrammarCoreV1, InstalledLanguageGrant,
    InstalledLanguageTable, LanguageRight, LanguageRights, RuntimePolicy, RuntimeTemplateHole,
    RuntimeTemplatePiece, SourceSpan,
};
use mettail_prattail::runtime_backend::{
    compile_parser_image, RUNTIME_COMPILER_ABI, RUNTIME_UNICODE_ABI,
};
use mettail_prattail::wpda_owned::backend::SharedWpdaRuntimeFactory;
use mettail_rholang_codegen::{
    dynamic_syntax_to_ground_term_with_binders, dynamic_syntax_to_ground_term_with_budget,
    reflect_ground_term_par, BinderScope, BinderTable, DynamicReflectionError, GroundTerm,
    ReflectedCodecBudget, BINDER_LABEL, BOUND_VARIABLE_LABEL,
};

const BINDERS: &str = r#"
Theory Binders() {
  Types { Proc; }
  Exports { Proc; }
  Terms {
    Zero . |- "0" : Proc;
    Mark . p:Proc |- "mark" "(" p ")" : Proc;
    Pair . p:Proc, q:Proc |- "<" p "," q ">" : Proc;
    Lam . ^x.p:[Proc -> Proc] |- "lam" x "." p : Proc;
    Let . v:Proc, ^x.p:[Proc -> Proc] |- "let" x "=" v "in" p : Proc;
  }
}
"#;

struct Installed {
    table: InstalledLanguageTable,
    grant: InstalledLanguageGrant,
    core: GrammarCoreV1,
    binders: BinderTable,
    proc_: CategoryId,
}

fn installed() -> Installed {
    let language = mettail_elab::elaborate_theory_language(BINDERS).expect("Binders elaborates");
    let scopes: Vec<BinderScope> = mettail_elab::binder_scopes(&language.presentation)
        .into_iter()
        .map(|(constructor, binder, body)| BinderScope { constructor, binder, body })
        .collect();
    assert_eq!(scopes.len(), 2, "Lam and Let each declare one binder");
    let core = language.grammar_core;
    let binders = BinderTable::new(&core, &scopes).expect("the binders are placed");
    let proc_ = core.categories.iter().find(|c| c.name == "Proc").expect("Proc").id;
    let image = compile_parser_image(&core).expect("parser image compiles");
    let table = InstalledLanguageTable::with_runtime_factory(Arc::new(SharedWpdaRuntimeFactory));
    let grant = table
        .install_runtime(
            core.clone(),
            image,
            LanguageRights::from_rights([LanguageRight::Parse, LanguageRight::Construct]),
            RUNTIME_COMPILER_ABI,
            RUNTIME_UNICODE_ABI,
            "mettail-language-capability/1",
            [0; 32],
        )
        .expect("the language installs");
    Installed { table, grant, core, binders, proc_ }
}

fn convert(
    installed: &Installed,
    pieces: &[RuntimeTemplatePiece],
    with_binders: bool,
) -> Result<(GroundTerm, usize), DynamicReflectionError> {
    let holes: Vec<RuntimeTemplateHole> = pieces
        .iter()
        .filter_map(|piece| match piece {
            RuntimeTemplatePiece::Hole(id) => {
                Some(RuntimeTemplateHole { id: *id, category: Some(installed.proc_) })
            },
            _ => None,
        })
        .collect();
    let hole_names: BTreeMap<u32, String> =
        holes.iter().map(|hole| (hole.id, format!("h{}", hole.id))).collect();
    let parses = installed
        .table
        .parse_template(
            &installed.grant.handle,
            pieces,
            &holes,
            Some(installed.proc_),
            &DefaultRuntimeHost,
            RuntimePolicy::default(),
            LanguageRight::Construct,
        )
        .expect("the template parses");
    assert_eq!(parses.len(), 1, "the grammar is unambiguous");
    let mut work = 0;
    let mut cancelled = || false;
    let mut budget = ReflectedCodecBudget::new(&mut work, 1_000_000, 1_000_000, &mut cancelled);
    let term = if with_binders {
        dynamic_syntax_to_ground_term_with_binders(
            &parses[0].syntax,
            &installed.core,
            &hole_names,
            &installed.binders,
            &mut budget,
        )
    } else {
        dynamic_syntax_to_ground_term_with_budget(
            &parses[0].syntax,
            &installed.core,
            &hole_names,
            &mut budget,
        )
    }?;
    let unused_bytes = budget.finish();
    Ok((term, work as usize + (1_000_000 - unused_bytes)))
}

fn stored(installed: &Installed, source: &str) -> Result<GroundTerm, DynamicReflectionError> {
    convert(installed, &[RuntimeTemplatePiece::Text(source.to_string())], true).map(|r| r.0)
}

fn node(constructor: &str, children: Vec<GroundTerm>) -> GroundTerm {
    GroundTerm { constructor: constructor.to_string(), children, coll_type: None }
}

fn binder() -> GroundTerm { node(BINDER_LABEL, vec![]) }

fn bound(index: usize) -> GroundTerm { node(&format!("{BOUND_VARIABLE_LABEL}{index}"), vec![]) }

fn lam(body: GroundTerm) -> GroundTerm { node("Lam", vec![binder(), body]) }

#[test]
fn a_bound_variable_is_stored_as_its_de_bruijn_index() {
    let installed = installed();
    assert_eq!(stored(&installed, "lam x . x"), Ok(lam(bound(0))));
    assert_eq!(stored(&installed, "lam x . lam y . x"), Ok(lam(lam(bound(1)))));
    assert_eq!(stored(&installed, "lam x . lam y . y"), Ok(lam(lam(bound(0)))));
    assert_eq!(
        stored(&installed, "lam x . <x, lam y . <x, y>>"),
        Ok(lam(node("Pair", vec![bound(0), lam(node("Pair", vec![bound(1), bound(0)]))])))
    );
    assert_eq!(BINDER_LABEL, "^dynamic-binder");
    assert_eq!(BOUND_VARIABLE_LABEL, "^dynamic-bound:");
}

#[test]
fn terms_equal_up_to_renaming_of_bound_variables_have_one_stored_form() {
    let installed = installed();
    let par = |source: &str| reflect_ground_term_par(&stored(&installed, source).unwrap(), "label");
    assert_eq!(stored(&installed, "lam x . x"), stored(&installed, "lam y . y"));
    assert_eq!(par("lam x . x"), par("lam y . y"));
    assert_eq!(par("lam x . lam y . <x, y>"), par("lam a . lam b . <a, b>"));
    assert_ne!(stored(&installed, "lam x . lam y . x"), stored(&installed, "lam x . lam y . y"));
    assert_ne!(par("lam x . lam y . x"), par("lam x . lam y . y"));
}

#[test]
fn an_inner_binder_of_the_same_name_shadows_the_outer_one() {
    let installed = installed();
    assert_eq!(stored(&installed, "lam x . lam x . x"), Ok(lam(lam(bound(0)))));
    assert_eq!(stored(&installed, "lam x . <lam x . x, x>"), Ok(lam(node("Pair", vec![lam(bound(0)), bound(0)]))));
}

#[test]
fn a_binder_binds_only_in_the_body_the_theory_names() {
    let installed = installed();
    assert_eq!(
        stored(&installed, "let x = 0 in x"),
        Ok(node("Let", vec![binder(), node("Zero", vec![]), bound(0)]))
    );
    assert_eq!(
        stored(&installed, "lam y . let x = y in <x, y>"),
        Ok(lam(node("Let", vec![binder(), bound(0), node("Pair", vec![bound(0), bound(1)])])))
    );
    assert_eq!(
        stored(&installed, "let x = x in x"),
        Err(DynamicReflectionError::FreeVariable {
            name: "x".to_string(),
            span: SourceSpan { start: 0, end: 14 },
        }),
        "the bound name is not in scope in the value of a let"
    );
}

#[test]
fn a_free_variable_is_refused_by_name_and_span() {
    let installed = installed();
    assert_eq!(
        stored(&installed, "lam x . z"),
        Err(DynamicReflectionError::FreeVariable {
            name: "z".to_string(),
            span: SourceSpan { start: 0, end: 9 },
        })
    );
    let error = stored(&installed, "lam x . mark(<x, free>)").unwrap_err();
    assert_eq!(
        error,
        DynamicReflectionError::FreeVariable {
            name: "free".to_string(),
            span: SourceSpan { start: 13, end: 22 },
        }
    );
    assert_eq!(error.to_string(), "free variable `free` in the term at 13..22");
    assert_eq!(
        stored(&installed, "<lam x . x, x>").unwrap_err(),
        DynamicReflectionError::FreeVariable {
            name: "x".to_string(),
            span: SourceSpan { start: 0, end: 14 },
        },
        "a name is free again after its binder's body ends"
    );
}

#[test]
fn a_hole_under_a_binder_is_refused_with_its_own_error() {
    let installed = installed();
    let text = |source: &str| RuntimeTemplatePiece::Text(source.to_string());
    let under = [text("lam x . mark("), RuntimeTemplatePiece::Hole(0), text(")")];
    let error = convert(&installed, &under, true).unwrap_err();
    assert_eq!(error, DynamicReflectionError::HoleUnderBinder(0));
    assert_eq!(error.to_string(), "hole 0 is under a binder");

    let beside = [text("<lam x . x, mark("), RuntimeTemplatePiece::Hole(0), text(")>")];
    let (term, _) = convert(&installed, &beside, true).expect("a hole outside every binder converts");
    assert_eq!(term.children[0], lam(bound(0)));
    let in_let_value = [text("let x = mark("), RuntimeTemplatePiece::Hole(0), text(") in x")];
    convert(&installed, &in_let_value, true).expect("the value of a let is not under its binder");
}

#[test]
fn a_term_with_no_variable_converts_the_same_with_and_without_the_table() {
    let installed = installed();
    for source in ["0", "mark(0)", "<mark(0), <0, mark(mark(0))>>"] {
        let pieces = [RuntimeTemplatePiece::Text(source.to_string())];
        let with = convert(&installed, &pieces, true).expect("converts");
        let without = convert(&installed, &pieces, false).expect("converts");
        assert_eq!(with, without, "{source}: the same term at the same charge");
    }
    let holed = [
        RuntimeTemplatePiece::Text("<mark(".to_string()),
        RuntimeTemplatePiece::Hole(0),
        RuntimeTemplatePiece::Text("), 0>".to_string()),
    ];
    assert_eq!(convert(&installed, &holed, true), convert(&installed, &holed, false));
}

#[test]
fn without_the_table_a_variable_is_refused_as_before() {
    let installed = installed();
    let pieces = [RuntimeTemplatePiece::Text("lam x . x".to_string())];
    assert_eq!(
        convert(&installed, &pieces, false).unwrap_err(),
        DynamicReflectionError::NativeVariablePublication
    );
}

#[test]
fn a_scope_that_names_no_slot_of_the_grammar_is_refused() {
    let installed = installed();
    let wrong = [BinderScope {
        constructor: "Lam".to_string(),
        binder: "x".to_string(),
        body: "nope".to_string(),
    }];
    assert!(matches!(
        BinderTable::new(&installed.core, &wrong),
        Err(DynamicReflectionError::UnknownBinderScope { .. })
    ));
    let none = BinderTable::new(&installed.core, &[]).expect("a table with no scope builds");
    let mut work = 0;
    let mut cancelled = || false;
    let mut budget = ReflectedCodecBudget::new(&mut work, 1_000_000, 1_000_000, &mut cancelled);
    let parses = installed
        .table
        .parse_template(
            &installed.grant.handle,
            &[RuntimeTemplatePiece::Text("lam x . x".to_string())],
            &[],
            Some(installed.proc_),
            &DefaultRuntimeHost,
            RuntimePolicy::default(),
            LanguageRight::Construct,
        )
        .unwrap();
    assert_eq!(
        dynamic_syntax_to_ground_term_with_binders(
            &parses[0].syntax,
            &installed.core,
            &BTreeMap::new(),
            &none,
            &mut budget
        ),
        Err(DynamicReflectionError::UnsupportedBinderShape("Lam".to_string())),
        "a binder with no declared body is not guessed"
    );
}
