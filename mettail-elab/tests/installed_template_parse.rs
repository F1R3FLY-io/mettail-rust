//! From Theory text to a parsed term template, with no node crate and without
//! the `languages` or `macros` crates.
//!
//! The path under test is the one a node takes for a foreign-language term:
//! elaborate a Theory, compile its parser image, install it in an
//! `InstalledLanguageTable` backed by prattail's WPDA factory, and parse a
//! template through the table. This file depends only on `mettail-elab`,
//! `mettail-grammar-core` and `prattail`.
//!
//!     cargo test -p mettail-elab --test installed_template_parse

use std::sync::Arc;

use mettail_grammar_core::{
    CategoryId, ConstructorId, DefaultRuntimeHost, DynamicValue, GrammarCoreV1,
    InstalledLanguageGrant, InstalledLanguageTable, InstalledParseError, LanguageRight,
    LanguageRights, RuntimeParser, RuntimePolicy, RuntimeSource, RuntimeSourceHead,
    RuntimeSourceKind, RuntimeSourcePayload, RuntimeTemplateHole, RuntimeTemplatePiece,
    WeightedParse,
};
use mettail_prattail::runtime_backend::{
    compile_parser_image, RUNTIME_COMPILER_ABI, RUNTIME_UNICODE_ABI,
};
use mettail_prattail::wpda_owned::backend::SharedWpdaRuntimeFactory;

/// The capability ABI string the install service in `rholang-runtime` names
/// `LANGUAGE_CAPABILITY_ABI_V1`. That crate depends on the node, so the string
/// is repeated here instead of imported.
const CAPABILITY_ABI: &str = "mettail-language-capability/1";

const MONOID: &str = r#"
Theory Monoid() {
  Types { Elem; }
  Exports { Elem; }
  Terms {
    One  . |- "1" : Elem;
    Mult . x:Elem, y:Elem |- "(" x "*" y ")" : Elem;
  }
  Equations {
    (Mult (Mult x y) z) == (Mult x (Mult y z));
    (Mult x (One)) == x;
    (Mult (One) x) == x;
  }
}
"#;

struct Installed {
    table: InstalledLanguageTable,
    grant: InstalledLanguageGrant,
    core: GrammarCoreV1,
    elem: CategoryId,
}

fn install_monoid() -> Installed {
    // 1. Theory text to an elaborated language.
    let language = mettail_elab::elaborate_theory_language(MONOID).expect("Monoid elaborates");
    // 2. The parser-only projection of the elaborated language.
    let core = language.grammar_core;
    let elem = core
        .categories
        .iter()
        .find(|category| category.name == "Elem")
        .expect("Elem is a category")
        .id;
    // 3. Compile the executable parser image from the grammar.
    let image = compile_parser_image(&core).expect("parser image compiles");
    // 4. A table whose runtime parsers are prattail's WPDA backend.
    let table = InstalledLanguageTable::with_runtime_factory(Arc::new(SharedWpdaRuntimeFactory));
    // 5. Install. The factory prepares its backend here, once.
    let grant = table
        .install_runtime(
            core.clone(),
            image,
            LanguageRights::from_rights([LanguageRight::Parse, LanguageRight::Construct]),
            RUNTIME_COMPILER_ABI,
            RUNTIME_UNICODE_ABI,
            CAPABILITY_ABI,
            [0; 32],
        )
        .expect("the language installs");
    Installed { table, grant, core, elem }
}

fn parse_template(
    installed: &Installed,
    pieces: &[RuntimeTemplatePiece],
    holes: &[RuntimeTemplateHole],
) -> Result<Vec<WeightedParse>, InstalledParseError> {
    // 6. The table authorises, lexes the template, runs the backend and filters
    //    readings whose hole categories are inconsistent.
    installed.table.parse_template(
        &installed.grant.handle,
        pieces,
        holes,
        Some(installed.elem),
        &DefaultRuntimeHost,
        RuntimePolicy::default(),
        LanguageRight::Construct,
    )
}

fn text(source: &str) -> RuntimeTemplatePiece {
    RuntimeTemplatePiece::Text(source.to_string())
}

/// Constructor labels in pre-order and the holes in left-to-right order.
///
/// The backend returns a parse as `DynamicValue::Source`: a handle on the
/// recognised tree (`RuntimeSource`), not an eagerly built `DynamicTerm`. The
/// tree is read here through its public nodes. A constructor application is a
/// `RuntimeSourceKind::Action` whose head is the constructor and whose term
/// arguments are child sources; a hole is a `Leaf` whose syntax is
/// `DynamicValue::TemplateHole`.
fn shape(core: &GrammarCoreV1, value: &DynamicValue) -> (Vec<String>, Vec<(u32, CategoryId)>) {
    struct Walk<'a> {
        core: &'a GrammarCoreV1,
        labels: Vec<String>,
        holes: Vec<(u32, CategoryId)>,
    }
    impl Walk<'_> {
        fn label(&mut self, constructor: ConstructorId) {
            let label = self
                .core
                .productions
                .iter()
                .find(|production| production.constructor == constructor)
                .map(|production| production.label.clone())
                .expect("every constructor in a parse has a production");
            self.labels.push(label);
        }

        fn value(&mut self, value: &DynamicValue) {
            match value {
                DynamicValue::Source { source, .. } => self.source(source),
                DynamicValue::Term(term) => {
                    self.label(term.constructor);
                    for field in &term.fields {
                        self.value(field);
                    }
                },
                DynamicValue::TemplateHole { id, category } => self.holes.push((*id, *category)),
                DynamicValue::Sequence(items) => {
                    for item in items {
                        self.value(item);
                    }
                },
                _ => {},
            }
        }

        fn source(&mut self, source: &RuntimeSource) {
            match &source.node().kind {
                RuntimeSourceKind::Action { head, arguments, .. } => {
                    if let RuntimeSourceHead::Constructor(constructor) = head {
                        self.label(*constructor);
                    }
                    for argument in arguments {
                        if let RuntimeSourcePayload::Term(child) = &argument.payload {
                            self.source(child);
                        }
                    }
                },
                RuntimeSourceKind::Leaf { syntax, .. } => self.value(syntax),
                RuntimeSourceKind::Collection { items, .. } => {
                    for item in items {
                        self.source(item);
                    }
                },
                _ => {},
            }
        }
    }
    let mut walk = Walk { core, labels: Vec::new(), holes: Vec::new() };
    walk.value(value);
    (walk.labels, walk.holes)
}

#[test]
fn a_template_with_no_hole_parses_to_the_term() {
    let installed = install_monoid();
    let parses = parse_template(&installed, &[text("(1 * (1 * 1))")], &[]).expect("parses");
    assert_eq!(parses.len(), 1, "the grammar is unambiguous");
    let (labels, holes) = shape(&installed.core, &parses[0].syntax);
    assert_eq!(labels, ["Mult", "One", "Mult", "One", "One"]);
    assert!(holes.is_empty());
    let root = parses[0].production.expect("the root is a constructor");
    assert_eq!(installed.core.productions[root.0 as usize].label, "Mult");
}

#[test]
fn a_template_with_one_hole_parses_with_the_hole_as_a_leaf() {
    let installed = install_monoid();
    let pieces = [text("("), RuntimeTemplatePiece::Hole(0), text(" * 1)")];
    let holes = [RuntimeTemplateHole { id: 0, category: Some(installed.elem) }];
    let parses = parse_template(&installed, &pieces, &holes).expect("parses");
    assert_eq!(parses.len(), 1);
    let (labels, found) = shape(&installed.core, &parses[0].syntax);
    assert_eq!(labels, ["Mult", "One"]);
    assert_eq!(found, [(0, installed.elem)]);
}

#[test]
fn an_untyped_hole_is_inferred_at_the_position_it_fills() {
    let installed = install_monoid();
    let pieces = [text("(1 * "), RuntimeTemplatePiece::Hole(0), text(")")];
    let holes = [RuntimeTemplateHole { id: 0, category: None }];
    let parses = parse_template(&installed, &pieces, &holes).expect("parses");
    assert_eq!(parses.len(), 1);
    let (labels, found) = shape(&installed.core, &parses[0].syntax);
    assert_eq!(labels, ["Mult", "One"]);
    assert_eq!(found, [(0, installed.elem)]);
}

#[test]
fn text_that_is_not_a_term_does_not_parse() {
    let installed = install_monoid();
    let outcome = parse_template(&installed, &[text("(1 * )")], &[]);
    assert!(
        matches!(&outcome, Err(_)) || matches!(&outcome, Ok(parses) if parses.is_empty()),
        "ill-formed text must not yield a parse: {outcome:?}"
    );
}

#[test]
fn a_declared_hole_that_does_not_occur_is_refused() {
    let installed = install_monoid();
    let holes = [RuntimeTemplateHole { id: 0, category: Some(installed.elem) }];
    let outcome = parse_template(&installed, &[text("1")], &holes);
    assert!(outcome.is_err(), "every declared hole must occur: {outcome:?}");
}

#[test]
fn the_right_named_for_the_operation_is_checked() {
    let installed = install_monoid();
    let outcome = installed.table.parse_template(
        &installed.grant.handle,
        &[text("1")],
        &[],
        Some(installed.elem),
        &DefaultRuntimeHost,
        RuntimePolicy::default(),
        LanguageRight::Match,
    );
    assert!(
        matches!(outcome, Err(InstalledParseError::Access(_))),
        "Match was not granted at install: {outcome:?}"
    );
}

/// The same parse with the steps the table performs written out: a
/// `RuntimeParser` over the grammar and image, `lexical_template_session`, and
/// the prepared backend taken from the installed language. The final
/// consistency filter is private to `grammar-core` and is not applied here.
#[test]
fn the_steps_inside_the_table_can_be_driven_directly() {
    let installed = install_monoid();
    let language = installed
        .table
        .authorize(&installed.grant.handle, LanguageRight::Parse)
        .expect("Parse was granted");
    let (admission, backend) = language
        .runtime_parser_context()
        .expect("a runtime-installed language has a backend");
    let host = DefaultRuntimeHost;
    let parser = RuntimeParser::new(
        admission.grammar(),
        admission.image(),
        RUNTIME_COMPILER_ABI,
        RUNTIME_UNICODE_ABI,
        &host,
    )
    .expect("the runtime parser is built from the admitted grammar and image");
    let pieces = [text("("), RuntimeTemplatePiece::Hole(0), text(" * 1)")];
    let holes = [RuntimeTemplateHole { id: 0, category: Some(installed.elem) }];
    let session = parser
        .lexical_template_session(&pieces, &holes)
        .expect("the template lexes");
    let parses = backend
        .parse(&session, Some(installed.elem), RuntimePolicy::default())
        .expect("the backend recognises the template");
    assert_eq!(parses.len(), 1);
    let (labels, found) = shape(&installed.core, &parses[0].syntax);
    assert_eq!(labels, ["Mult", "One"]);
    assert_eq!(found, [(0, installed.elem)]);
}
