//! The LALR(1) driver against the parser of today, on Monoid.
//!
//! The table is the one `mettail-lalr` writes by hand. For each template the
//! driver's term and the term of `parse_template` must give the same view
//! events and the same `GroundTerm`.
//!
//!     cargo test -p rholang-codegen --test lalr_driver_monoid

use std::collections::BTreeMap;
use std::sync::Arc;

use mettail_grammar_core::{
    CategoryId, DefaultRuntimeHost, DynamicValue, GrammarCoreV1, InstalledLanguageGrant,
    InstalledLanguageTable, LanguageRight, LanguageRights, RuntimePolicy, RuntimeSourceView,
    RuntimeSourceViewEvent, RuntimeSourceViewValue, RuntimeTemplateHole, RuntimeTemplatePiece,
    SourceSpan, TokenId, TokenPattern,
};
use mettail_lalr::monoid::{monoid_table, MonoidIds};
use mettail_lalr::{Lookahead, Table};
use mettail_lalr_driver::{parse_template, DriverError};
use mettail_prattail::runtime_backend::{
    compile_parser_image, RUNTIME_COMPILER_ABI, RUNTIME_UNICODE_ABI,
};
use mettail_prattail::wpda_owned::backend::SharedWpdaRuntimeFactory;
use mettail_rholang_codegen::{
    dynamic_syntax_to_ground_term_with_budget, GroundTerm, ReflectedCodecBudget,
};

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
    installed: InstalledLanguageTable,
    grant: InstalledLanguageGrant,
    core: GrammarCoreV1,
    ids: MonoidIds,
    table: Table,
}

fn install() -> Installed {
    let language = mettail_elab::elaborate_theory_language(MONOID).expect("the theory elaborates");
    let core = language.grammar_core;
    let elem = core
        .categories
        .iter()
        .find(|category| category.name == "Elem")
        .expect("Elem is a category")
        .id;
    let production = |label: &str| {
        core.productions
            .iter()
            .find(|production| production.label == label)
            .unwrap_or_else(|| panic!("{label} is a production"))
            .id
    };
    let token = |text: &str| -> TokenId {
        core.tokens
            .iter()
            .find(|token| token.pattern == TokenPattern::Literal(text.to_string()))
            .unwrap_or_else(|| panic!("{text:?} is a literal token"))
            .id
    };
    let ids = MonoidIds {
        elem,
        one: production("One"),
        mult: production("Mult"),
        one_token: token("1"),
        open: token("("),
        star: token("*"),
        close: token(")"),
    };
    let image = compile_parser_image(&core).expect("parser image compiles");
    let installed =
        InstalledLanguageTable::with_runtime_factory(Arc::new(SharedWpdaRuntimeFactory));
    let grant = installed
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
    let table = monoid_table(ids);
    assert_eq!(table.check(), Ok(()));
    Installed { installed, grant, core, ids, table }
}

/// `"(${0}*1)"` to pieces; `${n}` is hole n.
fn pieces(template: &str) -> Vec<RuntimeTemplatePiece> {
    let mut pieces = Vec::new();
    let mut rest = template;
    while let Some(open) = rest.find("${") {
        if open > 0 {
            pieces.push(RuntimeTemplatePiece::Text(rest[..open].to_string()));
        }
        let close = rest[open..].find('}').expect("a hole closes") + open;
        pieces.push(RuntimeTemplatePiece::Hole(rest[open + 2..close].parse().expect("a number")));
        rest = &rest[close + 1..];
    }
    if !rest.is_empty() {
        pieces.push(RuntimeTemplatePiece::Text(rest.to_string()));
    }
    pieces
}

fn holes(count: u32, sort: Option<CategoryId>) -> Vec<RuntimeTemplateHole> {
    (0..count).map(|id| RuntimeTemplateHole { id, category: sort }).collect()
}

fn today(installed: &Installed, template: &str, holes: &[RuntimeTemplateHole]) -> DynamicValue {
    let mut parses = installed
        .installed
        .parse_template(
            &installed.grant.handle,
            &pieces(template),
            holes,
            Some(installed.ids.elem),
            &DefaultRuntimeHost,
            RuntimePolicy::default(),
            LanguageRight::Construct,
        )
        .expect("the template parses today");
    assert_eq!(parses.len(), 1, "one parse of {template}");
    parses.remove(0).syntax
}

fn driven(
    installed: &Installed,
    template: &str,
    holes: &[RuntimeTemplateHole],
) -> Result<DynamicValue, DriverError> {
    parse_template(&installed.table, &installed.core, installed.ids.elem, &pieces(template), holes)
        .map(|parsed| parsed.term)
}

fn events(value: &DynamicValue) -> Vec<String> {
    let mut view = match value {
        DynamicValue::Source { source, projection } => source.view(*projection),
        other => RuntimeSourceView::dynamic(other),
    };
    let mut events = Vec::new();
    loop {
        match view.try_next_raw(&mut |_| Ok::<(), ()>(())).expect("the view reads") {
            None => return events,
            Some(RuntimeSourceViewEvent::End) => events.push("end".to_string()),
            Some(RuntimeSourceViewEvent::Value(value)) => events.push(match value {
                RuntimeSourceViewValue::Term { category, head, span, fields, .. } => {
                    format!("term {category:?} {head:?} {}..{} {fields}", span.start, span.end)
                },
                RuntimeSourceViewValue::Scalar(DynamicValue::TemplateHole { id, category }) => {
                    format!("hole {id} {category:?}")
                },
                other => format!("other {other:?}"),
            }),
        }
    }
}

fn ground(installed: &Installed, value: &DynamicValue, holes: u32) -> GroundTerm {
    let names: BTreeMap<u32, String> = (0..holes).map(|id| (id, format!("h{id}"))).collect();
    let mut work = 0;
    let mut cancelled = || false;
    let mut budget = ReflectedCodecBudget::new(&mut work, 1_000_000, 1_000_000, &mut cancelled);
    dynamic_syntax_to_ground_term_with_budget(value, &installed.core, &names, &mut budget)
        .expect("the term converts to a ground term")
}

fn agree(installed: &Installed, template: &str, count: u32, sort: Option<CategoryId>) {
    let holes = holes(count, sort);
    let old = today(installed, template, &holes);
    let new = driven(installed, template, &holes)
        .unwrap_or_else(|error| panic!("the driver parses {template}: {error:?}"));
    assert_eq!(events(&new), events(&old), "the events of {template}");
    assert_eq!(
        ground(installed, &new, count),
        ground(installed, &old, count),
        "the ground term of {template}"
    );
}

#[test]
fn the_driver_gives_the_events_and_the_ground_term_of_todays_parser() {
    let installed = install();
    for template in ["1", "(1*1)", "(1*(1*1))", "((1*1)*1)", " ( 1 * ( 1*1 ) ) ", "((1*1)*(1*1))"] {
        agree(&installed, template, 0, None);
    }
    let events = events(&driven(&installed, "(1*1)", &[]).expect("parses"));
    assert_eq!(events.len(), 6, "a term, two fields and three ends: {events:?}");
}

#[test]
fn holes_of_a_written_sort_agree() {
    let installed = install();
    let elem = Some(installed.ids.elem);
    agree(&installed, "${0}", 1, elem);
    agree(&installed, "(${0}*1)", 1, elem);
    agree(&installed, "(1*${0})", 1, elem);
    agree(&installed, "(${0}*(${1}*${0}))", 2, elem);
    agree(&installed, "( ${0} * ${1} )", 2, elem);
    agree(&installed, " ( ( ${0} * 1 ) * ( 1 * ${1} ) ) ", 2, elem);
    agree(&installed, "((${0}*1 )  *${1}  )  ", 2, elem);
}

#[test]
fn holes_with_no_written_sort_take_the_one_sort_the_state_allows() {
    let installed = install();
    agree(&installed, "(${0}*1)", 1, None);
    agree(&installed, "(${0}*${1})", 2, None);
}

#[test]
fn a_syntax_error_names_the_place_and_what_was_expected() {
    let installed = install();
    let ids = installed.ids;
    assert_eq!(
        driven(&installed, "(1 1)", &[]),
        Err(DriverError::Syntax {
            at: SourceSpan { start: 3, end: 4 },
            expected: {
                let mut expected = vec![
                    Lookahead::Token(ids.star),
                    Lookahead::Token(ids.close),
                    Lookahead::End,
                ];
                expected.sort();
                expected
            },
        })
    );
    assert!(matches!(
        driven(&installed, "(1*1", &[]),
        Err(DriverError::Syntax { at: SourceSpan { start: 4, end: 4 }, .. })
    ));
    assert!(matches!(
        driven(&installed, "(1*1) 1", &[]),
        Err(DriverError::Syntax { at: SourceSpan { start: 6, end: 7 }, .. })
    ));
    assert_eq!(driven(&installed, "(1+1)", &[]), Err(DriverError::NoToken { at: 2 }));
    assert_eq!(
        driven(&installed, "(${0}*1)", &[]),
        Err(DriverError::UndeclaredHole { id: 0 })
    );
    assert!(matches!(
        driven(&installed, "(1 ${0})", &holes(1, Some(ids.elem))),
        Err(DriverError::Syntax { at: SourceSpan { start: 3, end: 4 }, .. })
    ));
}
