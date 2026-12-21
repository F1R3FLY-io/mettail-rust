//! The LALR(1) driver against the parser of today, on every theory that
//! `mettail_lalr::build` admits.
//!
//! For each template the driver's term and each term of `parse_template`
//! must give the same view events and the same `GroundTerm`.
//!
//!     cargo test -p rholang-codegen --test lalr_driver_theories

use std::collections::BTreeMap;
use std::sync::Arc;

use mettail_grammar_core::{
    CategoryId, DefaultRuntimeHost, DynamicValue, GrammarCoreV1, InstalledLanguageGrant,
    InstalledLanguageTable, LanguageRight, LanguageRights, LexicalEdge, RuntimeParser,
    RuntimePolicy, RuntimeSourceView, RuntimeSourceViewEvent, RuntimeSourceViewValue,
    RuntimeTemplateHole, RuntimeTemplatePiece,
};
use mettail_lalr::Table;
use mettail_lalr_driver::{
    lex, parse_template, DriverError, ScalarKind, LexemeKind, Lexer, Parse, Stopped,
};
use mettail_prattail::runtime_backend::{
    compile_parser_image, RUNTIME_COMPILER_ABI, RUNTIME_UNICODE_ABI,
};
use mettail_prattail::wpda_owned::backend::SharedWpdaRuntimeFactory;
use mettail_rholang_codegen::{
    dynamic_syntax_to_ground_term_with_binders, BinderScope, BinderTable, GroundTerm,
    ReflectedCodecBudget,
};

const CAPABILITY_ABI: &str = "mettail-language-capability/1";

const MONOID: &str = r#"Theory Monoid() { Types { Elem; } Exports { Elem; } Terms {
    One  . |- "1" : Elem;
    Mult . x:Elem, y:Elem |- "(" x "*" y ")" : Elem; } }"#;
const LAMBDA: &str = r#"Theory Lambda() { Types { Term; } Exports { Term; } Terms {
    Lam . ^x.b:[Term -> Term] |- "(" "lam" x "." b ")" : Term;
    App . f:Term, a:Term |- "(" f a ")" : Term; } }"#;
const REGEX: &str = include_str!("../../lalr/tests/theories/regex_nullable.theory");
const SYSTEM_F: &str = include_str!("../../lalr/tests/theories/juxtaposition_system_f.theory");
const OVERLOADED: &str = include_str!("../../lalr/tests/theories/overloaded.theory");
const WITHHELD: &str = include_str!("../../lalr/tests/theories/withheld.theory");
const UNDECLARED: &str = "fun arg : Term;";
const WORDS: [&str; 10] = ["c1", "c3", "c4", "c9", "c10", "c39", "c40", "c99", "c100", "c399"];

fn system_f_declared() -> String {
    assert!(SYSTEM_F.contains(UNDECLARED));
    SYSTEM_F.replace(UNDECLARED, "fun arg : Term left prefix(20);")
}

fn words(binder: bool) -> String {
    let constants: String = WORDS
        .iter()
        .map(|word| format!("    K{} . |- \"{word}\" : Elem;\n", &word[1..]))
        .collect();
    let lam = if binder {
        "    Lam . ^x.b:[Elem -> Elem] |- \"(\" \"lam\" x \".\" b \")\" : Elem;\n"
    } else {
        ""
    };
    format!(
        "Theory Words() {{ Types {{ Elem; }} Exports {{ Elem; }} Terms {{\n{constants}{lam}    \
         Pair . x:Elem, y:Elem |- \"(\" x y \")\" : Elem; }} }}"
    )
}

struct Installed {
    installed: InstalledLanguageTable,
    grant: InstalledLanguageGrant,
    core: GrammarCoreV1,
    table: Table,
    binders: BinderTable,
}

fn install(source: &str, scopes: &[(&str, &str, &str)]) -> Installed {
    let language = mettail_elab::elaborate_theory_language(source)
        .unwrap_or_else(|diagnostic| panic!("the theory elaborates: {diagnostic}"));
    let core = language.grammar_core;
    let table = mettail_lalr::build(&core)
        .unwrap_or_else(|refusal| panic!("the table is built: {refusal}"))
        .table;
    assert_eq!(table.check(), Ok(()));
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
    let scopes: Vec<BinderScope> = scopes
        .iter()
        .map(|(constructor, binder, body)| BinderScope {
            constructor: constructor.to_string(),
            binder: binder.to_string(),
            body: body.to_string(),
        })
        .collect();
    let binders = BinderTable::new(&core, &scopes).expect("the binders are placed");
    Installed { installed, grant, core, table, binders }
}

fn sort(core: &GrammarCoreV1, name: &str) -> CategoryId {
    core.categories
        .iter()
        .find(|category| category.name == name)
        .unwrap_or_else(|| panic!("no sort {name}"))
        .id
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

fn today(
    installed: &Installed,
    at: CategoryId,
    template: &str,
    holes: &[RuntimeTemplateHole],
) -> Result<Vec<DynamicValue>, String> {
    installed
        .installed
        .parse_template(
            &installed.grant.handle,
            &pieces(template),
            holes,
            Some(at),
            &DefaultRuntimeHost,
            RuntimePolicy::default(),
            LanguageRight::Construct,
        )
        .map(|parses| parses.into_iter().map(|parse| parse.syntax).collect())
        .map_err(|error| format!("{error:?}"))
}

fn driven(
    installed: &Installed,
    at: CategoryId,
    template: &str,
    holes: &[RuntimeTemplateHole],
) -> Result<DynamicValue, DriverError> {
    parse_template(&installed.table, &installed.core, at, &pieces(template), holes)
        .map(|parsed| parsed.term)
}

/// What the driver gives for the scalars written in a template: the kind
/// and the text of each.
fn written(installed: &Installed, at: CategoryId, template: &str) -> Vec<(ScalarKind, String)> {
    parse_template(&installed.table, &installed.core, at, &pieces(template), &[])
        .expect("the driver parses")
        .literals
        .into_iter()
        .map(|literal| (literal.kind, literal.written))
        .collect()
}

fn events(value: &DynamicValue) -> Vec<String> {
    let mut view = match value {
        DynamicValue::Source { source, projection } => source.view(*projection),
        other => RuntimeSourceView::dynamic(other),
    };
    let mut names: Vec<String> = Vec::new();
    let mut number = |id: String| match names.iter().position(|known| *known == id) {
        Some(index) => index,
        None => {
            names.push(id);
            names.len() - 1
        },
    };
    let mut events = Vec::new();
    loop {
        match view
            .try_next_raw(&mut |_| Ok::<(), ()>(()))
            .expect("the view reads")
        {
            None => return events,
            Some(RuntimeSourceViewEvent::End) => events.push("end".to_string()),
            Some(RuntimeSourceViewEvent::Value(value)) => events.push(match value {
                RuntimeSourceViewValue::Term { category, head, span, fields, .. } => {
                    format!("term {category:?} {head:?} {}..{} {fields}", span.start, span.end)
                },
                RuntimeSourceViewValue::Scalar(DynamicValue::TemplateHole { id, category }) => {
                    format!("hole {id} {category:?}")
                },
                RuntimeSourceViewValue::FreeVariable { category, variable } => format!(
                    "free {category:?} {:?} #{}",
                    variable.pretty_name,
                    number(format!("{:?}", variable.unique_id))
                ),
                other => format!("other {other:?}"),
            }),
        }
    }
}

fn ground(installed: &Installed, value: &DynamicValue, holes: u32) -> Result<GroundTerm, String> {
    let names: BTreeMap<u32, String> = (0..holes + 8).map(|id| (id, format!("h{id}"))).collect();
    let mut work = 0;
    let mut cancelled = || false;
    let mut budget = ReflectedCodecBudget::new(&mut work, 1_000_000, 1_000_000, &mut cancelled);
    dynamic_syntax_to_ground_term_with_binders(
        value,
        &installed.core,
        &names,
        &installed.binders,
        &mut budget,
    )
    .map_err(|error| format!("{error:?}"))
}

type Case = (&'static str, &'static [Option<&'static str>]);

/// One line that says what each parser did with a template.
///
/// `today n` is the number of parses of today's parser and `ground m` the
/// number of them that convert to a ground term. `events` and `ground` at the
/// end compare the driver's term with the parses of today's parser: `all`,
/// `some` or `none` of them are equal.
fn outcome(installed: &Installed, at: &str, case: &Case) -> String {
    let (template, sorts) = case;
    let at = sort(&installed.core, at);
    let holes: Vec<RuntimeTemplateHole> = sorts
        .iter()
        .enumerate()
        .map(|(id, name)| RuntimeTemplateHole {
            id: id as u32,
            category: name.map(|name| sort(&installed.core, name)),
        })
        .collect();
    let count = holes.len() as u32;
    let old = today(installed, at, template, &holes);
    let new = driven(installed, at, template, &holes);
    let share = |equal: usize, of: usize| match (equal, of) {
        (_, 0) => "-",
        (0, _) => "none",
        (equal, of) if equal == of => "all",
        _ => "some",
    };
    let old_text = match &old {
        Err(_) => "today refuses".to_string(),
        Ok(parses) => {
            let converted = parses
                .iter()
                .filter(|parse| ground(installed, parse, count).is_ok())
                .count();
            format!("today {} ground {converted}", parses.len())
        },
    };
    let new_text = match &new {
        Err(error) => {
            let text = format!("{error:?}");
            format!("driver refuses {}", text.split([' ', '{', '(']).next().unwrap_or(""))
        },
        Ok(value) => match ground(installed, value, count) {
            Ok(_) => "driver ground".to_string(),
            Err(error) => {
                format!("driver no ground {}", error.split([' ', '{', '(']).next().unwrap_or(""))
            },
        },
    };
    let compared = match (&old, &new) {
        (Ok(parses), Ok(value)) => {
            let events_equal = parses
                .iter()
                .filter(|parse| events(parse) == events(value))
                .count();
            let converting: Vec<GroundTerm> = parses
                .iter()
                .filter_map(|parse| ground(installed, parse, count).ok())
                .collect();
            let ground_equal = match ground(installed, value, count) {
                Ok(term) => converting.iter().filter(|old| **old == term).count(),
                Err(_) => 0,
            };
            format!(
                "; events {}; ground {}",
                share(events_equal, parses.len()),
                share(ground_equal, converting.len())
            )
        },
        _ => String::new(),
    };
    format!("{template} => {old_text}; {new_text}{compared}")
}

fn outcomes(source: &str, scopes: &[(&str, &str, &str)], at: &str, cases: &[Case]) -> Vec<String> {
    let installed = install(source, scopes);
    cases
        .iter()
        .map(|case| outcome(&installed, at, case))
        .collect()
}

const NONE: &[Option<&str>] = &[];

type Group = (
    &'static str,
    String,
    Vec<(&'static str, &'static str, &'static str)>,
    &'static str,
    Vec<Case>,
);

fn groups() -> Vec<Group> {
    vec![
        (
            "Monoid",
            MONOID.to_string(),
            vec![],
            "Elem",
            vec![
                ("1", NONE),
                ("(1*1)", NONE),
                ("((1*1)*1)", NONE),
                (" ( 1 * ( 1 * 1 ) ) ", NONE),
                ("(${0}*1)", &[None]),
                ("(${0}*${0})", &[Some("Elem")]),
                ("(1*1", NONE),
                ("11", NONE),
            ],
        ),
        (
            "Lambda",
            LAMBDA.to_string(),
            vec![("Lam", "x", "b")],
            "Term",
            vec![
                ("(lam x.x)", NONE),
                ("(lam x.(lam x.x))", NONE),
                ("(lam x.(lam y.(x y)))", NONE),
                ("(lam f.(lam x.(f (f x))))", NONE),
                (" ( lam x . x ) ", NONE),
                ("(lam x.${0})", &[None]),
                ("x", NONE),
                ("(lam lam.lam)", NONE),
                ("(lam x.y)", NONE),
                ("(lamx.x)", NONE),
                ("(lam x1.x1)", NONE),
            ],
        ),
        (
            "Regex",
            REGEX.to_string(),
            vec![],
            "Pattern",
            vec![
                (".", NONE),
                (".*", NONE),
                (". .", NONE),
                (". | .", NONE),
                (".|. .", NONE),
                (". . | .", NONE),
                ("()?", NONE),
                ("(?!)", NONE),
                (".*?", NONE),
                (". * | ()", NONE),
                ("\"a\"", NONE),
                ("\"a\" | \"b\" .", NONE),
                ("\"a", NONE),
                ("${0} *", &[None]),
                ("${0} *", &[Some("Pattern")]),
                ("${0} *", &[Some("Scalar")]),
                ("${0} | ${1} ${0}", &[Some("Pattern"), Some("Pattern")]),
            ],
        ),
        (
            "Regex",
            REGEX.to_string(),
            vec![],
            "Computation",
            vec![
                ("nullable(.)", NONE),
                ("nEval(. , nNil)", NONE),
                ("nReturn(yes, nAltRight(no, nNil))", NONE),
                ("doneBool(yes)", NONE),
                ("nullableCore(nullable(.*))", NONE),
                ("doneBool(true)", NONE),
                ("doneBool(false)", NONE),
                ("doneBool(truey)", NONE),
                ("nEval(${0}, ${1})", &[Some("Pattern"), Some("NFrames")]),
                ("forkYes", NONE),
            ],
        ),
        (
            "SystemF",
            system_f_declared(),
            vec![("Lam", "x", "body")],
            "Term",
            vec![
                ("k", NONE),
                ("k y", NONE),
                ("k y k", NONE),
                ("(lam x.x k)", NONE),
                ("(lam x.x) k", NONE),
                ("(lam x.(lam y.x y)) k y", NONE),
                ("(lam x.(lam z.x z)) k y", NONE),
                ("k ${0}", &[None]),
                ("(lam x.x x)", NONE),
                ("unit", NONE),
            ],
        ),
        (
            "Overloaded",
            OVERLOADED.to_string(),
            vec![],
            "Box",
            vec![
                ("box(l)", NONE),
                ("box(r)", NONE),
                ("box ( l )", NONE),
                ("box(${0})", &[None]),
                ("box(${0})", &[Some("Left")]),
                ("box(x)", NONE),
            ],
        ),
        (
            "Withheld",
            WITHHELD.to_string(),
            vec![],
            "Proc",
            vec![
                ("stop", NONE),
                ("go", NONE),
                ("wrap(go)", NONE),
                ("wrap(wrap(stop))", NONE),
                ("wrap(${0})", &[None]),
                ("wrap(gone)", NONE),
            ],
        ),
        (
            "Words",
            words(false),
            vec![],
            "Elem",
            vec![
                ("c1", NONE),
                ("c3", NONE),
                ("c4", NONE),
                ("c9", NONE),
                ("c10", NONE),
                ("c39", NONE),
                ("c40", NONE),
                ("c99", NONE),
                ("c100", NONE),
                ("c399", NONE),
                ("(c1 c10)", NONE),
                ("(c10 c1)", NONE),
                ("(c39 c399)", NONE),
                ("(c4 c40)", NONE),
                ("(c99 c9)", NONE),
                ("(c100 c1)", NONE),
                ("(c1c3)", NONE),
                ("(c10c399)", NONE),
                ("c2", NONE),
                ("c1000", NONE),
                ("(c1 0)", NONE),
            ],
        ),
        (
            "WordsLam",
            words(true),
            vec![("Lam", "x", "b")],
            "Elem",
            vec![
                ("c1", NONE),
                ("c3", NONE),
                ("c4", NONE),
                ("c9", NONE),
                ("c10", NONE),
                ("c39", NONE),
                ("c40", NONE),
                ("c99", NONE),
                ("c100", NONE),
                ("c399", NONE),
                ("(c1 c10)", NONE),
                ("(c39 c399)", NONE),
                ("(c1c3)", NONE),
                ("c2", NONE),
                ("c1000", NONE),
                ("(lam c2.c2)", NONE),
                ("(lam c1.c1)", NONE),
                ("(lam c11.(c11 c1))", NONE),
                ("(lam c1000.(c1000 c100))", NONE),
                ("(lam x.(c10 x))", NONE),
            ],
        ),
    ]
}

fn expected() -> Vec<(&'static str, &'static str, Vec<&'static str>)> {
    vec![
        ("Monoid", "Elem", vec![
            "1 => today 1 ground 1; driver ground; events all; ground all",
            "(1*1) => today 1 ground 1; driver ground; events all; ground all",
            "((1*1)*1) => today 1 ground 1; driver ground; events all; ground all",
            " ( 1 * ( 1 * 1 ) )  => today 1 ground 1; driver ground; events all; ground all",
            "(${0}*1) => today 1 ground 1; driver ground; events all; ground all",
            "(${0}*${0}) => today 1 ground 1; driver ground; events all; ground all",
            "(1*1 => today refuses; driver refuses Syntax",
            "11 => today refuses; driver refuses Syntax",
        ]),
        ("Lambda", "Term", vec![
            "(lam x.x) => today 1 ground 1; driver ground; events all; ground all",
            "(lam x.(lam x.x)) => today 1 ground 1; driver ground; events all; ground all",
            "(lam x.(lam y.(x y))) => today 1 ground 1; driver ground; events all; ground all",
            "(lam f.(lam x.(f (f x)))) => today 1 ground 1; driver ground; events all; ground all",
            " ( lam x . x )  => today 1 ground 1; driver ground; events all; ground all",
            "(lam x.${0}) => today 1 ground 0; driver no ground HoleUnderBinder; events all; ground -",
            "x => today 1 ground 0; driver no ground FreeVariable; events all; ground -",
            "(lam lam.lam) => today 1 ground 1; driver refuses Syntax",
            "(lam x.y) => today 1 ground 0; driver no ground FreeVariable; events all; ground -",
            "(lamx.x) => today refuses; driver refuses Syntax",
            "(lam x1.x1) => today 1 ground 1; driver ground; events all; ground all",
        ]),
        ("Regex", "Pattern", vec![
            ". => today 1 ground 1; driver ground; events all; ground all",
            ".* => today 1 ground 1; driver ground; events all; ground all",
            ". . => today 1 ground 1; driver ground; events all; ground all",
            ". | . => today 1 ground 1; driver ground; events all; ground all",
            ".|. . => today 1 ground 1; driver ground; events all; ground all",
            ". . | . => today 1 ground 1; driver ground; events all; ground all",
            "()? => today 1 ground 1; driver ground; events all; ground all",
            "(?!) => today 1 ground 1; driver ground; events all; ground all",
            ".*? => today refuses; driver ground",
            ". * | () => today 1 ground 1; driver ground; events all; ground all",
            "\"a\" => today refuses; driver ground",
            "\"a\" | \"b\" . => today refuses; driver ground",
            "\"a => today refuses; driver refuses NoToken",
            "${0} * => today 3 ground 3; driver refuses HoleSort",
            "${0} * => today 1 ground 1; driver ground; events all; ground all",
            "${0} * => today 2 ground 2; driver ground; events all; ground all",
            "${0} | ${1} ${0} => today 1 ground 1; driver ground; events all; ground all",
        ]),
        ("Regex", "Computation", vec![
            "nullable(.) => today 1 ground 1; driver ground; events all; ground all",
            "nEval(. , nNil) => today 1 ground 1; driver ground; events all; ground all",
            "nReturn(yes, nAltRight(no, nNil)) => today 1 ground 1; driver ground; events all; ground all",
            "doneBool(yes) => today 1 ground 1; driver ground; events all; ground all",
            "nullableCore(nullable(.*)) => today 1 ground 1; driver ground; events all; ground all",
            "doneBool(true) => today 1 ground 1; driver ground; events none; ground none",
            "doneBool(false) => today 1 ground 1; driver ground; events none; ground none",
            "doneBool(truey) => today refuses; driver refuses Syntax",
            "nEval(${0}, ${1}) => today 1 ground 1; driver ground; events all; ground all",
            "forkYes => today 1 ground 1; driver ground; events all; ground all",
        ]),
        ("SystemF", "Term", vec![
            "k => today 1 ground 1; driver ground; events all; ground all",
            "k y => today 1 ground 1; driver ground; events all; ground all",
            "k y k => today 1 ground 1; driver ground; events all; ground all",
            "(lam x.x k) => today 1 ground 1; driver ground; events all; ground all",
            "(lam x.x) k => today 1 ground 1; driver ground; events all; ground all",
            "(lam x.(lam y.x y)) k y => today 1 ground 1; driver refuses Syntax",
            "(lam x.(lam z.x z)) k y => today 1 ground 1; driver ground; events all; ground all",
            "k ${0} => today 4 ground 4; driver ground; events all; ground all",
            "(lam x.x x) => today 1 ground 1; driver ground; events all; ground all",
            "unit => today 1 ground 0; driver refuses Syntax",
        ]),
        ("Overloaded", "Box", vec![
            "box(l) => today 2 ground 1; driver ground; events some; ground all",
            "box(r) => today 2 ground 1; driver ground; events some; ground all",
            "box ( l ) => today 2 ground 1; driver ground; events some; ground all",
            "box(${0}) => today 2 ground 2; driver refuses HoleSort",
            "box(${0}) => today 1 ground 1; driver ground; events all; ground all",
            "box(x) => today 2 ground 0; driver refuses Syntax",
        ]),
        ("Withheld", "Proc", vec![
            "stop => today 1 ground 1; driver ground; events all; ground all",
            "go => today 1 ground 1; driver ground; events all; ground all",
            "wrap(go) => today 1 ground 1; driver ground; events all; ground all",
            "wrap(wrap(stop)) => today 1 ground 1; driver ground; events all; ground all",
            "wrap(${0}) => today 1 ground 1; driver ground; events all; ground all",
            "wrap(gone) => today 1 ground 0; driver refuses Syntax",
        ]),
        ("Words", "Elem", vec![
            "c1 => today 1 ground 1; driver ground; events all; ground all",
            "c3 => today 1 ground 1; driver ground; events all; ground all",
            "c4 => today 1 ground 1; driver ground; events all; ground all",
            "c9 => today 1 ground 1; driver ground; events all; ground all",
            "c10 => today 2 ground 1; driver ground; events some; ground all",
            "c39 => today 2 ground 1; driver ground; events some; ground all",
            "c40 => today 2 ground 1; driver ground; events some; ground all",
            "c99 => today 2 ground 1; driver ground; events some; ground all",
            "c100 => today 2 ground 1; driver ground; events some; ground all",
            "c399 => today 2 ground 1; driver ground; events some; ground all",
            "(c1 c10) => today 2 ground 1; driver ground; events some; ground all",
            "(c10 c1) => today 2 ground 1; driver ground; events some; ground all",
            "(c39 c399) => today 4 ground 1; driver ground; events some; ground all",
            "(c4 c40) => today 2 ground 1; driver ground; events some; ground all",
            "(c99 c9) => today 2 ground 1; driver ground; events some; ground all",
            "(c100 c1) => today 2 ground 1; driver ground; events some; ground all",
            "(c1c3) => today 2 ground 1; driver refuses Syntax",
            "(c10c399) => today 3 ground 1; driver refuses Syntax",
            "c2 => today 1 ground 0; driver refuses Syntax",
            "c1000 => today 1 ground 0; driver refuses Syntax",
            "(c1 0) => today refuses; driver refuses NoToken",
        ]),
        ("WordsLam", "Elem", vec![
            "c1 => today 1 ground 1; driver ground; events all; ground all",
            "c3 => today 1 ground 1; driver ground; events all; ground all",
            "c4 => today 1 ground 1; driver ground; events all; ground all",
            "c9 => today 1 ground 1; driver ground; events all; ground all",
            "c10 => today 2 ground 1; driver ground; events some; ground all",
            "c39 => today 2 ground 1; driver ground; events some; ground all",
            "c40 => today 2 ground 1; driver ground; events some; ground all",
            "c99 => today 2 ground 1; driver ground; events some; ground all",
            "c100 => today 2 ground 1; driver ground; events some; ground all",
            "c399 => today 2 ground 1; driver ground; events some; ground all",
            "(c1 c10) => today 2 ground 1; driver ground; events some; ground all",
            "(c39 c399) => today 4 ground 1; driver ground; events some; ground all",
            "(c1c3) => today 2 ground 1; driver refuses Syntax",
            "c2 => today 1 ground 0; driver no ground FreeVariable; events all; ground -",
            "c1000 => today 1 ground 0; driver no ground FreeVariable; events all; ground -",
            "(lam c2.c2) => today 1 ground 1; driver ground; events all; ground all",
            "(lam c1.c1) => today 1 ground 1; driver refuses Syntax",
            "(lam c11.(c11 c1)) => today 1 ground 1; driver ground; events all; ground all",
            "(lam c1000.(c1000 c100)) => today 2 ground 1; driver ground; events some; ground all",
            "(lam x.(c10 x)) => today 2 ground 1; driver ground; events some; ground all",
        ]),
    ]
}

fn check(name: &str, at: &str) {
    let (_, source, scopes, _, cases) = groups()
        .into_iter()
        .find(|group| group.0 == name && group.3 == at)
        .expect("the group is listed");
    let (_, _, expected) = expected()
        .into_iter()
        .find(|group| group.0 == name && group.1 == at)
        .expect("the group has its outcomes");
    assert_eq!(outcomes(&source, &scopes, at, &cases), expected);
}

#[test]
fn monoid() {
    check("Monoid", "Elem");
}

#[test]
fn lambda() {
    check("Lambda", "Term");
}

#[test]
fn the_regex_excerpt_at_patterns() {
    check("Regex", "Pattern");
}

#[test]
fn the_regex_excerpt_at_computations() {
    check("Regex", "Computation");
}

#[test]
fn system_f_with_app_declared() {
    check("SystemF", "Term");
}

#[test]
fn overloaded() {
    check("Overloaded", "Box");
}

#[test]
fn withheld() {
    check("Withheld", "Proc");
}

#[test]
fn keywords_that_begin_one_another() {
    check("Words", "Elem");
}

#[test]
fn keywords_beside_variables() {
    check("WordsLam", "Elem");
}

/// Runs a template as a fork would: at each choice, one branch a sort, in
/// the order the choice gives them. One line a branch: the sorts chosen,
/// how it ended, and its shifts and reductions.
fn branches(installed: &Installed, at: &str, case: &Case) -> Vec<String> {
    let (template, sorts) = case;
    let at = sort(&installed.core, at);
    let holes: Vec<RuntimeTemplateHole> = sorts
        .iter()
        .enumerate()
        .map(|(id, name)| RuntimeTemplateHole {
            id: id as u32,
            category: name.map(|name| sort(&installed.core, name)),
        })
        .collect();
    let count = holes.len() as u32;
    let pieces = pieces(template);
    let lexer = Lexer::new(&installed.table, &installed.core, &pieces, &holes).expect("a lexer");
    let name = |sort: CategoryId| {
        installed
            .core
            .categories
            .iter()
            .find(|category| category.id == sort)
            .map_or_else(|| format!("{sort:?}"), |category| category.name.clone())
    };
    let old: Vec<GroundTerm> = today(installed, at, template, &holes)
        .map(|parses| {
            parses
                .iter()
                .filter_map(|parse| ground(installed, parse, count).ok())
                .collect()
        })
        .unwrap_or_default();
    let first = Parse::new(&installed.table, &installed.core, &lexer, at)
        .expect("the sort has a start state");
    let mut open = vec![(first, Vec::<String>::new())];
    let mut lines = Vec::new();
    while let Some((mut parse, chosen)) = open.pop() {
        let stopped = parse.step_to_choice();
        let counts = format!("shifts {} reductions {}", parse.shifts(), parse.reductions());
        let path = format!("[{}]", chosen.join(", "));
        match stopped {
            Stopped::Choice { hole, sorts, .. } => {
                assert!(sorts.windows(2).all(|pair| pair[0] < pair[1]), "sorts are in order");
                for sort in sorts.iter().rev() {
                    let mut branch = parse.clone();
                    branch.choose(*sort).expect("an offered sort is taken");
                    let mut chosen = chosen.clone();
                    chosen.push(match hole {
                        Some(id) => format!("hole {id} as {}", name(*sort)),
                        None => format!("literal as {}", name(*sort)),
                    });
                    open.push((branch, chosen));
                }
            },
            Stopped::Refused(error) => {
                let text = format!("{error:?}");
                let kind = text.split([' ', '{', '(']).next().unwrap_or("");
                lines.push(format!("{path} refused {kind}; {counts}"));
            },
            Stopped::Done(parsed) => {
                let found = match ground(installed, &parsed.term, count) {
                    Ok(term) if old.contains(&term) => "a ground term of today",
                    Ok(_) => "a ground term today does not have",
                    Err(_) => "no ground term",
                };
                lines.push(format!("{path} done, {found}; {counts}"));
            },
        }
    }
    lines
}

#[test]
fn a_parse_stops_at_a_choice_and_each_branch_goes_on() {
    let regex = install(REGEX, &[]);
    let overloaded = install(OVERLOADED, &[]);
    assert_eq!(
        branches(&regex, "Pattern", &("${0} *", &[None])),
        [
            "[hole 0 as Pattern] done, a ground term of today; shifts 2 reductions 2",
            "[hole 0 as Scalar] done, a ground term of today; shifts 2 reductions 3",
        ]
    );
    assert_eq!(
        branches(&overloaded, "Box", &("box(${0})", &[None])),
        [
            "[hole 0 as Left] done, a ground term of today; shifts 4 reductions 2",
            "[hole 0 as Right] done, a ground term of today; shifts 4 reductions 2",
        ]
    );
    assert_eq!(
        branches(&regex, "Pattern", &("${0} | ${0}", &[None])),
        [
            "[hole 0 as Pattern] done, a ground term of today; shifts 3 reductions 3",
            "[hole 0 as Scalar] done, a ground term of today; shifts 3 reductions 5",
        ]
    );
    assert_eq!(branches(&regex, "Pattern", &("${0} ${1}", &[None, None])), [
        "[hole 0 as Pattern, hole 1 as Pattern] done, a ground term of today; shifts 2 reductions 3",
        "[hole 0 as Pattern, hole 1 as Scalar] done, a ground term of today; shifts 2 reductions 4",
        "[hole 0 as Scalar, hole 1 as Pattern] done, a ground term of today; shifts 2 reductions 4",
        "[hole 0 as Scalar, hole 1 as Scalar] done, a ground term of today; shifts 2 reductions 5",
    ]);
    assert_eq!(
        branches(&regex, "Computation", &("nEval(${0}, ${0})", &[None])),
        [
            "[hole 0 as Pattern] refused Syntax; shifts 3 reductions 1",
            "[hole 0 as Scalar] refused Syntax; shifts 3 reductions 2",
        ]
    );
    assert_eq!(
        branches(&regex, "Pattern", &(". *", NONE)),
        ["[] done, a ground term of today; shifts 2 reductions 2"]
    );
}

#[test]
fn a_choice_is_taken_once_and_only_from_the_sorts_given() {
    let regex = install(REGEX, &[]);
    let (pattern, scalar, bool) = (
        sort(&regex.core, "Pattern"),
        sort(&regex.core, "Scalar"),
        sort(&regex.core, "Bool"),
    );
    let pieces = pieces("${0} *");
    let holes = [RuntimeTemplateHole { id: 0, category: None }];
    let lexer = Lexer::new(&regex.table, &regex.core, &pieces, &holes).expect("a lexer");
    let mut parse = Parse::new(&regex.table, &regex.core, &lexer, pattern).expect("a start state");
    assert_eq!(parse.choose(pattern), Err(DriverError::NoChoice));
    let Stopped::Choice { hole, sorts, .. } = parse.step_to_choice() else {
        panic!("the hole has two readings");
    };
    assert_eq!((hole, sorts.clone()), (Some(0), vec![pattern, scalar]));
    assert_eq!(
        parse.step_to_choice(),
        Stopped::Refused(DriverError::ChoiceWaits { sorts: sorts.clone() })
    );
    assert_eq!(parse.choose(bool), Err(DriverError::NotOffered { sort: bool, sorts }));
    assert_eq!(parse.choose(scalar), Ok(()));
    assert_eq!(parse.choose(scalar), Err(DriverError::NoChoice));
    assert!(matches!(parse.step_to_choice(), Stopped::Done(_)));
    assert_eq!(parse.step_to_choice(), Stopped::Refused(DriverError::Ended));
}

/// The smallest input for the inherited fault: in today's parser `true` and
/// `false` at a `bool` sort are both the unit value.
#[test]
fn today_true_and_false_are_one_value() {
    let source = r#"Theory B() { Types { noadmit Bool = bool; } Terms { T . |- "t" : Bool; } }"#;
    let installed = install(source, &[]);
    let at = sort(&installed.core, "Bool");
    let mut seen = Vec::new();
    for template in ["true", "false"] {
        let parses = installed
            .installed
            .parse_template(
                &installed.grant.handle,
                &pieces(template),
                &[],
                Some(at),
                &DefaultRuntimeHost,
                RuntimePolicy::default(),
                LanguageRight::Construct,
            )
            .expect("today's parser parses");
        assert_eq!(parses.len(), 1);
        assert!(matches!(parses[0].syntax, DynamicValue::Unit), "the syntax of {template}");
        assert!(matches!(parses[0].value, DynamicValue::Unit), "the value of {template}");
        seen.push(ground(&installed, &parses[0].syntax, 0));
        assert_eq!(written(&installed, at, template), [(ScalarKind::Bool, template.to_string())]);
    }
    assert_eq!(seen[0], seen[1]);
    assert!(seen[0].is_ok());
}

/// A second inherited fault, met while reducing the first: when the `bool`
/// sort is admitted and exported, today's parser refuses `true` and `false`
/// with an error of its own construction.
#[test]
fn today_refuses_true_at_an_admitted_bool_sort() {
    let source =
        r#"Theory B() { Types { Bool = bool; } Exports { Bool; } Terms { T . |- "t" : Bool; } }"#;
    let installed = install(source, &[]);
    let at = sort(&installed.core, "Bool");
    for template in ["true", "false"] {
        let error = today(&installed, at, template, &[]).expect_err("today's parser refuses");
        assert!(
            error.contains("semantic-key construction did not produce one balanced root"),
            "{error}"
        );
        assert_eq!(written(&installed, at, template), [(ScalarKind::Bool, template.to_string())]);
    }
    assert_eq!(today(&installed, at, "t", &[]).map(|parses| parses.len()), Ok(1));
}

/// U+0558 is an identifier start in the tables of the `unicode-ident` crate
/// and not in those of `regex-syntax`, which the lexer of today is built
/// from. The driver takes its classes from the grammar core's own pattern.
#[test]
fn an_identifier_is_what_the_pattern_of_the_grammar_core_says() {
    let cases: &[Case] = &[("(lam \u{558}.\u{558})", NONE), ("(lam \u{3b1}.\u{3b1})", NONE)];
    assert_eq!(
        outcomes(LAMBDA, &[("Lam", "x", "b")], "Term", cases),
        [
            "(lam \u{558}.\u{558}) => today refuses; driver refuses NoToken",
            "(lam \u{3b1}.\u{3b1}) => today 1 ground 1; driver ground; events all; ground all",
        ]
    );
}

/// One line that compares the driver's lexer with the lexer of today's
/// parser (`lexical_template_session`) on a template. Today's lexer gives
/// every token that can begin at a place; the driver gives one.
fn lexed(installed: &Installed, parser: &RuntimeParser<'_>, case: &Case) -> String {
    let (template, sorts) = case;
    let holes: Vec<RuntimeTemplateHole> = sorts
        .iter()
        .enumerate()
        .map(|(id, name)| RuntimeTemplateHole {
            id: id as u32,
            category: name.map(|name| sort(&installed.core, name)),
        })
        .collect();
    let pieces = pieces(template);
    let name = |token: mettail_grammar_core::TokenId| {
        installed
            .core
            .tokens
            .iter()
            .find(|definition| definition.id == token)
            .map_or_else(|| format!("{token:?}"), |definition| definition.name.clone())
    };
    let mine = lex(&installed.table, &installed.core, &pieces, &holes);
    let session = parser.lexical_template_session(&pieces, &holes);
    let (mine, session) = match (mine, session) {
        (Err(mine), Err(_)) => {
            let text = format!("{mine:?}");
            return format!("{template} => both refuse ({})", text.split(' ').next().unwrap_or(""));
        },
        (Err(mine), Ok(_)) => return format!("{template} => only the driver refuses: {mine:?}"),
        (Ok(_), Err(error)) => return format!("{template} => only today refuses: {error:?}"),
        (Ok(mine), Ok(session)) => (mine, session),
    };
    let mut accepted: Vec<(usize, mettail_grammar_core::TokenId, usize)> = Vec::new();
    for (position, node) in session.nodes() {
        for edge in &node.edges {
            if let LexicalEdge::Accepted { token, target, .. } = edge {
                let edge = (position.offset, *token, target.offset);
                if !accepted.contains(&edge) {
                    accepted.push(edge);
                }
            }
        }
    }
    let mut missing = Vec::new();
    let mut also = Vec::new();
    for lexeme in &mine {
        let (start, end) = (lexeme.span.start as usize, lexeme.span.end as usize);
        let here: Vec<_> = accepted.iter().filter(|edge| edge.0 == start).collect();
        match lexeme.kind {
            LexemeKind::Hole { .. } => {
                if session.hole_at(start).is_none() {
                    missing.push(format!("hole at {start}"));
                }
            },
            LexemeKind::Token(token) => {
                if !here.iter().any(|edge| edge.1 == token && edge.2 == end) {
                    missing.push(format!("{} {start}..{end}", name(token)));
                }
                for edge in here
                    .iter()
                    .filter(|edge| !(edge.1 == token && edge.2 == end))
                {
                    also.push(format!("{} {}..{}", name(edge.1), edge.0, edge.2));
                }
            },
            LexemeKind::Literal(carrier) => {
                missing.push(format!("literal {carrier:?} {start}..{end}"));
                for edge in here {
                    also.push(format!("{} {}..{}", name(edge.1), edge.0, edge.2));
                }
            },
        }
    }
    match (missing.is_empty(), also.is_empty()) {
        (true, true) => format!("{template} => same"),
        (true, false) => format!("{template} => same; today also reads [{}]", also.join(", ")),
        (false, _) => format!(
            "{template} => today lacks [{}]; today also reads [{}]",
            missing.join(", "),
            also.join(", ")
        ),
    }
}

#[test]
fn the_lexer_against_the_lexer_of_today() {
    let mut lines = Vec::new();
    for (_, source, scopes, _, cases) in groups() {
        let installed = install(&source, &scopes);
        let image = compile_parser_image(&installed.core).expect("parser image compiles");
        let parser = RuntimeParser::new(
            &installed.core,
            &image,
            RUNTIME_COMPILER_ABI,
            RUNTIME_UNICODE_ABI,
            &DefaultRuntimeHost,
        )
        .expect("the parser is built");
        for case in &cases {
            lines.push(lexed(&installed, &parser, case));
        }
    }
    let count = |test: &dyn Fn(&str) -> bool| lines.iter().filter(|line| test(line)).count();
    assert_eq!(lines.len(), 109);
    assert_eq!(count(&|line| line.ends_with("=> same")), 22);
    assert_eq!(count(&|line| line.contains("=> same; today also reads")), 81);
    assert_eq!(count(&|line| line.contains("=> both refuse")), 2);
    assert_eq!(count(&|line| line.contains("only the driver refuses")), 0);
    let rest: Vec<&str> = lines
        .iter()
        .map(String::as_str)
        .filter(|line| line.contains("only today refuses") || line.contains("today lacks"))
        .collect();
    assert_eq!(
        rest,
        [
            "\"a\" => only today refuses: Lex { byte: 0 }",
            "\"a\" | \"b\" . => only today refuses: Lex { byte: 0 }",
            "doneBool(true) => today lacks [literal Bool 9..13]; today also reads [Identifier \
         0..8, terminal/true 9..13, Identifier 9..13]",
            "doneBool(false) => today lacks [literal Bool 9..14]; today also reads [Identifier \
         0..8, terminal/false 9..14, Identifier 9..14]",
        ]
    );
}

#[cfg(feature = "charge-trace")]
mod charges {
    use super::*;
    use mettail_rholang_codegen::charge_trace::{take, Traced};
    use mettail_rholang_codegen::BinderCharge;

    struct Run {
        result: Result<GroundTerm, String>,
        binder: Vec<BinderCharge>,
        charges: usize,
        work: usize,
        bytes: usize,
    }

    fn run(installed: &Installed, value: &DynamicValue, holes: u32) -> Run {
        take();
        let result = ground(installed, value, holes);
        let trace = take();
        let mut run = Run {
            result,
            binder: Vec::new(),
            charges: 0,
            work: 0,
            bytes: 0,
        };
        for event in trace {
            match event {
                Traced::Binder(event) => run.binder.push(event),
                Traced::Charge { work, bytes } => {
                    run.charges += 1;
                    run.work += work;
                    run.bytes += bytes;
                },
            }
        }
        run
    }

    fn short(events: &[BinderCharge]) -> String {
        events
            .iter()
            .map(|event| match event {
                BinderCharge::Scope => "S".to_string(),
                BinderCharge::Enter => "E".to_string(),
                BinderCharge::Binder => "B".to_string(),
                BinderCharge::Lookup { passed } => format!("L{passed}"),
                BinderCharge::Bound { label } => format!("V{label}"),
                BinderCharge::FreeName { name } => format!("F{name}"),
            })
            .collect::<Vec<_>>()
            .join(" ")
    }

    /// One line for a template: the binder charges, which must be the same
    /// events in the same order on both paths, then for each path the
    /// number of charges and the totals of work and bytes.
    fn line(installed: &Installed, at: &str, case: &Case) -> String {
        let (template, sorts) = case;
        let at = sort(&installed.core, at);
        let holes: Vec<RuntimeTemplateHole> = sorts
            .iter()
            .enumerate()
            .map(|(id, name)| RuntimeTemplateHole {
                id: id as u32,
                category: name.map(|name| sort(&installed.core, name)),
            })
            .collect();
        let count = holes.len() as u32;
        let new = driven(installed, at, template, &holes).expect("the driver parses");
        let old = today(installed, at, template, &holes)
            .expect("today's parser parses")
            .into_iter()
            .find(|parse| events(parse) == events(&new))
            .expect("one parse of today has the driver's events");
        let form = match &old {
            DynamicValue::Source { .. } => "source",
            DynamicValue::Term(_) => "today gives a term",
            DynamicValue::NativeVariable { .. } => "today gives a variable",
            _ => "today gives another value",
        };
        assert!(!matches!(new, DynamicValue::Source { .. }));
        let source = run(installed, &old, count);
        let term = run(installed, &new, count);
        assert_eq!(term.result, source.result, "the result of {template}");
        assert_eq!(term.binder, source.binder, "the binder charges of {template}");
        let total = |events: &[BinderCharge]| {
            events.iter().fold((0, 0), |(work, bytes), event| {
                let (more_work, more_bytes) = event.amounts();
                (work + more_work, bytes + more_bytes)
            })
        };
        let (work, bytes) = total(&term.binder);
        format!(
            "{template} => {}; binder [{}] work {work} bytes {bytes}; {form} {} charges work {} \
             bytes {}; term {} charges work {} bytes {}",
            if term.result.is_ok() {
                "ground"
            } else {
                "refused"
            },
            short(&term.binder),
            source.charges,
            source.work,
            source.bytes,
            term.charges,
            term.work,
            term.bytes,
        )
    }

    #[test]
    fn both_paths_make_the_same_binder_charges() {
        let lambda = install(LAMBDA, &[("Lam", "x", "b")]);
        let system_f = install(&system_f_declared(), &[("Lam", "x", "body")]);
        let words = install(&words(true), &[("Lam", "x", "b")]);
        let monoid = install(MONOID, &[]);
        let mut lines = Vec::new();
        for (installed, at, cases) in [
            (
                &lambda,
                "Term",
                &[
                    ("(lam x.x)", NONE),
                    ("(lam x.(lam x.x))", NONE),
                    ("(lam x.(lam y.(x y)))", NONE),
                    ("(lam f.(lam x.(f (f x))))", NONE),
                    (" ( lam x . x ) ", NONE),
                    ("(lam x1.x1)", NONE),
                    ("(lam x.${0})", &[None]),
                    ("x", NONE),
                    ("(lam x.y)", NONE),
                ] as &[Case],
            ),
            (
                &system_f,
                "Term",
                &[
                    ("(lam x.x k)", NONE),
                    ("(lam x.x) k", NONE),
                    ("(lam x.(lam z.x z)) k y", NONE),
                    ("(lam x.x x)", NONE),
                ],
            ),
            (
                &words,
                "Elem",
                &[
                    ("(lam c2.c2)", NONE),
                    ("(lam c11.(c11 c1))", NONE),
                    ("(lam c1000.(c1000 c100))", NONE),
                    ("(lam x.(c10 x))", NONE),
                    ("c2", NONE),
                ],
            ),
            (&monoid, "Elem", &[("1", NONE), ("(1*1)", NONE), ("((1*1)*1)", NONE)]),
        ] {
            for case in cases {
                lines.push(line(installed, at, case));
            }
        }
        let expected = [
            "(lam x.x) => ground; binder [S B E L1 V16] work 36 bytes 79; source 78 charges work 122 bytes 540; term 19 charges work 60 bytes 150",
            "(lam x.(lam x.x)) => ground; binder [S B E S B E L1 V16] work 54 bytes 138; source 131 charges work 198 bytes 914; term 29 charges work 90 bytes 254",
            "(lam x.(lam y.(x y))) => ground; binder [S B E S B E L2 V16 L1 V16] work 73 bytes 158; source 187 charges work 279 bytes 1283; term 38 charges work 121 bytes 319",
            "(lam f.(lam x.(f (f x)))) => ground; binder [S B E S B E L2 V16 L2 V16 L1 V16] work 92 bytes 178; source 243 charges work 360 bytes 1652; term 47 charges work 152 bytes 384",
            " ( lam x . x )  => ground; binder [S B E L1 V16] work 36 bytes 79; source 78 charges work 122 bytes 540; term 19 charges work 60 bytes 150",
            "(lam x1.x1) => ground; binder [S B E L1 V16] work 36 bytes 79; source 78 charges work 122 bytes 540; term 19 charges work 60 bytes 150",
            "(lam x.${0}) => refused; binder [S B E] work 18 bytes 59; source 67 charges work 92 bytes 501; term 13 charges work 35 bytes 115",
            "x => refused; binder [L0 F1] work 1 bytes 1; today gives a variable 9 charges work 13 bytes 27; term 9 charges work 13 bytes 27",
            "(lam x.y) => refused; binder [S B E L1 F1] work 20 bytes 60; source 69 charges work 94 bytes 502; term 15 charges work 37 bytes 116",
            "(lam x.x k) => ground; binder [S B E L1 V16] work 36 bytes 79; source 138 charges work 195 bytes 881; term 37 charges work 88 bytes 231",
            "(lam x.x) k => ground; binder [S B E L1 V16] work 36 bytes 79; source 138 charges work 195 bytes 881; term 37 charges work 88 bytes 231",
            "(lam x.(lam z.x z)) k y => ground; binder [S B E S B E L2 V16 L1 V16] work 73 bytes 158; source 301 charges work 413 bytes 1944; term 68 charges work 165 bytes 460",
            "(lam x.x x) => ground; binder [S B E L1 V16 L1 V16] work 54 bytes 99; source 140 charges work 214 bytes 930; term 34 charges work 102 bytes 236",
            "(lam c2.c2) => ground; binder [S B E L1 V16] work 36 bytes 79; source 98 charges work 171 bytes 619; term 39 charges work 109 bytes 229",
            "(lam c11.(c11 c1)) => ground; binder [S B E L1 V16] work 36 bytes 79; source 152 charges work 234 bytes 941; term 51 charges work 127 bytes 291",
            "(lam c1000.(c1000 c100)) => ground; binder [S B E L1 V16] work 36 bytes 79; source 152 charges work 236 bytes 943; term 51 charges work 129 bytes 293",
            "(lam x.(c10 x)) => ground; binder [S B E L1 V16] work 36 bytes 79; source 152 charges work 235 bytes 942; term 51 charges work 128 bytes 292",
            "c2 => refused; binder [L0 F2] work 2 bytes 2; today gives a variable 29 charges work 63 bytes 107; term 29 charges work 63 bytes 107",
            "1 => ground; binder [] work 0 bytes 0; source 23 charges work 30 bytes 120; term 12 charges work 19 bytes 44",
            "(1*1) => ground; binder [] work 0 bytes 0; source 77 charges work 94 bytes 443; term 24 charges work 38 bytes 107",
            "((1*1)*1) => ground; binder [] work 0 bytes 0; source 131 charges work 158 bytes 766; term 36 charges work 57 bytes 170",
        ];
        assert_eq!(lines, expected);
    }
}
