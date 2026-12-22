//! Collections in a term on the real helper rules of `mettail-lalr`: the
//! size of the table against the model of `lalr_collections_size.rs`, what
//! is read and refused against rholang's own grammar, and the values the
//! driver gives.
//!
//!     cargo test -p rholang-codegen --test lalr_collections

use std::collections::{BTreeMap, BTreeSet};

use mettail_grammar_core::{
    CategoryId, CollectionKind, GrammarCoreV1, RuntimeTemplateHole, RuntimeTemplatePiece,
    SyntaxItem, TokenPattern,
};
use mettail_lalr::{Counts, Table};
use mettail_lalr_driver::{parse_template, DriverError};
use mettail_rholang_codegen::{
    dynamic_syntax_to_ground_term_with_slots, BinderTable, GroundTerm, ReflectedCodecBudget,
};

const SCALARS: [(&str, &str); 13] = [
    ("Bool", "bool"),
    ("Int", "i64"),
    ("String", "String"),
    ("Int32", "i32"),
    ("UInt8", "u8"),
    ("UInt16", "u16"),
    ("UInt32", "u32"),
    ("UInt64", "u64"),
    ("BigInt", "BigInt"),
    ("BigRat", "BigRat"),
    ("FixedPoint", "Fixed"),
    ("Float64", "f64"),
    ("Float32", "f32"),
];

const ALL: [&str; 6] = ["List", "Tuple", "Set", "Map", "PathMap", "Zipper"];

/// The theory text cannot write a map or a path map in a production yet, so
/// both are written as lists and changed in the grammar core afterwards.
fn theory(kinds: &[&str], scalars: bool) -> String {
    let has = |kind: &str| kinds.contains(&kind);
    let mut types = String::from("T; noadmit El;");
    let mut terms =
        String::from("    Use . x:El |- \"use(\" x \")\" : T;\n    ENil . |- \"Nil\" : El;\n");
    if scalars {
        for (sort, carrier) in SCALARS {
            types.push_str(&format!(" noadmit {sort} = {carrier};"));
            terms.push_str(&format!("    E{sort} . v:{sort} |- v : El;\n"));
        }
    }
    if has("List") {
        terms.push_str("    EList . xs:List(El) |- \"[\" xs.*sep(\",\") \"]\" : El;\n");
    }
    if has("Tuple") {
        terms.push_str(
            "    ETuple . x:El, xs:List(El) |- \"(\" x \",\" xs.*sep(\",\") \")\" : El;\n",
        );
    }
    if has("Set") {
        terms.push_str("    ESet . xs:Set(El) |- \"Set\" \"(\" xs.*sep(\",\") \")\" : El;\n");
    }
    if has("Map") {
        terms.push_str("    EMap . xs:List(El) |- \"{\" xs.*sep(\",\") \"}\" : El;\n");
    }
    if has("PathMap") {
        terms.push_str("    EPathMap . xs:List(El) |- \"{|\" xs.*sep(\",\") \"|}\" : El;\n");
    }
    if has("Zipper") {
        types.push_str(" noadmit Zipper;");
        terms.push_str("    UseZipper . z:Zipper |- \"zip(\" z \")\" : T;\n");
    }
    format!("Theory Sized() {{ Types {{ {types} }} Exports {{ T; }} Terms {{\n{terms}}} }}")
}

fn sort(core: &GrammarCoreV1, name: &str) -> CategoryId {
    core.categories
        .iter()
        .find(|category| category.name == name)
        .unwrap_or_else(|| panic!("no sort {name}"))
        .id
}

/// The grammar core of the theory, with `EMap` made a map of `El : El` and
/// `EPathMap` a path map, and each collection is marked as one that may
/// end with its separator, or not.
fn core(kinds: &[&str], scalars: bool, trailing: bool) -> GrammarCoreV1 {
    let language = mettail_elab::elaborate_theory_language(&theory(kinds, scalars))
        .unwrap_or_else(|diagnostic| panic!("the theory elaborates: {diagnostic}"));
    let mut core = language.grammar_core;
    let element = sort(&core, "El");
    let mut colon = false;
    for production in &mut core.productions {
        let label = production.label.clone();
        for item in &mut production.syntax {
            let SyntaxItem::Separated { source, .. } = item else {
                continue;
            };
            let SyntaxItem::Collection {
                key,
                kind,
                key_value_separator,
                trailing_separator,
                ..
            } = source.as_mut()
            else {
                continue;
            };
            *trailing_separator = trailing;
            match label.as_str() {
                "EMap" => {
                    *kind = CollectionKind::Map;
                    *key = Some(element);
                    *key_value_separator = Some(":".to_string());
                    colon = true;
                },
                "EPathMap" => *kind = CollectionKind::PathMap,
                _ => {},
            }
        }
    }
    if colon {
        let mut token = core
            .tokens
            .iter()
            .find(|token| matches!(&token.pattern, TokenPattern::Literal(text) if text == ","))
            .expect("the comma is a token")
            .clone();
        token.id.0 = core
            .tokens
            .iter()
            .map(|token| token.id.0)
            .max()
            .unwrap_or(0)
            + 1;
        token.name = "terminal/:".to_string();
        token.pattern = TokenPattern::Literal(":".to_string());
        core.tokens.push(token);
    }
    core
}

fn built(
    kinds: &[&str],
    scalars: bool,
    trailing: bool,
) -> Result<(GrammarCoreV1, Table, Counts), String> {
    let core = core(kinds, scalars, trailing);
    let built = mettail_lalr::build(&core).map_err(|refusal| refusal.to_string())?;
    built.table.check().map_err(|error| format!("{error:?}"))?;
    Ok((core, built.table, built.counts))
}

fn line(name: &str, kinds: &[&str], scalars: bool, trailing: bool) -> String {
    match built(kinds, scalars, trailing) {
        Ok((_, _, counts)) => format!(
            "{name}: productions {} rules {} states {} kernel items {} set unions {}",
            counts.productions, counts.rules, counts.states, counts.kernel_items, counts.set_unions
        ),
        Err(error) => format!("{name}: {error}"),
    }
}

fn show(term: &GroundTerm) -> String {
    if term.children.is_empty() {
        return term.constructor.clone();
    }
    let children: Vec<String> = term.children.iter().map(show).collect();
    format!("{}({})", term.constructor, children.join(", "))
}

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

/// The ground term of a template with its written scalars, or the refusal.
fn read(core: &GrammarCoreV1, table: &Table, template: &str, holes: &[Option<&str>]) -> String {
    let holes: Vec<RuntimeTemplateHole> = holes
        .iter()
        .enumerate()
        .map(|(id, name)| RuntimeTemplateHole {
            id: id as u32,
            category: name.map(|name| sort(core, name)),
        })
        .collect();
    let parsed = match parse_template(table, core, sort(core, "T"), &pieces(template), &holes) {
        Ok(parsed) => parsed,
        Err(DriverError::HoleSort { sorts, .. }) => {
            return format!("refused: a hole with {} readings", sorts.len())
        },
        Err(error) => {
            let text = format!("{error:?}");
            return format!("refused: {}", text.split([' ', '{', '(']).next().unwrap_or(""));
        },
    };
    let mut names: BTreeMap<u32, String> = holes
        .iter()
        .map(|hole| (hole.id, format!("h{}", hole.id)))
        .collect();
    let mut slots = BTreeSet::new();
    let mut written = Vec::new();
    for literal in &parsed.literals {
        names.insert(literal.slot, literal.written.clone());
        slots.insert(literal.slot);
        written.push(literal.written.clone());
    }
    let binders = BinderTable::new(core, &[]).expect("no binders");
    let mut work = 0;
    let mut cancelled = || false;
    let mut budget = ReflectedCodecBudget::new(&mut work, 1_000_000, 1_000_000, &mut cancelled);
    match dynamic_syntax_to_ground_term_with_slots(
        &parsed.term,
        core,
        &names,
        &binders,
        &slots,
        &mut budget,
    ) {
        Ok(term) => show(&term),
        Err(error) => format!("no ground term: {error:?}"),
    }
}

fn sizes(trailing: bool) -> Vec<String> {
    let mut lines = vec![line("base", &[], false, trailing)];
    for kind in ALL {
        lines.push(line(kind, &[kind], false, trailing));
    }
    lines.push(line("all six", &ALL, false, trailing));
    lines.push(line("13 scalars", &[], true, trailing));
    for kind in ALL {
        lines.push(line(&format!("{kind} and 13 scalars"), &[kind], true, trailing));
    }
    lines.push(line("all six and 13 scalars", &ALL, true, trailing));
    lines
}

/// The ten configurations of the model and the six beside the scalars, on
/// the real rules, as a theory's own collections are read: no separator at
/// the end.
#[test]
fn the_sizes_with_no_trailing_separator() {
    assert_eq!(sizes(false), [
        "base: productions 2 rules 4 states 10 kernel items 10 set unions 28",
        "List: productions 3 rules 8 states 17 kernel items 19 set unions 94",
        "Tuple: productions 3 rules 8 states 19 kernel items 23 set unions 118",
        "Set: productions 3 rules 8 states 18 kernel items 21 set unions 98",
        "Map: productions 3 rules 9 states 20 kernel items 22 set unions 128",
        "PathMap: productions 3 rules 8 states 17 kernel items 19 set unions 94",
        "Zipper: productions 3 rules 6 states 16 kernel items 16 set unions 44",
        "all six: productions 8 rules 21 states 48 kernel items 61 set unions 694",
        "13 scalars: productions 15 rules 43 states 75 kernel items 75 set unions 392",
        "List and 13 scalars: productions 16 rules 47 states 82 kernel items 84 set unions 718",
        "Tuple and 13 scalars: productions 16 rules 47 states 84 kernel items 88 set unions 872",
        "Set and 13 scalars: productions 16 rules 47 states 83 kernel items 86 set unions 722",
        "Map and 13 scalars: productions 16 rules 48 states 85 kernel items 87 set unions 921",
        "PathMap and 13 scalars: productions 16 rules 47 states 82 kernel items 84 set unions 718",
        "Zipper and 13 scalars: productions 16 rules 45 states 81 kernel items 81 set unions 408",
        "all six and 13 scalars: productions 21 rules 60 states 113 kernel items 126 set unions 2228",
    ]);
}

/// The same with a separator allowed at the end, as rholang reads its own
/// collections.
#[test]
fn the_sizes_with_a_trailing_separator() {
    assert_eq!(sizes(true), [
        "base: productions 2 rules 4 states 10 kernel items 10 set unions 28",
        "List: productions 3 rules 10 states 18 kernel items 22 set unions 104",
        "Tuple: productions 3 rules 10 states 20 kernel items 26 set unions 128",
        "Set: productions 3 rules 10 states 19 kernel items 24 set unions 108",
        "Map: productions 3 rules 11 states 21 kernel items 25 set unions 147",
        "PathMap: productions 3 rules 10 states 18 kernel items 22 set unions 104",
        "Zipper: productions 3 rules 6 states 16 kernel items 16 set unions 44",
        "all six: productions 8 rules 25 states 50 kernel items 64 set unions 755",
        "13 scalars: productions 15 rules 43 states 75 kernel items 75 set unions 392",
        "List and 13 scalars: productions 16 rules 49 states 83 kernel items 87 set unions 780",
        "Tuple and 13 scalars: productions 16 rules 49 states 85 kernel items 91 set unions 934",
        "Set and 13 scalars: productions 16 rules 49 states 84 kernel items 89 set unions 784",
        "Map and 13 scalars: productions 16 rules 50 states 86 kernel items 90 set unions 966",
        "PathMap and 13 scalars: productions 16 rules 49 states 83 kernel items 87 set unions 780",
        "Zipper and 13 scalars: productions 16 rules 45 states 81 kernel items 81 set unions 408",
        "all six and 13 scalars: productions 21 rules 64 states 115 kernel items 129 set unions 2523",
    ]);
}

const NONE: &[Option<&str>] = &[];

fn cases() -> Vec<(&'static str, &'static [Option<&'static str>])> {
    vec![
        (
            "use([1, (2,), (3, \"a\"), Set(4n, true), {5: [6]}, {}, {| 7u8, [] |}, [], Nil])",
            NONE,
        ),
        ("use([])", NONE),
        ("use([1])", NONE),
        ("use([1,])", NONE),
        ("use([1, 2,])", NONE),
        ("use([,])", NONE),
        ("use([1,,])", NONE),
        ("use([1 2])", NONE),
        ("use((1,))", NONE),
        ("use((1 , ))", NONE),
        ("use((1, 2))", NONE),
        ("use((1, 2,))", NONE),
        ("use((1))", NONE),
        ("use(((1)))", NONE),
        ("use(())", NONE),
        ("use((,))", NONE),
        ("use(Set())", NONE),
        ("use(Set(1,))", NONE),
        ("use(Set(1, 1))", NONE),
        ("use({})", NONE),
        ("use({1})", NONE),
        ("use({1: 2})", NONE),
        ("use({1: 2,})", NONE),
        ("use({1: 2, 3: {4: 5}})", NONE),
        ("use({1: })", NONE),
        ("use({,})", NONE),
        ("use({||})", NONE),
        ("use({| 1 |})", NONE),
        ("use({| 1, |})", NONE),
        ("use({| [1, 2], [3] |})", NONE),
        ("use([${0}, 1])", &[None]),
        ("use([${0}, 1])", &[Some("El")]),
        ("use(${0})", &[Some("El")]),
        ("use([${0}, ${0}])", &[Some("Int")]),
        ("zip(${0})", &[None]),
        ("use([-1, 1])", NONE),
        ("use(${0})", &[None]),
        ("use({${0}: ${1}})", &[None, None]),
        ("use((1, ${0}))", &[None]),
        ("use((${0}, 1))", &[None]),
        ("use({| ${0} |})", &[None]),
        ("use(Set(1, ${0}))", &[None]),
        ("use([(1)])", NONE),
        ("use([{1}])", NONE),
        ("use([()])", NONE),
        ("use([1 ...x])", NONE),
        ("use([1, ...x])", NONE),
        ("use(Set(1 ...x))", NONE),
        ("use({1: 2 ...x})", NONE),
        ("use({| 1 ...x |})", NONE),
        ("use((1,,))", NONE),
        ("use((${0},))", &[Some("El")]),
    ]
}

fn readings(trailing: bool) -> Vec<String> {
    let (core, table, _) = built(&ALL, true, trailing).expect("a table");
    cases()
        .into_iter()
        .map(|(template, holes)| format!("{template} => {}", read(&core, &table, template, holes)))
        .collect()
}

/// What the driver reads and refuses, and the term it gives: a collection
/// is a collection value of its kind, an entry of a map is a pair, an
/// element is a slot, a hole or a term. A written scalar is shown by its
/// text.
#[test]
fn what_is_read_with_no_trailing_separator() {
    assert_eq!(readings(false), [
        "use([1, (2,), (3, \"a\"), Set(4n, true), {5: [6]}, {}, {| 7u8, [] |}, [], Nil]) => Use(EList(^dynamic-list(EInt(^free(1)), ETuple(EInt(^free(2)), ^dynamic-list), ETuple(EInt(^free(3)), ^dynamic-list(EString(^free(\"a\")))), ESet(^dynamic-set(EBigInt(^free(4n)), EBool(^free(true)))), EMap(^dynamic-map(^kv(EInt(^free(5)), EList(^dynamic-list(EInt(^free(6))))))), EMap(^dynamic-map), EPathMap(^dynamic-pathmap(EUInt8(^free(7u8)), EList(^dynamic-list))), EList(^dynamic-list), ENil)))",
        "use([]) => Use(EList(^dynamic-list))",
        "use([1]) => Use(EList(^dynamic-list(EInt(^free(1)))))",
        "use([1,]) => refused: Syntax",
        "use([1, 2,]) => refused: Syntax",
        "use([,]) => refused: Syntax",
        "use([1,,]) => refused: Syntax",
        "use([1 2]) => refused: Syntax",
        "use((1,)) => Use(ETuple(EInt(^free(1)), ^dynamic-list))",
        "use((1 , )) => Use(ETuple(EInt(^free(1)), ^dynamic-list))",
        "use((1, 2)) => Use(ETuple(EInt(^free(1)), ^dynamic-list(EInt(^free(2)))))",
        "use((1, 2,)) => refused: Syntax",
        "use((1)) => refused: Syntax",
        "use(((1))) => refused: Syntax",
        "use(()) => refused: Syntax",
        "use((,)) => refused: Syntax",
        "use(Set()) => Use(ESet(^dynamic-set))",
        "use(Set(1,)) => refused: Syntax",
        "use(Set(1, 1)) => Use(ESet(^dynamic-set(EInt(^free(1)), EInt(^free(1)))))",
        "use({}) => Use(EMap(^dynamic-map))",
        "use({1}) => refused: Syntax",
        "use({1: 2}) => Use(EMap(^dynamic-map(^kv(EInt(^free(1)), EInt(^free(2))))))",
        "use({1: 2,}) => refused: Syntax",
        "use({1: 2, 3: {4: 5}}) => Use(EMap(^dynamic-map(^kv(EInt(^free(1)), EInt(^free(2))), ^kv(EInt(^free(3)), EMap(^dynamic-map(^kv(EInt(^free(4)), EInt(^free(5)))))))))",
        "use({1: }) => refused: Syntax",
        "use({,}) => refused: Syntax",
        "use({||}) => Use(EPathMap(^dynamic-pathmap))",
        "use({| 1 |}) => Use(EPathMap(^dynamic-pathmap(EInt(^free(1)))))",
        "use({| 1, |}) => refused: Syntax",
        "use({| [1, 2], [3] |}) => Use(EPathMap(^dynamic-pathmap(EList(^dynamic-list(EInt(^free(1)), EInt(^free(2)))), EList(^dynamic-list(EInt(^free(3)))))))",
        "use([${0}, 1]) => refused: a hole with 14 readings",
        "use([${0}, 1]) => Use(EList(^dynamic-list(^free(h0), EInt(^free(1)))))",
        "use(${0}) => Use(^free(h0))",
        "use([${0}, ${0}]) => Use(EList(^dynamic-list(EInt(^free(h0)), EInt(^free(h0)))))",
        "zip(${0}) => UseZipper(^free(h0))",
        "use([-1, 1]) => Use(EList(^dynamic-list(EInt(^free(-1)), EInt(^free(1)))))",
        "use(${0}) => refused: a hole with 14 readings",
        "use({${0}: ${1}}) => refused: a hole with 14 readings",
        "use((1, ${0})) => refused: a hole with 14 readings",
        "use((${0}, 1)) => refused: a hole with 14 readings",
        "use({| ${0} |}) => refused: a hole with 14 readings",
        "use(Set(1, ${0})) => refused: a hole with 14 readings",
        "use([(1)]) => refused: Syntax",
        "use([{1}]) => refused: Syntax",
        "use([()]) => refused: Syntax",
        "use([1 ...x]) => refused: NoToken",
        "use([1, ...x]) => refused: NoToken",
        "use(Set(1 ...x)) => refused: NoToken",
        "use({1: 2 ...x}) => refused: NoToken",
        "use({| 1 ...x |}) => refused: NoToken",
        "use((1,,)) => refused: Syntax",
        "use((${0},)) => Use(ETuple(^free(h0), ^dynamic-list))",
    ]);
}

/// With a separator allowed at the end, as in rholang's grammar: `[1,]` is
/// `[1]`, `(1, 2,)` is `(1, 2)`; `[,]` is still refused, as rholang
/// refuses it.
#[test]
fn what_is_read_with_a_trailing_separator() {
    assert_eq!(readings(true), [
        "use([1, (2,), (3, \"a\"), Set(4n, true), {5: [6]}, {}, {| 7u8, [] |}, [], Nil]) => Use(EList(^dynamic-list(EInt(^free(1)), ETuple(EInt(^free(2)), ^dynamic-list), ETuple(EInt(^free(3)), ^dynamic-list(EString(^free(\"a\")))), ESet(^dynamic-set(EBigInt(^free(4n)), EBool(^free(true)))), EMap(^dynamic-map(^kv(EInt(^free(5)), EList(^dynamic-list(EInt(^free(6))))))), EMap(^dynamic-map), EPathMap(^dynamic-pathmap(EUInt8(^free(7u8)), EList(^dynamic-list))), EList(^dynamic-list), ENil)))",
        "use([]) => Use(EList(^dynamic-list))",
        "use([1]) => Use(EList(^dynamic-list(EInt(^free(1)))))",
        "use([1,]) => Use(EList(^dynamic-list(EInt(^free(1)))))",
        "use([1, 2,]) => Use(EList(^dynamic-list(EInt(^free(1)), EInt(^free(2)))))",
        "use([,]) => refused: Syntax",
        "use([1,,]) => refused: Syntax",
        "use([1 2]) => refused: Syntax",
        "use((1,)) => Use(ETuple(EInt(^free(1)), ^dynamic-list))",
        "use((1 , )) => Use(ETuple(EInt(^free(1)), ^dynamic-list))",
        "use((1, 2)) => Use(ETuple(EInt(^free(1)), ^dynamic-list(EInt(^free(2)))))",
        "use((1, 2,)) => Use(ETuple(EInt(^free(1)), ^dynamic-list(EInt(^free(2)))))",
        "use((1)) => refused: Syntax",
        "use(((1))) => refused: Syntax",
        "use(()) => refused: Syntax",
        "use((,)) => refused: Syntax",
        "use(Set()) => Use(ESet(^dynamic-set))",
        "use(Set(1,)) => Use(ESet(^dynamic-set(EInt(^free(1)))))",
        "use(Set(1, 1)) => Use(ESet(^dynamic-set(EInt(^free(1)), EInt(^free(1)))))",
        "use({}) => Use(EMap(^dynamic-map))",
        "use({1}) => refused: Syntax",
        "use({1: 2}) => Use(EMap(^dynamic-map(^kv(EInt(^free(1)), EInt(^free(2))))))",
        "use({1: 2,}) => Use(EMap(^dynamic-map(^kv(EInt(^free(1)), EInt(^free(2))))))",
        "use({1: 2, 3: {4: 5}}) => Use(EMap(^dynamic-map(^kv(EInt(^free(1)), EInt(^free(2))), ^kv(EInt(^free(3)), EMap(^dynamic-map(^kv(EInt(^free(4)), EInt(^free(5)))))))))",
        "use({1: }) => refused: Syntax",
        "use({,}) => refused: Syntax",
        "use({||}) => Use(EPathMap(^dynamic-pathmap))",
        "use({| 1 |}) => Use(EPathMap(^dynamic-pathmap(EInt(^free(1)))))",
        "use({| 1, |}) => Use(EPathMap(^dynamic-pathmap(EInt(^free(1)))))",
        "use({| [1, 2], [3] |}) => Use(EPathMap(^dynamic-pathmap(EList(^dynamic-list(EInt(^free(1)), EInt(^free(2)))), EList(^dynamic-list(EInt(^free(3)))))))",
        "use([${0}, 1]) => refused: a hole with 14 readings",
        "use([${0}, 1]) => Use(EList(^dynamic-list(^free(h0), EInt(^free(1)))))",
        "use(${0}) => Use(^free(h0))",
        "use([${0}, ${0}]) => Use(EList(^dynamic-list(EInt(^free(h0)), EInt(^free(h0)))))",
        "zip(${0}) => UseZipper(^free(h0))",
        "use([-1, 1]) => Use(EList(^dynamic-list(EInt(^free(-1)), EInt(^free(1)))))",
        "use(${0}) => refused: a hole with 14 readings",
        "use({${0}: ${1}}) => refused: a hole with 14 readings",
        "use((1, ${0})) => refused: a hole with 14 readings",
        "use((${0}, 1)) => refused: a hole with 14 readings",
        "use({| ${0} |}) => refused: a hole with 14 readings",
        "use(Set(1, ${0})) => refused: a hole with 14 readings",
        "use([(1)]) => refused: Syntax",
        "use([{1}]) => refused: Syntax",
        "use([()]) => refused: Syntax",
        "use([1 ...x]) => refused: NoToken",
        "use([1, ...x]) => refused: NoToken",
        "use(Set(1 ...x)) => refused: NoToken",
        "use({1: 2 ...x}) => refused: NoToken",
        "use({| 1 ...x |}) => refused: NoToken",
        "use((1,,)) => refused: Syntax",
        "use((${0},)) => Use(ETuple(^free(h0), ^dynamic-list))",
    ]);
}

const PREDECLARED: &str = r#"Theory G() { Types { T; } Exports { T; } Terms {
    Z . |- "z" : T;
    Use . x:F1r3langTerm |- "use(" x ")" : T;
    Link . u:Uri |- "link(" u ")" : T; } }"#;

/// A theory that only mentions the reserved element sort. Its collections
/// are the predeclared ones, each read with a separator at the end, and a
/// hole with no written sort that could be read at the element sort is
/// read at it, in a collection or not, the first element of a tuple
/// included.
#[test]
fn the_predeclared_element_sort_is_read_by_name() {
    let core = mettail_elab::elaborate_theory_language(PREDECLARED)
        .unwrap_or_else(|diagnostic| panic!("elaborates: {}", diagnostic.msg))
        .grammar_core;
    let table = mettail_lalr::build(&core).expect("a table").table;
    const NONE: &[Option<&str>] = &[];
    let cases: &[(&str, &[Option<&str>])] = &[
        ("use(1)", NONE),
        ("use(${0})", &[None]),
        ("use([${0}, 1])", &[None]),
        ("use((${0}, 1))", &[None]),
        ("use((1, ${0}))", &[None]),
        ("use((${0},))", &[None]),
        ("use(Set(1, ${0}))", &[None]),
        ("use({${0}: ${1}})", &[None, None]),
        ("use({| ${0} |})", &[None]),
        ("use([${0}])", &[Some("Int")]),
        ("use([${0}])", &[Some("F1r3langTerm")]),
        ("use([1, \"a\", true, [2, (3,)]])", NONE),
        ("use([1, 2,])", NONE),
        ("use((1, 2,))", NONE),
        ("use({1: 2,})", NONE),
        ("use([])", NONE),
        ("use(Set())", NONE),
        ("use({})", NONE),
        ("use({||})", NONE),
        ("use([(1)])", NONE),
        ("use([{1}])", NONE),
        ("use([()])", NONE),
        ("use(())", NONE),
        ("use([1 ...x])", NONE),
        ("use([1,,])", NONE),
        ("use([z])", NONE),
        ("link(`rho:io:stdout`)", NONE),
        ("link(${0})", &[None]),
        ("link(1)", NONE),
        ("use(`rho:io:stdout`)", NONE),
    ];
    let seen: Vec<String> = cases
        .iter()
        .map(|(template, holes)| format!("{template} => {}", read(&core, &table, template, holes)))
        .collect();
    assert_eq!(
        seen,
        [
            r#"use(1) => Use(F1r3langInt(^free(1)))"#,
            r#"use(${0}) => Use(^free(h0))"#,
            r#"use([${0}, 1]) => Use(F1r3langList(^dynamic-list(^free(h0), F1r3langInt(^free(1)))))"#,
            r#"use((${0}, 1)) => Use(F1r3langTuple(^free(h0), ^dynamic-list(F1r3langInt(^free(1)))))"#,
            r#"use((1, ${0})) => Use(F1r3langTuple(F1r3langInt(^free(1)), ^dynamic-list(^free(h0))))"#,
            r#"use((${0},)) => Use(F1r3langTuple(^free(h0), ^dynamic-list))"#,
            r#"use(Set(1, ${0})) => Use(F1r3langSet(^dynamic-set(F1r3langInt(^free(1)), ^free(h0))))"#,
            r#"use({${0}: ${1}}) => Use(F1r3langMap(^dynamic-map(^kv(^free(h0), ^free(h1)))))"#,
            r#"use({| ${0} |}) => Use(F1r3langPathMap(^dynamic-list(^free(h0))))"#,
            r#"use([${0}]) => Use(F1r3langList(^dynamic-list(F1r3langInt(^free(h0)))))"#,
            r#"use([${0}]) => Use(F1r3langList(^dynamic-list(^free(h0))))"#,
            r#"use([1, "a", true, [2, (3,)]]) => Use(F1r3langList(^dynamic-list(F1r3langInt(^free(1)), F1r3langString(^free("a")), F1r3langBool(^free(true)), F1r3langList(^dynamic-list(F1r3langInt(^free(2)), F1r3langTuple(F1r3langInt(^free(3)), ^dynamic-list))))))"#,
            r#"use([1, 2,]) => Use(F1r3langList(^dynamic-list(F1r3langInt(^free(1)), F1r3langInt(^free(2)))))"#,
            r#"use((1, 2,)) => Use(F1r3langTuple(F1r3langInt(^free(1)), ^dynamic-list(F1r3langInt(^free(2)))))"#,
            r#"use({1: 2,}) => Use(F1r3langMap(^dynamic-map(^kv(F1r3langInt(^free(1)), F1r3langInt(^free(2))))))"#,
            r#"use([]) => Use(F1r3langList(^dynamic-list))"#,
            r#"use(Set()) => Use(F1r3langSet(^dynamic-set))"#,
            r#"use({}) => Use(F1r3langMap(^dynamic-map))"#,
            r#"use({||}) => Use(F1r3langPathMap(^dynamic-list))"#,
            r#"use([(1)]) => refused: Syntax"#,
            r#"use([{1}]) => refused: Syntax"#,
            r#"use([()]) => refused: Syntax"#,
            r#"use(()) => refused: Syntax"#,
            r#"use([1 ...x]) => refused: NoToken"#,
            r#"use([1,,]) => refused: Syntax"#,
            r#"use([z]) => refused: Syntax"#,
            r#"link(`rho:io:stdout`) => Link(^free(`rho:io:stdout`))"#,
            r#"link(${0}) => Link(^free(h0))"#,
            r#"link(1) => refused: LiteralKind"#,
            r#"use(`rho:io:stdout`) => Use(F1r3langUri(^free(`rho:io:stdout`)))"#,
        ]
    );
}
