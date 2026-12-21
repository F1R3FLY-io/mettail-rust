//! A sizing model for collections in a term: what one collection sort of
//! each kind adds to a theory's LALR(1) table.
//!
//! The table builder refuses a collection syntax item today. This model
//! writes each collection as the ordinary productions its table form would
//! need: the brackets, and a comma-separated sequence as two helper rules.
//! It is a model of the size, not the table form itself.
//!
//!     cargo test -p rholang-codegen --test lalr_collections_size -- --nocapture

use mettail_lalr::Counts;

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

fn theory(kinds: &[&str], scalars: bool) -> String {
    let has = |kind: &str| kinds.contains(&kind);
    let sequence = has("List") || has("Tuple") || has("Set") || has("PathMap");
    let mut types = String::from("T; noadmit El;");
    let mut terms =
        String::from("    Use . x:El |- \"use(\" x \")\" : T;\n    ENil . |- \"Nil\" : El;\n");
    if scalars {
        for (sort, carrier) in SCALARS {
            types.push_str(&format!(" noadmit {sort} = {carrier};"));
            terms.push_str(&format!("    E{sort} . v:{sort} |- v : El;\n"));
        }
    }
    if sequence {
        types.push_str(" noadmit Els;");
        terms.push_str("    Els1 . x:El |- x : Els;\n");
        terms.push_str("    ElsN . xs:Els, x:El |- xs \",\" x : Els;\n");
    }
    if has("List") {
        terms.push_str("    EList0 . |- \"[\" \"]\" : El;\n");
        terms.push_str("    EList . xs:Els |- \"[\" xs \"]\" : El;\n");
    }
    if has("Tuple") {
        terms.push_str("    ETuple1 . x:El |- \"(\" x \",\" \")\" : El;\n");
        terms.push_str("    ETuple . x:El, xs:Els |- \"(\" x \",\" xs \")\" : El;\n");
    }
    if has("Set") {
        terms.push_str("    ESet0 . |- \"Set\" \"(\" \")\" : El;\n");
        terms.push_str("    ESet . xs:Els |- \"Set\" \"(\" xs \")\" : El;\n");
    }
    if has("Map") {
        types.push_str(" noadmit Pair; noadmit Pairs;");
        terms.push_str("    EMap0 . |- \"{\" \"}\" : El;\n");
        terms.push_str("    EMap . ps:Pairs |- \"{\" ps \"}\" : El;\n");
        terms.push_str("    Pair . k:El, v:El |- k \":\" v : Pair;\n");
        terms.push_str("    Pairs1 . p:Pair |- p : Pairs;\n");
        terms.push_str("    PairsN . ps:Pairs, p:Pair |- ps \",\" p : Pairs;\n");
    }
    if has("PathMap") {
        types.push_str(" noadmit Path; noadmit Paths;");
        terms.push_str("    EPathMap0 . |- \"{|\" \"|}\" : El;\n");
        terms.push_str("    EPathMap . ps:Paths |- \"{|\" ps \"|}\" : El;\n");
        terms.push_str("    Path0 . |- \"[\" \"]\" : Path;\n");
        terms.push_str("    Path . xs:Els |- \"[\" xs \"]\" : Path;\n");
        terms.push_str("    Paths1 . p:Path |- p : Paths;\n");
        terms.push_str("    PathsN . ps:Paths, p:Path |- ps \",\" p : Paths;\n");
    }
    if has("Zipper") {
        types.push_str(" noadmit Zipper;");
        terms.push_str("    UseZipper . z:Zipper |- \"zip(\" z \")\" : T;\n");
    }
    format!("Theory Sized() {{ Types {{ {types} }} Exports {{ T; }} Terms {{\n{terms}}} }}")
}

fn counts(kinds: &[&str], scalars: bool) -> Result<Counts, String> {
    let source = theory(kinds, scalars);
    let language = mettail_elab::elaborate_theory_language(&source)
        .map_err(|diagnostic| format!("does not elaborate: {diagnostic}"))?;
    mettail_lalr::build(&language.grammar_core)
        .map(|built| built.counts)
        .map_err(|refusal| format!("no table: {refusal}"))
}

fn line(name: &str, kinds: &[&str], scalars: bool) -> String {
    match counts(kinds, scalars) {
        Ok(counts) => format!(
            "{name}: productions {} rules {} states {} kernel items {} set unions {}",
            counts.productions, counts.rules, counts.states, counts.kernel_items, counts.set_unions
        ),
        Err(error) => format!("{name}: {error}"),
    }
}

const ALL: [&str; 6] = ["List", "Tuple", "Set", "Map", "PathMap", "Zipper"];

#[test]
fn what_each_collection_kind_adds() {
    let mut lines = vec![line("base", &[], false)];
    for kind in ALL {
        lines.push(line(kind, &[kind], false));
    }
    lines.push(line("all six", &ALL, false));
    lines.push(line("13 scalars", &[], true));
    lines.push(line("all six and 13 scalars", &ALL, true));
    assert_eq!(lines, [
        "base: productions 2 rules 4 states 10 kernel items 10 set unions 28",
        "List: productions 6 rules 9 states 20 kernel items 23 set unions 152",
        "Tuple: productions 6 rules 9 states 22 kernel items 27 set unions 208",
        "Set: productions 6 rules 9 states 21 kernel items 25 set unions 186",
        "Map: productions 7 rules 11 states 26 kernel items 29 set unions 219",
        "PathMap: productions 10 rules 15 states 33 kernel items 39 set unions 312",
        "Zipper: productions 3 rules 6 states 16 kernel items 16 set unions 44",
        "all six: productions 22 rules 30 states 70 kernel items 88 set unions 1090",
        "13 scalars: productions 15 rules 43 states 75 kernel items 75 set unions 392",
        "all six and 13 scalars: productions 35 rules 69 states 135 kernel items 153 set unions \
         3001",
    ]);
}

/// The model is conflict-free and the driver reads a nested collection of
/// it, with each scalar handed over as written.
#[test]
fn the_driver_reads_a_nested_collection_of_the_model() {
    use mettail_grammar_core::RuntimeTemplatePiece;
    use mettail_lalr_driver::parse_template;

    let language =
        mettail_elab::elaborate_theory_language(&theory(&ALL, true)).expect("elaborates");
    let core = language.grammar_core;
    let table = mettail_lalr::build(&core).expect("a table").table;
    let at = core
        .categories
        .iter()
        .find(|category| category.name == "T")
        .expect("T")
        .id;
    let read = |template: &str| {
        parse_template(&table, &core, at, &[RuntimeTemplatePiece::Text(template.to_string())], &[])
            .map(|parsed| {
                parsed
                    .literals
                    .into_iter()
                    .map(|literal| literal.written)
                    .collect::<Vec<_>>()
                    .join(" ")
            })
            .map_err(|error| {
                format!("{error:?}")
                    .split([' ', '{'])
                    .next()
                    .unwrap_or("")
                    .to_string()
            })
    };
    assert_eq!(
        read("use([1, (2,), (3, \"a\"), Set(4n, true), {5: [6]}, {}, {| [7u8], [] |}, [], Nil])"),
        Ok("1 2 3 \"a\" 4n true 5 6 7u8".to_string())
    );
    assert_eq!(read("use([1,])"), Err("Syntax".to_string()));
    assert_eq!(read("use((1))"), Err("Syntax".to_string()));
    assert_eq!(read("use({1})"), Err("Syntax".to_string()));
}

/// Each kind alone beside the thirteen scalars: conflict-free, with these
/// counts.
#[test]
fn each_kind_beside_the_scalars_is_conflict_free() {
    let lines: Vec<String> = ALL
        .iter()
        .map(|kind| line(&format!("{kind} and 13 scalars"), &[kind], true))
        .collect();
    assert_eq!(lines, [
        "List and 13 scalars: productions 19 rules 48 states 85 kernel items 88 set unions 958",
        "Tuple and 13 scalars: productions 19 rules 48 states 87 kernel items 92 set unions 1300",
        "Set and 13 scalars: productions 19 rules 48 states 86 kernel items 90 set unions 1148",
        "Map and 13 scalars: productions 20 rules 50 states 91 kernel items 94 set unions 1168",
        "PathMap and 13 scalars: productions 23 rules 54 states 98 kernel items 104 set unions \
         1274",
        "Zipper and 13 scalars: productions 16 rules 45 states 81 kernel items 81 set unions 408",
    ]);
}
