//! The ground scalars of rholang in a term: each written as rholang writes
//! it, and each through a hole.
//!
//!     cargo test -p rholang-codegen --test lalr_driver_ground

use std::collections::BTreeMap;

use mettail_grammar_core::{CategoryId, GrammarCoreV1, RuntimeTemplateHole, RuntimeTemplatePiece};
use mettail_lalr::Table;
use mettail_lalr_driver::{parse_template, DriverError, GroundKind, Parsed};

const NONE: &[Option<&str>] = &[];
use mettail_rholang_codegen::{
    dynamic_syntax_to_ground_term_with_binders, BinderTable, GroundTerm, ReflectedCodecBudget,
};

/// One constructor for each ground sort a theory can declare today, a bare
/// integer and an infix `-`. `Uri` is not here: no carrier of the grammar
/// core holds it yet.
fn lits(juxtaposition: bool) -> String {
    if juxtaposition {
        LITS.to_string()
    } else {
        let application = "        App . x:E, y:E |- x y : E left prefix(20);\n";
        assert!(LITS.contains(application));
        LITS.replace(application, "")
    }
}

const LITS: &str = r#"Theory Lits() {
    Types {
        E;
        noadmit Bool = bool; noadmit Int = i64; noadmit String = String;
        noadmit ByteArray = Bytes; noadmit Int32 = i32; noadmit UInt8 = u8;
        noadmit UInt16 = u16; noadmit UInt32 = u32; noadmit UInt64 = u64;
        noadmit BigInt = BigInt; noadmit BigRat = BigRat; noadmit FixedPoint = Fixed;
        noadmit Float64 = f64; noadmit Float32 = f32;
    }
    Exports { E; }
    Terms {
        KBool . v:Bool |- "bool(" v ")" : E;
        KInt . v:Int |- "int(" v ")" : E;
        KString . v:String |- "string(" v ")" : E;
        KBytes . v:ByteArray |- "bytes(" v ")" : E;
        KInt32 . v:Int32 |- "int32(" v ")" : E;
        KUInt8 . v:UInt8 |- "uint8(" v ")" : E;
        KUInt16 . v:UInt16 |- "uint16(" v ")" : E;
        KUInt32 . v:UInt32 |- "uint32(" v ")" : E;
        KUInt64 . v:UInt64 |- "uint64(" v ")" : E;
        KBigInt . v:BigInt |- "bigint(" v ")" : E;
        KBigRat . v:BigRat |- "bigrat(" v ")" : E;
        KFixed . v:FixedPoint |- "fixed(" v ")" : E;
        KFloat64 . v:Float64 |- "float64(" v ")" : E;
        KFloat32 . v:Float32 |- "float32(" v ")" : E;
        Num . v:Int |- v : E;
        Sub . x:E, y:E |- x "-" y : E left prefix(10);
        App . x:E, y:E |- x y : E left prefix(20);
        Paren . x:E |- "(" x ")" : E;
    }
}"#;

struct Installed {
    core: GrammarCoreV1,
    table: Table,
    binders: BinderTable,
}

fn install(source: &str) -> Installed {
    let language = mettail_elab::elaborate_theory_language(source)
        .unwrap_or_else(|diagnostic| panic!("the theory elaborates: {diagnostic}"));
    let core = language.grammar_core;
    let table = mettail_lalr::build(&core)
        .unwrap_or_else(|refusal| panic!("the table is built: {refusal}"))
        .table;
    assert_eq!(table.check(), Ok(()));
    let binders = BinderTable::new(&core, &[]).expect("no binders");
    Installed { core, table, binders }
}

fn sort(core: &GrammarCoreV1, name: &str) -> CategoryId {
    core.categories
        .iter()
        .find(|category| category.name == name)
        .unwrap_or_else(|| panic!("no sort {name}"))
        .id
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

fn driven(
    installed: &Installed,
    template: &str,
    holes: &[Option<&str>],
) -> Result<Parsed, DriverError> {
    let holes: Vec<RuntimeTemplateHole> = holes
        .iter()
        .enumerate()
        .map(|(id, name)| RuntimeTemplateHole {
            id: id as u32,
            category: name.map(|name| sort(&installed.core, name)),
        })
        .collect();
    parse_template(
        &installed.table,
        &installed.core,
        sort(&installed.core, "E"),
        &pieces(template),
        &holes,
    )
}

fn show(term: &GroundTerm) -> String {
    if term.children.is_empty() {
        return term.constructor.clone();
    }
    let children: Vec<String> = term.children.iter().map(show).collect();
    format!("{}({})", term.constructor, children.join(", "))
}

/// The ground term of a template, written out, or the driver's refusal.
fn term(installed: &Installed, template: &str, holes: &[Option<&str>]) -> String {
    let parsed = match driven(installed, template, holes) {
        Ok(parsed) => parsed,
        Err(DriverError::Literal { message, .. }) => return format!("refused: {message}"),
        Err(DriverError::LiteralKind { written, takes, .. }) => {
            let takes: Vec<&str> = takes
                .iter()
                .filter_map(|sort| {
                    installed
                        .core
                        .categories
                        .iter()
                        .find(|category| category.id == *sort)
                        .map(|category| category.name.as_str())
                })
                .collect();
            return format!("refused: written as {}, taken {}", written.name(), takes.join(" "));
        },
        Err(error) => {
            let text = format!("{error:?}");
            return format!("refused: {}", text.split([' ', '{', '(']).next().unwrap_or(""));
        },
    };
    let mut names: BTreeMap<u32, String> = (0..holes.len() as u32)
        .map(|id| (id, format!("h{id}")))
        .collect();
    for (index, literal) in parsed.literals.iter().enumerate() {
        names.insert(literal.slot, format!("lit{index}"));
    }
    let literals: Vec<String> = parsed
        .literals
        .iter()
        .map(|literal| format!("{} {}", literal.kind.name(), literal.written))
        .collect();
    let mut work = 0;
    let mut cancelled = || false;
    let mut budget = ReflectedCodecBudget::new(&mut work, 1_000_000, 1_000_000, &mut cancelled);
    match dynamic_syntax_to_ground_term_with_binders(
        &parsed.term,
        &installed.core,
        &names,
        &installed.binders,
        &mut budget,
    ) {
        Ok(term) if literals.is_empty() => show(&term),
        Ok(term) => format!("{} with {}", show(&term), literals.join("; ")),
        Err(error) => format!("no ground term: {error:?}"),
    }
}

const SORTS: [(&str, &str, &str); 14] = [
    ("Bool", "bool", "KBool"),
    ("Int", "int", "KInt"),
    ("String", "string", "KString"),
    ("ByteArray", "bytes", "KBytes"),
    ("Int32", "int32", "KInt32"),
    ("UInt8", "uint8", "KUInt8"),
    ("UInt16", "uint16", "KUInt16"),
    ("UInt32", "uint32", "KUInt32"),
    ("UInt64", "uint64", "KUInt64"),
    ("BigInt", "bigint", "KBigInt"),
    ("BigRat", "bigrat", "KBigRat"),
    ("FixedPoint", "fixed", "KFixed"),
    ("Float64", "float64", "KFloat64"),
    ("Float32", "float32", "KFloat32"),
];

#[test]
fn the_reserved_names_give_the_ground_kinds() {
    let installed = install(&lits(false));
    for (name, _, _) in SORTS {
        let category = installed
            .core
            .categories
            .iter()
            .find(|category| category.name == name)
            .expect("the sort is declared");
        assert_eq!(GroundKind::of(category).map(GroundKind::name), Some(name));
    }
}

/// Each scalar that has a written form, written as rholang writes it. The
/// term holds a slot, and beside it are the kind and the text, unchanged.
#[test]
fn each_scalar_written() {
    let installed = install(&lits(false));
    for (template, expected) in [
        ("bool(true)", "KBool(^free(lit0)) with Bool true"),
        ("bool(false)", "KBool(^free(lit0)) with Bool false"),
        ("int(7)", "KInt(^free(lit0)) with Int 7"),
        ("int(-7)", "KInt(^free(lit0)) with Int -7"),
        ("int(7i64)", "KInt(^free(lit0)) with Int 7i64"),
        ("int( -9223372036854775808 )", "KInt(^free(lit0)) with Int -9223372036854775808"),
        ("string(\"\")", "KString(^free(lit0)) with String \"\""),
        ("string(\"a\\\"b\\n\")", "KString(^free(lit0)) with String \"a\\\"b\\n\""),
        ("int32(-7i32)", "KInt32(^free(lit0)) with Int32 -7i32"),
        ("uint8(255u8)", "KUInt8(^free(lit0)) with UInt8 255u8"),
        ("uint16(7u16)", "KUInt16(^free(lit0)) with UInt16 7u16"),
        ("uint32(7u32)", "KUInt32(^free(lit0)) with UInt32 7u32"),
        (
            "uint64(18446744073709551615u64)",
            "KUInt64(^free(lit0)) with UInt64 18446744073709551615u64",
        ),
        ("bigint(-128n)", "KBigInt(^free(lit0)) with BigInt -128n"),
        ("bigrat(3r)", "KBigRat(^free(lit0)) with BigRat 3r"),
        ("fixed(1.239p2)", "KFixed(^free(lit0)) with FixedPoint 1.239p2"),
        ("fixed(-.5p1)", "KFixed(^free(lit0)) with FixedPoint -.5p1"),
        ("float64(-1.5e3f64)", "KFloat64(^free(lit0)) with Float64 -1.5e3f64"),
        ("float32(.5f32)", "KFloat32(^free(lit0)) with Float32 .5f32"),
    ] {
        assert_eq!(term(&installed, template, NONE), expected, "{template}");
    }
}

/// Whether a value fits its kind is the node's to say, from the same text.
#[test]
fn the_driver_does_not_judge_a_value() {
    let installed = install(&lits(false));
    for (template, expected) in [
        ("uint8(256u8)", "KUInt8(^free(lit0)) with UInt8 256u8"),
        ("int(9223372036854775808)", "KInt(^free(lit0)) with Int 9223372036854775808"),
        ("float32(1e99f32)", "KFloat32(^free(lit0)) with Float32 1e99f32"),
        ("fixed(1p4294967296)", "KFixed(^free(lit0)) with FixedPoint 1p4294967296"),
    ] {
        assert_eq!(term(&installed, template, NONE), expected, "{template}");
    }
}

/// Each of the fourteen sorts through a hole, with the sort written and
/// without. `ByteArray` has no other way in.
#[test]
fn each_scalar_through_a_hole() {
    let installed = install(&lits(false));
    for (sort, word, constructor) in SORTS {
        let template = format!("{word}(${{0}})");
        let expected = format!("{constructor}(^free(h0))");
        assert_eq!(term(&installed, &template, &[None]), expected, "{template}");
        assert_eq!(term(&installed, &template, &[Some(sort)]), expected, "{template}");
        let other = if sort == "Bool" { "Int" } else { "Bool" };
        assert_eq!(term(&installed, &template, &[Some(other)]), "refused: Syntax", "{template}");
    }
    assert_eq!(
        term(&installed, "(${0})-${1}", &[Some("E"), Some("Int")]),
        "Sub(Paren(^free(h0)), Num(^free(h1)))"
    );
    assert_eq!(term(&installed, "(${0})", &[None]), "refused: HoleSort");
    assert_eq!(
        term(&installed, "int(${0})-7", &[None]),
        "Sub(KInt(^free(h0)), Num(^free(lit0))) with Int 7"
    );
}

/// "As rholang writes it": the form of the token must be the form of the
/// sort. A width the node does not have is refused with the node's text.
#[test]
fn the_written_form_must_be_the_form_of_the_sort() {
    let installed = install(&lits(false));
    for (template, expected) in [
        ("int32(7)", "refused: written as Int, taken Int32"),
        ("int32(7i64)", "refused: written as Int, taken Int32"),
        ("int(7i32)", "refused: written as Int32, taken Int"),
        ("uint8(7)", "refused: written as Int, taken UInt8"),
        ("uint8(7u16)", "refused: written as UInt16, taken UInt8"),
        ("bigint(7)", "refused: written as Int, taken BigInt"),
        ("bigrat(7n)", "refused: written as BigInt, taken BigRat"),
        ("float64(1.5f32)", "refused: written as Float32, taken Float64"),
        ("fixed(1.5f64)", "refused: written as Float64, taken FixedPoint"),
        ("string(true)", "refused: written as Bool, taken String"),
        ("bool(\"true\")", "refused: written as String, taken Bool"),
        ("bytes(\"ab\")", "refused: written as String, taken ByteArray"),
        ("string(\"a\\qb\")", "refused: NoToken"),
        ("string(\"a)", "refused: NoToken"),
        ("float64(1.5)", "refused: written as Int, taken Float64"),
        (
            "int(7i8)",
            "refused: Integer width i8 is not supported by this interpreter: only i32, i64, u8, \
             u16, u32 and u64 integers are supported, found 7i8",
        ),
        (
            "float64(1f128)",
            "refused: Float width f128 is not supported: only f32 and f64 floats are supported, \
             found 1f128",
        ),
    ] {
        assert_eq!(term(&installed, template, NONE), expected, "{template}");
    }
}

/// A scalar that begins with `-` is read only where the table takes a
/// literal. After an operand, in a theory with no juxtaposition, it does
/// not, and the `-` is the theory's own.
#[test]
fn a_sign_is_read_only_where_the_table_takes_a_literal() {
    let installed = install(&lits(false));
    for (template, expected) in [
        ("7-1", "Sub(Num(^free(lit0)), Num(^free(lit1))) with Int 7; Int 1"),
        ("7 -1", "Sub(Num(^free(lit0)), Num(^free(lit1))) with Int 7; Int 1"),
        ("7 - 1", "Sub(Num(^free(lit0)), Num(^free(lit1))) with Int 7; Int 1"),
        ("7--1", "Sub(Num(^free(lit0)), Num(^free(lit1))) with Int 7; Int -1"),
        ("7 - -1", "Sub(Num(^free(lit0)), Num(^free(lit1))) with Int 7; Int -1"),
        ("-7-1", "Sub(Num(^free(lit0)), Num(^free(lit1))) with Int -7; Int 1"),
        (
            "-7--1-1",
            "Sub(Sub(Num(^free(lit0)), Num(^free(lit1))), Num(^free(lit2))) with Int -7; Int \
             -1; Int 1",
        ),
        (
            "int(-7)-int(-1)",
            "Sub(KInt(^free(lit0)), KInt(^free(lit1))) with Int -7; Int -1",
        ),
        ("7---1", "refused: Syntax"),
        ("uint8(-7u8)", "refused: Syntax"),
    ] {
        assert_eq!(term(&installed, template, NONE), expected, "{template}");
    }
}

/// TD-41: where the state takes both the theory's `-` and a signed literal,
/// the `-` is the operator. With a juxtaposition in the theory the table
/// does take a literal after an operand, and still `7-1`, `7 -1` and `7 - 1`
/// all subtract. A negative argument is written in the theory's grouping,
/// or comes through a hole.
#[test]
fn where_an_operator_and_a_sign_can_both_come_it_is_the_operator() {
    let installed = install(&lits(true));
    for (template, holes, expected) in [
        ("7-1", NONE, "Sub(Num(^free(lit0)), Num(^free(lit1))) with Int 7; Int 1"),
        ("7 -1", NONE, "Sub(Num(^free(lit0)), Num(^free(lit1))) with Int 7; Int 1"),
        ("7 - 1", NONE, "Sub(Num(^free(lit0)), Num(^free(lit1))) with Int 7; Int 1"),
        ("7 - -1", NONE, "Sub(Num(^free(lit0)), Num(^free(lit1))) with Int 7; Int -1"),
        ("7--1", NONE, "Sub(Num(^free(lit0)), Num(^free(lit1))) with Int 7; Int -1"),
        ("-7-1", NONE, "Sub(Num(^free(lit0)), Num(^free(lit1))) with Int -7; Int 1"),
        ("7 1", NONE, "App(Num(^free(lit0)), Num(^free(lit1))) with Int 7; Int 1"),
        (
            "7 (-1)",
            NONE,
            "App(Num(^free(lit0)), Paren(Num(^free(lit1)))) with Int 7; Int -1",
        ),
        ("7 int(-1)", NONE, "App(Num(^free(lit0)), KInt(^free(lit1))) with Int 7; Int -1"),
        ("7 ${0}", &[Some("Int")][..], "App(Num(^free(lit0)), Num(^free(h0))) with Int 7"),
    ] {
        assert_eq!(term(&installed, template, holes), expected, "{template}");
    }
}

/// A theory with no ground sort reads no scalar: Monoid's `1` stays its
/// keyword, and a string is no token.
#[test]
fn a_theory_with_no_ground_sort_reads_no_scalar() {
    let installed = install(
        r#"Theory Monoid() { Types { Elem; } Exports { Elem; } Terms {
            One  . |- "1" : Elem;
            Mult . x:Elem, y:Elem |- "(" x "*" y ")" : Elem; } }"#,
    );
    let at = sort(&installed.core, "Elem");
    let parse = |template: &str| {
        parse_template(&installed.table, &installed.core, at, &pieces(template), &[])
    };
    assert_eq!(parse("(1*1)").map(|parsed| parsed.literals.len()), Ok(0));
    assert_eq!(parse("\"a\""), Err(DriverError::NoToken { at: 0 }));
    assert_eq!(parse("-1"), Err(DriverError::NoToken { at: 0 }));
}

/// A slot is closed, so it may stand under a binder. A hole may not.
#[test]
fn a_written_scalar_may_stand_under_a_binder() {
    use mettail_rholang_codegen::{dynamic_syntax_to_ground_term_with_slots, BinderScope};
    use std::collections::BTreeSet;

    let language = mettail_elab::elaborate_theory_language(
        r#"Theory LambdaInt() { Types { Term; noadmit Int = i64; } Exports { Term; } Terms {
            Lam . ^x.b:[Term -> Term] |- "(" "lam" x "." b ")" : Term;
            App . f:Term, a:Term |- "(" f a ")" : Term;
            Num . v:Int |- v : Term; } }"#,
    )
    .unwrap_or_else(|diagnostic| panic!("the theory elaborates: {diagnostic}"));
    let core = language.grammar_core;
    let table = mettail_lalr::build(&core)
        .expect("the table is built")
        .table;
    let scopes = [BinderScope {
        constructor: "Lam".to_string(),
        binder: "x".to_string(),
        body: "b".to_string(),
    }];
    let binders = BinderTable::new(&core, &scopes).expect("the binder is placed");
    let at = sort(&core, "Term");
    let convert = |template: &str, holes: &[RuntimeTemplateHole], with_slots: bool| {
        let parsed =
            parse_template(&table, &core, at, &pieces(template), holes).expect("it parses");
        let mut names: BTreeMap<u32, String> = holes
            .iter()
            .map(|hole| (hole.id, format!("h{}", hole.id)))
            .collect();
        let mut slots = BTreeSet::new();
        for (index, literal) in parsed.literals.iter().enumerate() {
            names.insert(literal.slot, format!("lit{index}"));
            slots.insert(literal.slot);
        }
        let mut work = 0;
        let mut cancelled = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, 1_000_000, 1_000_000, &mut cancelled);
        let result = if with_slots {
            dynamic_syntax_to_ground_term_with_slots(
                &parsed.term,
                &core,
                &names,
                &binders,
                &slots,
                &mut budget,
            )
        } else {
            dynamic_syntax_to_ground_term_with_binders(
                &parsed.term,
                &core,
                &names,
                &binders,
                &mut budget,
            )
        };
        (
            result
                .map(|term| show(&term))
                .map_err(|error| format!("{error:?}")),
            work,
        )
    };
    let hole = [RuntimeTemplateHole { id: 0, category: Some(at) }];

    let (told, told_work) = convert("(lam x.(x 7))", &[], true);
    assert_eq!(
        told.as_deref(),
        Ok("Lam(^dynamic-binder, App(^dynamic-bound:0, Num(^free(lit0))))")
    );
    assert_eq!(convert("(lam x.(x 7))", &[], false).0, Err("HoleUnderBinder(0)".to_string()));
    assert_eq!(
        convert("(lam x.(x ${0}))", &hole, true).0,
        Err("HoleUnderBinder(0)".to_string())
    );
    assert_eq!(
        convert("(lam x.(${0} 7))", &hole, true).0,
        Err("HoleUnderBinder(0)".to_string())
    );
    assert_eq!(
        convert("((lam x.x) 7)", &[], false).0.as_deref(),
        Ok("App(Lam(^dynamic-binder, ^dynamic-bound:0), Num(^free(lit0)))")
    );
    let (outside, outside_work) = convert("((lam x.x) 7)", &[], true);
    assert_eq!(outside, convert("((lam x.x) 7)", &[], false).0);
    assert_eq!(outside_work, convert("((lam x.x) 7)", &[], false).1);
    assert!(told_work > 0);
}

/// TD-41 covers every token of the theory that begins with `-`. In a
/// theory with a prefix minus, `-7` at the start is the operator on `7`.
/// The literal `-7` is written where the table takes an `Int` and no
/// operator, here the argument of `int(`, or comes through a hole. The
/// theory's parentheses do not help: inside them the operator can come too.
#[test]
fn a_prefix_minus_of_the_theory_is_the_operator() {
    let installed = install(
        r#"Theory Negated() { Types { E; noadmit Int = i64; } Exports { E; } Terms {
            Num . v:Int |- v : E;
            KInt . v:Int |- "int(" v ")" : E;
            Neg . x:E |- "-" x : E;
            Paren . x:E |- "(" x ")" : E; } }"#,
    );
    for (template, holes, expected) in [
        ("-7", NONE, "Neg(Num(^free(lit0))) with Int 7"),
        ("- 7", NONE, "Neg(Num(^free(lit0))) with Int 7"),
        ("--7", NONE, "Neg(Neg(Num(^free(lit0)))) with Int 7"),
        ("(-7)", NONE, "Paren(Neg(Num(^free(lit0)))) with Int 7"),
        ("int(-7)", NONE, "KInt(^free(lit0)) with Int -7"),
        ("-int(-7)", NONE, "Neg(KInt(^free(lit0))) with Int -7"),
        ("${0}", &[Some("Int")][..], "Num(^free(h0))"),
        ("-${0}", &[Some("Int")][..], "Neg(Num(^free(h0)))"),
        ("7", NONE, "Num(^free(lit0)) with Int 7"),
    ] {
        assert_eq!(term(&installed, template, holes), expected, "{template}");
    }
}
