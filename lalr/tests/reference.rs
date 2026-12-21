use mettail_elab::elaborate_theory_language;
use mettail_lalr::build;
use std::fmt::Write;

const MONOID: &str = r#"Theory Monoid() { Types { Elem; } Exports { Elem; } Terms {
    One  . |- "1" : Elem;
    Mult . x:Elem, y:Elem |- "(" x "*" y ")" : Elem; } }"#;
const LAMBDA: &str = r#"Theory Lambda() { Types { Term; } Exports { Term; } Terms {
    Lam . ^x.b:[Term -> Term] |- "(" "lam" x "." b ")" : Term;
    App . f:Term, a:Term |- "(" f a ")" : Term; } }"#;
const REGEX: &str = include_str!("theories/regex_nullable.theory");
const SYSTEM_F: &str = include_str!("theories/juxtaposition_system_f.theory");
const OVERLOADED: &str = include_str!("theories/overloaded.theory");
const WITHHELD: &str = include_str!("theories/withheld.theory");
const REFERENCE: &str = include_str!("reference/tables.txt");

fn long_constants(productions: usize) -> String {
    let lines: String = (0..productions)
        .map(|index| format!("    P{index} . |- \"p{index}\" {}: Big;\n", "\"x\" ".repeat(11)))
        .collect();
    format!("Theory Big() {{ Types {{ Big; }} Exports {{ Big; }} Terms {{\n{lines} }} }}")
}

fn operators(count: usize) -> String {
    let lines: String = (0..count)
        .map(|index| {
            format!(
                "    Op{index} . x:E, y:E |- x \"o{index}\" y : E left prefix({});\n",
                10 + index
            )
        })
        .collect();
    format!(
        "Theory Ops() {{ Types {{ E; }} Exports {{ E; }} Terms {{\n    V . |- \"v\" : E;\n{lines} }} }}"
    )
}

fn sorts_in_a_chain(count: usize) -> String {
    let types: String = (0..count).map(|index| format!("S{index}; ")).collect();
    let lines: String = (0..count)
        .map(|index| match index + 1 < count {
            true => format!(
                "    Up{index} . x:S{} |- x : S{index} left prefix({});\n    \
                 Op{index} . x:S{index}, y:S{index} |- x \"o{index}\" y : S{index} left \
                 prefix({});\n",
                index + 1,
                500 + index,
                10 + index
            ),
            false => format!("    Leaf . |- \"v\" : S{index};\n"),
        })
        .collect();
    format!("Theory Chain() {{ Types {{ {types}}} Exports {{ S0; }} Terms {{\n{lines} }} }}")
}

fn grammars() -> Vec<(String, String)> {
    let mut all = vec![
        ("Monoid".to_string(), MONOID.to_string()),
        ("Lambda".to_string(), LAMBDA.to_string()),
        ("RegexNullable".to_string(), REGEX.to_string()),
        (
            "SystemF, App declared left".to_string(),
            SYSTEM_F.replace("fun arg : Term;", "fun arg : Term left prefix(20);"),
        ),
        ("Overloaded".to_string(), OVERLOADED.to_string()),
        ("Withheld".to_string(), WITHHELD.to_string()),
        ("SystemF, App undeclared".to_string(), SYSTEM_F.to_string()),
    ];
    for count in [10, 50, 100, 200, 300, 340, 341] {
        all.push((format!("long constants x{count}"), long_constants(count)));
    }
    for count in [10, 20, 30, 31, 50, 100, 150, 178] {
        all.push((format!("operators of one sort x{count}"), operators(count)));
    }
    for count in [10, 20, 40, 80] {
        all.push((format!("sorts in a chain x{count}"), sorts_in_a_chain(count)));
    }
    all
}

fn fingerprint(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf2_9ce4_8422_2325, |hash, byte| {
        (hash ^ u64::from(*byte)).wrapping_mul(0x0100_0000_01b3)
    })
}

#[test]
fn every_test_grammar_gives_the_table_the_first_construction_gave() {
    let mut tables = String::new();
    for (name, source) in grammars() {
        let core = elaborate_theory_language(&source)
            .unwrap_or_else(|diagnostic| panic!("{name} elaborates: {diagnostic}"))
            .grammar_core;
        match build(&core) {
            Ok(built) => {
                let bytes = built.table.to_bytes();
                writeln!(tables, "{name}\ttable\t{}\t{:016x}", bytes.len(), fingerprint(&bytes))
                    .unwrap();
                let c = built.counts;
                println!(
                    "COUNTS {name}: states {} kernel_items {} goto_computations {} propagation_steps {} set_unions {}",
                    c.states, c.kernel_items, c.goto_computations, c.propagation_steps, c.set_unions
                );
            },
            Err(refusal) => {
                writeln!(tables, "{name}\trefused\t{refusal}").unwrap();
                println!("COUNTS {name}: refused");
            },
        }
    }
    if let Ok(path) = std::env::var("LALR_REFERENCE_WRITE") {
        std::fs::write(path, &tables).unwrap();
        return;
    }
    for (found, recorded) in tables.lines().zip(REFERENCE.lines()) {
        assert_eq!(found, recorded);
    }
    assert_eq!(tables.lines().count(), REFERENCE.lines().count());
}
