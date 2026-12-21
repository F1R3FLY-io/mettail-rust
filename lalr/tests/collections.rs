//! The helper rules of a collection: their shape, their sharing and their
//! refusals.
//!
//!     cargo test -p mettail-lalr --test collections

use std::collections::BTreeSet;

use mettail_grammar_core::{CategoryId, GrammarCoreV1, SyntaxItem};
use mettail_lalr::{
    build, build_with, Options, Refusal, RuleKind, Symbol, Table, HELPER_FIRST, HELPER_NEXT,
    HELPER_TRAILING, HELPER_WHOLE,
};

const THEORY: &str = r#"Theory C() { Types { T; noadmit El; } Exports { T; } Terms {
    Use . x:El |- "use(" x ")" : T;
    ENil . |- "Nil" : El;
    EList . xs:List(El) |- "[" xs.*sep(",") "]" : El;
    ESet . xs:Set(El) |- "Set" "(" xs.*sep(",") ")" : El;
    EBars . xs:List(El) |- "<" xs.*sep("|") ">" : El;
} }"#;

fn core() -> GrammarCoreV1 {
    mettail_elab::elaborate_theory_language(THEORY)
        .unwrap_or_else(|diagnostic| panic!("the theory elaborates: {diagnostic}"))
        .grammar_core
}

/// Each rule of a kind, as "result <- right", with sorts by name, helper
/// sorts as `#n`, and tokens by text.
fn rules(core: &GrammarCoreV1, table: &Table) -> Vec<String> {
    let sorts = core.categories.len() as u32;
    let sort = |id: CategoryId| match core.categories.iter().find(|category| category.id == id) {
        Some(category) => category.name.clone(),
        None => format!("#{}", id.0 - sorts),
    };
    table
        .rules
        .iter()
        .filter_map(|rule| {
            let kind = match rule.kind {
                RuleKind::Production(id) => core
                    .productions
                    .iter()
                    .find(|production| production.id == id)
                    .map(|production| production.label.clone())?,
                RuleKind::Helper(HELPER_FIRST) => "first".to_string(),
                RuleKind::Helper(HELPER_NEXT) => "next".to_string(),
                RuleKind::Helper(HELPER_WHOLE) => "whole".to_string(),
                RuleKind::Helper(HELPER_TRAILING) => "trailing".to_string(),
                RuleKind::Helper(other) => format!("helper {other}"),
                _ => return None,
            };
            let right: Vec<String> = rule
                .right
                .iter()
                .map(|symbol| match symbol {
                    Symbol::Sort(id) => sort(*id),
                    Symbol::Token(token) => core
                        .tokens
                        .iter()
                        .find(|definition| definition.id == *token)
                        .map_or_else(String::new, |definition| {
                            definition.name.trim_start_matches("terminal/").to_string()
                        }),
                    other => format!("{other:?}"),
                })
                .collect();
            Some(format!("{kind}: {} <- {}", sort(rule.result), right.join(" ")))
        })
        .collect()
}

#[test]
fn a_collection_is_one_rule_empty_and_one_with_a_shared_sequence() {
    let core = core();
    let built = build(&core).expect("a table");
    assert_eq!(built.table.check(), Ok(()));
    assert_eq!(
        rules(&core, &built.table),
        [
            "Use: T <- use( El )",
            "ENil: El <- Nil",
            "EList: El <- [ ]",
            "EList: El <- [ #0 ]",
            "ESet: El <- Set ( )",
            "ESet: El <- Set ( #0 )",
            "EBars: El <- < >",
            "EBars: El <- < #1 >",
            "first: #0 <- El",
            "next: #0 <- #0 , El",
            "first: #1 <- El",
            "next: #1 <- #1 | El",
        ]
    );
    assert_eq!(Table::from_bytes(&built.table.to_bytes()), Ok(built.table));
}

#[test]
fn a_trailing_separator_is_asked_for_by_production() {
    let core = core();
    let list = core
        .productions
        .iter()
        .find(|production| production.label == "EList")
        .expect("EList")
        .id;
    let options = Options {
        trailing_separator: BTreeSet::from([list]),
    };
    let built = build_with(&core, &options).expect("a table");
    assert_eq!(built.table.check(), Ok(()));
    assert_eq!(
        rules(&core, &built.table),
        [
            "Use: T <- use( El )",
            "ENil: El <- Nil",
            "EList: El <- [ ]",
            "EList: El <- [ #1 ]",
            "ESet: El <- Set ( )",
            "ESet: El <- Set ( #0 )",
            "EBars: El <- < >",
            "EBars: El <- < #2 >",
            "first: #0 <- El",
            "next: #0 <- #0 , El",
            "whole: #1 <- #0",
            "trailing: #1 <- #0 ,",
            "first: #2 <- El",
            "next: #2 <- #2 | El",
        ]
    );
    assert_eq!(Table::from_bytes(&built.table.to_bytes()), Ok(built.table));
}

#[test]
fn a_collection_with_no_separator_token_is_refused_by_name() {
    let mut core = core();
    for production in &mut core.productions {
        for item in &mut production.syntax {
            if let SyntaxItem::Separated { separator, .. } = item {
                if separator == "|" {
                    *separator = ";".to_string();
                }
            }
        }
    }
    assert_eq!(
        build(&core).map(|built| built.counts),
        Err(Refusal::Unsupported {
            production: "EBars".to_string(),
            item: "a collection whose separator is not a token",
        })
    );
}
