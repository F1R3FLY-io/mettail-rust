use mettail_elab::elaborate_theory_language;
use mettail_grammar_core::{
    BuiltinToken, Carrier, CategoryId, GrammarCoreV1, TokenId, TokenPattern,
};
use mettail_lalr::{
    build, Action, Built, Conflict, Lookahead, Refusal, RuleKind, Table, MAX_SET_UNIONS, MAX_STATES,
};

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
const UNDECLARED: &str = "fun arg : Term;";

fn system_f_declared() -> String {
    assert!(SYSTEM_F.contains(UNDECLARED));
    SYSTEM_F.replace(UNDECLARED, "fun arg : Term left prefix(20);")
}

fn core(source: &str) -> GrammarCoreV1 {
    elaborate_theory_language(source)
        .unwrap_or_else(|diagnostic| panic!("the theory elaborates: {diagnostic}"))
        .grammar_core
}

fn admitted() -> Vec<(&'static str, String)> {
    vec![
        ("Monoid", MONOID.to_string()),
        ("Lambda", LAMBDA.to_string()),
        ("RegexNullable", REGEX.to_string()),
        ("SystemF, App declared left", system_f_declared()),
        ("Overloaded", OVERLOADED.to_string()),
        ("Withheld", WITHHELD.to_string()),
    ]
}

fn sort(core: &GrammarCoreV1, name: &str) -> CategoryId {
    core.categories
        .iter()
        .find(|category| category.name == name)
        .unwrap_or_else(|| panic!("no sort {name}"))
        .id
}

fn identifier(core: &GrammarCoreV1) -> Option<TokenId> {
    core.tokens
        .iter()
        .find(|token| matches!(token.pattern, TokenPattern::Builtin(BuiltinToken::Identifier)))
        .map(|token| token.id)
}

fn word(core: &GrammarCoreV1, text: &str) -> Lookahead {
    if let Some(name) = text.strip_prefix("_:") {
        return Lookahead::Hole(sort(core, name));
    }
    if text.starts_with('"') {
        let scalar = core
            .categories
            .iter()
            .find(|category| matches!(category.carrier, Carrier::Builtin(_)))
            .expect("a sort with a built-in carrier");
        return Lookahead::Literal(scalar.id);
    }
    let literal = core
        .tokens
        .iter()
        .find(|token| matches!(&token.pattern, TokenPattern::Literal(literal) if literal == text));
    match literal {
        Some(token) => Lookahead::Token(token.id),
        None => Lookahead::Token(identifier(core).expect("an identifier token")),
    }
}

#[derive(Debug, PartialEq, Eq)]
struct Run {
    shifts: usize,
    reductions: usize,
    tree: String,
}

fn parse(table: &Table, core: &GrammarCoreV1, at: &str, text: &str) -> Result<Run, usize> {
    let input: Vec<Lookahead> = text
        .split_whitespace()
        .map(|text| word(core, text))
        .chain([Lookahead::End])
        .collect();
    let mut states = vec![table.start(sort(core, at)).expect("a start state")];
    let mut trees: Vec<String> = Vec::new();
    let (mut position, mut shifts, mut reductions) = (0, 0, 0);
    loop {
        let state = *states.last().expect("a state");
        match table.action(state, input[position]) {
            None => return Err(position),
            Some(Action::Accept) => {
                assert_eq!(trees.len(), 1);
                return Ok(Run {
                    shifts,
                    reductions,
                    tree: trees.remove(0),
                });
            },
            Some(Action::Shift(to)) => {
                states.push(to);
                position += 1;
                shifts += 1;
            },
            Some(Action::Reduce(id)) => {
                reductions += 1;
                let rule = table.rule(id).expect("a rule");
                states.truncate(states.len() - rule.right.len());
                let fields = rule
                    .right
                    .iter()
                    .filter(|symbol| matches!(symbol, mettail_lalr::Symbol::Sort(_)))
                    .count();
                let children = trees.split_off(trees.len() - fields);
                let head = match rule.kind {
                    RuleKind::Production(production) => core
                        .productions
                        .iter()
                        .find(|candidate| candidate.id == production)
                        .expect("a production")
                        .label
                        .clone(),
                    RuleKind::Hole => "_".to_string(),
                    RuleKind::Variable => "var".to_string(),
                    RuleKind::Literal => "lit".to_string(),
                    RuleKind::Helper(_) => unreachable!("no theory here needs a helper"),
                };
                trees.push(if children.is_empty() {
                    head
                } else {
                    format!("{head}({})", children.join(","))
                });
                let under = *states.last().expect("a state");
                states.push(table.goto(under, rule.result).expect("a goto"));
            },
        }
    }
}

fn built(source: &str) -> Built {
    build(&core(source)).unwrap_or_else(|refusal| panic!("refused: {refusal}"))
}

fn conflicts(source: &str) -> Vec<Conflict> {
    match build(&core(source)) {
        Err(Refusal::Conflicts(conflicts)) => conflicts,
        other => panic!("expected conflicts, got {other:?}"),
    }
}

#[test]
fn every_theory_we_have_is_admitted_and_built_the_same_twice() {
    for (name, source) in admitted() {
        let first = built(&source);
        let second = built(&source);
        assert_eq!(first.table.check(), Ok(()), "{name}");
        assert_eq!(first.table.to_bytes(), second.table.to_bytes(), "{name}");
        assert_eq!(first.counts, second.counts, "{name}");
        assert_eq!(Table::from_bytes(&first.table.to_bytes()).as_ref(), Ok(&first.table), "{name}");
        let core = core(&source);
        println!(
            "COUNTS {name}: productions {} with {} right-hand symbols; {:?}",
            core.productions.len(),
            core.productions
                .iter()
                .map(|production| production.syntax.len())
                .sum::<usize>(),
            first.counts
        );
    }
}

#[test]
fn a_ground_term_has_one_parse_and_its_cost_is_counted() {
    let cases: Vec<(&str, String, &str, &str, &str)> = vec![
        ("Monoid", MONOID.to_string(), "Elem", "1", "One"),
        (
            "Monoid",
            MONOID.to_string(),
            "Elem",
            "( 1 * ( 1 * 1 ) )",
            "Mult(One,Mult(One,One))",
        ),
        ("Lambda", LAMBDA.to_string(), "Term", "( lam x . x )", "Lam(var)"),
        (
            "Lambda",
            LAMBDA.to_string(),
            "Term",
            "( ( lam x . x ) ( lam y . y ) )",
            "App(Lam(var),Lam(var))",
        ),
        ("Regex", REGEX.to_string(), "Pattern", ". *", "PStar(PAny)"),
        (
            "Regex",
            REGEX.to_string(),
            "Pattern",
            ". . | . * .",
            "PAlt(PConcat(PAny,PAny),PConcat(PStar(PAny),PAny))",
        ),
        ("Regex", REGEX.to_string(), "Pattern", ". | . | .", "PAlt(PAlt(PAny,PAny),PAny)"),
        (
            "Regex",
            REGEX.to_string(),
            "Pattern",
            ". . .",
            "PConcat(PConcat(PAny,PAny),PAny)",
        ),
        ("Regex", REGEX.to_string(), "Pattern", "\"a\" ?", "POptional(PLiteral(lit))"),
        (
            "Regex",
            REGEX.to_string(),
            "Computation",
            "nEval( . * , nNil )",
            "NEval(PStar(PAny),NNil)",
        ),
        ("SystemF", system_f_declared(), "Term", "k y", "App(K,Y)"),
        ("SystemF", system_f_declared(), "Term", "k y y y", "App(App(App(K,Y),Y),Y)"),
        ("Overloaded", OVERLOADED.to_string(), "Box", "box ( l )", "BoxLeft(LeftOne)"),
        ("Overloaded", OVERLOADED.to_string(), "Box", "box ( r )", "BoxRight(RightOne)"),
        ("Withheld", WITHHELD.to_string(), "Proc", "wrap ( go )", ""),
    ];
    for (name, source, at, text, tree) in cases {
        let core = core(&source);
        let table = built(&source).table;
        let run = parse(&table, &core, at, text)
            .unwrap_or_else(|position| panic!("{name}: `{text}` stops at word {position}"));
        println!(
            "PARSE {name} `{text}`: {} tokens shifted, {} reductions, {}",
            run.shifts, run.reductions, run.tree
        );
        assert_eq!(run.shifts, text.split_whitespace().count(), "{name} `{text}`");
        if !tree.is_empty() {
            assert_eq!(run.tree, tree, "{name} `{text}`");
        }
    }
}

#[test]
fn a_chain_of_two_hundred_applications_parses_in_linear_work_once_app_is_declared() {
    let source = system_f_declared();
    let core = core(&source);
    let table = built(&source).table;
    let text = format!("k{}", " y".repeat(200));
    let run = parse(&table, &core, "Term", &text).expect("it parses");
    assert_eq!((run.shifts, run.reductions), (201, 401));
}

#[test]
fn undeclared_juxtaposition_is_refused_naming_the_production() {
    let found = conflicts(SYSTEM_F);
    assert!(!found.is_empty());
    for conflict in &found {
        let Conflict::ShiftReduce { reduce, why, .. } = conflict else {
            panic!("a reduce-reduce conflict: {conflict}")
        };
        assert_eq!(reduce.production, "App");
        assert_eq!(why, "App has no declared associativity and binding power");
    }
    let message = Refusal::Conflicts(found.clone()).to_string();
    println!("REFUSAL {message}");
    assert!(message.starts_with("the grammar is not LALR(1): shift-reduce conflict in state "));
    assert_eq!(conflicts(SYSTEM_F), found, "the report is the same on a second build");
}

#[test]
fn an_identifier_is_a_variable_only_in_a_sort_some_binder_binds() {
    let lambda = core(LAMBDA);
    let table = built(LAMBDA).table;
    assert!(table
        .rules
        .iter()
        .any(|rule| rule.kind == RuleKind::Variable));
    let name = Lookahead::Token(identifier(&lambda).expect("an identifier token"));
    let start = table.start(sort(&lambda, "Term")).expect("a start state");
    assert!(table.action(start, name).is_some());

    for (label, source) in [("Overloaded", OVERLOADED), ("Monoid", MONOID), ("Withheld", WITHHELD)]
    {
        let core = core(source);
        let table = built(source).table;
        assert!(
            table
                .rules
                .iter()
                .all(|rule| rule.kind != RuleKind::Variable),
            "{label} binds nothing"
        );
        if let Some(identifier) = identifier(&core) {
            let anywhere = (0..table.states() as u32).any(|state| {
                table
                    .expected(mettail_lalr::StateId(state))
                    .any(|lookahead| lookahead == Lookahead::Token(identifier))
            });
            assert!(!anywhere, "{label}: no state reads an identifier");
        }
    }
    let overloaded = core(OVERLOADED);
    let table = built(OVERLOADED).table;
    assert_eq!(parse(&table, &overloaded, "Box", "box ( x )"), Err(2));
}

const WORDS: [&str; 10] = ["c1", "c3", "c4", "c9", "c10", "c39", "c40", "c99", "c100", "c399"];

#[test]
fn a_keyword_with_a_shorter_keyword_as_prefix_reads_once() {
    let constants: String = WORDS
        .iter()
        .map(|word| format!("    K{} . |- \"{word}\" : Elem;\n", &word[1..]))
        .collect();
    let source = format!(
        "Theory Words() {{ Types {{ Elem; }} Exports {{ Elem; }} Terms {{\n{constants}    \
         Pair . x:Elem, y:Elem |- \"(\" x y \")\" : Elem; }} }}"
    );
    let core = core(&source);
    let table = built(&source).table;
    for text in WORDS {
        let token = core
            .tokens
            .iter()
            .find(
                |token| matches!(&token.pattern, TokenPattern::Literal(literal) if literal == text),
            )
            .unwrap_or_else(|| panic!("{text} is a token of its own"));
        let identifier = core.tokens.iter().find(|candidate| {
            matches!(candidate.pattern, TokenPattern::Builtin(BuiltinToken::Identifier))
        });
        if let Some(identifier) = identifier {
            assert!(token.priority > identifier.priority, "{text} ranks above an identifier");
        }
        let run = parse(&table, &core, "Elem", text).expect("it parses");
        assert_eq!(run.tree, format!("K{}", &text[1..]));
    }
    assert_eq!(
        parse(&table, &core, "Elem", "( c10 c399 )").map(|run| run.tree),
        Ok("Pair(K10,K399)".to_string())
    );
    assert_eq!(parse(&table, &core, "Elem", "c2"), Err(0), "c2 is no keyword and no variable");
}

#[test]
fn a_shift_serving_productions_that_differ_leaves_the_conflict() {
    let source = r#"Theory Tie() { Types { E; } Exports { E; } Terms {
        V   . |- "v" : E;
        Neg . x:E |- "-" x : E nonassoc prefix(40);
        Sub . x:E, y:E |- x "-" y : E left prefix(10);
        Jux . x:E, y:E |- x y : E left prefix(20); } }"#;
    let found = conflicts(source);
    let tie = found
        .iter()
        .find_map(|conflict| match conflict {
            Conflict::ShiftReduce { on, shift, why, .. } if on == "`-`" && shift.len() > 1 => {
                Some((shift.clone(), why.clone()))
            },
            _ => None,
        })
        .expect("a conflict on `-` whose shift serves two productions");
    let served: Vec<&str> = tie
        .0
        .iter()
        .map(|claim| claim.production.as_str())
        .collect();
    assert_eq!(served, ["Sub", "Jux"]);
    assert_eq!(
        tie.1,
        "the shift serves Sub and Jux, which differ in binding power or associativity"
    );
}

#[test]
fn a_reduce_reduce_conflict_is_never_resolved() {
    let source = r#"Theory Twice() { Types { E; A; B; } Exports { E; } Terms {
        FromA . a:A |- a : E left prefix(10);
        FromB . b:B |- b : E left prefix(20);
        OneA  . |- "x" : A;
        OneB  . |- "x" : B; } }"#;
    let found = conflicts(source);
    assert!(found.iter().any(|conflict| matches!(
        conflict,
        Conflict::ReduceReduce { rules, .. } if rules == &["OneA".to_string(), "OneB".to_string()]
    )));
}

#[test]
fn a_grammar_whose_automaton_passes_the_cap_is_refused_promptly() {
    let productions: String = (0..400)
        .map(|index| {
            let tokens = format!("\"p{index}\" {}", "\"x\" ".repeat(11));
            format!("    P{index} . |- {tokens}: Big;\n")
        })
        .collect();
    let source = format!(
        "Theory Big() {{ Types {{ Big; }} Exports {{ Big; }} Terms {{\n{productions} }} }}"
    );
    assert!(source.len() < 65_536);
    let core = core(&source);
    let start = std::time::Instant::now();
    let refusal = build(&core).expect_err("more than the cap");
    println!("CAP {refusal} in {:?}", start.elapsed());
    assert_eq!(refusal, Refusal::TooLarge { what: "states", limit: MAX_STATES });
    assert_eq!(refusal.to_string(), "the grammar's automaton has more than 4096 states");
    assert!(start.elapsed().as_secs() < 5);
}

#[test]
fn each_syntax_item_with_no_table_form_is_refused_naming_it_and_the_production() {
    use mettail_grammar_core::{CollectionKind, SyntaxItem};
    let base = core(MONOID);
    let elem = sort(&base, "Elem");
    let one = || vec![SyntaxItem::Category { category: elem, slot: "x".to_string() }];
    let items: Vec<(SyntaxItem, &str)> = vec![
        (
            SyntaxItem::Binder {
                slot: "xs".to_string(),
                category: elem,
                multiple: true,
            },
            "a binder of several names",
        ),
        (
            SyntaxItem::Collection {
                slot: "xs".to_string(),
                key: None,
                element: elem,
                separator: String::new(),
                kind: CollectionKind::List,
                key_value_separator: None,
                trailing_separator: false,
            },
            "a collection with no separator",
        ),
        (
            SyntaxItem::Repeat {
                body: one(),
                separator: ",".to_string(),
                kind: CollectionKind::List,
            },
            "a repeat",
        ),
        (SyntaxItem::Sequence(one()), "a sequence"),
        (
            SyntaxItem::Zip {
                left_slot: "xs".to_string(),
                right_slot: "ys".to_string(),
                left_kind: CollectionKind::List,
                right_kind: CollectionKind::List,
                body: one(),
            },
            "a zip",
        ),
        (SyntaxItem::Optional(one()), "an optional part"),
        (
            SyntaxItem::Separated {
                source: Box::new(SyntaxItem::Category { category: elem, slot: "x".to_string() }),
                separator: ",".to_string(),
            },
            "a separated list",
        ),
        (
            SyntaxItem::Mapped {
                source: Box::new(SyntaxItem::Category { category: elem, slot: "x".to_string() }),
                bindings: vec!["x".to_string()],
                body: one(),
            },
            "a mapped part",
        ),
        (
            SyntaxItem::ForeignLanguage {
                slot: "code".to_string(),
                open: "{|".to_string(),
                close: "|}".to_string(),
            },
            "a foreign-language part",
        ),
        (SyntaxItem::Guard { slot: "g".to_string() }, "a guard"),
    ];
    assert_eq!(items.len(), 10);
    for (item, named) in items {
        let mut core = base.clone();
        let mult = core
            .productions
            .iter_mut()
            .find(|production| production.label == "Mult")
            .expect("Mult");
        mult.syntax.insert(1, item);
        let refusal = build(&core).expect_err("no table form");
        assert_eq!(
            refusal,
            Refusal::Unsupported {
                production: "Mult".to_string(),
                item: named
            }
        );
        assert_eq!(
            refusal.to_string(),
            format!("production Mult has {named}, which has no table form yet")
        );
    }
    let mut core = base.clone();
    core.tokens
        .retain(|token| !matches!(token.pattern, TokenPattern::Builtin(BuiltinToken::Identifier)));
    core.productions[0].syntax.push(SyntaxItem::Binder {
        slot: "x".to_string(),
        category: elem,
        multiple: false,
    });
    assert_eq!(
        build(&core).expect_err("no identifier to bind").to_string(),
        "production One binds a name and the grammar has no identifier token"
    );
}

#[test]
fn the_six_admitted_theories_build_with_their_recorded_counts() {
    let recorded = [
        ("Monoid", (9, 9, 14, 16, 34)),
        ("Lambda", (13, 14, 21, 26, 58)),
        ("RegexNullable", (73, 101, 243, 558, 4_688)),
        ("SystemF, App declared left", (17, 20, 37, 72, 238)),
        ("Overloaded", (17, 19, 18, 32, 54)),
        ("Withheld", (9, 9, 12, 16, 32)),
    ];
    for ((name, source), (expected, counts)) in admitted().into_iter().zip(recorded) {
        assert_eq!(name, expected);
        let built = built(&source).counts;
        assert_eq!(
            (
                built.states,
                built.kernel_items,
                built.goto_computations,
                built.propagation_steps,
                built.set_unions
            ),
            counts,
            "{name}: states, kernel items, goto computations, propagation steps, set unions"
        );
    }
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

#[test]
fn a_grammar_whose_construction_passes_the_cap_on_set_unions_is_refused_promptly() {
    let under = built(&operators(30)).counts;
    assert_eq!(under.set_unions, 987_010);
    assert!(under.set_unions <= MAX_SET_UNIONS);
    assert!(under.states < MAX_STATES);

    for count in [31, 100, 150, 178] {
        let core = core(&operators(count));
        let start = std::time::Instant::now();
        let refusal = build(&core).expect_err("more set unions than the cap");
        println!("UNIONS {count} operators: {refusal} in {:?}", start.elapsed());
        assert_eq!(
            refusal,
            Refusal::TooLarge {
                what: "set unions",
                limit: MAX_SET_UNIONS
            },
            "{count} operators"
        );
        assert_eq!(refusal.to_string(), "the grammar's automaton has more than 1048576 set unions");
        assert!(start.elapsed().as_secs() < 20, "{count} operators");
        assert_eq!(build(&core), Err(refusal), "the same refusal on a second build");
    }
}

#[test]
fn a_sort_has_a_scalar_kind_and_a_literal_rule_only_for_a_rholang_carrier() {
    use mettail_grammar_core::ScalarKind;
    let source = r#"Theory Kinds() { Types { E; noadmit Text = String; noadmit Small = i8; noadmit Raw = Bytes; noadmit Wide = u64; }
      Exports { E; } Terms {
        T . t:Text |- "t(" t ")" : E;
        S . s:Small |- "s(" s ")" : E;
        R . r:Raw |- "r(" r ")" : E;
        W . w:Wide |- "w(" w ")" : E; } }"#;
    let core = core(source);
    let kind = |name: &str| core.categories[sort(&core, name).0 as usize].scalar;
    assert_eq!(kind("E"), None);
    assert_eq!(kind("Text"), Some(ScalarKind::String));
    assert_eq!(kind("Small"), None);
    assert_eq!(kind("Raw"), Some(ScalarKind::ByteArray));
    assert_eq!(kind("Wide"), Some(ScalarKind::UInt64));

    let table = built(source).table;
    let literal_rule = |name: &str| {
        let id = sort(&core, name);
        table
            .rules
            .iter()
            .any(|rule| rule.kind == RuleKind::Literal && rule.result == id)
    };
    assert!(literal_rule("Text"));
    assert!(literal_rule("Wide"));
    assert!(!literal_rule("Small"), "i8 is not a rholang type");
    assert!(!literal_rule("Raw"), "a ByteArray has no written form");
    assert!(!literal_rule("E"));
}
