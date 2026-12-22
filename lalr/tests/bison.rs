//! Bison as an oracle for the conflict verdict. Test code only: nothing
//! outside this file runs bison, and the test skips where bison is absent.

use std::collections::{BTreeMap, BTreeSet};
use std::process::Command;

use mettail_elab::elaborate_theory_language;
use mettail_grammar_core::{
    Associativity, BuiltinToken, Carrier, CategoryId, GrammarCoreV1, SyntaxItem, TokenPattern,
};
use mettail_lalr::{build, Conflict, Refusal};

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
const TWICE: &str = r#"Theory Twice() { Types { E; A; B; } Exports { E; } Terms {
    FromA . a:A |- a : E left prefix(10);
    FromB . b:B |- b : E left prefix(20);
    OneA  . |- "x" : A;
    OneB  . |- "x" : B; } }"#;
/// A list, a tuple and a set of one element sort, which share a sequence.
const COLLECTIONS: &str = r#"Theory Collections() { Types { T; noadmit El; } Exports { T; } Terms {
    Use . x:El |- "use(" x ")" : T;
    ENil . |- "Nil" : El;
    EList . xs:List(El) |- "[" xs.*sep(",") "]" : El;
    ETuple . x:El, xs:List(El) |- "(" x "," xs.*sep(",") ")" : El;
    ESet . xs:Set(El) |- "Set" "(" xs.*sep(",") ")" : El; } }"#;
/// A map from one sort to another, whose values may be lists.
const MAP: &str = r#"Theory Maps() { Types { T; noadmit K; noadmit V; } Exports { T; } Terms {
    Use . m:Map(K, V) |- "use" "{" m.*sep(",") "}" : T;
    KA . |- "a" : K;
    KB . |- "b" : K;
    VOne . |- "one" : V;
    VList . xs:List(V) |- "[" xs.*sep(",") "]" : V; } }"#;
const TIE: &str = r#"Theory Tie() { Types { E; } Exports { E; } Terms {
    V   . |- "v" : E;
    Neg . x:E |- "-" x : E nonassoc prefix(40);
    Sub . x:E, y:E |- x "-" y : E left prefix(10);
    Jux . x:E, y:E |- x y : E left prefix(20); } }"#;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Sym {
    Terminal(String),
    Sort(CategoryId),
}

struct Line {
    head: CategoryId,
    right: Vec<Sym>,
    declared: Option<(u16, Associativity)>,
}

/// The grammar as rules, written here without the builder: a collection
/// is a helper sort with `H: e | H separator e`, the production with it and
/// without it, and, where a separator may end it, `W: H | H separator`. An
/// element of a map is an entry, a helper sort with `P: key between value`. The
/// helper sorts are numbered after the grammar's own, in the order they are
/// first needed, as the builder numbers them, so that a reduction of ours
/// and of bison's is the same text.
fn lines(core: &GrammarCoreV1) -> Vec<Line> {
    let identifier = core
        .tokens
        .iter()
        .find(|token| matches!(token.pattern, TokenPattern::Builtin(BuiltinToken::Identifier)))
        .map(|token| format!("T{}", token.id.0));
    let mut bound = BTreeSet::new();
    let mut lines = Vec::new();
    let mut next = core
        .categories
        .iter()
        .map(|category| category.id.0 + 1)
        .max()
        .unwrap_or(0);
    let mut sequences: BTreeMap<(CategoryId, String), CategoryId> = BTreeMap::new();
    let mut wholes: BTreeMap<CategoryId, CategoryId> = BTreeMap::new();
    let mut pairs: BTreeMap<(CategoryId, String, CategoryId), CategoryId> = BTreeMap::new();
    let mut helpers = Vec::new();
    let terminal = |text: &str| {
        let token = core
            .tokens
            .iter()
            .find(
                |token| matches!(&token.pattern, TokenPattern::Literal(literal) if literal == text),
            )
            .expect("the separator is a token");
        Sym::Terminal(format!("T{}", token.id.0))
    };
    for production in &core.productions {
        let mut rights: Vec<Vec<Sym>> = vec![Vec::new()];
        for item in &production.syntax {
            let symbol = match item {
                SyntaxItem::Token(token) | SyntaxItem::CaptureToken { token, .. } => {
                    Sym::Terminal(format!("T{}", token.0))
                },
                SyntaxItem::Category { category, .. } => Sym::Sort(*category),
                SyntaxItem::CaptureIdent { .. } => {
                    Sym::Terminal(identifier.clone().expect("an identifier"))
                },
                SyntaxItem::Binder { category, multiple: false, .. } => {
                    bound.insert(*category);
                    Sym::Terminal(identifier.clone().expect("an identifier"))
                },
                SyntaxItem::Separated { source, separator } => {
                    let SyntaxItem::Collection {
                        key,
                        element,
                        key_value_separator,
                        trailing_separator,
                        ..
                    } = source.as_ref()
                    else {
                        panic!("no Yacc form for {item:?}");
                    };
                    let entry = match (key, key_value_separator) {
                        (None, _) => *element,
                        (Some(key), Some(between)) => *pairs
                            .entry((*key, between.clone(), *element))
                            .or_insert_with(|| {
                                let sort = CategoryId(next);
                                next += 1;
                                helpers.push(Line {
                                    head: sort,
                                    right: vec![
                                        Sym::Sort(*key),
                                        terminal(between),
                                        Sym::Sort(*element),
                                    ],
                                    declared: None,
                                });
                                sort
                            }),
                        (Some(_), None) => panic!("no Yacc form for {item:?}"),
                    };
                    let element = &entry;
                    let mut sort = *sequences
                        .entry((*element, separator.clone()))
                        .or_insert_with(|| {
                            let sort = CategoryId(next);
                            next += 1;
                            helpers.push(Line {
                                head: sort,
                                right: vec![Sym::Sort(*element)],
                                declared: None,
                            });
                            helpers.push(Line {
                                head: sort,
                                right: vec![
                                    Sym::Sort(sort),
                                    terminal(separator),
                                    Sym::Sort(*element),
                                ],
                                declared: None,
                            });
                            sort
                        });
                    if *trailing_separator {
                        let sequence = sort;
                        sort = *wholes.entry(sequence).or_insert_with(|| {
                            let sort = CategoryId(next);
                            next += 1;
                            helpers.push(Line {
                                head: sort,
                                right: vec![Sym::Sort(sequence)],
                                declared: None,
                            });
                            helpers.push(Line {
                                head: sort,
                                right: vec![Sym::Sort(sequence), terminal(separator)],
                                declared: None,
                            });
                            sort
                        });
                    }
                    let mut with = rights.clone();
                    for right in &mut with {
                        right.push(Sym::Sort(sort));
                    }
                    rights.extend(with);
                    continue;
                },
                other => panic!("no Yacc form for {other:?}"),
            };
            for right in &mut rights {
                right.push(symbol.clone());
            }
        }
        for right in rights {
            lines.push(Line {
                head: production.result,
                right,
                declared: production
                    .precedence
                    .binding_power
                    .map(|power| (power, production.precedence.associativity)),
            });
        }
    }
    lines.append(&mut helpers);
    for category in &core.categories {
        let mut leaf = |name: String| {
            lines.push(Line {
                head: category.id,
                right: vec![Sym::Terminal(name)],
                declared: None,
            })
        };
        if bound.contains(&category.id) {
            leaf(identifier.clone().expect("an identifier"));
        }
        if matches!(category.carrier, Carrier::Builtin(_)) {
            leaf(format!("LIT{}", category.id.0));
        }
        leaf(format!("HOLE{}", category.id.0));
    }
    lines
}

fn first(lines: &[Line]) -> BTreeMap<CategoryId, BTreeSet<String>> {
    let mut first: BTreeMap<CategoryId, BTreeSet<String>> = BTreeMap::new();
    loop {
        let mut changed = false;
        for line in lines {
            let add: BTreeSet<String> = match line.right.first() {
                Some(Sym::Terminal(name)) => BTreeSet::from([name.clone()]),
                Some(Sym::Sort(sort)) => first.get(sort).cloned().unwrap_or_default(),
                None => panic!("an empty production has no place in these theories"),
            };
            let set = first.entry(line.head).or_default();
            let before = set.len();
            set.extend(add);
            changed |= set.len() != before;
        }
        if !changed {
            return first;
        }
    }
}

/// The grammar as Yacc text, or why Yacc's one precedence a token cannot
/// say what our rule says.
fn yacc(core: &GrammarCoreV1) -> Result<String, String> {
    yacc_with(core, false)
}

/// With `runs`, each rule prints itself when it is reduced and the file
/// carries a lexer that reads token names from the command line.
fn yacc_with(core: &GrammarCoreV1, runs: bool) -> Result<String, String> {
    let lines = lines(core);
    let first = first(&lines);
    let mut levels: BTreeMap<u16, Associativity> = BTreeMap::new();
    let mut of_token: BTreeMap<String, u16> = BTreeMap::new();
    for line in &lines {
        let Some((power, side)) = line.declared else {
            continue;
        };
        if *levels.entry(power).or_insert(side) != side {
            return Err(format!("two associativities at binding power {power}"));
        }
        for (before, symbol) in line.right.iter().zip(line.right.iter().skip(1)) {
            let tokens = match (before, symbol) {
                (_, Sym::Terminal(name)) => BTreeSet::from([name.clone()]),
                (Sym::Sort(_), Sym::Sort(sort)) => first.get(sort).cloned().unwrap_or_default(),
                (Sym::Terminal(_), Sym::Sort(_)) => BTreeSet::new(),
            };
            for token in tokens {
                if *of_token.entry(token.clone()).or_insert(power) != power {
                    return Err(format!("{token} would need two binding powers"));
                }
            }
        }
    }
    let mut text = String::new();
    if runs {
        text.push_str(
            "%{\n#include <stdio.h>\n#include <string.h>\nint yylex(void);\n\
             void yyerror(const char *s) { (void)s; printf(\"ERROR\"); }\n\
             static char **words; static int count, at;\n%}\n",
        );
    }
    let mut terminals: BTreeSet<String> = lines
        .iter()
        .flat_map(|line| line.right.iter())
        .filter_map(|symbol| match symbol {
            Sym::Terminal(name) => Some(name.clone()),
            Sym::Sort(_) => None,
        })
        .collect();
    for category in &core.categories {
        terminals.insert(format!("START{}", category.id.0));
    }
    for power in levels.keys() {
        terminals.insert(format!("LEVEL{power}"));
    }
    text.push_str(&format!("%token {}\n", terminals.iter().cloned().collect::<Vec<_>>().join(" ")));
    for (power, side) in &levels {
        let keyword = match side {
            Associativity::Left => "%left",
            Associativity::Right => "%right",
            Associativity::NonAssociative => "%nonassoc",
        };
        let tokens: Vec<&str> = of_token
            .iter()
            .filter(|(_, level)| *level == power)
            .map(|(token, _)| token.as_str())
            .collect();
        text.push_str(&format!("{keyword} {} LEVEL{power}\n", tokens.join(" ")));
    }
    text.push_str("%start start\n%%\nstart:");
    for (index, category) in core.categories.iter().enumerate() {
        let bar = if index == 0 { "" } else { " |" };
        text.push_str(&format!("{bar} START{0} s{0}", category.id.0));
    }
    text.push_str(";\n");
    for line in &lines {
        let right: Vec<String> = line
            .right
            .iter()
            .map(|symbol| match symbol {
                Sym::Terminal(name) => name.clone(),
                Sym::Sort(sort) => format!("s{}", sort.0),
            })
            .collect();
        let precedence = match line.declared {
            Some((power, _)) => format!(" %prec LEVEL{power}"),
            None => String::new(),
        };
        let action = if runs {
            format!(" {{ printf(\"s{}:{};\"); }}", line.head.0, right.join(" "))
        } else {
            String::new()
        };
        text.push_str(&format!("s{}: {}{precedence}{action};\n", line.head.0, right.join(" ")));
    }
    if runs {
        let table: Vec<String> = terminals
            .iter()
            .map(|name| format!("{{\"{name}\", {name}}}"))
            .collect();
        text.push_str(&format!(
            "%%\nstatic struct {{ const char *name; int token; }} names[] = {{ {} }};\n\
             int yylex(void) {{\n  if (at >= count) return 0;\n  \
             for (unsigned i = 0; i < sizeof names / sizeof names[0]; i++)\n    \
             if (!strcmp(words[at], names[i].name)) {{ at++; return names[i].token; }}\n  \
             at++; return YYUNDEF;\n}}\n\
             int main(int argc, char **argv) {{ words = argv + 1; count = argc - 1; \
             return yyparse(); }}\n",
            table.join(", ")
        ));
    }
    Ok(text)
}

#[derive(Debug, PartialEq, Eq)]
struct Verdict {
    shift_reduce: usize,
    reduce_reduce: usize,
    states: usize,
}

fn bison(name: &str, text: &str) -> Verdict {
    let directory = std::env::temp_dir().join(format!("mettail-lalr-bison-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("a scratch directory");
    let grammar = directory.join(format!("{name}.y"));
    std::fs::write(&grammar, text).expect("the grammar is written");
    let report = directory.join(format!("{name}.output"));
    let output = Command::new("bison")
        .arg("-v")
        .arg("-Wno-other")
        .arg("-o")
        .arg(directory.join(format!("{name}.c")))
        .arg(&grammar)
        .output()
        .expect("bison runs");
    assert!(
        output.status.success(),
        "bison refuses {name}: {}\n{text}",
        String::from_utf8_lossy(&output.stderr)
    );
    let report = std::fs::read_to_string(report).expect("bison's report");
    let mut verdict = Verdict {
        shift_reduce: 0,
        reduce_reduce: 0,
        states: 0,
    };
    for line in report.lines() {
        let Some(rest) = line.strip_prefix("State ") else {
            continue;
        };
        let Some((_, counts)) = rest.split_once(" conflicts: ") else {
            continue;
        };
        verdict.states += 1;
        for part in counts.split(", ") {
            let (count, kind) = part.split_once(' ').expect("a count and a kind");
            let count: usize = count.parse().expect("a number");
            if kind.starts_with("shift/reduce") {
                verdict.shift_reduce += count;
            } else {
                verdict.reduce_reduce += count;
            }
        }
    }
    verdict
}

fn ours(core: &GrammarCoreV1) -> Verdict {
    let conflicts = match build(core) {
        Ok(_) => Vec::new(),
        Err(Refusal::Conflicts(conflicts)) => conflicts,
        Err(other) => panic!("refused for another reason: {other}"),
    };
    let mut states = BTreeSet::new();
    let (mut shift_reduce, mut reduce_reduce) = (0, 0);
    for conflict in &conflicts {
        match conflict {
            Conflict::ShiftReduce { state, .. } => {
                shift_reduce += 1;
                states.insert(*state);
            },
            Conflict::ReduceReduce { state, rules, .. } => {
                reduce_reduce += rules.len() - 1;
                states.insert(*state);
            },
        }
    }
    Verdict {
        shift_reduce,
        reduce_reduce,
        states: states.len(),
    }
}

fn core(source: &str) -> GrammarCoreV1 {
    elaborate_theory_language(source)
        .unwrap_or_else(|diagnostic| panic!("the theory elaborates: {diagnostic}"))
        .grammar_core
}

#[test]
fn bison_agrees_on_conflicts_for_every_theory_yacc_can_express() {
    if Command::new("bison").arg("--version").output().is_err() {
        println!("SKIPPED: bison is not installed, so the oracle did not run");
        return;
    }
    let declared = SYSTEM_F.replace("fun arg : Term;", "fun arg : Term left prefix(20);");
    let cases = [
        ("monoid", MONOID, true),
        ("lambda", LAMBDA, true),
        ("regex", REGEX, true),
        ("systemf_declared", declared.as_str(), true),
        ("overloaded", OVERLOADED, true),
        ("withheld", WITHHELD, true),
        ("systemf_undeclared", SYSTEM_F, false),
        ("twice", TWICE, false),
    ];
    for (name, source, admitted) in cases {
        let core = core(source);
        let text = yacc(&core).unwrap_or_else(|why| panic!("{name} has no Yacc form: {why}"));
        let (theirs, mine) = (bison(name, &text), ours(&core));
        println!("ORACLE {name}: bison {theirs:?}, ours {mine:?}");
        assert_eq!(theirs, mine, "{name}\n{text}");
        assert_eq!(mine.states == 0, admitted, "{name}");
    }
}

#[test]
fn a_token_that_would_need_two_binding_powers_has_no_yacc_form() {
    let why = yacc(&core(TIE)).expect_err("the tie has no Yacc form");
    assert!(why.ends_with("would need two binding powers"), "{why}");
    assert!(matches!(build(&core(TIE)), Err(Refusal::Conflicts(_))));
}

fn token_name(core: &GrammarCoreV1, word: &str) -> String {
    if word.starts_with('"') {
        let scalar = core
            .categories
            .iter()
            .find(|category| matches!(category.carrier, Carrier::Builtin(_)))
            .expect("a sort with a built-in carrier");
        return format!("LIT{}", scalar.id.0);
    }
    let token = core
        .tokens
        .iter()
        .find(|token| matches!(&token.pattern, TokenPattern::Literal(text) if text == word))
        .or_else(|| {
            core.tokens.iter().find(|token| {
                matches!(token.pattern, TokenPattern::Builtin(BuiltinToken::Identifier))
            })
        })
        .expect("a token");
    format!("T{}", token.id.0)
}

fn lookahead_of(name: &str) -> mettail_lalr::Lookahead {
    use mettail_grammar_core::TokenId;
    use mettail_lalr::Lookahead;
    if let Some(id) = name.strip_prefix("LIT") {
        Lookahead::Literal(CategoryId(id.parse().expect("a number")))
    } else if let Some(id) = name.strip_prefix("HOLE") {
        Lookahead::Hole(CategoryId(id.parse().expect("a number")))
    } else {
        Lookahead::Token(TokenId(name[1..].parse().expect("a number")))
    }
}

/// The rules our table reduces, each written as the emitter writes it.
fn our_reductions(core: &GrammarCoreV1, sort: CategoryId, names: &[String]) -> String {
    use mettail_lalr::{Action, Lookahead, Symbol};
    let table = build(core).expect("the grammar is admitted").table;
    let input: Vec<Lookahead> = names
        .iter()
        .map(|name| lookahead_of(name))
        .chain([Lookahead::End])
        .collect();
    let mut states = vec![table.start(sort).expect("a start state")];
    let (mut at, mut out) = (0, String::new());
    loop {
        let state = *states.last().expect("a state");
        match table.action(state, input[at]) {
            None => return format!("{out}ERROR"),
            Some(Action::Accept) => return out,
            Some(Action::Shift(to)) => {
                states.push(to);
                at += 1;
            },
            Some(Action::Reduce(id)) => {
                let rule = table.rule(id).expect("a rule");
                let right: Vec<String> = rule
                    .right
                    .iter()
                    .map(|symbol| match symbol {
                        Symbol::Token(token) => format!("T{}", token.0),
                        Symbol::Hole(sort) => format!("HOLE{}", sort.0),
                        Symbol::Literal(sort) => format!("LIT{}", sort.0),
                        Symbol::Sort(sort) => format!("s{}", sort.0),
                    })
                    .collect();
                out.push_str(&format!("s{}:{};", rule.result.0, right.join(" ")));
                states.truncate(states.len() - rule.right.len());
                let under = *states.last().expect("a state");
                states.push(table.goto(under, rule.result).expect("a goto"));
            },
        }
    }
}

fn bison_reductions(name: &str, text: &str, sort: CategoryId, names: &[String]) -> String {
    let directory = std::env::temp_dir().join(format!("mettail-lalr-run-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("a scratch directory");
    let grammar = directory.join(format!("{name}.y"));
    let source = directory.join(format!("{name}.c"));
    let program = directory.join(name);
    std::fs::write(&grammar, text).expect("the grammar is written");
    let made = Command::new("bison")
        .arg("-Wno-other")
        .arg("-o")
        .arg(&source)
        .arg(&grammar)
        .output()
        .expect("bison runs");
    assert!(made.status.success(), "{}", String::from_utf8_lossy(&made.stderr));
    let compiled = Command::new("cc")
        .arg("-o")
        .arg(&program)
        .arg(&source)
        .output()
        .expect("the C compiler runs");
    assert!(compiled.status.success(), "{}", String::from_utf8_lossy(&compiled.stderr));
    let run = Command::new(&program)
        .arg(format!("START{}", sort.0))
        .args(names)
        .output()
        .expect("the parser runs");
    String::from_utf8_lossy(&run.stdout).into_owned()
}

#[test]
fn the_parser_bison_generates_makes_the_same_reductions_as_our_table() {
    let missing = |program: &str| Command::new(program).arg("--version").output().is_err();
    if missing("bison") || missing("cc") {
        println!("SKIPPED: bison or a C compiler is not installed, so the oracle did not run");
        return;
    }
    let declared = SYSTEM_F.replace("fun arg : Term;", "fun arg : Term left prefix(20);");
    let cases: [(&str, &str, &str, &[&str]); 4] = [
        ("monoid", MONOID, "Elem", &["( 1 * ( 1 * 1 ) )", "( 1 1 )"]),
        ("lambda", LAMBDA, "Term", &["( ( lam x . x ) ( lam y . y ) )"]),
        (
            "regex",
            REGEX,
            "Pattern",
            &[
                ". * ?",
                ". ? *",
                ". * *",
                ". . * ?",
                ". | . * ?",
                ". * ? .",
                ". . | . * .",
                ". | . | .",
                "\"a\" ? . *",
                "| .",
            ],
        ),
        ("systemf", declared.as_str(), "Term", &["k y y y", "k ( lam x . x y ) y"]),
    ];
    for (name, source, sort, terms) in cases {
        let core = core(source);
        let text = yacc_with(&core, true).expect("a Yacc form");
        let sort = core
            .categories
            .iter()
            .find(|category| category.name == sort)
            .expect("the sort")
            .id;
        for term in terms {
            let names: Vec<String> = term
                .split_whitespace()
                .map(|word| token_name(&core, word))
                .collect();
            let (theirs, mine) =
                (bison_reductions(name, &text, sort, &names), our_reductions(&core, sort, &names));
            println!("RUN {name} `{term}`: {mine}");
            let refused = (theirs.ends_with("ERROR"), mine.ends_with("ERROR"));
            if refused.0 || refused.1 {
                assert_eq!(refused, (true, true), "{name} `{term}`: both refuse it");
            } else {
                assert_eq!(theirs, mine, "{name} `{term}`");
            }
        }
    }
}

/// One grammar with collections, with and without a separator at the end:
/// bison finds no conflict where we find none, and its parser makes the
/// same reductions, helper rules included, or refuses where ours does.
#[test]
fn bison_agrees_on_a_grammar_with_collections() {
    agree(
        ["collections", "collections_trailing"],
        COLLECTIONS,
        &[
            ("use( [ ] )", true, true),
            ("use( [ Nil ] )", true, true),
            ("use( [ Nil , Nil , Nil ] )", true, true),
            ("use( ( Nil , ) )", true, true),
            ("use( ( Nil , Nil ) )", true, true),
            ("use( ( Nil , Nil , Nil ) )", true, true),
            ("use( Set ( ) )", true, true),
            ("use( Set ( Nil , [ Nil , ( Nil , ) ] ) )", true, true),
            ("use( [ Nil , ] )", false, true),
            ("use( ( Nil , Nil , ) )", false, true),
            ("use( Set ( Nil , ) )", false, true),
            ("use( [ , ] )", false, false),
            ("use( ( Nil ) )", false, false),
            ("use( [ Nil Nil ] )", false, false),
        ],
    );
}

/// The same for a map: an entry is a key, the token between, and a value,
/// and the map is a sequence of entries.
#[test]
fn bison_agrees_on_a_grammar_with_a_map() {
    agree(
        ["map", "map_trailing"],
        MAP,
        &[
            ("use { }", true, true),
            ("use { a : one }", true, true),
            ("use { a : one , b : one }", true, true),
            ("use { a : [ one , one ] , b : [ ] , a : one }", true, true),
            ("use { a : one , }", false, true),
            ("use { a : [ one , ] }", false, true),
            ("use { a }", false, false),
            ("use { a : }", false, false),
            ("use { : one }", false, false),
            ("use { a : one b : one }", false, false),
            ("use { a : one , , }", false, false),
            ("use { , }", false, false),
            ("use { one : a }", false, false),
        ],
    );
}

/// Each term with whether it is read with no separator at the end, and
/// with one.
fn agree(names: [&str; 2], theory: &str, terms: &[(&str, bool, bool)]) {
    let missing = |program: &str| Command::new(program).arg("--version").output().is_err();
    if missing("bison") || missing("cc") {
        println!("SKIPPED: bison or a C compiler is not installed, so the oracle did not run");
        return;
    }
    let core = core(theory);
    let sort = core
        .categories
        .iter()
        .find(|category| category.name == "T")
        .expect("the sort")
        .id;
    for (name, trailing) in [(names[0], false), (names[1], true)] {
        let mut core = core.clone();
        for production in &mut core.productions {
            for item in &mut production.syntax {
                if let SyntaxItem::Separated { source, .. } = item {
                    if let SyntaxItem::Collection { trailing_separator, .. } = source.as_mut() {
                        *trailing_separator = trailing;
                    }
                }
            }
        }
        let text = yacc_with(&core, false).expect("a Yacc form");
        let (theirs, mine) = (bison(name, &text), ours(&core));
        println!("ORACLE {name}: bison {theirs:?}, ours {mine:?}");
        assert_eq!(theirs, mine, "{name}\n{text}");
        assert_eq!(mine.states, 0, "{name} is admitted");
        let text = yacc_with(&core, true).expect("a Yacc form");
        for &(term, plain, with_trailing) in terms {
            let names: Vec<String> = term
                .split_whitespace()
                .map(|word| token_name(&core, word))
                .collect();
            let (theirs, mine) =
                (bison_reductions(name, &text, sort, &names), our_reductions(&core, sort, &names));
            println!("RUN {name} `{term}`: {mine}");
            let read = if trailing { with_trailing } else { plain };
            assert_eq!(
                (theirs.ends_with("ERROR"), mine.ends_with("ERROR")),
                (!read, !read),
                "{name} `{term}`"
            );
            if read {
                assert_eq!(theirs, mine, "{name} `{term}`");
            }
        }
    }
}
