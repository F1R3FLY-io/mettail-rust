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

fn lines(core: &GrammarCoreV1) -> Vec<Line> {
    let identifier = core
        .tokens
        .iter()
        .find(|token| matches!(token.pattern, TokenPattern::Builtin(BuiltinToken::Identifier)))
        .map(|token| format!("T{}", token.id.0));
    let mut bound = BTreeSet::new();
    let mut lines = Vec::new();
    for production in &core.productions {
        let right = production
            .syntax
            .iter()
            .map(|item| match item {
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
                other => panic!("no Yacc form for {other:?}"),
            })
            .collect();
        lines.push(Line {
            head: production.result,
            right,
            declared: production
                .precedence
                .binding_power
                .map(|power| (power, production.precedence.associativity)),
        });
    }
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
        text.push_str(&format!("s{}: {}{precedence};\n", line.head.0, right.join(" ")));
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
