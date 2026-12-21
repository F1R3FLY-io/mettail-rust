use mettail_grammar_core::{CategoryId, ProductionId, TokenId};
use mettail_lalr::monoid::{monoid_table, MonoidIds};
use mettail_lalr::{Action, Lookahead, RuleKind, StateId, Table, TableError};

const IDS: MonoidIds = MonoidIds {
    elem: CategoryId(0),
    one: ProductionId(0),
    mult: ProductionId(1),
    one_token: TokenId(10),
    open: TokenId(11),
    star: TokenId(12),
    close: TokenId(13),
};

fn read(text: &str) -> Vec<Lookahead> {
    text.chars()
        .filter(|character| !character.is_whitespace())
        .map(|character| match character {
            '1' => Lookahead::Token(IDS.one_token),
            '(' => Lookahead::Token(IDS.open),
            '*' => Lookahead::Token(IDS.star),
            ')' => Lookahead::Token(IDS.close),
            '_' => Lookahead::Hole(IDS.elem),
            other => panic!("not a Monoid symbol: {other}"),
        })
        .chain([Lookahead::End])
        .collect()
}

#[derive(Debug, PartialEq, Eq)]
enum Tree {
    One,
    Hole,
    Mult(Box<Tree>, Box<Tree>),
}

fn parse(table: &Table, text: &str) -> Result<Tree, (usize, Vec<Lookahead>)> {
    let input = read(text);
    let mut states = vec![table.start(IDS.elem).expect("a start state")];
    let mut trees: Vec<Tree> = Vec::new();
    let mut at = 0;
    loop {
        let state = *states.last().expect("a state");
        match table.action(state, input[at]) {
            None => return Err((at, table.expected(state).collect())),
            Some(Action::Accept) => return Ok(trees.pop().expect("one tree")),
            Some(Action::Shift(to)) => {
                states.push(to);
                at += 1;
            },
            Some(Action::Reduce(id)) => {
                let rule = table.rule(id).expect("a rule");
                states.truncate(states.len() - rule.right.len());
                let tree = match rule.kind {
                    RuleKind::Hole => Tree::Hole,
                    RuleKind::Production(production) if production == IDS.one => Tree::One,
                    RuleKind::Production(_) => {
                        let right = trees.pop().expect("a right field");
                        let left = trees.pop().expect("a left field");
                        Tree::Mult(Box::new(left), Box::new(right))
                    },
                    RuleKind::Helper(_) | RuleKind::Variable | RuleKind::Literal => {
                        unreachable!("Monoid has no helper rule, variable or literal")
                    },
                };
                trees.push(tree);
                let under = *states.last().expect("a state");
                states.push(table.goto(under, rule.result).expect("a goto"));
            },
        }
    }
}

#[test]
fn the_hand_written_table_parses_monoid_terms() {
    let table = monoid_table(IDS);
    assert_eq!(table.check(), Ok(()));
    assert_eq!(table.states(), 9);
    assert_eq!(parse(&table, "1"), Ok(Tree::One));
    let mult = |left, right| Tree::Mult(Box::new(left), Box::new(right));
    assert_eq!(parse(&table, "(1*(1*1))"), Ok(mult(Tree::One, mult(Tree::One, Tree::One))));
    assert_eq!(parse(&table, "((1*1)*1)"), Ok(mult(mult(Tree::One, Tree::One), Tree::One)));
}

#[test]
fn a_hole_stands_for_a_term_of_its_sort() {
    let table = monoid_table(IDS);
    assert_eq!(parse(&table, "_"), Ok(Tree::Hole));
    assert_eq!(
        parse(&table, "(_*1)"),
        Ok(Tree::Mult(Box::new(Tree::Hole), Box::new(Tree::One)))
    );
    let start = table.start(IDS.elem).expect("a start state");
    assert_eq!(table.holes(start).collect::<Vec<_>>(), vec![IDS.elem]);
    assert_eq!(table.holes(StateId(5)).count(), 0, "after `( Elem` only `*` may follow");
}

#[test]
fn a_syntax_error_names_the_place_and_what_was_expected() {
    let table = monoid_table(IDS);
    assert_eq!(
        parse(&table, "(1 1)"),
        Err((2, vec![Lookahead::Token(IDS.star), Lookahead::Token(IDS.close), Lookahead::End])),
        "the error is found after `1`, before it is reduced: the row there is every symbol \
         that may follow an Elem"
    );
    assert_eq!(parse(&table, "1 1").map_err(|error| error.0), Err(1));
    let (at, expected) = parse(&table, "(").expect_err("an unfinished term");
    assert_eq!(at, 1);
    assert_eq!(
        expected,
        vec![
            Lookahead::Token(IDS.one_token),
            Lookahead::Token(IDS.open),
            Lookahead::Hole(IDS.elem),
        ]
    );
}

#[test]
fn the_bytes_are_canonical_and_read_back() {
    let table = monoid_table(IDS);
    let bytes = table.to_bytes();
    assert_eq!(bytes, monoid_table(IDS).to_bytes());
    assert_eq!(Table::from_bytes(&bytes), Ok(table.clone()));
    assert_eq!(Table::from_bytes(&bytes[..bytes.len() - 1]), Err(TableError::Truncated));
    let mut longer = bytes.clone();
    longer.push(0);
    assert_eq!(Table::from_bytes(&longer), Err(TableError::Trailing));
    let mut dangling = table;
    dangling.actions[0].insert(Lookahead::End, Action::Shift(StateId(99)));
    assert_eq!(dangling.check(), Err(TableError::State(99)));
    assert_eq!(Table::from_bytes(&dangling.to_bytes()), Err(TableError::State(99)));
}
