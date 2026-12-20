//! A table written by hand for the Monoid theory, so a driver can be
//! built and tested before the construction exists.
//!
//! ```text
//! rule 0   Elem -> "1"                    (production One)
//! rule 1   Elem -> "(" Elem "*" Elem ")"  (production Mult)
//! rule 2   Elem -> hole of Elem
//! ```

use std::collections::BTreeMap;

use mettail_grammar_core::{CategoryId, ProductionId, TokenId};

use crate::table::{Action, Lookahead, Rule, RuleId, RuleKind, StateId, Symbol, Table};

/// The ids the Monoid theory's grammar core gives its sort, its two
/// productions and its four tokens.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MonoidIds {
    pub elem: CategoryId,
    pub one: ProductionId,
    pub mult: ProductionId,
    pub one_token: TokenId,
    pub open: TokenId,
    pub star: TokenId,
    pub close: TokenId,
}

pub fn monoid_table(ids: MonoidIds) -> Table {
    let MonoidIds {
        elem,
        one,
        mult,
        one_token,
        open,
        star,
        close,
    } = ids;
    let rules = vec![
        Rule {
            kind: RuleKind::Production(one),
            result: elem,
            right: vec![Symbol::Token(one_token)],
        },
        Rule {
            kind: RuleKind::Production(mult),
            result: elem,
            right: vec![
                Symbol::Token(open),
                Symbol::Sort(elem),
                Symbol::Token(star),
                Symbol::Sort(elem),
                Symbol::Token(close),
            ],
        },
        Rule {
            kind: RuleKind::Hole,
            result: elem,
            right: vec![Symbol::Hole(elem)],
        },
    ];
    let token = Lookahead::Token;
    let begins = |row: &mut BTreeMap<Lookahead, Action>| {
        row.insert(token(one_token), Action::Shift(StateId(1)));
        row.insert(token(open), Action::Shift(StateId(2)));
        row.insert(Lookahead::Hole(elem), Action::Shift(StateId(3)));
    };
    let reduces = |rule: u32| {
        [token(star), token(close), Lookahead::End]
            .into_iter()
            .map(|lookahead| (lookahead, Action::Reduce(RuleId(rule))))
            .collect::<BTreeMap<_, _>>()
    };
    let mut actions = vec![BTreeMap::new(); 9];
    let mut gotos = vec![BTreeMap::new(); 9];
    begins(&mut actions[0]);
    gotos[0].insert(elem, StateId(4));
    actions[1] = reduces(0);
    begins(&mut actions[2]);
    gotos[2].insert(elem, StateId(5));
    actions[3] = reduces(2);
    actions[4].insert(Lookahead::End, Action::Accept);
    actions[5].insert(token(star), Action::Shift(StateId(6)));
    begins(&mut actions[6]);
    gotos[6].insert(elem, StateId(7));
    actions[7].insert(token(close), Action::Shift(StateId(8)));
    actions[8] = reduces(1);
    Table {
        rules,
        starts: BTreeMap::from([(elem, StateId(0))]),
        actions,
        gotos,
    }
}
