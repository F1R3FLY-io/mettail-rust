use std::collections::BTreeMap;

use mettail_grammar_core::{CategoryId, ProductionId, TokenId};

pub const TABLE_MAGIC: &[u8] = b"mettail-lalr-table/1\n";

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StateId(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RuleId(pub u32);

/// What the driver reads next. A hole of a written sort is read as one
/// symbol standing for a whole term of that sort.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Lookahead {
    Token(TokenId),
    Hole(CategoryId),
    /// A literal of a sort whose carrier is built in (a string, a number).
    Literal(CategoryId),
    End,
}

/// One symbol on the right of a rule, in the order the driver pops them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Symbol {
    Token(TokenId),
    Hole(CategoryId),
    Literal(CategoryId),
    Sort(CategoryId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RuleKind {
    /// A production of the theory. Its right side lists the production's
    /// syntax items in order, one symbol an item. A collection item is one
    /// `Sort` symbol of a helper sort, and is left out of the rule that
    /// reads the collection empty, so a production with a collection has
    /// two rules. A helper sort has a number no sort of the grammar has.
    Production(ProductionId),
    /// `sort -> Hole(sort)`: the hole becomes a leaf of that sort.
    Hole,
    /// `sort -> identifier`, for a sort that some binder binds: the
    /// identifier is a variable of that sort.
    Variable,
    /// `sort -> Literal(sort)`, for a sort whose carrier is built in.
    Literal,
    /// A rule the construction adds for a collection. The number says
    /// which: `HELPER_FIRST`, `HELPER_NEXT`, `HELPER_PAIR`, `HELPER_WHOLE`
    /// or `HELPER_TRAILING`.
    Helper(u32),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rule {
    pub kind: RuleKind,
    pub result: CategoryId,
    pub right: Vec<Symbol>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Action {
    Shift(StateId),
    Reduce(RuleId),
    Accept,
}

/// The tables. A lookahead with no entry in a state is a syntax error
/// there; the keys of that state's row are what was expected.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Table {
    pub rules: Vec<Rule>,
    /// The state a parse at each sort starts in.
    pub starts: BTreeMap<CategoryId, StateId>,
    pub actions: Vec<BTreeMap<Lookahead, Action>>,
    pub gotos: Vec<BTreeMap<CategoryId, StateId>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TableError {
    Truncated,
    Magic,
    Tag(u8),
    Trailing,
    State(u32),
    Rule(u32),
}

impl Table {
    pub fn start(&self, sort: CategoryId) -> Option<StateId> {
        self.starts.get(&sort).copied()
    }

    pub fn action(&self, state: StateId, lookahead: Lookahead) -> Option<Action> {
        self.actions.get(state.0 as usize)?.get(&lookahead).copied()
    }

    pub fn goto(&self, state: StateId, sort: CategoryId) -> Option<StateId> {
        self.gotos.get(state.0 as usize)?.get(&sort).copied()
    }

    pub fn rule(&self, rule: RuleId) -> Option<&Rule> {
        self.rules.get(rule.0 as usize)
    }

    /// What may be read next in a state, in order.
    pub fn expected(&self, state: StateId) -> impl Iterator<Item = Lookahead> + '_ {
        self.actions
            .get(state.0 as usize)
            .into_iter()
            .flat_map(|row| row.keys().copied())
    }

    /// The sorts a hole with no written sort may take in a state.
    pub fn holes(&self, state: StateId) -> impl Iterator<Item = CategoryId> + '_ {
        self.expected(state)
            .filter_map(|lookahead| match lookahead {
                Lookahead::Hole(sort) => Some(sort),
                _ => None,
            })
    }

    pub fn states(&self) -> usize {
        self.actions.len()
    }

    /// Every state and rule an entry names exists, and the two tables have
    /// one row a state.
    pub fn check(&self) -> Result<(), TableError> {
        let states = self.actions.len() as u32;
        if self.gotos.len() as u32 != states {
            return Err(TableError::State(self.gotos.len() as u32));
        }
        let state = |id: StateId| {
            if id.0 < states {
                Ok(())
            } else {
                Err(TableError::State(id.0))
            }
        };
        self.starts.values().try_for_each(|id| state(*id))?;
        for row in &self.actions {
            for action in row.values() {
                match action {
                    Action::Shift(to) => state(*to)?,
                    Action::Reduce(rule) if rule.0 as usize >= self.rules.len() => {
                        return Err(TableError::Rule(rule.0))
                    },
                    _ => {},
                }
            }
        }
        self.gotos
            .iter()
            .flat_map(|row| row.values())
            .try_for_each(|id| state(*id))
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = TABLE_MAGIC.to_vec();
        let word = |out: &mut Vec<u8>, value: u32| out.extend_from_slice(&value.to_le_bytes());
        word(&mut out, self.rules.len() as u32);
        for rule in &self.rules {
            match rule.kind {
                RuleKind::Production(id) => {
                    out.push(0);
                    word(&mut out, id.0);
                },
                RuleKind::Hole => {
                    out.push(1);
                    word(&mut out, 0);
                },
                RuleKind::Helper(id) => {
                    out.push(2);
                    word(&mut out, id);
                },
                RuleKind::Variable => {
                    out.push(3);
                    word(&mut out, 0);
                },
                RuleKind::Literal => {
                    out.push(4);
                    word(&mut out, 0);
                },
            }
            word(&mut out, rule.result.0);
            word(&mut out, rule.right.len() as u32);
            for symbol in &rule.right {
                let (tag, id) = match symbol {
                    Symbol::Token(id) => (0, id.0),
                    Symbol::Hole(id) => (1, id.0),
                    Symbol::Sort(id) => (2, id.0),
                    Symbol::Literal(id) => (3, id.0),
                };
                out.push(tag);
                word(&mut out, id);
            }
        }
        word(&mut out, self.starts.len() as u32);
        for (sort, state) in &self.starts {
            word(&mut out, sort.0);
            word(&mut out, state.0);
        }
        word(&mut out, self.actions.len() as u32);
        for row in &self.actions {
            word(&mut out, row.len() as u32);
            for (lookahead, action) in row {
                let (tag, id) = match lookahead {
                    Lookahead::Token(id) => (0, id.0),
                    Lookahead::Hole(id) => (1, id.0),
                    Lookahead::End => (2, 0),
                    Lookahead::Literal(id) => (3, id.0),
                };
                out.push(tag);
                word(&mut out, id);
                let (tag, id) = match action {
                    Action::Shift(to) => (0, to.0),
                    Action::Reduce(rule) => (1, rule.0),
                    Action::Accept => (2, 0),
                };
                out.push(tag);
                word(&mut out, id);
            }
        }
        for row in &self.gotos {
            word(&mut out, row.len() as u32);
            for (sort, state) in row {
                word(&mut out, sort.0);
                word(&mut out, state.0);
            }
        }
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, TableError> {
        let mut rest = bytes.strip_prefix(TABLE_MAGIC).ok_or(TableError::Magic)?;
        fn byte(rest: &mut &[u8]) -> Result<u8, TableError> {
            let (first, tail) = rest.split_first().ok_or(TableError::Truncated)?;
            *rest = tail;
            Ok(*first)
        }
        fn word(rest: &mut &[u8]) -> Result<u32, TableError> {
            if rest.len() < 4 {
                return Err(TableError::Truncated);
            }
            let (head, tail) = rest.split_at(4);
            *rest = tail;
            Ok(u32::from_le_bytes([head[0], head[1], head[2], head[3]]))
        }
        let mut rules = Vec::new();
        for _ in 0..word(&mut rest)? {
            let (tag, id) = (byte(&mut rest)?, word(&mut rest)?);
            let kind = match tag {
                0 => RuleKind::Production(ProductionId(id)),
                1 => RuleKind::Hole,
                2 => RuleKind::Helper(id),
                3 => RuleKind::Variable,
                4 => RuleKind::Literal,
                other => return Err(TableError::Tag(other)),
            };
            let result = CategoryId(word(&mut rest)?);
            let mut right = Vec::new();
            for _ in 0..word(&mut rest)? {
                let (tag, id) = (byte(&mut rest)?, word(&mut rest)?);
                right.push(match tag {
                    0 => Symbol::Token(TokenId(id)),
                    1 => Symbol::Hole(CategoryId(id)),
                    2 => Symbol::Sort(CategoryId(id)),
                    3 => Symbol::Literal(CategoryId(id)),
                    other => return Err(TableError::Tag(other)),
                });
            }
            rules.push(Rule { kind, result, right });
        }
        let mut starts = BTreeMap::new();
        for _ in 0..word(&mut rest)? {
            let sort = CategoryId(word(&mut rest)?);
            starts.insert(sort, StateId(word(&mut rest)?));
        }
        let states = word(&mut rest)?;
        let mut actions = Vec::new();
        for _ in 0..states {
            let mut row = BTreeMap::new();
            for _ in 0..word(&mut rest)? {
                let (tag, id) = (byte(&mut rest)?, word(&mut rest)?);
                let lookahead = match tag {
                    0 => Lookahead::Token(TokenId(id)),
                    1 => Lookahead::Hole(CategoryId(id)),
                    2 => Lookahead::End,
                    3 => Lookahead::Literal(CategoryId(id)),
                    other => return Err(TableError::Tag(other)),
                };
                let (tag, id) = (byte(&mut rest)?, word(&mut rest)?);
                let action = match tag {
                    0 => Action::Shift(StateId(id)),
                    1 => Action::Reduce(RuleId(id)),
                    2 => Action::Accept,
                    other => return Err(TableError::Tag(other)),
                };
                row.insert(lookahead, action);
            }
            actions.push(row);
        }
        let mut gotos = Vec::new();
        for _ in 0..states {
            let mut row = BTreeMap::new();
            for _ in 0..word(&mut rest)? {
                let sort = CategoryId(word(&mut rest)?);
                row.insert(sort, StateId(word(&mut rest)?));
            }
            gotos.push(row);
        }
        if !rest.is_empty() {
            return Err(TableError::Trailing);
        }
        let table = Table { rules, starts, actions, gotos };
        table.check()?;
        Ok(table)
    }
}
