use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};

use mettail_grammar_core::{
    Associativity, BuiltinToken, CategoryId, GrammarCoreV1, ProductionId, ScalarKind, SyntaxItem,
    TokenId, TokenPattern,
};

use crate::table::{Action, Lookahead, Rule, RuleId, RuleKind, StateId, Symbol, Table};

pub const MAX_STATES: usize = 4_096;
pub const MAX_KERNEL_ITEMS: usize = 32_768;
pub const MAX_SET_UNIONS: usize = 1_048_576;

fn union(made: &mut usize) -> Result<(), Refusal> {
    if *made == MAX_SET_UNIONS {
        return Err(Refusal::TooLarge {
            what: "set unions",
            limit: MAX_SET_UNIONS,
        });
    }
    *made += 1;
    Ok(())
}

/// What the construction did, counted in a fixed order.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    pub productions: usize,
    pub right_symbols: usize,
    pub rules: usize,
    pub states: usize,
    pub kernel_items: usize,
    pub goto_computations: usize,
    pub propagation_steps: usize,
    pub set_unions: usize,
    pub resolved_by_declaration: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Built {
    pub table: Table,
    pub counts: Counts,
}

/// A production a shift serves, with its declaration if it has one.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Claim {
    pub production: String,
    pub declared: Option<(u16, &'static str)>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Conflict {
    ShiftReduce {
        state: u32,
        on: String,
        reduce: Claim,
        shift: Vec<Claim>,
        why: String,
    },
    ReduceReduce {
        state: u32,
        on: String,
        rules: Vec<String>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refusal {
    Conflicts(Vec<Conflict>),
    TooLarge { what: &'static str, limit: usize },
    Unsupported { production: String, item: &'static str },
    NoIdentifier { production: String },
}

impl std::fmt::Display for Conflict {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Conflict::ShiftReduce { state, on, reduce, why, .. } => write!(
                out,
                "shift-reduce conflict in state {state} on {on}, between reducing {} and \
                 shifting: {why}",
                reduce.production
            ),
            Conflict::ReduceReduce { state, on, rules } => write!(
                out,
                "reduce-reduce conflict in state {state} on {on}, between {}; no declaration \
                 resolves it",
                rules.join(" and ")
            ),
        }
    }
}

impl std::fmt::Display for Refusal {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Refusal::Conflicts(conflicts) => {
                write!(out, "the grammar is not LALR(1): ")?;
                for (index, conflict) in conflicts.iter().enumerate() {
                    if index > 0 {
                        write!(out, "; ")?;
                    }
                    write!(out, "{conflict}")?;
                }
                Ok(())
            },
            Refusal::TooLarge { what, limit } => {
                write!(out, "the grammar's automaton has more than {limit} {what}")
            },
            Refusal::Unsupported { production, item } => {
                write!(out, "production {production} has {item}, which has no table form yet")
            },
            Refusal::NoIdentifier { production } => write!(
                out,
                "production {production} binds a name and the grammar has no identifier token"
            ),
        }
    }
}

/// `H -> e`: a sequence of one element. `e` is the element's sort, or the
/// sort of a key-value pair.
pub const HELPER_FIRST: u32 = 0;
/// `H -> H separator e`: one more element.
pub const HELPER_NEXT: u32 = 1;
/// `P -> key separator value`: one entry of a map.
pub const HELPER_PAIR: u32 = 2;
/// `W -> H`: a sequence that may end with its separator, and does not.
pub const HELPER_WHOLE: u32 = 3;
/// `W -> H separator`: a sequence that ends with its separator.
pub const HELPER_TRAILING: u32 = 4;

/// What the construction is told beside the grammar core.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Options {
    /// The productions whose collections may end with their separator, as
    /// rholang's do: `[1, 2,]`. An empty collection has no separator.
    pub trailing_separator: BTreeSet<ProductionId>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Sym {
    T(Lookahead),
    N(CategoryId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Head {
    Sort(CategoryId),
    Start(CategoryId),
}

struct Source {
    head: Head,
    right: Vec<Sym>,
    kind: Option<RuleKind>,
    label: String,
    declared: Option<(u16, Associativity)>,
}

type Item = (u32, u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Mark {
    Dummy,
    Real(Lookahead),
}

struct Grammar {
    rules: Vec<Source>,
    by_head: BTreeMap<CategoryId, Vec<u32>>,
    first: BTreeMap<CategoryId, BTreeSet<Lookahead>>,
    nullable: BTreeSet<CategoryId>,
    names: Names,
}

struct Names {
    tokens: BTreeMap<TokenId, String>,
    sorts: BTreeMap<CategoryId, String>,
}

impl Names {
    fn lookahead(&self, lookahead: Lookahead) -> String {
        match lookahead {
            Lookahead::Token(token) => match self.tokens.get(&token) {
                Some(name) => format!("`{name}`"),
                None => format!("token {}", token.0),
            },
            Lookahead::Hole(sort) => format!("a hole of {}", self.sort(sort)),
            Lookahead::Literal(sort) => format!("a literal of {}", self.sort(sort)),
            Lookahead::End => "the end of the term".to_string(),
        }
    }

    fn sort(&self, sort: CategoryId) -> String {
        self.sorts
            .get(&sort)
            .cloned()
            .unwrap_or_else(|| format!("sort {}", sort.0))
    }
}

fn associativity(associativity: Associativity) -> &'static str {
    match associativity {
        Associativity::Left => "left",
        Associativity::Right => "right",
        Associativity::NonAssociative => "nonassoc",
    }
}

/// The helper sorts of the collections of a grammar. A helper sort has a
/// number no sort of the grammar has.
struct Helpers {
    next: u32,
    sequences: BTreeMap<(CategoryId, TokenId), CategoryId>,
    pairs: BTreeMap<(CategoryId, TokenId, CategoryId), CategoryId>,
    wholes: BTreeMap<CategoryId, CategoryId>,
    rules: Vec<Source>,
    names: Vec<(CategoryId, String)>,
}

impl Helpers {
    fn fresh(&mut self, name: String) -> CategoryId {
        let sort = CategoryId(self.next);
        self.next += 1;
        self.names.push((sort, name));
        sort
    }

    fn rule(&mut self, head: CategoryId, right: Vec<Sym>, kind: u32, label: String) {
        self.rules.push(Source {
            head: Head::Sort(head),
            right,
            kind: Some(RuleKind::Helper(kind)),
            label,
            declared: None,
        });
    }

    fn pair(
        &mut self,
        names: &Names,
        key: CategoryId,
        separator: TokenId,
        value: CategoryId,
    ) -> CategoryId {
        if let Some(sort) = self.pairs.get(&(key, separator, value)) {
            return *sort;
        }
        let name = format!(
            "{} {} {}",
            names.sort(key),
            names.lookahead(Lookahead::Token(separator)),
            names.sort(value)
        );
        let sort = self.fresh(format!("an entry {name}"));
        self.pairs.insert((key, separator, value), sort);
        self.rule(
            sort,
            vec![Sym::N(key), Sym::T(Lookahead::Token(separator)), Sym::N(value)],
            HELPER_PAIR,
            format!("an entry {name}"),
        );
        sort
    }

    fn sequence(
        &mut self,
        names: &Names,
        element: CategoryId,
        element_name: &str,
        separator: TokenId,
    ) -> CategoryId {
        if let Some(sort) = self.sequences.get(&(element, separator)) {
            return *sort;
        }
        let name = format!(
            "a sequence of {element_name} separated by {}",
            names.lookahead(Lookahead::Token(separator))
        );
        let sort = self.fresh(name.clone());
        self.sequences.insert((element, separator), sort);
        self.rule(sort, vec![Sym::N(element)], HELPER_FIRST, name.clone());
        self.rule(
            sort,
            vec![Sym::N(sort), Sym::T(Lookahead::Token(separator)), Sym::N(element)],
            HELPER_NEXT,
            name,
        );
        sort
    }

    fn whole(&mut self, sequence: CategoryId, separator: TokenId) -> CategoryId {
        if let Some(sort) = self.wholes.get(&sequence) {
            return *sort;
        }
        let name = self
            .names
            .iter()
            .find(|(sort, _)| *sort == sequence)
            .map_or_else(String::new, |(_, name)| name.clone());
        let sort = self.fresh(format!("{name}, which may end with it"));
        self.wholes.insert(sequence, sort);
        self.rule(sort, vec![Sym::N(sequence)], HELPER_WHOLE, name.clone());
        self.rule(
            sort,
            vec![Sym::N(sequence), Sym::T(Lookahead::Token(separator))],
            HELPER_TRAILING,
            name,
        );
        sort
    }
}

fn lower(core: &GrammarCoreV1, options: &Options) -> Result<Grammar, Refusal> {
    let identifier = core
        .tokens
        .iter()
        .find(|token| matches!(token.pattern, TokenPattern::Builtin(BuiltinToken::Identifier)))
        .map(|token| token.id);
    let mut names = Names {
        tokens: core
            .tokens
            .iter()
            .map(|token| {
                let name = match &token.pattern {
                    TokenPattern::Literal(text) => text.clone(),
                    _ => token.name.clone(),
                };
                (token.id, name)
            })
            .collect(),
        sorts: core
            .categories
            .iter()
            .map(|category| (category.id, category.name.clone()))
            .collect(),
    };
    let mut sorts: Vec<CategoryId> = core.categories.iter().map(|category| category.id).collect();
    sorts.sort();
    let mut bound = BTreeSet::new();
    let mut rules = Vec::new();
    let mut helpers = Helpers {
        next: sorts.last().map_or(0, |sort| sort.0 + 1),
        sequences: BTreeMap::new(),
        pairs: BTreeMap::new(),
        wholes: BTreeMap::new(),
        rules: Vec::new(),
        names: Vec::new(),
    };
    let token = |text: &str| {
        core.tokens
            .iter()
            .find(
                |token| matches!(&token.pattern, TokenPattern::Literal(literal) if literal == text),
            )
            .map(|token| token.id)
    };
    for production in &core.productions {
        let mut rights: Vec<Vec<Sym>> = vec![Vec::new()];
        for item in &production.syntax {
            let unsupported = |item: &'static str| Refusal::Unsupported {
                production: production.label.clone(),
                item,
            };
            let name = || {
                identifier
                    .ok_or_else(|| Refusal::NoIdentifier { production: production.label.clone() })
            };
            let collection = match item {
                SyntaxItem::Collection {
                    key,
                    element,
                    separator,
                    key_value_separator,
                    ..
                } if !separator.is_empty() => {
                    Some((*key, *element, separator.as_str(), key_value_separator.as_deref()))
                },
                SyntaxItem::Separated { source, separator } => match source.as_ref() {
                    SyntaxItem::Collection {
                        key,
                        element,
                        separator: inner,
                        key_value_separator,
                        ..
                    } if inner.is_empty() || inner == separator => {
                        Some((*key, *element, separator.as_str(), key_value_separator.as_deref()))
                    },
                    _ => None,
                },
                _ => None,
            };
            if let Some((key, element, separator, pair_separator)) = collection {
                let separator = token(separator)
                    .ok_or_else(|| unsupported("a collection whose separator is not a token"))?;
                let (element, element_name) = match (key, pair_separator) {
                    (None, None) => (element, names.sort(element)),
                    (Some(key), Some(pair_separator)) => {
                        let pair_separator = token(pair_separator).ok_or_else(|| {
                            unsupported("a map whose key separator is not a token")
                        })?;
                        (helpers.pair(&names, key, pair_separator, element), "entries".to_string())
                    },
                    _ => return Err(unsupported("a collection with a key and no key separator")),
                };
                let mut sort = helpers.sequence(&names, element, &element_name, separator);
                if options.trailing_separator.contains(&production.id) {
                    sort = helpers.whole(sort, separator);
                }
                if rights.len() > 8 {
                    return Err(unsupported("more than four collections"));
                }
                let mut with = rights.clone();
                for right in &mut with {
                    right.push(Sym::N(sort));
                }
                rights.extend(with);
                continue;
            }
            let symbol = match item {
                SyntaxItem::Token(token) => Sym::T(Lookahead::Token(*token)),
                SyntaxItem::CaptureToken { token, .. } => Sym::T(Lookahead::Token(*token)),
                SyntaxItem::Category { category, .. } => Sym::N(*category),
                SyntaxItem::CaptureIdent { .. } => Sym::T(Lookahead::Token(name()?)),
                SyntaxItem::Binder { category, multiple: false, .. } => {
                    bound.insert(*category);
                    Sym::T(Lookahead::Token(name()?))
                },
                SyntaxItem::Binder { multiple: true, .. } => {
                    return Err(unsupported("a binder of several names"))
                },
                SyntaxItem::Collection { .. } => {
                    return Err(unsupported("a collection with no separator"))
                },
                SyntaxItem::Repeat { .. } => return Err(unsupported("a repeat")),
                SyntaxItem::Sequence(_) => return Err(unsupported("a sequence")),
                SyntaxItem::Zip { .. } => return Err(unsupported("a zip")),
                SyntaxItem::Optional(_) => return Err(unsupported("an optional part")),
                SyntaxItem::Separated { .. } => return Err(unsupported("a separated list")),
                SyntaxItem::Mapped { .. } => return Err(unsupported("a mapped part")),
                SyntaxItem::ForeignLanguage { .. } => {
                    return Err(unsupported("a foreign-language part"))
                },
                SyntaxItem::Guard { .. } => return Err(unsupported("a guard")),
            };
            for right in &mut rights {
                right.push(symbol);
            }
        }
        for right in rights {
            rules.push(Source {
                head: Head::Sort(production.result),
                right,
                kind: Some(RuleKind::Production(production.id)),
                label: production.label.clone(),
                declared: production
                    .precedence
                    .binding_power
                    .map(|power| (power, production.precedence.associativity)),
            });
        }
    }
    rules.append(&mut helpers.rules);
    names.sorts.extend(helpers.names.drain(..));
    if let Some(identifier) = identifier {
        for sort in sorts.iter().filter(|sort| bound.contains(sort)) {
            rules.push(Source {
                head: Head::Sort(*sort),
                right: vec![Sym::T(Lookahead::Token(identifier))],
                kind: Some(RuleKind::Variable),
                label: format!("a variable of {}", names.sort(*sort)),
                declared: None,
            });
        }
    }
    for category in &core.categories {
        if category.scalar.is_some_and(ScalarKind::has_written_form) {
            rules.push(Source {
                head: Head::Sort(category.id),
                right: vec![Sym::T(Lookahead::Literal(category.id))],
                kind: Some(RuleKind::Literal),
                label: format!("a literal of {}", category.name),
                declared: None,
            });
        }
    }
    for sort in &sorts {
        rules.push(Source {
            head: Head::Sort(*sort),
            right: vec![Sym::T(Lookahead::Hole(*sort))],
            kind: Some(RuleKind::Hole),
            label: format!("a hole of {}", names.sort(*sort)),
            declared: None,
        });
    }
    for sort in &sorts {
        rules.push(Source {
            head: Head::Start(*sort),
            right: vec![Sym::N(*sort)],
            kind: None,
            label: format!("a term of {}", names.sort(*sort)),
            declared: None,
        });
    }
    let mut by_head: BTreeMap<CategoryId, Vec<u32>> = BTreeMap::new();
    for (index, rule) in rules.iter().enumerate() {
        if let Head::Sort(sort) = rule.head {
            by_head.entry(sort).or_default().push(index as u32);
        }
    }
    let mut nullable = BTreeSet::new();
    let mut first: BTreeMap<CategoryId, BTreeSet<Lookahead>> =
        sorts.iter().map(|sort| (*sort, BTreeSet::new())).collect();
    loop {
        let mut changed = false;
        for rule in &rules {
            let Head::Sort(head) = rule.head else {
                continue;
            };
            let mut all_nullable = true;
            let mut add = BTreeSet::new();
            for symbol in &rule.right {
                match symbol {
                    Sym::T(terminal) => {
                        add.insert(*terminal);
                        all_nullable = false;
                    },
                    Sym::N(sort) => {
                        add.extend(first.get(sort).into_iter().flatten().copied());
                        all_nullable = nullable.contains(sort);
                    },
                }
                if !all_nullable {
                    break;
                }
            }
            let set = first.entry(head).or_default();
            let before = set.len();
            set.extend(add);
            changed |= set.len() != before;
            if all_nullable {
                changed |= nullable.insert(head);
            }
        }
        if !changed {
            break;
        }
    }
    Ok(Grammar { rules, by_head, first, nullable, names })
}

impl Grammar {
    fn after(&self, item: Item) -> Option<Sym> {
        self.rules[item.0 as usize]
            .right
            .get(item.1 as usize)
            .copied()
    }

    fn items(&self, kernel: &BTreeSet<Item>) -> BTreeSet<Item> {
        let mut all = kernel.clone();
        let mut work: Vec<Item> = kernel.iter().copied().collect();
        while let Some(item) = work.pop() {
            if let Some(Sym::N(sort)) = self.after(item) {
                for rule in self.by_head.get(&sort).into_iter().flatten() {
                    if all.insert((*rule, 0)) {
                        work.push((*rule, 0));
                    }
                }
            }
        }
        all
    }

    fn first_of(&self, symbols: &[Sym]) -> (BTreeSet<Lookahead>, bool) {
        let mut set = BTreeSet::new();
        for symbol in symbols {
            match symbol {
                Sym::T(terminal) => {
                    set.insert(*terminal);
                    return (set, false);
                },
                Sym::N(sort) => {
                    set.extend(self.first.get(sort).into_iter().flatten().copied());
                    if !self.nullable.contains(sort) {
                        return (set, false);
                    }
                },
            }
        }
        (set, true)
    }

    fn marked(
        &self,
        seeds: &BTreeMap<Item, BTreeSet<Mark>>,
        unions: &mut usize,
    ) -> Result<BTreeMap<Item, BTreeSet<Mark>>, Refusal> {
        let mut all = seeds.clone();
        let mut work: Vec<Item> = seeds.keys().copied().collect();
        while let Some(item) = work.pop() {
            let Some(Sym::N(sort)) = self.after(item) else {
                continue;
            };
            let rest = &self.rules[item.0 as usize].right[item.1 as usize + 1..];
            let (first, through) = self.first_of(rest);
            let mut marks: BTreeSet<Mark> = first.into_iter().map(Mark::Real).collect();
            if through {
                marks.extend(all.get(&item).into_iter().flatten().copied());
            }
            for rule in self.by_head.get(&sort).into_iter().flatten() {
                let fresh = !all.contains_key(&(*rule, 0));
                let target = all.entry((*rule, 0)).or_default();
                let before = target.len();
                union(unions)?;
                target.extend(marks.iter().copied());
                if fresh || target.len() != before {
                    work.push((*rule, 0));
                }
            }
        }
        Ok(all)
    }

    fn claim(&self, rule: u32) -> Claim {
        let rule = &self.rules[rule as usize];
        Claim {
            production: rule.label.clone(),
            declared: rule
                .declared
                .map(|(power, side)| (power, associativity(side))),
        }
    }
}

enum Resolution {
    Shift,
    Reduce,
    Neither,
    Stands(String),
}

fn resolve(reduce: &Claim, shift: &[Claim]) -> Resolution {
    let Some((reduce_power, reduce_side)) = reduce.declared else {
        return Resolution::Stands(format!(
            "{} has no declared associativity and binding power",
            reduce.production
        ));
    };
    if shift.is_empty() {
        return Resolution::Stands(
            "the shift serves no production that could carry a declaration".to_string(),
        );
    }
    let undeclared: Vec<&str> = shift
        .iter()
        .filter(|claim| claim.declared.is_none())
        .map(|claim| claim.production.as_str())
        .collect();
    if !undeclared.is_empty() {
        return Resolution::Stands(format!(
            "{} has no declared associativity and binding power",
            undeclared.join(" and ")
        ));
    }
    let declared: BTreeSet<(u16, &'static str)> =
        shift.iter().filter_map(|claim| claim.declared).collect();
    if declared.len() != 1 {
        let names: Vec<&str> = shift
            .iter()
            .map(|claim| claim.production.as_str())
            .collect();
        return Resolution::Stands(format!(
            "the shift serves {}, which differ in binding power or associativity",
            names.join(" and ")
        ));
    }
    let (shift_power, shift_side) = declared.into_iter().next().expect("one declaration");
    if reduce_power > shift_power {
        return Resolution::Reduce;
    }
    if reduce_power < shift_power {
        return Resolution::Shift;
    }
    if reduce_side != shift_side {
        let names: Vec<&str> = shift
            .iter()
            .map(|claim| claim.production.as_str())
            .collect();
        return Resolution::Stands(format!(
            "{} and {} have one binding power and differ in associativity",
            reduce.production,
            names.join(" and ")
        ));
    }
    match reduce_side {
        "left" => Resolution::Reduce,
        "right" => Resolution::Shift,
        _ => Resolution::Neither,
    }
}

/// The table of a grammar core. No collection may end with its separator.
pub fn build(core: &GrammarCoreV1) -> Result<Built, Refusal> {
    build_with(core, &Options::default())
}

pub fn build_with(core: &GrammarCoreV1, options: &Options) -> Result<Built, Refusal> {
    let grammar = lower(core, options)?;
    let mut counts = Counts {
        productions: core.productions.len(),
        right_symbols: core
            .productions
            .iter()
            .map(|production| production.syntax.len())
            .sum(),
        rules: grammar
            .rules
            .iter()
            .filter(|rule| rule.kind.is_some())
            .count(),
        ..Counts::default()
    };

    let mut kernels: Vec<BTreeSet<Item>> = Vec::new();
    let mut index: BTreeMap<BTreeSet<Item>, u32> = BTreeMap::new();
    let mut edges: Vec<BTreeMap<Sym, u32>> = Vec::new();
    let mut starts = BTreeMap::new();
    let mut kernel_items = 0usize;
    let mut intern = |kernel: BTreeSet<Item>,
                      kernels: &mut Vec<BTreeSet<Item>>,
                      edges: &mut Vec<BTreeMap<Sym, u32>>|
     -> Result<u32, Refusal> {
        if let Some(state) = index.get(&kernel) {
            return Ok(*state);
        }
        if kernels.len() == MAX_STATES {
            return Err(Refusal::TooLarge { what: "states", limit: MAX_STATES });
        }
        kernel_items += kernel.len();
        if kernel_items > MAX_KERNEL_ITEMS {
            return Err(Refusal::TooLarge {
                what: "kernel items",
                limit: MAX_KERNEL_ITEMS,
            });
        }
        let state = kernels.len() as u32;
        index.insert(kernel.clone(), state);
        kernels.push(kernel);
        edges.push(BTreeMap::new());
        Ok(state)
    };
    for (rule, source) in grammar.rules.iter().enumerate() {
        if let Head::Start(sort) = source.head {
            let state = intern(BTreeSet::from([(rule as u32, 0)]), &mut kernels, &mut edges)?;
            starts.insert(sort, StateId(state));
        }
    }
    let mut next = 0;
    while next < kernels.len() {
        let mut moves: BTreeMap<Sym, BTreeSet<Item>> = BTreeMap::new();
        for item in grammar.items(&kernels[next]) {
            if let Some(symbol) = grammar.after(item) {
                moves
                    .entry(symbol)
                    .or_default()
                    .insert((item.0, item.1 + 1));
            }
        }
        for (symbol, kernel) in moves {
            counts.goto_computations += 1;
            let to = intern(kernel, &mut kernels, &mut edges)?;
            edges[next].insert(symbol, to);
        }
        next += 1;
    }
    counts.states = kernels.len();
    counts.kernel_items = kernels.iter().map(BTreeSet::len).sum();

    let mut lookaheads: Vec<BTreeMap<Item, BTreeSet<Lookahead>>> = kernels
        .iter()
        .map(|kernel| kernel.iter().map(|item| (*item, BTreeSet::new())).collect())
        .collect();
    let mut links: BTreeMap<(u32, Item), BTreeSet<(u32, Item)>> = BTreeMap::new();
    for state in starts.values() {
        for set in lookaheads[state.0 as usize].values_mut() {
            set.insert(Lookahead::End);
        }
    }
    for (state, kernel) in kernels.iter().enumerate() {
        for seed in kernel {
            let seeds = BTreeMap::from([(*seed, BTreeSet::from([Mark::Dummy]))]);
            for (item, marks) in grammar.marked(&seeds, &mut counts.set_unions)? {
                let Some(symbol) = grammar.after(item) else {
                    continue;
                };
                let to = edges[state][&symbol];
                let target = (item.0, item.1 + 1);
                for mark in marks {
                    match mark {
                        Mark::Dummy => {
                            links
                                .entry((state as u32, *seed))
                                .or_default()
                                .insert((to, target));
                        },
                        Mark::Real(lookahead) => {
                            lookaheads[to as usize]
                                .get_mut(&target)
                                .expect("a kernel item")
                                .insert(lookahead);
                        },
                    }
                }
            }
        }
    }
    loop {
        let mut changed = false;
        for (from, targets) in &links {
            let source = lookaheads[from.0 as usize][&from.1].clone();
            for (to, target) in targets {
                counts.propagation_steps += 1;
                union(&mut counts.set_unions)?;
                let set = lookaheads[*to as usize]
                    .get_mut(target)
                    .expect("a kernel item");
                let before = set.len();
                set.extend(source.iter().copied());
                changed |= set.len() != before;
            }
        }
        if !changed {
            break;
        }
    }

    let mut conflicts = Vec::new();
    let mut actions = Vec::new();
    let mut gotos = Vec::new();
    for (state, kernel) in kernels.iter().enumerate() {
        let seeds: BTreeMap<Item, BTreeSet<Mark>> = kernel
            .iter()
            .map(|item| {
                let marks = lookaheads[state][item]
                    .iter()
                    .copied()
                    .map(Mark::Real)
                    .collect();
                (*item, marks)
            })
            .collect();
        let items = grammar.marked(&seeds, &mut counts.set_unions)?;
        let mut reduces: BTreeMap<Lookahead, BTreeSet<u32>> = BTreeMap::new();
        let mut accepts = false;
        for (item, marks) in &items {
            if grammar.after(*item).is_some() {
                continue;
            }
            if grammar.rules[item.0 as usize].kind.is_none() {
                accepts = true;
                continue;
            }
            for mark in marks {
                if let Mark::Real(lookahead) = mark {
                    reduces.entry(*lookahead).or_default().insert(item.0);
                }
            }
        }
        let mut row = BTreeMap::new();
        let mut goto_row = BTreeMap::new();
        for (symbol, to) in &edges[state] {
            match symbol {
                Sym::T(terminal) => {
                    row.insert(*terminal, Action::Shift(StateId(*to)));
                },
                Sym::N(sort) => {
                    goto_row.insert(*sort, StateId(*to));
                },
            }
        }
        if accepts {
            row.insert(Lookahead::End, Action::Accept);
        }
        for (lookahead, rules) in reduces {
            if rules.len() > 1 {
                conflicts.push(Conflict::ReduceReduce {
                    state: state as u32,
                    on: grammar.names.lookahead(lookahead),
                    rules: rules
                        .iter()
                        .map(|rule| grammar.rules[*rule as usize].label.clone())
                        .collect(),
                });
                continue;
            }
            let rule = *rules.iter().next().expect("one rule");
            if let Entry::Vacant(free) = row.entry(lookahead) {
                free.insert(Action::Reduce(RuleId(rule)));
                continue;
            }
            let reduce = grammar.claim(rule);
            let shift: Vec<Claim> = items
                .keys()
                .filter(|item| item.1 > 0)
                .filter(|item| match grammar.after(**item) {
                    Some(Sym::T(terminal)) => terminal == lookahead,
                    Some(Sym::N(sort)) => grammar
                        .first
                        .get(&sort)
                        .is_some_and(|first| first.contains(&lookahead)),
                    None => false,
                })
                .map(|item| item.0)
                .collect::<BTreeSet<u32>>()
                .into_iter()
                .map(|rule| grammar.claim(rule))
                .collect();
            match resolve(&reduce, &shift) {
                Resolution::Shift => counts.resolved_by_declaration += 1,
                Resolution::Reduce => {
                    counts.resolved_by_declaration += 1;
                    row.insert(lookahead, Action::Reduce(RuleId(rule)));
                },
                Resolution::Neither => {
                    counts.resolved_by_declaration += 1;
                    row.remove(&lookahead);
                },
                Resolution::Stands(why) => conflicts.push(Conflict::ShiftReduce {
                    state: state as u32,
                    on: grammar.names.lookahead(lookahead),
                    reduce,
                    shift,
                    why,
                }),
            }
        }
        actions.push(row);
        gotos.push(goto_row);
    }
    if !conflicts.is_empty() {
        conflicts.sort();
        return Err(Refusal::Conflicts(conflicts));
    }
    let rules = grammar
        .rules
        .iter()
        .filter_map(|rule| {
            let (Some(kind), Head::Sort(result)) = (rule.kind, rule.head) else {
                return None;
            };
            let right = rule
                .right
                .iter()
                .map(|symbol| match symbol {
                    Sym::T(Lookahead::Token(token)) => Symbol::Token(*token),
                    Sym::T(Lookahead::Hole(sort)) => Symbol::Hole(*sort),
                    Sym::T(Lookahead::Literal(sort)) => Symbol::Literal(*sort),
                    Sym::T(Lookahead::End) => unreachable!("no rule reads the end"),
                    Sym::N(sort) => Symbol::Sort(*sort),
                })
                .collect();
            Some(Rule { kind, result, right })
        })
        .collect();
    let table = Table { rules, starts, actions, gotos };
    Ok(Built { table, counts })
}
