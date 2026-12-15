//! The standalone checker (R-SEM-8) for `collection = Set`.
//!
//! `check` is a pure function of the image, the sorted condition, the term,
//! the captured values, the budget, the cost schedule and the engine. It
//! never fails: whatever it cannot decide is the verdict `Undecided`.
//!
//! Cost. The checker has no price of its own. Every charge is an entry of
//! the node's schedule, named by [`CostSchedule`] and priced by the node:
//!
//! * `and` is charged as the schedule's Boolean and; `or` and `implies` as
//!   its Boolean or; `not` is not charged, as the node does not charge it;
//! * a term pattern, a constructor condition and the match of a term against
//!   a rule's left side are charged as match steps;
//! * each derivation found is charged the substitution that builds its
//!   reduct.
//!
//! The budget is in the same unit. A charge that would pass it is not made;
//! the work it was for is abandoned, the clause it belongs to is
//! `Undecided`, and the cost reported is what was charged before it.

use crate::sorting::{ResolvedLabel, Sorted, SortedCondition};
use crate::{LogicImage, Term};

/// The entries of the node's cost schedule the checker uses
/// (`rholang/src/rust/interpreter/accounting/costs.rs`). The node supplies
/// the prices; this crate holds none.
pub trait CostSchedule {
    /// `boolean_and_cost()`.
    fn boolean_and(&self) -> u64;
    /// `boolean_or_cost()`.
    fn boolean_or(&self) -> u64;
    /// `match_steps_cost(steps)`.
    fn match_steps(&self, steps: u64) -> u64;
    /// The charge the node makes for a substitution: the size of the
    /// substituted term, as the node measures it.
    fn substitution(&self, reduct: &Term) -> u64;
}

/// The matcher and the substitution. On the node these are the node's own
/// (R-INT-6); [`SyntacticEngine`] is the reference used standalone.
pub trait Engine {
    /// Match `subject` against `pattern`, extending `bindings`. Returns
    /// whether it matched and how many match steps were taken.
    fn match_term(
        &self,
        pattern: &Term,
        subject: &Term,
        bindings: &mut Vec<(String, Term)>,
    ) -> (bool, u64);

    /// `template` with its variables replaced from `bindings`; `None` if a
    /// variable has no binding.
    fn substitute(&self, template: &Term, bindings: &[(String, Term)]) -> Option<Term>;
}

/// Syntactic matching and substitution on first-order terms. A match step is
/// one node of the pattern visited; a match stops at its first mismatch,
/// arguments left to right. A variable named `_` matches anything and binds
/// nothing.
pub struct SyntacticEngine;

impl SyntacticEngine {
    fn walk(
        pattern: &Term,
        subject: &Term,
        bindings: &mut Vec<(String, Term)>,
        steps: &mut u64,
    ) -> bool {
        *steps += 1;
        match (pattern, subject) {
            (Term::Variable(name), _) if name == "_" => true,
            (Term::Variable(name), _) => match bindings.iter().find(|(known, _)| known == name) {
                Some((_, bound)) => bound == subject,
                None => {
                    bindings.push((name.clone(), subject.clone()));
                    true
                },
            },
            (Term::Apply(label, arguments), Term::Apply(other, others)) => {
                label == other
                    && arguments.len() == others.len()
                    && arguments
                        .iter()
                        .zip(others)
                        .all(|(a, b)| Self::walk(a, b, bindings, steps))
            },
            (Term::Literal(a), Term::Literal(b)) => a == b,
            _ => false,
        }
    }
}

impl Engine for SyntacticEngine {
    fn match_term(
        &self,
        pattern: &Term,
        subject: &Term,
        bindings: &mut Vec<(String, Term)>,
    ) -> (bool, u64) {
        let mut steps = 0;
        let matched = Self::walk(pattern, subject, bindings, &mut steps);
        (matched, steps)
    }

    fn substitute(&self, template: &Term, bindings: &[(String, Term)]) -> Option<Term> {
        match template {
            Term::Variable(name) => bindings
                .iter()
                .find(|(known, _)| known == name)
                .map(|(_, term)| term.clone()),
            Term::Apply(label, arguments) => arguments
                .iter()
                .map(|argument| self.substitute(argument, bindings))
                .collect::<Option<Vec<_>>>()
                .map(|arguments| Term::Apply(label.clone(), arguments)),
            Term::Literal(_) => Some(template.clone()),
            Term::Hole | Term::Other { .. } => None,
        }
    }
}

/// The three verdicts of R-SEM-8.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Holds,
    DoesNotHold,
    Undecided,
}

impl Verdict {
    fn not(self) -> Verdict {
        match self {
            Verdict::Holds => Verdict::DoesNotHold,
            Verdict::DoesNotHold => Verdict::Holds,
            Verdict::Undecided => Verdict::Undecided,
        }
    }
}

/// A checker: the node's prices and an engine.
pub struct Checker<'a> {
    pub schedule: &'a dyn CostSchedule,
    pub engine: &'a dyn Engine,
}

struct Run<'a> {
    image: &'a LogicImage,
    schedule: &'a dyn CostSchedule,
    engine: &'a dyn Engine,
    captures: &'a [(String, Term)],
    budget: u64,
    cost: u64,
    exhausted: bool,
}

fn closed(term: &Term) -> bool {
    match term {
        Term::Variable(_) | Term::Hole | Term::Other { .. } => false,
        Term::Apply(_, arguments) => arguments.iter().all(closed),
        Term::Literal(_) => true,
    }
}

fn replace_at(term: &Term, position: &[u32], with: &Term) -> Term {
    match (position.split_first(), term) {
        (None, _) => with.clone(),
        (Some((&index, rest)), Term::Apply(label, arguments)) => Term::Apply(
            label.clone(),
            arguments
                .iter()
                .enumerate()
                .map(|(at, a)| {
                    if at == index as usize {
                        replace_at(a, rest, with)
                    } else {
                        a.clone()
                    }
                })
                .collect(),
        ),
        (Some(_), other) => other.clone(),
    }
}

impl Checker<'_> {
    /// `check(image, condition, term, captures, budget) -> (verdict, cost)`.
    ///
    /// `condition` must have been sorted against `image`. `term` is the
    /// closed term under test. `captures` gives a closed term for each
    /// variable of the receive the condition mentions. The cost never
    /// exceeds `budget`.
    pub fn check(
        &self,
        image: &LogicImage,
        condition: &SortedCondition,
        term: &Term,
        captures: &[(String, Term)],
        budget: u64,
    ) -> (Verdict, u64) {
        let supplied = |name: &str| captures.iter().any(|(known, _)| known == name);
        if !closed(term)
            || captures.iter().any(|(_, value)| !closed(value))
            || !condition
                .captures
                .iter()
                .all(|capture| supplied(&capture.name))
        {
            return (Verdict::Undecided, 0);
        }
        let mut run = Run {
            image,
            schedule: self.schedule,
            engine: self.engine,
            captures,
            budget,
            cost: 0,
            exhausted: false,
        };
        let verdict = run.check(&condition.condition, term);
        (verdict, run.cost)
    }
}

impl Run<'_> {
    /// Make a charge. False, and nothing charged, if it would pass the
    /// budget or the budget was already passed.
    fn charge(&mut self, amount: u64) -> bool {
        if self.exhausted {
            return false;
        }
        match self.cost.checked_add(amount) {
            Some(total) if total <= self.budget => {
                self.cost = total;
                true
            },
            _ => {
                self.exhausted = true;
                false
            },
        }
    }

    /// Match and charge the steps. `None` if the charge could not be made.
    fn matched(
        &mut self,
        pattern: &Term,
        subject: &Term,
        bindings: &mut Vec<(String, Term)>,
    ) -> Option<bool> {
        if self.exhausted {
            return None;
        }
        let (matched, steps) = self.engine.match_term(pattern, subject, bindings);
        let price = self.schedule.match_steps(steps);
        self.charge(price).then_some(matched)
    }

    fn check(&mut self, condition: &Sorted, term: &Term) -> Verdict {
        if self.exhausted {
            return Verdict::Undecided;
        }
        match condition {
            Sorted::True => Verdict::Holds,
            Sorted::Not(body) => self.check(body, term).not(),
            Sorted::And(left, right) => {
                let price = self.schedule.boolean_and();
                if !self.charge(price) {
                    return Verdict::Undecided;
                }
                self.both(left, right, term, false)
            },
            Sorted::Or(left, right) => {
                let price = self.schedule.boolean_or();
                if !self.charge(price) {
                    return Verdict::Undecided;
                }
                self.both(left, right, term, true).not()
            },
            Sorted::Implies(left, right) => {
                // `a implies b` is `not a or b`, and is priced as the or.
                let price = self.schedule.boolean_or();
                if !self.charge(price) {
                    return Verdict::Undecided;
                }
                match self.check(left, term) {
                    Verdict::DoesNotHold => Verdict::Holds,
                    Verdict::Holds => self.check(right, term),
                    Verdict::Undecided => match self.check(right, term) {
                        Verdict::Holds => Verdict::Holds,
                        _ => Verdict::Undecided,
                    },
                }
            },
            Sorted::Pattern { term: pattern, .. } => {
                let mut bindings = self.captures.to_vec();
                match self.matched(pattern, term, &mut bindings) {
                    Some(true) => Verdict::Holds,
                    Some(false) => Verdict::DoesNotHold,
                    None => Verdict::Undecided,
                }
            },
            Sorted::Construct { label, arguments } => {
                // One pattern level: is the term this constructor applied?
                let price = self.schedule.match_steps(1);
                if !self.charge(price) {
                    return Verdict::Undecided;
                }
                let Term::Apply(root, subterms) = term else {
                    return Verdict::DoesNotHold;
                };
                if root != label || subterms.len() != arguments.len() {
                    return Verdict::DoesNotHold;
                }
                let mut undecided = false;
                for (argument, subterm) in arguments.iter().zip(subterms) {
                    match self.check(argument, subterm) {
                        Verdict::DoesNotHold => return Verdict::DoesNotHold,
                        Verdict::Undecided => undecided = true,
                        Verdict::Holds => {},
                    }
                }
                if undecided {
                    Verdict::Undecided
                } else {
                    Verdict::Holds
                }
            },
            Sorted::Diamond { label, body } => match label {
                ResolvedLabel::Context { instances, .. } => self.context(instances, body, term),
                ResolvedLabel::Tau { .. } => self.tau(body, term),
            },
        }
    }

    /// Strong Kleene conjunction, left to right, of the two sides, each
    /// negated when `negate` is set. With `negate`, the caller negates the
    /// result to obtain the disjunction.
    fn both(&mut self, left: &Sorted, right: &Sorted, term: &Term, negate: bool) -> Verdict {
        let side = |verdict: Verdict| if negate { verdict.not() } else { verdict };
        match side(self.check(left, term)) {
            Verdict::DoesNotHold => Verdict::DoesNotHold,
            Verdict::Holds => side(self.check(right, term)),
            Verdict::Undecided => match side(self.check(right, term)) {
                Verdict::DoesNotHold => Verdict::DoesNotHold,
                _ => Verdict::Undecided,
            },
        }
    }

    /// Build a reduct, charge its substitution and check `body` on the
    /// target `target_of(reduct)`.
    fn derivation(
        &mut self,
        rule: usize,
        bindings: &[(String, Term)],
        body: &Sorted,
        target_of: &dyn Fn(Term) -> Term,
    ) -> Verdict {
        let rule = &self.image.rules[rule];
        if !rule.intrinsics.is_empty() {
            // The target needs the intrinsic's outputs, which substitution
            // does not give.
            return Verdict::Undecided;
        }
        let Some(reduct) = self.engine.substitute(&rule.right, bindings) else {
            return Verdict::Undecided;
        };
        let price = self.schedule.substitution(&reduct);
        if !self.charge(price) {
            return Verdict::Undecided;
        }
        self.check(body, &target_of(reduct))
    }

    /// `<|K|> body` (R-SEM-1): over the schemata `K` is an instance of, in
    /// table order.
    fn context(&mut self, instances: &[crate::Instance], body: &Sorted, term: &Term) -> Verdict {
        let mut undecided = false;
        for instance in instances {
            let schema = &self.image.schemata[instance.schema];
            // What the written context gives the schema's variables, with
            // the receive's captures put in.
            let mut bindings: Vec<(String, Term)> = Vec::new();
            let mut given = true;
            for (variable, value) in instance.shared.iter().chain(&instance.parameters) {
                match self.engine.substitute(value, self.captures) {
                    Some(value) => bindings.push((variable.name.clone(), value)),
                    None => given = false,
                }
            }
            if !given {
                undecided = true;
                continue;
            }
            match self.matched(&schema.pattern, term, &mut bindings) {
                None => return Verdict::Undecided,
                Some(false) => continue,
                Some(true) => {},
            }
            match self.derivation(schema.rule, &bindings, body, &|reduct| reduct) {
                Verdict::Holds => return Verdict::Holds,
                Verdict::Undecided => undecided = true,
                Verdict::DoesNotHold => {},
            }
            if self.exhausted {
                return Verdict::Undecided;
            }
        }
        if undecided {
            Verdict::Undecided
        } else {
            Verdict::DoesNotHold
        }
    }

    /// `<||> body` (R-SEM-2): every rule against every subterm at a reactive
    /// position, positions in pre-order, rules in table order.
    fn tau(&mut self, body: &Sorted, term: &Term) -> Verdict {
        // A rule this image could not turn into a pattern may still fire, so
        // without a witness the answer cannot be "does not hold".
        let mut undecided = self.image.rules.iter().any(|rule| rule.withheld.is_some())
            || !self.image.report.unrecognised_conditional_rules.is_empty();
        let mut positions = Vec::new();
        self.reactive_positions(term, &mut Vec::new(), &mut positions);
        for position in &positions {
            let redex = term.at(position).expect("a position of this term");
            for rule in 0..self.image.rules.len() {
                if self.image.rules[rule].withheld.is_some() {
                    continue;
                }
                let left = self.image.rules[rule].left.clone();
                let mut bindings = Vec::new();
                match self.matched(&left, redex, &mut bindings) {
                    None => return Verdict::Undecided,
                    Some(false) => continue,
                    Some(true) => {},
                }
                let verdict = self.derivation(rule, &bindings, body, &|reduct| {
                    replace_at(term, position, &reduct)
                });
                match verdict {
                    Verdict::Holds => return Verdict::Holds,
                    Verdict::Undecided => undecided = true,
                    Verdict::DoesNotHold => {},
                }
                if self.exhausted {
                    return Verdict::Undecided;
                }
            }
        }
        if undecided {
            Verdict::Undecided
        } else {
            Verdict::DoesNotHold
        }
    }

    fn reactive_positions(&self, term: &Term, here: &mut Vec<u32>, out: &mut Vec<Vec<u32>>) {
        out.push(here.clone());
        let Term::Apply(label, arguments) = term else {
            return;
        };
        let reactive = self
            .image
            .reactive
            .iter()
            .flat_map(|(_, entries)| entries)
            .find(|entry| &entry.constructor == label);
        let Some(reactive) = reactive else { return };
        for &index in &reactive.positions {
            if let Some(argument) = arguments.get(index as usize) {
                here.push(index);
                self.reactive_positions(argument, here, out);
                here.pop();
            }
        }
    }
}
