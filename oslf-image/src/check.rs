//! The standalone checker (R-SEM-8) for `collection = Set`.
//!
//! `check` is a pure function of the image, the sorted condition, the term,
//! the captured values, the budget, the cost schedule and the engine. It
//! never fails: whatever it cannot decide is the verdict `Undecided`, which
//! carries its [`Cause`].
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
//! The budget is in the same unit. A match is given the steps the remaining
//! budget pays for and stops there; the steps it took are charged. Any other
//! charge that would pass the budget is not made. Either way the clause is
//! `Undecided` and the cost reported is what was charged, never more than
//! the budget.

use crate::sorting::{ResolvedLabel, Sorted, SortedCondition};
use crate::{Comparator, LogicImage, Term};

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
    /// The charge rholang makes for comparing these two values with this
    /// comparator. Both sides are closed. It is charged before the engine
    /// is asked.
    fn comparison(&self, comparator: Comparator, left: &Term, right: &Term) -> u64;
}

/// The matcher and the substitution. On the node these are the node's own
/// (R-INT-6); [`SyntacticEngine`] is the reference used standalone.
pub trait Engine {
    /// Match `subject` against `pattern`, extending `bindings`, taking at
    /// most `step_limit` match steps. Returns the outcome and the steps
    /// taken, which never exceed the limit.
    fn match_term(
        &self,
        pattern: &Term,
        subject: &Term,
        bindings: &mut Vec<(String, Term)>,
        step_limit: u64,
    ) -> (Matching, u64);

    /// `template` with its variables replaced from `bindings`; `None` if a
    /// variable has no binding.
    fn substitute(&self, template: &Term, bindings: &[(String, Term)]) -> Option<Term>;

    /// Compare two closed scalars as rholang compares values of their kind.
    /// Each side is a `^scalar/<Kind>` leaf or a literal as the condition
    /// wrote it. A side may also be any other closed term, when the receive
    /// bound a variable at a sort of the theory to a value that is no
    /// scalar: sorting cannot refuse that. An engine that compares answers
    /// [`Comparison::Error`] for such a side. An engine that compares
    /// nothing answers [`Comparison::Unserved`], which is what this default
    /// does.
    fn compare(&self, _comparator: Comparator, _left: &Term, _right: &Term) -> Comparison {
        Comparison::Unserved
    }
}

/// How a comparison ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Comparison {
    Holds,
    DoesNotHold,
    /// The comparison could not be evaluated on these two values: rholang's
    /// own operator gave an error.
    Error,
    /// The engine does not compare. Nothing is known.
    Unserved,
}

/// How a match ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Matching {
    Matched,
    Failed,
    /// The next step would have passed the step limit. Nothing is known
    /// about whether the term matches.
    LimitReached,
    /// The engine does not match patterns of this shape. Nothing is known
    /// about whether the term matches, and more budget would not help.
    Unserved,
}

/// Syntactic matching and substitution on first-order terms. A match step is
/// one node of the pattern visited; a match stops at its first mismatch,
/// arguments left to right. A variable named `_` matches anything and binds
/// nothing.
pub struct SyntacticEngine;

impl SyntacticEngine {
    /// `None` when the step limit was reached.
    fn walk(
        pattern: &Term,
        subject: &Term,
        bindings: &mut Vec<(String, Term)>,
        steps: &mut u64,
        limit: u64,
    ) -> Option<bool> {
        if *steps >= limit {
            return None;
        }
        *steps += 1;
        Some(match (pattern, subject) {
            (Term::Variable(name), _) if name == "_" => true,
            (Term::Variable(name), _) => match bindings.iter().find(|(known, _)| known == name) {
                Some((_, bound)) => bound == subject,
                None => {
                    bindings.push((name.clone(), subject.clone()));
                    true
                },
            },
            (Term::Apply(label, arguments), Term::Apply(other, others)) => {
                if label != other || arguments.len() != others.len() {
                    return Some(false);
                }
                for (a, b) in arguments.iter().zip(others) {
                    if !Self::walk(a, b, bindings, steps, limit)? {
                        return Some(false);
                    }
                }
                true
            },
            (Term::Literal(a), Term::Literal(b)) => a == b,
            _ => false,
        })
    }
}

impl Engine for SyntacticEngine {
    fn match_term(
        &self,
        pattern: &Term,
        subject: &Term,
        bindings: &mut Vec<(String, Term)>,
        step_limit: u64,
    ) -> (Matching, u64) {
        let mut steps = 0;
        let outcome = match Self::walk(pattern, subject, bindings, &mut steps, step_limit) {
            Some(true) => Matching::Matched,
            Some(false) => Matching::Failed,
            None => Matching::LimitReached,
        };
        (outcome, steps)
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

/// Why a check is undecided. The checker records the cause where it stops;
/// it is never worked out afterwards.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cause {
    /// The budget stopped the run. A larger budget may decide it.
    Budget,
    /// The image holds a rule it could not turn into a pattern (a withheld
    /// rule or an unrecognised conditional rule), so a step of the term
    /// cannot be ruled out.
    WithheldRule,
    /// A rule fired whose target needs the output of an intrinsic premise.
    IntrinsicPremise,
    /// The engine does not serve a pattern or a template that was needed.
    Unserved,
    /// The term or a capture is not closed, or a capture is missing.
    Input,
    /// The engine's comparison of two scalars gave an error.
    ComparisonError,
}

impl Cause {
    /// The cause of two undecided parts taken together: the budget if either
    /// is the budget, since nothing was evaluated after it; otherwise the
    /// first met.
    fn with(self, later: Cause) -> Cause {
        if later == Cause::Budget {
            Cause::Budget
        } else {
            self
        }
    }
}

fn joined(first: Option<Cause>, later: Cause) -> Option<Cause> {
    Some(match first {
        Some(first) => first.with(later),
        None => later,
    })
}

/// In what order a connective evaluates its two sides.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Order {
    /// Left to right, charged first, stopping at a left side that decides
    /// it. This is the order of every condition without a comparison.
    StopWhenDecided,
    /// As rholang evaluates its own `and` and `or`: a connective that holds
    /// a comparison evaluates both sides, left then right, and is charged
    /// after them. A connective that holds none is as above.
    BothSides,
}

/// THE SWITCH: the order [`Checker::check`] uses. One line.
pub const ORDER: Order = Order::StopWhenDecided;

/// Whether a comparison stands anywhere in `condition`.
fn holds_a_comparison(condition: &Sorted) -> bool {
    match condition {
        Sorted::Compare { .. } => true,
        Sorted::True | Sorted::Pattern { .. } => false,
        Sorted::Not(body) | Sorted::Diamond { body, .. } => holds_a_comparison(body),
        Sorted::And(left, right) | Sorted::Or(left, right) | Sorted::Implies(left, right) => {
            holds_a_comparison(left) || holds_a_comparison(right)
        },
        Sorted::Construct { arguments, .. } => arguments.iter().any(holds_a_comparison),
    }
}

/// The three verdicts of R-SEM-8. `Undecided` carries its cause.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Holds,
    DoesNotHold,
    Undecided(Cause),
}

impl Verdict {
    fn not(self) -> Verdict {
        match self {
            Verdict::Holds => Verdict::DoesNotHold,
            Verdict::DoesNotHold => Verdict::Holds,
            Verdict::Undecided(cause) => Verdict::Undecided(cause),
        }
    }

    /// Whether the verdict is undecided, whatever the cause.
    pub fn is_undecided(self) -> bool {
        matches!(self, Verdict::Undecided(_))
    }
}

const STOPPED: Verdict = Verdict::Undecided(Cause::Budget);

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
    order: Order,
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
        self.check_in(ORDER, image, condition, term, captures, budget)
    }

    /// [`Checker::check`] in a given order. For the tests that run both;
    /// a node calls `check`.
    #[doc(hidden)]
    pub fn check_in(
        &self,
        order: Order,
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
            return (Verdict::Undecided(Cause::Input), 0);
        }
        let mut run = Run {
            image,
            schedule: self.schedule,
            engine: self.engine,
            captures,
            budget,
            cost: 0,
            exhausted: false,
            order,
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

    /// The most match steps the remaining budget pays for: the largest `n`
    /// with `match_steps(n)` within what is left. The price is the node's
    /// function, taken to be monotone; it is searched, not inverted.
    fn step_limit(&self) -> u64 {
        let remaining = self.budget - self.cost;
        let affordable = |steps: u64| self.schedule.match_steps(steps) <= remaining;
        if !affordable(1) {
            return 0;
        }
        let mut low = 1u64;
        let mut high = 2u64;
        while high < (1 << 62) && affordable(high) {
            low = high;
            high *= 2;
        }
        if affordable(high) {
            return high;
        }
        while high - low > 1 {
            let middle = low + (high - low) / 2;
            if affordable(middle) {
                low = middle;
            } else {
                high = middle;
            }
        }
        low
    }

    /// Match within what the budget pays for, and charge the steps taken.
    /// `Err(Budget)` if the match was cut short: the budget is then spent.
    /// `Err(Unserved)` if the engine does not match this pattern.
    fn matched(
        &mut self,
        pattern: &Term,
        subject: &Term,
        bindings: &mut Vec<(String, Term)>,
    ) -> Result<bool, Cause> {
        if self.exhausted {
            return Err(Cause::Budget);
        }
        let limit = self.step_limit();
        let (outcome, steps) = self.engine.match_term(pattern, subject, bindings, limit);
        // The steps taken are within the limit, so this charge is within the
        // budget. An engine that overran its limit is charged what fits.
        let price = self.schedule.match_steps(steps.min(limit));
        self.charge(price);
        match outcome {
            Matching::Matched => Ok(true),
            Matching::Failed => Ok(false),
            Matching::LimitReached => {
                self.exhausted = true;
                Err(Cause::Budget)
            },
            Matching::Unserved if self.exhausted => Err(Cause::Budget),
            Matching::Unserved => Err(Cause::Unserved),
        }
    }

    fn check(&mut self, condition: &Sorted, term: &Term) -> Verdict {
        if self.exhausted {
            return STOPPED;
        }
        if self.order == Order::BothSides {
            if let Sorted::And(left, right)
            | Sorted::Or(left, right)
            | Sorted::Implies(left, right) = condition
            {
                if holds_a_comparison(condition) {
                    return self.both_sides(condition, left, right, term);
                }
            }
        }
        match condition {
            Sorted::True => Verdict::Holds,
            Sorted::Not(body) => self.check(body, term).not(),
            Sorted::And(left, right) => {
                let price = self.schedule.boolean_and();
                if !self.charge(price) {
                    return STOPPED;
                }
                self.both(left, right, term, false)
            },
            Sorted::Or(left, right) => {
                let price = self.schedule.boolean_or();
                if !self.charge(price) {
                    return STOPPED;
                }
                self.both(left, right, term, true).not()
            },
            Sorted::Implies(left, right) => {
                // `a implies b` is `not a or b`, and is priced as the or.
                let price = self.schedule.boolean_or();
                if !self.charge(price) {
                    return STOPPED;
                }
                match self.check(left, term) {
                    Verdict::DoesNotHold => Verdict::Holds,
                    Verdict::Holds => self.check(right, term),
                    Verdict::Undecided(cause) => match self.check(right, term) {
                        Verdict::Holds => Verdict::Holds,
                        Verdict::DoesNotHold => Verdict::Undecided(cause),
                        Verdict::Undecided(later) => Verdict::Undecided(cause.with(later)),
                    },
                }
            },
            Sorted::Pattern { term: pattern, .. } => {
                let mut bindings = self.captures.to_vec();
                match self.matched(pattern, term, &mut bindings) {
                    Ok(true) => Verdict::Holds,
                    Ok(false) => Verdict::DoesNotHold,
                    Err(cause) => Verdict::Undecided(cause),
                }
            },
            Sorted::Compare { comparator, left, right } => {
                let side = |side: &Term| match side {
                    Term::Variable(name) => self
                        .captures
                        .iter()
                        .find(|(known, _)| known == name)
                        .map(|(_, value)| value.clone()),
                    other => Some(other.clone()),
                };
                let (Some(left), Some(right)) = (side(left), side(right)) else {
                    return Verdict::Undecided(Cause::Input);
                };
                let price = self.schedule.comparison(*comparator, &left, &right);
                if !self.charge(price) {
                    return STOPPED;
                }
                match self.engine.compare(*comparator, &left, &right) {
                    Comparison::Holds => Verdict::Holds,
                    Comparison::DoesNotHold => Verdict::DoesNotHold,
                    Comparison::Unserved => Verdict::Undecided(Cause::Unserved),
                    // Not ruled yet (21 Dec): what a check answers when a
                    // comparison errors. Until it is, the comparison is
                    // undecided with a cause of its own, and this arm is
                    // the one place to change.
                    Comparison::Error => Verdict::Undecided(Cause::ComparisonError),
                }
            },
            Sorted::Construct { label, arguments } => {
                // One pattern level: is the term this constructor applied?
                if self.step_limit() == 0 {
                    self.exhausted = true;
                    return STOPPED;
                }
                let price = self.schedule.match_steps(1);
                if !self.charge(price) {
                    return STOPPED;
                }
                let Term::Apply(root, subterms) = term else {
                    return Verdict::DoesNotHold;
                };
                if root != label || subterms.len() != arguments.len() {
                    return Verdict::DoesNotHold;
                }
                let mut undecided = None;
                for (argument, subterm) in arguments.iter().zip(subterms) {
                    match self.check(argument, subterm) {
                        Verdict::DoesNotHold => return Verdict::DoesNotHold,
                        Verdict::Undecided(cause) => undecided = joined(undecided, cause),
                        Verdict::Holds => {},
                    }
                }
                match undecided {
                    Some(cause) => Verdict::Undecided(cause),
                    None => Verdict::Holds,
                }
            },
            Sorted::Diamond { label, body } => match label {
                ResolvedLabel::Context { instances, .. } => self.context(instances, body, term),
                ResolvedLabel::Tau { .. } => self.tau(body, term),
            },
        }
    }

    /// A connective in [`Order::BothSides`]: both sides, left then right,
    /// then the connective's own charge, then the strong Kleene value.
    fn both_sides(
        &mut self,
        connective: &Sorted,
        left: &Sorted,
        right: &Sorted,
        term: &Term,
    ) -> Verdict {
        let left = self.check(left, term);
        let right = self.check(right, term);
        if self.exhausted {
            return STOPPED;
        }
        let price = match connective {
            Sorted::And(..) => self.schedule.boolean_and(),
            _ => self.schedule.boolean_or(),
        };
        if !self.charge(price) {
            return STOPPED;
        }
        let and = |left: Verdict, right: Verdict| match (left, right) {
            (Verdict::DoesNotHold, _) | (_, Verdict::DoesNotHold) => Verdict::DoesNotHold,
            (Verdict::Holds, Verdict::Holds) => Verdict::Holds,
            (Verdict::Undecided(cause), Verdict::Undecided(later)) => {
                Verdict::Undecided(cause.with(later))
            },
            (Verdict::Undecided(cause), _) | (_, Verdict::Undecided(cause)) => {
                Verdict::Undecided(cause)
            },
        };
        match connective {
            Sorted::And(..) => and(left, right),
            Sorted::Or(..) => and(left.not(), right.not()).not(),
            _ => and(left, right.not()).not(),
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
            Verdict::Undecided(cause) => match side(self.check(right, term)) {
                Verdict::DoesNotHold => Verdict::DoesNotHold,
                Verdict::Holds => Verdict::Undecided(cause),
                Verdict::Undecided(later) => Verdict::Undecided(cause.with(later)),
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
            return Verdict::Undecided(Cause::IntrinsicPremise);
        }
        let Some(reduct) = self.engine.substitute(&rule.right, bindings) else {
            return Verdict::Undecided(Cause::Unserved);
        };
        let price = self.schedule.substitution(&reduct);
        if !self.charge(price) {
            return STOPPED;
        }
        self.check(body, &target_of(reduct))
    }

    /// `<|K|> body` (R-SEM-1): over the schemata `K` is an instance of, in
    /// table order.
    fn context(&mut self, instances: &[crate::Instance], body: &Sorted, term: &Term) -> Verdict {
        let mut undecided = None;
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
                undecided = joined(undecided, Cause::Unserved);
                continue;
            }
            match self.matched(&schema.pattern, term, &mut bindings) {
                Err(Cause::Budget) => return STOPPED,
                Err(cause) => {
                    undecided = joined(undecided, cause);
                    continue;
                },
                Ok(false) => continue,
                Ok(true) => {},
            }
            match self.derivation(schema.rule, &bindings, body, &|reduct| reduct) {
                Verdict::Holds => return Verdict::Holds,
                Verdict::Undecided(cause) => undecided = joined(undecided, cause),
                Verdict::DoesNotHold => {},
            }
            if self.exhausted {
                return STOPPED;
            }
        }
        match undecided {
            Some(cause) => Verdict::Undecided(cause),
            None => Verdict::DoesNotHold,
        }
    }

    /// `<||> body` (R-SEM-2): every rule against every subterm at a reactive
    /// position, positions in pre-order, rules in table order.
    fn tau(&mut self, body: &Sorted, term: &Term) -> Verdict {
        // A rule this image could not turn into a pattern may still fire, so
        // without a witness the answer cannot be "does not hold".
        let unseen = self.image.rules.iter().any(|rule| rule.withheld.is_some())
            || !self.image.report.unrecognised_conditional_rules.is_empty();
        let mut undecided = unseen.then_some(Cause::WithheldRule);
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
                    Err(Cause::Budget) => return STOPPED,
                    Err(cause) => {
                        undecided = joined(undecided, cause);
                        continue;
                    },
                    Ok(false) => continue,
                    Ok(true) => {},
                }
                let verdict = self.derivation(rule, &bindings, body, &|reduct| {
                    replace_at(term, position, &reduct)
                });
                match verdict {
                    Verdict::Holds => return Verdict::Holds,
                    Verdict::Undecided(cause) => undecided = joined(undecided, cause),
                    Verdict::DoesNotHold => {},
                }
                if self.exhausted {
                    return STOPPED;
                }
            }
        }
        match undecided {
            Some(cause) => Verdict::Undecided(cause),
            None => Verdict::DoesNotHold,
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
