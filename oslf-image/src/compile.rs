//! Tiers (specification, section "Tiers") and what each lowers to.
//!
//! A condition with no modality is tier S. A condition whose only modalities
//! are `<|K|> true` over rules without intrinsic premises is tier E. Both
//! lower to a pattern: a Boolean combination of terms with holes, written in
//! the shape `mettail-elab` writes rule terms. Any other condition is tier M
//! and lowers to a descriptor for the checker; it is not compiled.

use crate::sorting::{ResolvedLabel, Sorted, SortedCondition};
use crate::value::{list, map, s, sort as sort_value, variables};
use crate::{LogicImage, Sort, Term, TypedVariable};
use mettail_elab::canonical::RhoValue;
use std::fmt;

/// Schema tag of a tier-M descriptor (R-INT-4).
pub const DESCRIPTOR_SCHEMA: &str = "mettail-oslf-where/1";

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Tier {
    /// Structure only.
    S,
    /// Structure and enabledness, `<|K|> true`.
    E,
    /// Any other modality.
    M,
}

/// A compiled pattern. A leaf is a term with holes: a variable named `_` is
/// a wildcard, a variable named `_1`, `_2`, ... is a hole that must be filled
/// alike at each of its occurrences, and any other variable is a capture of
/// the receive, standing for its value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Pattern {
    Term(Term),
    Not(Box<Pattern>),
    And(Vec<Pattern>),
    Or(Vec<Pattern>),
}

impl Pattern {
    /// The single term, when the pattern has no connective. This is the form
    /// the node reflects directly.
    pub fn as_term(&self) -> Option<&Term> {
        match self {
            Pattern::Term(term) => Some(term),
            _ => None,
        }
    }

    pub fn to_value(&self) -> RhoValue {
        let tagged = |tag: &str, items: &[Pattern]| {
            let mut out = vec![s(tag)];
            out.extend(items.iter().map(Pattern::to_value));
            RhoValue::List(out)
        };
        match self {
            Pattern::Term(term) => term.encode(),
            Pattern::Not(body) => tagged("~", std::slice::from_ref(body)),
            Pattern::And(items) => tagged("/\\", items),
            Pattern::Or(items) => tagged("\\/", items),
        }
    }
}

impl fmt::Display for Pattern {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let joined = |f: &mut fmt::Formatter<'_>, items: &[Pattern], with: &str| {
            f.write_str("(")?;
            for (index, item) in items.iter().enumerate() {
                if index > 0 {
                    write!(f, " {with} ")?;
                }
                write!(f, "{item}")?;
            }
            f.write_str(")")
        };
        match self {
            Pattern::Term(term) => write!(f, "{term}"),
            Pattern::Not(body) => write!(f, "~{body}"),
            Pattern::And(items) => joined(f, items, "/\\"),
            Pattern::Or(items) => joined(f, items, "\\/"),
        }
    }
}

/// A tier-S or tier-E condition, compiled.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Compiled {
    pub tier: Tier,
    pub sort: Sort,
    pub pattern: Pattern,
    /// The captures of the receive the pattern mentions, in the receive's
    /// order.
    pub captures: Vec<TypedVariable>,
}

/// A tier-M condition, described for the checker (R-INT-4).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Descriptor {
    /// The theory's commitment `L`: the language selector.
    pub theory_commitment: [u8; 32],
    pub image_digest: [u8; 32],
    pub condition: SortedCondition,
}

impl Descriptor {
    pub fn to_value(&self) -> RhoValue {
        map([
            ("schema", s(DESCRIPTOR_SCHEMA)),
            ("theory", RhoValue::Bytes(self.theory_commitment.to_vec())),
            ("image", RhoValue::Bytes(self.image_digest.to_vec())),
            ("sort", sort_value(&self.condition.sort)),
            ("captures", variables(&self.condition.captures)),
            ("condition", sorted_to_value(&self.condition.condition)),
        ])
    }

    pub fn canonical_bytes(&self) -> Vec<u8> {
        self.to_value().canonical_bytes()
    }
}

/// What a well-sorted condition lowers to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Lowered {
    Pattern(Compiled),
    Descriptor(Descriptor),
}

/// The canonical value of a sorted condition. Its bytes are "the canonical
/// bytes of the compiled condition" of R-SEM-11.
pub(crate) fn sorted_to_value(sorted: &Sorted) -> RhoValue {
    let two = |tag: &str, left: &Sorted, right: &Sorted| {
        list([s(tag), sorted_to_value(left), sorted_to_value(right)])
    };
    match sorted {
        Sorted::True => list([s("true")]),
        Sorted::Not(body) => list([s("not"), sorted_to_value(body)]),
        Sorted::And(left, right) => two("and", left, right),
        Sorted::Or(left, right) => two("or", left, right),
        Sorted::Implies(left, right) => two("implies", left, right),
        Sorted::Construct { label, arguments } => {
            list([s("con"), s(label), list(arguments.iter().map(sorted_to_value))])
        },
        Sorted::Pattern { term, .. } => list([s("pat"), term.encode()]),
        Sorted::Compare { comparator, left, right } => {
            list([s("cmp"), s(comparator.name()), left.encode(), right.encode()])
        },
        Sorted::Diamond { label, body } => {
            let label = match label {
                ResolvedLabel::Tau { sort } => list([s("tau"), s(sort)]),
                ResolvedLabel::Context { written, instances, .. } => list([
                    s("ctx"),
                    written.encode(),
                    list(
                        instances
                            .iter()
                            .map(|i| RhoValue::Integer(i.schema as i128)),
                    ),
                ]),
            };
            list([s("dia"), label, sorted_to_value(body)])
        },
    }
}

fn tier_of(image: &LogicImage, sorted: &Sorted) -> Tier {
    match sorted {
        Sorted::True | Sorted::Pattern { .. } => Tier::S,
        Sorted::Not(body) => tier_of(image, body),
        Sorted::And(left, right) | Sorted::Or(left, right) | Sorted::Implies(left, right) => {
            tier_of(image, left).max(tier_of(image, right))
        },
        Sorted::Construct { arguments, .. } => arguments
            .iter()
            .map(|a| tier_of(image, a))
            .max()
            .unwrap_or(Tier::S),
        Sorted::Diamond {
            label: ResolvedLabel::Context { instances, .. },
            body,
        } if **body == Sorted::True
            && instances.iter().all(|instance| {
                image.rules[image.schemata[instance.schema].rule]
                    .intrinsics
                    .is_empty()
            }) =>
        {
            Tier::E
        },
        // A comparison is no pattern: it goes to the checker.
        Sorted::Diamond { .. } | Sorted::Compare { .. } => Tier::M,
    }
}

/// The tier of a well-sorted condition: the highest tier of any of its parts.
pub fn classify(image: &LogicImage, condition: &SortedCondition) -> Tier {
    tier_of(image, &condition.condition)
}

/// Lower a well-sorted condition: tiers S and E to a pattern, tier M to a
/// descriptor.
pub fn compile(image: &LogicImage, condition: &SortedCondition) -> Lowered {
    let tier = classify(image, condition);
    if tier == Tier::M {
        return Lowered::Descriptor(Descriptor {
            theory_commitment: image.theory_commitment,
            image_digest: image.digest(),
            condition: condition.clone(),
        });
    }
    let mut compiler = Compiler {
        image,
        captures: &condition.captures,
        next: 0,
    };
    let pattern = compiler.pattern(&condition.condition);
    let mut mentioned = Vec::new();
    mentions(&pattern, &mut mentioned);
    Lowered::Pattern(Compiled {
        tier,
        sort: condition.sort.clone(),
        captures: condition
            .captures
            .iter()
            .filter(|capture| mentioned.contains(&capture.name))
            .cloned()
            .collect(),
        pattern,
    })
}

fn mentions(pattern: &Pattern, out: &mut Vec<String>) {
    match pattern {
        Pattern::Term(term) => {
            for name in term.variables() {
                if !out.iter().any(|known| known == name) {
                    out.push(name.to_string());
                }
            }
        },
        Pattern::Not(body) => mentions(body, out),
        Pattern::And(items) | Pattern::Or(items) => items.iter().for_each(|i| mentions(i, out)),
    }
}

fn wildcard() -> Term {
    Term::Variable("_".into())
}

fn occurrences(term: &Term, name: &str) -> usize {
    match term {
        Term::Variable(other) => usize::from(other == name),
        Term::Apply(_, arguments) => arguments.iter().map(|a| occurrences(a, name)).sum(),
        _ => 0,
    }
}

struct Compiler<'a> {
    image: &'a LogicImage,
    captures: &'a [TypedVariable],
    next: usize,
}

impl Compiler<'_> {
    /// Rename the variables of `term` that the receive does not bind: one
    /// that occurs once becomes the wildcard, one that occurs more than once
    /// becomes the next numbered hole.
    fn close(&mut self, term: &Term) -> Term {
        let mut renaming: Vec<(String, Term)> = Vec::new();
        for name in term.variables() {
            if name == "_" || self.captures.iter().any(|c| c.name == name) {
                continue;
            }
            let replacement = if occurrences(term, name) == 1 {
                wildcard()
            } else {
                self.next += 1;
                Term::Variable(format!("_{}", self.next))
            };
            renaming.push((name.to_string(), replacement));
        }
        term.substitute(&|name| {
            renaming
                .iter()
                .find(|(known, _)| known == name)
                .map(|(_, term)| term.clone())
        })
    }

    fn pattern(&mut self, sorted: &Sorted) -> Pattern {
        match sorted {
            Sorted::True => Pattern::Term(wildcard()),
            Sorted::Not(body) => Pattern::Not(Box::new(self.pattern(body))),
            Sorted::And(left, right) => {
                let mut items = Vec::new();
                for side in [left, right] {
                    match self.pattern(side) {
                        Pattern::And(inner) => items.extend(inner),
                        other => items.push(other),
                    }
                }
                Pattern::And(items)
            },
            Sorted::Or(left, right) => {
                let mut items = Vec::new();
                for side in [left, right] {
                    match self.pattern(side) {
                        Pattern::Or(inner) => items.extend(inner),
                        other => items.push(other),
                    }
                }
                Pattern::Or(items)
            },
            Sorted::Implies(left, right) => {
                Pattern::Or(vec![Pattern::Not(Box::new(self.pattern(left))), self.pattern(right)])
            },
            Sorted::Pattern { term, .. } => Pattern::Term(self.close(term)),
            Sorted::Construct { label, arguments } => {
                let compiled: Vec<Pattern> = arguments.iter().map(|a| self.pattern(a)).collect();
                // Where an argument compiled to a term it is placed in the
                // constructor's own term. Any other argument leaves a
                // wildcard there and is lifted beside it.
                let frame: Vec<Term> = compiled
                    .iter()
                    .map(|p| p.as_term().cloned().unwrap_or_else(wildcard))
                    .collect();
                let head = Pattern::Term(Term::Apply(label.clone(), frame));
                let mut items = vec![head];
                for (index, argument) in compiled.iter().enumerate() {
                    if argument.as_term().is_none() {
                        items.push(lift(argument, label, compiled.len(), index));
                    }
                }
                if items.len() == 1 {
                    items.pop().expect("one item")
                } else {
                    Pattern::And(items)
                }
            },
            Sorted::Diamond {
                label: ResolvedLabel::Context { instances, .. },
                ..
            } => {
                // Tier E: enabled at K[u] iff the term matches the schema's
                // pattern under what K gives the shared variables.
                let mut items: Vec<Pattern> = Vec::new();
                for instance in instances {
                    let schema = &self.image.schemata[instance.schema];
                    let under = schema.pattern.substitute(&|name| {
                        instance
                            .shared
                            .iter()
                            .find(|(variable, _)| variable.name == name)
                            .map(|(_, value)| value.clone())
                    });
                    items.push(Pattern::Term(self.close_schema(&under, &schema.pattern, instance)));
                }
                if items.len() == 1 {
                    items.pop().expect("one item")
                } else {
                    Pattern::Or(items)
                }
            },
            Sorted::Diamond { label: ResolvedLabel::Tau { .. }, .. } => {
                unreachable!("a tau modality is tier M and is not compiled")
            },
            Sorted::Compare { .. } => {
                unreachable!("a comparison is tier M and is not compiled")
            },
        }
    }

    /// Close a schema's pattern after its shared variables were replaced.
    /// The schema's own remaining variables are holes even when a capture of
    /// the receive happens to have the same name.
    fn close_schema(
        &mut self,
        substituted: &Term,
        original: &Term,
        instance: &crate::Instance,
    ) -> Term {
        let own: Vec<&str> = original
            .variables()
            .into_iter()
            .filter(|name| {
                !instance
                    .shared
                    .iter()
                    .any(|(variable, _)| variable.name == *name)
            })
            .collect();
        if own
            .iter()
            .any(|name| self.captures.iter().any(|c| c.name == *name))
        {
            // Rename the schema's own variables apart from the captures
            // before substituting, so that neither is taken for the other.
            let apart = original.substitute(&|name| {
                own.contains(&name)
                    .then(|| Term::Variable(format!("{name}'")))
            });
            let under = apart.substitute(&|name| {
                instance
                    .shared
                    .iter()
                    .find(|(variable, _)| variable.name == name)
                    .map(|(_, value)| value.clone())
            });
            return self.close(&under);
        }
        self.close(substituted)
    }
}

/// `pattern`, which describes argument `index` of `label`, as a pattern on
/// the whole term.
fn lift(pattern: &Pattern, label: &str, arity: usize, index: usize) -> Pattern {
    match pattern {
        Pattern::Term(term) => {
            let mut arguments = vec![wildcard(); arity];
            arguments[index] = term.clone();
            Pattern::Term(Term::Apply(label.to_string(), arguments))
        },
        Pattern::Not(body) => Pattern::Not(Box::new(lift(body, label, arity, index))),
        Pattern::And(items) => {
            Pattern::And(items.iter().map(|i| lift(i, label, arity, index)).collect())
        },
        Pattern::Or(items) => {
            Pattern::Or(items.iter().map(|i| lift(i, label, arity, index)).collect())
        },
    }
}
