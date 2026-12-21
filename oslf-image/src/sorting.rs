//! Sorting a condition against an image (R-SYN-2, R-SYN-5 to R-SYN-7).

use crate::collection;
use crate::resolve::{resolve_context, Instance, ResolveError};
use crate::{Collection, Comparator, Condition, Label, LogicImage, Sort, Term, TypedVariable};
use std::fmt;

/// Why a condition is refused. `rule` is the requirement it breaks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SortError {
    pub rule: &'static str,
    pub message: String,
}

impl fmt::Display for SortError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.rule, self.message)
    }
}

impl std::error::Error for SortError {}

fn refuse<T>(rule: &'static str, message: String) -> Result<T, SortError> {
    Err(SortError { rule, message })
}

/// A label after resolution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ResolvedLabel {
    Tau {
        sort: String,
    },
    Context {
        written: Term,
        /// The schemata the context is an instance of; never empty.
        instances: Vec<Instance>,
        hole_sort: Sort,
        /// The sort of the reducts: the sort of the rules' two sides.
        reduct_sort: String,
    },
}

/// A well-sorted condition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Sorted {
    True,
    Not(Box<Sorted>),
    And(Box<Sorted>, Box<Sorted>),
    Or(Box<Sorted>, Box<Sorted>),
    Implies(Box<Sorted>, Box<Sorted>),
    Construct {
        label: String,
        arguments: Vec<Sorted>,
    },
    Pattern {
        term: Term,
        /// The pattern's variables that the receive does not bind.
        locals: Vec<TypedVariable>,
    },
    Diamond {
        label: ResolvedLabel,
        body: Box<Sorted>,
    },
    /// Two scalars compared. A variable on a side is a capture of the
    /// receive.
    Compare {
        comparator: Comparator,
        left: Term,
        right: Term,
    },
}

/// A well-sorted condition with the sort it was checked at and the variables
/// of the receive it may mention.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SortedCondition {
    pub sort: Sort,
    pub captures: Vec<TypedVariable>,
    pub condition: Sorted,
}

struct Sorter<'a> {
    image: &'a LogicImage,
    captures: &'a [TypedVariable],
}

/// Sort `condition` at `sort`, the sort that types the channel (R-SYN-2).
/// `captures` are the variables the receive binds, with their sorts.
pub fn sort_condition(
    image: &LogicImage,
    captures: &[TypedVariable],
    condition: &Condition,
    sort: &Sort,
) -> Result<SortedCondition, SortError> {
    if let Sort::Named(name) = sort {
        if !image.sorts.contains(name) {
            return refuse("R-SYN-2", format!("`{name}` is not a sort of theory {}", image.theory));
        }
    }
    let sorter = Sorter { image, captures };
    Ok(SortedCondition {
        sort: sort.clone(),
        captures: captures.to_vec(),
        condition: sorter.condition(condition, sort)?,
    })
}

impl Sorter<'_> {
    /// A side of a comparison: a scalar leaf, a literal, or a variable the
    /// receive binds. Its kind is not looked at: the image does not record
    /// kinds, and whether two kinds may be compared is the node's to refuse.
    /// A capture at a collection sort is refused here, by its sort. A
    /// capture at a sort of the theory cannot be told here from one at a
    /// scalar sort, so that refusal is the node's too.
    fn scalar(&self, side: &Term) -> Result<(), SortError> {
        match side {
            Term::Literal(_) => Ok(()),
            Term::Variable(name) => match self.captures.iter().find(|c| &c.name == name) {
                None => refuse(
                    "R-SYN-2",
                    format!("`{name}` in a comparison is not bound by the receive"),
                ),
                Some(capture) => match &capture.sort {
                    Sort::Named(_) => Ok(()),
                    sort @ (Sort::Collection { .. } | Sort::Map { .. }) => refuse(
                        "R-SYN-2",
                        format!(
                            "`{name}` in a comparison is bound at sort {sort}, which holds no scalar"
                        ),
                    ),
                },
            },
            Term::Apply(label, arguments)
                if label.starts_with("^scalar/")
                    && matches!(collection::leaf(label, arguments, None), Some(Ok(()))) =>
            {
                Ok(())
            },
            other => refuse(
                "R-SYN-2",
                format!(
                    "a side of a comparison is a scalar literal, a scalar leaf or a variable the receive binds; `{other}` is none of these"
                ),
            ),
        }
    }

    fn condition(&self, condition: &Condition, sort: &Sort) -> Result<Sorted, SortError> {
        let both = |left: &Condition, right: &Condition| {
            Ok::<_, SortError>((
                Box::new(self.condition(left, sort)?),
                Box::new(self.condition(right, sort)?),
            ))
        };
        match condition {
            Condition::True => Ok(Sorted::True),
            Condition::Not(body) => Ok(Sorted::Not(Box::new(self.condition(body, sort)?))),
            Condition::And(left, right) => both(left, right).map(|(l, r)| Sorted::And(l, r)),
            Condition::Or(left, right) => both(left, right).map(|(l, r)| Sorted::Or(l, r)),
            Condition::Implies(left, right) => {
                both(left, right).map(|(l, r)| Sorted::Implies(l, r))
            },
            Condition::Construct(label, arguments) => self.construct(label, arguments, sort),
            Condition::Pattern(term) => {
                if term.hole_count() != 0 {
                    return refuse(
                        "R-SYN-7",
                        format!("the hole `[]` occurs in the term pattern {term}; it may occur only in the context of a modality"),
                    );
                }
                let mut locals = Vec::new();
                self.term(term, sort, Some(&mut locals), "R-SYN-2")?;
                Ok(Sorted::Pattern { term: term.clone(), locals })
            },
            Condition::Diamond(label, body) => self.diamond(label, body, sort),
            Condition::Compare(comparator, left, right) => {
                self.scalar(left)?;
                self.scalar(right)?;
                Ok(Sorted::Compare {
                    comparator: *comparator,
                    left: left.clone(),
                    right: right.clone(),
                })
            },
            Condition::Graded(label, threshold, _) => {
                debug_assert_eq!(self.image.declaration.collection, Collection::Set);
                refuse(
                    "R-SYN-6",
                    format!(
                        "the threshold `{threshold}` in <|{label}; {threshold}|>: collection = Set has no thresholds (R-COL-1)"
                    ),
                )
            },
        }
    }

    fn construct(
        &self,
        label: &str,
        arguments: &[Condition],
        sort: &Sort,
    ) -> Result<Sorted, SortError> {
        if !self.image.signature.iter().any(|c| c.label == label) {
            return refuse(
                "R-SYN-2",
                format!("`{label}` is not a constructor of theory {}", self.image.theory),
            );
        }
        let Some(observed) = self.image.observed.iter().find(|c| c.label == label) else {
            return refuse(
                "R-SYN-6",
                format!(
                    "constructor `{label}` is outside the observation signature; its arguments may not be described by conditions"
                ),
            );
        };
        if sort != &Sort::Named(observed.result.clone()) {
            return refuse(
                "R-SYN-2",
                format!("`{label}(...)` has sort {} and is used at sort {sort}", observed.result),
            );
        }
        if observed.arguments.len() != arguments.len() {
            return refuse(
                "R-SYN-2",
                format!(
                    "`{label}` takes {} arguments and is given {}",
                    observed.arguments.len(),
                    arguments.len()
                ),
            );
        }
        let mut sorted = Vec::with_capacity(arguments.len());
        for (argument, argument_sort) in arguments.iter().zip(&observed.arguments) {
            sorted.push(self.condition(argument, argument_sort)?);
        }
        Ok(Sorted::Construct {
            label: label.to_string(),
            arguments: sorted,
        })
    }

    fn diamond(&self, label: &Label, body: &Condition, sort: &Sort) -> Result<Sorted, SortError> {
        match label {
            Label::Tau => {
                let Sort::Named(name) = sort else {
                    return refuse(
                        "R-SYN-2",
                        format!("`<||>` is used at sort {sort}, which has no tau schema"),
                    );
                };
                if !self.image.tau.contains(name) {
                    return refuse("R-SYN-2", format!("sort {name} has no tau schema"));
                }
                Ok(Sorted::Diamond {
                    label: ResolvedLabel::Tau { sort: name.clone() },
                    body: Box::new(self.condition(body, sort)?),
                })
            },
            Label::Context(context) => {
                let instances =
                    resolve_context(self.image, context).map_err(|error| SortError {
                        rule: match error {
                            ResolveError::NoSchema { .. } => "R-SYN-5",
                            ResolveError::Holes(_) | ResolveError::Wildcard => "R-SYN-7",
                        },
                        message: error.to_string(),
                    })?;
                let schema = |instance: &Instance| &self.image.schemata[instance.schema];
                let hole_sort = schema(&instances[0]).hole_sort.clone();
                let reduct_sort = self.image.rules[schema(&instances[0]).rule].sort.clone();
                for instance in &instances {
                    let other = schema(instance);
                    if other.hole_sort != hole_sort
                        || self.image.rules[other.rule].sort != reduct_sort
                    {
                        return refuse(
                            "R-SYN-2",
                            format!("the context {context} is an instance of schemata of different sorts"),
                        );
                    }
                    for (variable, value) in instance.parameters.iter().chain(&instance.shared) {
                        self.term(value, &variable.sort, None, "R-SYN-5")?;
                    }
                }
                if sort != &hole_sort {
                    return refuse(
                        "R-SYN-2",
                        format!(
                            "<|{context}|> has the sort of its hole, {hole_sort}, and is used at sort {sort}"
                        ),
                    );
                }
                let body = self.condition(body, &Sort::Named(reduct_sort.clone()))?;
                Ok(Sorted::Diamond {
                    label: ResolvedLabel::Context {
                        written: context.clone(),
                        instances,
                        hole_sort,
                        reduct_sort,
                    },
                    body: Box::new(body),
                })
            },
        }
    }

    /// Sort a term at `expected`. With `locals`, a variable the receive does
    /// not bind is a local of the pattern; without, it is an error: the term
    /// is a parameter of a context, which must be closed over the receive's
    /// variables (R-SYN-5).
    fn term(
        &self,
        term: &Term,
        expected: &Sort,
        mut locals: Option<&mut Vec<TypedVariable>>,
        rule: &'static str,
    ) -> Result<(), SortError> {
        match term {
            Term::Variable(name) if name == "_" => match locals {
                Some(_) => Ok(()),
                None => refuse("R-SYN-7", "the wildcard `_` may not occur in a context".into()),
            },
            Term::Variable(name) => {
                if let Some(capture) = self.captures.iter().find(|c| &c.name == name) {
                    if &capture.sort != expected {
                        return refuse(
                            rule,
                            format!(
                                "variable `{name}` has sort {} and is used at sort {expected}",
                                capture.sort
                            ),
                        );
                    }
                    return Ok(());
                }
                let Some(locals) = locals.as_deref_mut() else {
                    return refuse(
                        "R-SYN-5",
                        format!(
                            "`{name}` in a context is neither a closed term nor a variable bound by the receive"
                        ),
                    );
                };
                match locals.iter().find(|l| &l.name == name) {
                    Some(local) if &local.sort != expected => refuse(
                        rule,
                        format!(
                            "variable `{name}` is used at sort {} and at sort {expected}",
                            local.sort
                        ),
                    ),
                    Some(_) => Ok(()),
                    None => {
                        locals.push(TypedVariable {
                            name: name.clone(),
                            sort: expected.clone(),
                        });
                        Ok(())
                    },
                }
            },
            Term::Apply(label, arguments) => {
                if let Some(leaf) = collection::leaf(label, arguments, Some(expected)) {
                    return leaf.map_err(|message| SortError { rule, message });
                }
                if let Some(children) = collection::children(label, arguments, Some(expected)) {
                    let children = children.map_err(|message| SortError { rule, message })?;
                    for (child, sort) in children {
                        self.term(child, &sort, locals.as_deref_mut(), rule)?;
                    }
                    return Ok(());
                }
                let Some(constructor) = self.image.signature.iter().find(|c| &c.label == label)
                else {
                    return refuse(
                        rule,
                        format!("`{label}` is not a constructor of theory {}", self.image.theory),
                    );
                };
                if expected != &Sort::Named(constructor.result.clone()) {
                    return refuse(
                        rule,
                        format!(
                            "`({label} ...)` has sort {} and is used at sort {expected}",
                            constructor.result
                        ),
                    );
                }
                if constructor.arguments.len() != arguments.len() {
                    return refuse(
                        rule,
                        format!(
                            "`{label}` takes {} arguments and is given {}",
                            constructor.arguments.len(),
                            arguments.len()
                        ),
                    );
                }
                for (argument, sort) in arguments.iter().zip(&constructor.arguments) {
                    let Some(sort) = sort else {
                        return refuse(
                            rule,
                            format!("`{label}` binds; a term under a binder is not sorted here"),
                        );
                    };
                    self.term(argument, sort, locals.as_deref_mut(), rule)?;
                }
                Ok(())
            },
            // A literal's sort is a carrier sort, which the image does not
            // record; it is accepted at any sort.
            Term::Literal(_) => Ok(()),
            Term::Hole => refuse("R-SYN-7", "the hole `[]` occurs outside a context".into()),
            Term::Other { kind, .. } => {
                refuse(rule, format!("a `{kind}` form is not read in a condition"))
            },
        }
    }
}
