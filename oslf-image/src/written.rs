//! A written condition with the sorts it is read at, as canonical bytes.
//!
//! This is what a node stores beside a guarded receive: the condition as it
//! was written, the sort that types the channel and the sorts of the
//! variables the receive binds. Sorting it against the image
//! ([`Written::sorted`]) gives what the checker takes. The bytes are a
//! function of the written condition alone; they do not depend on the image.

use crate::sorting::{sort_condition, SortError, SortedCondition};
use crate::term::HOLE;
use crate::value::{list, map, s, sort as sort_value, variables};
use crate::{Comparator, Condition, Label, LogicImage, Sort, Term, TypedVariable};
use mettail_elab::canonical::RhoValue;

/// The schema word of a written condition's value.
pub const WRITTEN_SCHEMA: &str = "mettail-oslf-written/1";

/// A condition as written, with its sorting context.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Written {
    /// The sort that types the channel.
    pub sort: Sort,
    /// The variables the receive binds, with their sorts.
    pub captures: Vec<TypedVariable>,
    pub condition: Condition,
}

fn label_value(label: &Label) -> RhoValue {
    match label {
        Label::Tau => list([s("tau")]),
        Label::Context(context) => list([s("context"), context.encode()]),
    }
}

fn condition_value(condition: &Condition) -> RhoValue {
    let two = |tag: &str, left: &Condition, right: &Condition| {
        list([s(tag), condition_value(left), condition_value(right)])
    };
    match condition {
        Condition::True => list([s("true")]),
        Condition::Not(body) => list([s("not"), condition_value(body)]),
        Condition::And(left, right) => two("and", left, right),
        Condition::Or(left, right) => two("or", left, right),
        Condition::Implies(left, right) => two("implies", left, right),
        Condition::Construct(label, arguments) => {
            list([s("construct"), s(label), list(arguments.iter().map(condition_value))])
        },
        Condition::Pattern(term) => list([s("pattern"), term.encode()]),
        Condition::Diamond(label, body) => {
            list([s("diamond"), label_value(label), condition_value(body)])
        },
        Condition::Graded(label, threshold, body) => {
            list([s("graded"), label_value(label), s(threshold), condition_value(body)])
        },
        Condition::Compare(comparator, left, right) => {
            list([s("compare"), s(comparator.name()), left.encode(), right.encode()])
        },
    }
}

/// `Term::decode` reads a hole as a constructor named `[]`; put the hole back.
fn with_holes(term: Term) -> Term {
    match term {
        Term::Apply(label, arguments) if label == HOLE && arguments.is_empty() => Term::Hole,
        Term::Apply(label, arguments) => {
            Term::Apply(label, arguments.into_iter().map(with_holes).collect())
        },
        other => other,
    }
}

fn term_of(value: &RhoValue) -> Result<Term, String> {
    Term::decode(value, "term")
        .map(with_holes)
        .map_err(|error| error.to_string())
}

fn label_of(value: &RhoValue) -> Result<Label, String> {
    let RhoValue::List(items) = value else {
        return Err("a label must be a list".into());
    };
    match items.as_slice() {
        [RhoValue::String(tag)] if tag == "tau" => Ok(Label::Tau),
        [RhoValue::String(tag), context] if tag == "context" => {
            Ok(Label::Context(term_of(context)?))
        },
        _ => Err("a label this reader does not know".into()),
    }
}

fn condition_of(value: &RhoValue) -> Result<Condition, String> {
    let RhoValue::List(items) = value else {
        return Err("a condition must be a list".into());
    };
    let Some(RhoValue::String(tag)) = items.first() else {
        return Err("a condition must begin with a word".into());
    };
    let boxed = |value: &RhoValue| condition_of(value).map(Box::new);
    match (tag.as_str(), &items[1..]) {
        ("true", []) => Ok(Condition::True),
        ("not", [body]) => Ok(Condition::Not(boxed(body)?)),
        ("and", [left, right]) => Ok(Condition::And(boxed(left)?, boxed(right)?)),
        ("or", [left, right]) => Ok(Condition::Or(boxed(left)?, boxed(right)?)),
        ("implies", [left, right]) => Ok(Condition::Implies(boxed(left)?, boxed(right)?)),
        ("construct", [RhoValue::String(label), RhoValue::List(arguments)]) => {
            Ok(Condition::Construct(
                label.clone(),
                arguments
                    .iter()
                    .map(condition_of)
                    .collect::<Result<_, _>>()?,
            ))
        },
        ("pattern", [term]) => Ok(Condition::Pattern(term_of(term)?)),
        ("compare", [RhoValue::String(name), left, right]) => {
            let comparator = Comparator::of_name(name)
                .ok_or_else(|| format!("`{name}` is not a comparator this reader knows"))?;
            Ok(Condition::Compare(comparator, term_of(left)?, term_of(right)?))
        },
        ("diamond", [label, body]) => Ok(Condition::Diamond(label_of(label)?, boxed(body)?)),
        ("graded", [label, RhoValue::String(threshold), body]) => {
            Ok(Condition::Graded(label_of(label)?, threshold.clone(), boxed(body)?))
        },
        _ => Err(format!("`{tag}` is not a condition this reader knows")),
    }
}

fn sort_of(value: &RhoValue) -> Result<Sort, String> {
    match value {
        RhoValue::String(name) => Ok(Sort::Named(name.clone())),
        RhoValue::List(items) => match items.as_slice() {
            [RhoValue::String(kind), RhoValue::String(of)] => {
                Ok(Sort::Collection { kind: kind.clone(), of: of.clone() })
            },
            [RhoValue::String(kind), RhoValue::String(key), RhoValue::String(value)] => {
                Ok(Sort::Map {
                    kind: kind.clone(),
                    key: key.clone(),
                    value: value.clone(),
                })
            },
            _ => Err("a collection sort must be a kind and one or two types".into()),
        },
        _ => Err("a sort must be a word or a list".into()),
    }
}

impl Written {
    pub fn to_value(&self) -> RhoValue {
        map([
            ("schema", s(WRITTEN_SCHEMA)),
            ("sort", sort_value(&self.sort)),
            ("captures", variables(&self.captures)),
            ("condition", condition_value(&self.condition)),
        ])
    }

    pub fn canonical_bytes(&self) -> Vec<u8> {
        self.to_value().canonical_bytes()
    }

    /// Read canonical bytes. Bytes that are not exactly the canonical bytes
    /// of a written condition are refused, so a written condition has one
    /// byte form.
    pub fn from_canonical_bytes(bytes: &[u8]) -> Result<Written, String> {
        let value = RhoValue::from_canonical_bytes(bytes).map_err(|error| error.to_string())?;
        let RhoValue::Map(entries) = &value else {
            return Err("a written condition must be a map".into());
        };
        let entry = |key: &str| entries.get(key).ok_or_else(|| format!("no `{key}` entry"));
        if entry("schema")? != &s(WRITTEN_SCHEMA) {
            return Err(format!("the schema is not {WRITTEN_SCHEMA}"));
        }
        let RhoValue::List(captures) = entry("captures")? else {
            return Err("`captures` must be a list".into());
        };
        let captures = captures
            .iter()
            .map(|capture| match capture {
                RhoValue::List(pair) => match pair.as_slice() {
                    [RhoValue::String(name), sort] => {
                        Ok(TypedVariable { name: name.clone(), sort: sort_of(sort)? })
                    },
                    _ => Err("a capture must be a name and a sort".to_string()),
                },
                _ => Err("a capture must be a list".to_string()),
            })
            .collect::<Result<Vec<_>, _>>()?;
        let written = Written {
            sort: sort_of(entry("sort")?)?,
            captures,
            condition: condition_of(entry("condition")?)?,
        };
        if written.canonical_bytes() != bytes {
            return Err("the bytes are not the canonical bytes of what they say".into());
        }
        Ok(written)
    }

    /// Sort against `image` (R-SYN-2).
    pub fn sorted(&self, image: &LogicImage) -> Result<SortedCondition, SortError> {
        sort_condition(image, &self.captures, &self.condition, &self.sort)
    }
}
