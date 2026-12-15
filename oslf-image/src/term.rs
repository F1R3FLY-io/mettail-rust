//! Rule terms as the canonical language value writes them.

use crate::GenerationError;
use mettail_elab::canonical::RhoValue;
use std::fmt;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Literal {
    Boolean(bool),
    String(String),
    Integer(i128),
}

/// A term of a rule, or a one-hole context over one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    Variable(String),
    Apply(String, Vec<Term>),
    Literal(Literal),
    /// The hole of a context. Never present in a rule.
    Hole,
    /// A form this generator carries and does not look inside: a collection
    /// literal, an abstraction or a substitution. `kind` is the value's own
    /// head word.
    Other {
        kind: String,
        value: RhoValue,
    },
}

/// The head words the canonical value reserves for forms that are not
/// constructor applications.
const RESERVED: [&str; 5] = ["lit", "coll", "coll_typed", "^", "eval"];

/// The head word of a hole in the image's value. It is not an identifier, so
/// no constructor can carry it.
pub(crate) const HOLE: &str = "[]";

impl Term {
    pub(crate) fn decode(value: &RhoValue, path: &str) -> Result<Term, GenerationError> {
        match value {
            RhoValue::String(name) => Ok(Term::Variable(name.clone())),
            RhoValue::List(items) => {
                let Some(RhoValue::String(head)) = items.first() else {
                    return Err(malformed(path, "a term list must begin with a word"));
                };
                if head == "lit" {
                    return match items.as_slice() {
                        [_, RhoValue::String(carrier), RhoValue::Boolean(b)]
                            if carrier == "bool" =>
                        {
                            Ok(Term::Literal(Literal::Boolean(*b)))
                        },
                        [_, RhoValue::String(carrier), RhoValue::String(s)] if carrier == "str" => {
                            Ok(Term::Literal(Literal::String(s.clone())))
                        },
                        [_, RhoValue::String(carrier), RhoValue::Integer(i)]
                            if carrier == "i128" =>
                        {
                            Ok(Term::Literal(Literal::Integer(*i)))
                        },
                        _ => Err(malformed(path, "a literal this generator does not read")),
                    };
                }
                if RESERVED.contains(&head.as_str()) {
                    return Ok(Term::Other { kind: head.clone(), value: value.clone() });
                }
                let mut arguments = Vec::with_capacity(items.len() - 1);
                for (index, item) in items[1..].iter().enumerate() {
                    arguments.push(Term::decode(item, &format!("{path}[{}]", index + 1))?);
                }
                Ok(Term::Apply(head.clone(), arguments))
            },
            _ => Err(malformed(path, "a term must be a word or a list")),
        }
    }

    pub(crate) fn encode(&self) -> RhoValue {
        match self {
            Term::Variable(name) => RhoValue::String(name.clone()),
            Term::Apply(label, arguments) => {
                let mut items = Vec::with_capacity(arguments.len() + 1);
                items.push(RhoValue::String(label.clone()));
                items.extend(arguments.iter().map(Term::encode));
                RhoValue::List(items)
            },
            Term::Literal(literal) => {
                let (carrier, value) = match literal {
                    Literal::Boolean(b) => ("bool", RhoValue::Boolean(*b)),
                    Literal::String(s) => ("str", RhoValue::String(s.clone())),
                    Literal::Integer(i) => ("i128", RhoValue::Integer(*i)),
                };
                RhoValue::List(vec![
                    RhoValue::String("lit".into()),
                    RhoValue::String(carrier.into()),
                    value,
                ])
            },
            Term::Hole => RhoValue::List(vec![RhoValue::String(HOLE.into())]),
            Term::Other { value, .. } => value.clone(),
        }
    }

    /// The subterm at `position`, if there is one.
    pub fn at(&self, position: &[u32]) -> Option<&Term> {
        let mut term = self;
        for &index in position {
            match term {
                Term::Apply(_, arguments) => term = arguments.get(index as usize)?,
                _ => return None,
            }
        }
        Some(term)
    }

    /// This term with the subterm at `position` replaced by the hole.
    pub(crate) fn with_hole_at(&self, position: &[u32]) -> Term {
        match (position.split_first(), self) {
            (None, _) => Term::Hole,
            (Some((&index, rest)), Term::Apply(label, arguments)) => Term::Apply(
                label.clone(),
                arguments
                    .iter()
                    .enumerate()
                    .map(|(at, argument)| {
                        if at == index as usize {
                            argument.with_hole_at(rest)
                        } else {
                            argument.clone()
                        }
                    })
                    .collect(),
            ),
            (Some(_), other) => other.clone(),
        }
    }

    /// The positions of every proper subterm, in pre-order.
    pub(crate) fn proper_positions(&self) -> Vec<Vec<u32>> {
        fn walk(term: &Term, here: &mut Vec<u32>, out: &mut Vec<Vec<u32>>) {
            if let Term::Apply(_, arguments) = term {
                for (index, argument) in arguments.iter().enumerate() {
                    here.push(index as u32);
                    out.push(here.clone());
                    walk(argument, here, out);
                    here.pop();
                }
            }
        }
        let mut out = Vec::new();
        walk(self, &mut Vec::new(), &mut out);
        out
    }

    /// The variables of this term in order of first occurrence. Variables
    /// inside an [`Term::Other`] form are not seen.
    pub(crate) fn variables(&self) -> Vec<&str> {
        fn walk<'a>(term: &'a Term, out: &mut Vec<&'a str>) {
            match term {
                Term::Variable(name) => {
                    if !out.contains(&name.as_str()) {
                        out.push(name);
                    }
                },
                Term::Apply(_, arguments) => arguments.iter().for_each(|a| walk(a, out)),
                Term::Literal(_) | Term::Hole | Term::Other { .. } => {},
            }
        }
        let mut out = Vec::new();
        walk(self, &mut out);
        out
    }

    /// The head word of the first form in this term that the generator does
    /// not look inside.
    pub(crate) fn first_other(&self) -> Option<&str> {
        match self {
            Term::Other { kind, .. } => Some(kind),
            Term::Apply(_, arguments) => arguments.iter().find_map(Term::first_other),
            _ => None,
        }
    }
}

impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Term::Variable(name) => f.write_str(name),
            Term::Apply(label, arguments) => {
                write!(f, "({label}")?;
                for argument in arguments {
                    write!(f, " {argument}")?;
                }
                f.write_str(")")
            },
            Term::Literal(Literal::Boolean(b)) => write!(f, "{b}"),
            Term::Literal(Literal::String(s)) => write!(f, "{s:?}"),
            Term::Literal(Literal::Integer(i)) => write!(f, "{i}"),
            Term::Hole => f.write_str("[]"),
            Term::Other { kind, .. } => write!(f, "<{kind}>"),
        }
    }
}

pub(crate) fn malformed(path: &str, message: &str) -> GenerationError {
    GenerationError::Malformed {
        path: path.to_string(),
        message: message.to_string(),
    }
}
