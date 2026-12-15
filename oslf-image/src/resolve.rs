//! Resolving a written context against the label schema table (R-SYN-5).

use crate::render::position;
use crate::{LogicImage, Term, TypedVariable};
use std::fmt;

/// One way a written context is an instance of a schema.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Instance {
    /// Index into [`LogicImage::schemata`].
    pub schema: usize,
    /// What the written context gives each parameter of the schema, in the
    /// schema's order.
    pub parameters: Vec<(TypedVariable, Term)>,
    /// What it gives each shared variable, in the schema's order.
    pub shared: Vec<(TypedVariable, Term)>,
}

/// Why a written context names no label.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ResolveError {
    /// The context does not have exactly one hole (R-SYN-7).
    Holes(usize),
    /// The context contains the wildcard `_` (R-SYN-7).
    Wildcard,
    /// The context is an instance of no schema (R-SYN-5). `nearest` names the
    /// schemata that differ from it in the fewest places, by index.
    NoSchema {
        context: Term,
        nearest: Vec<usize>,
        rendered: Vec<String>,
    },
}

impl fmt::Display for ResolveError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ResolveError::Holes(count) => {
                write!(f, "a context must contain the hole `[]` exactly once; this one has {count}")
            },
            ResolveError::Wildcard => {
                f.write_str("the wildcard `_` may not occur in a context; `[]` is the hole")
            },
            ResolveError::NoSchema { context, rendered, .. } => {
                write!(f, "the context {context} is an instance of no label schema")?;
                if rendered.is_empty() {
                    f.write_str("; the theory has no label schema")
                } else {
                    write!(f, "; nearest: {}", rendered.join("; "))
                }
            },
        }
    }
}

/// Match a schema's context against a written one. Schema variables bind
/// subterms of the written context; the hole meets only the hole.
fn instance_of(schema: &Term, written: &Term, bindings: &mut Vec<(String, Term)>) -> bool {
    match (schema, written) {
        (Term::Hole, Term::Hole) => true,
        (Term::Hole, _) | (_, Term::Hole) => false,
        (Term::Variable(name), value) => {
            if value.hole_count() != 0 {
                return false;
            }
            match bindings.iter().find(|(known, _)| known == name) {
                Some((_, bound)) => bound == value,
                None => {
                    bindings.push((name.clone(), value.clone()));
                    true
                },
            }
        },
        (Term::Apply(label, arguments), Term::Apply(other, others)) => {
            label == other
                && arguments.len() == others.len()
                && arguments
                    .iter()
                    .zip(others)
                    .all(|(a, b)| instance_of(a, b, bindings))
        },
        (Term::Literal(a), Term::Literal(b)) => a == b,
        (Term::Other { value: a, .. }, Term::Other { value: b, .. }) => a == b,
        _ => false,
    }
}

/// In how many places a written context departs from a schema's.
fn distance(schema: &Term, written: &Term) -> usize {
    match (schema, written) {
        (Term::Hole, Term::Hole) => 0,
        (Term::Variable(_), value) => usize::from(value.hole_count() != 0),
        (Term::Apply(label, arguments), Term::Apply(other, others))
            if label == other && arguments.len() == others.len() =>
        {
            arguments
                .iter()
                .zip(others)
                .map(|(a, b)| distance(a, b))
                .sum()
        },
        (a, b) if a == b => 0,
        _ => 1,
    }
}

/// The schemata a written context `K` is an instance of, in table order
/// (R-SYN-5). Several instances denote the union of their derivations.
///
/// This checks the shape of `K` only. That each parameter is a closed term or
/// a variable the receive binds, and has the parameter's sort, is checked by
/// sorting, which knows the receive's variables.
pub fn resolve_context(image: &LogicImage, context: &Term) -> Result<Vec<Instance>, ResolveError> {
    if context.hole_count() != 1 {
        return Err(ResolveError::Holes(context.hole_count()));
    }
    if context.variables().contains(&"_") {
        return Err(ResolveError::Wildcard);
    }
    let mut instances = Vec::new();
    for (index, schema) in image.schemata.iter().enumerate() {
        let mut bindings = Vec::new();
        if !instance_of(&schema.context, context, &mut bindings) {
            continue;
        }
        let value = |variable: &TypedVariable| {
            let term = bindings
                .iter()
                .find(|(name, _)| name == &variable.name)
                .map(|(_, term)| term.clone())
                .expect("every variable of a schema's context is bound by a match");
            (variable.clone(), term)
        };
        instances.push(Instance {
            schema: index,
            parameters: schema.parameters.iter().map(value).collect(),
            shared: schema.shared.iter().map(value).collect(),
        });
    }
    if !instances.is_empty() {
        return Ok(instances);
    }
    let scored: Vec<(usize, usize)> = image
        .schemata
        .iter()
        .enumerate()
        .map(|(index, schema)| (distance(&schema.context, context), index))
        .collect();
    let nearest: Vec<usize> = match scored.iter().map(|(score, _)| *score).min() {
        None => Vec::new(),
        Some(least) => scored
            .iter()
            .filter(|(score, _)| *score == least)
            .map(|(_, index)| *index)
            .take(3)
            .collect(),
    };
    let rendered = nearest
        .iter()
        .map(|&index| {
            let schema = &image.schemata[index];
            format!(
                "{} @{} {}",
                image.rules[schema.rule].name,
                position(&schema.position),
                schema.context
            )
        })
        .collect();
    Err(ResolveError::NoSchema {
        context: context.clone(),
        nearest,
        rendered,
    })
}
