//! The abstract syntax of conditions (R-SYN-1).

use crate::Term;
use std::fmt;

/// The label of a modality.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Label {
    /// `tau`: a step of the term itself.
    Tau,
    /// A written context `K`: a term with exactly one hole (R-SYN-7).
    Context(Term),
}

/// How two scalars are compared. What each means for a kind of scalar is
/// rholang's, and is the engine's to decide: this crate orders nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Comparator {
    Equal,
    NotEqual,
    Less,
    LessOrEqual,
    Greater,
    GreaterOrEqual,
}

impl Comparator {
    pub const ALL: [Comparator; 6] = [
        Comparator::Equal,
        Comparator::NotEqual,
        Comparator::Less,
        Comparator::LessOrEqual,
        Comparator::Greater,
        Comparator::GreaterOrEqual,
    ];

    /// The name in the written and the compiled form of a condition.
    pub fn name(self) -> &'static str {
        match self {
            Comparator::Equal => "eq",
            Comparator::NotEqual => "neq",
            Comparator::Less => "lt",
            Comparator::LessOrEqual => "lte",
            Comparator::Greater => "gt",
            Comparator::GreaterOrEqual => "gte",
        }
    }

    pub fn of_name(name: &str) -> Option<Comparator> {
        Comparator::ALL
            .into_iter()
            .find(|comparator| comparator.name() == name)
    }

    /// The operator as rholang writes it.
    pub fn symbol(self) -> &'static str {
        match self {
            Comparator::Equal => "==",
            Comparator::NotEqual => "=\\=",
            Comparator::Less => "<",
            Comparator::LessOrEqual => "<=",
            Comparator::Greater => ">",
            Comparator::GreaterOrEqual => ">=",
        }
    }
}

/// A condition over a theory.
///
/// `Graded` is part of the abstract syntax and is refused at sorting for
/// `collection = Set`, which has no thresholds (R-SYN-6, R-COL-1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Condition {
    True,
    Not(Box<Condition>),
    And(Box<Condition>, Box<Condition>),
    Or(Box<Condition>, Box<Condition>),
    Implies(Box<Condition>, Box<Condition>),
    /// `C(phi_1, ..., phi_n)`: a constructor of the observation signature
    /// applied to conditions.
    Construct(String, Vec<Condition>),
    /// A term pattern: a term of the theory whose variables are captures of
    /// the receive, where the receive binds them, and local otherwise.
    Pattern(Term),
    /// `<|K|> phi`, and `<||> phi` for `tau`.
    Diamond(Label, Box<Condition>),
    /// `<|K; r|> phi`.
    Graded(Label, String, Box<Condition>),
    /// `left C right`: two scalars compared. Each side is a scalar leaf, a
    /// literal or a variable the receive binds. It says nothing of the term
    /// under test.
    Compare(Comparator, Term, Term),
}

impl Condition {
    pub fn not(self) -> Condition {
        Condition::Not(Box::new(self))
    }
    pub fn and(self, other: Condition) -> Condition {
        Condition::And(Box::new(self), Box::new(other))
    }
    pub fn or(self, other: Condition) -> Condition {
        Condition::Or(Box::new(self), Box::new(other))
    }
    pub fn implies(self, other: Condition) -> Condition {
        Condition::Implies(Box::new(self), Box::new(other))
    }
    pub fn construct(label: &str, arguments: Vec<Condition>) -> Condition {
        Condition::Construct(label.to_string(), arguments)
    }
    /// A term pattern, read by [`Term::parse`].
    pub fn pattern(text: &str) -> Result<Condition, String> {
        Term::parse(text).map(Condition::Pattern)
    }
    /// `<|K|> body`, with `K` read by [`Term::parse`].
    pub fn diamond(context: &str, body: Condition) -> Result<Condition, String> {
        Ok(Condition::Diamond(Label::Context(Term::parse(context)?), Box::new(body)))
    }
    /// `left C right`, with each side read by [`Term::parse`].
    pub fn compare(comparator: Comparator, left: &str, right: &str) -> Result<Condition, String> {
        Ok(Condition::Compare(comparator, Term::parse(left)?, Term::parse(right)?))
    }
    /// `<||> body`.
    pub fn tau(body: Condition) -> Condition {
        Condition::Diamond(Label::Tau, Box::new(body))
    }
}

impl fmt::Display for Label {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Label::Tau => Ok(()),
            Label::Context(context) => write!(f, "{context}"),
        }
    }
}

impl fmt::Display for Condition {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Condition::True => f.write_str("true"),
            Condition::Not(body) => write!(f, "not {body}"),
            Condition::And(left, right) => write!(f, "({left} and {right})"),
            Condition::Or(left, right) => write!(f, "({left} or {right})"),
            Condition::Implies(left, right) => write!(f, "({left} implies {right})"),
            Condition::Construct(label, arguments) => {
                write!(f, "{label}(")?;
                for (index, argument) in arguments.iter().enumerate() {
                    if index > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{argument}")?;
                }
                f.write_str(")")
            },
            Condition::Pattern(term) => write!(f, "`{term}`"),
            Condition::Diamond(label, body) => write!(f, "<|{label}|> {body}"),
            Condition::Graded(label, threshold, body) => {
                write!(f, "<|{label}; {threshold}|> {body}")
            },
            Condition::Compare(comparator, left, right) => {
                write!(f, "({left} {} {right})", comparator.symbol())
            },
        }
    }
}
