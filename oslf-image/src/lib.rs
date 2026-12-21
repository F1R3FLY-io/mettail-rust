//! The OSLF logic image of an elaborated theory.
//!
//! Specification: `publications/oslf/oslf-checker-spec.tex`, section "What is
//! generated" (R-IN-1 to R-IN-5, R-GEN-1 to R-GEN-6). The image is a pure
//! function of a theory's canonical language value and a logic declaration.
//! It holds the label schema table, the reactive positions, the constructors
//! open to structural observation, and a generation report.
//!
//! Three things this generator does not do, and says so in the report:
//!
//! * it does not interpret the theory's equations: every pattern in the image
//!   is to be matched syntactically;
//! * it does not claim adequacy of the generated logic;
//! * it accepts `collection = Set` only.
//!
//! The crate depends on `mettail-elab` for the canonical value type and its
//! byte encoding, and on nothing that carries a parser for Rholang, a macro
//! crate or the node.

mod check;
mod collection;
mod compile;
mod condition;
mod generate;
mod render;
mod resolve;
mod sorting;
mod term;
mod value;
mod written;

pub use check::{
    Cause, Checker, Comparison, CostSchedule, Engine, Matching, Order, SyntacticEngine, Verdict,
    ORDER,
};
pub use compile::{
    classify, compile, Compiled, Descriptor, Lowered, Pattern, Tier, DESCRIPTOR_SCHEMA,
};
pub use condition::{Comparator, Condition, Label};
pub use generate::generate;
pub use resolve::{resolve_context, Instance, ResolveError};
pub use sorting::{sort_condition, ResolvedLabel, SortError, Sorted, SortedCondition};
pub use term::{Literal, Term};
pub use written::{Written, WRITTEN_SCHEMA};

use mettail_elab::canonical::RhoValue;
use std::fmt;

/// Schema tag of the image's canonical value.
pub const LOGIC_IMAGE_SCHEMA: &str = "f1r3lang-logic-image/2";

/// The collection of a logic declaration (R-IN-2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Collection {
    Set,
    Bag,
    Dist,
}

impl Collection {
    pub fn spelling(self) -> &'static str {
        match self {
            Collection::Set => "Set",
            Collection::Bag => "Bag",
            Collection::Dist => "Dist",
        }
    }
}

/// The observation signature of a logic declaration (R-IN-2, R-IN-4).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Observes {
    None,
    All,
    Listed(Vec<String>),
}

/// A logic declaration. The default is R-IN-3: `collection = Set; observes =
/// none;`, the purely behavioural logic.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LogicDeclaration {
    pub collection: Collection,
    pub observes: Observes,
}

impl Default for LogicDeclaration {
    fn default() -> Self {
        LogicDeclaration {
            collection: Collection::Set,
            observes: Observes::None,
        }
    }
}

/// The sort of a constructor argument, a hole or a variable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Sort {
    /// A declared type of the theory.
    Named(String),
    /// A collection of a declared type: `bag`, `set` or `vec`.
    Collection { kind: String, of: String },
    /// A keyed collection of two declared types: `map` or `pathmap`.
    Map { kind: String, key: String, value: String },
}

impl fmt::Display for Sort {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Sort::Named(name) => f.write_str(name),
            Sort::Collection { kind, of } => write!(f, "{kind}({of})"),
            Sort::Map { kind, key, value } => write!(f, "{kind}({key}, {value})"),
        }
    }
}

/// A variable with its sort.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypedVariable {
    pub name: String,
    pub sort: Sort,
}

/// The signature of one constructor of the theory. An argument that binds, or
/// whose sort is not first-order, is `None`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstructorSignature {
    pub label: String,
    pub result: String,
    pub arguments: Vec<Option<Sort>>,
}

/// One constructor open to structural observation (R-GEN-5).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ObservedConstructor {
    pub label: String,
    pub result: String,
    pub arguments: Vec<Sort>,
}

/// A premise of a rewrite rule that is not a congruence premise.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntrinsicPremise {
    pub op: String,
    pub inputs: Vec<String>,
    pub outputs: Vec<TypedVariable>,
}

/// One proper rewrite rule: a rule that is not a congruence rule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rule {
    pub name: String,
    /// The sort of the left-hand side, and so of the right-hand side.
    pub sort: String,
    pub left: Term,
    pub right: Term,
    /// Every variable of the left-hand side, in order of first occurrence.
    pub variables: Vec<TypedVariable>,
    /// Intrinsic premises, in source order. A rule that has any cannot have
    /// its target built by substitution alone.
    pub intrinsics: Vec<IntrinsicPremise>,
    /// Why the rule has no context schemata, when it has none for a reason
    /// other than having no proper subterm.
    pub withheld: Option<String>,
}

/// One row of the label schema table (R-GEN-2): the one-hole context
/// `K` with `K[pattern] = left` for one proper subterm occurrence of a rule's
/// left-hand side.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Schema {
    /// Index into [`LogicImage::rules`].
    pub rule: usize,
    /// The occurrence: argument indices from the root of the left-hand side.
    pub position: Vec<u32>,
    pub context: Term,
    pub hole_sort: Sort,
    /// Variables free in the context and not in the pattern.
    pub parameters: Vec<TypedVariable>,
    /// Variables free in both the context and the pattern. The specification
    /// does not name these; a label instance fixes them as it fixes the
    /// parameters, and a match must agree with it.
    pub shared: Vec<TypedVariable>,
    pub pattern: Term,
}

/// The reactive positions of one constructor (R-GEN-4).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reactive {
    pub constructor: String,
    pub positions: Vec<u32>,
}

/// The limits in force (R-GEN-5), when the theory declares them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Limits {
    pub entries: Vec<(String, i128)>,
}

/// How a hypothesis of the adequacy theorem stands (R-GEN-6).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    Established,
    Assumed,
    Fails,
    NotChecked,
}

impl Status {
    pub fn spelling(self) -> &'static str {
        match self {
            Status::Established => "established",
            Status::Assumed => "assumed",
            Status::Fails => "fails",
            Status::NotChecked => "not-checked",
        }
    }
}

/// One line of the generation report.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Hypothesis {
    pub name: &'static str,
    pub status: Status,
    pub note: String,
}

/// The generation report (R-GEN-6).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    /// Always false. The equations are stored with the theory and no pattern
    /// of this image is matched modulo them.
    pub equations_interpreted: bool,
    pub equation_count: usize,
    /// Always false. Nothing in this image asserts that the generated logic
    /// characterises bisimilarity for the theory.
    pub adequacy_claimed: bool,
    pub hypotheses: Vec<Hypothesis>,
    /// Names of the congruence rules, which contribute reactive positions and
    /// no schemata.
    pub congruence_rules: Vec<String>,
    /// Conditional rules that are not of the congruence shape, with the
    /// reason. They contribute nothing to the image.
    pub unrecognised_conditional_rules: Vec<(String, String)>,
    /// Proper rules with intrinsic premises.
    pub rules_with_intrinsics: Vec<String>,
    /// Groups of proper rules with equal left-hand and right-hand sides.
    pub twin_rules: Vec<Vec<String>>,
}

/// The logic image.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LogicImage {
    pub theory: String,
    /// BLAKE3 of the canonical bytes of the theory's language value. It is
    /// the hash that keys the theory's record and that term tags carry.
    pub theory_commitment: [u8; 32],
    pub declaration: LogicDeclaration,
    pub sorts: Vec<String>,
    /// Every constructor of the theory, in declaration order. Sorting a term
    /// pattern or a context parameter needs all of them, not only the
    /// observed ones.
    pub signature: Vec<ConstructorSignature>,
    pub observed: Vec<ObservedConstructor>,
    pub rules: Vec<Rule>,
    pub schemata: Vec<Schema>,
    /// The sorts that carry a `tau` schema (R-GEN-3): every sort.
    pub tau: Vec<String>,
    /// Reactive positions, by result sort, then by constructor in
    /// declaration order.
    pub reactive: Vec<(String, Vec<Reactive>)>,
    pub limits: Option<Limits>,
    pub report: Report,
}

impl LogicImage {
    /// The image as a canonical value. The digest is not part of it.
    pub fn to_value(&self) -> RhoValue {
        value::image_to_value(self)
    }

    /// The canonical bytes of [`LogicImage::to_value`].
    pub fn canonical_bytes(&self) -> Vec<u8> {
        self.to_value().canonical_bytes()
    }

    /// BLAKE3 of [`LogicImage::canonical_bytes`].
    pub fn digest(&self) -> [u8; 32] {
        *blake3::hash(&self.canonical_bytes()).as_bytes()
    }

    /// A line-oriented rendering for people and for tests. It contains
    /// everything in the image except the theory commitment and the digest.
    pub fn render(&self) -> String {
        render::render(self)
    }
}

/// Why no image was produced.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GenerationError {
    /// `collection = Bag` or `collection = Dist`.
    UnsupportedCollection(Collection),
    /// The value is not a language value this generator reads.
    Malformed { path: String, message: String },
    /// `observes` names something that is not a constructor of the theory.
    UnknownObservedConstructor(String),
    /// `observes` names a constructor that binds (R-IN-4).
    ObservedConstructorBinds(String),
    /// A rule does not type against the constructor table.
    IllTyped { rule: String, message: String },
}

impl fmt::Display for GenerationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            GenerationError::UnsupportedCollection(collection) => write!(
                f,
                "logic declaration: collection = {} is not supported; this generator produces \
                 the image for collection = Set only",
                collection.spelling()
            ),
            GenerationError::Malformed { path, message } => {
                write!(f, "language value at {path}: {message}")
            },
            GenerationError::UnknownObservedConstructor(label) => {
                write!(f, "logic declaration: observes names `{label}`, which the theory does not declare")
            },
            GenerationError::ObservedConstructorBinds(label) => write!(
                f,
                "logic declaration: observes names `{label}`, which binds; only first-order \
                 constructors may be observed"
            ),
            GenerationError::IllTyped { rule, message } => write!(f, "rule `{rule}`: {message}"),
        }
    }
}

impl std::error::Error for GenerationError {}
