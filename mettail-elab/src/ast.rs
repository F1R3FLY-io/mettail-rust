//! Surface AST for the frozen MeTTaIL module surface.
//!
//! Structure follows plan §3. The gaps enumerated in §3.4 appear here as:
//!   G1 `Builder::Types`
//!   G2 `Sort::Coll`
//!   G3 `Ast::Remainder`
//!   G4 `Ast::Abs` + `Ast::Subst` (two arguments)
//!   G5 handled in the parser: a body opening with a builder takes `Empty`
//!   G6 `Item::ArgRef` / `Item::Projection`

use crate::canonical::RhoValue;
use crate::lex::Span;

mod rewrite_context;
mod value_type;
pub use rewrite_context::RewriteContextBinding;
pub use value_type::ValueType;

pub type Ident = String;
pub type Label = String;
pub type Cat = String;

#[derive(Clone, Debug)]
pub struct ModuleFile {
    pub imports: Vec<Import>,
    pub name: Ident,
    /// Declarations and `theory <expr>` entries in their exact source order.
    /// This order is semantically relevant: a local theory is visible only to
    /// later items, and exported languages retain entry order.
    pub items: Vec<ModuleItem>,
    pub span: Span,
}

impl ModuleFile {
    pub fn declarations(&self) -> impl DoubleEndedIterator<Item = &TheoryDecl> {
        self.items.iter().filter_map(|item| match item {
            ModuleItem::TheoryDecl(declaration) => Some(declaration),
            ModuleItem::TheoryEntry(_) | ModuleItem::Program(_) => None,
        })
    }

    pub fn entries(&self) -> impl DoubleEndedIterator<Item = &TheoryExpr> {
        self.items.iter().filter_map(|item| match item {
            ModuleItem::TheoryDecl(_) => None,
            ModuleItem::TheoryEntry(expression) => Some(expression),
            ModuleItem::Program(_) => None,
        })
    }
}

#[derive(Clone, Debug)]
pub enum ModuleItem {
    TheoryDecl(TheoryDecl),
    TheoryEntry(TheoryExpr),
    /// Ordinal reference to an ordinary Rholang process extracted from the
    /// structural wire envelope. The neutral elaborator preserves its place in
    /// source order but never executes it and never includes it in language
    /// identity.
    Program(StagedProgramRef),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StagedProgramRef {
    pub slot: usize,
    pub source_ordinal: usize,
}

#[derive(Clone, Debug)]
pub enum Import {
    /// `import "<url>" as u`
    ModuleAs { url: String, alias: Ident, span: Span },
    /// `import Monoid from "<url>"`
    FromModule { name: Ident, url: String, span: Span },
}

impl Import {
    pub fn url(&self) -> &str {
        match self {
            Import::ModuleAs { url, .. } | Import::FromModule { url, .. } => url,
        }
    }
    pub fn span(&self) -> Span {
        match self {
            Import::ModuleAs { span, .. } | Import::FromModule { span, .. } => *span,
        }
    }
}

#[derive(Clone, Debug)]
pub struct TheoryDecl {
    pub name: Ident,
    pub params: Vec<Param>,
    pub body: TheoryExpr,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Param {
    pub name: Ident,
    pub ty: DottedPath,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct DottedPath(pub Vec<Ident>);

impl DottedPath {
    pub fn last(&self) -> &str {
        self.0.last().map(|s| s.as_str()).unwrap_or("")
    }
    pub fn is_simple(&self) -> bool {
        self.0.len() == 1
    }
    pub fn render(&self) -> String {
        self.0.join(".")
    }
}

/// A theory expression. Atoms, postfix builders, and the three combinators
/// (plan §3.2, D3).
#[derive(Clone, Debug)]
pub enum TheoryExpr {
    Empty(Span),
    Free(DottedPath, Span),
    /// A bare reference, or an application `Ctor(args)`.
    Apply {
        head: DottedPath,
        args: Vec<TheoryExpr>,
        span: Span,
    },
    Let {
        name: Ident,
        bound: Box<TheoryExpr>,
        body: Box<TheoryExpr>,
        span: Span,
    },
    /// `base Builder { .. } Builder { .. }` - the ordered chain (plan §3.2).
    Build {
        base: Box<TheoryExpr>,
        builder: Builder,
        span: Span,
    },
    Meet(Box<TheoryExpr>, Box<TheoryExpr>, Span),
    Join(Box<TheoryExpr>, Box<TheoryExpr>, Span),
    Diff(Box<TheoryExpr>, Box<TheoryExpr>, Span),
}

impl TheoryExpr {
    pub fn span(&self) -> Span {
        match self {
            TheoryExpr::Empty(s)
            | TheoryExpr::Free(_, s)
            | TheoryExpr::Apply { span: s, .. }
            | TheoryExpr::Let { span: s, .. }
            | TheoryExpr::Build { span: s, .. }
            | TheoryExpr::Meet(_, _, s)
            | TheoryExpr::Join(_, _, s)
            | TheoryExpr::Diff(_, _, s) => *s,
        }
    }

    /// The stable exported-language name carried by a top-level `theory`
    /// entry expression.
    ///
    /// Greg and Mike's surface deliberately has no second `as Name` syntax.
    /// Consequently an entry is named only when its outer expression denotes
    /// a declared theory (`theory T(...)` or `theory free(T)`). Postfix
    /// builders preserve that name. Compound algebra and `let` expressions do
    /// not invent names; an author exports one by wrapping the compound in a
    /// declaration, `Theory N() { e }`, and writing `theory N()`.
    pub fn export_name(&self) -> Option<&str> {
        let mut expression = self;
        loop {
            match expression {
                TheoryExpr::Apply { head, .. } | TheoryExpr::Free(head, _) => {
                    return Some(head.last())
                },
                TheoryExpr::Build { base, .. } => expression = base,
                TheoryExpr::Empty(_)
                | TheoryExpr::Let { .. }
                | TheoryExpr::Meet(..)
                | TheoryExpr::Join(..)
                | TheoryExpr::Diff(..) => return None,
            }
        }
    }
}

#[derive(Clone, Debug)]
pub enum Builder {
    /// G1. Category declaration, distinct from export visibility.
    Types(Vec<CatDecl>),
    Exports(Vec<Export>),
    Replacements(Vec<Replacement>),
    Terms(Vec<TermDecl>),
    Equations(Vec<Equation>),
    Rewrites(Vec<RewriteEntry>),
    /// One named rewrite graph, `Rewrites name(endpoint) { ... }`. The header
    /// declares the graph even when the block has no rule, and every entry
    /// becomes a member of the graph in source order.
    NamedRewrites {
        name: Ident,
        endpoint: Ident,
        entries: Vec<RewriteEntry>,
    },
    Options(Vec<OptionSection>),
    /// A canonical `language/2` partial value. It is decoded through the same
    /// closed schema as a directly published value, then applied in field
    /// order by the elaborator.
    Data(RhoValue),
}

impl Builder {
    pub fn name(&self) -> &'static str {
        match self {
            Builder::Types(_) => "Types",
            Builder::Exports(_) => "Exports",
            Builder::Replacements(_) => "Replacements",
            Builder::Terms(_) => "Terms",
            Builder::Equations(_) => "Equations",
            Builder::Rewrites(_) | Builder::NamedRewrites { .. } => "Rewrites",
            Builder::Options(_) => "Options",
            Builder::Data(_) => "Data",
        }
    }
}

/// Closed authored configuration sections. These are not semantic axioms;
/// they project onto the existing canonical configuration fields.
#[derive(Clone, Debug)]
pub enum OptionSection {
    SemanticsLimits(Vec<LimitAssignment>),
}

#[derive(Clone, Debug)]
pub struct LimitAssignment {
    pub name: String,
    pub value: u32,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct CatDecl {
    pub cat: Cat,
    pub admits_variables: bool,
    pub carrier: Option<String>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Export {
    pub cat: Cat,
    /// `Elem => Proc` renames on export; `None` exports under its own name.
    pub as_name: Option<Cat>,
    pub span: Span,
}

/// `Zero => PZero . |- "0" : Proc;`
///
/// No integer permutation profile: arguments are named, so permutation is
/// expressed by naming (plan §3.2).
#[derive(Clone, Debug)]
pub struct Replacement {
    pub target: Label,
    pub rule: TermRule,
    pub span: Span,
}

/// `PInput . n:Name, ^x.p:[Name -> Proc] |- n "?" x "." "{" p "}" : Proc;`
#[derive(Clone, Debug)]
pub struct TermRule {
    pub label: Label,
    pub context: Vec<Binding>,
    pub syntax: Vec<Item>,
    pub result: Cat,
    pub associativity: Option<TermAssociativity>,
    pub prefix_binding_power: Option<u16>,
    /// Marked `grouping`: the production leaves no node.
    pub grouping: bool,
    pub span: Span,
}

/// Source-order entries of a `Terms` builder. A token declaration contributes
/// to the same canonical lexer fields as the data-faithful language value;
/// ordinary judgment rules remain the grammar-production entries.
#[derive(Clone, Debug)]
pub enum TermDecl {
    Rule(TermRule),
    Token(TokenDecl),
}

#[derive(Clone, Debug)]
pub struct TokenDecl {
    pub name: String,
    pub pattern: String,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TermAssociativity {
    Left,
    Right,
    NonAssociative,
}

impl TermAssociativity {
    pub fn spelling(self) -> &'static str {
        match self {
            Self::Left => "left",
            Self::Right => "right",
            Self::NonAssociative => "nonassoc",
        }
    }

    pub fn parse(spelling: &str) -> Option<Self> {
        match spelling {
            "left" => Some(Self::Left),
            "right" => Some(Self::Right),
            "nonassoc" => Some(Self::NonAssociative),
            _ => None,
        }
    }
}

#[derive(Clone, Debug)]
pub enum Binding {
    /// `n:Name`, `d:R` or `ps:HashBag(Proc)`. The base name is a category
    /// or a rewrite graph of the theory.
    Plain { name: Ident, sort: Sort, span: Span },
    /// G4. `^x.p:[Name -> Proc]` - `x` binds in `p`.
    Binder {
        binder: Ident,
        body: Ident,
        from: Cat,
        to: Cat,
        span: Span,
    },
    /// A field of a complete value type that no legacy sort spells, for
    /// example `xform:[R -> R]` or `ps:List(List(Proc))`.
    Typed { name: Ident, ty: ValueType, span: Span },
    /// A binder field whose scope type is not an arrow between two base
    /// names, for example `^x.p:[Name -> List(Proc)]`.
    TypedBinder {
        binder: Ident,
        body: Ident,
        ty: ValueType,
        span: Span,
    },
}

impl Binding {
    /// The names this binding introduces into the concrete syntax.
    pub fn names(&self) -> Vec<&str> {
        match self {
            Binding::Plain { name, .. } | Binding::Typed { name, .. } => vec![name.as_str()],
            Binding::Binder { binder, body, .. } | Binding::TypedBinder { binder, body, .. } => {
                vec![binder.as_str(), body.as_str()]
            },
        }
    }
    pub fn span(&self) -> Span {
        match self {
            Binding::Plain { span, .. }
            | Binding::Binder { span, .. }
            | Binding::Typed { span, .. }
            | Binding::TypedBinder { span, .. } => *span,
        }
    }
}

/// G2. Collection sorts. `Product` is deliberately absent pending plan 9.3.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Sort {
    Cat(Cat),
    Coll { kind: CollKind, of: Cat },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CollKind {
    HashBag,
    Set,
    List,
}

impl CollKind {
    pub fn parse(s: &str) -> Option<CollKind> {
        match s {
            "HashBag" => Some(CollKind::HashBag),
            "Set" => Some(CollKind::Set),
            "List" => Some(CollKind::List),
            _ => None,
        }
    }
    pub fn name(&self) -> &'static str {
        match self {
            CollKind::HashBag => "HashBag",
            CollKind::Set => "Set",
            CollKind::List => "List",
        }
    }
}

impl Sort {
    pub fn base_cat(&self) -> &str {
        match self {
            Sort::Cat(c) => c,
            Sort::Coll { of, .. } => of,
        }
    }
    pub fn render(&self) -> String {
        match self {
            Sort::Cat(c) => c.clone(),
            Sort::Coll { kind, of } => format!("{}({})", kind.name(), of),
        }
    }
}

/// G6. Concrete-syntax items reference *arguments by name*, not categories by
/// position.
#[derive(Clone, Debug)]
pub enum Item {
    Terminal(String),
    ArgRef(Ident),
    /// `ps.*sep("|")`
    Projection {
        arg: Ident,
        sep: String,
    },
}

#[derive(Clone, Debug)]
pub struct Equation {
    /// The header `Name(x:T, ...):` of a typed equation. `None` for the
    /// legacy form `lhs == rhs;`.
    pub header: Option<EquationHeader>,
    /// Freshness side conditions: `if x # Q then ...`
    pub freshness: Vec<(Ident, Ident)>,
    pub lhs: Ast,
    pub rhs: Ast,
    pub span: Span,
}

/// The authored name and the typing context of a typed equation, as in
/// `ScopeExtrusion(p:Proc, q:[Name -> Proc]):`. The context can be empty.
#[derive(Clone, Debug)]
pub struct EquationHeader {
    pub name: Ident,
    pub context: Vec<EquationBinding>,
}

/// One typed variable of an equation context, for example `q:[Name -> Proc]`.
#[derive(Clone, Debug)]
pub struct EquationBinding {
    pub name: Ident,
    pub ty: ValueType,
}

#[derive(Clone, Debug)]
pub struct RewriteDecl {
    pub name: Ident,
    /// Ordered typed variables available before the first premise.
    pub context: Vec<RewriteContextBinding>,
    /// Premises are evaluated in source order; intrinsic outputs extend the
    /// environment for following premises and the right-hand side.
    pub premises: Vec<RewritePremise>,
    pub lhs: Ast,
    pub rhs: Ast,
    /// The named rewrite graph that owns this rule. A frontend leaves it
    /// `None`; the elaborator sets it from the enclosing
    /// [`Builder::NamedRewrites`] block.
    pub graph: Option<Ident>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct RewriteBinding {
    pub name: Ident,
    pub sort: Sort,
}

#[derive(Clone, Debug)]
pub enum RewritePremise {
    Transition {
        source: Ident,
        target: Ident,
    },
    Intrinsic {
        op: Ident,
        inputs: Vec<Ident>,
        outputs: Vec<RewriteBinding>,
    },
}

#[derive(Clone, Debug)]
pub enum NativeLiteral {
    Boolean(bool),
    String(String),
    Integer(i128),
}

/// Entries of one authored `Rewrites` builder remain in source order. A
/// projection is a selected cross-language relation, never an ordinary
/// guest-to-guest rewrite.
#[derive(Clone, Debug)]
pub enum RewriteEntry {
    Ordinary(RewriteDecl),
    Projection(ProjectionDecl),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProjectionDirection {
    GuestToHost,
    HostToGuest,
    Both,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProjectionDecl {
    pub name: Ident,
    pub guest: Cat,
    /// A category name from the pinned host grammar signature, not a guest
    /// declaration and not a new host category.
    pub host: Cat,
    pub direction: ProjectionDirection,
    pub body: ProjectionBody,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProjectionBody {
    /// Request an existing checked native-carrier structural codec.
    Carrier,
    Rules(Vec<ProjectionRule>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProjectionRule {
    pub name: Ident,
    pub bindings: Vec<ProjectionBinding>,
    pub premises: Vec<ProjectionPremise>,
    pub guest: RhoValue,
    pub host: RhoValue,
    pub direction: ProjectionDirection,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProjectionBinding {
    Guest { name: Ident, category: Cat },
    Host { name: Ident, category: Cat },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProjectionPremise {
    Call { name: Ident, guest: Ident, host: Ident },
    Transition { left: Ident, right: Ident },
}

#[derive(Clone, Debug)]
pub enum Ast {
    Var(Ident, Span),
    Literal(NativeLiteral, Span),
    /// `(Label arg ...)`
    SExp(Label, Vec<Ast>, Span),
    /// G4. Two-argument substitution: `(subst ^x.p arg)`.
    Subst(Box<Ast>, Box<Ast>, Span),
    /// G4. `^x.p`
    Abs(Ident, Box<Ast>, Span),
    /// `{a, b, ...rest}`
    Coll(Vec<Ast>, Span),
    /// An element-typed collection has its own canonical `coll_typed` tag.
    TypedColl {
        element: Cat,
        elements: Vec<Ast>,
        remainder: Option<Ident>,
        span: Span,
    },
    /// G3. `...rest`
    Remainder(Ident, Span),
}

impl Ast {
    /// The rule AST of the S-expression `(label arguments...)`. The
    /// two-argument form `(eval f a)` is the substitution `(subst f a)`: the
    /// canonical value of both is `["eval", f, a]`, and both frontends build
    /// rule ASTs through this constructor.
    pub fn s_expression(label: Label, arguments: Vec<Ast>, span: Span) -> Ast {
        match <[Ast; 2]>::try_from(arguments) {
            Ok([function, argument]) if label == "eval" => {
                Ast::Subst(Box::new(function), Box::new(argument), span)
            },
            Ok(arguments) => Ast::SExp(label, Vec::from(arguments), span),
            Err(arguments) => Ast::SExp(label, arguments, span),
        }
    }

    pub fn span(&self) -> Span {
        match self {
            Ast::Var(_, s)
            | Ast::Literal(_, s)
            | Ast::SExp(_, _, s)
            | Ast::Subst(_, _, s)
            | Ast::Abs(_, _, s)
            | Ast::Coll(_, s)
            | Ast::Remainder(_, s) => *s,
            Ast::TypedColl { span, .. } => *span,
        }
    }

    /// Every constructor label mentioned anywhere in this AST.
    pub fn labels(&self, out: &mut Vec<Label>) {
        let mut work = vec![self];
        while let Some(ast) = work.pop() {
            match ast {
                Ast::SExp(label, arguments, _) => {
                    out.push(label.clone());
                    work.extend(arguments.iter().rev());
                },
                Ast::Subst(abstraction, argument, _) => {
                    work.push(argument);
                    work.push(abstraction);
                },
                Ast::Abs(_, body, _) => work.push(body),
                Ast::Coll(elements, _) => work.extend(elements.iter().rev()),
                Ast::TypedColl { elements, .. } => work.extend(elements.iter().rev()),
                Ast::Var(..) | Ast::Literal(..) | Ast::Remainder(..) => {},
            }
        }
    }
}
