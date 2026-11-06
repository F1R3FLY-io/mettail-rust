//! Stable compiler-facing identity for parsed `language!` definitions.
//!
//! This is ordinary implementation identity data. The fingerprint prevents
//! installing a backend plan derived from one `LanguageDef` onto a generated
//! language value produced from another `LanguageDef`.

use quote::ToTokens;
use syn::Ident;

use crate::grammar::{GrammarItem, GrammarRule, PatternOp, SyntaxExpr, TermParam};
use crate::language::{
    AttributeValue, BehavioralPred, BuiltinPredicate, ChannelConfig, CollectionCategory,
    ConnectiveDecl, Equation, FreshnessTarget, GuardConfig, LanguageDef, ParamQuantifier,
    ParamType, PredArg, PredicateParam, Premise, Quantifier, RefinementPredicate, RewriteRule,
    SyncConstraint, TheoryRegistration, TokenDef, TreeConstraintExpr, TypedParam,
};
use crate::pattern::{Pattern, PatternTerm};
use crate::types::{CollectionType, EvalMode, TypeExpr};

/// Versioned stable fingerprint for a macro-expanded [`LanguageDef`].
pub fn language_definition_fingerprint(language: &LanguageDef) -> String {
    let mut out = IdentityBuffer::new();
    write_language(language, &mut out);
    out.fingerprint("language-definition", "mettail-langdef-v2")
}

/// Canonical, span-independent identity text for one rule-spec pattern.
pub fn pattern_identity(pattern: &Pattern) -> String {
    let mut out = IdentityBuffer::new();
    write_pattern(pattern, &mut out);
    out.into_plain()
}

/// Canonical, span-independent identity text for a premise list.
pub fn premises_identity(premises: &[Premise]) -> String {
    let mut out = IdentityBuffer::new();
    write_premises(premises, &mut out);
    out.into_plain()
}

/// Canonical, span-independent identity text for a behavioral predicate.
pub fn behavioral_predicate_identity(pred: &BehavioralPred) -> String {
    let mut out = IdentityBuffer::new();
    write_behavioral_pred(pred, &mut out);
    out.into_plain()
}

/// Canonical, span-independent identity text for one grammar constructor rule.
pub fn grammar_rule_identity(rule: &GrammarRule) -> String {
    let mut out = IdentityBuffer::new();
    write_grammar_rule(rule, &mut out);
    out.into_plain()
}

/// Canonical, span-independent identity text for one equation.
pub fn equation_identity(equation: &Equation) -> String {
    let mut out = IdentityBuffer::new();
    write_equation(equation, &mut out);
    out.into_plain()
}

/// Canonical, span-independent identity text for one rewrite rule.
pub fn rewrite_identity(rewrite: &RewriteRule) -> String {
    let mut out = IdentityBuffer::new();
    write_rewrite(rewrite, &mut out);
    out.into_plain()
}

pub fn pattern_fingerprint(pattern: &Pattern) -> String {
    let mut out = IdentityBuffer::new();
    write_pattern(pattern, &mut out);
    out.fingerprint("pattern", "mettail-fragment-v2")
}

pub fn premises_fingerprint(premises: &[Premise]) -> String {
    let mut out = IdentityBuffer::new();
    write_premises(premises, &mut out);
    out.fingerprint("premises", "mettail-fragment-v2")
}

pub fn behavioral_predicate_fingerprint(pred: &BehavioralPred) -> String {
    let mut out = IdentityBuffer::new();
    write_behavioral_pred(pred, &mut out);
    out.fingerprint("behavioral-predicate", "mettail-fragment-v2")
}

pub fn grammar_rule_fingerprint(rule: &GrammarRule) -> String {
    let mut out = IdentityBuffer::new();
    write_grammar_rule(rule, &mut out);
    out.fingerprint("grammar-rule", "mettail-fragment-v2")
}

pub fn equation_fingerprint(equation: &Equation) -> String {
    let mut out = IdentityBuffer::new();
    write_equation(equation, &mut out);
    out.fingerprint("equation", "mettail-fragment-v2")
}

pub fn rewrite_fingerprint(rewrite: &RewriteRule) -> String {
    let mut out = IdentityBuffer::new();
    write_rewrite(rewrite, &mut out);
    out.fingerprint("rewrite", "mettail-fragment-v2")
}

#[derive(Default)]
struct IdentityBuffer {
    plain: String,
    framed: Vec<u8>,
}

trait IdentitySink {
    fn push_str(&mut self, value: &str) {
        for character in value.chars() {
            self.push(character);
        }
    }

    fn push(&mut self, value: char);
}

impl IdentitySink for String {
    fn push_str(&mut self, value: &str) {
        String::push_str(self, value);
    }

    fn push(&mut self, value: char) {
        String::push(self, value);
    }
}

impl IdentitySink for IdentityBuffer {
    fn push_str(&mut self, value: &str) {
        self.plain.push_str(value);
        self.framed.push(b's');
        self.framed
            .extend_from_slice(&(value.len() as u64).to_be_bytes());
        self.framed.extend_from_slice(value.as_bytes());
    }

    fn push(&mut self, value: char) {
        self.plain.push(value);
        self.framed.push(b'c');
        self.framed.extend_from_slice(&(value as u32).to_be_bytes());
    }
}

impl IdentityBuffer {
    fn new() -> Self {
        Self::default()
    }

    fn into_plain(self) -> String {
        self.plain
    }

    fn fingerprint(&self, domain: &str, prefix: &str) -> String {
        let mut hasher = blake3::Hasher::new();
        hasher.update(b"MeTTaIL identity\0");
        hasher.update(&(domain.len() as u64).to_be_bytes());
        hasher.update(domain.as_bytes());
        hasher.update(&(self.framed.len() as u64).to_be_bytes());
        hasher.update(&self.framed);
        format!("{prefix}:{}", hasher.finalize().to_hex())
    }
}

fn push_ident(out: &mut impl IdentitySink, ident: &Ident) {
    out.push_str(&ident.to_string());
}

/// Append a token stream's **spacing- and span-independent** canonical text to
/// the fingerprint buffer.
///
/// This matters because the macro fingerprints `LanguageDef` values whose
/// embedded Rust token streams (native types, literal `eval: ![{ … }]` bodies,
/// theory types, logic content) are **`Span`-backed real-compiler tokens**,
/// whereas the same definition reconstructed at runtime from
/// `LanguageMetadata::definition_source()` re-parses those tokens with
/// `syn`/`proc_macro2`, producing **synthetic tokens**. The two render with
/// different inter-token spacing (`a::b(x, y)` vs `a :: b (x , y)`), and — worse
/// — re-tokenizing inside a proc-macro yields real tokens again (tight), so a
/// `from_str` round-trip is *not* a context-independent fixed point.
///
/// Whitespace between Rust tokens is not a meaningful language-identity
/// distinction, so the fingerprint must be insensitive to it. This walks the
/// token tree and emits each leaf token's own text (with explicit group
/// delimiters), joined by a single space, ignoring `Spacing` and `Span`
/// entirely. The result is identical whether the tokens are real (macro
/// expansion) or synthetic (runtime reconstruction), while leaf tokens —
/// including string/char literals whose text may contain spaces — are emitted
/// verbatim and so are never merged or split. This is what makes
/// `language_definition_fingerprint(reconstruct_language_def(definition_source()))`
/// equal the generated `definition_fingerprint()` for standalone languages.
fn push_tokens<T: ToTokens>(out: &mut impl IdentitySink, value: &T) {
    push_token_stream_canonical(out, &value.to_token_stream());
}

/// Emit a token stream in span/spacing-independent canonical form without
/// consuming native call-stack space for nested token groups.
/// See [`push_tokens`] for why this is necessary.
fn push_token_stream_canonical(out: &mut impl IdentitySink, stream: &proc_macro2::TokenStream) {
    enum TokenTask {
        Text(&'static str),
        Tree(proc_macro2::TokenTree),
    }

    fn push_stream(tasks: &mut Vec<TokenTask>, stream: proc_macro2::TokenStream) {
        let trees: Vec<_> = stream.into_iter().collect();
        for (index, tree) in trees.into_iter().enumerate().rev() {
            tasks.push(TokenTask::Tree(tree));
            if index != 0 {
                tasks.push(TokenTask::Text(" "));
            }
        }
    }

    let mut tasks = Vec::new();
    push_stream(&mut tasks, stream.clone());
    while let Some(task) = tasks.pop() {
        match task {
            TokenTask::Text(text) => out.push_str(text),
            TokenTask::Tree(tree) => match tree {
                proc_macro2::TokenTree::Group(group) => {
                    let (open, close) = match group.delimiter() {
                        proc_macro2::Delimiter::Parenthesis => ("(", ")"),
                        proc_macro2::Delimiter::Brace => ("{", "}"),
                        proc_macro2::Delimiter::Bracket => ("[", "]"),
                        proc_macro2::Delimiter::None => ("", ""),
                    };
                    out.push_str(open);
                    tasks.push(TokenTask::Text(close));
                    push_stream(&mut tasks, group.stream());
                },
                proc_macro2::TokenTree::Ident(ident) => out.push_str(&ident.to_string()),
                proc_macro2::TokenTree::Punct(punct) => out.push(punct.as_char()),
                proc_macro2::TokenTree::Literal(literal) => out.push_str(&literal.to_string()),
            },
        }
    }
}

fn push_ids(out: &mut impl IdentitySink, ids: &[Ident]) {
    out.push('[');
    for id in ids {
        push_ident(out, id);
        out.push(';');
    }
    out.push(']');
}

enum IdentityTask<'identity> {
    Str(&'identity str),
    Char(char),
    TypeExpr(&'identity TypeExpr),
    TreeConstraint(&'identity TreeConstraintExpr),
    SyntaxExprs(&'identity [SyntaxExpr]),
    SyntaxExpr(&'identity SyntaxExpr),
    PatternOp(&'identity PatternOp),
    Premise(&'identity Premise),
    Pattern(&'identity Pattern),
    PatternTerm(&'identity PatternTerm),
    BehavioralPred(&'identity BehavioralPred),
    RefinementPredicate(&'identity RefinementPredicate),
    TermParams(&'identity [TermParam]),
    TermParam(&'identity TermParam),
    Ident(&'identity Ident),
    Ids(&'identity [Ident]),
}

fn run_identity_tasks<'identity>(
    out: &mut impl IdentitySink,
    mut tasks: Vec<IdentityTask<'identity>>,
) {
    while let Some(task) = tasks.pop() {
        match task {
            IdentityTask::Str(text) => out.push_str(text),
            IdentityTask::Char(character) => out.push(character),
            IdentityTask::TypeExpr(ty) => match ty {
                TypeExpr::Base(id) => {
                    out.push_str("base(");
                    push_ident(out, id);
                    out.push(')');
                },
                TypeExpr::RewriteAlias(endpoint) => {
                    out.push_str("rewrite-alias(");
                    tasks.push(IdentityTask::Char(')'));
                    tasks.push(IdentityTask::TypeExpr(endpoint));
                },
                TypeExpr::Arrow { domain, codomain } => {
                    out.push_str("arrow(");
                    tasks.push(IdentityTask::Char(')'));
                    tasks.push(IdentityTask::TypeExpr(codomain));
                    tasks.push(IdentityTask::Char(','));
                    tasks.push(IdentityTask::TypeExpr(domain));
                },
                TypeExpr::MultiBinder(inner) => {
                    out.push_str("multi(");
                    tasks.push(IdentityTask::Char(')'));
                    tasks.push(IdentityTask::TypeExpr(inner));
                },
                TypeExpr::Collection { coll_type, element } => {
                    out.push_str("collection(");
                    write_collection_type(coll_type, out);
                    out.push(',');
                    tasks.push(IdentityTask::Char(')'));
                    tasks.push(IdentityTask::TypeExpr(element));
                },
                TypeExpr::Refined { var, base, predicate_repr } => {
                    out.push_str("refined(");
                    push_ident(out, var);
                    out.push(',');
                    tasks.push(IdentityTask::Char(')'));
                    tasks.push(IdentityTask::Str(predicate_repr));
                    tasks.push(IdentityTask::Char(','));
                    tasks.push(IdentityTask::TypeExpr(base));
                },
                TypeExpr::Map { key, value } => {
                    out.push_str("maptype(");
                    tasks.push(IdentityTask::Char(')'));
                    tasks.push(IdentityTask::TypeExpr(value));
                    tasks.push(IdentityTask::Char(','));
                    tasks.push(IdentityTask::TypeExpr(key));
                },
            },
            IdentityTask::TreeConstraint(expr) => match expr {
                TreeConstraintExpr::ForallChildren { symbol, body } => {
                    out.push_str("forall-children(");
                    out.push_str(symbol);
                    out.push(',');
                    tasks.push(IdentityTask::Char(')'));
                    tasks.push(IdentityTask::TreeConstraint(body));
                },
                TreeConstraintExpr::ExistsChild => out.push_str("exists-child"),
                TreeConstraintExpr::Not(inner) => {
                    out.push_str("not(");
                    tasks.push(IdentityTask::Char(')'));
                    tasks.push(IdentityTask::TreeConstraint(inner));
                },
                TreeConstraintExpr::Match(symbols) => {
                    out.push_str("match(");
                    for symbol in symbols {
                        out.push_str(symbol);
                        out.push('|');
                    }
                    out.push(')');
                },
                TreeConstraintExpr::Atom(symbol) => {
                    out.push_str("atom(");
                    out.push_str(symbol);
                    out.push(')');
                },
                TreeConstraintExpr::And(left, right) => {
                    out.push_str("and(");
                    tasks.push(IdentityTask::Char(')'));
                    tasks.push(IdentityTask::TreeConstraint(right));
                    tasks.push(IdentityTask::Char(','));
                    tasks.push(IdentityTask::TreeConstraint(left));
                },
                TreeConstraintExpr::Or(left, right) => {
                    out.push_str("or(");
                    tasks.push(IdentityTask::Char(')'));
                    tasks.push(IdentityTask::TreeConstraint(right));
                    tasks.push(IdentityTask::Char(','));
                    tasks.push(IdentityTask::TreeConstraint(left));
                },
            },
            IdentityTask::SyntaxExprs(exprs) => {
                out.push('[');
                tasks.push(IdentityTask::Char(']'));
                for expr in exprs.iter().rev() {
                    tasks.push(IdentityTask::Char(';'));
                    tasks.push(IdentityTask::SyntaxExpr(expr));
                }
            },
            IdentityTask::SyntaxExpr(expr) => match expr {
                SyntaxExpr::Literal(value) => {
                    out.push_str("lit(");
                    out.push_str(value);
                    out.push(')');
                },
                SyntaxExpr::Param(id) => {
                    out.push_str("param(");
                    push_ident(out, id);
                    out.push(')');
                },
                SyntaxExpr::Op(op) => tasks.push(IdentityTask::PatternOp(op)),
                SyntaxExpr::TokenKind { name, bind } => {
                    out.push_str("tokenkind(");
                    push_ident(out, name);
                    if let Some(bind) = bind {
                        out.push('@');
                        push_ident(out, bind);
                    }
                    out.push(')');
                },
                SyntaxExpr::GuestBody { open, close, bind, kind } => {
                    out.push_str("guestbody(");
                    out.push_str(kind.intrinsic());
                    out.push(',');
                    push_ident(out, bind);
                    out.push(',');
                    push_ident(out, open);
                    out.push(',');
                    push_ident(out, close);
                    out.push(')');
                },
            },
            IdentityTask::PatternOp(op) => match op {
                PatternOp::Sep { collection, separator, source } => {
                    out.push_str("sep(");
                    push_ident(out, collection);
                    out.push(',');
                    out.push_str(separator);
                    out.push(',');
                    tasks.push(IdentityTask::Char(')'));
                    if let Some(source) = source {
                        tasks.push(IdentityTask::PatternOp(source));
                    }
                },
                PatternOp::Zip { left, right } => {
                    out.push_str("zip(");
                    push_ident(out, left);
                    out.push(',');
                    push_ident(out, right);
                    out.push(')');
                },
                PatternOp::Map { source, params, body } => {
                    out.push_str("map(");
                    tasks.push(IdentityTask::Char(')'));
                    tasks.push(IdentityTask::SyntaxExprs(body));
                    tasks.push(IdentityTask::Char(','));
                    tasks.push(IdentityTask::Ids(params));
                    tasks.push(IdentityTask::Char(','));
                    tasks.push(IdentityTask::PatternOp(source));
                },
                PatternOp::Opt { inner } => {
                    out.push_str("opt(");
                    tasks.push(IdentityTask::Char(')'));
                    tasks.push(IdentityTask::SyntaxExprs(inner));
                },
                PatternOp::Var(id) => {
                    out.push_str("var(");
                    push_ident(out, id);
                    out.push(')');
                },
            },
            IdentityTask::Premise(premise) => match premise {
                Premise::Freshness(freshness) => {
                    out.push_str("fresh(");
                    push_ident(out, &freshness.var);
                    out.push(',');
                    write_freshness_target(&freshness.term, out);
                    out.push(')');
                },
                Premise::Congruence { source, target } => {
                    out.push_str("cong(");
                    push_ident(out, source);
                    out.push(',');
                    push_ident(out, target);
                    out.push(')');
                },
                Premise::CongruenceWithheld { source, target } => {
                    out.push_str("ncong(");
                    push_ident(out, source);
                    out.push(',');
                    push_ident(out, target);
                    out.push(')');
                },
                Premise::RelationQuery { relation, args } => {
                    out.push_str("rel(");
                    push_ident(out, relation);
                    out.push(',');
                    push_ids(out, args);
                    out.push(')');
                },
                Premise::ForAll { collection, param, body } => {
                    out.push_str("forall(");
                    push_ident(out, collection);
                    out.push(',');
                    push_ident(out, param);
                    out.push(',');
                    tasks.push(IdentityTask::Char(')'));
                    tasks.push(IdentityTask::Premise(body));
                },
                Premise::BehavioralGuard(pred) => {
                    tasks.push(IdentityTask::BehavioralPred(pred));
                },
                Premise::SyntheticInjGuard {
                    inner_var,
                    source_category,
                    excluded_variants,
                } => {
                    out.push_str("synthetic-inj(");
                    push_ident(out, inner_var);
                    out.push(',');
                    push_ident(out, source_category);
                    out.push(',');
                    push_ids(out, excluded_variants);
                    out.push(')');
                },
            },
            IdentityTask::Pattern(pattern) => match pattern {
                Pattern::Term(term) => tasks.push(IdentityTask::PatternTerm(term)),
                Pattern::Collection { coll_type, elements, rest } => {
                    out.push_str("collection(");
                    if let Some(coll_type) = coll_type {
                        write_collection_type(coll_type, out);
                    }
                    out.push(':');
                    tasks.push(IdentityTask::Char(')'));
                    if let Some(rest) = rest {
                        tasks.push(IdentityTask::Ident(rest));
                    }
                    tasks.push(IdentityTask::Char(':'));
                    for element in elements.iter().rev() {
                        tasks.push(IdentityTask::Char(','));
                        tasks.push(IdentityTask::Pattern(element));
                    }
                },
                Pattern::Map { collection, params, body } => {
                    out.push_str("pmap(");
                    tasks.push(IdentityTask::Char(')'));
                    tasks.push(IdentityTask::Pattern(body));
                    tasks.push(IdentityTask::Char(','));
                    tasks.push(IdentityTask::Ids(params));
                    tasks.push(IdentityTask::Char(','));
                    tasks.push(IdentityTask::Pattern(collection));
                },
                Pattern::Zip { first, second } => {
                    out.push_str("pzip(");
                    tasks.push(IdentityTask::Char(')'));
                    tasks.push(IdentityTask::Pattern(second));
                    tasks.push(IdentityTask::Char(','));
                    tasks.push(IdentityTask::Pattern(first));
                },
                Pattern::IndexedVec { collection, index, element } => {
                    out.push_str("pidx(");
                    push_ident(out, collection);
                    out.push(',');
                    push_ident(out, index);
                    out.push(',');
                    tasks.push(IdentityTask::Char(')'));
                    tasks.push(IdentityTask::Pattern(element));
                },
            },
            IdentityTask::PatternTerm(term) => match term {
                PatternTerm::Var(id) => {
                    out.push_str("pvar(");
                    push_ident(out, id);
                    out.push(')');
                },
                PatternTerm::Apply { constructor, args } => {
                    out.push_str("apply(");
                    push_ident(out, constructor);
                    out.push(':');
                    tasks.push(IdentityTask::Char(')'));
                    for arg in args.iter().rev() {
                        tasks.push(IdentityTask::Char(','));
                        tasks.push(IdentityTask::Pattern(arg));
                    }
                },
                PatternTerm::Lambda { binder, body } => {
                    out.push_str("lambda(");
                    push_ident(out, binder);
                    out.push(',');
                    tasks.push(IdentityTask::Char(')'));
                    tasks.push(IdentityTask::Pattern(body));
                },
                PatternTerm::MultiLambda { binders, body } => {
                    out.push_str("multilambda(");
                    push_ids(out, binders);
                    out.push(',');
                    tasks.push(IdentityTask::Char(')'));
                    tasks.push(IdentityTask::Pattern(body));
                },
                PatternTerm::Subst { term, var, replacement } => {
                    out.push_str("subst(");
                    tasks.push(IdentityTask::Char(')'));
                    tasks.push(IdentityTask::Pattern(replacement));
                    tasks.push(IdentityTask::Char(','));
                    tasks.push(IdentityTask::Ident(var));
                    tasks.push(IdentityTask::Char(','));
                    tasks.push(IdentityTask::Pattern(term));
                },
                PatternTerm::MultiSubst { scope, replacements } => {
                    out.push_str("multisubst(");
                    tasks.push(IdentityTask::Char(')'));
                    for replacement in replacements.iter().rev() {
                        tasks.push(IdentityTask::Char(','));
                        tasks.push(IdentityTask::Pattern(replacement));
                    }
                    tasks.push(IdentityTask::Char(':'));
                    tasks.push(IdentityTask::Pattern(scope));
                },
            },
            IdentityTask::BehavioralPred(pred) => match pred {
                BehavioralPred::RelationQuery { relation_name, args, negated } => {
                    out.push_str("brel(");
                    push_ident(out, relation_name);
                    out.push(',');
                    out.push_str(if *negated { "not" } else { "pos" });
                    out.push(',');
                    for arg in args {
                        write_pred_arg(arg, out);
                        out.push(',');
                    }
                    out.push(')');
                },
                BehavioralPred::Quantified { quantifier, var, domain, bound, body } => {
                    out.push_str("bquant(");
                    write_quantifier(quantifier, out);
                    out.push(',');
                    push_ident(out, var);
                    out.push(',');
                    if let Some(domain) = domain {
                        push_ident(out, domain);
                    }
                    out.push(',');
                    if let Some(bound) = bound {
                        out.push_str(&bound.to_string());
                    }
                    out.push(',');
                    tasks.push(IdentityTask::Char(')'));
                    tasks.push(IdentityTask::BehavioralPred(body));
                },
                BehavioralPred::And(left, right) => {
                    out.push_str("and(");
                    tasks.push(IdentityTask::Char(')'));
                    tasks.push(IdentityTask::BehavioralPred(right));
                    tasks.push(IdentityTask::Char(','));
                    tasks.push(IdentityTask::BehavioralPred(left));
                },
                BehavioralPred::Or(left, right) => {
                    out.push_str("or(");
                    tasks.push(IdentityTask::Char(')'));
                    tasks.push(IdentityTask::BehavioralPred(right));
                    tasks.push(IdentityTask::Char(','));
                    tasks.push(IdentityTask::BehavioralPred(left));
                },
                BehavioralPred::Not(inner) => {
                    out.push_str("bnot(");
                    tasks.push(IdentityTask::Char(')'));
                    tasks.push(IdentityTask::BehavioralPred(inner));
                },
                BehavioralPred::Implies(left, right) => {
                    out.push_str("implies(");
                    tasks.push(IdentityTask::Char(')'));
                    tasks.push(IdentityTask::BehavioralPred(right));
                    tasks.push(IdentityTask::Char(','));
                    tasks.push(IdentityTask::BehavioralPred(left));
                },
                BehavioralPred::AcMatch { bag, elements, rest } => {
                    out.push_str("ac(");
                    push_ident(out, bag);
                    out.push(',');
                    push_ids(out, elements);
                    out.push(',');
                    if let Some(rest) = rest {
                        push_ident(out, rest);
                    }
                    out.push(')');
                },
                BehavioralPred::Top => out.push_str("top"),
            },
            IdentityTask::RefinementPredicate(pred) => match pred {
                RefinementPredicate::Linear { terms, relation, rhs } => {
                    for (index, (var, coefficient)) in terms.iter().enumerate() {
                        if index != 0 {
                            out.push_str(" + ");
                        }
                        if *coefficient == 1 {
                            push_ident(out, var);
                        } else {
                            out.push_str(&coefficient.to_string());
                            out.push('*');
                            push_ident(out, var);
                        }
                    }
                    out.push(' ');
                    out.push_str(&relation.to_string());
                    out.push(' ');
                    out.push_str(&rhs.to_string());
                },
                RefinementPredicate::Relation { name, args, negated } => {
                    if *negated {
                        out.push('~');
                    }
                    push_ident(out, name);
                    out.push('(');
                    for (index, arg) in args.iter().enumerate() {
                        if index != 0 {
                            out.push_str(", ");
                        }
                        match arg {
                            PredArg::Var(var) | PredArg::Constant(var) => push_ident(out, var),
                        }
                    }
                    out.push(')');
                },
                RefinementPredicate::Quantified { quantifier, var, domain, bound, body } => {
                    write_quantifier(quantifier, out);
                    if let Some(bound) = bound {
                        out.push_str("_{k=");
                        out.push_str(&bound.to_string());
                        out.push('}');
                    }
                    out.push(' ');
                    push_ident(out, var);
                    if let Some(domain) = domain {
                        out.push_str(" in ");
                        push_ident(out, domain);
                    }
                    out.push_str(". (");
                    tasks.push(IdentityTask::Char(')'));
                    tasks.push(IdentityTask::RefinementPredicate(body));
                },
                RefinementPredicate::And(left, right) => {
                    out.push('(');
                    tasks.push(IdentityTask::Char(')'));
                    tasks.push(IdentityTask::RefinementPredicate(right));
                    tasks.push(IdentityTask::Str(" && "));
                    tasks.push(IdentityTask::RefinementPredicate(left));
                },
                RefinementPredicate::Or(left, right) => {
                    out.push('(');
                    tasks.push(IdentityTask::Char(')'));
                    tasks.push(IdentityTask::RefinementPredicate(right));
                    tasks.push(IdentityTask::Str(" || "));
                    tasks.push(IdentityTask::RefinementPredicate(left));
                },
                RefinementPredicate::Not(inner) => {
                    out.push('~');
                    tasks.push(IdentityTask::RefinementPredicate(inner));
                },
                RefinementPredicate::Implies(left, right) => {
                    out.push('(');
                    tasks.push(IdentityTask::Char(')'));
                    tasks.push(IdentityTask::RefinementPredicate(right));
                    tasks.push(IdentityTask::Str(" => "));
                    tasks.push(IdentityTask::RefinementPredicate(left));
                },
                RefinementPredicate::TermEq(left, right)
                | RefinementPredicate::TermNeq(left, right) => {
                    let operator = if matches!(pred, RefinementPredicate::TermEq(_, _)) {
                        " == "
                    } else {
                        " != "
                    };
                    match left {
                        PredArg::Var(var) | PredArg::Constant(var) => push_ident(out, var),
                    }
                    out.push_str(operator);
                    match right {
                        PredArg::Var(var) | PredArg::Constant(var) => push_ident(out, var),
                    }
                },
            },
            IdentityTask::TermParams(params) => {
                out.push('[');
                tasks.push(IdentityTask::Char(']'));
                for param in params.iter().rev() {
                    tasks.push(IdentityTask::Char(';'));
                    tasks.push(IdentityTask::TermParam(param));
                }
            },
            IdentityTask::TermParam(param) => match param {
                TermParam::Simple { name, ty } => {
                    out.push_str("simple(");
                    push_ident(out, name);
                    out.push(',');
                    tasks.push(IdentityTask::Char(')'));
                    tasks.push(IdentityTask::TypeExpr(ty));
                },
                TermParam::Abstraction { binder, body, ty } => {
                    out.push_str("abs(");
                    push_ident(out, binder);
                    out.push(',');
                    push_ident(out, body);
                    out.push(',');
                    tasks.push(IdentityTask::Char(')'));
                    tasks.push(IdentityTask::TypeExpr(ty));
                },
                TermParam::MultiAbstraction { binder, body, ty } => {
                    out.push_str("multiabs(");
                    push_ident(out, binder);
                    out.push(',');
                    push_ident(out, body);
                    out.push(',');
                    tasks.push(IdentityTask::Char(')'));
                    tasks.push(IdentityTask::TypeExpr(ty));
                },
                TermParam::GuardBody { name } => {
                    out.push_str("guard(");
                    push_ident(out, name);
                    out.push(')');
                },
                TermParam::Optional { params } => {
                    out.push_str("optional(");
                    tasks.push(IdentityTask::Char(')'));
                    tasks.push(IdentityTask::TermParams(params));
                },
            },
            IdentityTask::Ident(ident) => push_ident(out, ident),
            IdentityTask::Ids(ids) => push_ids(out, ids),
        }
    }
}

fn write_language(language: &LanguageDef, out: &mut impl IdentitySink) {
    out.push_str("language(");
    push_ident(out, &language.name);
    if let Some(version) = &language.version {
        out.push_str(");version(");
        out.push_str(version);
        out.push(')');
        out.push_str(";options[");
    } else {
        // Keep the exact v2 framing of every pre-version LanguageDef.
        out.push_str(");options[");
    }
    let mut options = language.options.iter().collect::<Vec<_>>();
    options.sort_by_key(|(left, _)| *left);
    for (key, value) in options {
        out.push_str(key);
        out.push('=');
        write_attribute_value(value, out);
        out.push(';');
    }
    out.push_str("];extends");
    push_ids(out, &language.extends_names);
    out.push_str(";includes");
    push_ids(out, &language.include_names);
    out.push_str(";mixins");
    push_ids(out, &language.mixin_names);

    out.push_str(";types[");
    for ty in &language.types {
        push_ident(out, &ty.name);
        out.push(':');
        out.push_str(match ty.role {
            crate::language::CategoryRole::Object if ty.admits_variables => "object",
            crate::language::CategoryRole::Object => "object-noadmit",
            crate::language::CategoryRole::Data => "data",
            crate::language::CategoryRole::SpannedData => "spanned-data",
        });
        out.push(':');
        if let Some(native) = &ty.native_type {
            push_tokens(out, native);
        }
        out.push(':');
        write_collection_category_opt(&ty.collection_kind, out);
        out.push(';');
    }
    out.push_str("];refinements[");
    for refinement in &language.refinement_types {
        push_ident(out, &refinement.name);
        out.push(':');
        push_ident(out, &refinement.var);
        out.push(':');
        write_type_expr(&refinement.base_type, out);
        out.push(':');
        write_refinement_predicate(&refinement.predicate, out);
        out.push(';');
    }
    out.push_str("];tokens[");
    for token in &language.token_defs {
        write_token_def(token, out);
        out.push(';');
    }
    out.push_str("];modes[");
    for mode in &language.mode_defs {
        push_ident(out, &mode.name);
        out.push_str(":[");
        for token in &mode.token_defs {
            write_token_def(token, out);
            out.push(';');
        }
        out.push(']');
        out.push(';');
    }
    out.push_str("];sync[");
    for constraint in &language.sync_constraints {
        write_sync_constraint(constraint, out);
        out.push(';');
    }
    out.push_str("];tree-invariants[");
    for invariant in &language.tree_invariants {
        push_ident(out, &invariant.name);
        out.push(':');
        write_tree_constraint_expr(&invariant.constraint, out);
        out.push(';');
    }
    out.push_str("];terms[");
    for rule in &language.terms {
        write_grammar_rule(rule, out);
        out.push(';');
    }
    out.push_str("];equations[");
    for equation in &language.equations {
        write_equation(equation, out);
        out.push(';');
    }
    out.push_str("];rewrites[");
    for rewrite in &language.rewrites {
        write_rewrite(rewrite, out);
        out.push(';');
    }
    if !language.rewrite_graphs.is_empty() {
        out.push_str("];rewrite-graphs[");
        for graph in &language.rewrite_graphs {
            push_ident(out, &graph.name);
            out.push(':');
            push_ident(out, &graph.endpoint);
            out.push(';');
        }
    }
    out.push_str("];logic[");
    if let Some(logic) = &language.logic {
        for relation in &logic.relations {
            push_ident(out, &relation.name);
            out.push('(');
            for param in &relation.param_types {
                out.push_str(param);
                out.push(',');
            }
            out.push(')');
            out.push(';');
        }
        push_tokens(out, &logic.content);
    }
    out.push_str("];guards[");
    if let Some(guards) = &language.guard_config {
        write_guard_config(guards, out);
    }
    out.push(']');
}

fn write_attribute_value(value: &AttributeValue, out: &mut impl IdentitySink) {
    match value {
        AttributeValue::Float(value) => out.push_str(&value.to_bits().to_string()),
        AttributeValue::Int(value) => out.push_str(&value.to_string()),
        AttributeValue::Bool(value) => out.push_str(if *value { "true" } else { "false" }),
        AttributeValue::Str(value) | AttributeValue::Keyword(value) => out.push_str(value),
        AttributeValue::StringList(values) => {
            out.push('[');
            for value in values {
                out.push_str(&value.len().to_string());
                out.push(':');
                out.push_str(value);
                out.push(';');
            }
            out.push(']');
        },
    }
}

fn write_token_def(token: &TokenDef, out: &mut impl IdentitySink) {
    push_ident(out, &token.name);
    out.push(':');
    out.push_str(&token.pattern);
    out.push(':');
    if let Some(category) = &token.category {
        push_ident(out, category);
    }
    out.push(':');
    if let Some(code) = &token.rust_code {
        push_tokens(out, code);
    }
    out.push(':');
    if let Some(priority) = token.priority {
        out.push_str(&priority.to_string());
    }
    out.push(':');
    if let Some(mode) = &token.push_mode {
        push_ident(out, mode);
    }
    out.push(':');
    out.push_str(if token.is_pop { "pop" } else { "keep" });
    out.push(':');
    if let Some(stream) = &token.stream {
        push_ident(out, stream);
    }
    out.push(':');
    out.push_str(if token.from_literals {
        "literal"
    } else {
        "token"
    });
}

fn write_sync_constraint(constraint: &SyncConstraint, out: &mut impl IdentitySink) {
    match constraint {
        SyncConstraint::Align { stream_a, stream_b, boundary_pattern } => {
            out.push_str("align(");
            push_ident(out, stream_a);
            out.push(',');
            push_ident(out, stream_b);
            out.push(',');
            out.push_str(boundary_pattern);
            out.push(')');
        },
        SyncConstraint::Track { auxiliary, primary } => {
            out.push_str("track(");
            push_ident(out, auxiliary);
            out.push(',');
            push_ident(out, primary);
            out.push(')');
        },
    }
}

fn write_tree_constraint_expr(expr: &TreeConstraintExpr, out: &mut impl IdentitySink) {
    run_identity_tasks(out, vec![IdentityTask::TreeConstraint(expr)]);
}
fn write_collection_type(coll_type: &CollectionType, out: &mut impl IdentitySink) {
    out.push_str(match coll_type {
        CollectionType::HashBag => "HashBag",
        CollectionType::HashSet => "HashSet",
        CollectionType::Vec => "Vec",
        CollectionType::HashMap => "HashMap",
        CollectionType::PathMap => "PathMap",
    });
}

fn write_collection_category_opt(value: &Option<CollectionCategory>, out: &mut impl IdentitySink) {
    match value {
        None => out.push_str("none"),
        Some(CollectionCategory::List(delims)) => {
            out.push_str("list(");
            write_delimiters(delims, out);
            out.push(')');
        },
        Some(CollectionCategory::Bag(delims)) => {
            out.push_str("bag(");
            write_delimiters(delims, out);
            out.push(')');
        },
        Some(CollectionCategory::Map(delims)) => {
            out.push_str("map(");
            write_delimiters(delims, out);
            out.push(')');
        },
        Some(CollectionCategory::Set(delims)) => {
            out.push_str("set(");
            write_delimiters(delims, out);
            out.push(')');
        },
        Some(CollectionCategory::Pathmap(delims)) => {
            out.push_str("pathmap(");
            write_delimiters(delims, out);
            out.push(')');
        },
    }
}

fn write_delimiters(delims: &crate::language::CollectionDelimiters, out: &mut impl IdentitySink) {
    out.push_str(&delims.open);
    out.push('|');
    out.push_str(&delims.close);
    out.push('|');
    out.push_str(&delims.sep);
    out.push('|');
    if let Some(sep) = &delims.key_val_sep {
        out.push_str(sep);
    }
}

fn write_type_expr(ty: &TypeExpr, out: &mut impl IdentitySink) {
    run_identity_tasks(out, vec![IdentityTask::TypeExpr(ty)]);
}
fn write_grammar_rule(rule: &GrammarRule, out: &mut impl IdentitySink) {
    push_ident(out, &rule.label);
    out.push(':');
    push_ident(out, &rule.category);
    out.push(':');
    for item in &rule.items {
        write_grammar_item(item, out);
        out.push(',');
    }
    out.push(':');
    for (binder, bodies) in &rule.bindings {
        out.push_str(&binder.to_string());
        out.push('>');
        for body in bodies {
            out.push_str(&body.to_string());
            out.push(',');
        }
        out.push(';');
    }
    out.push(':');
    if let Some(params) = &rule.term_context {
        write_term_params(params, out);
    }
    out.push(':');
    if let Some(pattern) = &rule.syntax_pattern {
        write_syntax_exprs(pattern, out);
    }
    out.push(':');
    if let Some(code) = &rule.rust_code {
        push_tokens(out, &code.code);
    }
    out.push(':');
    if let Some(mode) = rule.eval_mode {
        write_eval_mode(mode, out);
    }
    out.push(':');
    out.push_str(if rule.is_right_assoc { "right" } else { "left" });
    out.push(':');
    if let Some(bp) = rule.prefix_bp {
        out.push_str(&bp.to_string());
    }
    out.push(':');
    if let Some(tier) = &rule.tier_directive {
        out.push_str(&format!("tier={:?},bound={:?},force={}", tier.tier, tier.bound, tier.force));
    }
    out.push(':');
    out.push_str(if rule.is_auto_injected {
        "auto"
    } else {
        "user"
    });
}

fn write_syntax_exprs(exprs: &[SyntaxExpr], out: &mut impl IdentitySink) {
    run_identity_tasks(out, vec![IdentityTask::SyntaxExprs(exprs)]);
}
fn write_grammar_item(item: &GrammarItem, out: &mut impl IdentitySink) {
    match item {
        GrammarItem::Terminal(value) => {
            out.push_str("terminal(");
            out.push_str(value);
            out.push(')');
        },
        GrammarItem::NonTerminal { ident, kind } => {
            out.push_str("nonterminal(");
            push_ident(out, ident);
            out.push(',');
            out.push_str(&format!("{kind:?}"));
            out.push(')');
        },
        GrammarItem::Binder { category } => {
            out.push_str("binder(");
            push_ident(out, category);
            out.push(')');
        },
        GrammarItem::Collection {
            coll_type,
            element_type,
            separator,
            delimiters,
        } => {
            out.push_str("collection-item(");
            write_collection_type(coll_type, out);
            out.push(',');
            push_ident(out, element_type);
            out.push(',');
            out.push_str(separator);
            out.push(',');
            if let Some((open, close)) = delimiters {
                out.push_str(open);
                out.push('|');
                out.push_str(close);
            }
            out.push(')');
        },
    }
}

fn write_term_params(params: &[TermParam], out: &mut impl IdentitySink) {
    run_identity_tasks(out, vec![IdentityTask::TermParams(params)]);
}

fn write_eval_mode(mode: EvalMode, out: &mut impl IdentitySink) {
    out.push_str(match mode {
        EvalMode::Fold => "fold",
        EvalMode::Step => "step",
    });
}

fn write_typed_params(params: &[TypedParam], out: &mut impl IdentitySink) {
    out.push('[');
    for param in params {
        push_ident(out, &param.name);
        out.push(':');
        match &param.ty {
            crate::language::RuleContextType::Ordinary(ty) => write_type_expr(ty, out),
            crate::language::RuleContextType::RewriteFamily { domains, result } => {
                out.push_str("rewrite_family(");
                for domain in domains {
                    write_type_expr(domain, out);
                    out.push(';');
                }
                out.push_str("=>");
                write_type_expr(result, out);
                out.push(')');
            },
        }
        out.push(';');
    }
    out.push(']');
}

fn write_premises(premises: &[Premise], out: &mut impl IdentitySink) {
    out.push('[');
    for premise in premises {
        write_premise(premise, out);
        out.push(';');
    }
    out.push(']');
}

fn write_premise(premise: &Premise, out: &mut impl IdentitySink) {
    run_identity_tasks(out, vec![IdentityTask::Premise(premise)]);
}
fn write_freshness_target(target: &FreshnessTarget, out: &mut impl IdentitySink) {
    match target {
        FreshnessTarget::Var(id) => push_ident(out, id),
        FreshnessTarget::CollectionRest(id) => {
            out.push_str("...");
            push_ident(out, id);
        },
    }
}

fn write_pattern(pattern: &Pattern, out: &mut impl IdentitySink) {
    run_identity_tasks(out, vec![IdentityTask::Pattern(pattern)]);
}
fn write_equation(equation: &Equation, out: &mut impl IdentitySink) {
    push_ident(out, &equation.name);
    out.push(':');
    write_typed_params(&equation.type_context, out);
    out.push(':');
    write_premises(&equation.premises, out);
    out.push(':');
    write_pattern(&equation.left, out);
    out.push('=');
    write_pattern(&equation.right, out);
}

fn write_rewrite(rewrite: &RewriteRule, out: &mut impl IdentitySink) {
    if let Some(graph) = &rewrite.graph {
        out.push_str("graph[");
        push_ident(out, graph);
        out.push_str("]:");
    }
    push_ident(out, &rewrite.name);
    out.push(':');
    write_typed_params(&rewrite.type_context, out);
    out.push(':');
    write_premises(&rewrite.premises, out);
    out.push(':');
    write_pattern(&rewrite.left, out);
    out.push_str("~>");
    write_pattern(&rewrite.right, out);
    out.push(':');
    out.push_str(if rewrite.is_auto_injected {
        "auto"
    } else {
        "user"
    });
}

fn write_behavioral_pred(pred: &BehavioralPred, out: &mut impl IdentitySink) {
    run_identity_tasks(out, vec![IdentityTask::BehavioralPred(pred)]);
}
fn write_quantifier(quantifier: &Quantifier, out: &mut impl IdentitySink) {
    out.push_str(match quantifier {
        Quantifier::ForAll => "forall",
        Quantifier::Exists => "exists",
    });
}

fn write_pred_arg(arg: &PredArg, out: &mut impl IdentitySink) {
    match arg {
        PredArg::Var(id) => {
            out.push_str("var:");
            push_ident(out, id);
        },
        PredArg::Constant(id) => {
            out.push_str("const:");
            push_ident(out, id);
        },
    }
}

fn write_refinement_predicate(pred: &RefinementPredicate, out: &mut impl IdentitySink) {
    run_identity_tasks(out, vec![IdentityTask::RefinementPredicate(pred)]);
}

fn write_guard_config(guards: &GuardConfig, out: &mut impl IdentitySink) {
    if let Some(predicates) = &guards.builtin_predicates {
        out.push_str("predicates[");
        for predicate in predicates {
            write_builtin_predicate(predicate, out);
            out.push(';');
        }
        out.push(']');
    }
    if let Some(connectives) = &guards.connectives {
        out.push_str("connectives[");
        for connective in connectives {
            write_connective(connective, out);
            out.push(';');
        }
        out.push(']');
    }
    out.push_str("theories[");
    for theory in &guards.theories {
        write_theory(theory, out);
        out.push(';');
    }
    out.push(']');
    if let Some(channels) = &guards.channels {
        write_channels(channels, out);
    }
}

fn write_builtin_predicate(predicate: &BuiltinPredicate, out: &mut impl IdentitySink) {
    push_ident(out, &predicate.name);
    out.push(':');
    for param in &predicate.params {
        write_predicate_param(param, out);
        out.push(',');
    }
    out.push(':');
    for form in &predicate.syntax_forms {
        write_syntax_exprs(form, out);
        out.push('|');
    }
    out.push(':');
    if let Some(value) = predicate.annotations.selectivity {
        out.push_str(&value.to_bits().to_string());
    }
    out.push(':');
    if let Some(value) = predicate.annotations.cost {
        out.push_str(&value.to_string());
    }
}

fn write_predicate_param(param: &PredicateParam, out: &mut impl IdentitySink) {
    push_ident(out, &param.name);
    out.push(':');
    if let Some(ty) = &param.ty {
        match ty {
            ParamType::Single(id) => push_ident(out, id),
            ParamType::Union(ids) => push_ids(out, ids),
        }
    }
    out.push(':');
    if let Some(quantifier) = &param.quantifier {
        match quantifier {
            ParamQuantifier::OneOrMore => out.push('+'),
            ParamQuantifier::ZeroOrMore => out.push('*'),
            ParamQuantifier::Range { min, max } => {
                out.push_str(&format!("{{{min},"));
                if let Some(max) = max {
                    out.push_str(&max.to_string());
                }
                out.push('}');
            },
        }
    }
}

fn write_connective(connective: &ConnectiveDecl, out: &mut impl IdentitySink) {
    out.push_str(connective.role.as_str());
    out.push('=');
    for keyword in &connective.keywords {
        out.push_str(keyword);
        out.push('|');
    }
}

fn write_theory(theory: &TheoryRegistration, out: &mut impl IdentitySink) {
    push_ident(out, &theory.name);
    out.push('=');
    push_tokens(out, &theory.theory_type);
    out.push(':');
    if let Some(types) = &theory.handled_types {
        push_ids(out, types);
    }
}

fn write_channels(channels: &ChannelConfig, out: &mut impl IdentitySink) {
    out.push_str("channels[");
    for channel in &channels.channel_categories {
        push_ident(out, &channel.category);
        out.push(';');
    }
    out.push_str("];joins[");
    for join in &channels.join_patterns {
        push_ident(out, &join.label);
        out.push('(');
        for param in &join.channel_params {
            push_ident(out, &param.param_name);
            out.push(':');
            push_ident(out, &param.category);
            out.push(',');
        }
        out.push(')');
        out.push(';');
    }
    out.push(']');
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::language::LanguageDef;

    #[test]
    fn framed_identity_distinguishes_equal_raw_concatenations() {
        let mut left = IdentityBuffer::new();
        left.push_str("ab");
        left.push_str("c");
        let mut right = IdentityBuffer::new();
        right.push_str("a");
        right.push_str("bc");

        assert_eq!(left.plain, right.plain);
        assert_ne!(
            left.fingerprint("collision-test", "test"),
            right.fingerprint("collision-test", "test")
        );
    }

    #[test]
    fn language_fingerprint_is_blake3_256_v2() {
        let language = syn::parse_str::<LanguageDef>(
            r#"
                name: FingerprintShape,
                types { Proc }
                terms { Zero . |- "0" : Proc ; }
            "#,
        )
        .expect("language");
        let fingerprint = language_definition_fingerprint(&language);
        let digest = fingerprint
            .strip_prefix("mettail-langdef-v2:")
            .expect("v2 prefix");
        assert_eq!(digest.len(), 64);
        assert!(digest.bytes().all(|byte| byte.is_ascii_hexdigit()));
    }

    #[test]
    fn object_noadmit_has_distinct_identity_without_changing_old_object_profile() {
        let admitted = syn::parse_str::<LanguageDef>(
            r#"name: AdmissionIdentity, types { Proc } terms { Zero . |- "0" : Proc; }"#,
        )
        .expect("historical object declaration");
        let admitted_again = syn::parse_str::<LanguageDef>(
            r#"name: AdmissionIdentity, types { Proc; } terms { Zero . |- "0" : Proc; }"#,
        )
        .expect("equivalent historical object declaration");
        let noadmit = syn::parse_str::<LanguageDef>(
            r#"name: AdmissionIdentity, types { noadmit Proc } terms { Zero . |- "0" : Proc; }"#,
        )
        .expect("object category without implicit variables");

        assert_eq!(
            language_definition_fingerprint(&admitted),
            language_definition_fingerprint(&admitted_again),
            "optional historical semicolon does not alter canonical identity"
        );
        assert_ne!(
            language_definition_fingerprint(&admitted),
            language_definition_fingerprint(&noadmit),
            "different variable admission changes the language identity"
        );
    }

    #[test]
    fn fingerprint_is_stable_for_equivalent_parse() {
        let src = r#"
            name: FingerprintSmoke,
            types { Proc }
            terms {
                AddInt . a:Int, b:Int |- a "+" b : Int ;
            }
        "#;
        let left = syn::parse_str::<LanguageDef>(src).expect("left parse");
        let right = syn::parse_str::<LanguageDef>(src).expect("right parse");

        assert_eq!(language_definition_fingerprint(&left), language_definition_fingerprint(&right));
    }

    #[test]
    fn fingerprint_commits_explicit_language_version() {
        let source = r#"
            name: FingerprintVersion,
            types { Proc }
            terms { Zero . |- "0" : Proc ; }
        "#;
        let unversioned = syn::parse_str::<LanguageDef>(source).expect("unversioned parse");
        let mut versioned = unversioned.clone();
        versioned.version = Some("1.4".to_owned());
        let mut next = versioned.clone();
        next.version = Some("1.5".to_owned());

        assert_ne!(
            language_definition_fingerprint(&unversioned),
            language_definition_fingerprint(&versioned)
        );
        assert_ne!(
            language_definition_fingerprint(&versioned),
            language_definition_fingerprint(&next)
        );
        let parsed =
            syn::parse_str::<LanguageDef>(&source.replace(
                "name: FingerprintVersion,",
                "name: FingerprintVersion, version: \"1.4\",",
            ))
            .expect("versioned parse");
        assert_eq!(
            language_definition_fingerprint(&versioned),
            language_definition_fingerprint(&parsed)
        );
    }

    #[test]
    fn fingerprint_changes_when_compiler_visible_rule_changes() {
        let left = syn::parse_str::<LanguageDef>(
            r#"
                name: FingerprintSmoke,
                types { Proc }
                terms { AddInt . a:Int, b:Int |- a "+" b : Int ; }
            "#,
        )
        .expect("left parse");
        let right = syn::parse_str::<LanguageDef>(
            r#"
                name: FingerprintSmoke,
                types { Proc }
                terms { SubInt . a:Int, b:Int |- a "-" b : Int ; }
            "#,
        )
        .expect("right parse");

        assert_ne!(language_definition_fingerprint(&left), language_definition_fingerprint(&right));
    }

    #[test]
    fn fingerprint_changes_when_mode_token_changes() {
        let left = syn::parse_str::<LanguageDef>(
            r#"
                name: FingerprintModes,
                types { Text; Root }
                tokens {
                    Start = "[a-z]+" : Text push(detail);
                    mode detail {
                        Tail = "[0-9]+" : Text pop;
                    }
                }
                terms { TextNode . t:Text |- t : Root ; }
            "#,
        )
        .expect("left parse");
        let right = syn::parse_str::<LanguageDef>(
            r#"
                name: FingerprintModes,
                types { Text; Root }
                tokens {
                    Start = "[a-z]+" : Text push(detail);
                    mode detail {
                        Tail = "[0-9a-f]+" : Text pop;
                    }
                }
                terms { TextNode . t:Text |- t : Root ; }
            "#,
        )
        .expect("right parse");

        assert_ne!(language_definition_fingerprint(&left), language_definition_fingerprint(&right));
    }

    #[test]
    fn fingerprint_changes_when_sync_or_tree_constraint_changes() {
        let left = syn::parse_str::<LanguageDef>(
            r#"
                name: FingerprintConstraints,
                types { Text; Root }
                tokens {
                    Start = "[a-z]+" : Text -> main;
                    sync {
                        align(main, aux) on "\n";
                        track(aux, main);
                    }
                    tree_invariants {
                        no_nested: forall children of Node { Leaf };
                    }
                }
                terms { TextNode . t:Text |- t : Root ; }
            "#,
        )
        .expect("left parse");
        let right = syn::parse_str::<LanguageDef>(
            r#"
                name: FingerprintConstraints,
                types { Text; Root }
                tokens {
                    Start = "[a-z]+" : Text -> main;
                    sync {
                        align(main, aux) on "\r\n";
                        track(aux, main);
                    }
                    tree_invariants {
                        no_nested: forall children of Node { Branch };
                    }
                }
                terms { TextNode . t:Text |- t : Root ; }
            "#,
        )
        .expect("right parse");

        assert_ne!(language_definition_fingerprint(&left), language_definition_fingerprint(&right));
    }
}

#[cfg(test)]
#[path = "../tests/support/identity_recursive_oracle.rs"]
mod recursive_oracle;
