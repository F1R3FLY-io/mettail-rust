//! Behavioral predicate AST.
//!
//! Phase 6 / F.0-sibling: moved from `mettail-runtime` to `mettail-prattail`
//! so the WPDS walker can produce predicates without crossing the
//! `prattail → runtime` cycle (runtime depends on prattail). The runtime
//! crate re-exports this module's types for backward compatibility.
//!
//! This is the runtime-friendly counterpart to
//! `mettail_ast::language::BehavioralPred`. Where the AST type uses
//! `syn::Ident` (because it lives in a proc-macro-consuming crate that
//! reads from `ParseStream`), this type uses `String` so it can be
//! stored in generated runtime enum variants and parsed at source time.
//!
//! ## Role at runtime
//!
//! `BehavioralPred` is a **passive carrier type** — no `evaluate()` method
//! and no thread-local snapshot of its own. The thread-local fact snapshot and
//! `evaluate_pred_with_bindings` live in `runtime/src/behavioral_pred.rs`
//! (the runtime crate re-exports these types).
//!
//! ## How the fragments are evaluated (post-P6)
//!
//! For **WPDA refinement guards** (`{x:Sort | pred}`), `wpda_codegen::refinement`
//! lowers the predicate to a call into the runtime evaluator:
//! - `RelationQuery` — `evaluate_pred_with_bindings` against the fact snapshot.
//! - `Quantified { ForAll | Exists, ... }` — `prattail::logict::QuantifiedFormula`
//!   + `evaluate_quantified`.
//! - `AcMatch` — `prattail::logict::multiset_partitions` (a structural/spatial
//!   match; in the OSLF split this is the *structural* leg).
//! - `And`, `Or`, `Not`, `Implies`, `Top` — Boolean combination over the above.
//!
//! For **Rho-backed guarded COMM**, the predicate is instead enforced host-side
//! at COMM time (RSpace structural matching, a Rholang `where` boolean guard, or
//! a host-routed `RhoNativeJoin`); the compile-time substrate classifies only.
//! (The legacy Ascent Datalog join-clause lowering was retired in P6.)

pub use mettail_grammar_core::{BehavioralPred, PredArg, QuantifiedDomain, Quantifier};

mod lifecycle;

// ═════════════════════════════════════════════════════════════════════════
// OSLF Phase 9 `.0`-inert: carrier → decider canonical lowering
// ═════════════════════════════════════════════════════════════════════════
//
// `BehavioralPred` (this module — the runtime CARRIER produced by the WPDA
// walker) and `crate::behavioral_algebra::BehavioralFormula` (the DECIDER, the
// `algebra_tower`-backed relational classifier) are two representations of the
// same behavioral-predicate concept. `to_behavioral_formula` is the
// PROVEN-CANONICAL bridge that lowers the carrier into the decider's RELATIONAL
// fragment so the decider's `decidability_tier()` can classify a carrier
// predicate directly.
//
// Parity-safety (the load-bearing fact): the lowering image is the relational
// fragment ONLY — it never emits a modal operator (`Diamond`/`BoxAll`/`Mu`/
// `Nu`/`Atom`/`FixVar`). Therefore every lowered formula's `decidability_tier()`
// is `T1` (`CompileTimeDecidable`, iff the carrier is exactly `Top`) or `T2`
// (`RuntimeDecidable`, for everything else that lowers) — NEVER `T3`. The
// structural `AcMatch` leg fails closed to `None` (it has no relational image),
// recursively, mirroring both the runtime evaluator's fail-closed `AcMatch` arm
// and the symbolic syn-twin's rejection of the structural leg.
//
// `.0`-inert: this is a foundation with NO live caller. The eval-path
// unification (routing `evaluate_pred_with_bindings` through the lowered
// decider) is a deferred increment; the runtime evaluator is UNTOUCHED.
pub trait BehavioralPredDecider {
    /// Lower this runtime carrier predicate into the decider's relational
    /// fragment (`crate::behavioral_algebra::BehavioralFormula`).
    ///
    /// Returns `None` iff the predicate contains an `AcMatch` anywhere (the
    /// structural leg has no relational image — fail closed, mirroring the
    /// runtime evaluator's `AcMatch ⇒ false` arm). Every `Some(_)` image is in
    /// the **relational** fragment, so its `decidability_tier()` is `T1`/`T2`,
    /// never `T3` (the parity-safe invariant).
    ///
    /// Mapping (each arm preserves the runtime evaluator's semantics in
    /// `runtime/src/behavioral_pred.rs::eval_pred`):
    /// - `RelationQuery { negated: false }` → `Relation` (H1 base case).
    /// - `RelationQuery { negated: true }`  → `Not(Relation)` (H1: the
    ///   `negated` flag becomes an outer `Not` wrapper — exactly the
    ///   evaluator's `if *negated { !hit }`).
    /// - `Quantified { ForAll, .. }` → `Forall`; `{ Exists, .. }` → `Exists`
    ///   (H2: domain mapped by `QuantifiedDomain::to_qdomain`).
    /// - `And`/`Or`/`Not` map homomorphically.
    /// - `Implies(a, b)` → `Or(Not(a), b)` (H4: reject-safe De Morgan
    ///   `a → b ≡ ¬a ∨ b`, matching the evaluator's `!eval(a) || eval(b)`).
    /// - `Top` → `BehavioralFormula::Top` (H5: the algebra's own ⊤, NOT a
    ///   `"true"`/`"__top__"` relation atom — the syn-twin's
    ///   relation-encoding divergence is deliberately NOT copied).
    /// - `AcMatch { .. }` → `None` (H6: structural leg, fail closed).
    fn to_behavioral_formula(&self) -> Option<crate::behavioral_algebra::BehavioralFormula>;

    /// The decidability tier of this carrier predicate, read off its lowered
    /// decider image. `None` exactly when `to_behavioral_formula` is `None`
    /// (an `AcMatch` is present). Always `Some(T1)` (iff `Top`) or `Some(T2)` —
    /// never `Some(T3)` (the lowering never produces a modal formula).
    fn behavioral_tier(&self) -> Option<crate::symbolic::DecidabilityTier>;
}

impl BehavioralPredDecider for BehavioralPred {
    fn to_behavioral_formula(&self) -> Option<crate::behavioral_algebra::BehavioralFormula> {
        lifecycle::to_behavioral_formula(self)
    }

    fn behavioral_tier(&self) -> Option<crate::symbolic::DecidabilityTier> {
        self.to_behavioral_formula().map(|f| f.decidability_tier())
    }
}

/// Lower a carrier argument into a decider `Arg`.
///
/// H3: an `IntLit(n)` renders as `Arg::Lit(n.to_string())` — the SAME
/// decimal rendering the runtime evaluator uses (`PredArg::IntLit(n) =>
/// n.to_string()` in `eval_pred`), so a lowered literal atom resolves to
/// the identical tuple string the evaluator would match.
fn to_arg(arg: &PredArg) -> crate::behavioral_algebra::Arg {
    use crate::behavioral_algebra::Arg;
    match arg {
        PredArg::Var(v) => Arg::Var(v.clone()),
        PredArg::IntLit(n) => Arg::Lit(n.to_string()),
        PredArg::StringLit(s) => Arg::Lit(s.clone()),
    }
}

/// Lower a carrier quantifier domain into the closest FAITHFUL decider
/// `QDomain`. `None` (an inferred domain) maps to `QDomain::Active`.
///
/// HAZARD H2 — eval-level domain gaps (NOT relied on for the tier, which is
/// shape-only; these are deferred to the eval-path unification increment):
/// - `Named(rel)` → `RelationColumn(rel, 0)`. The runtime evaluator's
///   `Named` enumerates column 0 of `rel` (`relation_first_column`), so
///   `RelationColumn(rel, 0)` is the FAITHFUL map — NOT `Active`.
/// - `Enumerated(args)` → `Values(args rendered to strings)`. The runtime
///   evaluator LATE-BINDS each element against the live env
///   (`resolve_arg`); at lowering time there is no env, so a `Var(v)`
///   element is rendered as its name `v`. For ground (literal) enumerations
///   this is exact; for variable elements it is an over-approximation of the
///   eval-time value set. GAP: late binding is not reproduced here.
/// - `Bounded(k)` → `Bounded(Box::new(Active), k)`. The runtime evaluator
///   INFERS the inner set from the body's relation occurrences
///   (`infer_domain_values`) then truncates to `k`; the decider has no body-
///   inference, so the inner domain is approximated by `Active` (the active
///   domain of the fact base) before the same `k` truncation. GAP: the
///   inferred inner set is approximated by `Active`.
/// - `None` → `Active`. The runtime evaluator infers the set from the body;
///   the decider approximates by the active domain. GAP: same as `Bounded`.
fn to_qdomain(domain: Option<&QuantifiedDomain>) -> crate::behavioral_algebra::QDomain {
    use crate::behavioral_algebra::QDomain;
    match domain {
        Some(QuantifiedDomain::Named(rel)) => QDomain::RelationColumn(rel.clone(), 0),
        Some(QuantifiedDomain::Enumerated(args)) => {
            QDomain::Values(args.iter().map(to_qdomain_value).collect())
        },
        Some(QuantifiedDomain::Bounded(k)) => QDomain::Bounded(Box::new(QDomain::Active), *k),
        None => QDomain::Active,
    }
}

/// Render an enumerated-domain element to its decider domain-value string.
/// Ground literals render exactly as the runtime evaluator's `resolve_arg`
/// would with an empty env; a `Var(v)` renders as its name `v` (the
/// late-binding gap documented in `QuantifiedDomain::to_qdomain` HAZARD H2).
fn to_qdomain_value(arg: &PredArg) -> String {
    match arg {
        PredArg::Var(v) => v.clone(),
        PredArg::IntLit(n) => n.to_string(),
        PredArg::StringLit(s) => s.clone(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn relation_query_display_roundtrip() {
        let p = BehavioralPred::RelationQuery {
            relation_name: "halts".to_string(),
            args: vec![PredArg::Var("x".to_string())],
            negated: false,
        };
        assert_eq!(p.to_string(), "halts(x)");
    }

    #[test]
    fn substitute_var_preserves_other_vars() {
        let p = BehavioralPred::RelationQuery {
            relation_name: "rel".to_string(),
            args: vec![PredArg::Var("x".to_string()), PredArg::Var("y".to_string())],
            negated: false,
        };
        let p2 = p.substitute_var("x", "z");
        match &p2 {
            BehavioralPred::RelationQuery { args, .. } => {
                assert!(matches!(&args[0], PredArg::Var(v) if v == "z"));
                assert!(matches!(&args[1], PredArg::Var(v) if v == "y"));
            },
            _ => panic!(),
        }
    }

    #[test]
    fn free_vars_excludes_quantified_var() {
        let p = BehavioralPred::Quantified {
            quantifier: Quantifier::ForAll,
            var: "y".to_string(),
            domain: None,
            body: Box::new(BehavioralPred::RelationQuery {
                relation_name: "safe".to_string(),
                args: vec![PredArg::Var("y".to_string()), PredArg::Var("z".to_string())],
                negated: false,
            }),
        };
        let fvs = p.free_vars();
        assert!(fvs.contains("z"));
        assert!(!fvs.contains("y"));
    }
}
