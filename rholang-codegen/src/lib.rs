//! # mettail-rho-codegen — COMPILE-TIME GSLT → Rholang VM lowering
//!
//! MeTTaIL is the COMPILER; f1r3node-rust's Rho machine is the parallel RUNTIME.
//! This crate lowers a MeTTaIL `LanguageDef` into a **parallel-optimized Rholang
//! VM**. The `LanguageDef` is the structured value produced by the `language!`
//! macro expansion; reader-facing display strings and pretty-printed examples
//! are never parsed back into compiler input. The lowering emits two
//! artifacts:
//!  1. reduction rules as `Par` contracts (the COMM family),
//!  2. native `Vec<Definition>` system processes (HOL `fold`/`step`).
//! The separate `rholang-adapter` crate implements the resource-analysis
//! trait over a lowered `Par`. This code generator does not wire that trait
//! into offered-funded admission.
//!
//! Rule classification drives the lowering: COMM/interaction → RSpace
//! produce/consume; structural/congruence → par-context (`eval_par` — the AMBIENT
//! structural rule, emit `Par`, never fork); HOL `fold`/`step` → native
//! `Definition` handler; equations → compile-time e-graph; injection/cast → `Par`
//! wrapper. The e-graph / WTA / decision-tree remain **compile-time analyses**
//! that GENERATE indexing + ordering + recognition plugging into f1r3node's
//! existing matcher/join/lock/`check_commit` — speed + parallelism without
//! forking the runtime.
//!
//! ## Dependency direction
//! This crate depends on f1r3node-rust's core libraries. Those libraries do
//! not depend on this crate. `BridgeInertness.v` models that intended boundary;
//! it does not verify the current Cargo graph or a live funding call.
//!
//! ## Status
//! Integrated scalar lowering plus Rho-default backend planning.
//! `lower_language_def` emits normalized Rholang AST (`rhoapi::Par`) for the
//! supported native scalar subset, records every unsupported rule as an explicit
//! rejection, and keeps Rholang-looking text only as a reader/debug annotation.
//! `plan_rho_default_backend` then ties that lowering to exact coverage,
//! artifact-validation, and deadlock gates before returning the concrete backend
//! plan. Generic call-by-need admission is bounded
//! by explicit lookahead and heap budgets, and the memoized-thunk slice keeps a
//! verified contract/state/memo topology while `CallByNeedThunkSpec`
//! parameterizes generated-language values, evaluation markers, and observation
//! channels. The builder emits a normalized `rhoapi::Par` `RhoProgram` with a
//! call-by-need validation profile, then wraps it in `CallByNeedThunkPlan` after
//! budget admission and validation before runtime execution. The
//! totality-or-explicit-rejection proof is
//! `formal/rocq/rho_bridge/theories/RhoLoweringTotalOrRejects.v`; the flip-gate
//! proof is `formal/rocq/rho_bridge/theories/RhoBackendFlipGate.v`.

#![forbid(unsafe_code)]

/// Stable Rho AST ABI tag for rholang bag payloads.
///
/// Rholang has native list, tuple, set, and map bodies, but no native multiset
/// expression body. MeTTaIL/rholang bags therefore lower as a tagged list:
/// `[private_tag, [[value, count], ...]]`, where `private_tag` is constructed
/// by F1r3node's `GPrivateBuilder::new_par_from_string(RHOLANG_BAG_ABI_TAG)`.
/// The tag is not raw UTF-8 bytes; it must match the host private-name builder
/// so codegen and runtime observation decode the same nominal bag ABI.
pub const RHOLANG_BAG_ABI_TAG: &str = "mettail.rholang.bag.v1";

/// Stable Rho AST ABI prefix identifying a reflected constructor term.
///
/// A base rewrite's RHS constructor (and any ground σ argument) reflects to a
/// tagged list `EList[GPrivate("mettail.term.{fingerprint}.{label}"), children…]`
/// (see [`rho_net_lower::reflect_ground_term_par`] and the internal
/// `reflect_term_par`). The unforgeable `GPrivate` head carries this prefix so a
/// reflected term is collision-free with any user `GString` data and with the
/// rholang bag ABI ([`RHOLANG_BAG_ABI_TAG`]). Both the codegen tag builder and
/// the runtime decoder key on this single constant so the ABI cannot drift.
pub const REFLECTED_TERM_ABI_PREFIX: &str = "mettail.term.";

/// Reconstruct a generated language's exact macro-time augmented `LanguageDef`
/// from its `LanguageMetadata::definition_source()`.
///
/// A signature-identical wrapper over
/// [`mettail_ast::auto_inject::reconstruct_language_def`] (formerly a bare
/// re-export) so backend-planning callers can rebuild the real augmented
/// definition (composition + auto-injection) that a generated language's
/// `definition_fingerprint()` was computed over — instead of
/// fingerprint-spoofing fragment shims. See the `mettail_ast` function for
/// exactness scope. The wrapper's ONLY addition is the E-3 Stage-0
/// [`pipeline_spans`] `Reconstruct` span (a no-op unless the calling thread
/// has an active collection window), so every crate-routed reconstruction —
/// notably [`rho_net_cache::CompiledInRhoArtifacts`]'s derivation — is
/// phase-attributable.
pub fn reconstruct_language_def(
    raw_source: &str,
) -> syn::Result<mettail_ast::language::LanguageDef> {
    let _reconstruct_span = pipeline_spans::phase_span(pipeline_spans::PipelinePhase::Reconstruct);
    mettail_ast::auto_inject::reconstruct_language_def(raw_source)
}

pub mod ast;
pub mod backend;
pub mod dataflow;
pub mod deadlock;
mod dynamic_admission;
mod dynamic_reflection;
pub mod flip;
/// Guard CLOSEDNESS — the two pure `Par` predicates (`is_binder_closed`, `all_operands_ground`)
/// that gate compile-time guard discharge. They live here, at the bottom of the one-way crate
/// graph, so both the guard-CONSTRUCTING sites in this crate and the discharge DECISION in
/// `mettail_rholang_runtime::guard_discharge` share one implementation.
pub mod guard_closure;
pub mod guard_quality;
pub mod invocation;
pub mod lower;
/// A-S3: the registered native-handler contract seam — reserved system-process bands
/// (held-fold + native, the single enumeration point), the [`NativeHandlerSpec`] the
/// generated report-free match body records, and its thread-local pending registry.
pub mod native_handler;
/// A-S5.8: constant-size native shift-by-k ABI plus the stack-safe single-pass reflected-`Par`
/// PDA used by the runtime system process.
pub mod native_shift;
pub mod need;
/// E-3 Stage-0: SELF-time span instrumentation of the six-phase in-Rho compilation
/// pipeline (thread-local span stack; collection off by default). The phases re-enter
/// each other (EM-4), so naive per-phase wall timers double-count — see the module docs.
pub mod pipeline_spans;
mod reflected_codec;
pub mod rho_net;
pub mod rho_net_automaton;
pub mod rho_net_cache;
/// FLT Phase 3: canonical cross-language installation metadata shared by the
/// generated drive and substitution machines.
pub mod rho_net_coinstall;
/// A-S5.2 (leg v): the generated in-Rho self-re-spreading QUIESCENCE DRIVER — the
/// persistent `^drive` receiver family (PS value carrier), its admission surface
/// ([`DRIVE_OPT_IN`] / [`DriveAdmission`] / [`drive_admissible`]), the drive-seed
/// invocation helpers, and the E-1 scion seam.
pub mod rho_net_drive;
/// A-S5.8: the in-Rho `^float` receiver family — the per-iteration binder-float
/// canonicalizer for float-bearing languages (the dispatcher, the equation-derived
/// `^float-hoist:{C}` / `^float-merge:{op}` satellites, the shared `^shift`/`^cmp`
/// install, and the [`language_is_float_bearing`] gate).
pub mod rho_net_float;
/// FLT (Foreign Language Term) Phase 2: the PUBLIC reflector API — the syntax-independent hinge
/// that GENERATES the hand-built marked-`Par` FLT shapes (pattern + construction + runtime-Peano
/// binder reflectors) from a guest [`rho_net_lower::GroundTerm`] template with `^free(name)` holes,
/// reusing the landed reflected-term ABI (no new reduction machinery).
pub mod rho_net_flt;
/// E-3 T-E6B (BENCHMARK-ONLY, quarantined): the pathmap-0.2.2-backed
/// construction-side fragment store (pgmcp experiment 146 H4v2; EM-8 BINDING:
/// a newtype over `Arc<Fragment>` with a content-hash-equality `Lattice`;
/// fragments syn-free) plus the `HashMap` twin arm and the deterministic
/// retained-bytes/invalidation accounting — compiled ONLY under the
/// `bench-fragment-store` feature (user decision D3: bench-only extension
/// surface). The `--mode e6b` harness + this module's tests are its only
/// consumers; a default build carries no trace of the module or its
/// `pathmap` dependency.
#[cfg(feature = "bench-fragment-store")]
pub mod rho_net_fragment_store;
/// E-3 T-INCR: incremental single-rewrite append over the memoized in-Rho
/// artifacts — the EM-3 fragment-parse/splice seam consumer, the EM-2
/// auto-inject ordering repair, and the EM-4b per-rule ruleset bypass, with
/// fail-closed [`IncrementalUnsupported`] → full re-derive fallback for every
/// non-admitted family. BENCH-ONLY extension surface (user decision D3): the
/// E-3 harness + the equivalence gate are its only consumers.
pub mod rho_net_incremental;
/// Prefix-free, fixed-width subject-position identities shared by the spread,
/// positional automaton, contextual locator, and AC carriers.  The compact
/// index replaces repeated absolute `/op.index` paths while retaining a
/// collision-free, fingerprint-scoped channel ABI.
pub(crate) mod rho_net_location;
pub mod rho_net_lower;
/// Pattern-guard matcher engines. The persistent root PDA is production code;
/// the unshared Appendix-A oracle remains exported only to benchmark builds.
mod rho_net_pattern_guard;
pub mod rho_net_ruleset;
pub mod rho_net_subst_trs;
pub mod system_process_band;
pub mod validate;
pub use ast::{RhoAstBuildError, RhoAstLiteral, RhoAstSend};
pub use backend::{
    audit_rho_default_backend, classify_rejected_rules, collect_guard_obligations,
    plan_rho_default_backend, suggest_rejected_rule_dispositions, RhoCoverageEvidence,
    RhoDefaultBackendAudit, RhoDefaultBackendPlan, RhoDefaultBackendPlanError,
    RhoDefaultBackendRequirements, RhoGuardCoverageEvidence, RhoGuardDisposition,
    RhoGuardDispositionDiagnostic, RhoGuardDispositionKind, RhoGuardObligation,
    RhoGuardObligationKind, RhoRejectedRuleClassification, RhoRejectedRuleClassificationReason,
    RhoRejectedRuleDisposition, RhoRejectedRuleDispositionDiagnostic,
    RhoRejectedRuleDispositionKind,
};
pub use dataflow::{
    build_dataflow_call_par, RhoDataflowChild, RhoDataflowError, RhoDataflowNode,
    RhoFoldDataflowDisposition, RhoFoldDataflowInvocation, RhoFoldDataflowPredicateBlock,
};
pub use deadlock::{
    analyze_channel_deadlocks, ChannelDeadlockDiagnostic, ChannelDeadlockReport, ChannelNetwork,
    ContractFlow,
};
pub use dynamic_admission::{
    DynamicAdmissionCompileError, DynamicAdmissionDecision, DynamicAdmissionUnknown,
    DynamicSyntaxAdmission,
};
pub use dynamic_reflection::{
    dynamic_syntax_to_ground_term, dynamic_syntax_to_ground_term_with_binders,
    dynamic_syntax_to_ground_term_with_budget, dynamic_syntax_to_ground_term_with_slots,
    dynamic_template_hole_categories, dynamic_template_hole_categories_with_budget, BinderCharge,
    BinderScope, BinderTable, DynamicNativeRef, DynamicReflectionError, BINDER_LABEL,
    BOUND_VARIABLE_LABEL,
};
pub use flip::{decide_rho_flip, RhoFlipBlocker, RhoFlipDecision, RhoFlipGates};
pub use guard_closure::{all_operands_ground, is_binder_closed};
pub use invocation::{
    plan_scalar_invocations, RhoScalarContractInvocation, RhoScalarInvocationOperand,
    RhoScalarInvocationPlan, RhoScalarInvocationPlanError,
};
pub use lower::{
    lower_language_def, RhoArtifactKind, RhoAstProgram, RhoAstValidationProfile, RhoLowering,
    RhoProgram, RhoScalarContractAbi, RhoScalarContractShape, RhoScalarType,
};
/// E-3 T-INCR (EM-3): the fragment-parse + source-splice seam, re-exported from
/// `mettail_ast` so the bench harness reaches the extension surface through this
/// crate alone (no direct ast dependency in the `bench-e3-construction` feature).
pub use mettail_ast::language::{parse_rewrite_fragment, splice_rewrite_into_source};
pub use mettail_ast::types::CollectionType;
pub use native_handler::{
    clear_pending_native_handler_specs, native_contract_body_ref, native_contract_channel,
    native_handler_urn, record_pending_native_handler_specs, take_pending_native_handler_specs,
    NativeHandlerEvaluator, NativeHandlerSpec,
};
pub use native_shift::{
    clear_pending_native_shift_specs, decode_native_shift_amount, native_shift_amount_par,
    native_shift_body_ref, native_shift_call_par, native_shift_channel, native_shift_urn,
    record_pending_native_shift_spec, shift_reflected_par_by, take_pending_native_shift_specs,
    NativeShiftError, NativeShiftSpec,
};
pub use need::{
    admit_call_by_need_force, build_call_by_need_thunk_ast, build_call_by_need_thunk_ast_from_spec,
    build_call_by_need_thunk_program, build_call_by_need_thunk_program_from_spec,
    plan_call_by_need_thunk, plan_call_by_need_thunk_with_spec, CallByNeedAdmission,
    CallByNeedBudget, CallByNeedBudgetBlocker, CallByNeedForce, CallByNeedForceAdmissionRecord,
    CallByNeedInitialState, CallByNeedThunkAst, CallByNeedThunkPlan, CallByNeedThunkPlanError,
    CallByNeedThunkSpec, CallByNeedThunkSpecError,
};
#[cfg(feature = "charge-trace")]
pub use reflected_codec::charge_trace;
pub use reflected_codec::{
    decode_dynamic_native_label, encode_dynamic_native_label, ReflectedCodecBudget,
    ReflectedPositionalContext, ReflectedPositionalHead, ReflectedStoredField,
};
pub use rho_net::{
    rescope_channel_fingerprint, scoped_channel_name, RhoNetChannel, RhoNetChannelKind,
    RhoNetProgram, RhoNetRhsTemplate, RhoNetRule, RhoNetRuleKind, RhoNetSemanticPredicate,
    RhoNetSemanticPredicateQuality, RhoNetValidationError,
};
pub use rho_net_automaton::{
    automaton_receiver_network_par, multi_pattern_receiver_network_par,
    multi_pattern_receiver_networks_at_rule_roots_par, AutomatonAcceptTarget, AutomatonUnsupported,
};
pub use rho_net_cache::{cached_in_rho_artifacts, CompiledInRhoArtifacts};
pub use rho_net_coinstall::{CoInstallLanguageShape, CoInstallManifest, CoInstallManifestError};
pub use rho_net_drive::{
    drive_admissible, drive_err_channel, drive_fired_channel, drive_fuel_channel,
    rho_net_drive_call_par, rho_net_drive_call_par_with_fuel, rho_net_drive_float_call_par,
    rho_net_drive_float_call_par_with_fuel, rho_net_drive_float_invocation,
    rho_net_drive_invocation, DriveAdmission, DriveCheck, DriveFrame, DriveRedexArm,
    FiringEmission, RhoNetDriveInvocation, RhoNetDriveStrategy, ScionPolicy, DRIVE_DEFAULT_FUEL,
    DRIVE_OPT_IN,
};
pub use rho_net_float::language_is_float_bearing;
pub use rho_net_flt::{
    bound_var_par, flt_normalize_hole_names, flt_receive_par, peano_par, reflect_flt_construction,
    reflect_flt_pattern, shift_fill_for_depth, EmptyFltResolver, FltHole, FltPatternReflection,
    FltReflect, FltReflectError, FltRegistry, FltResolve,
};
pub use rho_net_incremental::{
    extend_in_rho_artifacts, IncrementalExtendOutcome, IncrementalUnsupported,
};
pub use rho_net_lower::{
    ac_bag_pattern, ac_carrier_channel, ac_collection_pattern, ac_contract_call,
    ac_element_slot_count, ac_map_pattern, ac_match_call_par, ac_rule_receiver,
    ac_set_correlation_condition, ac_set_element_pattern, ac_set_paired_receiver_par,
    ac_set_pattern, ac_sigma_receiver_par, ac_sigma_receiver_par_with_condition, ac_soup_channel,
    collapse_capture_location, collapse_chain_location, comm_contract_call, comm_rule_receiver,
    congruence_only_premises, contextual_contract_call, contextual_hole_bridge_par,
    contextual_join_receiver_par, contextual_premise_hole_channel,
    equations_boundary_canonicalizable, float_satellite_table, ground_marker_tag_par,
    instantiate_ac_reconstruct_template, is_ground_marker_par, is_marked_object_label,
    is_nested_structural_ac_rewrite, language_has_float_handler, native_locate_bridge_par,
    native_locate_contract_bridge_par, nested_structural_ac_match_call_par,
    nested_structural_ac_rule_receiver, par_carries_ground_marker, reconstruct_contractum,
    reflect_ground_term_par, rho_net_ac_injection_sites, rho_net_ac_match_entries,
    rho_net_comm_injection_sites, rho_net_contextual_injection_sites,
    rho_net_contextual_match_entries, rho_net_injection_sites, rho_net_native_fold_injection_sites,
    rho_net_native_injection_sites, rho_net_native_match_entries,
    rho_net_nested_structural_ac_injection_sites, rho_net_nested_structural_ac_match_entries,
    rho_net_structural_ac_injection_sites, rho_net_structural_ac_match_entries,
    rho_net_subst_injection_sites, spread_child_location, spread_root_location, spread_term_par,
    structural_ac_contract_call, structural_ac_match_call_par, structural_ac_rule_receiver,
    term_contract_call, AcReconstructTemplate, FloatSatelliteTable, GroundTerm,
    RhoNetAcInjectionSite, RhoNetAcMatchEntry, RhoNetCommInjectionSite,
    RhoNetContextualInjectionSite, RhoNetContextualMatchEntry, RhoNetInjectionInvocation,
    RhoNetInjectionSite, RhoNetInstallError, RhoNetLowered, RhoNetLoweredRule, RhoNetLoweringError,
    RhoNetNativeInjectionSite, RhoNetNativeMatchEntry, RhoNetNestedStructuralAcInjectionSite,
    RhoNetNestedStructuralAcMatchEntry, RhoNetStructuralAcInjectionSite,
    RhoNetStructuralAcMatchEntry, RhoNetSubstInjectionSite, UnsupportedFamily,
    BOUND_VAR_REFLECT_LABEL, CMP_RESERVED_LABEL, FREE_VAR_REFLECT_LABEL, GROUND_MARK_REFLECT_LABEL,
    IDENT_TEXT_REFLECT_LABEL, LAMBDA_REFLECT_LABEL, MULTILAMBDA_REFLECT_LABEL,
    NONGROUND_MARK_REFLECT_LABEL, PEANO_SUCC_REFLECT_LABEL, PEANO_ZERO_REFLECT_LABEL,
    PRED_RESERVED_LABEL, SB_RESERVED_LABEL, SHB_RESERVED_LABEL, SHIFTK_RESERVED_LABEL,
    SHIFT_RESERVED_LABEL, SUBST_RESERVED_LABEL,
};
pub use rho_net_lower::{
    all_reserved_reflect_labels, parse_reflected_tag, reflected_tag_string,
    reserved_labels_outside_the_namespace, DRIVE_AC_RESERVED_LABEL, DRIVE_ERR_RESERVED_LABEL,
    DRIVE_FUEL_RESERVED_LABEL, DRIVE_RESERVED_LABEL, FIRED_RESERVED_LABEL,
    FLOAT_HOIST_RESERVED_LABEL, FLOAT_MERGE_RESERVED_LABEL, FLOAT_RESERVED_LABEL,
};
#[cfg(feature = "bench-naive-baseline")]
pub use rho_net_pattern_guard::{
    naive_kt_contextual_match_call_par, naive_kt_entry_receiver_par, naive_kt_match_call_par,
    naive_kt_selfdriving_call_par, respread_reserved_labels, NaiveGuardEncoding,
    NaiveKtContextualUnsupported, NaiveKtUnsupported,
};
pub use rho_net_pattern_guard::{
    persistent_root_drive_certificate, persistent_root_drive_invocation,
    PersistentRootDriveCertificate, RESPREAD_ERR_RESERVED_LABEL, RESPREAD_RESERVED_LABEL,
    RESPREAD_ROOT_RESERVED_LABEL,
};
pub use rho_net_ruleset::{
    compile_in_rho_matching_ruleset, contextual_match_call_par, convert_lhs_pattern,
    in_rho_match_all_sites_call_par, in_rho_match_call_par, in_rho_match_gate_reject,
    in_rho_static_gate, located_native_site_count, located_native_site_count_for,
    reconstruct_redex_subject, rule_lhs_root_constructor, rule_lhs_root_constructors,
    ruleset_all_entries_flat, DeferReason, DeferredRewrite, InRhoMatchingRuleset, NativeDispatch,
    PatternConvertReject,
};
pub use rho_net_subst_trs::{
    reserved_subst_trs_labels, subst_seed_receiver_par, subst_seed_send_par, subst_trs_program_par,
};
pub use system_process_band::{
    check_body_refs_pairwise_distinct, fingerprint_digest, BandAllocationError, SystemProcessBand,
    HELD_FOLD_BAND, LANGUAGE_FLT_CONSTRUCT_BAND, LANGUAGE_FLT_PATTERN_BAND, LANGUAGE_INSTALL_BAND,
    LANGUAGE_PARSE_BAND, LANGUAGE_SEMANTIC_BAND, LOOKAHEAD_BAND, MTL_FOLD_CHANNEL_TAG,
    MTL_LANGUAGE_FLT_CONSTRUCT_CHANNEL_TAG, MTL_LANGUAGE_FLT_PATTERN_CHANNEL_TAG,
    MTL_LANGUAGE_INSTALL_CHANNEL_TAG, MTL_LANGUAGE_PARSE_CHANNEL_TAG,
    MTL_LANGUAGE_SEMANTIC_CHANNEL_TAG, MTL_LOOKAHEAD_CHANNEL_TAG, MTL_NATIVE_CHANNEL_TAG,
    MTL_NATIVE_SHIFT_CHANNEL_TAG, MTL_THEOREM_CHANNEL_TAG, NATIVE_HANDLER_BAND, NATIVE_SHIFT_BAND,
    THEOREM_CHANNEL_BAND,
};
pub use validate::{
    validate_rho_program, RhoValidationError, ValidatedRhoAstProgram, ValidatedRhoProgram,
};

#[cfg(test)]
mod tests {
    use super::*;
    use mettail_ast::language::LanguageDef;
    use models::rhoapi::expr::ExprInstance;
    use models::rhoapi::var::VarInstance;
    use models::rhoapi::Par;

    // The calculator's scalar-operator fragment, by its real rule names. Body-less
    // (the lowering keys on the concrete-syntax operator + operand types, not the
    // `![…]` eval body), so this parses by `syn::parse_str` without validation.
    // First block = Rholang-native scalar ops (lower to contracts); last block =
    // out-of-subset (`^`/`bitand` have no Rholang op; `!` is postfix;
    // `AddFloat`/`AddBigInt` have non-native operands) and MUST be rejected,
    // never silently dropped.
    const CALC_SCALAR_FRAGMENT: &str = r#"
        name: CalcScalarFrag,
        types {
            Proc
            ![i32] as Int
            ![bool] as Bool
            ![str] as Str
            ![f64] as Float
            ![mettail_runtime::CanonicalBigInt] as BigInt
        }
        terms {
            AddInt . a:Int, b:Int |- a "+" b : Int ;
            SubInt . a:Int, b:Int |- a "-" b : Int ;
            MulInt . a:Int, b:Int |- a "*" b : Int ;
            DivInt . a:Int, b:Int |- a "/" b : Int ;
            ModInt . a:Int, b:Int |- a "%" b : Int ;
            Neg . a:Int |- "-" a : Int ;
            EqInt . a:Int, b:Int |- a "==" b : Bool ;
            NeInt . a:Int, b:Int |- a "!=" b : Bool ;
            LtInt . a:Int, b:Int |- a "<" b : Bool ;
            GtInt . a:Int, b:Int |- a ">" b : Bool ;
            LtEqInt . a:Int, b:Int |- a "<=" b : Bool ;
            GtEqInt . a:Int, b:Int |- a ">=" b : Bool ;
            EqBool . a:Bool, b:Bool |- a "==" b : Bool ;
            NeBool . a:Bool, b:Bool |- a "!=" b : Bool ;
            LtBool . a:Bool, b:Bool |- a "<" b : Bool ;
            GtBool . a:Bool, b:Bool |- a ">" b : Bool ;
            LtEqBool . a:Bool, b:Bool |- a "<=" b : Bool ;
            GtEqBool . a:Bool, b:Bool |- a ">=" b : Bool ;
            EqStr . a:Str, b:Str |- a "==" b : Bool ;
            NeStr . a:Str, b:Str |- a "!=" b : Bool ;
            LtStr . a:Str, b:Str |- a "<" b : Bool ;
            GtStr . a:Str, b:Str |- a ">" b : Bool ;
            LtEqStr . a:Str, b:Str |- a "<=" b : Bool ;
            GtEqStr . a:Str, b:Str |- a ">=" b : Bool ;
            And . a:Bool, b:Bool |- a "and" b : Bool ;
            Or . a:Bool, b:Bool |- a "or" b : Bool ;
            Not . a:Bool |- "not" a : Bool ;
            Concat . a:Str, b:Str |- a "++" b : Str ;
            AddStr . a:Str, b:Str |- a "+" b : Str ;
            PowInt . a:Int, b:Int |- a "^" b : Int ;
            BitAndInt . a:Int, b:Int |- a "bitand" b : Int ;
            Fact . a:Int |- a "!" : Int ;
            AddFloat . a:Float, b:Float |- a "+" b : Float ;
            AddBigInt . a:BigInt, b:BigInt |- a "+" b : BigInt ;
        }
    "#;

    const RENAMED_NATIVE_SCALAR_FRAGMENT: &str = r#"
        name: RenamedScalarFrag,
        types {
            ![i32] as Number
            ![bool] as Truth
            ![str] as Text
        }
        terms {
            AddNumber . a:Number, b:Number |- a "+" b : Number ;
            EqNumber . a:Number, b:Number |- a "==" b : Truth ;
            AndTruth . a:Truth, b:Truth |- a "and" b : Truth ;
            AddText . a:Text, b:Text |- a "+" b : Text ;
        }
    "#;

    const SCALAR_NAMED_STRUCTURAL_FRAGMENT: &str = r#"
        name: ScalarNamedStructuralFrag,
        types {
            Int
            Bool
            Str
        }
        terms {
            AddInt . a:Int, b:Int |- a "+" b : Int ;
            AndBool . a:Bool, b:Bool |- a "and" b : Bool ;
            AddStr . a:Str, b:Str |- a "+" b : Str ;
        }
    "#;

    fn parse_fragment() -> LanguageDef {
        syn::parse_str::<LanguageDef>(CALC_SCALAR_FRAGMENT)
            .expect("calculator scalar fragment must parse as a LanguageDef")
    }

    fn binary_abi(
        label: &str,
        left: RhoScalarType,
        right: RhoScalarType,
        result: RhoScalarType,
    ) -> RhoScalarContractAbi {
        RhoScalarContractAbi {
            rule_label: label.to_string(),
            shape: RhoScalarContractShape::BinaryInfix { left, right, result },
        }
    }

    fn unary_abi(
        label: &str,
        argument: RhoScalarType,
        result: RhoScalarType,
    ) -> RhoScalarContractAbi {
        RhoScalarContractAbi {
            rule_label: label.to_string(),
            shape: RhoScalarContractShape::UnaryPrefix { argument, result },
        }
    }

    fn gstring(par: &Par) -> Option<&str> {
        match par.exprs.as_slice() {
            [expr] => match expr.expr_instance.as_ref()? {
                ExprInstance::GString(s) => Some(s.as_str()),
                _ => None,
            },
            _ => None,
        }
    }

    fn bound_index(par: &Par) -> Option<i32> {
        match par.exprs.as_slice() {
            [expr] => match expr.expr_instance.as_ref()? {
                ExprInstance::EVarBody(var) => match var.v.as_ref()?.var_instance.as_ref()? {
                    VarInstance::BoundVar(index) => Some(*index),
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        }
    }

    #[test]
    fn lowers_supported_scalar_ops_and_rejects_the_rest() {
        let def = parse_fragment();
        let out = lower_language_def(&def);
        assert_eq!(
            out.lowered,
            vec![
                "AddInt", "SubInt", "MulInt", "DivInt", "ModInt", "Neg", "EqInt", "NeInt", "LtInt",
                "GtInt", "LtEqInt", "GtEqInt", "EqBool", "NeBool", "LtBool", "GtBool", "LtEqBool",
                "GtEqBool", "EqStr", "NeStr", "LtStr", "GtStr", "LtEqStr", "GtEqStr", "And", "Or",
                "Not", "Concat", "AddStr",
            ],
            "Rholang-native scalar ops must lower to contracts"
        );
        assert_eq!(
            out.rejected,
            vec!["PowInt", "BitAndInt", "Fact", "AddFloat", "AddBigInt"],
            "out-of-subset rules must be rejected (surfaced), never silently dropped"
        );
    }

    #[test]
    fn scalar_lowering_reports_generated_contract_abi_inventory() {
        use RhoScalarType::{Bool, Int, Str};

        let def = parse_fragment();
        let out = lower_language_def(&def);
        let abi_labels: Vec<_> = out
            .scalar_contract_abi
            .iter()
            .map(|abi| abi.rule_label.as_str())
            .collect();
        let lowered_labels: Vec<_> = out.lowered.iter().map(String::as_str).collect();

        assert_eq!(
            abi_labels, lowered_labels,
            "ABI inventory must stay in exact lowered-contract order"
        );
        assert_eq!(
            out.scalar_contract_abi,
            vec![
                binary_abi("AddInt", Int, Int, Int),
                binary_abi("SubInt", Int, Int, Int),
                binary_abi("MulInt", Int, Int, Int),
                binary_abi("DivInt", Int, Int, Int),
                binary_abi("ModInt", Int, Int, Int),
                unary_abi("Neg", Int, Int),
                binary_abi("EqInt", Int, Int, Bool),
                binary_abi("NeInt", Int, Int, Bool),
                binary_abi("LtInt", Int, Int, Bool),
                binary_abi("GtInt", Int, Int, Bool),
                binary_abi("LtEqInt", Int, Int, Bool),
                binary_abi("GtEqInt", Int, Int, Bool),
                binary_abi("EqBool", Bool, Bool, Bool),
                binary_abi("NeBool", Bool, Bool, Bool),
                binary_abi("LtBool", Bool, Bool, Bool),
                binary_abi("GtBool", Bool, Bool, Bool),
                binary_abi("LtEqBool", Bool, Bool, Bool),
                binary_abi("GtEqBool", Bool, Bool, Bool),
                binary_abi("EqStr", Str, Str, Bool),
                binary_abi("NeStr", Str, Str, Bool),
                binary_abi("LtStr", Str, Str, Bool),
                binary_abi("GtStr", Str, Str, Bool),
                binary_abi("LtEqStr", Str, Str, Bool),
                binary_abi("GtEqStr", Str, Str, Bool),
                binary_abi("And", Bool, Bool, Bool),
                binary_abi("Or", Bool, Bool, Bool),
                unary_abi("Not", Bool, Bool),
                binary_abi("Concat", Str, Str, Str),
                binary_abi("AddStr", Str, Str, Str),
            ],
            "contract ABI must be generated from typed lowering, including Str + Str -> Str"
        );
        for abi in &out.scalar_contract_abi {
            assert_eq!(
                abi.return_channel_position(),
                abi.operand_count(),
                "return channel must be last in the generated scalar-contract ABI"
            );
            assert_eq!(
                abi.formal_count(),
                abi.operand_count() + 1,
                "generated scalar contracts receive operands plus one return channel"
            );
        }
    }

    #[test]
    fn scalar_lowering_uses_native_type_inventory_not_category_names() {
        use RhoScalarType::{Bool, Int, Str};

        let def = syn::parse_str::<LanguageDef>(RENAMED_NATIVE_SCALAR_FRAGMENT)
            .expect("renamed native scalar fragment must parse as a LanguageDef");
        let out = lower_language_def(&def);
        assert_eq!(
            out.lowered,
            vec!["AddNumber", "EqNumber", "AndTruth", "AddText"],
            "native scalar categories should lower even when category names are domain-specific"
        );
        assert!(
            out.rejected.is_empty(),
            "renamed native scalar rules must not be rejected by a category-name whitelist"
        );
        assert_eq!(
            out.scalar_contract_abi,
            vec![
                binary_abi("AddNumber", Int, Int, Int),
                binary_abi("EqNumber", Int, Int, Bool),
                binary_abi("AndTruth", Bool, Bool, Bool),
                binary_abi("AddText", Str, Str, Str),
            ],
            "ABI inventory must also follow native payload families, not category names"
        );
    }

    #[test]
    fn scalar_named_structural_categories_do_not_lower_as_native_scalars() {
        let def = syn::parse_str::<LanguageDef>(SCALAR_NAMED_STRUCTURAL_FRAGMENT)
            .expect("structural scalar-named fragment must parse as a LanguageDef");
        let out = lower_language_def(&def);
        assert!(
            out.lowered.is_empty(),
            "category names alone must not authorize Rho scalar lowering"
        );
        assert_eq!(
            out.rejected,
            vec!["AddInt", "AndBool", "AddStr"],
            "structural categories named like scalars must be surfaced as rejected rules"
        );
        assert!(
            out.scalar_contract_abi.is_empty(),
            "rejected structural scalar-looking rules must not receive callable Rho ABI entries"
        );
    }

    #[test]
    fn lowering_is_total_and_disjoint() {
        // Miss nothing: every term rule is accounted for in exactly one of
        // lowered / rejected (the operational image of RhoLoweringTotalOrRejects.v).
        let def = parse_fragment();
        let out = lower_language_def(&def);
        assert_eq!(
            out.lowered.len() + out.rejected.len(),
            def.terms.len(),
            "every rule must be classified exactly once (total)"
        );
        for name in &out.lowered {
            assert!(!out.rejected.contains(name), "lowered/rejected must be disjoint: {name}");
        }
    }

    #[test]
    fn lowering_emits_normalized_ast_not_source_text() {
        let def = parse_fragment();
        let out = lower_language_def(&def);
        let par = out
            .ast_par()
            .expect("current Rho artifact must be normalized Par");
        assert_eq!(
            par.receives.len(),
            out.lowered.len(),
            "each lowered rule must install one persistent contract receive"
        );
        assert!(
            par.sends.is_empty(),
            "the lowered language artifact installs contracts; calls are supplied by the runtime"
        );
        assert!(
            out.text_annotation().contains("contract @\"AddInt\""),
            "annotation remains available for readers/debugging"
        );
    }

    #[test]
    fn binary_contract_uses_operands_first_return_channel_last_abi() {
        let def = parse_fragment();
        let out = lower_language_def(&def);
        let add = out
            .ast_par()
            .expect("current Rho artifact must be normalized Par")
            .receives
            .iter()
            .find(|receive| {
                receive
                    .binds
                    .first()
                    .and_then(|bind| bind.source.as_ref())
                    .and_then(gstring)
                    == Some("AddInt")
            })
            .expect("AddInt contract must be present");

        assert!(add.persistent, "lowered contracts are reusable services");
        assert_eq!(add.bind_count, 3);
        let bind = add
            .binds
            .first()
            .expect("contract must have one receive bind");
        assert_eq!(bind.free_count, 3);
        assert_eq!(bind.patterns.len(), 3);

        let body = add.body.as_ref().expect("contract must have a body");
        let send = body.sends.first().expect("body must send the result");
        assert_eq!(
            bound_index(send.chan.as_ref().expect("result send must have a channel")),
            Some(0),
            "the last formal `ret` is the newest binding and therefore de Bruijn 0"
        );
        let result = send.data.first().expect("result send must carry one datum");
        let expr = result
            .exprs
            .first()
            .expect("result datum must be an expression");
        match expr
            .expr_instance
            .as_ref()
            .expect("result expression must be present")
        {
            ExprInstance::EPlusBody(add_expr) => {
                assert_eq!(
                    bound_index(add_expr.p1.as_ref().expect("lhs must be present")),
                    Some(2),
                    "first operand formal maps to oldest binding"
                );
                assert_eq!(
                    bound_index(add_expr.p2.as_ref().expect("rhs must be present")),
                    Some(1),
                    "second operand formal maps to middle binding"
                );
            },
            other => panic!("AddInt must lower to EPlusBody, got {other:?}"),
        }
    }

    #[test]
    fn string_plus_lowers_to_rholang_concat_not_integer_plus() {
        let def = parse_fragment();
        let out = lower_language_def(&def);
        assert!(
            out.text_annotation()
                .contains("contract @\"AddStr\"(@a, @b, ret) = { ret!(a ++ b) }"),
            "the reader annotation must show the Rholang string-concat artifact"
        );

        let add_str = out
            .ast_par()
            .expect("current Rho artifact must be normalized Par")
            .receives
            .iter()
            .find(|receive| {
                receive
                    .binds
                    .first()
                    .and_then(|bind| bind.source.as_ref())
                    .and_then(gstring)
                    == Some("AddStr")
            })
            .expect("AddStr contract must be present");
        let result = add_str
            .body
            .as_ref()
            .and_then(|body| body.sends.first())
            .and_then(|send| send.data.first())
            .and_then(|datum| datum.exprs.first())
            .and_then(|expr| expr.expr_instance.as_ref())
            .expect("AddStr must return one expression");
        assert!(
            matches!(result, ExprInstance::EPlusPlusBody(_)),
            "Str '+' must lower to Rholang EPlusPlusBody, got {result:?}"
        );
    }

    #[test]
    fn scalar_lowering_emits_clean_deadlock_report() {
        let def = parse_fragment();
        let out = lower_language_def(&def);
        assert!(
            out.deadlock_report.no_new_deadlocks(),
            "exported scalar service contracts should not introduce channel deadlocks: {:?}",
            out.deadlock_report.diagnostics
        );
        for lowered in &out.lowered {
            assert!(
                out.deadlock_report.external_channels.contains(lowered),
                "lowered scalar service must be marked as an external entry channel: {lowered}"
            );
        }
    }

    #[test]
    fn scalar_lowering_deadlock_report_allows_flip_when_coverage_gate_is_external() {
        let def = parse_fragment();
        let out = lower_language_def(&def);
        let decision = decide_rho_flip(
            RhoFlipGates {
                coverage_passed: true,
                artifact_validated: true,
            },
            &out.deadlock_report,
            Vec::new(),
        );

        assert!(
            decision.can_flip_to_rho(),
            "the deadlock side of scalar lowering should pass when coverage/artifact gates pass: {:?}",
            decision.blockers
        );
    }
}
