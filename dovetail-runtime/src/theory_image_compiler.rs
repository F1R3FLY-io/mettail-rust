//! Checked compilation of runtime-defined GSLT rules into immutable semantic images.
//!
//! The compiler consumes the canonical, already-parsed [`LanguageCoreV1`]
//! directly.  It never reconstructs or reparses source text.  Rule arenas stay
//! flat, and positional left-hand sides enter Dovetail through its flat pattern
//! DAG API, so compilation is independent of the native call stack.

use crate::semantic_transition_kernel::{
    charge_work_units, closed_predicate_term_key, SemanticInputLimits, SemanticMatchUndetermined,
};
use dovetail::set_automaton::{
    AutomatonNode, FlatPattern, FlatPatternNode, FlatSetAutomatonError, PatternId, SetAutomaton,
};
use mettail_grammar_core::{
    theory_guard_commitment_v1, CollectionKind, JudgmentAtomV1, JudgmentDeclV1, JudgmentRuleV1,
    LanguageCoreV1, LanguageRight, LanguageRights, ProjectedLanguageCoreV1,
    ProjectedTheorySemanticImageV1, ProjectionBodyV1, ProjectionDirectionV1,
    ProjectionHostSignatureV1, ProjectionRelationBodyImageV1, ProjectionRelationImageV1,
    ProjectionRuleImageEntryV1, SemanticActionExecutionV1, SemanticActionV1, SemanticEffectClassV1,
    TheoryActionExecutionImageV1, TheoryActionId, TheoryActionImageV1, TheoryConstructorId,
    TheoryConstructorImageV1, TheoryConstructorV1, TheoryEffectId, TheoryGrammarConstructorV1,
    TheoryImageAdmissionLimits, TheoryImageError, TheoryImageIntrinsicV1,
    TheoryImageJudgmentAtomV1, TheoryImageOperatorV1, TheoryImagePremiseFormV1,
    TheoryImagePremiseNodeV1, TheoryImageTermFormV1, TheoryImageTermNodeV1, TheoryImageVariableV1,
    TheoryIntrinsicV1, TheoryJudgmentId, TheoryJudgmentImageV1, TheoryJudgmentPatternAutomatonV1,
    TheoryJudgmentPatternEntryV1, TheoryJudgmentRuleProgramId, TheoryJudgmentRuleProgramV1,
    TheoryPatternAutomatonV1, TheoryPatternEntryId, TheoryPatternEntryV1,
    TheoryPatternInvocationV1, TheoryPatternStateFormV1, TheoryPatternStateId,
    TheoryPatternStateV1, TheoryPremiseFormV1, TheoryResourceProfileV1, TheoryRuleArenaV1,
    TheoryRuleDirectionV1, TheoryRuleDispositionV1, TheoryRuleOriginV1, TheoryRuleProgramId,
    TheoryRuleProgramV1, TheoryRuleReferenceV1, TheoryRuleSuppressionV1, TheorySemanticImageV1,
    TheorySortId, TheorySortImageV1, TheorySortKindImageV1, TheorySortKindV1, TheorySortV1,
    TheoryTermFormV1, TheoryTermId, TheoryTermNodeV1, TheoryVariableId, TheoryWorkChargeV1,
    PROJECTED_THEORY_IMAGE_ABI_V1, THEORY_IMAGE_COMPILER_ABI_CURRENT,
    THEORY_PRIMITIVE_SUBSTRATE_ABI_CURRENT, THEORY_SEMANTIC_IMAGE_ABI_CURRENT,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TheoryImageCompileError {
    Image(TheoryImageError),
    Automaton(FlatSetAutomatonError),
    NonProgressing {
        rule: String,
    },
    UnknownReference {
        kind: &'static str,
        name: String,
    },
    AmbiguousGrammarConstructor {
        name: String,
    },
    EmptyActionTransition {
        action: String,
    },
    InvalidAutomatonVariable {
        name: String,
    },
    LengthOverflow,
    Allocation,
    PredicateRole {
        observation: String,
        reason: SemanticMatchUndetermined,
    },
    Projection(String),
}

impl fmt::Display for TheoryImageCompileError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Image(error) => write!(formatter, "invalid semantic image: {error:?}"),
            Self::Automaton(error) => write!(formatter, "pattern automaton rejected: {error:?}"),
            Self::NonProgressing { rule } => {
                write!(formatter, "rule `{rule}` has identical left and right sides")
            },
            Self::UnknownReference { kind, name } => {
                write!(formatter, "unknown {kind} `{name}` during image compilation")
            },
            Self::AmbiguousGrammarConstructor { name } => write!(
                formatter,
                "theory constructor `{name}` maps to multiple grammar constructors"
            ),
            Self::EmptyActionTransition { action } => {
                write!(formatter, "action `{action}` has no executable transition")
            },
            Self::InvalidAutomatonVariable { name } => {
                write!(formatter, "invalid numeric automaton variable `{name}`")
            },
            Self::LengthOverflow => formatter.write_str("semantic image length overflow"),
            Self::Allocation => formatter.write_str("semantic image allocation failed"),
            Self::PredicateRole { observation, reason } => write!(
                formatter,
                "invalid predicate role for observation `{observation}`: {reason:?}"
            ),
            Self::Projection(reason) => write!(formatter, "invalid projected image: {reason}"),
        }
    }
}

impl std::error::Error for TheoryImageCompileError {}

impl From<TheoryImageError> for TheoryImageCompileError {
    fn from(error: TheoryImageError) -> Self {
        Self::Image(error)
    }
}

impl From<FlatSetAutomatonError> for TheoryImageCompileError {
    fn from(error: FlatSetAutomatonError) -> Self {
        Self::Automaton(error)
    }
}

/// Compile one canonical language theory into a checked, fingerprint-bound,
/// authority-free execution image.
pub fn compile_theory_semantic_image(
    language: &LanguageCoreV1,
    limits: TheoryImageAdmissionLimits,
) -> Result<TheorySemanticImageV1, TheoryImageCompileError> {
    limits.validate_source(language)?;
    reject_non_progressing_rules(language)?;
    let context = CompileContext::new(language)?;
    let sorts = compile_sorts(&language.theory.sorts, &context)?;
    let constructors = compile_constructors(language, &context)?;
    let rules = compile_rules(language, &context)?;
    let patterns = compile_patterns(&rules)?;
    let (judgments, judgment_rules) = compile_judgments(&language.theory.judgments, &context)?;
    let judgment_patterns = compile_judgment_patterns(&judgment_rules)?;
    let actions = compile_actions(&language.theory.actions, &rules, &context)?;
    let resource_profile = match &language.theory.cost {
        None => TheoryResourceProfileV1::Uncosted,
        Some(cost) => TheoryResourceProfileV1::Costed {
            grade_sort: context.sort(&cost.signature_sort)?,
        },
    };
    let image = TheorySemanticImageV1 {
        abi: THEORY_SEMANTIC_IMAGE_ABI_CURRENT,
        compiler_abi: THEORY_IMAGE_COMPILER_ABI_CURRENT,
        primitive_substrate_abi: THEORY_PRIMITIVE_SUBSTRATE_ABI_CURRENT,
        language_fingerprint: language
            .fingerprint()
            .map_err(|error| TheoryImageError::Fingerprint(error.to_string()))?,
        grammar_fingerprint: language
            .grammar_fingerprint()
            .map_err(|error| TheoryImageError::Fingerprint(error.to_string()))?,
        theory_fingerprint: language
            .theory_fingerprint()
            .map_err(|error| TheoryImageError::Fingerprint(error.to_string()))?,
        resource_profile,
        stored_layouts: mettail_grammar_core::compile_stored_layout_images(&language.theory)?,
        rewrite_registrations: mettail_grammar_core::compile_rewrite_registration_images(
            &language.theory,
        )?,
        sorts,
        constructors,
        rules,
        patterns,
        judgments,
        judgment_rules,
        judgment_patterns,
        actions,
    };
    image.validate(language, limits)?;
    validate_observation_predicate_roles(
        language,
        &image,
        SemanticInputLimits {
            work: u64::from(language.theory.limits.max_steps)
                .min(u64::try_from(limits.max_total_term_references).unwrap_or(u64::MAX)),
            nodes: (language.theory.limits.max_output_nodes as usize)
                .min(limits.max_total_term_nodes),
            bytes: (language.theory.limits.max_output_bytes as usize).min(limits.max_encoded_bytes),
        },
        || false,
    )
    .0?;
    Ok(image)
}

/// Compile a versioned projection image without changing the legacy image or
/// its fingerprint. The embedded execution image is private to projection
/// dispatch: V1 `Rewrite` origins are the shared transition-program encoding,
/// while `relations` is the authoritative projection provenance and selector.
pub fn compile_projected_theory_semantic_image(
    language: &ProjectedLanguageCoreV1,
    host: &ProjectionHostSignatureV1,
    limits: TheoryImageAdmissionLimits,
) -> Result<ProjectedTheorySemanticImageV1, TheoryImageCompileError> {
    compile_projected_theory_semantic_image_with_base(language, host, limits)
        .map(|(_, projected)| projected)
}

/// Compile the base and projected artifacts in one pass. The separately
/// returned base is the exact image to which a Cost(G) grade table refers;
/// truncating or decoding the projected image would not reconstruct it.
pub fn compile_projected_theory_semantic_image_with_base(
    language: &ProjectedLanguageCoreV1,
    host: &ProjectionHostSignatureV1,
    limits: TheoryImageAdmissionLimits,
) -> Result<(TheorySemanticImageV1, ProjectedTheorySemanticImageV1), TheoryImageCompileError> {
    language
        .validate_header()
        .map_err(|error| TheoryImageCompileError::Projection(format!("{error:?}")))?;
    let base = compile_theory_semantic_image(&language.base, limits)?;
    let base_image_fingerprint = base.fingerprint().map_err(TheoryImageCompileError::Image)?;
    let base_rule_count = checked_u32(base.rules.len())?;
    let mut execution = base.clone();
    let projected_language_fingerprint = language
        .fingerprint()
        .map_err(|error| TheoryImageCompileError::Projection(error.to_string()))?;
    let (imported_sorts, imported_constructors) = qualify_host_signature(host, limits)?;

    let sort_count = language
        .base
        .theory
        .sorts
        .len()
        .checked_add(imported_sorts.len())
        .ok_or(TheoryImageCompileError::LengthOverflow)?;
    let constructor_count = language
        .base
        .theory
        .constructors
        .len()
        .checked_add(imported_constructors.len())
        .ok_or(TheoryImageCompileError::LengthOverflow)?;
    if sort_count > limits.max_sorts || constructor_count > limits.max_constructors {
        return Err(TheoryImageCompileError::Image(TheoryImageError::LimitExceeded(
            "projection signature",
        )));
    }
    let mut all_sorts = empty_vec(sort_count)?;
    all_sorts.extend_from_slice(&language.base.theory.sorts);
    all_sorts.extend(imported_sorts);
    let mut all_constructors = empty_vec(constructor_count)?;
    all_constructors.extend_from_slice(&language.base.theory.constructors);
    all_constructors.extend(imported_constructors);
    let context = CompileContext::with_signature(&language.base, &all_sorts, &all_constructors)?;
    if context.sorts.len() != all_sorts.len()
        || context.constructors.len() != all_constructors.len()
    {
        return Err(TheoryImageCompileError::Projection(
            "guest and host signatures contain a qualified name collision".into(),
        ));
    }

    execution.sorts = compile_sorts(&all_sorts, &context)?;
    execution
        .constructors
        .try_reserve(host.constructors.len())
        .map_err(|_| TheoryImageCompileError::Allocation)?;
    for declaration in &all_constructors[language.base.theory.constructors.len()..] {
        execution.constructors.push(compile_constructor(
            TheoryConstructorId(checked_u32(execution.constructors.len())?),
            declaration,
            None,
            &context,
        )?);
    }

    let projection_rule_count =
        language
            .projections
            .iter()
            .try_fold(0usize, |count, projection| {
                let rows = match &projection.body {
                    ProjectionBodyV1::Carrier => 0,
                    ProjectionBodyV1::Rules(rows) => rows.len(),
                };
                count
                    .checked_add(rows)
                    .ok_or(TheoryImageCompileError::LengthOverflow)
            })?;
    if execution
        .rules
        .len()
        .checked_add(projection_rule_count)
        .ok_or(TheoryImageCompileError::LengthOverflow)?
        > limits.max_rules
    {
        return Err(TheoryImageCompileError::Image(TheoryImageError::LimitExceeded("rules")));
    }
    execution
        .rules
        .try_reserve(projection_rule_count)
        .map_err(|_| TheoryImageCompileError::Allocation)?;
    let direction_count = language
        .projections
        .iter()
        .try_fold(0usize, |count, projection| {
            count
                .checked_add(projection.directions.len())
                .ok_or(TheoryImageCompileError::LengthOverflow)
        })?;
    if execution
        .actions
        .len()
        .checked_add(direction_count)
        .ok_or(TheoryImageCompileError::LengthOverflow)?
        > limits.max_actions
    {
        return Err(TheoryImageCompileError::Image(TheoryImageError::LimitExceeded("actions")));
    }
    execution
        .actions
        .try_reserve(direction_count)
        .map_err(|_| TheoryImageCompileError::Allocation)?;
    let mut relations = empty_vec(
        language
            .projections
            .len()
            .checked_mul(2)
            .ok_or(TheoryImageCompileError::LengthOverflow)?,
    )?;
    for (projection_index, projection) in language.projections.iter().enumerate() {
        if projection.host.signature_fingerprint != host.signature_fingerprint
            || projection.host.codec_profile_fingerprint != host.codec_profile_fingerprint
            || !host
                .sorts
                .iter()
                .any(|sort| sort.name == projection.host.category)
        {
            return Err(TheoryImageCompileError::Projection(format!(
                "projection `{}` is not bound to the supplied host signature and codec profile",
                projection.name
            )));
        }
        let guest_sort = context.sort(&projection.guest_category)?;
        let host_sort = context.sort(&format!("host::{}", projection.host.category))?;
        for direction in &projection.directions {
            let (input_sort, output_sort) = match direction {
                ProjectionDirectionV1::GuestToHost => (guest_sort, host_sort),
                ProjectionDirectionV1::HostToGuest => (host_sort, guest_sort),
            };
            let body = match &projection.body {
                ProjectionBodyV1::Carrier => ProjectionRelationBodyImageV1::Carrier,
                ProjectionBodyV1::Rules(rows) => {
                    let mut entries = empty_vec(rows.len())?;
                    for row in rows.iter().filter(|row| row.direction == *direction) {
                        if terms_equal(&row.rule.arena, row.rule.left, row.rule.right)? {
                            return Err(TheoryImageCompileError::NonProgressing {
                                rule: row.rule.name.clone(),
                            });
                        }
                        let program_id = checked_program_id(execution.rules.len())?;
                        let program = compile_rule(
                            program_id,
                            TheoryRuleOriginV1::Rewrite { source: program_id.0 },
                            &row.rule.name,
                            &row.rule.arena,
                            row.rule.left,
                            row.rule.right,
                            true,
                            &context,
                        )?;
                        if program.disposition != TheoryRuleDispositionV1::Executable {
                            return Err(TheoryImageCompileError::Projection(format!(
                                "projection row `{}` has no executable orientation",
                                row.rule.name
                            )));
                        }
                        let left = program.terms.get(program.left.0 as usize);
                        let right = program.terms.get(program.right.0 as usize);
                        if left.map(|term| term.sort) != Some(input_sort)
                            || right.map(|term| term.sort) != Some(output_sort)
                        {
                            return Err(TheoryImageCompileError::Projection(format!(
                                "projection row `{}` has a root outside its declared endpoints",
                                row.rule.name
                            )));
                        }
                        execution.rules.push(program);
                        entries.push(ProjectionRuleImageEntryV1 {
                            program: program_id,
                            source_occurrence: row.source_occurrence,
                        });
                    }
                    if entries.is_empty() {
                        return Err(TheoryImageCompileError::Projection(format!(
                            "projection `{}` declares an empty direction",
                            projection.name
                        )));
                    }
                    ProjectionRelationBodyImageV1::Rules(entries)
                },
            };
            let dispatch_action = match &body {
                ProjectionRelationBodyImageV1::Carrier => None,
                ProjectionRelationBodyImageV1::Rules(entries) => {
                    let action_id = TheoryActionId(checked_u32(execution.actions.len())?);
                    let effect_index = language
                        .base
                        .theory
                        .effects
                        .len()
                        .checked_add(relations.len())
                        .ok_or(TheoryImageCompileError::LengthOverflow)?;
                    let grade = match execution.resource_profile {
                        TheoryResourceProfileV1::Uncosted => input_sort,
                        TheoryResourceProfileV1::Costed { grade_sort } => grade_sort,
                    };
                    let mut transitions = empty_vec(entries.len())?;
                    transitions.extend(entries.iter().map(|entry| entry.program));
                    execution.actions.push(TheoryActionImageV1 {
                        id: action_id,
                        domain: vec![input_sort],
                        codomain: output_sort,
                        transitions,
                        effect: TheoryEffectId(checked_u32(effect_index)?),
                        effect_class: SemanticEffectClassV1::Pure,
                        required_rights: projection_required_rights(projection, *direction),
                        grade,
                        execution: TheoryActionExecutionImageV1::OneStep,
                    });
                    Some(action_id)
                },
            };
            relations.push(ProjectionRelationImageV1 {
                projection: checked_u32(projection_index)?,
                direction: *direction,
                input_sort,
                output_sort,
                dispatch_action,
                body,
            });
        }
    }
    execution.patterns = compile_patterns(&execution.rules)?;
    execution.language_fingerprint = projected_language_fingerprint;
    execution.validate_resource_limits(limits)?;
    execution.validate_automata(limits)?;
    let projected = ProjectedTheorySemanticImageV1 {
        abi: PROJECTED_THEORY_IMAGE_ABI_V1,
        projected_language_fingerprint,
        base_image_fingerprint,
        base_rule_count,
        host_signature_fingerprint: host.signature_fingerprint,
        host_codec_profile_fingerprint: host.codec_profile_fingerprint,
        execution,
        relations,
    };
    Ok((base, projected))
}

fn projection_required_rights(
    projection: &mettail_grammar_core::TheoryProjectionV1,
    direction: ProjectionDirectionV1,
) -> LanguageRights {
    let mut required = BTreeSet::from([LanguageRight::Match, LanguageRight::Construct]);
    if let ProjectionBodyV1::Rules(rows) = &projection.body {
        for row in rows.iter().filter(|row| row.direction == direction) {
            for premise in &row.rule.arena.premises {
                match &premise.form {
                    TheoryPremiseFormV1::Transition { .. } => {
                        required.insert(LanguageRight::Reduce);
                    },
                    TheoryPremiseFormV1::Judgment(_) => {
                        required.insert(LanguageRight::Check);
                    },
                    TheoryPremiseFormV1::Guard(_) => {
                        required.insert(LanguageRight::Bridge);
                    },
                    TheoryPremiseFormV1::Freshness { .. }
                    | TheoryPremiseFormV1::ForAll { .. }
                    | TheoryPremiseFormV1::Intrinsic(_) => {},
                }
            }
        }
    }
    LanguageRights::from_rights(required)
}

fn qualify_host_signature(
    host: &ProjectionHostSignatureV1,
    limits: TheoryImageAdmissionLimits,
) -> Result<(Vec<TheorySortV1>, Vec<TheoryConstructorV1>), TheoryImageCompileError> {
    if host.sorts.len() > limits.max_sorts || host.constructors.len() > limits.max_constructors {
        return Err(TheoryImageCompileError::Image(TheoryImageError::LimitExceeded(
            "host signature",
        )));
    }
    let names: BTreeSet<_> = host.sorts.iter().map(|sort| sort.name.as_str()).collect();
    if names.len() != host.sorts.len() || names.contains("") {
        return Err(TheoryImageCompileError::Projection(
            "host signature has empty or duplicate sort names".into(),
        ));
    }
    let constructor_names: BTreeSet<_> = host
        .constructors
        .iter()
        .map(|item| item.name.as_str())
        .collect();
    if constructor_names.len() != host.constructors.len() || constructor_names.contains("") {
        return Err(TheoryImageCompileError::Projection(
            "host signature has empty or duplicate constructor names".into(),
        ));
    }
    let qualify = |name: &str| -> Result<String, TheoryImageCompileError> {
        if !names.contains(name) {
            return Err(TheoryImageCompileError::UnknownReference {
                kind: "host sort",
                name: name.into(),
            });
        }
        Ok(format!("host::{name}"))
    };
    let mut sorts = empty_vec(host.sorts.len())?;
    for sort in &host.sorts {
        let kind = match &sort.kind {
            TheorySortKindV1::Syntax { literal } => {
                TheorySortKindV1::Syntax { literal: literal.clone() }
            },
            TheorySortKindV1::Collection { kind, key, element } => TheorySortKindV1::Collection {
                kind: *kind,
                key: key.as_deref().map(&qualify).transpose()?,
                element: qualify(element)?,
            },
            TheorySortKindV1::Function { domain, codomain, multiple } => {
                TheorySortKindV1::Function {
                    domain: qualify(domain)?,
                    codomain: qualify(codomain)?,
                    multiple: *multiple,
                }
            },
            TheorySortKindV1::Product { factors } => TheorySortKindV1::Product {
                factors: factors
                    .iter()
                    .map(|name| qualify(name))
                    .collect::<Result<_, _>>()?,
            },
            TheorySortKindV1::RewriteGraph { endpoint, rewrites } => {
                if !rewrites.is_empty() {
                    return Err(TheoryImageCompileError::Projection(
                        "host type signature has no source rewrite roster".into(),
                    ));
                }
                TheorySortKindV1::RewriteGraph {
                    endpoint: qualify(endpoint)?,
                    rewrites: Vec::new(),
                }
            },
            TheorySortKindV1::Opaque { abi } => TheorySortKindV1::Opaque { abi: abi.clone() },
        };
        sorts.push(TheorySortV1 { name: qualify(&sort.name)?, kind });
    }
    let mut constructors = empty_vec(host.constructors.len())?;
    for constructor in &host.constructors {
        constructors.push(TheoryConstructorV1 {
            name: format!("host::{}", constructor.name),
            domain: constructor
                .domain
                .iter()
                .map(|name| qualify(name))
                .collect::<Result<_, _>>()?,
            codomain: qualify(&constructor.codomain)?,
        });
    }
    Ok((sorts, constructors))
}

pub(crate) struct CompiledClosedTheoryTerm {
    pub variables: Vec<TheoryImageVariableV1>,
    pub terms: Vec<TheoryImageTermNodeV1>,
    pub root: TheoryTermId,
}

/// Validate the native meaning of predicate constants after ordinary source
/// and image admission. Callers must supply the already source-checked image;
/// this check grants no capability and never replaces image admission.
///
/// Fresh compilation, cached public installation, and the installed service
/// factory share this check. Work is cumulative across all roles and is
/// returned on every outcome for the existing accounted-stage interface.
pub fn validate_observation_predicate_roles<C: FnMut() -> bool>(
    language: &LanguageCoreV1,
    image: &TheorySemanticImageV1,
    limits: SemanticInputLimits,
    is_cancelled: C,
) -> (Result<(), TheoryImageCompileError>, u64) {
    let (result, work) = observation_predicate_keys(language, image, None, limits, is_cancelled);
    (result.map(|_| ()), work)
}

/// The same checked admission worker, retaining the two native keys of one
/// exact source observation coordinate. No term evaluator or equality is added.
pub fn observation_predicate_result_keys<C: FnMut() -> bool>(
    language: &LanguageCoreV1,
    image: &TheorySemanticImageV1,
    observation: usize,
    limits: SemanticInputLimits,
    is_cancelled: C,
) -> (Result<Option<[dovetail::key::ContentKey; 2]>, TheoryImageCompileError>, u64) {
    observation_predicate_keys(language, image, Some(observation), limits, is_cancelled)
}

fn observation_predicate_keys<C: FnMut() -> bool>(
    language: &LanguageCoreV1,
    image: &TheorySemanticImageV1,
    selected: Option<usize>,
    limits: SemanticInputLimits,
    mut is_cancelled: C,
) -> (Result<Option<[dovetail::key::ContentKey; 2]>, TheoryImageCompileError>, u64) {
    let mut work = 0u64;
    let result = (|| {
        let mut retained = None;
        let limits = SemanticInputLimits {
            work: limits.work.min(u64::from(language.theory.limits.max_steps)),
            nodes: limits
                .nodes
                .min(language.theory.limits.max_output_nodes as usize),
            bytes: limits
                .bytes
                .min(language.theory.limits.max_output_bytes as usize),
        };
        let charge = |work: &mut u64,
                      amount: usize,
                      cancel: &mut C|
         -> Result<(), TheoryImageCompileError> {
            charge_work_units(work, limits.work, amount, cancel).map_err(|reason| {
                TheoryImageCompileError::PredicateRole { observation: String::new(), reason }
            })
        };
        let mut context = None;
        for (index, observation) in language.theory.observations.iter().enumerate() {
            // Pay before inspecting even an omitted role. Failed charges and
            // cancellation retain the exact already-consumed roster prefix.
            charge(&mut work, 1, &mut is_cancelled)?;
            let Some(role) = &observation.predicate_role else {
                continue;
            };
            if context.is_none() {
                // CompileContext borrows names; build its dense maps once,
                // only when a paid role visit actually requires them.
                for name in language
                    .theory
                    .sorts
                    .iter()
                    .map(|s| s.name.as_str())
                    .chain(language.theory.constructors.iter().map(|c| c.name.as_str()))
                    .chain(language.theory.judgments.iter().map(|j| j.name.as_str()))
                    .chain(language.theory.effects.iter().map(|e| e.name.as_str()))
                {
                    charge(
                        &mut work,
                        name.len()
                            .checked_add(1)
                            .ok_or(TheoryImageCompileError::LengthOverflow)?,
                        &mut is_cancelled,
                    )?;
                }
                context = Some(CompileContext::new(language)?);
            }
            let context = context.as_ref().expect("initialized for the first role");
            let mut keys = Vec::new();
            keys.try_reserve_exact(2)
                .map_err(|_| TheoryImageCompileError::Allocation)?;
            for source in [&role.accepting, &role.rejecting] {
                charge(&mut work, source.variables.len(), &mut is_cancelled)?;
                for node in &source.terms {
                    let children = match &node.form {
                        TheoryTermFormV1::Variable(_) => 0,
                        TheoryTermFormV1::Constructor { arguments, .. } => arguments.len(),
                        TheoryTermFormV1::Abstraction { .. } => 2,
                        TheoryTermFormV1::Substitution { .. } => 2,
                        TheoryTermFormV1::Collection { elements, .. } => elements.len(),
                        TheoryTermFormV1::Product { factors } => factors.len(),
                        TheoryTermFormV1::Map { sources, parameters, .. } => sources
                            .len()
                            .checked_add(parameters.len())
                            .and_then(|n| n.checked_add(1))
                            .ok_or(TheoryImageCompileError::LengthOverflow)?,
                        TheoryTermFormV1::Literal(value) => match value {
                            mettail_grammar_core::TheoryLiteralV1::String(s) => s.len(),
                            mettail_grammar_core::TheoryLiteralV1::Bytes(b) => b.len(),
                            mettail_grammar_core::TheoryLiteralV1::BigInt(b) => b.len(),
                            mettail_grammar_core::TheoryLiteralV1::BigRat {
                                numerator,
                                denominator,
                            } => numerator
                                .len()
                                .checked_add(denominator.len())
                                .ok_or(TheoryImageCompileError::LengthOverflow)?,
                            mettail_grammar_core::TheoryLiteralV1::FixedPoint {
                                unscaled, ..
                            } => unscaled.len(),
                            _ => 16,
                        },
                    };
                    charge(
                        &mut work,
                        children
                            .checked_add(1)
                            .ok_or(TheoryImageCompileError::LengthOverflow)?,
                        &mut is_cancelled,
                    )?;
                }
                let compiled = CompiledClosedTheoryTerm {
                    variables: compile_variables(&source.variables, context)?,
                    terms: compile_term_nodes(&source.terms, &source.variables, context)?,
                    root: source.root,
                };
                let key = closed_predicate_term_key(
                    image,
                    &compiled,
                    limits,
                    &mut work,
                    &mut is_cancelled,
                )
                .map_err(|reason| TheoryImageCompileError::PredicateRole {
                    observation: observation.name.clone(),
                    reason,
                })?;
                keys.push(key);
            }
            charge(
                &mut work,
                keys[0]
                    .len()
                    .checked_add(keys[1].len())
                    .ok_or(TheoryImageCompileError::LengthOverflow)?,
                &mut is_cancelled,
            )?;
            if keys[0].as_bytes() == keys[1].as_bytes() {
                return Err(TheoryImageError::SourceMismatch {
                    kind: "equal observation predicate results",
                    index: checked_u32(index)?,
                }
                .into());
            }
            if selected == Some(index) {
                let rejecting = keys.pop().expect("two checked role keys");
                let accepting = keys.pop().expect("two checked role keys");
                retained = Some([accepting, rejecting]);
            }
        }
        Ok(retained)
    })();
    (result, work)
}

fn compile_sorts(
    declarations: &[TheorySortV1],
    context: &CompileContext<'_>,
) -> Result<Vec<TheorySortImageV1>, TheoryImageCompileError> {
    let mut sorts = empty_vec(declarations.len())?;
    for (index, source) in declarations.iter().enumerate() {
        let id = TheorySortId(checked_u32(index)?);
        let kind = match &source.kind {
            TheorySortKindV1::Syntax { literal } => {
                TheorySortKindImageV1::Syntax { literal: literal.clone() }
            },
            TheorySortKindV1::Collection { kind, key, element } => {
                TheorySortKindImageV1::Collection {
                    kind: *kind,
                    key: key.as_deref().map(|name| context.sort(name)).transpose()?,
                    element: context.sort(element)?,
                }
            },
            TheorySortKindV1::Function { domain, codomain, multiple } => {
                TheorySortKindImageV1::Function {
                    domain: context.sort(domain)?,
                    codomain: context.sort(codomain)?,
                    multiple: *multiple,
                }
            },
            TheorySortKindV1::Product { factors } => {
                let mut resolved = empty_vec(factors.len())?;
                for factor in factors {
                    resolved.push(context.sort(factor)?);
                }
                TheorySortKindImageV1::Product { factors: resolved }
            },
            TheorySortKindV1::RewriteGraph { endpoint, rewrites } => {
                let mut members = empty_vec(rewrites.len())?;
                members.extend_from_slice(rewrites);
                TheorySortKindImageV1::RewriteGraph {
                    endpoint: context.sort(endpoint)?,
                    rewrites: members,
                }
            },
            TheorySortKindV1::Opaque { abi } => TheorySortKindImageV1::Opaque { abi: abi.clone() },
        };
        sorts.push(TheorySortImageV1 { id, kind });
    }
    Ok(sorts)
}

struct CompileContext<'a> {
    sort_declarations: &'a [TheorySortV1],
    sorts: BTreeMap<&'a str, TheorySortId>,
    constructors: BTreeMap<&'a str, TheoryConstructorId>,
    judgments: BTreeMap<&'a str, TheoryJudgmentId>,
    effects: BTreeMap<&'a str, TheoryEffectId>,
}

impl<'a> CompileContext<'a> {
    fn new(language: &'a LanguageCoreV1) -> Result<Self, TheoryImageCompileError> {
        Self::with_signature(language, &language.theory.sorts, &language.theory.constructors)
    }

    fn with_signature(
        language: &'a LanguageCoreV1,
        sort_declarations: &'a [TheorySortV1],
        constructor_declarations: &'a [TheoryConstructorV1],
    ) -> Result<Self, TheoryImageCompileError> {
        Ok(Self {
            sort_declarations,
            sorts: dense_names(
                sort_declarations.iter().map(|sort| sort.name.as_str()),
                TheorySortId,
            )?,
            constructors: dense_names(
                constructor_declarations
                    .iter()
                    .map(|constructor| constructor.name.as_str()),
                TheoryConstructorId,
            )?,
            judgments: dense_names(
                language
                    .theory
                    .judgments
                    .iter()
                    .map(|judgment| judgment.name.as_str()),
                TheoryJudgmentId,
            )?,
            effects: dense_names(
                language
                    .theory
                    .effects
                    .iter()
                    .map(|effect| effect.name.as_str()),
                TheoryEffectId,
            )?,
        })
    }

    fn sort(&self, name: &str) -> Result<TheorySortId, TheoryImageCompileError> {
        self.sorts
            .get(name)
            .copied()
            .ok_or_else(|| TheoryImageCompileError::UnknownReference {
                kind: "sort",
                name: name.to_string(),
            })
    }

    fn constructor(&self, name: &str) -> Result<TheoryConstructorId, TheoryImageCompileError> {
        self.constructors.get(name).copied().ok_or_else(|| {
            TheoryImageCompileError::UnknownReference {
                kind: "constructor",
                name: name.to_string(),
            }
        })
    }

    fn judgment(&self, name: &str) -> Result<TheoryJudgmentId, TheoryImageCompileError> {
        self.judgments
            .get(name)
            .copied()
            .ok_or_else(|| TheoryImageCompileError::UnknownReference {
                kind: "judgment",
                name: name.to_string(),
            })
    }

    fn effect(&self, name: &str) -> Result<TheoryEffectId, TheoryImageCompileError> {
        self.effects
            .get(name)
            .copied()
            .ok_or_else(|| TheoryImageCompileError::UnknownReference {
                kind: "effect",
                name: name.to_string(),
            })
    }

    fn collection(
        &self,
        sort: TheorySortId,
    ) -> Result<(TheorySortId, CollectionKind), TheoryImageCompileError> {
        let declaration = self.sort_declarations.get(sort.0 as usize).ok_or_else(|| {
            TheoryImageCompileError::UnknownReference {
                kind: "collection sort",
                name: format!("#{}", sort.0),
            }
        })?;
        let TheorySortKindV1::Collection { kind, element, .. } = &declaration.kind else {
            return Err(TheoryImageCompileError::UnknownReference {
                kind: "collection sort",
                name: declaration.name.clone(),
            });
        };
        Ok((self.sort(element)?, *kind))
    }
}

fn dense_names<'a, Id>(
    names: impl IntoIterator<Item = &'a str>,
    wrap: fn(u32) -> Id,
) -> Result<BTreeMap<&'a str, Id>, TheoryImageCompileError> {
    let mut output = BTreeMap::new();
    for (index, name) in names.into_iter().enumerate() {
        let index = u32::try_from(index).map_err(|_| TheoryImageCompileError::LengthOverflow)?;
        output.insert(name, wrap(index));
    }
    Ok(output)
}

fn compile_constructors(
    language: &LanguageCoreV1,
    context: &CompileContext<'_>,
) -> Result<Vec<TheoryConstructorImageV1>, TheoryImageCompileError> {
    let mut output = empty_vec(language.theory.constructors.len())?;
    for (index, constructor) in language.theory.constructors.iter().enumerate() {
        output.push(compile_constructor(
            TheoryConstructorId(checked_u32(index)?),
            constructor,
            unique_grammar_binding(language, &constructor.name)?,
            context,
        )?);
    }
    Ok(output)
}

fn compile_constructor(
    id: TheoryConstructorId,
    declaration: &TheoryConstructorV1,
    grammar: Option<TheoryGrammarConstructorV1>,
    context: &CompileContext<'_>,
) -> Result<TheoryConstructorImageV1, TheoryImageCompileError> {
    let mut domain = empty_vec(declaration.domain.len())?;
    for sort in &declaration.domain {
        domain.push(context.sort(sort)?);
    }
    Ok(TheoryConstructorImageV1 {
        id,
        domain,
        codomain: context.sort(&declaration.codomain)?,
        grammar,
    })
}

fn unique_grammar_binding(
    language: &LanguageCoreV1,
    name: &str,
) -> Result<Option<TheoryGrammarConstructorV1>, TheoryImageCompileError> {
    let mut binding = None;
    for production in &language.grammar.productions {
        if production.label != name {
            continue;
        }
        let candidate = TheoryGrammarConstructorV1 {
            category: production.result,
            constructor: production.constructor,
        };
        if binding.is_some_and(|current| current != candidate) {
            return Err(TheoryImageCompileError::AmbiguousGrammarConstructor {
                name: name.to_string(),
            });
        }
        binding = Some(candidate);
    }
    Ok(binding)
}

fn compile_rules(
    language: &LanguageCoreV1,
    context: &CompileContext<'_>,
) -> Result<Vec<TheoryRuleProgramV1>, TheoryImageCompileError> {
    let count = language
        .theory
        .equations
        .len()
        .checked_mul(2)
        .and_then(|count| count.checked_add(language.theory.rewrites.len()))
        .ok_or(TheoryImageCompileError::LengthOverflow)?;
    let mut output = empty_vec(count)?;
    for (source, equation) in language.theory.equations.iter().enumerate() {
        let source = checked_u32(source)?;
        output.push(compile_rule(
            checked_program_id(output.len())?,
            TheoryRuleOriginV1::Equation {
                source,
                direction: TheoryRuleDirectionV1::Forward,
            },
            &equation.name,
            &equation.arena,
            equation.left,
            equation.right,
            false,
            context,
        )?);
        output.push(compile_rule(
            checked_program_id(output.len())?,
            TheoryRuleOriginV1::Equation {
                source,
                direction: TheoryRuleDirectionV1::Reverse,
            },
            &equation.name,
            &equation.arena,
            equation.right,
            equation.left,
            false,
            context,
        )?);
    }
    for (source, rewrite) in language.theory.rewrites.iter().enumerate() {
        output.push(compile_rule(
            checked_program_id(output.len())?,
            TheoryRuleOriginV1::Rewrite { source: checked_u32(source)? },
            &rewrite.name,
            &rewrite.arena,
            rewrite.left,
            rewrite.right,
            true,
            context,
        )?);
    }
    Ok(output)
}

#[allow(clippy::too_many_arguments)]
fn compile_rule(
    id: TheoryRuleProgramId,
    origin: TheoryRuleOriginV1,
    name: &str,
    arena: &TheoryRuleArenaV1,
    left: TheoryTermId,
    right: TheoryTermId,
    allow_transition: bool,
    context: &CompileContext<'_>,
) -> Result<TheoryRuleProgramV1, TheoryImageCompileError> {
    let variables = compile_variables(&arena.variables, context)?;

    let terms = compile_term_nodes(&arena.terms, &arena.variables, context)?;

    let mut premises = empty_vec(arena.premises.len())?;
    for premise in &arena.premises {
        premises.push(TheoryImagePremiseNodeV1 {
            form: compile_premise(&premise.form, context)?,
        });
    }
    let mut premise_roots = empty_vec(arena.premise_roots.len())?;
    for root in &arena.premise_roots {
        premise_roots.push(root.0);
    }
    Ok(TheoryRuleProgramV1 {
        id,
        origin,
        disposition: compile_disposition(arena, left, right, allow_transition)?,
        name: name.to_string(),
        variables,
        terms,
        premises,
        premise_roots,
        left,
        right,
        charge: TheoryWorkChargeV1 {
            pattern_nodes: checked_u32(arena.terms.len())?,
            template_nodes: checked_u32(arena.terms.len())?,
            premise_nodes: checked_u32(arena.premises.len())?,
            variable_slots: checked_u32(arena.variables.len())?,
        },
    })
}

fn compile_variables(
    source: &[mettail_grammar_core::TheoryVariableV1],
    context: &CompileContext<'_>,
) -> Result<Vec<TheoryImageVariableV1>, TheoryImageCompileError> {
    let mut variables = empty_vec(source.len())?;
    for variable in source {
        variables.push(TheoryImageVariableV1 {
            id: variable.id,
            sort: context.sort(&variable.sort)?,
            role: variable.role,
            context_index: variable.context_index,
            binding_role: match &variable.binding_role {
                mettail_grammar_core::rewrite_family::binding_roles::BindingRole::OrdinaryValue => mettail_grammar_core::rewrite_family::binding_roles::BindingRole::OrdinaryValue,
                mettail_grammar_core::rewrite_family::binding_roles::BindingRole::EndpointFamily { graph } => mettail_grammar_core::rewrite_family::binding_roles::BindingRole::EndpointFamily {
                    graph: graph.as_deref().map(|graph| context.sort(graph)).transpose()?,
                },
            },
            dependency_scope: clone_vec(&variable.dependency_scope)?,
            local_binder: variable.local_binder,
        });
    }
    Ok(variables)
}

fn compile_term_nodes(
    source: &[TheoryTermNodeV1],
    variables: &[mettail_grammar_core::TheoryVariableV1],
    context: &CompileContext<'_>,
) -> Result<Vec<TheoryImageTermNodeV1>, TheoryImageCompileError> {
    let mut terms = empty_vec(source.len())?;
    for term in source {
        let sort = context.sort(&term.sort)?;
        let form = match &term.form {
            TheoryTermFormV1::Variable(variable) => TheoryImageTermFormV1::Slot(*variable),
            TheoryTermFormV1::Constructor { constructor, arguments } => {
                TheoryImageTermFormV1::Apply {
                    operator: TheoryImageOperatorV1::Constructor(context.constructor(constructor)?),
                    arguments: clone_vec(arguments)?,
                    slots: Vec::new(),
                    remainder: None,
                    pathmap_mode: None,
                }
            },
            TheoryTermFormV1::Abstraction { binder, body } => TheoryImageTermFormV1::Apply {
                operator: TheoryImageOperatorV1::Abstraction { sort },
                arguments: vec![*body],
                slots: vec![*binder],
                remainder: None,
                pathmap_mode: None,
            },
            TheoryTermFormV1::Substitution { abstraction, argument } => {
                let function = source.get(abstraction.0 as usize).ok_or_else(|| {
                    TheoryImageCompileError::UnknownReference {
                        kind: "term",
                        name: abstraction.0.to_string(),
                    }
                })?;
                TheoryImageTermFormV1::Apply {
                    operator: TheoryImageOperatorV1::Substitution {
                        sort,
                        function: context.sort(&function.sort)?,
                    },
                    arguments: vec![*abstraction, *argument],
                    slots: Vec::new(),
                    remainder: None,
                    pathmap_mode: None,
                }
            },
            TheoryTermFormV1::Collection { elements, remainder, pathmap_mode } => {
                let (element, kind) = context.collection(sort)?;
                TheoryImageTermFormV1::Apply {
                    operator: TheoryImageOperatorV1::Collection { sort, element, kind },
                    arguments: clone_vec(elements)?,
                    slots: Vec::new(),
                    remainder: *remainder,
                    pathmap_mode: *pathmap_mode,
                }
            },
            TheoryTermFormV1::Map { sources, parameters, body } => {
                for source_id in sources {
                    let source_term = source.get(source_id.0 as usize).ok_or_else(|| {
                        TheoryImageCompileError::UnknownReference {
                            kind: "term",
                            name: source_id.0.to_string(),
                        }
                    })?;
                    context.sort(&source_term.sort)?;
                }
                for parameter in parameters {
                    let declaration = variables.get(parameter.0 as usize).ok_or_else(|| {
                        TheoryImageCompileError::UnknownReference {
                            kind: "variable",
                            name: parameter.0.to_string(),
                        }
                    })?;
                    context.sort(&declaration.sort)?;
                }
                TheoryImageTermFormV1::Map {
                    sources: clone_vec(sources)?,
                    parameters: clone_vec(parameters)?,
                    body: *body,
                }
            },
            TheoryTermFormV1::Product { factors } => TheoryImageTermFormV1::Apply {
                operator: TheoryImageOperatorV1::Product { sort },
                arguments: clone_vec(factors)?,
                slots: Vec::new(),
                remainder: None,
                pathmap_mode: None,
            },
            TheoryTermFormV1::Literal(value) => TheoryImageTermFormV1::Apply {
                operator: TheoryImageOperatorV1::Literal { sort, value: value.clone() },
                arguments: Vec::new(),
                slots: Vec::new(),
                remainder: None,
                pathmap_mode: None,
            },
        };
        terms.push(TheoryImageTermNodeV1 { sort, form });
    }
    Ok(terms)
}

fn compile_premise(
    premise: &TheoryPremiseFormV1,
    context: &CompileContext<'_>,
) -> Result<TheoryImagePremiseFormV1, TheoryImageCompileError> {
    Ok(match premise {
        TheoryPremiseFormV1::Freshness { variable, target, remainder } => {
            TheoryImagePremiseFormV1::Freshness {
                variable: *variable,
                target: *target,
                remainder: *remainder,
            }
        },
        TheoryPremiseFormV1::Transition { source, target } => {
            TheoryImagePremiseFormV1::Transition { source: *source, target: *target }
        },
        TheoryPremiseFormV1::Judgment(atom) => TheoryImagePremiseFormV1::Judgment {
            judgment: context.judgment(&atom.judgment)?,
            terms: clone_vec(&atom.terms)?,
        },
        TheoryPremiseFormV1::ForAll { collection, parameter, body } => {
            TheoryImagePremiseFormV1::ForAll {
                collection: *collection,
                parameter: *parameter,
                body: body.0,
            }
        },
        TheoryPremiseFormV1::Intrinsic(intrinsic) => {
            TheoryImagePremiseFormV1::Intrinsic(compile_intrinsic(intrinsic))
        },
        TheoryPremiseFormV1::Guard(value) => TheoryImagePremiseFormV1::Guard {
            commitment: theory_guard_commitment_v1(value)?,
        },
    })
}

fn compile_intrinsic(intrinsic: &TheoryIntrinsicV1) -> TheoryImageIntrinsicV1 {
    match intrinsic {
        TheoryIntrinsicV1::ExactTermEq { left, right, output } => {
            TheoryImageIntrinsicV1::ExactTermEq {
                left: *left,
                right: *right,
                output: *output,
            }
        },
        TheoryIntrinsicV1::Utf8AtEnd { text, cursor, output } => {
            TheoryImageIntrinsicV1::Utf8AtEnd {
                text: *text,
                cursor: *cursor,
                output: *output,
            }
        },
        TheoryIntrinsicV1::Utf8ScalarAt { text, cursor, scalar, next_cursor } => {
            TheoryImageIntrinsicV1::Utf8ScalarAt {
                text: *text,
                cursor: *cursor,
                scalar: *scalar,
                next_cursor: *next_cursor,
            }
        },
        TheoryIntrinsicV1::Utf8Slice { text, start, end, output } => {
            TheoryImageIntrinsicV1::Utf8Slice {
                text: *text,
                start: *start,
                end: *end,
                output: *output,
            }
        },
        TheoryIntrinsicV1::CheckedNatAdd { left, right, output } => {
            TheoryImageIntrinsicV1::CheckedNatAdd {
                left: *left,
                right: *right,
                output: *output,
            }
        },
        TheoryIntrinsicV1::Utf8ConcatMany { pieces, output } => {
            TheoryImageIntrinsicV1::Utf8ConcatMany { pieces: *pieces, output: *output }
        },
    }
}

fn reject_non_progressing_rules(language: &LanguageCoreV1) -> Result<(), TheoryImageCompileError> {
    for equation in &language.theory.equations {
        if terms_equal(&equation.arena, equation.left, equation.right)? {
            return Err(TheoryImageCompileError::NonProgressing { rule: equation.name.clone() });
        }
    }
    for rewrite in &language.theory.rewrites {
        if terms_equal(&rewrite.arena, rewrite.left, rewrite.right)? {
            return Err(TheoryImageCompileError::NonProgressing { rule: rewrite.name.clone() });
        }
    }
    Ok(())
}

fn terms_equal(
    arena: &TheoryRuleArenaV1,
    left: TheoryTermId,
    right: TheoryTermId,
) -> Result<bool, TheoryImageCompileError> {
    let mut pending = vec![(left, right)];
    let mut visited = BTreeSet::new();
    while let Some((left, right)) = pending.pop() {
        if !visited.insert((left, right)) {
            continue;
        }
        let left_node = arena.terms.get(left.0 as usize).ok_or_else(|| {
            TheoryImageCompileError::UnknownReference {
                kind: "term",
                name: format!("#{}", left.0),
            }
        })?;
        let right_node = arena.terms.get(right.0 as usize).ok_or_else(|| {
            TheoryImageCompileError::UnknownReference {
                kind: "term",
                name: format!("#{}", right.0),
            }
        })?;
        if left_node.sort != right_node.sort {
            return Ok(false);
        }
        match (&left_node.form, &right_node.form) {
            (TheoryTermFormV1::Variable(left), TheoryTermFormV1::Variable(right))
                if left == right => {},
            (
                TheoryTermFormV1::Constructor {
                    constructor: left_constructor,
                    arguments: left_arguments,
                },
                TheoryTermFormV1::Constructor {
                    constructor: right_constructor,
                    arguments: right_arguments,
                },
            ) if left_constructor == right_constructor
                && left_arguments.len() == right_arguments.len() =>
            {
                pending.extend(
                    left_arguments
                        .iter()
                        .copied()
                        .zip(right_arguments.iter().copied()),
                );
            },
            (
                TheoryTermFormV1::Abstraction { binder: left_binder, body: left_body },
                TheoryTermFormV1::Abstraction { binder: right_binder, body: right_body },
            ) if left_binder == right_binder => pending.push((*left_body, *right_body)),
            (
                TheoryTermFormV1::Substitution {
                    abstraction: left_abstraction,
                    argument: left_argument,
                },
                TheoryTermFormV1::Substitution {
                    abstraction: right_abstraction,
                    argument: right_argument,
                },
            ) => {
                pending.push((*left_abstraction, *right_abstraction));
                pending.push((*left_argument, *right_argument));
            },
            (
                TheoryTermFormV1::Collection {
                    elements: left_elements,
                    remainder: left_remainder,
                    pathmap_mode: left_pathmap_mode,
                },
                TheoryTermFormV1::Collection {
                    elements: right_elements,
                    remainder: right_remainder,
                    pathmap_mode: right_pathmap_mode,
                },
            ) if left_remainder == right_remainder
                && left_pathmap_mode == right_pathmap_mode
                && left_elements.len() == right_elements.len() =>
            {
                pending.extend(
                    left_elements
                        .iter()
                        .copied()
                        .zip(right_elements.iter().copied()),
                );
            },
            (
                TheoryTermFormV1::Map {
                    sources: left_sources,
                    parameters: left_parameters,
                    body: left_body,
                },
                TheoryTermFormV1::Map {
                    sources: right_sources,
                    parameters: right_parameters,
                    body: right_body,
                },
            ) if left_parameters == right_parameters
                && left_sources.len() == right_sources.len() =>
            {
                pending.extend(
                    left_sources
                        .iter()
                        .copied()
                        .zip(right_sources.iter().copied()),
                );
                pending.push((*left_body, *right_body));
            },
            (
                TheoryTermFormV1::Product { factors: left_factors },
                TheoryTermFormV1::Product { factors: right_factors },
            ) if left_factors.len() == right_factors.len() => {
                pending.extend(
                    left_factors
                        .iter()
                        .copied()
                        .zip(right_factors.iter().copied()),
                );
            },
            (TheoryTermFormV1::Literal(left), TheoryTermFormV1::Literal(right))
                if left == right => {},
            _ => return Ok(false),
        }
    }
    Ok(true)
}

fn compile_disposition(
    arena: &TheoryRuleArenaV1,
    left: TheoryTermId,
    right: TheoryTermId,
    allow_transition: bool,
) -> Result<TheoryRuleDispositionV1, TheoryImageCompileError> {
    let root = arena.terms.get(left.0 as usize).ok_or_else(|| {
        TheoryImageCompileError::UnknownReference {
            kind: "left root",
            name: format!("#{}", left.0),
        }
    })?;
    if matches!(root.form, TheoryTermFormV1::Variable(_)) {
        return Ok(TheoryRuleDispositionV1::Suppressed(TheoryRuleSuppressionV1::MatchAllRoot));
    }
    let mut available = source_term_variables(arena, left)?;
    if let Some(variable) = first_unavailable_premise(arena, &mut available, allow_transition)? {
        return Ok(TheoryRuleDispositionV1::Suppressed(
            TheoryRuleSuppressionV1::PremiseDependency { variable },
        ));
    }
    if let Some(variable) = source_term_variables(arena, right)?
        .into_iter()
        .find(|variable| !available.contains(variable))
    {
        return Ok(TheoryRuleDispositionV1::Suppressed(TheoryRuleSuppressionV1::UnboundTemplate {
            variable,
        }));
    }
    Ok(TheoryRuleDispositionV1::Executable)
}

fn source_term_variables(
    arena: &TheoryRuleArenaV1,
    root: TheoryTermId,
) -> Result<BTreeSet<TheoryVariableId>, TheoryImageCompileError> {
    let mut reachable = BTreeSet::new();
    let mut pending = vec![root];
    while let Some(term) = pending.pop() {
        if !reachable.insert(term) {
            continue;
        }
        let node = arena.terms.get(term.0 as usize).ok_or_else(|| {
            TheoryImageCompileError::UnknownReference {
                kind: "term",
                name: format!("#{}", term.0),
            }
        })?;
        match &node.form {
            TheoryTermFormV1::Variable(_) | TheoryTermFormV1::Literal(_) => {},
            TheoryTermFormV1::Constructor { arguments, .. } => {
                pending.extend(arguments.iter().copied());
            },
            TheoryTermFormV1::Abstraction { body, .. } => {
                pending.push(*body);
            },
            TheoryTermFormV1::Substitution { abstraction, argument } => {
                pending.push(*abstraction);
                pending.push(*argument);
            },
            TheoryTermFormV1::Collection { elements, .. } => {
                pending.extend(elements.iter().copied());
            },
            TheoryTermFormV1::Map { sources, body, .. } => {
                pending.extend(sources.iter().copied());
                pending.push(*body);
            },
            TheoryTermFormV1::Product { factors } => {
                pending.extend(factors.iter().copied());
            },
        }
    }

    // Rule arenas are canonical topological DAGs. Compute each reachable
    // node's free-variable set bottom-up so a map binder is removed from its
    // body before an enclosing use can observe it; a traversal-global set is
    // unsound because the same DAG node may occur under distinct binders.
    let mut free = vec![BTreeSet::new(); arena.terms.len()];
    for (index, node) in arena.terms.iter().enumerate() {
        let term = TheoryTermId(index as u32);
        if !reachable.contains(&term) {
            continue;
        }
        let mut variables = BTreeSet::new();
        macro_rules! inherit {
            ($child:expr) => {{
                let child = $child;
                let child_index = child.0 as usize;
                if child_index >= index {
                    return Err(TheoryImageCompileError::UnknownReference {
                        kind: "non-prior term",
                        name: format!("#{}", child.0),
                    });
                }
                variables.extend(free[child_index].iter().copied());
            }};
        }
        match &node.form {
            TheoryTermFormV1::Variable(variable) => {
                variables.insert(*variable);
            },
            TheoryTermFormV1::Constructor { arguments, .. } => {
                for child in arguments {
                    inherit!(*child);
                }
            },
            TheoryTermFormV1::Abstraction { binder, body } => {
                inherit!(*body);
                if arena
                    .variables
                    .get(binder.0 as usize)
                    .is_some_and(|row| row.local_binder)
                {
                    variables.remove(binder);
                } else {
                    variables.insert(*binder);
                }
            },
            TheoryTermFormV1::Substitution { abstraction, argument } => {
                inherit!(*abstraction);
                inherit!(*argument);
            },
            TheoryTermFormV1::Collection { elements, remainder, .. } => {
                for child in elements {
                    inherit!(*child);
                }
                variables.extend(remainder.iter().copied());
            },
            TheoryTermFormV1::Map { sources, parameters, body } => {
                for source in sources {
                    inherit!(*source);
                }
                let mut body_variables = free
                    .get(body.0 as usize)
                    .filter(|_| (body.0 as usize) < index)
                    .cloned()
                    .ok_or_else(|| TheoryImageCompileError::UnknownReference {
                        kind: "non-prior term",
                        name: format!("#{}", body.0),
                    })?;
                for parameter in parameters {
                    body_variables.remove(parameter);
                }
                variables.extend(body_variables);
            },
            TheoryTermFormV1::Product { factors } => {
                for child in factors {
                    inherit!(*child);
                }
            },
            TheoryTermFormV1::Literal(_) => {},
        }
        free[index] = variables;
    }
    free.get(root.0 as usize)
        .cloned()
        .ok_or_else(|| TheoryImageCompileError::UnknownReference {
            kind: "term",
            name: format!("#{}", root.0),
        })
}

fn first_unavailable_premise(
    arena: &TheoryRuleArenaV1,
    available: &mut BTreeSet<TheoryVariableId>,
    allow_transition: bool,
) -> Result<Option<TheoryVariableId>, TheoryImageCompileError> {
    for root in &arena.premise_roots {
        let mut pending = vec![(root.0, available.clone(), true)];
        while let Some((index, mut scope, is_root)) = pending.pop() {
            let premise = arena.premises.get(index as usize).ok_or_else(|| {
                TheoryImageCompileError::UnknownReference {
                    kind: "premise",
                    name: format!("#{index}"),
                }
            })?;
            let missing =
                |variable, scope: &BTreeSet<_>| (!scope.contains(&variable)).then_some(variable);
            match &premise.form {
                TheoryPremiseFormV1::Freshness { variable, target, .. } => {
                    if let Some(variable) =
                        missing(*variable, &scope).or_else(|| missing(*target, &scope))
                    {
                        return Ok(Some(variable));
                    }
                },
                TheoryPremiseFormV1::Transition { source, target } => {
                    if !allow_transition {
                        return Ok(Some(*source));
                    }
                    if let Some(variable) = missing(*source, &scope) {
                        return Ok(Some(variable));
                    }
                    if is_root {
                        available.insert(*target);
                    }
                },
                TheoryPremiseFormV1::Judgment(atom) => {
                    for term in &atom.terms {
                        if let Some(variable) = source_term_variables(arena, *term)?
                            .into_iter()
                            .find(|variable| !scope.contains(variable))
                        {
                            return Ok(Some(variable));
                        }
                    }
                },
                TheoryPremiseFormV1::ForAll { collection, parameter, body } => {
                    if let Some(variable) = missing(*collection, &scope) {
                        return Ok(Some(variable));
                    }
                    scope.insert(*parameter);
                    pending.push((body.0, scope, false));
                },
                TheoryPremiseFormV1::Intrinsic(intrinsic) => {
                    let mut unavailable = None;
                    intrinsic.for_each_input(|variable| {
                        if unavailable.is_none() {
                            unavailable = missing(variable, &scope);
                        }
                    });
                    if unavailable.is_some() {
                        return Ok(unavailable);
                    }
                    if is_root {
                        intrinsic.for_each_output(|variable| {
                            available.insert(variable);
                        });
                    }
                },
                TheoryPremiseFormV1::Guard(_) => {},
            }
        }
    }
    Ok(None)
}

fn compile_judgments(
    declarations: &[JudgmentDeclV1],
    context: &CompileContext<'_>,
) -> Result<(Vec<TheoryJudgmentImageV1>, Vec<TheoryJudgmentRuleProgramV1>), TheoryImageCompileError>
{
    let rule_count = declarations.iter().try_fold(0usize, |count, judgment| {
        count
            .checked_add(judgment.rules.len())
            .ok_or(TheoryImageCompileError::LengthOverflow)
    })?;
    let mut judgments = empty_vec(declarations.len())?;
    let mut programs = empty_vec(rule_count)?;
    for (judgment_index, declaration) in declarations.iter().enumerate() {
        let id = TheoryJudgmentId(checked_u32(judgment_index)?);
        let mut domain = empty_vec(declaration.arguments.len())?;
        for sort in &declaration.arguments {
            domain.push(context.sort(sort)?);
        }
        let mut rules = empty_vec(declaration.rules.len())?;
        for source in &declaration.rules {
            let rule_id = TheoryJudgmentRuleProgramId(checked_u32(programs.len())?);
            rules.push(rule_id);
            programs.push(compile_judgment_rule(rule_id, id, source, context)?);
        }
        judgments.push(TheoryJudgmentImageV1 {
            id,
            arguments: domain,
            decision: declaration.decision,
            rules,
        });
    }
    Ok((judgments, programs))
}

fn compile_judgment_rule(
    id: TheoryJudgmentRuleProgramId,
    owner: TheoryJudgmentId,
    source: &JudgmentRuleV1,
    context: &CompileContext<'_>,
) -> Result<TheoryJudgmentRuleProgramV1, TheoryImageCompileError> {
    let variables = compile_variables(&source.variables, context)?;
    let terms = compile_term_nodes(&source.terms, &source.variables, context)?;
    let mut premises = empty_vec(source.premises.len())?;
    for premise in &source.premises {
        premises.push(compile_judgment_atom(premise, context)?);
    }
    let conclusion = compile_judgment_atom(&source.conclusion, context)?;
    Ok(TheoryJudgmentRuleProgramV1 {
        id,
        owner,
        name: source.name.clone(),
        variables,
        terms,
        premises,
        conclusion,
        charge: TheoryWorkChargeV1 {
            pattern_nodes: checked_u32(source.terms.len())?,
            template_nodes: 0,
            premise_nodes: checked_u32(source.premises.len())?,
            variable_slots: checked_u32(source.variables.len())?,
        },
    })
}

fn compile_judgment_atom(
    source: &JudgmentAtomV1,
    context: &CompileContext<'_>,
) -> Result<TheoryImageJudgmentAtomV1, TheoryImageCompileError> {
    Ok(TheoryImageJudgmentAtomV1 {
        judgment: context.judgment(&source.judgment)?,
        terms: clone_vec(&source.terms)?,
    })
}

fn compile_patterns(
    rules: &[TheoryRuleProgramV1],
) -> Result<TheoryPatternAutomatonV1, TheoryImageCompileError> {
    let mut source = empty_vec(rules.len())?;
    for rule in rules {
        if rule_is_positional(rule)? {
            source.push((PatternId(rule.id.0 as usize), flat_left_pattern(rule)?));
        }
    }
    let (states, raw_entries) = compile_pattern_source(source)?;
    let mut entries = empty_vec(raw_entries.len())?;
    for entry in raw_entries {
        entries.push(TheoryPatternEntryV1 {
            id: entry.id,
            rule: TheoryRuleProgramId(entry.program),
            root: entry.root,
            slot_variables: entry.slot_variables,
        });
    }
    Ok(TheoryPatternAutomatonV1 { states, entries })
}

fn compile_judgment_patterns(
    rules: &[TheoryJudgmentRuleProgramV1],
) -> Result<TheoryJudgmentPatternAutomatonV1, TheoryImageCompileError> {
    let mut source = empty_vec(rules.len())?;
    for rule in rules {
        if term_roots_are_positional(&rule.terms, &rule.conclusion.terms, rule.id.0)? {
            source.push((
                PatternId(rule.id.0 as usize),
                flat_pattern_from_roots(
                    &rule.terms,
                    &rule.conclusion.terms,
                    Some(TheoryImageOperatorV1::Judgment { judgment: rule.conclusion.judgment }),
                    rule.id.0,
                )?,
            ));
        }
    }
    let (states, raw_entries) = compile_pattern_source(source)?;
    let mut entries = empty_vec(raw_entries.len())?;
    for entry in raw_entries {
        entries.push(TheoryJudgmentPatternEntryV1 {
            id: entry.id,
            rule: TheoryJudgmentRuleProgramId(entry.program),
            root: entry.root,
            slot_variables: entry.slot_variables,
        });
    }
    Ok(TheoryJudgmentPatternAutomatonV1 { states, entries })
}

struct CompiledPatternEntry {
    id: TheoryPatternEntryId,
    program: u32,
    root: TheoryPatternStateId,
    slot_variables: Vec<TheoryVariableId>,
}

fn compile_pattern_source(
    source: Vec<(PatternId, FlatPattern<TheoryImageOperatorV1>)>,
) -> Result<(Vec<TheoryPatternStateV1>, Vec<CompiledPatternEntry>), TheoryImageCompileError> {
    let automaton = SetAutomaton::compile_structural_flat(source)?;
    let view = automaton.view();

    let mut states = empty_vec(view.state_count())?;
    for state in view.state_ids() {
        let id = TheoryPatternStateId(checked_u32(state.index())?);
        let slot_count = checked_u32(view.state_slot_count(state))?;
        let form = match view.node(state) {
            AutomatonNode::Var => TheoryPatternStateFormV1::Bind,
            AutomatonNode::App { op, args } => {
                let mut arguments = empty_vec(args.len())?;
                for invocation in args {
                    let mut parent_slots = empty_vec(invocation.slot_count())?;
                    for slot in invocation.parent_slots() {
                        parent_slots.push(checked_u32(slot.index())?);
                    }
                    arguments.push(TheoryPatternInvocationV1 {
                        state: TheoryPatternStateId(checked_u32(invocation.state().index())?),
                        parent_slots,
                    });
                }
                TheoryPatternStateFormV1::Apply { operator: op.clone(), arguments }
            },
        };
        states.push(TheoryPatternStateV1 { id, slot_count, form });
    }

    let mut entries = empty_vec(view.entry_count())?;
    for index in 0..view.entry_count() {
        let mut slot_variables = empty_vec(view.entry_slot_names(index).len())?;
        for name in view.entry_slot_names(index) {
            slot_variables.push(parse_automaton_variable(name)?);
        }
        entries.push(CompiledPatternEntry {
            id: TheoryPatternEntryId(checked_u32(index)?),
            program: checked_u32(view.entry_id(index).0)?,
            root: TheoryPatternStateId(checked_u32(view.entry_root_state(index).index())?),
            slot_variables,
        });
    }
    Ok((states, entries))
}

fn rule_is_positional(rule: &TheoryRuleProgramV1) -> Result<bool, TheoryImageCompileError> {
    if rule.disposition != TheoryRuleDispositionV1::Executable {
        return Ok(false);
    }
    term_roots_are_positional(&rule.terms, &[rule.left], rule.id.0)
}

fn term_roots_are_positional(
    terms: &[TheoryImageTermNodeV1],
    roots: &[TheoryTermId],
    owner: u32,
) -> Result<bool, TheoryImageCompileError> {
    let mut pending = roots.to_vec();
    let mut visited = BTreeSet::new();
    while let Some(term) = pending.pop() {
        if !visited.insert(term) {
            continue;
        }
        let node = terms.get(term.0 as usize).ok_or_else(|| {
            TheoryImageCompileError::UnknownReference {
                kind: "pattern term",
                name: format!("rule#{owner}:term#{}", term.0),
            }
        })?;
        match &node.form {
            TheoryImageTermFormV1::Map { .. } => return Ok(false),
            TheoryImageTermFormV1::Apply {
                operator, arguments, slots, remainder, ..
            } => {
                if remainder.is_some()
                    || !slots.is_empty()
                    || matches!(
                        operator,
                        TheoryImageOperatorV1::Abstraction { .. }
                            | TheoryImageOperatorV1::Judgment { .. }
                            | TheoryImageOperatorV1::Collection {
                                kind: CollectionKind::Bag
                                    | CollectionKind::Set
                                    | CollectionKind::Map
                                    | CollectionKind::PathMap,
                                ..
                            }
                    )
                {
                    return Ok(false);
                }
                pending.extend(arguments.iter().copied());
            },
            TheoryImageTermFormV1::Slot(_) => {},
        }
    }
    Ok(true)
}

fn flat_left_pattern(
    rule: &TheoryRuleProgramV1,
) -> Result<FlatPattern<TheoryImageOperatorV1>, TheoryImageCompileError> {
    flat_pattern_from_roots(&rule.terms, &[rule.left], None, rule.id.0)
}

pub(crate) fn flat_pattern_from_roots(
    terms: &[TheoryImageTermNodeV1],
    roots: &[TheoryTermId],
    wrapper: Option<TheoryImageOperatorV1>,
    owner: u32,
) -> Result<FlatPattern<TheoryImageOperatorV1>, TheoryImageCompileError> {
    let mut reachable = vec![false; terms.len()];
    let mut pending = roots.to_vec();
    while let Some(term) = pending.pop() {
        let node = terms.get(term.0 as usize).ok_or_else(|| {
            TheoryImageCompileError::UnknownReference {
                kind: "pattern term",
                name: format!("#{}", term.0),
            }
        })?;
        if std::mem::replace(&mut reachable[term.0 as usize], true) {
            continue;
        }
        match &node.form {
            TheoryImageTermFormV1::Apply { arguments, .. } => {
                pending.extend(arguments.iter().copied());
            },
            TheoryImageTermFormV1::Map { .. } => {
                return Err(TheoryImageCompileError::UnknownReference {
                    kind: "collection comprehension in flat pattern",
                    name: format!("rule#{owner}:term#{}", term.0),
                });
            },
            TheoryImageTermFormV1::Slot(_) => {},
        }
    }

    let reachable_count = reachable.iter().filter(|reachable| **reachable).count();
    let slot_count = terms
        .iter()
        .zip(&reachable)
        .filter(|(_, reachable)| **reachable)
        .try_fold(0usize, |total, (term, _)| {
            let slots = match &term.form {
                TheoryImageTermFormV1::Slot(_) => 0,
                TheoryImageTermFormV1::Apply { slots, remainder, .. } => {
                    slots.len() + usize::from(remainder.is_some())
                },
                TheoryImageTermFormV1::Map { .. } => 0,
            };
            total
                .checked_add(slots)
                .ok_or(TheoryImageCompileError::LengthOverflow)
        })?;
    let mode_count = terms
        .iter()
        .zip(&reachable)
        .filter(|(term, reachable)| {
            **reachable
                && matches!(&term.form, TheoryImageTermFormV1::Apply { pathmap_mode: Some(_), .. })
        })
        .count();
    let mut nodes = empty_vec(
        reachable_count
            .checked_add(slot_count)
            .and_then(|count| count.checked_add(mode_count))
            .ok_or(TheoryImageCompileError::LengthOverflow)?,
    )?;
    let mut translated = vec![None; terms.len()];
    for (index, term) in terms.iter().enumerate() {
        if !reachable[index] {
            continue;
        }
        let node =
            match &term.form {
                TheoryImageTermFormV1::Slot(variable) => {
                    FlatPatternNode::Var(automaton_variable(*variable))
                },
                TheoryImageTermFormV1::Apply {
                    operator,
                    arguments,
                    slots,
                    remainder,
                    pathmap_mode,
                } => {
                    let marker = match (operator, pathmap_mode) {
                        (
                            TheoryImageOperatorV1::Collection {
                                sort,
                                kind: CollectionKind::PathMap,
                                ..
                            },
                            Some(mode),
                        ) => {
                            let marker = nodes.len();
                            nodes.push(FlatPatternNode::App {
                                op: TheoryImageOperatorV1::PathMapMode { sort: *sort, mode: *mode },
                                args: Vec::new(),
                            });
                            Some(marker)
                        },
                        (_, None) => None,
                        (_, Some(_)) => {
                            return Err(TheoryImageCompileError::UnknownReference {
                                kind: "PathMap mode on non-PathMap term",
                                name: format!("rule#{owner}:term#{index}"),
                            });
                        },
                    };
                    let child_count = slots
                        .len()
                        .checked_add(arguments.len())
                        .and_then(|count| count.checked_add(usize::from(marker.is_some())))
                        .ok_or(TheoryImageCompileError::LengthOverflow)?;
                    let mut children = empty_vec(child_count)?;
                    if let Some(marker) = marker {
                        children.push(marker);
                    }
                    for variable in slots {
                        let child = nodes.len();
                        nodes.push(FlatPatternNode::Var(automaton_variable(*variable)));
                        children.push(child);
                    }
                    for argument in arguments {
                        children.push(translated[argument.0 as usize].ok_or_else(|| {
                            TheoryImageCompileError::UnknownReference {
                                kind: "backward pattern term",
                                name: format!("#{}", argument.0),
                            }
                        })?);
                    }
                    match operator {
                        TheoryImageOperatorV1::Collection {
                            kind: CollectionKind::List, ..
                        } if remainder.is_some() => FlatPatternNode::OrderedCollection {
                            op: operator.clone(),
                            fixed: children,
                            rest: remainder.map(automaton_variable),
                        },
                        TheoryImageOperatorV1::Collection {
                            kind:
                                CollectionKind::Bag
                                | CollectionKind::Set
                                | CollectionKind::Map
                                | CollectionKind::PathMap,
                            ..
                        } => FlatPatternNode::UnorderedCollection {
                            op: operator.clone(),
                            fixed: children,
                            rest: remainder.map(automaton_variable),
                            retained: usize::from(marker.is_some()),
                        },
                        TheoryImageOperatorV1::Collection { .. } => {
                            FlatPatternNode::App { op: operator.clone(), args: children }
                        },
                        _ if remainder.is_some() => {
                            return Err(TheoryImageCompileError::UnknownReference {
                                kind: "non-collection pattern remainder",
                                name: format!("rule#{owner}"),
                            });
                        },
                        _ => FlatPatternNode::App { op: operator.clone(), args: children },
                    }
                },
                TheoryImageTermFormV1::Map { .. } => {
                    return Err(TheoryImageCompileError::UnknownReference {
                        kind: "collection comprehension in flat pattern",
                        name: format!("rule#{owner}:term#{index}"),
                    });
                },
            };
        let target = nodes.len();
        nodes.push(node);
        translated[index] = Some(target);
    }
    let root = if let Some(operator) = wrapper {
        let mut children = empty_vec(roots.len())?;
        for root in roots {
            children.push(translated[root.0 as usize].ok_or_else(|| {
                TheoryImageCompileError::UnknownReference {
                    kind: "pattern root",
                    name: format!("#{}", root.0),
                }
            })?);
        }
        let root = nodes.len();
        nodes.push(FlatPatternNode::App { op: operator, args: children });
        root
    } else {
        let [root] = roots else {
            return Err(TheoryImageCompileError::UnknownReference {
                kind: "pattern root arity",
                name: owner.to_string(),
            });
        };
        translated[root.0 as usize].ok_or_else(|| TheoryImageCompileError::UnknownReference {
            kind: "pattern root",
            name: format!("#{}", root.0),
        })?
    };
    Ok(FlatPattern { nodes, root })
}

fn automaton_variable(variable: TheoryVariableId) -> String {
    format!("v{}", variable.0)
}

fn parse_automaton_variable(name: &str) -> Result<TheoryVariableId, TheoryImageCompileError> {
    name.strip_prefix('v')
        .and_then(|digits| digits.parse::<u32>().ok())
        .map(TheoryVariableId)
        .ok_or_else(|| TheoryImageCompileError::InvalidAutomatonVariable { name: name.to_string() })
}

fn compile_actions(
    actions: &[SemanticActionV1],
    rules: &[TheoryRuleProgramV1],
    context: &CompileContext<'_>,
) -> Result<Vec<TheoryActionImageV1>, TheoryImageCompileError> {
    let mut output = empty_vec(actions.len())?;
    for (index, action) in actions.iter().enumerate() {
        if let TheoryRuleReferenceV1::Handler(name) = &action.transition {
            return Err(TheoryImageCompileError::UnknownReference {
                kind: "runtime handler",
                name: name.clone(),
            });
        }
        let transition_count = rules
            .iter()
            .filter(|rule| {
                action_names_rule(&action.transition, rule)
                    && rule.disposition == TheoryRuleDispositionV1::Executable
            })
            .count();
        let mut transitions = empty_vec(transition_count)?;
        for rule in rules {
            if action_names_rule(&action.transition, rule)
                && rule.disposition == TheoryRuleDispositionV1::Executable
            {
                transitions.push(rule.id);
            }
        }
        if transitions.is_empty() {
            return Err(TheoryImageCompileError::EmptyActionTransition {
                action: action.id.clone(),
            });
        }
        let mut domain = empty_vec(action.domain.len())?;
        for sort in &action.domain {
            domain.push(context.sort(sort)?);
        }
        output.push(TheoryActionImageV1 {
            id: TheoryActionId(checked_u32(index)?),
            domain,
            codomain: context.sort(&action.codomain)?,
            transitions,
            effect: context.effect(&action.effect)?,
            effect_class: action.effect_class,
            required_rights: action.required_rights.clone(),
            grade: context.sort(&action.grade)?,
            execution: compile_action_execution(&action.execution, context)?,
        });
    }
    Ok(output)
}

fn compile_action_execution(
    execution: &SemanticActionExecutionV1,
    context: &CompileContext<'_>,
) -> Result<TheoryActionExecutionImageV1, TheoryImageCompileError> {
    Ok(match execution {
        SemanticActionExecutionV1::OneStep => TheoryActionExecutionImageV1::OneStep,
        SemanticActionExecutionV1::Normalize {
            relation_sort,
            terminal_constructors,
            branching,
        } => {
            let mut terminals = empty_vec(terminal_constructors.len())?;
            for constructor in terminal_constructors {
                terminals.push(context.constructor(constructor)?);
            }
            TheoryActionExecutionImageV1::Normalize {
                relation_sort: context.sort(relation_sort)?,
                terminal_constructors: terminals,
                branching: *branching,
            }
        },
    })
}

fn action_names_rule(reference: &TheoryRuleReferenceV1, rule: &TheoryRuleProgramV1) -> bool {
    match (reference, rule.origin) {
        (TheoryRuleReferenceV1::Equation(name), TheoryRuleOriginV1::Equation { .. })
        | (TheoryRuleReferenceV1::Rewrite(name), TheoryRuleOriginV1::Rewrite { .. }) => {
            rule.name == *name
        },
        (TheoryRuleReferenceV1::Handler(_), _) => false,
        _ => false,
    }
}

fn checked_program_id(index: usize) -> Result<TheoryRuleProgramId, TheoryImageCompileError> {
    Ok(TheoryRuleProgramId(checked_u32(index)?))
}

fn checked_u32(value: usize) -> Result<u32, TheoryImageCompileError> {
    u32::try_from(value).map_err(|_| TheoryImageCompileError::LengthOverflow)
}

fn empty_vec<T>(capacity: usize) -> Result<Vec<T>, TheoryImageCompileError> {
    let mut output = Vec::new();
    output
        .try_reserve_exact(capacity)
        .map_err(|_| TheoryImageCompileError::Allocation)?;
    Ok(output)
}

fn clone_vec<T: Clone>(source: &[T]) -> Result<Vec<T>, TheoryImageCompileError> {
    let mut output = empty_vec(source.len())?;
    output.extend_from_slice(source);
    Ok(output)
}

#[cfg(test)]
mod tests {
    mod context_compilation;
    mod equation_section;
    mod evidence;
    mod graph_carrier;
    mod registration_storage;
    mod signature_laws;
    mod source_frame_scope;
    mod source_grade_binding;
    mod source_image_correspondence;
    mod stored_layouts;

    use super::*;
    use crate::semantic_transition_kernel::SemanticProjectionMatchRequest;
    use crate::{
        restore_theory_pattern_automaton, theory_operator_to_machine,
        SemanticActionExecutionRequest, SemanticActionMatchRequest, SemanticGuardDecision,
        SemanticGuardEvaluator, SemanticGuardRequest, SemanticInputDecision, SemanticInputLimits,
        SemanticJudgmentDecision, SemanticJudgmentHeadDecision, SemanticJudgmentHeadRequest,
        SemanticJudgmentLimits, SemanticJudgmentProofRequest, SemanticMatchDecision,
        SemanticMatchRefutation, SemanticMatchUndetermined, SemanticProjectionDecision,
        SemanticProjectionExecutionRequest, SemanticRelationExecutionRequest,
        SemanticResourceReceipt, SemanticTransitionDecision, SemanticTransitionInput,
        SemanticTransitionLimits, SemanticTransitionMatcher,
    };
    use dovetail::egraph::{EClassId, EGraph, ENode};
    use mettail_grammar_core::{
        Associativity, BuiltinCarrier, CanonicalValue, Carrier, Category, CategoryId,
        CheckedFiniteGradeRosterV2, ConstructorId, DirectedProjectionRuleV1, EffectDeclV1,
        FieldSource, FiniteGradeRosterErrorV2, FundingProjectionSelectorV2, GrammarCoreV1,
        JudgmentAtomV1, JudgmentDecisionV1, JudgmentDeclV1, JudgmentRuleV1,
        LanguageCoreValidationError, LanguageRight, LanguageRights, Precedence, Production,
        ProductionClass, ProductionId, ProjectedLanguageCoreV1, ProjectionBodyV1,
        ProjectionDirectionV1, ProjectionHostEndpointV1, ProjectionHostSignatureV1,
        ProjectionRelationBodyImageV1, ReductionPlan, SemanticEffectClassV1,
        SemanticNormalizationBranchingV1, SyntaxItem, TheoryConstructorV1, TheoryEquationV1,
        TheoryLiteralCarrierV1, TheoryLiteralV1, TheoryPremiseId, TheoryPremiseNodeV1,
        TheoryProfileV1, TheoryProjectionV1, TheoryRewriteV1, TheoryRuleOriginV1, TheorySortV1,
        TheoryTermNodeV1, TheoryValidationError, TheoryVariableRoleV1, TheoryVariableV1,
        LANGUAGE_CORE_ABI_CURRENT, PROJECTED_LANGUAGE_CORE_ABI_V1,
    };
    use proptest::prelude::*;

    fn production(
        id: u32,
        label: &str,
        syntax: Vec<SyntaxItem>,
        fields: Vec<FieldSource>,
    ) -> (Production, ReductionPlan) {
        let input_arity = u16::try_from(fields.len()).expect("small fixture arity");
        (
            Production {
                authored: None,
                id: ProductionId(id),
                constructor: ConstructorId(id),
                label: label.into(),
                result: CategoryId(0),
                syntax,
                precedence: Precedence {
                    binding_power: None,
                    associativity: Associativity::NonAssociative,
                    shares_previous_level: false,
                },
                classification: ProductionClass::default(),
                reduction: id,
                provenance: None,
            },
            ReductionPlan {
                output_category: CategoryId(0),
                constructor: ConstructorId(id),
                input_arity,
                fields,
                evaluation: None,
                evaluation_mode: None,
                tier: None,
            },
        )
    }

    fn term_variable(id: u32) -> TheoryTermNodeV1 {
        TheoryTermNodeV1 {
            sort: "Expr".into(),
            form: TheoryTermFormV1::Variable(TheoryVariableId(id)),
        }
    }

    fn term_constructor(name: &str, arguments: Vec<TheoryTermId>) -> TheoryTermNodeV1 {
        TheoryTermNodeV1 {
            sort: "Expr".into(),
            form: TheoryTermFormV1::Constructor { constructor: name.into(), arguments },
        }
    }

    fn variable(id: u32, name: &str) -> TheoryVariableV1 {
        TheoryVariableV1 {
            id: TheoryVariableId(id),
            name: name.into(),
            sort: "Expr".into(),
            role: TheoryVariableRoleV1::Input,
            context_index: None,
            binding_role:
                mettail_grammar_core::rewrite_family::binding_roles::BindingRole::OrdinaryValue,
            dependency_scope: Vec::new(),
            local_binder: false,
        }
    }

    fn fixture() -> LanguageCoreV1 {
        let mut grammar = GrammarCoreV1::new("TheoryFixture");
        grammar.categories.push(Category {
            id: CategoryId(0),
            name: "Expr".into(),
            carrier: Carrier::Dynamic,
            primary: true,
            admits_variables: true,
            scalar: None,
        });
        let specifications = [
            production(0, "Zero", Vec::new(), Vec::new()),
            production(
                1,
                "Wrap",
                vec![SyntaxItem::Category {
                    category: CategoryId(0),
                    slot: "value".into(),
                }],
                vec![FieldSource::Input(0)],
            ),
            production(
                2,
                "Add",
                vec![
                    SyntaxItem::Category {
                        category: CategoryId(0),
                        slot: "left".into(),
                    },
                    SyntaxItem::Category {
                        category: CategoryId(0),
                        slot: "right".into(),
                    },
                ],
                vec![FieldSource::Input(0), FieldSource::Input(1)],
            ),
        ];
        for (production, reduction) in specifications {
            grammar.productions.push(production);
            grammar.reductions.push(reduction);
        }

        let commutative = TheoryRuleArenaV1 {
            variables: vec![variable(0, "x"), variable(1, "y")],
            terms: vec![
                term_variable(0),
                term_variable(1),
                term_constructor("Add", vec![TheoryTermId(0), TheoryTermId(1)]),
                term_constructor("Add", vec![TheoryTermId(1), TheoryTermId(0)]),
            ],
            premises: Vec::new(),
            premise_roots: Vec::new(),
        };
        let add_zero = TheoryRuleArenaV1 {
            variables: vec![variable(0, "x")],
            terms: vec![
                term_variable(0),
                term_constructor("Zero", Vec::new()),
                term_constructor("Add", vec![TheoryTermId(1), TheoryTermId(0)]),
            ],
            premises: Vec::new(),
            premise_roots: Vec::new(),
        };

        let mut theory = mettail_grammar_core::TheoryCoreV1::structural();
        theory.profile = TheoryProfileV1::Oslf;
        theory.sorts.push(TheorySortV1 {
            name: "Expr".into(),
            kind: TheorySortKindV1::Syntax { literal: None },
        });
        theory.constructors = vec![
            TheoryConstructorV1 {
                name: "Zero".into(),
                domain: Vec::new(),
                codomain: "Expr".into(),
            },
            TheoryConstructorV1 {
                name: "Wrap".into(),
                domain: vec!["Expr".into()],
                codomain: "Expr".into(),
            },
            TheoryConstructorV1 {
                name: "Add".into(),
                domain: vec!["Expr".into(), "Expr".into()],
                codomain: "Expr".into(),
            },
        ];
        theory.equations.push(TheoryEquationV1 {
            name: "commutative".into(),
            arena: commutative,
            left: TheoryTermId(2),
            right: TheoryTermId(3),
        });
        theory.rewrites.push(TheoryRewriteV1 {
            name: "add-zero".into(),
            arena: add_zero,
            left: TheoryTermId(2),
            right: TheoryTermId(0),
        });
        theory.effects.push(EffectDeclV1 {
            name: "pure".into(),
            class: SemanticEffectClassV1::Pure,
            requires: Vec::new(),
            emits: Vec::new(),
        });
        theory.actions.push(SemanticActionV1 {
            id: "reduce-add-zero".into(),
            domain: vec!["Expr".into()],
            codomain: "Expr".into(),
            transition: TheoryRuleReferenceV1::Rewrite("add-zero".into()),
            effect: "pure".into(),
            effect_class: SemanticEffectClassV1::Pure,
            required_rights: LanguageRights::from_rights([LanguageRight::Reduce]),
            grade: "Expr".into(),
            execution: mettail_grammar_core::SemanticActionExecutionV1::OneStep,
        });
        LanguageCoreV1 {
            abi: LANGUAGE_CORE_ABI_CURRENT,
            grammar,
            theory,
        }
    }

    fn costed_fixture() -> LanguageCoreV1 {
        let mut language = fixture();
        // A theory may construct an internal value of a syntax sort without
        // exposing a new parser production for that value.
        language.theory.constructors.push(TheoryConstructorV1 {
            name: "InternalExpr".into(),
            domain: Vec::new(),
            codomain: "Expr".into(),
        });
        for name in ["Sig", "Stack", "Wrapped", "Located", "Channel", "Datum", "Continuation"] {
            language.theory.sorts.push(TheorySortV1 {
                name: name.into(),
                kind: TheorySortKindV1::Opaque { abi: format!("test/{name}/1") },
            });
        }
        language.theory.constructors.push(TheoryConstructorV1 {
            name: "SigUnit".into(),
            domain: Vec::new(),
            codomain: "Sig".into(),
        });
        language.theory.constructors.push(TheoryConstructorV1 {
            name: "SigProduct".into(),
            domain: vec!["Sig".into(), "Sig".into()],
            codomain: "Sig".into(),
        });
        language.theory.rewrites[0]
            .arena
            .terms
            .push(TheoryTermNodeV1 {
                sort: "Sig".into(),
                form: TheoryTermFormV1::Constructor {
                    constructor: "SigUnit".into(),
                    arguments: Vec::new(),
                },
            });
        language.theory.actions[0].grade = "Sig".into();
        language.theory.interactive = Some(mettail_grammar_core::InteractiveDeclV1 {
            cut: "cut".into(),
            channel_sort: "Channel".into(),
            datum_sort: "Datum".into(),
            continuation_sort: "Continuation".into(),
        });
        language.theory.continued = Some(mettail_grammar_core::ContinuedDeclV1 {
            k: "K".into(),
            kp: "Kp".into(),
            ke: "Ke".into(),
            k_prime: "KPrime".into(),
            near: "near".into(),
            compute: "compute".into(),
            section: "section".into(),
            wrappability: "wrappable".into(),
            quote_faithfulness: "quote_faithful".into(),
        });
        language.theory.cost = Some(mettail_grammar_core::CostDeclV1 {
            base: "G".into(),
            signature_sort: "Sig".into(),
            stack_sort: "Stack".into(),
            wrapped_sort: "Wrapped".into(),
            located_sort: "Located".into(),
            product: "SigProduct".into(),
            unit: "SigUnit".into(),
            rules: vec!["R1".into()],
            grade_rules: vec![mettail_grammar_core::CostGradeRuleV1 {
                rewrite: "add-zero".into(),
                term: TheoryTermId(3),
            }],
            eta: "eta".into(),
            mu: "mu".into(),
            map: "map".into(),
            laws: Vec::new(),
        });
        language
    }

    #[test]
    fn checked_cost_image_binds_grade_root_to_source_exact_rewrite() {
        let language = costed_fixture();
        let limits = TheoryImageAdmissionLimits::default();
        let semantic = compile_theory_semantic_image(&language, limits).expect("semantic image");
        assert_eq!(semantic.constructors[3].grammar, None);
        assert_eq!(semantic.constructors[4].grammar, None);
        assert_eq!(semantic.constructors[5].grammar, None);
        let mut forged_binding = semantic.clone();
        forged_binding.constructors[3].grammar = semantic.constructors[0].grammar;
        assert!(forged_binding.validate(&language, limits).is_err());
        let cost = mettail_grammar_core::CostImageV1::compile(&language, &semantic, limits)
            .expect("cost image compilation")
            .expect("costed profile");
        let verified = cost
            .verified(&language, &semantic, limits)
            .expect("checked cost image");
        assert_eq!(verified.grade_root(semantic.rules[2].id), Some(TheoryTermId(3)));
        assert_eq!(verified.grade_root(semantic.rules[0].id), None);
        assert_eq!(verified.unit_constructor(), mettail_grammar_core::TheoryConstructorId(4));
        assert_eq!(verified.product_constructor(), mettail_grammar_core::TheoryConstructorId(5));
        assert_eq!(verified.fingerprint(), cost.fingerprint());

        let bytes = cost
            .encode(&language, &semantic, limits)
            .expect("flat image encoding");
        let decoded =
            mettail_grammar_core::CostImageV1::decode(&bytes, &language, &semantic, limits)
                .expect("source-exact image decode");
        assert_eq!(decoded, cost);
        assert_eq!(decoded.fingerprint(), cost.fingerprint());

        let mut forged = cost.clone();
        forged.rules[0].grade_term = TheoryTermId(0);
        assert!(matches!(
            forged.validate(&language, &semantic, limits),
            Err(mettail_grammar_core::CostImageError::RuleMismatch(0))
        ));
        let mut forged_product = cost.clone();
        forged_product.product_constructor = forged_product.unit_constructor;
        assert!(matches!(
            forged_product.validate(&language, &semantic, limits),
            Err(mettail_grammar_core::CostImageError::SignatureConstructorMismatch("product"))
        ));
        let mut bad_fingerprint = bytes.clone();
        bad_fingerprint[10] ^= 1;
        assert!(matches!(
            mettail_grammar_core::CostImageV1::decode(
                &bad_fingerprint,
                &language,
                &semantic,
                limits
            ),
            Err(mettail_grammar_core::CostImageError::FingerprintMismatch("language"))
        ));
        assert!(matches!(
            mettail_grammar_core::CostImageV1::decode(
                &bytes[..bytes.len() - 1],
                &language,
                &semantic,
                limits
            ),
            Err(mettail_grammar_core::CostImageError::InvalidEncoding)
        ));
    }

    fn check_cost_source_admission_case(
        equation_count: usize,
        rewrite_count: usize,
        product_first: bool,
        reverse_grade_declarations: bool,
    ) -> Result<(), proptest::test_runner::TestCaseError> {
        let mut language = costed_fixture();
        let equation = language.theory.equations[0].clone();
        let mut rewrite = language.theory.rewrites[0].clone();
        let unit_root = TheoryTermId(3);
        let product_root = TheoryTermId(rewrite.arena.terms.len() as u32);
        rewrite.arena.terms.push(TheoryTermNodeV1 {
            sort: "Sig".into(),
            form: TheoryTermFormV1::Constructor {
                constructor: "SigProduct".into(),
                arguments: vec![unit_root, unit_root],
            },
        });
        language.theory.constructors.push(TheoryConstructorV1 {
            name: "RetainGradeRoots".into(),
            domain: vec!["Expr".into(), "Sig".into()],
            codomain: "Expr".into(),
        });
        let right = TheoryTermId(rewrite.arena.terms.len() as u32);
        rewrite
            .arena
            .terms
            .push(term_constructor("RetainGradeRoots", vec![rewrite.right, product_root]));
        rewrite.right = right;
        language.theory.actions.clear();
        language.theory.equations = (0..equation_count)
            .map(|index| {
                let mut equation = equation.clone();
                equation.name = format!("commutative-{index}");
                equation
            })
            .collect();
        language.theory.rewrites = (0..rewrite_count)
            .map(|index| {
                let mut rewrite = rewrite.clone();
                rewrite.name = format!("retain-grade-roots-{index}");
                rewrite
            })
            .collect();
        let mut grade_rules: Vec<_> = language
            .theory
            .rewrites
            .iter()
            .enumerate()
            .map(|(index, rewrite)| mettail_grammar_core::CostGradeRuleV1 {
                rewrite: rewrite.name.clone(),
                term: if product_first ^ (index % 2 == 1) {
                    product_root
                } else {
                    unit_root
                },
            })
            .collect();
        if reverse_grade_declarations {
            grade_rules.reverse();
        }
        language
            .theory
            .cost
            .as_mut()
            .expect("cost declaration")
            .grade_rules = grade_rules;
        language
            .validate()
            .expect("bounded source roster is valid, including no rewrites");
        let limits = TheoryImageAdmissionLimits::default();
        let semantic = compile_theory_semantic_image(&language, limits)
            .expect("bounded source roster compiles");
        let cost = mettail_grammar_core::CostImageV1::compile(&language, &semantic, limits)
            .expect("bounded cost image compiles")
            .expect("a cost declaration retains its image even with no rewrites");
        let verified = cost
            .verified(&language, &semantic, limits)
            .expect("source-exact image");
        prop_assert_eq!(semantic.rules.len(), 2 * equation_count + rewrite_count);
        prop_assert_eq!(cost.rules.len(), rewrite_count);
        let first_missing_program =
            TheoryRuleProgramId((2 * equation_count + rewrite_count) as u32);
        prop_assert_eq!(verified.grade_root(first_missing_program), None);
        if rewrite_count == 0 {
            let mut extra = cost.clone();
            extra.rules.push(mettail_grammar_core::CostRuleImageV1 {
                program: first_missing_program,
                grade_term: unit_root,
            });
            prop_assert_eq!(
                extra.validate(&language, &semantic, limits),
                Err(mettail_grammar_core::CostImageError::RuleCountMismatch)
            );
        }
        for source in 0..equation_count {
            for (offset, direction) in
                [TheoryRuleDirectionV1::Forward, TheoryRuleDirectionV1::Reverse]
                    .into_iter()
                    .enumerate()
            {
                let program = &semantic.rules[2 * source + offset];
                prop_assert_eq!(
                    program.origin,
                    TheoryRuleOriginV1::Equation { source: source as u32, direction }
                );
                prop_assert_eq!(verified.grade_root(program.id), None);
            }
        }
        for source in 0..rewrite_count {
            let program = &semantic.rules[2 * equation_count + source];
            let declared = language
                .theory
                .cost
                .as_ref()
                .unwrap()
                .grade_rules
                .iter()
                .find(|grade| grade.rewrite == language.theory.rewrites[source].name)
                .expect("each source rewrite has one named grade declaration");
            prop_assert_eq!(program.id, TheoryRuleProgramId((2 * equation_count + source) as u32));
            prop_assert_eq!(program.origin, TheoryRuleOriginV1::Rewrite { source: source as u32 });
            prop_assert_eq!(&program.name, &declared.rewrite);
            prop_assert_eq!(cost.rules[source].program, program.id);
            prop_assert_eq!(cost.rules[source].grade_term, declared.term);
            prop_assert_eq!(verified.grade_root(program.id), Some(declared.term));
            for root in [unit_root, product_root] {
                prop_assert_eq!(program.terms[root.0 as usize].sort, verified.grade_sort());
            }

            let mut wrong_root = cost.clone();
            wrong_root.rules[source].grade_term = if declared.term == unit_root {
                product_root
            } else {
                unit_root
            };
            prop_assert!(
                matches!(wrong_root.validate(&language, &semantic, limits),
                    Err(mettail_grammar_core::CostImageError::RuleMismatch(index)) if index == source),
                "another well-sorted root is not the declared source root"
            );
            for equation_program in &semantic.rules[..2 * equation_count] {
                let mut wrong_program = cost.clone();
                wrong_program.rules[source].program = equation_program.id;
                prop_assert!(wrong_program
                    .validate(&language, &semantic, limits)
                    .is_err());
            }

            let mut omitted = cost.clone();
            omitted.rules.remove(source);
            prop_assert!(omitted.validate(&language, &semantic, limits).is_err());
            let mut extra = cost.clone();
            extra.rules.push(cost.rules[source].clone());
            prop_assert!(extra.validate(&language, &semantic, limits).is_err());
            if rewrite_count > 1 {
                let other = (source + 1) % rewrite_count;
                let mut wrong_program = cost.clone();
                wrong_program.rules[source].program = cost.rules[other].program;
                prop_assert!(wrong_program
                    .validate(&language, &semantic, limits)
                    .is_err());
                let mut duplicate = cost.clone();
                duplicate.rules[source] = cost.rules[other].clone();
                prop_assert!(duplicate.validate(&language, &semantic, limits).is_err());
                let mut reordered = cost.clone();
                reordered.rules.swap(source, other);
                prop_assert!(reordered.validate(&language, &semantic, limits).is_err());
            }
        }
        Ok(())
    }

    #[test]
    fn checked_cost_source_admission_covers_empty_and_boundary_rosters() {
        for (equations, rewrites) in [(0, 0), (3, 0), (0, 1), (3, 4)] {
            for product_first in [false, true] {
                for reverse_grade_declarations in [false, true] {
                    check_cost_source_admission_case(
                        equations,
                        rewrites,
                        product_first,
                        reverse_grade_declarations,
                    )
                    .expect("source admission boundary case");
                }
            }
        }
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(64))]

        #[test]
        fn checked_cost_source_admission_preserves_origins_and_exact_grade_roots(
            equation_count in 0usize..=3,
            rewrite_count in 0usize..=4,
            product_first in any::<bool>(),
            reverse_grade_declarations in any::<bool>(),
        ) {
            check_cost_source_admission_case(
                equation_count,
                rewrite_count,
                product_first,
                reverse_grade_declarations,
            )?;
        }
    }

    #[test]
    fn checked_cost_rewrite_step_emits_exact_grade_or_nothing() {
        let language = costed_fixture();
        let admission = TheoryImageAdmissionLimits::default();
        let image = compile_theory_semantic_image(&language, admission).expect("semantic image");
        let cost = mettail_grammar_core::CostImageV1::compile(&language, &image, admission)
            .expect("cost compilation")
            .expect("costed profile");
        let verified = cost
            .verified(&language, &image, admission)
            .expect("verified cost image");
        let matcher = SemanticTransitionMatcher::restore(&image).expect("restore matcher");
        let rights = LanguageRights::from_rights([LanguageRight::Reduce]);
        let request = |work| SemanticRelationExecutionRequest {
            image: &image,
            relation_sort: TheorySortId(0),
            granted_rights: &rights,
            input: normalization_input(TheoryConstructorId(0), 1),
            limits: SemanticTransitionLimits { work, ..normalization_limits() },
        };

        assert!(matches!(
            matcher
                .execute_rewrite_step_roster_accounted(request(100_000), || false)
                .0,
            SemanticTransitionDecision::Undetermined {
                reason: SemanticMatchUndetermined::ResourceGradeUnavailable,
                ..
            }
        ));

        let (decision, used) = matcher.execute_costed_rewrite_step_roster_accounted(
            request(100_000),
            verified,
            || false,
        );
        let SemanticTransitionDecision::ProvenSteps(mut roster) = decision else {
            panic!("checked cost roster must publish only complete evidence")
        };
        assert_eq!(roster.work, used);
        assert_eq!(roster.occurrences.len(), 1);
        let mut grade_graph = EGraph::new();
        let unit = grade_graph.add(ENode::leaf(theory_operator_to_machine(
            &TheoryImageOperatorV1::Constructor(verified.unit_constructor()),
        )));
        let grade_input = match SemanticTransitionInput::admit(
            grade_graph,
            unit,
            SemanticInputLimits {
                work: 10_000,
                nodes: 64,
                bytes: 64 * 1024,
            },
            || false,
        ) {
            SemanticInputDecision::Proven(input) => input,
            _ => panic!("admit declared unit constructor"),
        };
        assert_eq!(
            roster.occurrences[0].resource,
            SemanticResourceReceipt::Checked {
                grade_sort: verified.grade_sort(),
                grade: grade_input.exact_key().as_bytes().to_vec(),
                cost_image_fingerprint: verified.fingerprint(),
            }
        );
        let (grade_decision, grade_work) = roster.admit_grade_at(
            0,
            SemanticInputLimits {
                work: 10_000,
                nodes: 64,
                bytes: 64 * 1024,
            },
            || false,
        );
        let SemanticInputDecision::Proven(retained_grade) = grade_decision else {
            panic!("kernel-retained grade must be a checked projection input")
        };
        assert_eq!(retained_grade.exact_key(), grade_input.exact_key());
        assert_eq!(retained_grade.admission_work(), grade_work);
        assert!(matches!(
            matcher
                .execute_costed_rewrite_step_roster_accounted(
                    request(used.saturating_sub(1)),
                    verified,
                    || false,
                )
                .0,
            SemanticTransitionDecision::Undetermined { .. }
        ));
        roster.occurrences[0].resource = SemanticResourceReceipt::Checked {
            grade_sort: verified.grade_sort(),
            grade: b"forged-grade-key".to_vec(),
            cost_image_fingerprint: verified.fingerprint(),
        };
        assert!(matches!(
            roster
                .admit_grade_at(
                    0,
                    SemanticInputLimits {
                        work: 10_000,
                        nodes: 64,
                        bytes: 64 * 1024
                    },
                    || false,
                )
                .0,
            SemanticInputDecision::Undetermined {
                reason: SemanticMatchUndetermined::InvalidImageEvidence,
                ..
            }
        ));
    }

    #[test]
    fn checked_cost_named_action_retains_its_source_grade_and_kernel_work_bound() {
        let language = costed_fixture();
        let admission = TheoryImageAdmissionLimits::default();
        let image = compile_theory_semantic_image(&language, admission).expect("semantic image");
        let cost = mettail_grammar_core::CostImageV1::compile(&language, &image, admission)
            .expect("cost compilation")
            .expect("costed profile");
        let verified = cost
            .verified(&language, &image, admission)
            .expect("verified cost image");
        let matcher = SemanticTransitionMatcher::restore(&image).expect("restore matcher");
        let rights = LanguageRights::from_rights([LanguageRight::Reduce]);
        let request = |work| SemanticActionExecutionRequest {
            image: &image,
            action: image.actions[0].id,
            granted_rights: &rights,
            input: normalization_input(TheoryConstructorId(0), 1),
            limits: SemanticTransitionLimits { work, ..normalization_limits() },
        };
        assert!(matches!(
            matcher
                .execute_action_accounted(request(100_000), || false)
                .0,
            SemanticTransitionDecision::Undetermined {
                reason: SemanticMatchUndetermined::ResourceGradeUnavailable,
                ..
            }
        ));
        let (decision, work) =
            matcher.execute_costed_action_accounted(request(100_000), verified, || false);
        let SemanticTransitionDecision::Proven(mut proven) = decision else {
            panic!("costed named action must publish a checked grade")
        };
        assert_eq!(proven.work, work);
        assert_eq!(proven.transitions.len(), 1);
        let SemanticResourceReceipt::Checked {
            grade_sort,
            grade,
            cost_image_fingerprint,
        } = &proven.transitions[0].receipt.resource
        else {
            panic!("costed action cannot publish an ungraded transition")
        };
        assert_eq!(*grade_sort, verified.grade_sort());
        assert_eq!(*cost_image_fingerprint, verified.fingerprint());
        let (admitted, used) = proven.admit_grade_at(
            0,
            SemanticInputLimits {
                work: 10_000,
                nodes: 64,
                bytes: 64 * 1024,
            },
            || false,
        );
        let SemanticInputDecision::Proven(admitted) = admitted else {
            panic!("named action retained grade must readmit")
        };
        assert_eq!(admitted.exact_key().as_bytes(), grade);
        assert_eq!(admitted.admission_work(), used);
        assert!(matches!(
            matcher
                .execute_costed_action_accounted(request(work.saturating_sub(1)), verified, || {
                    false
                })
                .0,
            SemanticTransitionDecision::Undetermined { .. }
        ));
        proven.transitions[0].receipt.resource = SemanticResourceReceipt::NoSemanticGrade;
        assert!(matches!(
            proven
                .admit_grade_at(
                    0,
                    SemanticInputLimits {
                        work: 10_000,
                        nodes: 64,
                        bytes: 64 * 1024
                    },
                    || false,
                )
                .0,
            SemanticInputDecision::Undetermined {
                reason: SemanticMatchUndetermined::ResourceGradeUnavailable,
                ..
            }
        ));
    }

    #[test]
    fn checked_cost_roster_keeps_equal_output_distinct_rewrite_proofs() {
        let mut language = costed_fixture();
        let mut second = language.theory.rewrites[0].clone();
        second.name = "same-output-other-proof".into();
        language.theory.rewrites.push(second);
        language
            .theory
            .cost
            .as_mut()
            .expect("cost declaration")
            .grade_rules
            .push(mettail_grammar_core::CostGradeRuleV1 {
                rewrite: "same-output-other-proof".into(),
                term: TheoryTermId(3),
            });
        let admission = TheoryImageAdmissionLimits::default();
        let image = compile_theory_semantic_image(&language, admission).expect("semantic image");
        let cost = mettail_grammar_core::CostImageV1::compile(&language, &image, admission)
            .expect("cost compilation")
            .expect("costed profile");
        let verified = cost
            .verified(&language, &image, admission)
            .expect("verified cost image");
        let matcher = SemanticTransitionMatcher::restore(&image).expect("restore matcher");
        let rights = LanguageRights::from_rights([LanguageRight::Reduce]);
        let (decision, work) = matcher.execute_costed_rewrite_step_roster_accounted(
            SemanticRelationExecutionRequest {
                image: &image,
                relation_sort: TheorySortId(0),
                granted_rights: &rights,
                input: normalization_input(TheoryConstructorId(0), 1),
                limits: SemanticTransitionLimits { work: 100_000, ..normalization_limits() },
            },
            verified,
            || false,
        );
        let SemanticTransitionDecision::ProvenSteps(roster) = decision else {
            panic!("both source-exact rewrite proofs must be published")
        };
        assert_eq!(roster.work, work);
        assert_eq!(roster.occurrences.len(), 2);
        assert_eq!(roster.occurrences[0].receipt.after, roster.occurrences[1].receipt.after);
        assert_ne!(roster.occurrences[0].receipt.rule, roster.occurrences[1].receipt.rule);
        for index in 0..roster.occurrences.len() {
            let SemanticResourceReceipt::Checked {
                grade_sort,
                cost_image_fingerprint,
                grade,
            } = &roster.occurrences[index].resource
            else {
                panic!("each proof needs its own checked grade")
            };
            assert_eq!(*grade_sort, verified.grade_sort());
            assert_eq!(*cost_image_fingerprint, verified.fingerprint());
            let (decision, _) = roster.admit_grade_at(
                index,
                SemanticInputLimits {
                    work: 10_000,
                    nodes: 64,
                    bytes: 64 * 1024,
                },
                || false,
            );
            let SemanticInputDecision::Proven(input) = decision else {
                panic!("each proof's retained grade must be authentic")
            };
            assert_eq!(input.exact_key().as_bytes(), grade);
        }
    }

    #[test]
    fn checked_cost_normalization_keeps_selected_equal_output_proof_and_ordered_product() {
        let mut language = costed_fixture();
        language.theory.actions[0].execution = SemanticActionExecutionV1::Normalize {
            relation_sort: "Expr".into(),
            terminal_constructors: vec!["Zero".into()],
            branching: SemanticNormalizationBranchingV1::FairAllNormalForms,
        };
        let mut second = language.theory.rewrites[0].clone();
        second.name = "same-output-nonunit-proof".into();
        second.arena.terms.push(TheoryTermNodeV1 {
            sort: "Sig".into(),
            form: TheoryTermFormV1::Constructor {
                constructor: "SigProduct".into(),
                arguments: vec![TheoryTermId(3), TheoryTermId(3)],
            },
        });
        language.theory.rewrites.push(second);
        language
            .theory
            .cost
            .as_mut()
            .expect("cost declaration")
            .grade_rules
            .push(mettail_grammar_core::CostGradeRuleV1 {
                rewrite: "same-output-nonunit-proof".into(),
                term: TheoryTermId(4),
            });
        let admission = TheoryImageAdmissionLimits::default();
        let image = compile_theory_semantic_image(&language, admission).expect("semantic image");
        let cost = mettail_grammar_core::CostImageV1::compile(&language, &image, admission)
            .expect("cost compilation")
            .expect("costed profile");
        let verified = cost
            .verified(&language, &image, admission)
            .expect("verified cost image");
        let matcher = SemanticTransitionMatcher::restore(&image).expect("restore matcher");
        let rights = LanguageRights::from_rights([LanguageRight::Reduce]);
        let (decision, work) = matcher.execute_costed_action_accounted(
            SemanticActionExecutionRequest {
                image: &image,
                action: image.actions[0].id,
                granted_rights: &rights,
                input: normalization_input(TheoryConstructorId(0), 2),
                limits: normalization_limits(),
            },
            verified,
            || false,
        );
        let SemanticTransitionDecision::Proven(proven) = decision else {
            panic!("checked normalization must retain both source proofs")
        };
        assert_eq!(proven.work, work);
        assert_eq!(proven.transitions.len(), 2);
        let mut selected_proofs = Vec::new();
        for (index, transition) in proven.transitions.iter().enumerate() {
            let SemanticResourceReceipt::CheckedTraceV2 {
                grade_sort,
                grade,
                cost_image_fingerprint,
                entry_grade,
                hops,
            } = &transition.receipt.resource
            else {
                panic!("normalization must publish checked V2 trace")
            };
            assert_eq!(*grade_sort, verified.grade_sort());
            assert_eq!(*cost_image_fingerprint, verified.fingerprint());
            assert_eq!(hops.len(), 1);
            assert_eq!(hops[0].exhaustive_proofs.len(), 2);
            selected_proofs.push(hops[0].selected_proof);
            assert_ne!(hops[0].exhaustive_proofs[0].grade, hops[0].exhaustive_proofs[1].grade);
            assert_eq!(hops[0].before, transition.receipt.normalization_hops[0].before);
            assert_eq!(hops[0].after, transition.receipt.normalization_hops[0].after);
            let (admitted, _) = proven.admit_grade_at(
                index,
                SemanticInputLimits {
                    work: 10_000,
                    nodes: 64,
                    bytes: 64 * 1024,
                },
                || false,
            );
            let SemanticInputDecision::Proven(admitted) = admitted else {
                panic!("ordered product must remain an authentic egraph grade")
            };
            assert_eq!(admitted.exact_key().as_bytes(), grade);
            assert_ne!(entry_grade, grade);
            let mut expected_graph = EGraph::new();
            let unit = expected_graph.add(ENode::leaf(theory_operator_to_machine(
                &TheoryImageOperatorV1::Constructor(verified.unit_constructor()),
            )));
            let hop_grade = if hops[0].selected_proof == 0 {
                unit
            } else {
                expected_graph.add(ENode::new(
                    theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(
                        verified.product_constructor(),
                    )),
                    vec![unit, unit],
                ))
            };
            let expected_root = expected_graph.add(ENode::new(
                theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(
                    verified.product_constructor(),
                )),
                vec![unit, hop_grade],
            ));
            let SemanticInputDecision::Proven(expected) = SemanticTransitionInput::admit(
                expected_graph,
                expected_root,
                SemanticInputLimits {
                    work: 10_000,
                    nodes: 64,
                    bytes: 64 * 1024,
                },
                || false,
            ) else {
                panic!("declared product fixture must admit")
            };
            assert_eq!(expected.exact_key().as_bytes(), grade);
        }
        assert_ne!(proven.transitions[0].receipt.resource, proven.transitions[1].receipt.resource,);
        selected_proofs.sort_unstable();
        assert_eq!(selected_proofs, [0, 1]);
    }

    #[test]
    fn checked_cost_projection_dispatch_is_ungraded_only_for_selected_appended_rule() {
        let base = costed_fixture();
        let host = ProjectionHostSignatureV1 {
            signature_fingerprint: [7; 32],
            codec_profile_fingerprint: [9; 32],
            sorts: vec![TheorySortV1 {
                name: "Bool".into(),
                kind: TheorySortKindV1::Syntax { literal: None },
            }],
            constructors: vec![TheoryConstructorV1 {
                name: "Yes".into(),
                domain: Vec::new(),
                codomain: "Bool".into(),
            }],
        };
        let projected = ProjectedLanguageCoreV1 {
            abi: PROJECTED_LANGUAGE_CORE_ABI_V1,
            base: base.clone(),
            projections: vec![TheoryProjectionV1 {
                name: "grade_to_host".into(),
                guest_category: "Sig".into(),
                host: ProjectionHostEndpointV1 {
                    signature_fingerprint: host.signature_fingerprint,
                    category: "Bool".into(),
                    codec_profile_fingerprint: host.codec_profile_fingerprint,
                },
                directions: vec![ProjectionDirectionV1::GuestToHost],
                body: ProjectionBodyV1::Rules(vec![DirectedProjectionRuleV1 {
                    direction: ProjectionDirectionV1::GuestToHost,
                    source_occurrence: 0,
                    rule: TheoryRewriteV1 {
                        name: "unit_to_yes".into(),
                        arena: TheoryRuleArenaV1 {
                            variables: Vec::new(),
                            terms: vec![
                                TheoryTermNodeV1 {
                                    sort: "Sig".into(),
                                    form: TheoryTermFormV1::Constructor {
                                        constructor: "SigUnit".into(),
                                        arguments: Vec::new(),
                                    },
                                },
                                TheoryTermNodeV1 {
                                    sort: "host::Bool".into(),
                                    form: TheoryTermFormV1::Constructor {
                                        constructor: "host::Yes".into(),
                                        arguments: Vec::new(),
                                    },
                                },
                            ],
                            premises: Vec::new(),
                            premise_roots: Vec::new(),
                        },
                        left: TheoryTermId(0),
                        right: TheoryTermId(1),
                    },
                }]),
            }],
        };
        let admission = TheoryImageAdmissionLimits::default();
        let (source_image, image) =
            compile_projected_theory_semantic_image_with_base(&projected, &host, admission)
                .expect("costed projected image");
        let cost = mettail_grammar_core::CostImageV1::compile(&base, &source_image, admission)
            .expect("cost image")
            .expect("costed profile");
        let verified = cost
            .verified(&base, &source_image, admission)
            .expect("cost owner");
        let source_matcher =
            SemanticTransitionMatcher::restore(&source_image).expect("source matcher");
        let source_rights = LanguageRights::from_rights([LanguageRight::Reduce]);
        let (source_decision, _) = source_matcher.execute_costed_action_accounted(
            SemanticActionExecutionRequest {
                image: &source_image,
                action: source_image.actions[0].id,
                granted_rights: &source_rights,
                input: normalization_input(TheoryConstructorId(0), 1),
                limits: normalization_limits(),
            },
            verified,
            || false,
        );
        let SemanticTransitionDecision::Proven(source_proof) = source_decision else {
            panic!("source rewrite must first produce its checked grade")
        };
        assert_eq!(source_proof.transitions.len(), 1);
        let matcher =
            SemanticTransitionMatcher::restore_projected(&image).expect("projection matcher");
        let grade_input = || {
            let (admitted, _) = source_proof.admit_grade_at(
                0,
                SemanticInputLimits {
                    work: 10_000,
                    nodes: 64,
                    bytes: 64 * 1024,
                },
                || false,
            );
            let SemanticInputDecision::Proven(input) = admitted else {
                panic!("source-derived checked grade must readmit")
            };
            input
        };
        let relation = &image.relations[0];
        let action = relation
            .dispatch_action
            .expect("selected projection action");
        let rights = LanguageRights::from_rights([LanguageRight::Match, LanguageRight::Construct]);
        assert!(matches!(
            matcher
                .execute_action_accounted(
                    SemanticActionExecutionRequest {
                        image: &image.execution,
                        action,
                        granted_rights: &rights,
                        input: grade_input(),
                        limits: normalization_limits(),
                    },
                    || false,
                )
                .0,
            SemanticTransitionDecision::Undetermined {
                reason: SemanticMatchUndetermined::ResourceGradeUnavailable,
                ..
            }
        ));
        let (decision, _) = matcher.execute_rule_projection_accounted(
            SemanticProjectionExecutionRequest {
                scalar_binding: None,
                image: &image,
                projection: relation.projection,
                direction: ProjectionDirectionV1::GuestToHost,
                granted_rights: &rights,
                input: grade_input(),
                limits: normalization_limits(),
            },
            || false,
        );
        let SemanticProjectionDecision::Proven(proven) = decision else {
            panic!("only selected appended projection rule may interpret a checked grade")
        };
        assert_eq!(proven.values.len(), 1);
        let crate::SemanticProjectionEvidence::Rule { resource, rule, .. } =
            &proven.values[0].receipt.evidence
        else {
            panic!("rule projection evidence");
        };
        assert_eq!(*resource, SemanticResourceReceipt::NoSemanticGrade);
        assert!(rule.0 >= image.base_rule_count);
        let (wrong, _) = matcher.execute_rule_projection_accounted(
            SemanticProjectionExecutionRequest {
                scalar_binding: None,
                image: &image,
                projection: relation.projection + 1,
                direction: ProjectionDirectionV1::GuestToHost,
                granted_rights: &rights,
                input: grade_input(),
                limits: normalization_limits(),
            },
            || false,
        );
        assert!(matches!(wrong, SemanticProjectionDecision::Refuted(_)));
    }

    #[test]
    fn finite_cost_grade_roster_covers_exact_nullary_generators() {
        let mut base = costed_fixture();
        let sig_category_id = CategoryId(base.grammar.categories.len() as u32);
        base.grammar.categories.push(Category {
            id: sig_category_id,
            name: "Sig".into(),
            carrier: Carrier::Dynamic,
            primary: false,
            admits_variables: false,
            scalar: None,
        });
        let grade_sort = base
            .theory
            .sorts
            .iter_mut()
            .find(|sort| sort.name == "Sig")
            .unwrap();
        grade_sort.kind = TheorySortKindV1::Syntax { literal: None };
        base.theory.constructors.push(TheoryConstructorV1 {
            name: "SigTick".into(),
            domain: Vec::new(),
            codomain: "Sig".into(),
        });
        base.theory.rewrites[0].arena.terms[3].form = TheoryTermFormV1::Constructor {
            constructor: "SigTick".into(),
            arguments: Vec::new(),
        };
        let host = ProjectionHostSignatureV1 {
            signature_fingerprint: [7; 32],
            codec_profile_fingerprint: [9; 32],
            sorts: vec![TheorySortV1 {
                name: "Bool".into(),
                kind: TheorySortKindV1::Syntax { literal: None },
            }],
            constructors: vec![TheoryConstructorV1 {
                name: "Yes".into(),
                domain: Vec::new(),
                codomain: "Bool".into(),
            }],
        };
        let projected = ProjectedLanguageCoreV1 {
            abi: PROJECTED_LANGUAGE_CORE_ABI_V1,
            base,
            projections: vec![TheoryProjectionV1 {
                name: "grade_to_host".into(),
                guest_category: "Sig".into(),
                host: ProjectionHostEndpointV1 {
                    signature_fingerprint: host.signature_fingerprint,
                    category: "Bool".into(),
                    codec_profile_fingerprint: host.codec_profile_fingerprint,
                },
                directions: vec![ProjectionDirectionV1::GuestToHost],
                body: ProjectionBodyV1::Rules(vec![DirectedProjectionRuleV1 {
                    direction: ProjectionDirectionV1::GuestToHost,
                    source_occurrence: 3,
                    rule: TheoryRewriteV1 {
                        name: "tick_to_yes".into(),
                        arena: TheoryRuleArenaV1 {
                            variables: Vec::new(),
                            terms: vec![
                                TheoryTermNodeV1 {
                                    sort: "Sig".into(),
                                    form: TheoryTermFormV1::Constructor {
                                        constructor: "SigTick".into(),
                                        arguments: Vec::new(),
                                    },
                                },
                                TheoryTermNodeV1 {
                                    sort: "host::Bool".into(),
                                    form: TheoryTermFormV1::Constructor {
                                        constructor: "host::Yes".into(),
                                        arguments: Vec::new(),
                                    },
                                },
                            ],
                            premises: Vec::new(),
                            premise_roots: Vec::new(),
                        },
                        left: TheoryTermId(0),
                        right: TheoryTermId(1),
                    },
                }]),
            }],
        };
        let selector = FundingProjectionSelectorV2 {
            abi: mettail_grammar_core::FUNDING_PROJECTION_SELECTOR_ABI_V2,
            projection_name: "grade_to_host".into(),
            guest_grade_sort: "Sig".into(),
            host_demand_category: "Bool".into(),
            resource_logic_abi: "test/resource/1".into(),
            bound_verifier_abi: "test/bound/1".into(),
            projection_proof_abi: "test/proof/1".into(),
            projection_proof_commitment: [1; 32],
        };
        let limits = TheoryImageAdmissionLimits::default();
        let (source_image, image) =
            compile_projected_theory_semantic_image_with_base(&projected, &host, limits).unwrap();
        let cost =
            mettail_grammar_core::CostImageV1::compile(&projected.base, &source_image, limits)
                .unwrap()
                .unwrap();
        let roster = CheckedFiniteGradeRosterV2::check(
            &selector,
            &projected,
            &source_image,
            &cost,
            &image,
            limits,
        )
        .unwrap();
        assert_eq!(roster.generators().len(), 1);
        assert_eq!(roster.generators()[0].source_occurrence(), 3);
        assert_eq!(
            source_image.constructors[roster.generators()[0].constructor().0 as usize].domain,
            Vec::new(),
        );

        let mut altered_prefix = image.clone();
        altered_prefix.execution.abi = altered_prefix.execution.abi.wrapping_add(1);
        assert_eq!(
            CheckedFiniteGradeRosterV2::check(
                &selector,
                &projected,
                &source_image,
                &cost,
                &altered_prefix,
                limits,
            ),
            Err(FiniteGradeRosterErrorV2::ImageMismatch),
        );

        let mut open = projected.clone();
        open.base.theory.constructors.push(TheoryConstructorV1 {
            name: "SigOpen".into(),
            domain: vec!["Sig".into()],
            codomain: "Sig".into(),
        });
        let (open_base, open_image) =
            compile_projected_theory_semantic_image_with_base(&open, &host, limits).unwrap();
        let open_cost = mettail_grammar_core::CostImageV1::compile(&open.base, &open_base, limits)
            .unwrap()
            .unwrap();
        assert_eq!(
            CheckedFiniteGradeRosterV2::check(
                &selector,
                &open,
                &open_base,
                &open_cost,
                &open_image,
                limits,
            ),
            Err(FiniteGradeRosterErrorV2::OpenGenerator),
        );
    }

    #[test]
    fn projected_image_reuses_flat_rules_and_preserves_overlapping_candidates() {
        let mut base = fixture();
        base.theory.rewrites.push(TheoryRewriteV1 {
            name: "zero-wrap".into(),
            arena: TheoryRuleArenaV1 {
                variables: Vec::new(),
                terms: vec![
                    term_constructor("Zero", Vec::new()),
                    term_constructor("Wrap", vec![TheoryTermId(0)]),
                ],
                premises: Vec::new(),
                premise_roots: Vec::new(),
            },
            left: TheoryTermId(0),
            right: TheoryTermId(1),
        });
        let limits = TheoryImageAdmissionLimits::default();
        let legacy = compile_theory_semantic_image(&base, limits).expect("base image");
        let host = ProjectionHostSignatureV1 {
            signature_fingerprint: [7; 32],
            codec_profile_fingerprint: [9; 32],
            sorts: vec![TheorySortV1 {
                name: "Bool".into(),
                kind: TheorySortKindV1::Syntax { literal: None },
            }],
            constructors: ["Yes", "No"]
                .into_iter()
                .map(|name| TheoryConstructorV1 {
                    name: name.into(),
                    domain: Vec::new(),
                    codomain: "Bool".into(),
                })
                .collect(),
        };
        let row = |name: &str, host_constructor: &str, direction, occurrence| {
            let arena = TheoryRuleArenaV1 {
                variables: Vec::new(),
                terms: vec![
                    term_constructor("Zero", Vec::new()),
                    TheoryTermNodeV1 {
                        sort: "host::Bool".into(),
                        form: TheoryTermFormV1::Constructor {
                            constructor: format!("host::{host_constructor}"),
                            arguments: Vec::new(),
                        },
                    },
                ],
                premises: Vec::new(),
                premise_roots: Vec::new(),
            };
            let (left, right) = match direction {
                ProjectionDirectionV1::GuestToHost => (TheoryTermId(0), TheoryTermId(1)),
                ProjectionDirectionV1::HostToGuest => (TheoryTermId(1), TheoryTermId(0)),
            };
            DirectedProjectionRuleV1 {
                direction,
                source_occurrence: occurrence,
                rule: TheoryRewriteV1 { name: name.into(), arena, left, right },
            }
        };
        let mut projected = ProjectedLanguageCoreV1 {
            abi: PROJECTED_LANGUAGE_CORE_ABI_V1,
            base: base.clone(),
            projections: vec![TheoryProjectionV1 {
                name: "booleanize".into(),
                guest_category: "Expr".into(),
                host: ProjectionHostEndpointV1 {
                    signature_fingerprint: host.signature_fingerprint,
                    category: "Bool".into(),
                    codec_profile_fingerprint: host.codec_profile_fingerprint,
                },
                directions: vec![
                    ProjectionDirectionV1::GuestToHost,
                    ProjectionDirectionV1::HostToGuest,
                ],
                body: ProjectionBodyV1::Rules(vec![
                    row("yes", "Yes", ProjectionDirectionV1::GuestToHost, 0),
                    row("no", "No", ProjectionDirectionV1::GuestToHost, 1),
                    row("from_yes", "Yes", ProjectionDirectionV1::HostToGuest, 0),
                ]),
            }],
        };
        let (compiled_base, image) =
            compile_projected_theory_semantic_image_with_base(&projected, &host, limits)
                .expect("compile grouped projection image with retained base");
        assert_eq!(compiled_base, legacy);
        assert_eq!(image.base_image_fingerprint, legacy.fingerprint().unwrap());
        assert_eq!(image.base_rule_count as usize, compiled_base.rules.len());
        assert_eq!(image.execution.rules[..compiled_base.rules.len()], compiled_base.rules);
        assert_eq!(
            compile_projected_theory_semantic_image(&projected, &host, limits).unwrap(),
            image,
            "the original projected-only API remains observationally identical",
        );
        assert_eq!(image.execution.sorts.len(), legacy.sorts.len() + 1);
        assert_eq!(image.execution.constructors.len(), legacy.constructors.len() + 2);
        assert_eq!(image.execution.rules.len(), legacy.rules.len() + 3);
        assert_eq!(image.execution.constructors[legacy.constructors.len()].grammar, None);
        assert_eq!(image.relations.len(), 2);
        let ProjectionRelationBodyImageV1::Rules(forward) = &image.relations[0].body else {
            panic!("forward rule relation");
        };
        assert_eq!(forward.len(), 2, "overlapping source patterns must not be pruned");
        assert_eq!(
            forward
                .iter()
                .map(|row| row.source_occurrence)
                .collect::<Vec<_>>(),
            vec![0, 1]
        );
        for row in forward {
            assert!(image
                .execution
                .patterns
                .entries
                .iter()
                .any(|entry| entry.rule == row.program));
            assert_eq!(
                image.execution.rules[row.program.0 as usize].terms[0].sort,
                image.relations[0].input_sort
            );
        }
        let ProjectionRelationBodyImageV1::Rules(reverse) = &image.relations[1].body else {
            panic!("reverse rule relation");
        };
        assert_eq!(reverse.len(), 1);
        assert_eq!(image.relations[0].input_sort, image.relations[1].output_sort);
        assert_eq!(image.relations[0].output_sort, image.relations[1].input_sort);

        let matcher = SemanticTransitionMatcher::restore_projected(&image).unwrap();
        let mut graph = EGraph::new();
        let root = graph.add(ENode::leaf(theory_operator_to_machine(
            &TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
        )));
        let rights = LanguageRights::from_rights([LanguageRight::Match]);
        let (decision, _, _) = matcher.match_projection_relation_accounted(
            SemanticProjectionMatchRequest {
                image: &image,
                projection: 0,
                direction: ProjectionDirectionV1::GuestToHost,
                granted_rights: &rights,
                egraph: &mut graph,
                root,
                limits: base.theory.limits.into(),
            },
            || false,
        );
        let SemanticMatchDecision::Proven(proven) = decision else {
            panic!("the full forward match set must be proven: {decision:?}");
        };
        assert_eq!(proven.matches.len(), 2);
        assert_eq!(
            proven
                .matches
                .iter()
                .map(|matched| matched.rule)
                .collect::<Vec<_>>(),
            forward.iter().map(|row| row.program).collect::<Vec<_>>()
        );
        assert!(proven
            .matches
            .iter()
            .all(|matched| matched.rule.0 >= image.base_rule_count));
        let (_, fingerprint_work) = image
            .execution
            .fingerprint_accounted(u64::MAX, || false)
            .expect("canonical projected-image fingerprint");
        let (unfunded_image_match, observed_work, _) = matcher.match_projection_relation_accounted(
            SemanticProjectionMatchRequest {
                image: &image,
                projection: 0,
                direction: ProjectionDirectionV1::GuestToHost,
                granted_rights: &rights,
                egraph: &mut graph,
                root,
                limits: SemanticTransitionLimits {
                    work: fingerprint_work - 1,
                    ..base.theory.limits.into()
                },
            },
            || false,
        );
        assert!(matches!(
            unfunded_image_match,
            SemanticMatchDecision::Undetermined {
                reason: SemanticMatchUndetermined::WorkBudgetExhausted,
                ..
            }
        ));
        assert!(observed_work < fingerprint_work);
        let (unfunded_relation_setup, observed_work, _) = matcher
            .match_projection_relation_accounted(
                SemanticProjectionMatchRequest {
                    image: &image,
                    projection: 0,
                    direction: ProjectionDirectionV1::GuestToHost,
                    granted_rights: &rights,
                    egraph: &mut graph,
                    root,
                    limits: SemanticTransitionLimits {
                        work: fingerprint_work,
                        ..base.theory.limits.into()
                    },
                },
                || false,
            );
        assert!(matches!(
            unfunded_relation_setup,
            SemanticMatchDecision::Undetermined {
                reason: SemanticMatchUndetermined::WorkBudgetExhausted,
                ..
            }
        ));
        assert_eq!(observed_work, fingerprint_work);
        let ordinary_rights = LanguageRights::from_rights([LanguageRight::Reduce]);
        let (ordinary, _, _) = matcher.match_rewrite_relation_accounted(
            TheorySortId(0),
            SemanticActionMatchRequest {
                image: &image.execution,
                granted_rights: &ordinary_rights,
                egraph: &mut graph,
                root,
                limits: base.theory.limits.into(),
            },
            || false,
        );
        let SemanticMatchDecision::Proven(ordinary) = ordinary else {
            panic!("the overlapping ordinary rewrite must remain visible");
        };
        assert_eq!(ordinary.matches.len(), 1);
        assert_eq!(ordinary.matches[0].rule.0, image.base_rule_count - 1);
        let (wrong_direction, _, _) = matcher.match_projection_relation_accounted(
            SemanticProjectionMatchRequest {
                image: &image,
                projection: 0,
                direction: ProjectionDirectionV1::HostToGuest,
                granted_rights: &rights,
                egraph: &mut graph,
                root,
                limits: base.theory.limits.into(),
            },
            || false,
        );
        assert_eq!(
            wrong_direction,
            SemanticMatchDecision::Refuted(SemanticMatchRefutation::RequestRejected)
        );
        let (denied, _, _) = matcher.match_projection_relation_accounted(
            SemanticProjectionMatchRequest {
                image: &image,
                projection: 0,
                direction: ProjectionDirectionV1::GuestToHost,
                granted_rights: &LanguageRights::none(),
                egraph: &mut graph,
                root,
                limits: base.theory.limits.into(),
            },
            || false,
        );
        assert_eq!(
            denied,
            SemanticMatchDecision::Refuted(SemanticMatchRefutation::RequestRejected)
        );

        let action = image.relations[0]
            .dispatch_action
            .expect("rule relation dispatch");
        assert!(action.0 as usize >= legacy.actions.len());
        let rights = LanguageRights::from_rights([LanguageRight::Match, LanguageRight::Construct]);
        let (executed, _) = matcher.execute_action_accounted(
            SemanticActionExecutionRequest {
                image: &image.execution,
                action,
                granted_rights: &rights,
                input: normalization_input(TheoryConstructorId(0), 0),
                limits: base.theory.limits.into(),
            },
            || false,
        );
        let SemanticTransitionDecision::Proven(proven) = executed else {
            panic!("the selected cross-sort relation must execute completely");
        };
        assert_eq!(proven.transitions.len(), 2);
        assert_eq!(
            proven
                .transitions
                .iter()
                .map(|item| item.receipt.rule)
                .collect::<Vec<_>>(),
            forward.iter().map(|row| row.program).collect::<Vec<_>>()
        );
        assert!(proven.transitions.iter().all(|item| {
            item.output_sort == image.relations[0].output_sort && item.receipt.action == action
        }));
        assert_eq!(
            proven
                .transitions
                .iter()
                .map(|item| item.receipt.output.as_slice())
                .collect::<BTreeSet<_>>()
                .len(),
            2,
            "both conflicting host values remain available for later disambiguation"
        );
        let (projected_result, _) = matcher.execute_rule_projection_accounted(
            SemanticProjectionExecutionRequest {
                scalar_binding: None,
                image: &image,
                projection: 0,
                direction: ProjectionDirectionV1::GuestToHost,
                granted_rights: &rights,
                input: normalization_input(TheoryConstructorId(0), 0),
                limits: base.theory.limits.into(),
            },
            || false,
        );
        let SemanticProjectionDecision::Proven(mut projected_values) = projected_result else {
            panic!("typed projection result must be complete");
        };
        assert_eq!(projected_values.values.len(), 2);
        assert_eq!(
            projected_values
                .values
                .iter()
                .map(|item| match &item.receipt.evidence {
                    crate::SemanticProjectionEvidence::Rule { source_occurrence, .. } =>
                        *source_occurrence,
                    _ => panic!("selected rule evidence"),
                })
                .collect::<BTreeSet<_>>(),
            BTreeSet::from([0, 1])
        );
        assert!(projected_values.values.iter().all(|item| {
            item.output_sort == image.relations[0].output_sort
                && item.receipt.input_sort == image.relations[0].input_sort
                && item.receipt.host_signature_fingerprint == host.signature_fingerprint
                && item.receipt.host_codec_profile_fingerprint == host.codec_profile_fingerprint
        }));
        let output_limits = SemanticInputLimits {
            work: 10_000,
            nodes: 64,
            bytes: 64 * 1024,
        };
        for index in 0..projected_values.values.len() {
            let (admitted, used) = projected_values.admit_output_at(index, output_limits, || false);
            let SemanticInputDecision::Proven(output) = admitted else {
                panic!("each projected output root must match its exact receipt key");
            };
            assert_eq!(output.admission_work(), used);
            assert_eq!(
                output.exact_key().as_bytes(),
                projected_values.values[index].receipt.output.as_slice()
            );
        }
        projected_values.values[0].receipt.output.push(0);
        assert!(matches!(
            projected_values
                .admit_output_at(0, output_limits, || false)
                .0,
            SemanticInputDecision::Undetermined {
                reason: SemanticMatchUndetermined::InvalidImageEvidence,
                ..
            }
        ));
        assert!(matches!(
            projected_values
                .admit_output_at(1, output_limits, || false)
                .0,
            SemanticInputDecision::Proven(_)
        ));
        let unfunded_input = normalization_input(TheoryConstructorId(0), 0);
        let work_limit = unfunded_input.admission_work() + fingerprint_work - 1;
        let (unfunded_execution, observed_work) = matcher.execute_rule_projection_accounted(
            SemanticProjectionExecutionRequest {
                scalar_binding: None,
                image: &image,
                projection: 0,
                direction: ProjectionDirectionV1::GuestToHost,
                granted_rights: &rights,
                limits: SemanticTransitionLimits {
                    work: work_limit,
                    ..base.theory.limits.into()
                },
                input: unfunded_input,
            },
            || false,
        );
        assert!(matches!(
            unfunded_execution,
            SemanticProjectionDecision::Undetermined {
                reason: SemanticMatchUndetermined::WorkBudgetExhausted,
                ..
            }
        ));
        assert!(observed_work <= work_limit);
        let (insufficient, _) = matcher.execute_rule_projection_accounted(
            SemanticProjectionExecutionRequest {
                scalar_binding: None,
                image: &image,
                projection: 0,
                direction: ProjectionDirectionV1::GuestToHost,
                granted_rights: &LanguageRights::from_rights([LanguageRight::Match]),
                input: normalization_input(TheoryConstructorId(0), 0),
                limits: base.theory.limits.into(),
            },
            || false,
        );
        assert!(matches!(
            insufficient,
            SemanticProjectionDecision::Refuted(SemanticMatchRefutation::RequestRejected)
        ));

        projected.base = costed_fixture();
        let (cost_base, cost_projected) =
            compile_projected_theory_semantic_image_with_base(&projected, &host, limits)
                .expect("costed guest and host projection compile from one checked base");
        let cost_image =
            mettail_grammar_core::CostImageV1::compile(&projected.base, &cost_base, limits)
                .expect("cost image compiles against retained base")
                .expect("costed guest has a grade image");
        assert_eq!(cost_projected.base_image_fingerprint, cost_image.semantic_image_fingerprint);
        assert_eq!(cost_projected.base_rule_count as usize, cost_base.rules.len());
        assert_eq!(cost_projected.execution.rules[..cost_base.rules.len()], cost_base.rules);

        // The V2 declaration is a separate, non-funding envelope. Its one
        // selected relation must name the Cost(G) grade sort and GuestToHost
        // direction; neither the ordinary V1 projected image nor its bytes
        // become a funding certificate merely because this validates.
        let mut funding_declaration = projected.clone();
        funding_declaration.projections[0].guest_category = "Sig".into();
        let selector = mettail_grammar_core::FundingProjectionSelectorV2 {
            abi: mettail_grammar_core::FUNDING_PROJECTION_SELECTOR_ABI_V2,
            projection_name: "booleanize".into(),
            guest_grade_sort: "Sig".into(),
            host_demand_category: "Bool".into(),
            resource_logic_abi: "test/resource-logic/1".into(),
            bound_verifier_abi: "test/bound-verifier/1".into(),
            projection_proof_abi: "test/projection-proof/1".into(),
            projection_proof_commitment: [7; 32],
        };
        assert_eq!(selector.validate_declaration(&funding_declaration), Ok(0));
        let mut reversed = funding_declaration.clone();
        reversed.projections[0].directions = vec![ProjectionDirectionV1::HostToGuest];
        assert_eq!(
            selector.validate_declaration(&reversed),
            Err(mettail_grammar_core::FundingProjectionSelectorErrorV2::InvalidProjectedCore(
                mettail_grammar_core::ProjectionCoreHeaderError::RowDirectionNotDeclared(
                    "yes".into()
                )
            ))
        );
        let ProjectionBodyV1::Rules(rows) = &mut reversed.projections[0].body else {
            panic!("fixture uses rule projections");
        };
        rows.retain(|row| row.direction == ProjectionDirectionV1::HostToGuest);
        assert_eq!(
            selector.validate_declaration(&reversed),
            Err(
                mettail_grammar_core::FundingProjectionSelectorErrorV2::MissingGuestToHostDirection
            )
        );
        let mut wrong_grade = selector.clone();
        wrong_grade.guest_grade_sort = "Expr".into();
        assert_eq!(
            wrong_grade.validate_declaration(&funding_declaration),
            Err(mettail_grammar_core::FundingProjectionSelectorErrorV2::GradeSortMismatch)
        );

        projected.projections[0].host.signature_fingerprint = [0; 32];
        assert!(matches!(
            compile_projected_theory_semantic_image(&projected, &host, limits),
            Err(TheoryImageCompileError::Projection(_))
        ));
    }

    fn normalization_fixture(
        branching: SemanticNormalizationBranchingV1,
        terminal_constructors: &[&str],
    ) -> LanguageCoreV1 {
        let mut language = fixture();
        language.theory.actions[0].execution = SemanticActionExecutionV1::Normalize {
            relation_sort: "Expr".into(),
            terminal_constructors: terminal_constructors
                .iter()
                .map(|constructor| (*constructor).to_string())
                .collect(),
            branching,
        };
        language
    }

    fn divergent_add_zero_rule(name: &str) -> TheoryRewriteV1 {
        TheoryRewriteV1 {
            name: name.into(),
            arena: TheoryRuleArenaV1 {
                variables: vec![variable(0, "x")],
                terms: vec![
                    term_variable(0),
                    term_constructor("Zero", Vec::new()),
                    term_constructor("Add", vec![TheoryTermId(1), TheoryTermId(0)]),
                    term_constructor("Wrap", vec![TheoryTermId(0)]),
                ],
                premises: Vec::new(),
                premise_roots: Vec::new(),
            },
            left: TheoryTermId(2),
            right: TheoryTermId(3),
        }
    }

    fn normalization_input(
        inner_constructor: TheoryConstructorId,
        add_layers: usize,
    ) -> SemanticTransitionInput {
        let mut graph = EGraph::new();
        let zero = graph.add(ENode::leaf(theory_operator_to_machine(
            &TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
        )));
        let mut root = if inner_constructor == TheoryConstructorId(0) {
            zero
        } else {
            graph.add(ENode::new(
                theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(inner_constructor)),
                vec![zero],
            ))
        };
        for _ in 0..add_layers {
            root = graph.add(ENode::new(
                theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(
                    TheoryConstructorId(2),
                )),
                vec![zero, root],
            ));
        }
        match SemanticTransitionInput::admit(
            graph,
            root,
            SemanticInputLimits {
                work: 10_000,
                nodes: 64,
                bytes: 64 * 1024,
            },
            || false,
        ) {
            SemanticInputDecision::Proven(input) => input,
            _ => panic!("admit normalization input"),
        }
    }

    fn execute_normalization(
        image: &TheorySemanticImageV1,
        input: SemanticTransitionInput,
        limits: SemanticTransitionLimits,
    ) -> SemanticTransitionDecision {
        execute_normalization_with_cancellation(image, input, limits, || false)
    }

    fn execute_normalization_with_cancellation<C>(
        image: &TheorySemanticImageV1,
        input: SemanticTransitionInput,
        limits: SemanticTransitionLimits,
        is_cancelled: C,
    ) -> SemanticTransitionDecision
    where
        C: FnMut() -> bool,
    {
        let matcher =
            SemanticTransitionMatcher::restore(image).expect("restore normalization matcher");
        let rights = LanguageRights::from_rights([LanguageRight::Reduce]);
        matcher.execute_action(
            SemanticActionExecutionRequest {
                image,
                action: TheoryActionId(0),
                granted_rights: &rights,
                input,
                limits,
            },
            is_cancelled,
        )
    }

    fn normalization_limits() -> SemanticTransitionLimits {
        SemanticTransitionLimits {
            work: 100_000,
            normalization_steps: 1_000,
            outputs: 8,
            frontier: 1_000,
            proofs: 16,
            proof_nodes: 1_000,
            term_nodes: 1_000,
            term_bytes: 64 * 1024,
            output_nodes: 1_000,
            output_bytes: 64 * 1024,
        }
    }

    fn native_boolean_input(value: bool) -> SemanticTransitionInput {
        let mut graph = EGraph::new();
        let root =
            graph.add(ENode::leaf(theory_operator_to_machine(&TheoryImageOperatorV1::Literal {
                sort: TheorySortId(0),
                value: TheoryLiteralV1::Boolean(value),
            })));
        match SemanticTransitionInput::admit(
            graph,
            root,
            SemanticInputLimits {
                work: 10_000,
                nodes: 64,
                bytes: 64 * 1024,
            },
            || false,
        ) {
            SemanticInputDecision::Proven(input) => input,
            _ => panic!("admit native Boolean input"),
        }
    }

    #[test]
    fn rewrite_step_roster_preserves_equal_targets_and_exact_work() {
        let mut language = fixture();
        let mut alternative = language.theory.rewrites[0].clone();
        alternative.name = "add-zero-second-proof".into();
        language.theory.rewrites.push(alternative);
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("compile equal-target rewrites");
        let matcher = SemanticTransitionMatcher::restore(&image).expect("restore step matcher");
        let rights = LanguageRights::from_rights([LanguageRight::Reduce]);
        let run = |work| {
            matcher.execute_rewrite_step_roster_accounted(
                SemanticRelationExecutionRequest {
                    image: &image,
                    relation_sort: TheorySortId(0),
                    granted_rights: &rights,
                    input: normalization_input(TheoryConstructorId(0), 1),
                    limits: SemanticTransitionLimits { work, ..normalization_limits() },
                },
                || false,
            )
        };
        let (decision, used) = run(normalization_limits().work);
        let SemanticTransitionDecision::ProvenSteps(roster) = decision else {
            panic!("complete one-step roster must be proven")
        };
        assert!(used > 0);
        assert_eq!(roster.work, used);
        assert_eq!(roster.occurrences.len(), 2);
        assert_eq!(roster.occurrences[0].ordinal, 0);
        assert_eq!(roster.occurrences[1].ordinal, 1);
        assert_eq!(roster.occurrences[0].receipt.after, roster.occurrences[1].receipt.after);
        assert_ne!(roster.occurrences[0].receipt.rule, roster.occurrences[1].receipt.rule);
        assert!(roster.occurrences.iter().all(|step| {
            step.receipt.before == roster.input
                && step.output_sort == roster.relation_sort
                && !roster.egraph().nodes(step.output).is_empty()
        }));
        assert!(matches!(
            run(used - 1),
            (SemanticTransitionDecision::Undetermined { .. }, charged) if charged <= used - 1
        ));
        assert!(
            matches!(run(used), (SemanticTransitionDecision::ProvenSteps(_), exact) if exact == used)
        );
    }

    #[test]
    fn rewrite_step_roster_proves_empty_native_literal_and_refuses_without_reduce() {
        let mut language = fixture();
        language.grammar.categories[0].carrier = Carrier::Builtin(BuiltinCarrier::Boolean);
        language.theory.sorts[0].kind = TheorySortKindV1::Syntax {
            literal: Some(TheoryLiteralCarrierV1::Boolean),
        };
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("compile native Boolean image");
        let matcher = SemanticTransitionMatcher::restore(&image).expect("restore step matcher");
        let rights = LanguageRights::from_rights([LanguageRight::Reduce]);
        let (decision, used) = matcher.execute_rewrite_step_roster_accounted(
            SemanticRelationExecutionRequest {
                image: &image,
                relation_sort: TheorySortId(0),
                granted_rights: &rights,
                input: native_boolean_input(true),
                limits: normalization_limits(),
            },
            || false,
        );
        let SemanticTransitionDecision::ProvenSteps(roster) = decision else {
            panic!("exhaustive no-successor result must be proven")
        };
        assert!(roster.occurrences.is_empty());
        assert_eq!(roster.work, used);
        assert_eq!(roster.image_fingerprint, image.fingerprint().expect("image fingerprint"));
        assert_eq!(roster.relation_sort, TheorySortId(0));
        let (denied, _) = matcher.execute_rewrite_step_roster_accounted(
            SemanticRelationExecutionRequest {
                image: &image,
                relation_sort: TheorySortId(0),
                granted_rights: &LanguageRights::from_rights([]),
                input: native_boolean_input(true),
                limits: normalization_limits(),
            },
            || false,
        );
        assert!(matches!(
            denied,
            SemanticTransitionDecision::Refuted {
                reason: SemanticMatchRefutation::RequestRejected,
                ..
            }
        ));
    }

    #[test]
    fn direct_relation_reuses_worklist_and_preserves_distinct_normal_forms() {
        let mut language = fixture();
        language
            .theory
            .rewrites
            .push(divergent_add_zero_rule("wrap-add-zero"));
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("compile divergent relation");
        let matcher = SemanticTransitionMatcher::restore(&image).expect("restore relation");
        let rights = LanguageRights::from_rights([LanguageRight::Reduce]);
        let (decision, used) = matcher.execute_rewrite_relation_accounted(
            SemanticRelationExecutionRequest {
                image: &image,
                relation_sort: TheorySortId(0),
                granted_rights: &rights,
                input: normalization_input(TheoryConstructorId(0), 1),
                limits: normalization_limits(),
            },
            || false,
        );
        let SemanticTransitionDecision::ProvenRelation(proven) = decision else {
            panic!("all relation normal forms must be published together")
        };
        assert_eq!(proven.work, used);
        assert_eq!(proven.normal_forms().len(), 2);
        assert_ne!(
            proven.normal_forms()[0].receipt.output,
            proven.normal_forms()[1].receipt.output
        );
        for form in proven.normal_forms() {
            assert_eq!(form.output_sort, TheorySortId(0));
            assert_eq!(form.receipt.work, used);
            assert_eq!(form.receipt.normalization_hops.len(), 1);
            assert_eq!(form.receipt.relation_sort, TheorySortId(0));
            assert_eq!(form.receipt.image_fingerprint, image.fingerprint().expect("fingerprint"));
        }
    }

    #[test]
    fn direct_relation_checks_zero_step_native_booleans_without_action_ids() {
        let mut language = fixture();
        language.grammar.categories[0].carrier = Carrier::Builtin(BuiltinCarrier::Boolean);
        language.theory.sorts[0].kind = TheorySortKindV1::Syntax {
            literal: Some(TheoryLiteralCarrierV1::Boolean),
        };
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("compile native Boolean carrier");
        let matcher = SemanticTransitionMatcher::restore(&image).expect("restore Boolean relation");
        let rights = LanguageRights::from_rights([LanguageRight::Reduce]);
        for value in [false, true] {
            let (decision, used) = matcher.execute_rewrite_relation_accounted(
                SemanticRelationExecutionRequest {
                    image: &image,
                    relation_sort: TheorySortId(0),
                    granted_rights: &rights,
                    input: native_boolean_input(value),
                    limits: normalization_limits(),
                },
                || false,
            );
            let SemanticTransitionDecision::ProvenRelation(proven) = decision else {
                panic!("exhaustively irreducible Boolean literal must be a normal form")
            };
            assert_eq!(proven.work, used);
            assert_eq!(proven.normal_forms().len(), 1);
            let form = &proven.normal_forms()[0];
            assert!(form.receipt.normalization_hops.is_empty());
            let mut view_work = 0;
            let view = crate::theory_positional_native_view(
                &image,
                proven.egraph(),
                form.output,
                form.output_sort,
                &mut view_work,
                100,
                &mut || false,
            )
            .expect("native view remains checked");
            assert!(matches!(
                view,
                Some(crate::TheoryPositionalNativeView::Literal {
                    value: crate::RuntimeLiteralRef::Boolean(actual),
                    ..
                }) if actual == value
            ));
        }
    }

    #[test]
    fn direct_relation_respects_explicit_guest_to_native_boolean_rewrite() {
        let mut language = fixture();
        language.grammar.categories[0].carrier = Carrier::Builtin(BuiltinCarrier::Boolean);
        language.theory.sorts[0].kind = TheorySortKindV1::Syntax {
            literal: Some(TheoryLiteralCarrierV1::Boolean),
        };
        language.grammar.productions[1].label = "ToHostBool".into();
        language.theory.constructors[1].name = "ToHostBool".into();
        language.theory.rewrites.push(TheoryRewriteV1 {
            name: "project-guest-true".into(),
            arena: TheoryRuleArenaV1 {
                variables: Vec::new(),
                terms: vec![
                    term_constructor("Zero", Vec::new()),
                    term_constructor("ToHostBool", vec![TheoryTermId(0)]),
                    TheoryTermNodeV1 {
                        sort: "Expr".into(),
                        form: TheoryTermFormV1::Literal(TheoryLiteralV1::Boolean(true)),
                    },
                ],
                premises: Vec::new(),
                premise_roots: Vec::new(),
            },
            left: TheoryTermId(1),
            right: TheoryTermId(2),
        });
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("compile explicit Boolean projection");
        let matcher = SemanticTransitionMatcher::restore(&image).expect("restore projection");
        let rights = LanguageRights::from_rights([LanguageRight::Reduce]);
        let (decision, _) = matcher.execute_rewrite_relation_accounted(
            SemanticRelationExecutionRequest {
                image: &image,
                relation_sort: TheorySortId(0),
                granted_rights: &rights,
                input: normalization_input(TheoryConstructorId(1), 0),
                limits: normalization_limits(),
            },
            || false,
        );
        let SemanticTransitionDecision::ProvenRelation(proven) = decision else {
            panic!("explicit projector must normalize under the same relation")
        };
        assert_eq!(proven.normal_forms().len(), 1);
        let form = &proven.normal_forms()[0];
        assert_eq!(form.receipt.normalization_hops.len(), 1);
        let mut view_work = 0;
        let view = crate::theory_positional_native_view(
            &image,
            proven.egraph(),
            form.output,
            form.output_sort,
            &mut view_work,
            100,
            &mut || false,
        )
        .expect("projected native Boolean view");
        assert!(matches!(
            view,
            Some(crate::TheoryPositionalNativeView::Literal {
                value: crate::RuntimeLiteralRef::Boolean(true),
                ..
            })
        ));
    }

    #[test]
    fn direct_relation_requires_reduce_right_and_complete_resources() {
        let language = fixture();
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("compile relation resource fixture");
        let matcher = SemanticTransitionMatcher::restore(&image).expect("restore relation");
        let no_rights = LanguageRights::from_rights([]);
        let denied = matcher.execute_rewrite_relation_accounted(
            SemanticRelationExecutionRequest {
                image: &image,
                relation_sort: TheorySortId(0),
                granted_rights: &no_rights,
                input: normalization_input(TheoryConstructorId(0), 1),
                limits: normalization_limits(),
            },
            || false,
        );
        assert!(matches!(
            denied.0,
            SemanticTransitionDecision::Refuted {
                reason: SemanticMatchRefutation::RequestRejected,
                ..
            }
        ));

        let rights = LanguageRights::from_rights([LanguageRight::Reduce]);
        let run = |limit| {
            matcher.execute_rewrite_relation_accounted(
                SemanticRelationExecutionRequest {
                    image: &image,
                    relation_sort: TheorySortId(0),
                    granted_rights: &rights,
                    input: normalization_input(TheoryConstructorId(0), 1),
                    limits: SemanticTransitionLimits { work: limit, ..normalization_limits() },
                },
                || false,
            )
        };
        let (decision, used) = run(100_000);
        let SemanticTransitionDecision::ProvenRelation(proven) = decision else {
            panic!("complete relation work must succeed")
        };
        assert_eq!(proven.work, used);
        assert!(used > normalization_input(TheoryConstructorId(0), 1).admission_work());
        assert!(matches!(run(used), (SemanticTransitionDecision::ProvenRelation(_), exact)
            if exact == used));
        assert!(matches!(run(used - 1), (SemanticTransitionDecision::Undetermined {
            reason: SemanticMatchUndetermined::WorkBudgetExhausted, work, ..
        }, reported) if work == reported && reported == used - 1));
        let cancelled = matcher.execute_rewrite_relation_accounted(
            SemanticRelationExecutionRequest {
                image: &image,
                relation_sort: TheorySortId(0),
                granted_rights: &rights,
                input: normalization_input(TheoryConstructorId(0), 1),
                limits: normalization_limits(),
            },
            || true,
        );
        assert!(matches!(
            cancelled.0,
            SemanticTransitionDecision::Undetermined {
                reason: SemanticMatchUndetermined::Cancelled,
                ..
            }
        ));
    }

    #[test]
    fn direct_relation_refuses_cycles_and_insufficient_frontier() {
        let mut cyclic = fixture();
        let cycle_terms = vec![
            term_constructor("Zero", Vec::new()),
            term_constructor("Wrap", vec![TheoryTermId(0)]),
        ];
        for (name, left, right) in [
            ("zero-to-wrap", TheoryTermId(0), TheoryTermId(1)),
            ("wrap-to-zero", TheoryTermId(1), TheoryTermId(0)),
        ] {
            cyclic.theory.rewrites.push(TheoryRewriteV1 {
                name: name.into(),
                arena: TheoryRuleArenaV1 {
                    variables: Vec::new(),
                    terms: cycle_terms.clone(),
                    premises: Vec::new(),
                    premise_roots: Vec::new(),
                },
                left,
                right,
            });
        }
        let image = compile_theory_semantic_image(&cyclic, TheoryImageAdmissionLimits::default())
            .expect("compile cyclic relation");
        let matcher = SemanticTransitionMatcher::restore(&image).expect("restore cycle");
        let rights = LanguageRights::from_rights([LanguageRight::Reduce]);
        let (decision, _) = matcher.execute_rewrite_relation_accounted(
            SemanticRelationExecutionRequest {
                image: &image,
                relation_sort: TheorySortId(0),
                granted_rights: &rights,
                input: normalization_input(TheoryConstructorId(0), 0),
                limits: normalization_limits(),
            },
            || false,
        );
        assert!(matches!(
            decision,
            SemanticTransitionDecision::Undetermined {
                reason: SemanticMatchUndetermined::NormalizationCycleDetected,
                ..
            }
        ));

        let mut divergent = fixture();
        divergent
            .theory
            .rewrites
            .push(divergent_add_zero_rule("wrap-add-zero"));
        let image =
            compile_theory_semantic_image(&divergent, TheoryImageAdmissionLimits::default())
                .expect("compile divergent relation");
        let matcher =
            SemanticTransitionMatcher::restore(&image).expect("restore divergent relation");
        let (decision, _) = matcher.execute_rewrite_relation_accounted(
            SemanticRelationExecutionRequest {
                image: &image,
                relation_sort: TheorySortId(0),
                granted_rights: &rights,
                input: normalization_input(TheoryConstructorId(0), 1),
                limits: SemanticTransitionLimits { frontier: 1, ..normalization_limits() },
            },
            || false,
        );
        assert!(matches!(
            decision,
            SemanticTransitionDecision::Undetermined {
                reason: SemanticMatchUndetermined::FrontierLimitExceeded,
                ..
            }
        ));
    }

    #[test]
    fn direct_relation_treats_exhaustively_refuted_premises_as_no_successor() {
        let mut language = judgment_fixture();
        language.theory.rewrites[0] = TheoryRewriteV1 {
            name: "unwrap-if-zero".into(),
            arena: TheoryRuleArenaV1 {
                variables: vec![variable(0, "value")],
                terms: vec![term_variable(0), term_constructor("Wrap", vec![TheoryTermId(0)])],
                premises: vec![TheoryPremiseNodeV1 {
                    form: TheoryPremiseFormV1::Judgment(JudgmentAtomV1 {
                        judgment: "IsZero".into(),
                        terms: vec![TheoryTermId(0)],
                    }),
                }],
                premise_roots: vec![TheoryPremiseId(0)],
            },
            left: TheoryTermId(1),
            right: TheoryTermId(0),
        };
        language.theory.actions[0].transition =
            TheoryRuleReferenceV1::Rewrite("unwrap-if-zero".into());
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("compile guarded relation");
        let matcher = SemanticTransitionMatcher::restore(&image).expect("restore guarded relation");
        let rights = LanguageRights::from_rights([
            LanguageRight::Reduce,
            LanguageRight::Check,
            LanguageRight::SearchProof,
        ]);
        let mut graph = EGraph::new();
        let zero = graph.add(ENode::leaf(theory_operator_to_machine(
            &TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
        )));
        let wrapped_zero = graph.add(ENode::new(
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(TheoryConstructorId(1))),
            vec![zero],
        ));
        let double_wrapped = graph.add(ENode::new(
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(TheoryConstructorId(1))),
            vec![wrapped_zero],
        ));
        let input = match SemanticTransitionInput::admit(
            graph,
            double_wrapped,
            SemanticInputLimits { work: 1_000, nodes: 16, bytes: 64 * 1024 },
            || false,
        ) {
            SemanticInputDecision::Proven(input) => input,
            _ => panic!("admit guarded relation input"),
        };
        let (decision, _) = matcher.execute_rewrite_relation_accounted(
            SemanticRelationExecutionRequest {
                image: &image,
                relation_sort: TheorySortId(0),
                granted_rights: &rights,
                input,
                limits: normalization_limits(),
            },
            || false,
        );
        let proven = match decision {
            SemanticTransitionDecision::ProvenRelation(proven) => proven,
            SemanticTransitionDecision::Refuted { reason, .. } => {
                panic!("a refuted conditional rule must leave a normal form: {reason:?}")
            },
            SemanticTransitionDecision::Undetermined { reason, work, .. } => {
                panic!("guarded relation remained undetermined after {work} work: {reason:?}")
            },
            SemanticTransitionDecision::Proven(_) | SemanticTransitionDecision::ProvenSteps(_) => {
                panic!("direct relation returned a named-action result")
            },
        };
        assert_eq!(proven.normal_forms().len(), 1);
        let receipt = &proven.normal_forms()[0].receipt;
        assert_eq!(receipt.input, receipt.output);
        assert!(receipt.normalization_hops.is_empty());
    }

    fn judgment_fixture() -> LanguageCoreV1 {
        let mut language = fixture();
        let is_zero = JudgmentRuleV1 {
            name: "zero-fact".into(),
            variables: Vec::new(),
            terms: vec![term_constructor("Zero", Vec::new())],
            premises: Vec::new(),
            conclusion: JudgmentAtomV1 {
                judgment: "IsZero".into(),
                terms: vec![TheoryTermId(0)],
            },
        };
        let reach_reflexive = JudgmentRuleV1 {
            name: "reach-reflexive".into(),
            variables: vec![variable(0, "x")],
            terms: vec![term_variable(0)],
            premises: Vec::new(),
            conclusion: JudgmentAtomV1 {
                judgment: "Reach".into(),
                terms: vec![TheoryTermId(0), TheoryTermId(0)],
            },
        };
        let reach_wrap = JudgmentRuleV1 {
            name: "reach-wrap".into(),
            variables: vec![variable(0, "x"), variable(1, "y")],
            terms: vec![
                term_variable(0),
                term_variable(1),
                term_constructor("Wrap", vec![TheoryTermId(0)]),
                term_constructor("Wrap", vec![TheoryTermId(1)]),
            ],
            premises: vec![JudgmentAtomV1 {
                judgment: "Reach".into(),
                terms: vec![TheoryTermId(0), TheoryTermId(1)],
            }],
            conclusion: JudgmentAtomV1 {
                judgment: "Reach".into(),
                terms: vec![TheoryTermId(2), TheoryTermId(3)],
            },
        };
        language.theory.judgments = vec![
            JudgmentDeclV1 {
                name: "IsZero".into(),
                arguments: vec!["Expr".into()],
                decision: JudgmentDecisionV1::Exact,
                rules: vec![is_zero],
            },
            JudgmentDeclV1 {
                name: "Reach".into(),
                arguments: vec!["Expr".into(), "Expr".into()],
                decision: JudgmentDecisionV1::Bounded,
                rules: vec![reach_reflexive, reach_wrap],
            },
        ];
        language
    }

    fn check_rewrite_step_judgment_roster(proof_count: usize) {
        let mut language = judgment_fixture();
        for index in 1..proof_count {
            let mut proof = language.theory.judgments[0].rules[0].clone();
            proof.name = format!("zero-fact-alternative-{index}");
            language.theory.judgments[0].rules.push(proof);
        }
        language.theory.rewrites[0] = TheoryRewriteV1 {
            name: "unwrap-if-zero".into(),
            arena: TheoryRuleArenaV1 {
                variables: vec![variable(0, "value")],
                terms: vec![term_variable(0), term_constructor("Wrap", vec![TheoryTermId(0)])],
                premises: vec![TheoryPremiseNodeV1 {
                    form: TheoryPremiseFormV1::Judgment(JudgmentAtomV1 {
                        judgment: "IsZero".into(),
                        terms: vec![TheoryTermId(0)],
                    }),
                }],
                premise_roots: vec![TheoryPremiseId(0)],
            },
            left: TheoryTermId(1),
            right: TheoryTermId(0),
        };
        language.theory.actions[0].transition =
            TheoryRuleReferenceV1::Rewrite("unwrap-if-zero".into());
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("compile judgment rewrite roster");
        let rewrite_rule = image
            .rules
            .iter()
            .find(|rule| matches!(rule.origin, TheoryRuleOriginV1::Rewrite { source: 0 }))
            .expect("source rewrite program")
            .id;
        let matcher = SemanticTransitionMatcher::restore(&image).expect("restore step matcher");
        let rights = LanguageRights::from_rights([
            LanguageRight::Reduce,
            LanguageRight::Check,
            LanguageRight::SearchProof,
        ]);
        let run = |limits, cancelled| {
            matcher.execute_rewrite_step_roster_accounted(
                SemanticRelationExecutionRequest {
                    image: &image,
                    relation_sort: TheorySortId(0),
                    granted_rights: &rights,
                    input: normalization_input(TheoryConstructorId(1), 0),
                    limits,
                },
                || cancelled,
            )
        };
        let (decision, used) = run(normalization_limits(), false);
        let SemanticTransitionDecision::ProvenSteps(roster) = decision else {
            panic!("each judgment proof must produce a step occurrence")
        };
        assert_eq!(roster.work, used);
        assert_eq!(roster.occurrences.len(), proof_count);
        for (ordinal, step) in roster.occurrences.iter().enumerate() {
            assert_eq!(step.ordinal, ordinal);
            assert_eq!(step.receipt.before, roster.input);
            assert_eq!(step.receipt.after, roster.occurrences[0].receipt.after);
            assert_eq!(step.receipt.rule, rewrite_rule);
            assert_eq!(step.output_sort, TheorySortId(0));
        }
        assert!(roster
            .occurrences
            .windows(2)
            .all(|pair| { pair[0].receipt.premises <= pair[1].receipt.premises }));
        let proof_rules: Vec<_> = roster
            .occurrences
            .iter()
            .map(|step| match step.receipt.premises.as_slice() {
                [crate::SemanticPremiseReceipt::JudgmentProof { proof, .. }] => {
                    assert_eq!(proof.judgment, TheoryJudgmentId(0));
                    assert!(!proof.arguments.is_empty());
                    assert_eq!(proof.steps.len(), 1);
                    proof.steps[0].rule
                },
                other => panic!("one exact judgment proof receipt per edge: {other:?}"),
            })
            .collect();
        assert_eq!(
            proof_rules.into_iter().collect::<BTreeSet<_>>(),
            (0..proof_count)
                .map(|rule| TheoryJudgmentRuleProgramId(rule as u32))
                .collect()
        );
        let exact = SemanticTransitionLimits {
            work: used,
            outputs: proof_count,
            ..normalization_limits()
        };
        let (decision, repeated_work) = run(exact, false);
        let SemanticTransitionDecision::ProvenSteps(repeated) = decision else {
            panic!("exact judgment roster limits must pass")
        };
        assert_eq!(repeated_work, used);
        assert_eq!(
            roster
                .occurrences
                .iter()
                .map(|step| &step.receipt)
                .collect::<Vec<_>>(),
            repeated
                .occurrences
                .iter()
                .map(|step| &step.receipt)
                .collect::<Vec<_>>()
        );
        for (limits, cancelled) in [
            (
                SemanticTransitionLimits {
                    outputs: proof_count - 1,
                    ..normalization_limits()
                },
                false,
            ),
            (normalization_limits(), true),
        ] {
            assert!(matches!(
                run(limits, cancelled),
                (SemanticTransitionDecision::Undetermined { .. }, _)
            ));
        }
    }

    #[test]
    fn rewrite_step_roster_retains_each_judgment_proof_without_partial_publication() {
        check_rewrite_step_judgment_roster(2);
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(64))]

        #[test]
        fn generated_rewrite_step_roster_retains_each_judgment_proof(proof_count in 1usize..=4) {
            check_rewrite_step_judgment_roster(proof_count);
        }
    }

    fn nested_transition_fixture() -> LanguageCoreV1 {
        let mut language = fixture();
        language.theory.rewrites[0] = TheoryRewriteV1 {
            name: "base-step".into(),
            arena: TheoryRuleArenaV1 {
                variables: Vec::new(),
                terms: vec![
                    term_constructor("Zero", Vec::new()),
                    term_constructor("Wrap", vec![TheoryTermId(0)]),
                ],
                premises: Vec::new(),
                premise_roots: Vec::new(),
            },
            left: TheoryTermId(1),
            right: TheoryTermId(0),
        };
        language.theory.rewrites.push(TheoryRewriteV1 {
            name: "congruence-step".into(),
            arena: TheoryRuleArenaV1 {
                variables: vec![
                    variable(0, "source"),
                    TheoryVariableV1 {
                        id: TheoryVariableId(1),
                        name: "target".into(),
                        sort: "Expr".into(),
                        role: TheoryVariableRoleV1::Derived,
context_index: None,
binding_role: mettail_grammar_core::rewrite_family::binding_roles::BindingRole::OrdinaryValue,
dependency_scope: Vec::new(),
local_binder: false,
},
                ],
                terms: vec![
                    term_variable(0),
                    term_variable(1),
                    term_constructor("Wrap", vec![TheoryTermId(0)]),
                    term_constructor("Wrap", vec![TheoryTermId(1)]),
                ],
                premises: vec![TheoryPremiseNodeV1 {
                    form: TheoryPremiseFormV1::Transition {
                        source: TheoryVariableId(0),
                        target: TheoryVariableId(1),
                    },
                }],
                premise_roots: vec![TheoryPremiseId(0)],
            },
            left: TheoryTermId(2),
            right: TheoryTermId(3),
        });
        language.theory.actions[0].transition =
            TheoryRuleReferenceV1::Rewrite("congruence-step".into());
        language
    }

    struct FixedGuardEvaluator {
        expected_guard: [u8; 32],
        decision: SemanticGuardDecision,
        calls: usize,
    }

    impl SemanticGuardEvaluator for FixedGuardEvaluator {
        fn evaluate_guard(&mut self, request: SemanticGuardRequest<'_>) -> SemanticGuardDecision {
            assert_eq!(request.guard_commitment, self.expected_guard);
            assert_eq!(request.rule, TheoryRuleProgramId(2));
            assert_eq!(request.premise, 0);
            assert!(request.work_limit > 0);
            assert_eq!(request.substitution.len(), 1);
            self.calls += 1;
            self.decision
        }
    }

    #[test]
    fn canonical_rules_compile_deterministically_to_checked_images() {
        let language = fixture();
        language.validate().expect("fixture language");
        let limits = TheoryImageAdmissionLimits::default();
        let first = compile_theory_semantic_image(&language, limits).expect("compile image");
        let second = compile_theory_semantic_image(&language, limits).expect("compile image again");
        assert_eq!(first, second);
        assert_eq!(first.rules.len(), 3);
        assert_eq!(first.patterns.entries.len(), 3);
        assert_eq!(first.actions[0].transitions, vec![TheoryRuleProgramId(2)]);
        assert_eq!(
            first.actions[0].required_rights,
            LanguageRights::from_rights([LanguageRight::Reduce])
        );
        first
            .validate(&language, limits)
            .expect("independent image validation");
    }

    fn predicate_fixture() -> LanguageCoreV1 {
        use mettail_grammar_core::{
            ClosedTheoryTermV1, ObservationDeclV1, ObservationPredicateRoleV1,
        };
        let mut language = fixture();
        let accepting = ClosedTheoryTermV1 {
            variables: Vec::new(),
            terms: vec![term_constructor("Zero", Vec::new())],
            root: TheoryTermId(0),
        };
        let rejecting = ClosedTheoryTermV1 {
            variables: Vec::new(),
            terms: vec![
                term_constructor("Zero", Vec::new()),
                term_constructor("Wrap", vec![TheoryTermId(0)]),
            ],
            root: TheoryTermId(1),
        };
        language.theory.observations.push(ObservationDeclV1 {
            name: "is-zero".into(),
            action: "reduce-add-zero".into(),
            result: "Expr".into(),
            predicate_role: Some(ObservationPredicateRoleV1 {
                input_constructor: "Add".into(),
                accepting,
                rejecting,
            }),
        });
        language
    }

    #[test]
    fn predicate_roles_commit_without_changing_parser_identity() {
        let language = predicate_fixture();
        language.validate().expect("typed, closed predicate role");
        let mut omitted = language.clone();
        omitted.theory.observations[0].predicate_role = None;
        let limits = TheoryImageAdmissionLimits::default();
        let old = compile_theory_semantic_image(&omitted, limits).expect("ordinary observation");
        let image = compile_theory_semantic_image(&language, limits).expect("native distinct role");
        assert_eq!(language.grammar_fingerprint(), omitted.grammar_fingerprint());
        assert_ne!(language.theory_fingerprint(), omitted.theory_fingerprint());
        assert_ne!(language.fingerprint(), omitted.fingerprint());
        assert!(old.validate(&language, limits).is_err(), "no stale role-less image replay");
        let encoded = image.encode(&language, limits).expect("image encoding");
        let decoded = TheorySemanticImageV1::decode(&encoded, &language, limits)
            .expect("role-bound image decode");
        assert_eq!(image, decoded);
    }

    #[test]
    fn predicate_roles_reject_wrong_binding_effect_sort_and_open_terms() {
        let baseline = predicate_fixture();
        let mut bad = baseline.clone();
        let mut duplicate = bad.theory.observations[0].clone();
        duplicate.name = "duplicate-input".into();
        bad.theory.observations.push(duplicate);
        assert!(bad.validate().is_err());
        let mut bad = baseline.clone();
        bad.theory.observations[0].action = "missing".into();
        assert!(bad.validate().is_err());
        let mut bad = baseline.clone();
        bad.theory.observations[0]
            .predicate_role
            .as_mut()
            .expect("role")
            .input_constructor = "missing".into();
        assert!(bad.validate().is_err());
        let mut bad = baseline.clone();
        bad.theory.effects[0].emits.push("host-effect".into());
        assert!(bad.validate().is_err());
        let mut bad = baseline.clone();
        bad.theory.actions[0].transition = TheoryRuleReferenceV1::Handler("ambient".into());
        assert!(bad.validate().is_err());
        let mut bad = baseline.clone();
        bad.theory.observations[0].result = "missing-sort".into();
        assert!(bad.validate().is_err());
        let mut bad = baseline;
        let role = bad.theory.observations[0]
            .predicate_role
            .as_mut()
            .expect("role");
        role.accepting.variables = vec![variable(0, "external")];
        role.accepting.terms = vec![term_variable(0)];
        assert!(bad.validate().is_err(), "an input slot is not a closed constant");
    }

    #[test]
    fn predicate_roles_compare_native_roots_not_arena_coordinates() {
        let mut language = predicate_fixture();
        let role = language.theory.observations[0]
            .predicate_role
            .as_mut()
            .expect("role");
        role.accepting.terms = vec![
            term_constructor("Zero", Vec::new()),
            term_constructor("Add", vec![TheoryTermId(0), TheoryTermId(0)]),
        ];
        role.accepting.root = TheoryTermId(1);
        role.rejecting.terms = vec![
            term_constructor("Zero", Vec::new()),
            term_constructor("Zero", Vec::new()),
            term_constructor("Add", vec![TheoryTermId(0), TheoryTermId(1)]),
        ];
        role.rejecting.root = TheoryTermId(2);
        language
            .validate()
            .expect("shape validation is not native inequality");
        assert!(matches!(
            compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default()),
            Err(TheoryImageCompileError::Image(TheoryImageError::SourceMismatch {
                kind: "equal observation predicate results",
                ..
            }))
        ));
    }

    #[test]
    fn predicate_roles_use_existing_native_unordered_collection_equality() {
        let mut language = predicate_fixture();
        language.theory.sorts.push(TheorySortV1 {
            name: "SetExpr".into(),
            kind: TheorySortKindV1::Collection {
                kind: CollectionKind::Set,
                key: None,
                element: "Expr".into(),
            },
        });
        language.theory.constructors.push(TheoryConstructorV1 {
            name: "BoxSet".into(),
            domain: vec!["SetExpr".into()],
            codomain: "Expr".into(),
        });
        let (production, reduction) = production(
            3,
            "BoxSet",
            vec![SyntaxItem::Collection {
                element: CategoryId(0),
                key: None,
                slot: "items".into(),
                separator: ",".into(),
                kind: CollectionKind::Set,
                key_value_separator: None,
                trailing_separator: false,
            }],
            vec![FieldSource::Input(0)],
        );
        language.grammar.productions.push(production);
        language.grammar.reductions.push(reduction);
        let constant = |elements: Vec<TheoryTermId>| mettail_grammar_core::ClosedTheoryTermV1 {
            variables: Vec::new(),
            terms: vec![
                term_constructor("Zero", Vec::new()),
                term_constructor("Wrap", vec![TheoryTermId(0)]),
                TheoryTermNodeV1 {
                    sort: "SetExpr".into(),
                    form: TheoryTermFormV1::Collection {
                        elements,
                        remainder: None,
                        pathmap_mode: None,
                    },
                },
                term_constructor("BoxSet", vec![TheoryTermId(2)]),
            ],
            root: TheoryTermId(3),
        };
        let role = language.theory.observations[0]
            .predicate_role
            .as_mut()
            .expect("role");
        role.accepting = constant(vec![TheoryTermId(0), TheoryTermId(1)]);
        role.rejecting = constant(vec![TheoryTermId(1), TheoryTermId(0), TheoryTermId(0)]);
        language.validate().expect("closed typed sets");
        assert!(matches!(
            compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default()),
            Err(TheoryImageCompileError::Image(TheoryImageError::SourceMismatch {
                kind: "equal observation predicate results",
                ..
            }))
        ));
    }

    #[test]
    fn predicate_roles_keep_exact_work_limits_and_cancellation() {
        let language = predicate_fixture();
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("valid image");
        let limits = SemanticInputLimits {
            work: 100_000,
            nodes: 1_000,
            bytes: 1_000_000,
        };
        let (result, used) =
            validate_observation_predicate_roles(&language, &image, limits, || false);
        result.expect("bounded native check");
        assert!(used > 0);
        assert!(validate_observation_predicate_roles(
            &language,
            &image,
            SemanticInputLimits { work: used, ..limits },
            || false
        )
        .0
        .is_ok());
        let (under, consumed) = validate_observation_predicate_roles(
            &language,
            &image,
            SemanticInputLimits { work: used - 1, ..limits },
            || false,
        );
        assert!(under.is_err());
        assert!(consumed < used);
        let (cancelled, consumed) =
            validate_observation_predicate_roles(&language, &image, limits, || true);
        assert!(matches!(
            cancelled,
            Err(TheoryImageCompileError::PredicateRole {
                reason: SemanticMatchUndetermined::Cancelled,
                ..
            })
        ));
        assert_eq!(consumed, 0);
    }

    #[test]
    fn predicate_roles_pay_for_omitted_roles_before_inspection() {
        let mut language = predicate_fixture();
        language.theory.observations[0].predicate_role = None;
        let omitted = language.theory.observations[0].clone();
        for name in ["second", "third"] {
            language
                .theory
                .observations
                .push(mettail_grammar_core::ObservationDeclV1 {
                    name: name.into(),
                    ..omitted.clone()
                });
        }
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("ordinary observations require no native constants");
        for ceiling in 0..=3 {
            let (result, consumed) = validate_observation_predicate_roles(
                &language,
                &image,
                SemanticInputLimits { work: ceiling, nodes: 0, bytes: 0 },
                || false,
            );
            assert_eq!(consumed, ceiling);
            if ceiling == 3 {
                result.expect("exactly one paid visit per omitted role");
            } else {
                assert!(matches!(
                    result,
                    Err(TheoryImageCompileError::PredicateRole {
                        reason: SemanticMatchUndetermined::WorkBudgetExhausted,
                        ..
                    })
                ));
            }
        }
        let mut visits = 0;
        let (result, consumed) = validate_observation_predicate_roles(
            &language,
            &image,
            SemanticInputLimits { work: 3, nodes: 0, bytes: 0 },
            || {
                visits += 1;
                visits == 2
            },
        );
        assert_eq!(consumed, 1, "cancelled visit retains its paid prefix");
        assert!(matches!(
            result,
            Err(TheoryImageCompileError::PredicateRole {
                reason: SemanticMatchUndetermined::Cancelled,
                ..
            })
        ));
    }

    #[test]
    fn rule_backed_actions_are_unary_and_match_their_rule_signature() {
        let mut non_unary = fixture();
        non_unary.theory.actions[0].domain.push("Expr".into());
        let errors = non_unary
            .validate()
            .expect_err("a bare rule reference cannot define operand assembly");
        assert!(errors.iter().any(|error| matches!(
            error,
            LanguageCoreValidationError::Theory(
                TheoryValidationError::RuleBackedActionArity {
                    action,
                    actual: 2,
                }
            ) if action == "reduce-add-zero"
        )));

        let mut wrong_source = fixture();
        wrong_source.theory.sorts.push(TheorySortV1 {
            name: "OpaqueInput".into(),
            kind: TheorySortKindV1::Opaque { abi: "fixture/opaque-input/1".into() },
        });
        wrong_source.theory.actions[0].domain = vec!["OpaqueInput".into()];
        let errors = wrong_source
            .validate()
            .expect_err("the action input must be the referenced redex sort");
        assert!(errors.iter().any(|error| matches!(
            error,
            LanguageCoreValidationError::Theory(
                TheoryValidationError::RuleBackedActionSignature {
                    action,
                    rule,
                    source,
                    target,
                    domain,
                    codomain,
                }
            ) if action == "reduce-add-zero"
                && rule == "add-zero"
                && source == "Expr"
                && target == "Expr"
                && domain == &["OpaqueInput"]
                && codomain == "Expr"
        )));
    }

    #[test]
    fn verified_pattern_image_restores_and_dispatches_original_rule_ids() {
        let language = fixture();
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("compile image");
        let automaton = restore_theory_pattern_automaton(&image.patterns)
            .expect("the verified quotient restores");

        let mut egraph = EGraph::new();
        let zero = egraph.add(ENode::new(
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(TheoryConstructorId(0))),
            Vec::new(),
        ));
        let wrapped = egraph.add(ENode::new(
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(TheoryConstructorId(1))),
            vec![zero],
        ));
        let root = egraph.add(ENode::new(
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(TheoryConstructorId(2))),
            vec![zero, wrapped],
        ));

        let run = automaton
            .search_egraph_bounded(&egraph, u64::MAX, || false)
            .expect("bounded scan completes");
        let ids = run
            .run
            .matches
            .iter()
            .map(|matched| matched.pattern.0)
            .collect::<BTreeSet<_>>();
        assert_eq!(ids, BTreeSet::from([0, 1, 2]));
        let add_zero = run
            .run
            .matches
            .iter()
            .find(|matched| matched.pattern.0 == 2)
            .expect("directed add-zero rule matches");
        assert_eq!(add_zero.subst.get("v0"), Some(&wrapped));

        let matcher =
            SemanticTransitionMatcher::restore(&image).expect("the semantic matcher restores once");
        let granted = LanguageRights::from_rights([LanguageRight::Reduce]);
        let match_limits = SemanticTransitionLimits {
            work: 100_000,
            normalization_steps: 1_000,
            outputs: 64,
            frontier: 100_000,
            proofs: 64,
            proof_nodes: 1_000,
            term_nodes: 1_000,
            term_bytes: 64 * 1024,
            output_nodes: 64,
            output_bytes: 64 * 1024,
        };
        let decision = matcher
            .match_action_accounted(
                TheoryActionId(0),
                SemanticActionMatchRequest {
                    image: &image,
                    granted_rights: &granted,
                    egraph: &mut egraph,
                    root,
                    limits: match_limits,
                },
                || false,
            )
            .0;
        let SemanticMatchDecision::Proven(proven) = decision else {
            panic!("the selected action must match: {decision:?}");
        };
        assert_eq!(proven.matches.len(), 1);
        assert_eq!(proven.matches[0].rule, TheoryRuleProgramId(2));
        assert_eq!(proven.matches[0].substitution.get(&TheoryVariableId(0)), Some(&wrapped),);

        let forged_child = egraph.add(ENode::new(
            theory_operator_to_machine(&TheoryImageOperatorV1::Literal {
                sort: TheorySortId(0),
                value: TheoryLiteralV1::Integer(7),
            }),
            Vec::new(),
        ));
        let forged_root = egraph.add(ENode::new(
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(TheoryConstructorId(2))),
            vec![zero, forged_child],
        ));
        assert_eq!(
            matcher
                .match_action_accounted(
                    TheoryActionId(0),
                    SemanticActionMatchRequest {
                        image: &image,
                        granted_rights: &granted,
                        egraph: &mut egraph,
                        root: forged_root,
                        limits: match_limits,
                    },
                    || false,
                )
                .0,
            SemanticMatchDecision::Refuted(SemanticMatchRefutation::RequestRejected),
            "a pattern variable must not admit a malformed value of its declared sort",
        );

        assert_eq!(
            matcher
                .match_action_accounted(
                    TheoryActionId(0),
                    SemanticActionMatchRequest {
                        image: &image,
                        granted_rights: &LanguageRights::none(),
                        egraph: &mut egraph,
                        root,
                        limits: match_limits,
                    },
                    || false,
                )
                .0,
            SemanticMatchDecision::Refuted(SemanticMatchRefutation::RequestRejected),
        );
        assert!(matches!(
            matcher
                .match_action_accounted(
                    TheoryActionId(0),
                    SemanticActionMatchRequest {
                        image: &image,
                        granted_rights: &granted,
                        egraph: &mut egraph,
                        root,
                        limits: match_limits,
                    },
                    || true,
                )
                .0,
            SemanticMatchDecision::Undetermined {
                reason: SemanticMatchUndetermined::Cancelled,
                ..
            }
        ));

        let input = match SemanticTransitionInput::admit(
            egraph,
            root,
            SemanticInputLimits { work: 1_000, nodes: 16, bytes: 64 * 1024 },
            || false,
        ) {
            SemanticInputDecision::Proven(input) => input,
            _ => panic!("the canonical input must be admitted"),
        };
        let decision = matcher.execute_action(
            SemanticActionExecutionRequest {
                image: &image,
                action: TheoryActionId(0),
                granted_rights: &granted,
                input,
                limits: SemanticTransitionLimits {
                    work: 10_000,
                    normalization_steps: 1_000,
                    outputs: 4,
                    frontier: 1_000,
                    proofs: 64,
                    proof_nodes: 1_000,
                    term_nodes: 1_000,
                    term_bytes: 64 * 1024,
                    output_nodes: 16,
                    output_bytes: 64 * 1024,
                },
            },
            || false,
        );
        let SemanticTransitionDecision::Proven(proven) = decision else {
            panic!("the unconditional rewrite must execute");
        };
        assert_eq!(proven.transitions.len(), 1);
        let transition = &proven.transitions[0];
        assert_eq!(transition.receipt.rule, TheoryRuleProgramId(2));
        assert_eq!(transition.output_sort, TheorySortId(0));
        assert_eq!(transition.receipt.resource, SemanticResourceReceipt::NoSemanticGrade);
        assert!(transition.receipt.work > 0);
        assert_ne!(transition.receipt.input, transition.receipt.output);
        assert!(proven.egraph().equiv(transition.output, wrapped));
    }

    #[test]
    fn semantic_input_rejects_an_out_of_arena_root_without_work() {
        let graph = EGraph::new();
        assert!(matches!(
            SemanticTransitionInput::admit(
                graph,
                EClassId(u32::MAX),
                SemanticInputLimits { work: 1, nodes: 1, bytes: 1 },
                || false,
            ),
            SemanticInputDecision::Refuted(SemanticMatchRefutation::RequestRejected)
        ));
    }

    #[test]
    fn accounted_normalization_retains_failed_semantic_alternatives() {
        for judgment_premise in [false, true] {
            let mut language = normalization_fixture(
                SemanticNormalizationBranchingV1::Deterministic,
                &["Zero", "Wrap"],
            );
            language.theory.judgments = judgment_fixture().theory.judgments;
            let mut conditional = language.theory.rewrites[0].clone();
            conditional.name = "conditional-add-zero".into();
            let premise = if judgment_premise {
                TheoryPremiseFormV1::Judgment(JudgmentAtomV1 {
                    judgment: "IsZero".into(),
                    terms: vec![TheoryTermId(0)],
                })
            } else {
                conditional.arena.variables.push(TheoryVariableV1 {
                    id: TheoryVariableId(1),
                    name: "derived".into(),
                    sort: "Expr".into(),
                    role: TheoryVariableRoleV1::Derived,
context_index: None,
binding_role: mettail_grammar_core::rewrite_family::binding_roles::BindingRole::OrdinaryValue,
dependency_scope: Vec::new(),
local_binder: false,
});
                TheoryPremiseFormV1::Transition {
                    source: TheoryVariableId(0),
                    target: TheoryVariableId(1),
                }
            };
            conditional.arena.premises = vec![TheoryPremiseNodeV1 { form: premise }];
            conditional.arena.premise_roots = vec![TheoryPremiseId(0)];
            language.theory.rewrites.push(conditional);
            let image =
                compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
                    .expect("compile failed semantic alternative");
            let matcher = SemanticTransitionMatcher::restore(&image).expect("restore alternatives");
            let rights = LanguageRights::from_rights([
                LanguageRight::Reduce,
                LanguageRight::Check,
                LanguageRight::SearchProof,
            ]);
            let run = |work| {
                matcher.execute_action_accounted(
                    SemanticActionExecutionRequest {
                        image: &image,
                        action: TheoryActionId(0),
                        granted_rights: &rights,
                        input: normalization_input(TheoryConstructorId(1), 2),
                        limits: SemanticTransitionLimits { work, ..normalization_limits() },
                    },
                    || false,
                )
            };
            let (decision, used) = run(100_000);
            let SemanticTransitionDecision::Proven(proven) = decision else {
                panic!("the unconditional sibling must still normalize")
            };
            assert_eq!(proven.transitions.len(), 1);
            assert_eq!(proven.work, used);
            let receipt = &proven.transitions[0].receipt;
            assert_eq!(receipt.work, used);
            assert_eq!(receipt.normalization_hops.len(), 1);
            assert_eq!(receipt.normalization_hops[0].exhaustive_proofs.len(), 1);
            if judgment_premise {
                assert_eq!(
                    proven.stats.application_roots, 1,
                    "the unsuccessful judgment scan survives the successful sibling"
                );
            } else {
                // Each transition scan inspects one root: entry, normalization
                // and the refuted Wrap(Zero) transition premise.
                assert_eq!(proven.stats.root_classes, 3);
            }
            let (exact, reported) = run(used);
            let SemanticTransitionDecision::Proven(exact) = exact else {
                panic!("exact limit")
            };
            assert_eq!(reported, used);
            assert_eq!(&exact.transitions[0].receipt, receipt);
            assert!(matches!(run(used - 1), (SemanticTransitionDecision::Undetermined {
                reason: SemanticMatchUndetermined::WorkBudgetExhausted, work, ..
            }, reported) if work == reported && reported == used - 1));
        }
    }

    #[test]
    fn accounted_refuted_guard_is_charged_exactly_once() {
        let guard = CanonicalValue::String("fixture/guard/accounted".into());
        let commitment = theory_guard_commitment_v1(&guard).expect("guard commitment");
        let mut language = fixture();
        language.theory.rewrites[0].arena.premises =
            vec![TheoryPremiseNodeV1 { form: TheoryPremiseFormV1::Guard(guard) }];
        language.theory.rewrites[0].arena.premise_roots = vec![TheoryPremiseId(0)];
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("compile guard fixture");
        let matcher = SemanticTransitionMatcher::restore(&image).expect("restore guard matcher");
        let rights = LanguageRights::from_rights([LanguageRight::Reduce]);
        let run = |guard_work| {
            let mut evaluator = FixedGuardEvaluator {
                expected_guard: commitment,
                decision: SemanticGuardDecision::Refuted { work: guard_work },
                calls: 0,
            };
            let (decision, used) = matcher.execute_action_with_guards_accounted(
                SemanticActionExecutionRequest {
                    image: &image,
                    action: TheoryActionId(0),
                    granted_rights: &rights,
                    input: normalization_input(TheoryConstructorId(1), 1),
                    limits: normalization_limits(),
                },
                &mut evaluator,
                || false,
            );
            assert!(matches!(
                decision,
                SemanticTransitionDecision::Refuted {
                    reason: SemanticMatchRefutation::PremiseRefuted,
                    ..
                }
            ));
            assert_eq!(evaluator.calls, 1);
            used
        };
        assert_eq!(run(2), run(0) + 2);
    }

    #[test]
    fn accounted_matcher_preserves_refutation_and_post_scan_failure_work() {
        let language = fixture();
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("compile accounted matcher fixture");
        let matcher = SemanticTransitionMatcher::restore(&image).expect("restore matcher");
        let rights = LanguageRights::from_rights([LanguageRight::Reduce]);
        let mut graph = EGraph::new();
        let zero = graph.add(ENode::leaf(theory_operator_to_machine(
            &TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
        )));
        let run = |image: &TheorySemanticImageV1,
                   graph: &mut EGraph<_>,
                   rights: &LanguageRights,
                   root,
                   work| {
            matcher.match_action_accounted(
                TheoryActionId(0),
                SemanticActionMatchRequest {
                    image,
                    granted_rights: rights,
                    egraph: graph,
                    root,
                    limits: SemanticTransitionLimits { work, ..normalization_limits() },
                },
                || false,
            )
        };
        let (decision, used, stats) = run(&image, &mut graph, &rights, zero, 100_000);
        assert_eq!(decision, SemanticMatchDecision::Refuted(SemanticMatchRefutation::NoTransition));
        assert!(used > 0);
        assert!(stats.root_classes > 0);
        assert_eq!(run(&image, &mut graph, &rights, zero, used), (decision, used, stats));
        // An unaffordable atomic preparation charge leaves the completed
        // validation and scan prefix intact; it does not spend the remainder.
        let preparation = u64::try_from(image.rules.len() + image.patterns.entries.len())
            .expect("fixture preparation work fits u64");
        let completed_prefix = used - preparation;
        assert!(matches!(run(&image, &mut graph, &rights, zero, used - 1),
            (SemanticMatchDecision::Undetermined {
                reason: SemanticMatchUndetermined::WorkBudgetExhausted, work, ..
            }, reported, _) if work == reported && reported == completed_prefix));
        assert_eq!(run(&image, &mut graph, &LanguageRights::none(), zero, 100_000).1, 0);

        // Deliberately corrupt evidence consumed AFTER a successful scan.
        // Zero matches no rule, so the reference report is exactly validation,
        // scan, and preparation work, with no substitution or fallback materialization.
        let mut forged = image.clone();
        forged.patterns.entries[0].rule = TheoryRuleProgramId(u32::MAX);
        let (decision, failed_work, failed_stats) =
            run(&forged, &mut graph, &rights, zero, 100_000);
        assert!(matches!(decision, SemanticMatchDecision::Undetermined {
            reason: SemanticMatchUndetermined::InvalidImageEvidence, work, ..
        } if work == used));
        assert_eq!((failed_work, failed_stats), (used, stats));

        let invalid =
            graph.add(ENode::leaf(theory_operator_to_machine(&TheoryImageOperatorV1::Literal {
                sort: TheorySortId(0),
                value: TheoryLiteralV1::Integer(7),
            })));
        let (decision, malformed_work, _) = run(&image, &mut graph, &rights, invalid, 100_000);
        assert_eq!(
            decision,
            SemanticMatchDecision::Refuted(SemanticMatchRefutation::RequestRejected)
        );
        assert!(malformed_work > 0, "typed validation already consumed work");
    }

    #[test]
    fn accounted_judgment_retains_negative_heads_and_failed_alternatives() {
        let mut language = judgment_fixture();
        let mut graph = EGraph::new();
        let zero = graph.add(ENode::leaf(theory_operator_to_machine(
            &TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
        )));
        let wrapped = graph.add(ENode::new(
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(TheoryConstructorId(1))),
            vec![zero],
        ));
        let rights =
            LanguageRights::from_rights([LanguageRight::Check, LanguageRight::SearchProof]);
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("compile judgment fixture");
        let matcher = SemanticTransitionMatcher::restore(&image).expect("restore judgment matcher");
        let (heads, head_work, _) = matcher.match_judgment_heads_accounted(
            SemanticJudgmentHeadRequest {
                image: &image,
                judgment: TheoryJudgmentId(0),
                granted_rights: &rights,
                egraph: &graph,
                arguments: &[wrapped],
                work_limit: 100_000,
            },
            || false,
        );
        assert_eq!(
            heads,
            SemanticJudgmentHeadDecision::Refuted(SemanticMatchRefutation::NoTransition)
        );
        assert!(head_work > 0);
        let limits = SemanticJudgmentLimits {
            work: 100_000,
            frontier: 1_000,
            proofs: 16,
            proof_nodes: 1_000,
            term_nodes: 1_000,
            term_bytes: 64 * 1024,
        };
        let run = |work| {
            matcher.prove_ground_judgment_accounted(
                SemanticJudgmentProofRequest {
                    image: &image,
                    judgment: TheoryJudgmentId(0),
                    granted_rights: &rights,
                    egraph: &graph,
                    arguments: &[wrapped],
                    limits: SemanticJudgmentLimits { work, ..limits },
                },
                || false,
            )
        };
        let (decision, used, stats) = run(limits.work);
        assert!(matches!(
            decision,
            SemanticJudgmentDecision::Refuted(SemanticMatchRefutation::PremiseRefuted)
        ));
        assert!(used > head_work);
        assert_eq!(stats.application_roots, 1, "the refuted child scan must be absorbed");
        assert!(
            matches!(run(used), (SemanticJudgmentDecision::Refuted(_), exact, _) if exact == used)
        );
        assert!(matches!(run(used - 1), (SemanticJudgmentDecision::Undetermined {
            reason: SemanticMatchUndetermined::WorkBudgetExhausted, work, ..
        }, reported, _) if work == reported && reported == used - 1));

        // Reach(Wrap(Zero), Wrap(Zero)) has a reflexive proof and an alternative
        // requiring IsZero(Wrap(Zero)). The premise argument is a matched ground
        // reference, so it actually exercises the nested head-scan path rather
        // than the Horn fallback for a clause-constructed synthetic term.
        language.theory.judgments[1].rules.truncate(1);
        language.theory.judgments[1].rules.insert(
            0,
            JudgmentRuleV1 {
                name: "reach-with-refuted-premise".into(),
                variables: vec![variable(0, "x")],
                terms: vec![term_variable(0)],
                premises: vec![JudgmentAtomV1 {
                    judgment: "IsZero".into(),
                    terms: vec![TheoryTermId(0)],
                }],
                conclusion: JudgmentAtomV1 {
                    judgment: "Reach".into(),
                    terms: vec![TheoryTermId(0), TheoryTermId(0)],
                },
            },
        );
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("compile failed-alternative fixture");
        let matcher = SemanticTransitionMatcher::restore(&image).expect("restore alternatives");
        let (decision, used, stats) = matcher.prove_ground_judgment_accounted(
            SemanticJudgmentProofRequest {
                image: &image,
                judgment: TheoryJudgmentId(1),
                granted_rights: &rights,
                egraph: &graph,
                arguments: &[wrapped, wrapped],
                limits,
            },
            || false,
        );
        let SemanticJudgmentDecision::Proven(proven) = decision else {
            panic!("the reflexive proof remains available")
        };
        assert_eq!(proven.proofs.len(), 1);
        assert_eq!(stats.application_roots, 2);
        assert_eq!(proven.work, used);
        assert_eq!(proven.proofs[0].work, used);
        assert!(used > head_work);
    }

    #[test]
    fn accounted_actions_keep_all_outcomes_prefixes_and_exact_limits() {
        let mut divergent = normalization_fixture(
            SemanticNormalizationBranchingV1::Deterministic,
            &["Zero", "Wrap"],
        );
        divergent
            .theory
            .rewrites
            .push(divergent_add_zero_rule("wrap-add-zero"));
        for (language, inner, layers, expected) in [
            (fixture(), TheoryConstructorId(0), 0, SemanticMatchRefutation::NoTransition),
            (
                normalization_fixture(SemanticNormalizationBranchingV1::Deterministic, &["Zero"]),
                TheoryConstructorId(1),
                1,
                SemanticMatchRefutation::StuckNonterminal,
            ),
            (
                divergent,
                TheoryConstructorId(0),
                2,
                SemanticMatchRefutation::NormalizationDeterminismClaimViolated,
            ),
        ] {
            let image =
                compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
                    .expect("compile action outcome fixture");
            let matcher = SemanticTransitionMatcher::restore(&image).expect("restore action");
            let rights = LanguageRights::from_rights([LanguageRight::Reduce]);
            let run = |limit| {
                matcher.execute_action_accounted(
                    SemanticActionExecutionRequest {
                        image: &image,
                        action: TheoryActionId(0),
                        granted_rights: &rights,
                        input: normalization_input(inner, layers),
                        limits: SemanticTransitionLimits { work: limit, ..normalization_limits() },
                    },
                    || false,
                )
            };
            let admission = normalization_input(inner, layers).admission_work();
            let (decision, used) = run(100_000);
            assert!(
                matches!(decision, SemanticTransitionDecision::Refuted { ref reason, .. } if *reason == expected)
            );
            assert!(used > admission);
            assert!(
                matches!(run(used), (SemanticTransitionDecision::Refuted { ref reason, .. }, exact)
                if *reason == expected && exact == used)
            );
            assert!(matches!(run(used - 1), (SemanticTransitionDecision::Undetermined {
                reason: SemanticMatchUndetermined::WorkBudgetExhausted, work, ..
            }, reported) if work == reported && reported >= admission && reported <= used - 1));
            assert!(matches!(run(admission - 1), (SemanticTransitionDecision::Undetermined {
                reason: SemanticMatchUndetermined::WorkBudgetExhausted, work: 0, ..
            }, reported) if reported == admission));
        }
    }

    #[test]
    fn accounted_action_success_and_cancellation_report_one_aggregate() {
        let language =
            normalization_fixture(SemanticNormalizationBranchingV1::Deterministic, &["Zero"]);
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("compile normalization");
        let matcher = SemanticTransitionMatcher::restore(&image).expect("restore normalization");
        let rights = LanguageRights::from_rights([LanguageRight::Reduce]);
        let run = |limit, cancel_at| {
            let mut calls = 0;
            let result = matcher.execute_action_accounted(
                SemanticActionExecutionRequest {
                    image: &image,
                    action: TheoryActionId(0),
                    granted_rights: &rights,
                    input: normalization_input(TheoryConstructorId(0), 2),
                    limits: SemanticTransitionLimits { work: limit, ..normalization_limits() },
                },
                || {
                    calls += 1;
                    calls == cancel_at
                },
            );
            (result, calls)
        };
        let ((decision, used), calls) = run(100_000, usize::MAX);
        let SemanticTransitionDecision::Proven(proven) = decision else {
            panic!("normalization succeeds")
        };
        assert_eq!(proven.work, used);
        assert!(proven.transitions.iter().all(|t| t.receipt.work == used));
        let ((exact, exact_work), _) = run(used, usize::MAX);
        let SemanticTransitionDecision::Proven(exact) = exact else {
            panic!("exact allowance succeeds")
        };
        assert_eq!(exact_work, used);
        assert_eq!(exact.transitions[0].receipt, proven.transitions[0].receipt);
        assert!(
            matches!(run(used - 1, usize::MAX).0, (SemanticTransitionDecision::Undetermined {
            reason: SemanticMatchUndetermined::WorkBudgetExhausted, work, ..
        }, reported) if work == reported && reported == used - 1)
        );
        let admission = normalization_input(TheoryConstructorId(0), 2).admission_work();
        for boundary in 1..=calls {
            let ((decision, reported), _) = run(100_000, boundary);
            assert!(
                matches!(decision, SemanticTransitionDecision::Undetermined {
                reason: SemanticMatchUndetermined::Cancelled, work, ..
            } if work == reported),
                "cancellation boundary {boundary}"
            );
            assert!(reported >= admission && reported <= used);
        }
    }

    #[test]
    fn unsafe_reverse_orientation_is_retained_but_not_executable() {
        let mut language = fixture();
        let arena = TheoryRuleArenaV1 {
            variables: vec![variable(0, "x"), variable(1, "y")],
            terms: vec![
                term_variable(0),
                term_variable(1),
                term_constructor("Add", vec![TheoryTermId(0), TheoryTermId(1)]),
                term_constructor("Wrap", vec![TheoryTermId(0)]),
            ],
            premises: Vec::new(),
            premise_roots: Vec::new(),
        };
        language.theory.equations[0] = TheoryEquationV1 {
            name: "projection".into(),
            arena,
            left: TheoryTermId(2),
            right: TheoryTermId(3),
        };
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("compile image");
        assert_eq!(image.rules[0].disposition, TheoryRuleDispositionV1::Executable);
        assert_eq!(
            image.rules[1].disposition,
            TheoryRuleDispositionV1::Suppressed(TheoryRuleSuppressionV1::UnboundTemplate {
                variable: TheoryVariableId(1),
            },)
        );
        assert_eq!(image.patterns.entries.len(), 2);
    }

    #[test]
    fn source_limits_and_structurally_non_progressing_rules_fail_closed() {
        let language = fixture();
        let limits = TheoryImageAdmissionLimits {
            max_total_term_nodes: 1,
            ..TheoryImageAdmissionLimits::default()
        };
        assert!(matches!(
            compile_theory_semantic_image(&language, limits),
            Err(TheoryImageCompileError::Image(TheoryImageError::LimitExceeded("term nodes")))
        ));
        let limits = TheoryImageAdmissionLimits {
            max_total_constructor_arguments: 1,
            ..TheoryImageAdmissionLimits::default()
        };
        assert!(matches!(
            compile_theory_semantic_image(&language, limits),
            Err(TheoryImageCompileError::Image(TheoryImageError::LimitExceeded(
                "constructor arguments"
            )))
        ));
        let limits = TheoryImageAdmissionLimits {
            max_automaton_slot_references: 1,
            ..TheoryImageAdmissionLimits::default()
        };
        assert!(matches!(
            compile_theory_semantic_image(&language, limits),
            Err(TheoryImageCompileError::Image(TheoryImageError::LimitExceeded(
                "automaton slot references"
            )))
        ));

        let mut language = fixture();
        let arena = TheoryRuleArenaV1 {
            variables: vec![variable(0, "x")],
            terms: vec![
                term_variable(0),
                term_constructor("Zero", Vec::new()),
                term_constructor("Add", vec![TheoryTermId(1), TheoryTermId(0)]),
                term_constructor("Zero", Vec::new()),
                term_constructor("Add", vec![TheoryTermId(3), TheoryTermId(0)]),
            ],
            premises: Vec::new(),
            premise_roots: Vec::new(),
        };
        language.theory.rewrites[0] = TheoryRewriteV1 {
            name: "duplicate-shape".into(),
            arena,
            left: TheoryTermId(2),
            right: TheoryTermId(4),
        };
        language.theory.actions[0].transition =
            TheoryRuleReferenceV1::Rewrite("duplicate-shape".into());
        assert_eq!(
            compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default(),),
            Err(TheoryImageCompileError::NonProgressing { rule: "duplicate-shape".into() })
        );
    }

    #[test]
    fn bounded_wire_codec_round_trips_and_rejects_untrusted_lengths() {
        let language =
            normalization_fixture(SemanticNormalizationBranchingV1::Deterministic, &["Zero"]);
        let limits = TheoryImageAdmissionLimits::default();
        let image = compile_theory_semantic_image(&language, limits).expect("compile image");
        let bytes = image.encode(&language, limits).expect("encode image");
        let decoded = TheorySemanticImageV1::decode(&bytes, &language, limits)
            .expect("decode admitted image");
        assert_eq!(decoded, image);
        assert_eq!(decoded.fingerprint().unwrap(), image.fingerprint().unwrap());
        assert_eq!(decoded.resource_profile, TheoryResourceProfileV1::Uncosted);
        assert!(matches!(
            decoded.actions[0].execution,
            TheoryActionExecutionImageV1::Normalize {
                relation_sort: TheorySortId(0),
                ref terminal_constructors,
                branching: SemanticNormalizationBranchingV1::Deterministic,
            } if terminal_constructors == &[TheoryConstructorId(0)]
        ));

        let mut obsolete_abi = bytes.clone();
        obsolete_abi[8..10].copy_from_slice(&(image.abi - 1).to_le_bytes());
        assert_eq!(
            TheorySemanticImageV1::decode(&obsolete_abi, &language, limits),
            Err(TheoryImageError::UnsupportedAbi(image.abi - 1))
        );

        let mut forged_profile = image.clone();
        forged_profile.resource_profile =
            TheoryResourceProfileV1::Costed { grade_sort: TheorySortId(0) };
        assert!(matches!(
            forged_profile.validate(&language, limits),
            Err(TheoryImageError::SourceMismatch { kind: "resource profile", .. })
        ));

        let mut forged_count = bytes.clone();
        let resource_profile_wire_len = match image.resource_profile {
            TheoryResourceProfileV1::Uncosted => 1,
            TheoryResourceProfileV1::Costed { .. } => 1 + std::mem::size_of::<u32>(),
        };
        // The canonical header contains the image, compiler, and primitive
        // substrate ABI fields before its three 32-byte commitments.
        let language_fingerprint_offset = 8 + std::mem::size_of::<u16>() * 3;
        let sort_count_offset = language_fingerprint_offset + 32 * 3 + resource_profile_wire_len;
        forged_count[sort_count_offset..sort_count_offset + 4]
            .copy_from_slice(&u32::MAX.to_le_bytes());
        assert!(matches!(
            TheorySemanticImageV1::decode(&forged_count, &language, limits),
            Err(TheoryImageError::SourceMismatch { kind: "sort count", .. })
        ));

        let mut forged_fingerprint = bytes.clone();
        forged_fingerprint[language_fingerprint_offset] ^= 1;
        assert!(matches!(
            TheorySemanticImageV1::decode(&forged_fingerprint, &language, limits),
            Err(TheoryImageError::FingerprintMismatch("language"))
        ));
        assert_eq!(
            TheorySemanticImageV1::decode(&bytes[..bytes.len() - 1], &language, limits),
            Err(TheoryImageError::Truncated)
        );
    }

    #[test]
    fn judgment_programs_compile_with_dense_ownership_and_round_trip_canonically() {
        let language = judgment_fixture();
        language.validate().expect("judgment fixture language");
        let limits = TheoryImageAdmissionLimits::default();
        let image = compile_theory_semantic_image(&language, limits)
            .expect("compile judgment-bearing image");

        assert_eq!(image.judgments.len(), 2);
        assert_eq!(image.judgments[0].rules, vec![TheoryJudgmentRuleProgramId(0)]);
        assert_eq!(
            image.judgments[1].rules,
            vec![TheoryJudgmentRuleProgramId(1), TheoryJudgmentRuleProgramId(2)]
        );
        assert_eq!(
            image
                .judgment_rules
                .iter()
                .map(|rule| (rule.id, rule.owner))
                .collect::<Vec<_>>(),
            vec![
                (TheoryJudgmentRuleProgramId(0), TheoryJudgmentId(0)),
                (TheoryJudgmentRuleProgramId(1), TheoryJudgmentId(1)),
                (TheoryJudgmentRuleProgramId(2), TheoryJudgmentId(1)),
            ]
        );
        assert_eq!(image.judgment_patterns.entries.len(), 3);

        let bytes = image
            .encode(&language, limits)
            .expect("encode judgment image");
        let decoded = TheorySemanticImageV1::decode(&bytes, &language, limits)
            .expect("decode judgment image");
        assert_eq!(decoded, image);
        assert_eq!(
            decoded
                .encode(&language, limits)
                .expect("re-encode judgment image"),
            bytes
        );
    }

    #[test]
    fn judgment_heads_use_the_virtual_root_and_separate_proof_authority() {
        let language = judgment_fixture();
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("compile judgment-bearing image");
        let matcher = SemanticTransitionMatcher::restore(&image)
            .expect("restore transition and judgment automata");
        let mut egraph = EGraph::new();
        let zero = egraph.add(ENode::new(
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(TheoryConstructorId(0))),
            Vec::new(),
        ));
        let wrapped = egraph.add(ENode::new(
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(TheoryConstructorId(1))),
            vec![zero],
        ));
        let nodes_before = egraph.node_count();
        let proof_rights =
            LanguageRights::from_rights([LanguageRight::Check, LanguageRight::SearchProof]);

        let decision = matcher.match_judgment_heads(
            SemanticJudgmentHeadRequest {
                image: &image,
                judgment: TheoryJudgmentId(1),
                granted_rights: &proof_rights,
                egraph: &egraph,
                arguments: &[wrapped, wrapped],
                work_limit: u64::MAX,
            },
            || false,
        );
        let SemanticJudgmentHeadDecision::Proven(proven) = decision else {
            panic!("the Reach heads must match: {decision:?}");
        };
        assert_eq!(
            proven
                .matches
                .iter()
                .map(|matched| matched.rule)
                .collect::<Vec<_>>(),
            vec![TheoryJudgmentRuleProgramId(1), TheoryJudgmentRuleProgramId(2),]
        );
        assert_eq!(proven.matches[0].substitution.get(&TheoryVariableId(0)), Some(&wrapped));
        assert_eq!(
            proven.matches[1].substitution,
            BTreeMap::from([(TheoryVariableId(0), zero), (TheoryVariableId(1), zero),])
        );
        assert_eq!(egraph.node_count(), nodes_before, "query roots stay virtual");

        assert_eq!(
            matcher.match_judgment_heads(
                SemanticJudgmentHeadRequest {
                    image: &image,
                    judgment: TheoryJudgmentId(1),
                    granted_rights: &LanguageRights::from_rights([LanguageRight::Check]),
                    egraph: &egraph,
                    arguments: &[wrapped, wrapped],
                    work_limit: u64::MAX,
                },
                || false,
            ),
            SemanticJudgmentHeadDecision::Refuted(SemanticMatchRefutation::RequestRejected)
        );
        assert!(matches!(
            matcher.match_judgment_heads(
                SemanticJudgmentHeadRequest {
                    image: &image,
                    judgment: TheoryJudgmentId(1),
                    granted_rights: &proof_rights,
                    egraph: &egraph,
                    arguments: &[wrapped, wrapped],
                    work_limit: u64::MAX,
                },
                || true,
            ),
            SemanticJudgmentHeadDecision::Undetermined {
                reason: SemanticMatchUndetermined::Cancelled,
                work: 0,
                ..
            }
        ));
    }

    #[test]
    fn judgment_proof_search_is_recursive_bounded_and_fail_closed() {
        let language = judgment_fixture();
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("compile judgment-bearing image");
        let matcher = SemanticTransitionMatcher::restore(&image)
            .expect("restore transition and judgment automata");
        let mut egraph = EGraph::new();
        let zero = egraph.add(ENode::new(
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(TheoryConstructorId(0))),
            Vec::new(),
        ));
        let wrapped = egraph.add(ENode::new(
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(TheoryConstructorId(1))),
            vec![zero],
        ));
        let forged = egraph.add(ENode::new(
            dovetail::key::FramedSemanticOperator::new(17, vec![b"not-a-theory-term".to_vec()]),
            Vec::new(),
        ));
        let proof_rights =
            LanguageRights::from_rights([LanguageRight::Check, LanguageRight::SearchProof]);
        let ample = SemanticJudgmentLimits {
            work: u64::MAX,
            frontier: 16,
            proofs: 16,
            proof_nodes: 16,
            term_nodes: 16,
            term_bytes: 4_096,
        };

        let decision = matcher.prove_ground_judgment(
            SemanticJudgmentProofRequest {
                image: &image,
                judgment: TheoryJudgmentId(1),
                granted_rights: &proof_rights,
                egraph: &egraph,
                arguments: &[wrapped, wrapped],
                limits: ample,
            },
            || false,
        );
        let SemanticJudgmentDecision::Proven(proven) = decision else {
            panic!("Reach(Wrap(Zero), Wrap(Zero)) must be proved: {decision:?}");
        };
        assert_eq!(proven.proofs.len(), 2, "reflexivity and congruence are distinct proofs");
        assert!(proven.proofs.iter().any(|proof| {
            proof.steps.len() == 1
                && proof.steps[0].rule == TheoryJudgmentRuleProgramId(1)
                && proof.steps[0].parent_activation.is_none()
        }));
        assert!(proven.proofs.iter().any(|proof| {
            proof.steps.len() == 2
                && proof.steps[0].rule == TheoryJudgmentRuleProgramId(2)
                && proof.steps[0].parent_activation.is_none()
                && proof.steps[1].rule == TheoryJudgmentRuleProgramId(1)
                && proof.steps[1].parent_activation == Some(proof.steps[0].activation)
                && proof.steps[1].premise_index == Some(0)
        }));
        assert!(proven.proofs.iter().all(|proof| proof.work == proven.work));

        let exact_work = proven.work;
        let exact = matcher.prove_ground_judgment(
            SemanticJudgmentProofRequest {
                image: &image,
                judgment: TheoryJudgmentId(1),
                granted_rights: &proof_rights,
                egraph: &egraph,
                arguments: &[wrapped, wrapped],
                limits: SemanticJudgmentLimits { work: exact_work, ..ample },
            },
            || false,
        );
        assert!(matches!(exact, SemanticJudgmentDecision::Proven(_)));
        let exhausted = matcher.prove_ground_judgment(
            SemanticJudgmentProofRequest {
                image: &image,
                judgment: TheoryJudgmentId(1),
                granted_rights: &proof_rights,
                egraph: &egraph,
                arguments: &[wrapped, wrapped],
                limits: SemanticJudgmentLimits { work: exact_work - 1, ..ample },
            },
            || false,
        );
        assert!(matches!(
            exhausted,
            SemanticJudgmentDecision::Undetermined {
                reason: SemanticMatchUndetermined::WorkBudgetExhausted,
                ..
            }
        ));

        assert_eq!(
            matcher.prove_ground_judgment(
                SemanticJudgmentProofRequest {
                    image: &image,
                    judgment: TheoryJudgmentId(0),
                    granted_rights: &proof_rights,
                    egraph: &egraph,
                    arguments: &[wrapped],
                    limits: ample,
                },
                || false,
            ),
            SemanticJudgmentDecision::Refuted(SemanticMatchRefutation::PremiseRefuted)
        );
        assert_eq!(
            matcher.prove_ground_judgment(
                SemanticJudgmentProofRequest {
                    image: &image,
                    judgment: TheoryJudgmentId(1),
                    granted_rights: &LanguageRights::from_rights([LanguageRight::Check]),
                    egraph: &egraph,
                    arguments: &[wrapped, wrapped],
                    limits: ample,
                },
                || false,
            ),
            SemanticJudgmentDecision::Refuted(SemanticMatchRefutation::RequestRejected)
        );
        assert_eq!(
            matcher.prove_ground_judgment(
                SemanticJudgmentProofRequest {
                    image: &image,
                    judgment: TheoryJudgmentId(0),
                    granted_rights: &proof_rights,
                    egraph: &egraph,
                    arguments: &[forged],
                    limits: ample,
                },
                || false,
            ),
            SemanticJudgmentDecision::Refuted(SemanticMatchRefutation::RequestRejected)
        );
        assert!(matches!(
            matcher.prove_ground_judgment(
                SemanticJudgmentProofRequest {
                    image: &image,
                    judgment: TheoryJudgmentId(1),
                    granted_rights: &proof_rights,
                    egraph: &egraph,
                    arguments: &[wrapped, wrapped],
                    limits: ample,
                },
                || true,
            ),
            SemanticJudgmentDecision::Undetermined {
                reason: SemanticMatchUndetermined::Cancelled,
                work: 0,
                ..
            }
        ));
        assert!(matches!(
            matcher.prove_ground_judgment(
                SemanticJudgmentProofRequest {
                    image: &image,
                    judgment: TheoryJudgmentId(1),
                    granted_rights: &proof_rights,
                    egraph: &egraph,
                    arguments: &[wrapped, wrapped],
                    limits: SemanticJudgmentLimits { frontier: 1, ..ample },
                },
                || false,
            ),
            SemanticJudgmentDecision::Undetermined {
                reason: SemanticMatchUndetermined::FrontierLimitExceeded,
                ..
            }
        ));
        assert!(matches!(
            matcher.prove_ground_judgment(
                SemanticJudgmentProofRequest {
                    image: &image,
                    judgment: TheoryJudgmentId(1),
                    granted_rights: &proof_rights,
                    egraph: &egraph,
                    arguments: &[wrapped, wrapped],
                    limits: SemanticJudgmentLimits { proofs: 1, ..ample },
                },
                || false,
            ),
            SemanticJudgmentDecision::Undetermined {
                reason: SemanticMatchUndetermined::ProofLimitExceeded,
                ..
            }
        ));
    }

    #[test]
    fn action_judgment_premises_share_the_checked_horn_prover_and_authority() {
        let mut language = judgment_fixture();
        language.theory.rewrites[0] = TheoryRewriteV1 {
            name: "unwrap-if-zero".into(),
            arena: TheoryRuleArenaV1 {
                variables: vec![variable(0, "value")],
                terms: vec![term_variable(0), term_constructor("Wrap", vec![TheoryTermId(0)])],
                premises: vec![TheoryPremiseNodeV1 {
                    form: TheoryPremiseFormV1::Judgment(JudgmentAtomV1 {
                        judgment: "IsZero".into(),
                        terms: vec![TheoryTermId(0)],
                    }),
                }],
                premise_roots: vec![TheoryPremiseId(0)],
            },
            left: TheoryTermId(1),
            right: TheoryTermId(0),
        };
        language.theory.actions[0].transition =
            TheoryRuleReferenceV1::Rewrite("unwrap-if-zero".into());
        language.validate().expect("judgment-premise fixture");
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("compile judgment-premise image");
        let matcher = SemanticTransitionMatcher::restore(&image)
            .expect("restore action and judgment automata");
        let rights = LanguageRights::from_rights([
            LanguageRight::Reduce,
            LanguageRight::Check,
            LanguageRight::SearchProof,
        ]);
        let limits = SemanticTransitionLimits {
            work: 100_000,
            normalization_steps: 1_000,
            outputs: 8,
            frontier: 1_000,
            proofs: 16,
            proof_nodes: 1_000,
            term_nodes: 1_000,
            term_bytes: 64 * 1024,
            output_nodes: 64,
            output_bytes: 64 * 1024,
        };

        let mut graph = EGraph::new();
        let zero = graph.add(ENode::leaf(theory_operator_to_machine(
            &TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
        )));
        let wrapped_zero = graph.add(ENode::new(
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(TheoryConstructorId(1))),
            vec![zero],
        ));
        let input = match SemanticTransitionInput::admit(
            graph,
            wrapped_zero,
            SemanticInputLimits { work: 1_000, nodes: 16, bytes: 64 * 1024 },
            || false,
        ) {
            SemanticInputDecision::Proven(input) => input,
            _ => panic!("admit judgment-premise input"),
        };
        let decision = matcher.execute_action(
            SemanticActionExecutionRequest {
                image: &image,
                action: TheoryActionId(0),
                granted_rights: &rights,
                input,
                limits,
            },
            || false,
        );
        let SemanticTransitionDecision::Proven(proven) = decision else {
            panic!("a proved judgment premise must enable its rewrite");
        };
        assert_eq!(proven.transitions.len(), 1);
        assert!(proven.egraph().equiv(proven.transitions[0].output, zero));
        assert_eq!(
            proven.transitions[0].receipt.premises,
            vec![crate::SemanticPremiseReceipt::Judgment {
                rule: TheoryRuleProgramId(2),
                premise: 0,
                judgment: TheoryJudgmentId(0),
                proofs: 1,
                proof_steps: 1,
            }]
        );

        let mut graph = EGraph::new();
        let zero = graph.add(ENode::leaf(theory_operator_to_machine(
            &TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
        )));
        let wrapped_zero = graph.add(ENode::new(
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(TheoryConstructorId(1))),
            vec![zero],
        ));
        let double_wrapped = graph.add(ENode::new(
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(TheoryConstructorId(1))),
            vec![wrapped_zero],
        ));
        let input = match SemanticTransitionInput::admit(
            graph,
            double_wrapped,
            SemanticInputLimits { work: 1_000, nodes: 16, bytes: 64 * 1024 },
            || false,
        ) {
            SemanticInputDecision::Proven(input) => input,
            _ => panic!("admit refuted judgment-premise input"),
        };
        assert!(matches!(
            matcher.execute_action(
                SemanticActionExecutionRequest {
                    image: &image,
                    action: TheoryActionId(0),
                    granted_rights: &rights,
                    input,
                    limits,
                },
                || false,
            ),
            SemanticTransitionDecision::Refuted {
                reason: SemanticMatchRefutation::PremiseRefuted,
                ..
            }
        ));

        let mut graph = EGraph::new();
        let zero = graph.add(ENode::leaf(theory_operator_to_machine(
            &TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
        )));
        let wrapped_zero = graph.add(ENode::new(
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(TheoryConstructorId(1))),
            vec![zero],
        ));
        let input = match SemanticTransitionInput::admit(
            graph,
            wrapped_zero,
            SemanticInputLimits { work: 1_000, nodes: 16, bytes: 64 * 1024 },
            || false,
        ) {
            SemanticInputDecision::Proven(input) => input,
            _ => panic!("admit authority test input"),
        };
        assert!(matches!(
            matcher.execute_action(
                SemanticActionExecutionRequest {
                    image: &image,
                    action: TheoryActionId(0),
                    granted_rights: &LanguageRights::from_rights([LanguageRight::Reduce]),
                    input,
                    limits,
                },
                || false,
            ),
            SemanticTransitionDecision::Refuted {
                reason: SemanticMatchRefutation::RequestRejected,
                ..
            }
        ));
    }

    #[test]
    fn judgment_image_validation_rejects_owner_id_and_dispatch_tampering() {
        let language = judgment_fixture();
        let limits = TheoryImageAdmissionLimits::default();
        let image = compile_theory_semantic_image(&language, limits)
            .expect("compile judgment-bearing image");

        let mut wrong_owner = image.clone();
        wrong_owner.judgment_rules[0].owner = TheoryJudgmentId(1);
        assert!(matches!(
            wrong_owner.validate(&language, limits),
            Err(TheoryImageError::SourceMismatch { kind: "judgment rule", .. })
        ));

        let mut sparse_rule = image.clone();
        sparse_rule.judgment_rules[1].id = TheoryJudgmentRuleProgramId(7);
        assert!(matches!(
            sparse_rule.validate(&language, limits),
            Err(TheoryImageError::NonDenseId { kind: "judgment rule", .. })
        ));

        let mut wrong_dispatch = image;
        let root = wrong_dispatch
            .judgment_patterns
            .states
            .iter_mut()
            .find(|state| {
                matches!(
                    state.form,
                    TheoryPatternStateFormV1::Apply {
                        operator: TheoryImageOperatorV1::Judgment { .. },
                        ..
                    }
                )
            })
            .expect("judgment root state");
        let TheoryPatternStateFormV1::Apply { operator, .. } = &mut root.form else {
            unreachable!("selected an application state")
        };
        *operator = TheoryImageOperatorV1::Judgment { judgment: TheoryJudgmentId(u32::MAX) };
        assert!(matches!(
            wrong_dispatch.validate(&language, limits),
            Err(TheoryImageError::AutomatonShape { .. })
        ));
    }

    #[test]
    fn binder_bearing_patterns_stay_outside_the_positional_accelerator() {
        let terms = vec![
            TheoryImageTermNodeV1 {
                sort: TheorySortId(0),
                form: TheoryImageTermFormV1::Slot(TheoryVariableId(0)),
            },
            TheoryImageTermNodeV1 {
                sort: TheorySortId(0),
                form: TheoryImageTermFormV1::Apply {
                    operator: TheoryImageOperatorV1::Abstraction { sort: TheorySortId(0) },
                    arguments: vec![TheoryTermId(0)],
                    slots: vec![TheoryVariableId(1)],
                    remainder: None,
                    pathmap_mode: None,
                },
            },
        ];
        assert!(!term_roots_are_positional(&terms, &[TheoryTermId(1)], 0)
            .expect("well-formed artificial image"));
    }

    #[test]
    fn rewrite_transition_premises_compile_as_ordered_continuations() {
        let language = nested_transition_fixture();
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("compile transition rule");
        assert_eq!(image.actions[0].transitions, vec![TheoryRuleProgramId(3)]);
        let rule = &image.rules[3];
        assert_eq!(rule.premise_roots, vec![0]);
        assert_eq!(
            rule.premises[0].form,
            TheoryImagePremiseFormV1::Transition {
                source: TheoryVariableId(0),
                target: TheoryVariableId(1),
            }
        );
        assert_eq!(rule.disposition, TheoryRuleDispositionV1::Executable);

        let matcher = SemanticTransitionMatcher::restore(&image).expect("restore premise matcher");
        let mut graph = EGraph::new();
        let zero = graph.add(ENode::new(
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(TheoryConstructorId(0))),
            Vec::new(),
        ));
        let wrapped = graph.add(ENode::new(
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(TheoryConstructorId(1))),
            vec![zero],
        ));
        let double_wrapped = graph.add(ENode::new(
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(TheoryConstructorId(1))),
            vec![wrapped],
        ));
        let input = match SemanticTransitionInput::admit(
            graph,
            double_wrapped,
            SemanticInputLimits { work: 1_000, nodes: 16, bytes: 64 * 1024 },
            || false,
        ) {
            SemanticInputDecision::Proven(input) => input,
            _ => panic!("admit nested transition input"),
        };
        let rights = LanguageRights::from_rights([LanguageRight::Reduce]);
        let decision = matcher.execute_action(
            SemanticActionExecutionRequest {
                image: &image,
                action: TheoryActionId(0),
                granted_rights: &rights,
                input,
                limits: SemanticTransitionLimits {
                    work: 100_000,
                    normalization_steps: 1_000,
                    outputs: 8,
                    frontier: 1_000,
                    proofs: 16,
                    proof_nodes: 1_000,
                    term_nodes: 1_000,
                    term_bytes: 64 * 1024,
                    output_nodes: 64,
                    output_bytes: 64 * 1024,
                },
            },
            || false,
        );
        let SemanticTransitionDecision::Proven(proven) = decision else {
            panic!("nested transition premise must execute");
        };
        assert_eq!(proven.transitions.len(), 1);
        assert!(proven.egraph().equiv(proven.transitions[0].output, wrapped));
        assert_eq!(
            proven.transitions[0].receipt.premises,
            vec![crate::SemanticPremiseReceipt::Transition {
                rule: TheoryRuleProgramId(3),
                premise: 0,
                child_rule: TheoryRuleProgramId(2),
            }]
        );
    }

    #[test]
    fn nested_transition_relation_excludes_equations() {
        let mut language = nested_transition_fixture();
        language.theory.rewrites[0] = fixture()
            .theory
            .rewrites
            .into_iter()
            .next()
            .expect("base fixture rewrite");
        language.validate().expect("equation-exclusion fixture");
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("compile equation-exclusion image");
        let matcher =
            SemanticTransitionMatcher::restore(&image).expect("restore equation-exclusion matcher");

        let mut graph = EGraph::new();
        let zero = graph.add(ENode::leaf(theory_operator_to_machine(
            &TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
        )));
        let wrapped = graph.add(ENode::new(
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(TheoryConstructorId(1))),
            vec![zero],
        ));
        let equation_only_source = graph.add(ENode::new(
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(TheoryConstructorId(2))),
            vec![wrapped, zero],
        ));
        let root = graph.add(ENode::new(
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(TheoryConstructorId(1))),
            vec![equation_only_source],
        ));
        let input = match SemanticTransitionInput::admit(
            graph,
            root,
            SemanticInputLimits { work: 1_000, nodes: 16, bytes: 64 * 1024 },
            || false,
        ) {
            SemanticInputDecision::Proven(input) => input,
            _ => panic!("admit equation-exclusion input"),
        };
        let decision = matcher.execute_action(
            SemanticActionExecutionRequest {
                image: &image,
                action: TheoryActionId(0),
                granted_rights: &LanguageRights::from_rights([LanguageRight::Reduce]),
                input,
                limits: SemanticTransitionLimits {
                    work: 100_000,
                    normalization_steps: 1_000,
                    outputs: 8,
                    frontier: 1_000,
                    proofs: 16,
                    proof_nodes: 1_000,
                    term_nodes: 1_000,
                    term_bytes: 64 * 1024,
                    output_nodes: 64,
                    output_bytes: 64 * 1024,
                },
            },
            || false,
        );
        assert!(matches!(
            decision,
            SemanticTransitionDecision::Refuted {
                reason: SemanticMatchRefutation::PremiseRefuted,
                ..
            }
        ));
    }

    #[test]
    fn nested_transition_requires_its_own_reduce_authority() {
        let mut language = nested_transition_fixture();
        language.theory.actions[0].required_rights = LanguageRights::none();
        language.validate().expect("nested-authority fixture");
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("compile nested-authority image");
        let matcher =
            SemanticTransitionMatcher::restore(&image).expect("restore nested-authority matcher");

        let mut graph = EGraph::new();
        let zero = graph.add(ENode::leaf(theory_operator_to_machine(
            &TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
        )));
        let wrapped = graph.add(ENode::new(
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(TheoryConstructorId(1))),
            vec![zero],
        ));
        let double_wrapped = graph.add(ENode::new(
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(TheoryConstructorId(1))),
            vec![wrapped],
        ));
        let input = match SemanticTransitionInput::admit(
            graph,
            double_wrapped,
            SemanticInputLimits { work: 1_000, nodes: 16, bytes: 64 * 1024 },
            || false,
        ) {
            SemanticInputDecision::Proven(input) => input,
            _ => panic!("admit nested-authority input"),
        };
        let decision = matcher.execute_action(
            SemanticActionExecutionRequest {
                image: &image,
                action: TheoryActionId(0),
                granted_rights: &LanguageRights::none(),
                input,
                limits: SemanticTransitionLimits {
                    work: 100_000,
                    normalization_steps: 1_000,
                    outputs: 8,
                    frontier: 1_000,
                    proofs: 16,
                    proof_nodes: 1_000,
                    term_nodes: 1_000,
                    term_bytes: 64 * 1024,
                    output_nodes: 64,
                    output_bytes: 64 * 1024,
                },
            },
            || false,
        );
        assert!(matches!(
            decision,
            SemanticTransitionDecision::Refuted {
                reason: SemanticMatchRefutation::RequestRejected,
                ..
            }
        ));
    }

    #[test]
    fn action_freshness_premise_accepts_only_free_occurrence_absence() {
        let mut language = fixture();
        language.theory.rewrites[0] = TheoryRewriteV1 {
            name: "select-fresh-target".into(),
            arena: TheoryRuleArenaV1 {
                variables: vec![variable(0, "needle"), variable(1, "target")],
                terms: vec![
                    term_variable(0),
                    term_variable(1),
                    term_constructor("Add", vec![TheoryTermId(0), TheoryTermId(1)]),
                ],
                premises: vec![TheoryPremiseNodeV1 {
                    form: TheoryPremiseFormV1::Freshness {
                        variable: TheoryVariableId(0),
                        target: TheoryVariableId(1),
                        remainder: false,
                    },
                }],
                premise_roots: vec![TheoryPremiseId(0)],
            },
            left: TheoryTermId(2),
            right: TheoryTermId(1),
        };
        language.theory.actions[0].transition =
            TheoryRuleReferenceV1::Rewrite("select-fresh-target".into());
        language.validate().expect("freshness-premise fixture");
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("compile freshness-premise image");
        let matcher =
            SemanticTransitionMatcher::restore(&image).expect("restore freshness-premise matcher");
        let rights = LanguageRights::from_rights([LanguageRight::Reduce]);
        let limits = SemanticTransitionLimits {
            work: 100_000,
            normalization_steps: 1_000,
            outputs: 8,
            frontier: 1_000,
            proofs: 16,
            proof_nodes: 1_000,
            term_nodes: 1_000,
            term_bytes: 64 * 1024,
            output_nodes: 64,
            output_bytes: 64 * 1024,
        };

        let mut graph = EGraph::new();
        let zero = graph.add(ENode::leaf(theory_operator_to_machine(
            &TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
        )));
        let wrapped = graph.add(ENode::new(
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(TheoryConstructorId(1))),
            vec![zero],
        ));
        let root = graph.add(ENode::new(
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(TheoryConstructorId(2))),
            vec![wrapped, zero],
        ));
        let input = match SemanticTransitionInput::admit(
            graph,
            root,
            SemanticInputLimits { work: 1_000, nodes: 16, bytes: 64 * 1024 },
            || false,
        ) {
            SemanticInputDecision::Proven(input) => input,
            _ => panic!("admit fresh input"),
        };
        let decision = matcher.execute_action(
            SemanticActionExecutionRequest {
                image: &image,
                action: TheoryActionId(0),
                granted_rights: &rights,
                input,
                limits,
            },
            || false,
        );
        let SemanticTransitionDecision::Proven(proven) = decision else {
            panic!("absence of a free occurrence must satisfy freshness");
        };
        assert!(proven.egraph().equiv(proven.transitions[0].output, zero));
        assert_eq!(
            proven.transitions[0].receipt.premises,
            vec![crate::SemanticPremiseReceipt::Freshness {
                rule: TheoryRuleProgramId(2),
                premise: 0,
            }]
        );

        let mut graph = EGraph::new();
        let zero = graph.add(ENode::leaf(theory_operator_to_machine(
            &TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
        )));
        let wrapped = graph.add(ENode::new(
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(TheoryConstructorId(1))),
            vec![zero],
        ));
        let root = graph.add(ENode::new(
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(TheoryConstructorId(2))),
            vec![zero, wrapped],
        ));
        let input = match SemanticTransitionInput::admit(
            graph,
            root,
            SemanticInputLimits { work: 1_000, nodes: 16, bytes: 64 * 1024 },
            || false,
        ) {
            SemanticInputDecision::Proven(input) => input,
            _ => panic!("admit non-fresh input"),
        };
        assert!(matches!(
            matcher.execute_action(
                SemanticActionExecutionRequest {
                    image: &image,
                    action: TheoryActionId(0),
                    granted_rights: &rights,
                    input,
                    limits,
                },
                || false,
            ),
            SemanticTransitionDecision::Refuted {
                reason: SemanticMatchRefutation::PremiseRefuted,
                ..
            }
        ));
    }

    #[test]
    fn action_forall_premise_is_vacuous_iterative_and_scope_exact() {
        let mut language = judgment_fixture();
        language.theory.sorts.push(TheorySortV1 {
            name: "ListExpr".into(),
            kind: TheorySortKindV1::Collection {
                kind: CollectionKind::List,
                key: None,
                element: "Expr".into(),
            },
        });
        language.theory.rewrites[0] = TheoryRewriteV1 {
            name: "all-zero".into(),
            arena: TheoryRuleArenaV1 {
                variables: vec![
                    variable(0, "head"),
                    TheoryVariableV1 {
                        id: TheoryVariableId(1),
                        name: "tail".into(),
                        sort: "ListExpr".into(),
                        role: TheoryVariableRoleV1::Remainder,
context_index: None,
binding_role: mettail_grammar_core::rewrite_family::binding_roles::BindingRole::OrdinaryValue,
dependency_scope: Vec::new(),
local_binder: false,
},
                    TheoryVariableV1 {
                        id: TheoryVariableId(2),
                        name: "value".into(),
                        sort: "Expr".into(),
                        role: TheoryVariableRoleV1::Quantified,
context_index: None,
binding_role: mettail_grammar_core::rewrite_family::binding_roles::BindingRole::OrdinaryValue,
dependency_scope: Vec::new(),
local_binder: false,
},
                ],
                terms: vec![
                    term_variable(0),
                    TheoryTermNodeV1 {
                        sort: "ListExpr".into(),
                        form: TheoryTermFormV1::Collection {
                            elements: vec![TheoryTermId(0)],
                            remainder: Some(TheoryVariableId(1)),
                            pathmap_mode: None,
                        },
                    },
                    term_variable(2),
                    TheoryTermNodeV1 {
                        sort: "ListExpr".into(),
                        form: TheoryTermFormV1::Collection {
                            elements: vec![TheoryTermId(0)],
                            remainder: None,
                            pathmap_mode: None,
                        },
                    },
                ],
                premises: vec![
                    TheoryPremiseNodeV1 {
                        form: TheoryPremiseFormV1::Judgment(JudgmentAtomV1 {
                            judgment: "IsZero".into(),
                            terms: vec![TheoryTermId(2)],
                        }),
                    },
                    TheoryPremiseNodeV1 {
                        form: TheoryPremiseFormV1::ForAll {
                            collection: TheoryVariableId(1),
                            parameter: TheoryVariableId(2),
                            body: TheoryPremiseId(0),
                        },
                    },
                ],
                premise_roots: vec![TheoryPremiseId(1)],
            },
            left: TheoryTermId(1),
            right: TheoryTermId(3),
        };
        let action = &mut language.theory.actions[0];
        action.domain = vec!["ListExpr".into()];
        action.codomain = "ListExpr".into();
        action.grade = "ListExpr".into();
        action.transition = TheoryRuleReferenceV1::Rewrite("all-zero".into());
        language.validate().expect("forall-premise fixture");
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("compile forall-premise image");
        let matcher =
            SemanticTransitionMatcher::restore(&image).expect("restore forall-premise matcher");
        let rights = LanguageRights::from_rights([
            LanguageRight::Reduce,
            LanguageRight::Check,
            LanguageRight::SearchProof,
        ]);
        let limits = SemanticTransitionLimits {
            work: 100_000,
            normalization_steps: 1_000,
            outputs: 8,
            frontier: 1_000,
            proofs: 16,
            proof_nodes: 1_000,
            term_nodes: 1_000,
            term_bytes: 64 * 1024,
            output_nodes: 64,
            output_bytes: 64 * 1024,
        };
        let collection_operator = theory_operator_to_machine(&TheoryImageOperatorV1::Collection {
            sort: TheorySortId(1),
            element: TheorySortId(0),
            kind: CollectionKind::List,
        });

        for (tail_elements, expected_receipts) in [
            (
                0usize,
                vec![crate::SemanticPremiseReceipt::ForAll {
                    rule: TheoryRuleProgramId(2),
                    premise: 1,
                    elements: 0,
                }],
            ),
            (
                2,
                vec![
                    crate::SemanticPremiseReceipt::Judgment {
                        rule: TheoryRuleProgramId(2),
                        premise: 0,
                        judgment: TheoryJudgmentId(0),
                        proofs: 1,
                        proof_steps: 1,
                    },
                    crate::SemanticPremiseReceipt::Judgment {
                        rule: TheoryRuleProgramId(2),
                        premise: 0,
                        judgment: TheoryJudgmentId(0),
                        proofs: 1,
                        proof_steps: 1,
                    },
                    crate::SemanticPremiseReceipt::ForAll {
                        rule: TheoryRuleProgramId(2),
                        premise: 1,
                        elements: 2,
                    },
                ],
            ),
        ] {
            let mut graph = EGraph::new();
            let zero = graph.add(ENode::leaf(theory_operator_to_machine(
                &TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
            )));
            let root =
                graph.add(ENode::new(collection_operator.clone(), vec![zero; tail_elements + 1]));
            let input = match SemanticTransitionInput::admit(
                graph,
                root,
                SemanticInputLimits { work: 1_000, nodes: 16, bytes: 64 * 1024 },
                || false,
            ) {
                SemanticInputDecision::Proven(input) => input,
                _ => panic!("admit forall input"),
            };
            let decision = matcher.execute_action(
                SemanticActionExecutionRequest {
                    image: &image,
                    action: TheoryActionId(0),
                    granted_rights: &rights,
                    input,
                    limits,
                },
                || false,
            );
            let SemanticTransitionDecision::Proven(proven) = decision else {
                panic!("forall over only proved elements must succeed");
            };
            assert!(proven
                .egraph()
                .nodes(proven.transitions[0].output)
                .iter()
                .any(|node| node.op == collection_operator && node.children == [zero]));
            assert_eq!(proven.transitions[0].receipt.premises, expected_receipts);
            assert!(proven.transitions[0]
                .substitution
                .get(TheoryVariableId(0))
                .is_some());
            assert!(proven.transitions[0]
                .substitution
                .get(TheoryVariableId(1))
                .is_some());
            assert_eq!(
                proven.transitions[0].substitution.get(TheoryVariableId(2)),
                None,
                "the quantified binding must not escape its body"
            );
        }

        let mut graph = EGraph::new();
        let zero = graph.add(ENode::leaf(theory_operator_to_machine(
            &TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
        )));
        let wrapped = graph.add(ENode::new(
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(TheoryConstructorId(1))),
            vec![zero],
        ));
        let root = graph.add(ENode::new(collection_operator, vec![zero, zero, wrapped]));
        let input = match SemanticTransitionInput::admit(
            graph,
            root,
            SemanticInputLimits { work: 1_000, nodes: 16, bytes: 64 * 1024 },
            || false,
        ) {
            SemanticInputDecision::Proven(input) => input,
            _ => panic!("admit refuted forall input"),
        };
        assert!(matches!(
            matcher.execute_action(
                SemanticActionExecutionRequest {
                    image: &image,
                    action: TheoryActionId(0),
                    granted_rights: &rights,
                    input,
                    limits,
                },
                || false,
            ),
            SemanticTransitionDecision::Refuted {
                reason: SemanticMatchRefutation::PremiseRefuted,
                ..
            }
        ));
    }

    #[test]
    fn action_guards_are_commitment_bound_three_valued_and_work_checked() {
        let guard = CanonicalValue::String("fixture/guard/allow".into());
        let guard_commitment =
            theory_guard_commitment_v1(&guard).expect("canonical guard commitment");
        let evidence_commitment = [0x5au8; 32];
        let mut language = fixture();
        language.theory.rewrites[0].arena.premises =
            vec![TheoryPremiseNodeV1 { form: TheoryPremiseFormV1::Guard(guard) }];
        language.theory.rewrites[0].arena.premise_roots = vec![TheoryPremiseId(0)];
        language.validate().expect("guard-premise fixture");
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("compile guard-premise image");
        let matcher =
            SemanticTransitionMatcher::restore(&image).expect("restore guard-premise matcher");
        let rights = LanguageRights::from_rights([LanguageRight::Reduce]);
        let limits = SemanticTransitionLimits {
            work: 100_000,
            normalization_steps: 1_000,
            outputs: 8,
            frontier: 1_000,
            proofs: 16,
            proof_nodes: 1_000,
            term_nodes: 1_000,
            term_bytes: 64 * 1024,
            output_nodes: 64,
            output_bytes: 64 * 1024,
        };
        let make_input = || {
            let mut graph = EGraph::new();
            let zero = graph.add(ENode::leaf(theory_operator_to_machine(
                &TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
            )));
            let wrapped = graph.add(ENode::new(
                theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(
                    TheoryConstructorId(1),
                )),
                vec![zero],
            ));
            let root = graph.add(ENode::new(
                theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(
                    TheoryConstructorId(2),
                )),
                vec![zero, wrapped],
            ));
            let input = match SemanticTransitionInput::admit(
                graph,
                root,
                SemanticInputLimits { work: 1_000, nodes: 16, bytes: 64 * 1024 },
                || false,
            ) {
                SemanticInputDecision::Proven(input) => input,
                _ => panic!("admit guard input"),
            };
            (input, wrapped)
        };

        let (input, expected_output) = make_input();
        let mut proven_guard = FixedGuardEvaluator {
            expected_guard: guard_commitment,
            decision: SemanticGuardDecision::Proven { evidence_commitment, work: 3 },
            calls: 0,
        };
        let decision = matcher.execute_action_with_guards(
            SemanticActionExecutionRequest {
                image: &image,
                action: TheoryActionId(0),
                granted_rights: &rights,
                input,
                limits,
            },
            &mut proven_guard,
            || false,
        );
        let SemanticTransitionDecision::Proven(proven) = decision else {
            panic!("proved guard must enable the transition");
        };
        assert_eq!(proven_guard.calls, 1);
        assert!(proven
            .egraph()
            .equiv(proven.transitions[0].output, expected_output));
        assert_eq!(
            proven.transitions[0].receipt.premises,
            vec![crate::SemanticPremiseReceipt::Guard {
                rule: TheoryRuleProgramId(2),
                premise: 0,
                guard_commitment,
                evidence_commitment,
            }]
        );

        let (input, _) = make_input();
        let mut refuted_guard = FixedGuardEvaluator {
            expected_guard: guard_commitment,
            decision: SemanticGuardDecision::Refuted { work: 2 },
            calls: 0,
        };
        assert!(matches!(
            matcher.execute_action_with_guards(
                SemanticActionExecutionRequest {
                    image: &image,
                    action: TheoryActionId(0),
                    granted_rights: &rights,
                    input,
                    limits,
                },
                &mut refuted_guard,
                || false,
            ),
            SemanticTransitionDecision::Refuted {
                reason: SemanticMatchRefutation::PremiseRefuted,
                ..
            }
        ));
        assert_eq!(refuted_guard.calls, 1);

        let (input, _) = make_input();
        let mut undetermined_guard = FixedGuardEvaluator {
            expected_guard: guard_commitment,
            decision: SemanticGuardDecision::Undetermined {
                reason: SemanticMatchUndetermined::PremiseEvaluationUnavailable,
                work: 2,
            },
            calls: 0,
        };
        assert!(matches!(
            matcher.execute_action_with_guards(
                SemanticActionExecutionRequest {
                    image: &image,
                    action: TheoryActionId(0),
                    granted_rights: &rights,
                    input,
                    limits,
                },
                &mut undetermined_guard,
                || false,
            ),
            SemanticTransitionDecision::Undetermined {
                reason: SemanticMatchUndetermined::PremiseEvaluationUnavailable,
                ..
            }
        ));
        assert_eq!(undetermined_guard.calls, 1);

        let (input, _) = make_input();
        let mut dishonest_guard = FixedGuardEvaluator {
            expected_guard: guard_commitment,
            decision: SemanticGuardDecision::Proven { evidence_commitment, work: u64::MAX },
            calls: 0,
        };
        assert!(matches!(
            matcher.execute_action_with_guards(
                SemanticActionExecutionRequest {
                    image: &image,
                    action: TheoryActionId(0),
                    granted_rights: &rights,
                    input,
                    limits,
                },
                &mut dishonest_guard,
                || false,
            ),
            SemanticTransitionDecision::Undetermined {
                reason: SemanticMatchUndetermined::InvalidImageEvidence,
                ..
            }
        ));

        let (input, _) = make_input();
        assert!(matches!(
            matcher.execute_action(
                SemanticActionExecutionRequest {
                    image: &image,
                    action: TheoryActionId(0),
                    granted_rights: &rights,
                    input,
                    limits,
                },
                || false,
            ),
            SemanticTransitionDecision::Undetermined {
                reason: SemanticMatchUndetermined::PremiseEvaluationUnavailable,
                ..
            }
        ));
    }

    #[test]
    fn generalized_collection_rules_remain_complete_outside_positional_automaton() {
        let mut language = fixture();
        language.theory.sorts.push(TheorySortV1 {
            name: "SetExpr".into(),
            kind: TheorySortKindV1::Collection {
                kind: CollectionKind::Set,
                key: None,
                element: "Expr".into(),
            },
        });
        language.theory.rewrites.push(TheoryRewriteV1 {
            name: "drop-second".into(),
            arena: TheoryRuleArenaV1 {
                variables: vec![variable(0, "x"), variable(1, "y")],
                terms: vec![
                    term_variable(0),
                    term_variable(1),
                    TheoryTermNodeV1 {
                        sort: "SetExpr".into(),
                        form: TheoryTermFormV1::Collection {
                            elements: vec![TheoryTermId(0), TheoryTermId(1)],
                            remainder: None,
                            pathmap_mode: None,
                        },
                    },
                    TheoryTermNodeV1 {
                        sort: "SetExpr".into(),
                        form: TheoryTermFormV1::Collection {
                            elements: vec![TheoryTermId(0)],
                            remainder: None,
                            pathmap_mode: None,
                        },
                    },
                ],
                premises: Vec::new(),
                premise_roots: Vec::new(),
            },
            left: TheoryTermId(2),
            right: TheoryTermId(3),
        });
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("compile generalized rule");
        assert_eq!(image.rules.len(), 4);
        assert_eq!(image.rules[3].disposition, TheoryRuleDispositionV1::Executable);
        assert!(image
            .patterns
            .entries
            .iter()
            .all(|entry| entry.rule != TheoryRuleProgramId(3)));
        image
            .validate(&language, TheoryImageAdmissionLimits::default())
            .expect("complete non-positional program validates");
    }

    #[test]
    fn generalized_collection_rule_executes_with_exact_remainder_binding() {
        let mut language = fixture();
        language.theory.sorts.push(TheorySortV1 {
            name: "SetExpr".into(),
            kind: TheorySortKindV1::Collection {
                kind: CollectionKind::Set,
                key: None,
                element: "Expr".into(),
            },
        });
        language.theory.rewrites.push(TheoryRewriteV1 {
            name: "choose-one".into(),
            arena: TheoryRuleArenaV1 {
                variables: vec![
                    variable(0, "x"),
                    TheoryVariableV1 {
                        id: TheoryVariableId(1),
                        name: "rest".into(),
                        sort: "SetExpr".into(),
                        role: TheoryVariableRoleV1::Remainder,
context_index: None,
binding_role: mettail_grammar_core::rewrite_family::binding_roles::BindingRole::OrdinaryValue,
dependency_scope: Vec::new(),
local_binder: false,
},
                ],
                terms: vec![
                    term_variable(0),
                    TheoryTermNodeV1 {
                        sort: "SetExpr".into(),
                        form: TheoryTermFormV1::Collection {
                            elements: vec![TheoryTermId(0)],
                            remainder: Some(TheoryVariableId(1)),
                            pathmap_mode: None,
                        },
                    },
                    TheoryTermNodeV1 {
                        sort: "SetExpr".into(),
                        form: TheoryTermFormV1::Collection {
                            elements: vec![TheoryTermId(0)],
                            remainder: None,
                            pathmap_mode: None,
                        },
                    },
                ],
                premises: Vec::new(),
                premise_roots: Vec::new(),
            },
            left: TheoryTermId(1),
            right: TheoryTermId(2),
        });
        let action = &mut language.theory.actions[0];
        action.domain = vec!["SetExpr".into()];
        action.codomain = "SetExpr".into();
        action.grade = "SetExpr".into();
        action.transition = TheoryRuleReferenceV1::Rewrite("choose-one".into());
        language
            .validate()
            .expect("generalized language is admitted");

        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("compile generalized executable image");
        assert_eq!(image.actions[0].transitions, vec![TheoryRuleProgramId(3)]);
        assert!(image
            .patterns
            .entries
            .iter()
            .all(|entry| entry.rule != TheoryRuleProgramId(3)));
        let matcher =
            SemanticTransitionMatcher::restore(&image).expect("restore generalized matcher");

        let mut graph = EGraph::new();
        let zero = graph.add(ENode::leaf(theory_operator_to_machine(
            &TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
        )));
        let wrapped = graph.add(ENode::new(
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(TheoryConstructorId(1))),
            vec![zero],
        ));
        let collection_operator = theory_operator_to_machine(&TheoryImageOperatorV1::Collection {
            sort: TheorySortId(1),
            element: TheorySortId(0),
            kind: CollectionKind::Set,
        });
        let mut children = vec![zero, wrapped];
        children.sort_by_cached_key(|&child| graph.canonical_class_key(child));
        let root = graph.add(ENode::new(collection_operator.clone(), children));
        let granted = LanguageRights::from_rights([LanguageRight::Reduce]);
        let limits = SemanticTransitionLimits {
            work: 100_000,
            normalization_steps: 1_000,
            outputs: 8,
            frontier: 100_000,
            proofs: 64,
            proof_nodes: 1_000,
            term_nodes: 1_000,
            term_bytes: 64 * 1024,
            output_nodes: 64,
            output_bytes: 64 * 1024,
        };
        let decision = matcher
            .match_action_accounted(
                TheoryActionId(0),
                SemanticActionMatchRequest {
                    image: &image,
                    granted_rights: &granted,
                    egraph: &mut graph,
                    root,
                    limits,
                },
                || false,
            )
            .0;
        let SemanticMatchDecision::Proven(proven) = decision else {
            panic!("generalized action must match: {decision:?}");
        };
        assert_eq!(proven.matches.len(), 2);
        for matched in &proven.matches {
            let selected = matched.substitution[&TheoryVariableId(0)];
            let rest = matched.substitution[&TheoryVariableId(1)];
            assert_ne!(graph.find(selected), graph.find(rest));
            assert!(graph
                .nodes(rest)
                .iter()
                .any(|node| { node.op == collection_operator && node.children.len() == 1 }));
        }

        let input = match SemanticTransitionInput::admit(
            graph,
            root,
            SemanticInputLimits {
                work: 10_000,
                nodes: 64,
                bytes: 64 * 1024,
            },
            || false,
        ) {
            SemanticInputDecision::Proven(input) => input,
            _ => panic!("generalized input must be admitted"),
        };
        let decision = matcher.execute_action(
            SemanticActionExecutionRequest {
                image: &image,
                action: TheoryActionId(0),
                granted_rights: &granted,
                input,
                limits,
            },
            || false,
        );
        let SemanticTransitionDecision::Proven(proven) = decision else {
            panic!("generalized action must execute");
        };
        assert_eq!(proven.transitions.len(), 2);
        assert!(proven.transitions.iter().all(|transition| {
            proven
                .egraph()
                .nodes(transition.output)
                .iter()
                .any(|node| node.op == collection_operator && node.children.len() == 1)
        }));
    }

    #[test]
    fn successful_publication_omits_refuted_branch_and_unreachable_nodes() {
        let mut language = fixture();
        language.theory.sorts.push(TheorySortV1 {
            name: "SetExpr".into(),
            kind: TheorySortKindV1::Collection {
                kind: CollectionKind::Set,
                key: None,
                element: "Expr".into(),
            },
        });
        language.theory.rewrites.push(TheoryRewriteV1 {
            name: "choose-fresh".into(),
            arena: TheoryRuleArenaV1 {
                variables: vec![
                    variable(0, "selected"),
                    TheoryVariableV1 {
                        id: TheoryVariableId(1),
                        name: "rest".into(),
                        sort: "SetExpr".into(),
                        role: TheoryVariableRoleV1::Remainder,
context_index: None,
binding_role: mettail_grammar_core::rewrite_family::binding_roles::BindingRole::OrdinaryValue,
dependency_scope: Vec::new(),
local_binder: false,
},
                ],
                terms: vec![
                    term_variable(0),
                    TheoryTermNodeV1 {
                        sort: "SetExpr".into(),
                        form: TheoryTermFormV1::Collection {
                            elements: vec![TheoryTermId(0)],
                            remainder: Some(TheoryVariableId(1)),
                            pathmap_mode: None,
                        },
                    },
                    TheoryTermNodeV1 {
                        sort: "SetExpr".into(),
                        form: TheoryTermFormV1::Collection {
                            elements: vec![TheoryTermId(0)],
                            remainder: None,
                            pathmap_mode: None,
                        },
                    },
                ],
                premises: vec![TheoryPremiseNodeV1 {
                    form: TheoryPremiseFormV1::Freshness {
                        variable: TheoryVariableId(0),
                        target: TheoryVariableId(1),
                        remainder: true,
                    },
                }],
                premise_roots: vec![TheoryPremiseId(0)],
            },
            left: TheoryTermId(1),
            right: TheoryTermId(2),
        });
        let action = &mut language.theory.actions[0];
        action.domain = vec!["SetExpr".into()];
        action.codomain = "SetExpr".into();
        action.grade = "SetExpr".into();
        action.transition = TheoryRuleReferenceV1::Rewrite("choose-fresh".into());
        language.validate().expect("reachable-publication fixture");
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("compile reachable-publication image");
        let matcher = SemanticTransitionMatcher::restore(&image)
            .expect("restore reachable-publication matcher");
        let rights = LanguageRights::from_rights([LanguageRight::Reduce]);
        let collection_operator = theory_operator_to_machine(&TheoryImageOperatorV1::Collection {
            sort: TheorySortId(1),
            element: TheorySortId(0),
            kind: CollectionKind::Set,
        });
        let make_input = || {
            let mut graph = EGraph::new();
            let zero = graph.add(ENode::leaf(theory_operator_to_machine(
                &TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
            )));
            let wrapped = graph.add(ENode::new(
                theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(
                    TheoryConstructorId(1),
                )),
                vec![zero],
            ));
            let sum = graph.add(ENode::new(
                theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(
                    TheoryConstructorId(2),
                )),
                vec![zero, wrapped],
            ));
            let _unreachable = graph.add(ENode::new(
                theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(
                    TheoryConstructorId(1),
                )),
                vec![sum],
            ));
            for id in 100..228 {
                graph.add(ENode::leaf(theory_operator_to_machine(
                    &TheoryImageOperatorV1::Constructor(TheoryConstructorId(id)),
                )));
            }
            let mut elements = vec![zero, wrapped, sum];
            elements.sort_by_cached_key(|&element| graph.canonical_class_key(element));
            let root = graph.add(ENode::new(collection_operator.clone(), elements));
            let input = match SemanticTransitionInput::admit(
                graph,
                root,
                SemanticInputLimits { work: 10_000, nodes: 4, bytes: 64 * 1024 },
                || false,
            ) {
                SemanticInputDecision::Proven(input) => input,
                _ => panic!("admit reachable-publication input"),
            };
            assert_eq!(
                input.egraph().node_count(),
                4,
                "input admission must discard the unrelated private class"
            );
            input
        };
        let limits = SemanticTransitionLimits {
            work: 100_000,
            normalization_steps: 1_000,
            outputs: 8,
            frontier: 1_000,
            proofs: 16,
            proof_nodes: 1_000,
            term_nodes: 1_000,
            term_bytes: 64 * 1024,
            output_nodes: 5,
            output_bytes: 64 * 1024,
        };
        let decision = matcher.execute_action(
            SemanticActionExecutionRequest {
                image: &image,
                action: TheoryActionId(0),
                granted_rights: &rights,
                input: make_input(),
                limits,
            },
            || false,
        );
        let proven = match decision {
            SemanticTransitionDecision::Proven(proven) => proven,
            SemanticTransitionDecision::ProvenRelation(_)
            | SemanticTransitionDecision::ProvenSteps(_) => {
                panic!("named action unexpectedly returned a direct relation result")
            },
            SemanticTransitionDecision::Refuted { reason, .. } => {
                panic!("the unique fresh selection was refuted: {reason:?}")
            },
            SemanticTransitionDecision::Undetermined { reason, work, .. } => {
                panic!("the unique fresh selection was undetermined after {work} work: {reason:?}")
            },
        };
        assert_eq!(proven.transitions.len(), 1);
        assert_eq!(proven.egraph().node_count(), 5);
        let transition = &proven.transitions[0];
        let selected = transition
            .substitution
            .get(TheoryVariableId(0))
            .expect("selected binding");
        assert!(proven.egraph().nodes(selected).iter().any(|node| {
            node.op
                == theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(
                    TheoryConstructorId(2),
                ))
        }));
        let mut published_collection_arities = proven
            .egraph()
            .classes()
            .flat_map(|class| proven.egraph().nodes(class))
            .filter(|node| node.op == collection_operator)
            .map(|node| node.children.len())
            .collect::<Vec<_>>();
        published_collection_arities.sort_unstable();
        assert_eq!(published_collection_arities, vec![1, 2]);

        assert!(matches!(
            matcher.execute_action(
                SemanticActionExecutionRequest {
                    image: &image,
                    action: TheoryActionId(0),
                    granted_rights: &rights,
                    input: make_input(),
                    limits: SemanticTransitionLimits { output_nodes: 4, ..limits },
                },
                || false,
            ),
            SemanticTransitionDecision::Undetermined {
                reason: SemanticMatchUndetermined::OutputLimitExceeded,
                ..
            }
        ));
    }

    #[test]
    fn normalization_requires_explicit_reduce_authority() {
        let mut language =
            normalization_fixture(SemanticNormalizationBranchingV1::Deterministic, &["Zero"]);
        language.theory.actions[0].required_rights = LanguageRights::none();
        let errors = language
            .validate()
            .expect_err("normalization must not acquire implicit rewrite authority");
        assert!(errors.iter().any(|error| matches!(
            error,
            LanguageCoreValidationError::Theory(
                TheoryValidationError::InvalidActionExecution { action, reason }
            ) if action == "reduce-add-zero"
                && *reason == "normalization actions must require the reduce right"
        )));
    }

    #[test]
    fn deterministic_normalization_publishes_only_explicit_terminal_states() {
        let language =
            normalization_fixture(SemanticNormalizationBranchingV1::Deterministic, &["Zero"]);
        language
            .validate()
            .expect("valid deterministic normalization theory");
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("compile deterministic normalization image");

        let decision = execute_normalization(
            &image,
            normalization_input(TheoryConstructorId(0), 2),
            normalization_limits(),
        );
        let SemanticTransitionDecision::Proven(proven) = decision else {
            panic!("the two-step action must normalize to Zero");
        };
        assert_eq!(proven.transitions.len(), 1);
        let transition = &proven.transitions[0];
        let [node] = proven.egraph().nodes(transition.output) else {
            panic!("published normal form must have one canonical representative");
        };
        assert_eq!(
            node.op,
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)))
        );
        assert_eq!(transition.receipt.normalization_hops.len(), 1);
        let hop = &transition.receipt.normalization_hops[0];
        assert_ne!(hop.before, hop.after);
        assert_eq!(hop.exhaustive_proofs.len(), 1);
        assert!(matches!(
            image.rules[hop.exhaustive_proofs[0].rule.0 as usize].origin,
            TheoryRuleOriginV1::Rewrite { .. }
        ));
        assert_eq!(hop.exhaustive_proofs[0].before, hop.before);
        assert_eq!(hop.exhaustive_proofs[0].after, hop.after);
        assert!(hop.charged_work > 0);

        let decision = execute_normalization(
            &image,
            normalization_input(TheoryConstructorId(0), 1),
            normalization_limits(),
        );
        let SemanticTransitionDecision::Proven(proven) = decision else {
            panic!("an entry step that reaches Zero is already normalized");
        };
        assert!(proven.transitions[0].receipt.normalization_hops.is_empty());
    }

    #[test]
    fn normalization_stuck_step_cycle_and_work_limits_fail_closed() {
        let language =
            normalization_fixture(SemanticNormalizationBranchingV1::Deterministic, &["Zero"]);
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("compile normalization failure image");

        assert!(matches!(
            execute_normalization(
                &image,
                normalization_input(TheoryConstructorId(1), 1),
                normalization_limits(),
            ),
            SemanticTransitionDecision::Refuted {
                reason: SemanticMatchRefutation::StuckNonterminal,
                ..
            }
        ));
        assert!(matches!(
            execute_normalization(
                &image,
                normalization_input(TheoryConstructorId(0), 2),
                SemanticTransitionLimits {
                    normalization_steps: 0,
                    ..normalization_limits()
                },
            ),
            SemanticTransitionDecision::Undetermined {
                reason: SemanticMatchUndetermined::NormalizationStepLimitExceeded,
                ..
            }
        ));
        assert!(matches!(
            execute_normalization(
                &image,
                normalization_input(TheoryConstructorId(0), 2),
                SemanticTransitionLimits { work: 0, ..normalization_limits() },
            ),
            SemanticTransitionDecision::Undetermined {
                reason: SemanticMatchUndetermined::WorkBudgetExhausted,
                ..
            }
        ));

        let mut cyclic = image;
        let entry_rule = cyclic.actions[0].transitions[0];
        let rule = cyclic
            .rules
            .get_mut(entry_rule.0 as usize)
            .expect("dense entry rule");
        rule.right = rule.left;
        assert!(matches!(
            execute_normalization(
                &cyclic,
                normalization_input(TheoryConstructorId(0), 1),
                normalization_limits(),
            ),
            SemanticTransitionDecision::Undetermined {
                reason: SemanticMatchUndetermined::NormalizationCycleDetected,
                ..
            }
        ));
    }

    #[test]
    fn deterministic_normalization_coalesces_equal_successors_with_all_proofs() {
        let mut language =
            normalization_fixture(SemanticNormalizationBranchingV1::Deterministic, &["Zero"]);
        let mut duplicate = language.theory.rewrites[0].clone();
        duplicate.name = "add-zero-alternative-proof".into();
        language.theory.rewrites.push(duplicate);
        language
            .validate()
            .expect("equal-successor normalization theory");
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("compile equal-successor normalization image");

        let decision = execute_normalization(
            &image,
            normalization_input(TheoryConstructorId(0), 2),
            normalization_limits(),
        );
        let SemanticTransitionDecision::Proven(proven) = decision else {
            panic!("equal exact successors must coalesce");
        };
        assert_eq!(proven.transitions.len(), 1);
        let proofs = &proven.transitions[0].receipt.normalization_hops[0].exhaustive_proofs;
        assert_eq!(proofs.len(), 2);
        assert_ne!(proofs[0].rule, proofs[1].rule);
        assert_eq!(proofs[0].after, proofs[1].after);
    }

    #[test]
    fn branching_policy_distinguishes_deterministic_claims_from_fair_normal_forms() {
        let mut deterministic = normalization_fixture(
            SemanticNormalizationBranchingV1::Deterministic,
            &["Zero", "Wrap"],
        );
        deterministic
            .theory
            .rewrites
            .push(divergent_add_zero_rule("wrap-add-zero"));
        deterministic.validate().expect("valid divergent relation");
        let image =
            compile_theory_semantic_image(&deterministic, TheoryImageAdmissionLimits::default())
                .expect("compile deterministic-claim image");
        assert!(matches!(
            execute_normalization(
                &image,
                normalization_input(TheoryConstructorId(0), 2),
                normalization_limits(),
            ),
            SemanticTransitionDecision::Refuted {
                reason: SemanticMatchRefutation::NormalizationDeterminismClaimViolated,
                ..
            }
        ));

        let mut fair = deterministic;
        fair.theory.actions[0].execution = SemanticActionExecutionV1::Normalize {
            relation_sort: "Expr".into(),
            terminal_constructors: vec!["Zero".into(), "Wrap".into()],
            branching: SemanticNormalizationBranchingV1::FairAllNormalForms,
        };
        fair.validate().expect("valid fair normalization theory");
        let image = compile_theory_semantic_image(&fair, TheoryImageAdmissionLimits::default())
            .expect("compile fair normalization image");
        let decision = execute_normalization(
            &image,
            normalization_input(TheoryConstructorId(0), 2),
            normalization_limits(),
        );
        let SemanticTransitionDecision::Proven(proven) = decision else {
            panic!("fair normalization must enumerate both terminal normal forms");
        };
        assert_eq!(proven.transitions.len(), 2);
        assert!(proven.transitions.iter().all(|transition| transition
            .receipt
            .normalization_hops
            .len()
            == 1));
        let terminal_ops = proven
            .transitions
            .iter()
            .map(|transition| {
                let [node] = proven.egraph().nodes(transition.output) else {
                    panic!("published terminal must be canonical");
                };
                node.op.clone()
            })
            .collect::<Vec<_>>();
        let zero =
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)));
        let wrap =
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(TheoryConstructorId(1)));
        assert!(terminal_ops.contains(&zero));
        assert!(terminal_ops.contains(&wrap));
    }

    #[test]
    fn normalization_cancellation_and_fair_bounds_fail_closed() {
        let mut fair = normalization_fixture(
            SemanticNormalizationBranchingV1::FairAllNormalForms,
            &["Zero", "Wrap"],
        );
        fair.theory
            .rewrites
            .push(divergent_add_zero_rule("wrap-add-zero"));
        fair.validate()
            .expect("valid bounded fair normalization theory");
        let image = compile_theory_semantic_image(&fair, TheoryImageAdmissionLimits::default())
            .expect("compile bounded fair normalization image");

        assert!(matches!(
            execute_normalization_with_cancellation(
                &image,
                normalization_input(TheoryConstructorId(0), 2),
                normalization_limits(),
                || true,
            ),
            SemanticTransitionDecision::Undetermined {
                reason: SemanticMatchUndetermined::Cancelled,
                ..
            }
        ));
        assert!(matches!(
            execute_normalization(
                &image,
                normalization_input(TheoryConstructorId(0), 2),
                SemanticTransitionLimits {
                    normalization_steps: 1,
                    ..normalization_limits()
                },
            ),
            SemanticTransitionDecision::Undetermined {
                reason: SemanticMatchUndetermined::NormalizationStepLimitExceeded,
                ..
            }
        ));
        assert!(matches!(
            execute_normalization(
                &image,
                normalization_input(TheoryConstructorId(0), 2),
                SemanticTransitionLimits { frontier: 1, ..normalization_limits() },
            ),
            SemanticTransitionDecision::Undetermined {
                reason: SemanticMatchUndetermined::FrontierLimitExceeded,
                ..
            }
        ));
        assert!(matches!(
            execute_normalization(
                &image,
                normalization_input(TheoryConstructorId(0), 2),
                SemanticTransitionLimits { outputs: 1, ..normalization_limits() },
            ),
            SemanticTransitionDecision::Undetermined {
                reason: SemanticMatchUndetermined::OutputLimitExceeded,
                ..
            }
        ));
    }

    #[test]
    fn independent_validator_rejects_tampered_automaton_structure() {
        let language = fixture();
        let limits = TheoryImageAdmissionLimits::default();
        let mut image = compile_theory_semantic_image(&language, limits).expect("compile image");
        let state = image
            .patterns
            .states
            .iter_mut()
            .find(|state| matches!(state.form, TheoryPatternStateFormV1::Apply { .. }))
            .expect("application state");
        if let TheoryPatternStateFormV1::Apply { operator, .. } = &mut state.form {
            *operator = TheoryImageOperatorV1::Constructor(TheoryConstructorId(u32::MAX));
        }
        assert!(matches!(
            image.validate(&language, limits),
            Err(TheoryImageError::AutomatonShape { .. })
        ));
    }

    #[test]
    fn deeply_nested_rule_compilation_is_stack_safe() {
        const DEPTH: u32 = 20_000;
        let mut language = fixture();
        let mut terms = Vec::with_capacity(DEPTH as usize + 1);
        terms.push(term_variable(0));
        for index in 0..DEPTH {
            terms.push(term_constructor("Wrap", vec![TheoryTermId(index)]));
        }
        language.theory.rewrites[0] = TheoryRewriteV1 {
            name: "unwrap-deep".into(),
            arena: TheoryRuleArenaV1 {
                variables: vec![variable(0, "x")],
                terms,
                premises: Vec::new(),
                premise_roots: Vec::new(),
            },
            left: TheoryTermId(DEPTH),
            right: TheoryTermId(0),
        };
        language.theory.actions[0].transition =
            TheoryRuleReferenceV1::Rewrite("unwrap-deep".into());
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("compile deep flat rule");
        assert_eq!(image.rules[2].terms.len(), DEPTH as usize + 1);
    }
}
