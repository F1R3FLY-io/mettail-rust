//! Complete source-neutral language artifacts.
//!
//! [`GrammarCoreV1`] is deliberately only the recognition/construction
//! projection. [`TheoryCoreV1`] carries dynamics, OSLF judgments, effects,
//! interaction/continuation witnesses, `Cost(G)`, and host resource projection.
//! Keeping the two projections separate lets a parser image remain reusable
//! when only semantic theory changes, while [`LanguageCoreV1::fingerprint`]
//! binds both projections for authority, FLTs, theorem channels, and replay.

use crate::{
    BuiltinCarrier, Carrier, CollectionKind, GrammarCoreV1, JudgmentAtomV1, JudgmentRuleV1,
    LanguageRight, LanguageRights, PathMapModeV1, TheoryEquationV1, TheoryIntrinsicV1,
    TheoryLiteralCarrierV1, TheoryLiteralV1, TheoryPremiseFormV1, TheoryRewriteV1,
    TheoryRuleArenaV1, TheorySortKindV1, TheoryTermFormV1, TheoryTermId, TheoryTermNodeV1,
    TheoryVariableId, TheoryVariableRoleV1, TheoryVariableV1, ValidationError,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

pub const LANGUAGE_CORE_ABI_V1: u16 = 1;
pub const LANGUAGE_CORE_ABI_V2: u16 = 2;
pub const LANGUAGE_CORE_ABI_V3: u16 = 3;
pub const LANGUAGE_CORE_ABI_V4: u16 = 4;
pub const LANGUAGE_CORE_ABI_V5: u16 = 5;
pub const LANGUAGE_CORE_ABI_V6: u16 = 6;
pub const LANGUAGE_CORE_ABI_CURRENT: u16 = LANGUAGE_CORE_ABI_V6;
pub const THEORY_CORE_ABI_V1: u16 = 1;
pub const THEORY_CORE_ABI_V2: u16 = 2;
pub const THEORY_CORE_ABI_V3: u16 = 3;
pub const THEORY_CORE_ABI_V4: u16 = 4;
pub const THEORY_CORE_ABI_V5: u16 = 5;
pub const THEORY_CORE_ABI_V6: u16 = 6;
pub const THEORY_CORE_ABI_V7: u16 = 7;
pub const THEORY_CORE_ABI_CURRENT: u16 = THEORY_CORE_ABI_V7;

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct LanguageCoreV1 {
    pub abi: u16,
    pub grammar: GrammarCoreV1,
    pub theory: TheoryCoreV1,
}

impl LanguageCoreV1 {
    pub fn structural(grammar: GrammarCoreV1) -> Self {
        Self {
            abi: LANGUAGE_CORE_ABI_CURRENT,
            theory: TheoryCoreV1::structural(),
            grammar,
        }
    }

    pub fn grammar_fingerprint(&self) -> Result<[u8; 32], postcard::Error> {
        self.grammar.fingerprint()
    }

    pub fn theory_fingerprint(&self) -> Result<[u8; 32], postcard::Error> {
        self.theory.fingerprint()
    }

    pub fn fingerprint(&self) -> Result<[u8; 32], postcard::Error> {
        let grammar = self.grammar_fingerprint()?;
        let theory = self.theory_fingerprint()?;
        let mut hasher = blake3::Hasher::new();
        hasher.update(b"mettail-language-core/6\0");
        hasher.update(&self.abi.to_be_bytes());
        hasher.update(&grammar);
        hasher.update(&theory);
        Ok(*hasher.finalize().as_bytes())
    }

    pub fn validate(&self) -> Result<(), Vec<LanguageCoreValidationError>> {
        let mut errors = Vec::new();
        if self.abi != LANGUAGE_CORE_ABI_CURRENT {
            errors.push(LanguageCoreValidationError::UnsupportedLanguageAbi(self.abi));
        }
        if let Err(grammar) = self.grammar.validate() {
            errors.push(LanguageCoreValidationError::Grammar(grammar));
        }
        errors.extend(
            self.theory
                .validation_errors(&self.grammar)
                .into_iter()
                .map(LanguageCoreValidationError::Theory),
        );
        if errors.is_empty() {
            Ok(())
        } else {
            Err(errors)
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum TheoryProfileV1 {
    StructuralOnly,
    Oslf,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TheoryCoreV1 {
    pub abi: u16,
    pub profile: TheoryProfileV1,
    pub sorts: Vec<TheorySortV1>,
    pub constructors: Vec<TheoryConstructorV1>,
    pub binders: Vec<TheoryBinderV1>,
    pub stored_layouts: Vec<crate::StoredLayout<String, String>>,
    pub equations: Vec<TheoryEquationV1>,
    pub rewrites: Vec<TheoryRewriteV1>,
    pub rewrite_registrations: Vec<crate::TheoryRewriteRegistrationV1>,
    pub actions: Vec<SemanticActionV1>,
    pub judgments: Vec<JudgmentDeclV1>,
    pub observations: Vec<ObservationDeclV1>,
    pub morphisms: Vec<TheoryMorphismV1>,
    pub effects: Vec<EffectDeclV1>,
    pub interactive: Option<InteractiveDeclV1>,
    pub continued: Option<ContinuedDeclV1>,
    pub cost: Option<CostDeclV1>,
    pub resource_projection: Option<ResourceProjectionV1>,
    pub checker_requirements: Vec<CheckerRequirementV1>,
    pub limits: TheoryLimitsV1,
}

impl TheoryCoreV1 {
    pub fn structural() -> Self {
        Self {
            abi: THEORY_CORE_ABI_CURRENT,
            profile: TheoryProfileV1::StructuralOnly,
            sorts: Vec::new(),
            constructors: Vec::new(),
            binders: Vec::new(),
            stored_layouts: Vec::new(),
            equations: Vec::new(),
            rewrites: Vec::new(),
            rewrite_registrations: Vec::new(),
            actions: Vec::new(),
            judgments: Vec::new(),
            observations: Vec::new(),
            morphisms: Vec::new(),
            effects: Vec::new(),
            interactive: None,
            continued: None,
            cost: None,
            resource_projection: None,
            checker_requirements: Vec::new(),
            limits: TheoryLimitsV1::default(),
        }
    }

    pub fn fingerprint(&self) -> Result<[u8; 32], postcard::Error> {
        let bytes = postcard::to_allocvec(self)?;
        let mut hasher = blake3::Hasher::new();
        hasher.update(b"mettail-theory-core/7\0");
        hasher.update(&bytes);
        Ok(*hasher.finalize().as_bytes())
    }

    fn validation_errors(&self, grammar: &GrammarCoreV1) -> Vec<TheoryValidationError> {
        let mut errors = Vec::new();
        if self.abi != THEORY_CORE_ABI_CURRENT {
            errors.push(TheoryValidationError::UnsupportedTheoryAbi(self.abi));
        }
        if self.limits.has_zero_bound() {
            errors.push(TheoryValidationError::ZeroLimit);
        }
        if self.profile == TheoryProfileV1::StructuralOnly && self.has_semantic_structure() {
            errors.push(TheoryValidationError::StructuralProfileContainsOslfData);
        }
        if self.continued.is_some() && self.interactive.is_none() {
            errors.push(TheoryValidationError::ContinuedRequiresInteractive);
        }
        if self.cost.is_some() && self.continued.is_none() {
            errors.push(TheoryValidationError::CostRequiresContinued);
        }

        unique_names(self.sorts.iter().map(|value| value.name.as_str()), "sort", &mut errors);
        unique_names(
            self.constructors.iter().map(|value| value.name.as_str()),
            "constructor",
            &mut errors,
        );
        unique_names(self.binders.iter().map(|value| value.name.as_str()), "binder", &mut errors);
        unique_names(self.actions.iter().map(|value| value.id.as_str()), "action", &mut errors);
        unique_names(
            self.judgments.iter().map(|value| value.name.as_str()),
            "judgment",
            &mut errors,
        );
        unique_names(
            self.observations.iter().map(|value| value.name.as_str()),
            "observation",
            &mut errors,
        );
        unique_names(
            self.morphisms.iter().map(|value| value.name.as_str()),
            "morphism",
            &mut errors,
        );
        unique_names(self.effects.iter().map(|value| value.name.as_str()), "effect", &mut errors);
        unique_names(
            self.equations.iter().map(|value| value.name.as_str()),
            "equation",
            &mut errors,
        );
        unique_names(self.rewrites.iter().map(|value| value.name.as_str()), "rewrite", &mut errors);

        let mut sorts: BTreeSet<&str> = grammar
            .categories
            .iter()
            .map(|category| category.name.as_str())
            .collect();
        sorts.extend(self.sorts.iter().map(|sort| sort.name.as_str()));
        let sort_declarations: BTreeMap<_, _> = self
            .sorts
            .iter()
            .map(|sort| (sort.name.as_str(), sort))
            .collect();
        let effects: BTreeSet<&str> = self
            .effects
            .iter()
            .map(|effect| effect.name.as_str())
            .collect();
        let actions: BTreeSet<&str> = self
            .actions
            .iter()
            .map(|action| action.id.as_str())
            .collect();
        let judgments: BTreeMap<&str, &JudgmentDeclV1> = self
            .judgments
            .iter()
            .map(|judgment| (judgment.name.as_str(), judgment))
            .collect();

        validate_signature(self, grammar, &sorts, &mut errors);

        let constructors: std::collections::BTreeMap<_, _> = self
            .constructors
            .iter()
            .map(|value| (value.name.as_str(), value))
            .collect();
        let validation = TheoryValidationContext {
            sorts: &sort_declarations,
            constructors: &constructors,
            judgments: &judgments,
            limits: self.limits,
        };
        for equation in &self.equations {
            validate_rule_arena(
                &equation.name,
                &equation.arena,
                equation.left,
                equation.right,
                None,
                false,
                &validation,
                &mut errors,
            );
        }
        for rewrite in &self.rewrites {
            let grade = self.cost.as_ref().and_then(|cost| {
                cost.grade_rules
                    .iter()
                    .find(|grade| grade.rewrite == rewrite.name)
                    .map(|grade| (grade.term, cost.signature_sort.as_str()))
            });
            validate_rule_arena(
                &rewrite.name,
                &rewrite.arena,
                rewrite.left,
                rewrite.right,
                grade,
                true,
                &validation,
                &mut errors,
            );
        }
        for action in &self.actions {
            require_sorts(action.domain.iter().map(String::as_str), &sorts, &mut errors);
            require_sort(&action.codomain, &sorts, &mut errors);
            require_sort(&action.grade, &sorts, &mut errors);
            if let Some(cost) = &self.cost {
                if action.grade != cost.signature_sort {
                    errors.push(TheoryValidationError::SortMismatch {
                        owner: format!("action `{}` resource grade", action.id),
                        expected: cost.signature_sort.clone(),
                        actual: action.grade.clone(),
                    });
                }
            }
            if let Some(projection) = &self.resource_projection {
                if action.grade != projection.grade_sort {
                    errors.push(TheoryValidationError::SortMismatch {
                        owner: format!("action `{}` projected resource grade", action.id),
                        expected: projection.grade_sort.clone(),
                        actual: action.grade.clone(),
                    });
                }
            }
            if !effects.contains(action.effect.as_str()) {
                errors.push(TheoryValidationError::UnknownReference {
                    kind: "effect",
                    name: action.effect.clone(),
                });
            }
            if let Some(effect) = self
                .effects
                .iter()
                .find(|effect| effect.name == action.effect)
            {
                if effect.class != action.effect_class {
                    errors.push(TheoryValidationError::UnknownReference {
                        kind: "effect class",
                        name: format!("{}::{:?}", action.effect, action.effect_class),
                    });
                }
            }
            match &action.transition {
                TheoryRuleReferenceV1::Rewrite(name)
                    if !self.rewrites.iter().any(|rule| rule.name == *name) =>
                {
                    errors.push(TheoryValidationError::UnknownReference {
                        kind: "rewrite",
                        name: name.clone(),
                    });
                },
                TheoryRuleReferenceV1::Equation(name)
                    if !self.equations.iter().any(|rule| rule.name == *name) =>
                {
                    errors.push(TheoryValidationError::UnknownReference {
                        kind: "equation",
                        name: name.clone(),
                    });
                },
                TheoryRuleReferenceV1::Handler(name) if name.is_empty() => {
                    errors.push(TheoryValidationError::UnknownReference {
                        kind: "handler",
                        name: name.clone(),
                    });
                },
                TheoryRuleReferenceV1::Rewrite(_)
                | TheoryRuleReferenceV1::Equation(_)
                | TheoryRuleReferenceV1::Handler(_) => {},
            }
            validate_rule_backed_action_signature(action, self, &mut errors);
            validate_action_execution(action, self, &sort_declarations, &constructors, &mut errors);
        }
        for judgment in &self.judgments {
            require_sorts(judgment.arguments.iter().map(String::as_str), &sorts, &mut errors);
            for rule in &judgment.rules {
                validate_judgment_rule(
                    judgment,
                    rule,
                    &sort_declarations,
                    &constructors,
                    &judgments,
                    self.limits,
                    &mut errors,
                );
            }
        }
        let mut predicate_inputs = BTreeSet::new();
        for observation in &self.observations {
            if !actions.contains(observation.action.as_str()) {
                errors.push(TheoryValidationError::UnknownReference {
                    kind: "action",
                    name: observation.action.clone(),
                });
            }
            require_sort(&observation.result, &sorts, &mut errors);
            if let Some(role) = &observation.predicate_role {
                if !predicate_inputs.insert(role.input_constructor.as_str()) {
                    errors.push(TheoryValidationError::DuplicateName {
                        kind: "observation predicate input constructor",
                        name: role.input_constructor.clone(),
                    });
                }
                validate_observation_predicate(observation, role, self, &mut errors);
            }
        }
        if let Some(interactive) = &self.interactive {
            require_sorts(
                [
                    interactive.channel_sort.as_str(),
                    interactive.datum_sort.as_str(),
                    interactive.continuation_sort.as_str(),
                ],
                &sorts,
                &mut errors,
            );
        }
        if let Some(cost) = &self.cost {
            require_sorts(
                [
                    cost.signature_sort.as_str(),
                    cost.stack_sort.as_str(),
                    cost.wrapped_sort.as_str(),
                    cost.located_sort.as_str(),
                ],
                &sorts,
                &mut errors,
            );
            // The signature product and unit are constructors in the source
            // theory, not names a runtime may interpret as implicit fuel.
            for (name, domain, kind) in [
                (cost.unit.as_str(), Vec::new(), "cost signature unit"),
                (
                    cost.product.as_str(),
                    vec![cost.signature_sort.as_str(), cost.signature_sort.as_str()],
                    "cost signature product",
                ),
            ] {
                match self
                    .constructors
                    .iter()
                    .find(|constructor| constructor.name == name)
                {
                    None => errors.push(TheoryValidationError::UnknownReference {
                        kind,
                        name: name.to_string(),
                    }),
                    Some(constructor)
                        if constructor.codomain != cost.signature_sort
                            || constructor
                                .domain
                                .iter()
                                .map(String::as_str)
                                .collect::<Vec<_>>()
                                != domain =>
                    {
                        errors.push(TheoryValidationError::SortMismatch {
                            owner: format!("{kind} `{name}`"),
                            expected: format!("{:?} -> {}", domain, cost.signature_sort),
                            actual: format!("{:?} -> {}", constructor.domain, constructor.codomain),
                        });
                    },
                    Some(_) => {},
                }
            }
            // Cost signatures are keys, not a second reduction system. The
            // monoid laws may be equations, but a directed rewrite of Sig
            // would make the resource consumed by a step time-dependent.
            for rewrite in &self.rewrites {
                if rewrite
                    .arena
                    .terms
                    .get(rewrite.left.0 as usize)
                    .is_some_and(|term| term.sort == cost.signature_sort)
                {
                    errors.push(TheoryValidationError::CostSignatureRewrite {
                        rewrite: rewrite.name.clone(),
                    });
                }
            }
            unique_names(
                cost.grade_rules.iter().map(|grade| grade.rewrite.as_str()),
                "cost grade rule",
                &mut errors,
            );
            let rewrite_names: BTreeSet<&str> = self
                .rewrites
                .iter()
                .map(|rewrite| rewrite.name.as_str())
                .collect();
            let graded_names: BTreeSet<&str> = cost
                .grade_rules
                .iter()
                .map(|grade| grade.rewrite.as_str())
                .collect();
            for grade in &cost.grade_rules {
                if !rewrite_names.contains(grade.rewrite.as_str()) {
                    errors.push(TheoryValidationError::UnknownReference {
                        kind: "costed rewrite",
                        name: grade.rewrite.clone(),
                    });
                }
            }
            for rewrite in &self.rewrites {
                if !graded_names.contains(rewrite.name.as_str()) {
                    errors.push(TheoryValidationError::MissingCostGrade {
                        rewrite: rewrite.name.clone(),
                    });
                }
            }
        }
        if let Some(projection) = &self.resource_projection {
            require_sorts(
                [projection.grade_sort.as_str(), projection.demand_sort.as_str()],
                &sorts,
                &mut errors,
            );
            if let Some(cost) = &self.cost {
                if projection.grade_sort != cost.signature_sort {
                    errors.push(TheoryValidationError::SortMismatch {
                        owner: "Cost(G) resource projection".into(),
                        expected: cost.signature_sort.clone(),
                        actual: projection.grade_sort.clone(),
                    });
                }
            }
        }
        unique_names(
            self.checker_requirements
                .iter()
                .map(|checker| checker.abi.as_str()),
            "checker ABI",
            &mut errors,
        );
        errors
    }

    fn has_semantic_structure(&self) -> bool {
        !self.sorts.is_empty()
            || !self.constructors.is_empty()
            || !self.binders.is_empty()
            || !self.stored_layouts.is_empty()
            || !self.equations.is_empty()
            || !self.rewrites.is_empty()
            || !self.rewrite_registrations.is_empty()
            || !self.actions.is_empty()
            || !self.judgments.is_empty()
            || !self.observations.is_empty()
            || !self.morphisms.is_empty()
            || !self.effects.is_empty()
            || self.interactive.is_some()
            || self.continued.is_some()
            || self.cost.is_some()
            || self.resource_projection.is_some()
            || !self.checker_requirements.is_empty()
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TheorySortV1 {
    pub name: String,
    pub kind: TheorySortKindV1,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TheoryConstructorV1 {
    pub name: String,
    pub domain: Vec<String>,
    pub codomain: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TheoryBinderV1 {
    pub name: String,
    pub constructor: String,
    pub argument: u16,
    pub bound_sort: String,
    pub body_sort: String,
    pub result_sort: String,
    pub multiple: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SemanticActionV1 {
    pub id: String,
    pub domain: Vec<String>,
    pub codomain: String,
    pub transition: TheoryRuleReferenceV1,
    pub effect: String,
    pub effect_class: SemanticEffectClassV1,
    pub required_rights: LanguageRights,
    pub grade: String,
    pub execution: SemanticActionExecutionV1,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum SemanticNormalizationBranchingV1 {
    Deterministic,
    FairAllNormalForms,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum SemanticActionExecutionV1 {
    /// Publish the complete successor set produced by the named transition.
    OneStep,
    /// Use the named transition only as the entry step, then normalize the
    /// resulting private state through all directed rewrites of
    /// `relation_sort`. Equations remain canonical equality and never execute.
    Normalize {
        relation_sort: String,
        terminal_constructors: Vec<String>,
        branching: SemanticNormalizationBranchingV1,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum SemanticEffectClassV1 {
    Pure,
    Structural,
    Behavioral,
    Resource,
    External,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum TheoryRuleReferenceV1 {
    Rewrite(String),
    Equation(String),
    Handler(String),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum JudgmentDecisionV1 {
    Exact,
    Bounded,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct JudgmentDeclV1 {
    pub name: String,
    pub arguments: Vec<String>,
    pub decision: JudgmentDecisionV1,
    pub rules: Vec<JudgmentRuleV1>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ObservationDeclV1 {
    pub name: String,
    pub action: String,
    pub result: String,
    /// Explicit interpretation of this observation as a predicate. Omission
    /// supplies no truthiness, authority, or inferred operation selection.
    pub predicate_role: Option<ObservationPredicateRoleV1>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ObservationPredicateRoleV1 {
    pub input_constructor: String,
    pub accepting: ClosedTheoryTermV1,
    pub rejecting: ClosedTheoryTermV1,
}

/// A root in the existing flat theory term language, with no external slot
/// dependencies. Local comprehension parameters retain their usual scope.
/// These are construction expressions, not equations or rewrite rules.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClosedTheoryTermV1 {
    pub variables: Vec<TheoryVariableV1>,
    pub terms: Vec<TheoryTermNodeV1>,
    pub root: TheoryTermId,
}

impl ClosedTheoryTermV1 {
    pub fn validation_errors(
        &self,
        owner: &str,
        expected_sort: &str,
        theory: &TheoryCoreV1,
    ) -> Vec<TheoryValidationError> {
        let mut errors = Vec::new();
        let sorts = theory
            .sorts
            .iter()
            .map(|sort| (sort.name.as_str(), sort))
            .collect();
        let constructors = theory
            .constructors
            .iter()
            .map(|constructor| (constructor.name.as_str(), constructor))
            .collect();
        validate_variables(owner, &self.variables, &sorts, theory.limits, &mut errors);
        validate_term_arena(
            owner,
            &self.variables,
            &self.terms,
            &sorts,
            &constructors,
            theory.limits,
            &mut errors,
        );
        if let Some(root) = term_node(owner, &self.terms, self.root, &mut errors) {
            require_equal_sort(owner, expected_sort, &root.sort, &mut errors);
        }
        validate_comprehension_placement(owner, &self.terms, &[self.root], &mut errors);
        let bound = validate_comprehension_scope(
            owner,
            &self.variables,
            &self.terms,
            &[self.root],
            theory.limits,
            &mut errors,
        );
        if !variable_occurrences(self.root, &self.terms, &bound).is_empty() {
            errors.push(TheoryValidationError::InvalidPredicateRole {
                observation: owner.to_owned(),
                reason: "predicate result has external variable, binder or remainder dependencies",
            });
        }
        errors
    }
}

fn validate_observation_predicate(
    observation: &ObservationDeclV1,
    role: &ObservationPredicateRoleV1,
    theory: &TheoryCoreV1,
    errors: &mut Vec<TheoryValidationError>,
) {
    let invalid = |reason| TheoryValidationError::InvalidPredicateRole {
        observation: observation.name.clone(),
        reason,
    };
    let constructor = theory
        .constructors
        .iter()
        .find(|c| c.name == role.input_constructor);
    let action = theory.actions.iter().find(|a| a.id == observation.action);
    match (constructor, action) {
        (Some(constructor), Some(action)) => {
            if !matches!(action.domain.as_slice(), [input] if input == &constructor.codomain)
                || action.codomain != observation.result
            {
                errors.push(invalid(
                    "predicate constructor/action domain or observation result mismatch",
                ));
            }
            let pure_effect = theory.effects.iter().any(|effect| {
                effect.name == action.effect
                    && effect.class == SemanticEffectClassV1::Pure
                    && effect.emits.is_empty()
            });
            if action.effect_class != SemanticEffectClassV1::Pure || !pure_effect {
                errors.push(invalid("predicate action must name a pure effect with no emissions"));
            }
            if matches!(action.transition, TheoryRuleReferenceV1::Handler(_)) {
                errors
                    .push(invalid("predicate action must execute an existing checked theory rule"));
            }
        },
        (None, _) => errors.push(invalid("predicate input constructor does not exist")),
        (_, None) => {}, // The ordinary observation/action validator reports this.
    }
    errors.extend(
        role.accepting
            .validation_errors(&observation.name, &observation.result, theory),
    );
    errors.extend(
        role.rejecting
            .validation_errors(&observation.name, &observation.result, theory),
    );
    // Native construction and exact key inequality are checked at runtime
    // image admission. Arena equality is not native structural equality.
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TheoryMorphismV1 {
    pub name: String,
    pub source: String,
    pub target: String,
    pub categories: Vec<(String, String)>,
    pub constructors: Vec<(String, String)>,
    pub actions: Vec<(String, String)>,
    pub grades: Vec<(String, String)>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct EffectDeclV1 {
    pub name: String,
    pub class: SemanticEffectClassV1,
    pub requires: Vec<String>,
    pub emits: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct InteractiveDeclV1 {
    pub cut: String,
    pub channel_sort: String,
    pub datum_sort: String,
    pub continuation_sort: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ContinuedDeclV1 {
    pub k: String,
    pub kp: String,
    pub ke: String,
    pub k_prime: String,
    pub near: String,
    pub compute: String,
    pub section: String,
    pub wrappability: String,
    pub quote_faithfulness: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CostDeclV1 {
    pub base: String,
    pub signature_sort: String,
    pub stack_sort: String,
    pub wrapped_sort: String,
    pub located_sort: String,
    pub product: String,
    pub unit: String,
    pub rules: Vec<String>,
    /// The exact consumed-signature term for each directed rewrite. A root
    /// refers to a node in that rewrite's arena, so grade construction uses
    /// the same checked substitution as the successor; no effect class or
    /// parser weight may manufacture a grade.
    pub grade_rules: Vec<CostGradeRuleV1>,
    pub eta: String,
    pub mu: String,
    pub map: String,
    pub laws: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CostGradeRuleV1 {
    pub rewrite: String,
    pub term: TheoryTermId,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResourceProjectionV1 {
    pub abi: String,
    pub grade_sort: String,
    pub demand_sort: String,
    pub project: String,
    pub proof: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CheckerRequirementV1 {
    pub abi: String,
    pub limit_profile: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TheoryLimitsV1 {
    pub max_rule_variables: u32,
    pub max_term_nodes: u32,
    pub max_premise_nodes: u32,
    pub max_proof_nodes: u32,
    pub max_frontier: u32,
    pub max_steps: u32,
    pub max_grade_bits: u32,
    pub max_output_nodes: u32,
    pub max_output_bytes: u32,
}

impl TheoryLimitsV1 {
    fn has_zero_bound(self) -> bool {
        self.max_rule_variables == 0
            || self.max_term_nodes == 0
            || self.max_premise_nodes == 0
            || self.max_proof_nodes == 0
            || self.max_frontier == 0
            || self.max_steps == 0
            || self.max_grade_bits == 0
            || self.max_output_nodes == 0
            || self.max_output_bytes == 0
    }
}

impl Default for TheoryLimitsV1 {
    fn default() -> Self {
        Self {
            max_rule_variables: 65_536,
            max_term_nodes: 1_000_000,
            max_premise_nodes: 1_000_000,
            max_proof_nodes: 1_000_000,
            max_frontier: 100_000,
            max_steps: 10_000_000,
            max_grade_bits: 4096,
            max_output_nodes: 1_000_000,
            max_output_bytes: 16 * 1024 * 1024,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LanguageCoreValidationError {
    UnsupportedLanguageAbi(u16),
    Grammar(Vec<ValidationError>),
    Theory(TheoryValidationError),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TheoryValidationError {
    InvalidStoredLayout {
        source: usize,
        reason: String,
    },
    InvalidRewriteRegistration {
        source: u32,
        reason: String,
    },
    InvalidRewriteGraph {
        graph: String,
        reason: String,
    },
    InvalidLiteral {
        owner: String,
    },
    InvalidPredicateRole {
        observation: String,
        reason: &'static str,
    },
    UnsupportedTheoryAbi(u16),
    ZeroLimit,
    TermLimitExceeded {
        actual: usize,
        limit: u32,
    },
    StructuralProfileContainsOslfData,
    ContinuedRequiresInteractive,
    CostRequiresContinued,
    MissingCostGrade {
        rewrite: String,
    },
    CostSignatureRewrite {
        rewrite: String,
    },
    DuplicateName {
        kind: &'static str,
        name: String,
    },
    UnknownReference {
        kind: &'static str,
        name: String,
    },
    UnknownTerm(u32),
    UnknownVariable(u32),
    UnknownPremise(u32),
    UnreachablePremise(u32),
    SharedPremise(u32),
    NonTopologicalTermReference {
        owner: u32,
        target: u32,
    },
    NonTopologicalPremiseReference {
        owner: u32,
        target: u32,
    },
    TransitionInEquation(String),
    LimitExceeded {
        kind: &'static str,
        actual: usize,
        limit: u32,
    },
    NonDenseId {
        kind: &'static str,
        expected: u32,
        actual: u32,
    },
    SortMismatch {
        owner: String,
        expected: String,
        actual: String,
    },
    ArityMismatch {
        constructor: String,
        expected: usize,
        actual: usize,
    },
    BindingArityMismatch {
        owner: String,
        expected: usize,
        actual: usize,
    },
    InvalidCollectionSignature {
        sort: String,
        reason: &'static str,
    },
    InvalidPathMapMode {
        owner: String,
        reason: &'static str,
    },
    InvalidComprehensionPlacement {
        rule: String,
        term: u32,
    },
    InvalidVariableContext {
        rule: String,
        variable: String,
        reason: &'static str,
    },
    InvalidComprehensionBinder {
        rule: String,
        variable: String,
        term: u32,
        reason: &'static str,
    },
    UnreachableTerm {
        rule: String,
        term: u32,
    },
    UnboundVariable {
        rule: String,
        variable: String,
    },
    InvalidVariableRole {
        rule: String,
        variable: String,
        expected: &'static str,
    },
    InvalidIntrinsic {
        rule: String,
        reason: &'static str,
    },
    PremiseDependency {
        rule: String,
        variable: String,
    },
    NonLinearVariable {
        rule: String,
        variable: String,
    },
    RootSortMismatch {
        rule: String,
        left: String,
        right: String,
    },
    JudgmentOwnerMismatch {
        rule: String,
        expected: String,
        actual: String,
    },
    RuleBackedActionArity {
        action: String,
        actual: usize,
    },
    RuleBackedActionSignature {
        action: String,
        rule: String,
        source: String,
        target: String,
        domain: Vec<String>,
        codomain: String,
    },
    InvalidActionExecution {
        action: String,
        reason: &'static str,
    },
    TerminalConstructorHasOutgoingRewrite {
        action: String,
        constructor: String,
        rewrite: String,
    },
}

/// Version-1 `RuleRef` actions label a transition of one canonical term.  A
/// handler ABI may define a richer invocation convention, but a bare rewrite
/// reference contains no mapping from multiple operands into its one redex.
fn validate_rule_backed_action_signature(
    action: &SemanticActionV1,
    theory: &TheoryCoreV1,
    errors: &mut Vec<TheoryValidationError>,
) {
    let mut rules = Vec::new();
    match &action.transition {
        TheoryRuleReferenceV1::Equation(name) => {
            rules.extend(
                theory
                    .equations
                    .iter()
                    .filter(|rule| rule.name == *name)
                    .map(|rule| (rule.name.as_str(), &rule.arena, rule.left, rule.right)),
            );
        },
        TheoryRuleReferenceV1::Rewrite(name) => {
            rules.extend(
                theory
                    .rewrites
                    .iter()
                    .filter(|rule| rule.name == *name)
                    .map(|rule| (rule.name.as_str(), &rule.arena, rule.left, rule.right)),
            );
        },
        TheoryRuleReferenceV1::Handler(_) => return,
    }
    if rules.is_empty() {
        return;
    }
    if action.domain.len() != 1 {
        errors.push(TheoryValidationError::RuleBackedActionArity {
            action: action.id.clone(),
            actual: action.domain.len(),
        });
        return;
    }
    for (rule, arena, left, right) in rules {
        let Some(source) = arena.terms.get(left.0 as usize) else {
            continue;
        };
        let Some(target) = arena.terms.get(right.0 as usize) else {
            continue;
        };
        if action.domain[0] != source.sort || action.codomain != target.sort {
            errors.push(TheoryValidationError::RuleBackedActionSignature {
                action: action.id.clone(),
                rule: rule.to_string(),
                source: source.sort.clone(),
                target: target.sort.clone(),
                domain: action.domain.clone(),
                codomain: action.codomain.clone(),
            });
        }
    }
}

fn validate_action_execution(
    action: &SemanticActionV1,
    theory: &TheoryCoreV1,
    sorts: &BTreeMap<&str, &TheorySortV1>,
    constructors: &BTreeMap<&str, &TheoryConstructorV1>,
    errors: &mut Vec<TheoryValidationError>,
) {
    let SemanticActionExecutionV1::Normalize {
        relation_sort,
        terminal_constructors,
        branching,
    } = &action.execution
    else {
        return;
    };
    if !matches!(action.transition, TheoryRuleReferenceV1::Rewrite(_)) {
        errors.push(TheoryValidationError::InvalidActionExecution {
            action: action.id.clone(),
            reason: "normalization entry must be a directed rewrite",
        });
    }
    if !sorts.contains_key(relation_sort.as_str()) {
        errors.push(TheoryValidationError::UnknownReference {
            kind: "normalization relation sort",
            name: relation_sort.clone(),
        });
    }
    if action.domain.as_slice() != [relation_sort.as_str()] || action.codomain != *relation_sort {
        errors.push(TheoryValidationError::InvalidActionExecution {
            action: action.id.clone(),
            reason: "normalization actions must be endomorphic on the relation sort",
        });
    }
    if !action.required_rights.contains(LanguageRight::Reduce) {
        errors.push(TheoryValidationError::InvalidActionExecution {
            action: action.id.clone(),
            reason: "normalization actions must require the reduce right",
        });
    }
    if terminal_constructors.is_empty() {
        errors.push(TheoryValidationError::InvalidActionExecution {
            action: action.id.clone(),
            reason: "normalization requires at least one terminal constructor",
        });
    }
    let mut terminals = BTreeSet::new();
    for terminal in terminal_constructors {
        if !terminals.insert(terminal.as_str()) {
            errors.push(TheoryValidationError::DuplicateName {
                kind: "normalization terminal constructor",
                name: terminal.clone(),
            });
            continue;
        }
        let Some(constructor) = constructors.get(terminal.as_str()) else {
            errors.push(TheoryValidationError::UnknownReference {
                kind: "normalization terminal constructor",
                name: terminal.clone(),
            });
            continue;
        };
        require_equal_sort(
            &format!("action `{}` terminal `{terminal}`", action.id),
            relation_sort,
            &constructor.codomain,
            errors,
        );
    }
    for rewrite in &theory.rewrites {
        let Some(left) = rewrite.arena.terms.get(rewrite.left.0 as usize) else {
            continue;
        };
        if left.sort != *relation_sort {
            continue;
        }
        let TheoryTermFormV1::Constructor { constructor, .. } = &left.form else {
            continue;
        };
        if terminals.contains(constructor.as_str()) {
            errors.push(TheoryValidationError::TerminalConstructorHasOutgoingRewrite {
                action: action.id.clone(),
                constructor: constructor.clone(),
                rewrite: rewrite.name.clone(),
            });
        }
    }
    if *branching == SemanticNormalizationBranchingV1::FairAllNormalForms {
        let effect_is_pure = action.effect_class == SemanticEffectClassV1::Pure
            && theory
                .effects
                .iter()
                .find(|effect| effect.name == action.effect)
                .is_some_and(|effect| effect.emits.is_empty());
        if !effect_is_pure {
            errors.push(TheoryValidationError::InvalidActionExecution {
                action: action.id.clone(),
                reason: "fair normalization must be effect-free",
            });
        }
    }
}

fn unique_names<'a>(
    names: impl IntoIterator<Item = &'a str>,
    kind: &'static str,
    errors: &mut Vec<TheoryValidationError>,
) {
    let mut seen = BTreeSet::new();
    for name in names {
        if name.is_empty() || !seen.insert(name) {
            errors.push(TheoryValidationError::DuplicateName { kind, name: name.to_string() });
        }
    }
}

fn require_sorts<'a>(
    names: impl IntoIterator<Item = &'a str>,
    sorts: &BTreeSet<&str>,
    errors: &mut Vec<TheoryValidationError>,
) {
    for name in names {
        require_sort(name, sorts, errors);
    }
}

fn require_sort(name: &str, sorts: &BTreeSet<&str>, errors: &mut Vec<TheoryValidationError>) {
    if !sorts.contains(name) {
        errors
            .push(TheoryValidationError::UnknownReference { kind: "sort", name: name.to_string() });
    }
}

fn validate_rewrite_graphs(
    theory: &TheoryCoreV1,
    grammar: &GrammarCoreV1,
    errors: &mut Vec<TheoryValidationError>,
) {
    use crate::rewrite_family::{RewriteGraphDeclaration, RewriteGraphRegistry};
    let ordinary: Vec<_> = grammar
        .categories
        .iter()
        .map(|category| category.name.as_str())
        .collect();
    let declarations: Vec<_> = theory
        .sorts
        .iter()
        .filter_map(|sort| {
            if let TheorySortKindV1::RewriteGraph { endpoint, .. } = &sort.kind {
                Some(RewriteGraphDeclaration {
                    name: sort.name.as_str(),
                    endpoint: endpoint.as_str(),
                })
            } else {
                None
            }
        })
        .collect();
    if declarations.is_empty() {
        return;
    }
    if let Err(error) = RewriteGraphRegistry::admit(&ordinary, &declarations) {
        errors.push(TheoryValidationError::InvalidRewriteGraph {
            graph: String::new(),
            reason: format!("invalid graph namespace: {error:?}"),
        });
    }
    let mut assigned = BTreeSet::new();
    for sort in &theory.sorts {
        let TheorySortKindV1::RewriteGraph { endpoint, rewrites } = &sort.kind else {
            continue;
        };
        let mut reject = |reason: &str| {
            errors.push(TheoryValidationError::InvalidRewriteGraph {
                graph: sort.name.clone(),
                reason: reason.into(),
            })
        };
        if !theory
            .sorts
            .iter()
            .any(|candidate| candidate.name == *endpoint)
        {
            reject("graph endpoint does not identify a theory sort");
        }
        if rewrites.windows(2).any(|pair| pair[0] >= pair[1]) {
            reject("graph members must retain strictly increasing source rewrite indices");
        }
        for source in rewrites {
            if !assigned.insert(*source) {
                reject("a source rewrite belongs to more than one graph occurrence");
            }
            let Some(rule) = usize::try_from(*source)
                .ok()
                .and_then(|index| theory.rewrites.get(index))
            else {
                reject("graph member does not identify a source rewrite");
                continue;
            };
            if [rule.left, rule.right].iter().any(|id| {
                rule.arena
                    .terms
                    .get(id.0 as usize)
                    .map(|term| term.sort.as_str())
                    != Some(endpoint.as_str())
            }) {
                reject("both source rewrite endpoints must have the graph endpoint sort");
            }
        }
    }
}

fn validate_signature(
    theory: &TheoryCoreV1,
    grammar: &GrammarCoreV1,
    sorts: &BTreeSet<&str>,
    errors: &mut Vec<TheoryValidationError>,
) {
    validate_rewrite_graphs(theory, grammar, errors);
    errors.extend(crate::rewrite_registration::validate(theory));
    errors.extend(crate::stored_layout::validate(theory, grammar));
    let theory_sorts: BTreeMap<_, _> = theory
        .sorts
        .iter()
        .map(|sort| (sort.name.as_str(), sort))
        .collect();
    let grammar_categories: BTreeMap<_, _> = grammar
        .categories
        .iter()
        .map(|category| (category.name.as_str(), category))
        .collect();
    for sort in &theory.sorts {
        match &sort.kind {
            TheorySortKindV1::Syntax { literal } => {
                let Some(category) = grammar_categories.get(sort.name.as_str()) else {
                    errors.push(TheoryValidationError::UnknownReference {
                        kind: "grammar category",
                        name: sort.name.clone(),
                    });
                    continue;
                };
                if literal.as_ref() != literal_carrier(&category.carrier).as_ref() {
                    errors.push(TheoryValidationError::SortMismatch {
                        owner: format!("sort `{}` literal carrier", sort.name),
                        expected: format!("{:?}", literal_carrier(&category.carrier)),
                        actual: format!("{literal:?}"),
                    });
                }
            },
            TheorySortKindV1::Collection { kind, key, element } => {
                if let Some(key) = key {
                    require_sort(key, sorts, errors);
                }
                require_sort(element, sorts, errors);
                match kind {
                    CollectionKind::List | CollectionKind::Bag | CollectionKind::Set => {
                        if key.is_some() {
                            errors.push(TheoryValidationError::InvalidCollectionSignature {
                                sort: sort.name.clone(),
                                reason: "list, bag, and set sorts cannot declare a key sort",
                            });
                        }
                    },
                    CollectionKind::Map | CollectionKind::PathMap => {
                        let Some(key) = key else {
                            errors.push(TheoryValidationError::InvalidCollectionSignature {
                                sort: sort.name.clone(),
                                reason: "map and PathMap sorts require a key sort",
                            });
                            continue;
                        };
                        match theory_sorts.get(element.as_str()).map(|sort| &sort.kind) {
                            Some(TheorySortKindV1::Product { factors })
                                if factors.len() == 2 && factors[0] == *key => {},
                            _ => errors.push(
                                TheoryValidationError::InvalidCollectionSignature {
                                    sort: sort.name.clone(),
                                    reason: "map and PathMap elements must be key/value products whose first factor is the declared key sort",
                                },
                            ),
                        }
                    },
                }
            },
            TheorySortKindV1::Function { domain, codomain, .. } => {
                require_sort(domain, sorts, errors);
                require_sort(codomain, sorts, errors);
            },
            TheorySortKindV1::Product { factors } => {
                if factors.is_empty() {
                    errors.push(TheoryValidationError::UnknownReference {
                        kind: "product sort",
                        name: sort.name.clone(),
                    });
                }
                require_sorts(factors.iter().map(String::as_str), sorts, errors);
            },
            TheorySortKindV1::Opaque { abi } if abi.is_empty() => {
                errors.push(TheoryValidationError::UnknownReference {
                    kind: "opaque sort ABI",
                    name: sort.name.clone(),
                });
            },
            TheorySortKindV1::Opaque { .. } | TheorySortKindV1::RewriteGraph { .. } => {},
        }
    }
    if theory.profile == TheoryProfileV1::Oslf {
        for category in &grammar.categories {
            if !theory.sorts.iter().any(|sort| {
                sort.name == category.name && matches!(sort.kind, TheorySortKindV1::Syntax { .. })
            }) {
                errors.push(TheoryValidationError::UnknownReference {
                    kind: "theory sort for grammar category",
                    name: category.name.clone(),
                });
            }
        }
    }
    let grammar_constructors: BTreeMap<_, _> = grammar
        .productions
        .iter()
        .map(|production| (production.label.as_str(), production))
        .collect();
    for constructor in &theory.constructors {
        require_sorts(constructor.domain.iter().map(String::as_str), sorts, errors);
        require_sort(&constructor.codomain, sorts, errors);
        // Semantic constructors need not have concrete grammar productions.
        // A binding, when present, must still agree with the source signature.
        if let Some(production) = grammar_constructors.get(constructor.name.as_str()) {
            if grammar
                .categories
                .get(production.result.0 as usize)
                .map(|category| category.name.as_str())
                != Some(constructor.codomain.as_str())
            {
                errors.push(TheoryValidationError::SortMismatch {
                    owner: format!("constructor `{}`", constructor.name),
                    expected: grammar
                        .categories
                        .get(production.result.0 as usize)
                        .map(|category| category.name.clone())
                        .unwrap_or_default(),
                    actual: constructor.codomain.clone(),
                });
            }
        }
    }
    if theory.profile == TheoryProfileV1::Oslf {
        for production in &grammar.productions {
            if !theory
                .constructors
                .iter()
                .any(|constructor| constructor.name == production.label)
            {
                errors.push(TheoryValidationError::UnknownReference {
                    kind: "theory constructor for grammar production",
                    name: production.label.clone(),
                });
            }
        }
    }
    let constructors: BTreeMap<_, _> = theory
        .constructors
        .iter()
        .map(|constructor| (constructor.name.as_str(), constructor))
        .collect();
    for binder in &theory.binders {
        let Some(constructor) = constructors.get(binder.constructor.as_str()) else {
            errors.push(TheoryValidationError::UnknownReference {
                kind: "binder constructor",
                name: binder.constructor.clone(),
            });
            continue;
        };
        let Some(argument) = constructor.domain.get(binder.argument as usize) else {
            errors.push(TheoryValidationError::ArityMismatch {
                constructor: binder.constructor.clone(),
                expected: constructor.domain.len(),
                actual: binder.argument as usize + 1,
            });
            continue;
        };
        for sort in [&binder.bound_sort, &binder.body_sort, &binder.result_sort] {
            require_sort(sort, sorts, errors);
        }
        if argument != &binder.result_sort {
            errors.push(TheoryValidationError::SortMismatch {
                owner: format!("binder `{}`", binder.name),
                expected: argument.clone(),
                actual: binder.result_sort.clone(),
            });
        }
        let matching_function = theory.sorts.iter().any(|sort| {
            sort.name == binder.result_sort
                && matches!(
                    &sort.kind,
                    TheorySortKindV1::Function { domain, codomain, multiple }
                        if domain == &binder.bound_sort
                            && codomain == &binder.body_sort
                            && multiple == &binder.multiple
                )
        });
        if !matching_function {
            errors.push(TheoryValidationError::UnknownReference {
                kind: "binder function sort",
                name: binder.result_sort.clone(),
            });
        }
    }
}

fn literal_carrier(carrier: &Carrier) -> Option<TheoryLiteralCarrierV1> {
    Some(match carrier {
        Carrier::Dynamic | Carrier::Collection(_) => return None,
        Carrier::Builtin(BuiltinCarrier::Boolean) => TheoryLiteralCarrierV1::Boolean,
        Carrier::Builtin(BuiltinCarrier::Integer) => TheoryLiteralCarrierV1::Integer,
        Carrier::Builtin(BuiltinCarrier::Rational) => TheoryLiteralCarrierV1::Rational,
        Carrier::Builtin(BuiltinCarrier::FixedPoint) => TheoryLiteralCarrierV1::FixedPoint,
        Carrier::Builtin(BuiltinCarrier::Float) => TheoryLiteralCarrierV1::Float,
        Carrier::Builtin(BuiltinCarrier::String) => TheoryLiteralCarrierV1::String,
        Carrier::Builtin(BuiltinCarrier::Bytes) => TheoryLiteralCarrierV1::Bytes,
        Carrier::Extern { urn } => TheoryLiteralCarrierV1::External(urn.clone()),
        Carrier::HostOpaque { stable_name } => {
            TheoryLiteralCarrierV1::HostOpaque(stable_name.clone())
        },
    })
}

struct TheoryValidationContext<'a> {
    sorts: &'a BTreeMap<&'a str, &'a TheorySortV1>,
    constructors: &'a BTreeMap<&'a str, &'a TheoryConstructorV1>,
    judgments: &'a BTreeMap<&'a str, &'a JudgmentDeclV1>,
    limits: TheoryLimitsV1,
}

struct PremiseValidationContext<'a> {
    rule: &'a str,
    allow_transition: bool,
    arena: &'a TheoryRuleArenaV1,
    sorts: &'a BTreeMap<&'a str, &'a TheorySortV1>,
    judgments: &'a BTreeMap<&'a str, &'a JudgmentDeclV1>,
    comprehension_bound_occurrences: &'a [bool],
}

fn validate_rule_arena(
    rule: &str,
    arena: &TheoryRuleArenaV1,
    left: TheoryTermId,
    right: TheoryTermId,
    grade: Option<(TheoryTermId, &str)>,
    allow_transition: bool,
    validation: &TheoryValidationContext<'_>,
    errors: &mut Vec<TheoryValidationError>,
) {
    validate_variables(rule, &arena.variables, validation.sorts, validation.limits, errors);
    validate_term_arena(
        rule,
        &arena.variables,
        &arena.terms,
        validation.sorts,
        validation.constructors,
        validation.limits,
        errors,
    );
    validate_limit(
        "premise nodes",
        arena.premises.len(),
        validation.limits.max_premise_nodes,
        errors,
    );
    let Some(left_node) = term_node(rule, &arena.terms, left, errors) else {
        return;
    };
    let Some(right_node) = term_node(rule, &arena.terms, right, errors) else {
        return;
    };
    if left_node.sort != right_node.sort {
        errors.push(TheoryValidationError::RootSortMismatch {
            rule: rule.to_string(),
            left: left_node.sort.clone(),
            right: right_node.sort.clone(),
        });
    }
    let mut term_roots = vec![left, right];
    if let Some((grade_term, expected_sort)) = grade {
        if let Some(grade_node) = term_node(rule, &arena.terms, grade_term, errors) {
            if grade_node.sort != expected_sort {
                errors.push(TheoryValidationError::SortMismatch {
                    owner: format!("rewrite `{rule}` resource grade"),
                    expected: expected_sort.to_string(),
                    actual: grade_node.sort.clone(),
                });
            }
            term_roots.push(grade_term);
        }
    }
    for premise in &arena.premises {
        if let TheoryPremiseFormV1::Judgment(atom) = &premise.form {
            term_roots.extend(atom.terms.iter().copied());
        }
    }
    validate_comprehension_placement(rule, &arena.terms, &term_roots, errors);
    let comprehension_bound_occurrences = validate_comprehension_scope(
        rule,
        &arena.variables,
        &arena.terms,
        &term_roots,
        validation.limits,
        errors,
    );
    let left_occurrences =
        variable_occurrences(left, &arena.terms, &comprehension_bound_occurrences);
    let right_occurrences =
        variable_occurrences(right, &arena.terms, &comprehension_bound_occurrences);
    let mut available: BTreeSet<_> = left_occurrences.keys().copied().collect();
    for (variable, count) in &left_occurrences {
        let Some(declaration) = arena.variables.get(variable.0 as usize) else {
            continue;
        };
        match declaration.role {
            TheoryVariableRoleV1::Input => {},
            TheoryVariableRoleV1::Binder | TheoryVariableRoleV1::Remainder if *count == 1 => {},
            TheoryVariableRoleV1::Binder | TheoryVariableRoleV1::Remainder => {
                errors.push(TheoryValidationError::NonLinearVariable {
                    rule: rule.to_string(),
                    variable: declaration.name.clone(),
                });
            },
            TheoryVariableRoleV1::Derived | TheoryVariableRoleV1::Quantified => {
                errors.push(TheoryValidationError::InvalidVariableRole {
                    rule: rule.to_string(),
                    variable: declaration.name.clone(),
                    expected: "an input, binder, or remainder variable on the left side",
                });
            },
        }
    }
    let mut previous_root = None;
    let mut premise_uses = vec![0u8; arena.premises.len()];
    let premise_validation = PremiseValidationContext {
        rule,
        allow_transition,
        arena,
        sorts: validation.sorts,
        judgments: validation.judgments,
        comprehension_bound_occurrences: &comprehension_bound_occurrences,
    };
    for premise_root in &arena.premise_roots {
        if previous_root.is_some_and(|previous| previous >= premise_root.0) {
            errors.push(TheoryValidationError::NonTopologicalPremiseReference {
                owner: premise_root.0,
                target: previous_root.unwrap_or(premise_root.0),
            });
        }
        previous_root = Some(premise_root.0);
        if arena.premises.get(premise_root.0 as usize).is_none() {
            errors.push(TheoryValidationError::UnknownPremise(premise_root.0));
            continue;
        }
        validate_premise_dependencies(
            premise_root.0 as usize,
            &premise_validation,
            &mut available,
            &mut premise_uses,
            errors,
        );
    }
    for (index, uses) in premise_uses.into_iter().enumerate() {
        if uses == 0 {
            errors.push(TheoryValidationError::UnreachablePremise(index as u32));
        }
    }
    let grade_occurrences = grade.map(|(grade_term, _)| {
        variable_occurrences(grade_term, &arena.terms, &comprehension_bound_occurrences)
    });
    for variable in right_occurrences.keys().chain(
        grade_occurrences
            .iter()
            .flat_map(|occurrences| occurrences.keys()),
    ) {
        if !available.contains(variable) {
            let name = arena
                .variables
                .get(variable.0 as usize)
                .map(|value| value.name.clone())
                .unwrap_or_else(|| format!("#{}", variable.0));
            errors.push(TheoryValidationError::UnboundVariable {
                rule: rule.to_string(),
                variable: name,
            });
        }
    }
}

fn validate_variables(
    rule: &str,
    variables: &[TheoryVariableV1],
    sorts: &BTreeMap<&str, &TheorySortV1>,
    limits: TheoryLimitsV1,
    errors: &mut Vec<TheoryValidationError>,
) {
    validate_limit("rule variables", variables.len(), limits.max_rule_variables, errors);
    let mut names = BTreeSet::new();
    let mut next_context_index = 0u32;
    let mut scope_references = 0usize;
    for (index, variable) in variables.iter().enumerate() {
        if let Some(position) = variable.context_index {
            if position != next_context_index || position as usize != index {
                errors.push(TheoryValidationError::InvalidVariableContext {
                    rule: rule.to_string(),
                    variable: variable.name.clone(),
                    reason: "context positions must be dense and retain declaration order",
                });
            }
            next_context_index = next_context_index.saturating_add(1);
        }
        if variable.local_binder
            && (variable.role != TheoryVariableRoleV1::Binder
                || variable.context_index.is_some()
                || !matches!(
                    variable.binding_role,
                    crate::rewrite_family::binding_roles::BindingRole::OrdinaryValue
                ))
        {
            errors.push(TheoryValidationError::InvalidVariableContext {
                rule: rule.to_string(),
                variable: variable.name.clone(),
                reason: "a local abstraction binder must be an inferred ordinary binder",
            });
        }
        if let crate::rewrite_family::binding_roles::BindingRole::EndpointFamily {
            graph: Some(graph),
        } = &variable.binding_role
        {
            if !sorts
                .get(graph.as_str())
                .is_some_and(|sort| matches!(sort.kind, TheorySortKindV1::RewriteGraph { .. }))
            {
                errors.push(TheoryValidationError::InvalidVariableContext {
                    rule: rule.to_string(),
                    variable: variable.name.clone(),
                    reason: "an endpoint family must reference a declared rewrite graph",
                });
            }
        }
        scope_references = scope_references.saturating_add(variable.dependency_scope.len());
        if variable.id.0 != index as u32 {
            errors.push(TheoryValidationError::NonDenseId {
                kind: "theory variable",
                expected: index as u32,
                actual: variable.id.0,
            });
        }
        if variable.name.is_empty() || !names.insert(variable.name.as_str()) {
            errors.push(TheoryValidationError::DuplicateName {
                kind: "rule variable",
                name: format!("{rule}::{}", variable.name),
            });
        }
        require_declared_sort(&variable.sort, sorts, errors);
    }
    validate_limit("variable dependency references", scope_references, limits.max_steps, errors);
}

fn validate_term_arena(
    owner: &str,
    variables: &[TheoryVariableV1],
    terms: &[TheoryTermNodeV1],
    sorts: &BTreeMap<&str, &TheorySortV1>,
    constructors: &BTreeMap<&str, &TheoryConstructorV1>,
    limits: TheoryLimitsV1,
    errors: &mut Vec<TheoryValidationError>,
) {
    validate_limit("term nodes", terms.len(), limits.max_term_nodes, errors);
    for (index, node) in terms.iter().enumerate() {
        require_declared_sort(&node.sort, sorts, errors);
        match &node.form {
            TheoryTermFormV1::Variable(variable) => {
                if let Some(declaration) = variables.get(variable.0 as usize) {
                    require_equal_sort(owner, &declaration.sort, &node.sort, errors);
                } else {
                    errors.push(TheoryValidationError::UnknownVariable(variable.0));
                }
            },
            TheoryTermFormV1::Constructor { constructor, arguments } => {
                let Some(declaration) = constructors.get(constructor.as_str()) else {
                    errors.push(TheoryValidationError::UnknownReference {
                        kind: "constructor",
                        name: constructor.clone(),
                    });
                    continue;
                };
                if arguments.len() != declaration.domain.len() {
                    errors.push(TheoryValidationError::ArityMismatch {
                        constructor: constructor.clone(),
                        expected: declaration.domain.len(),
                        actual: arguments.len(),
                    });
                }
                for (argument, expected) in arguments.iter().zip(&declaration.domain) {
                    if let Some(child) = prior_term(owner, terms, index, *argument, errors) {
                        require_equal_sort(owner, expected, &child.sort, errors);
                    }
                }
                require_equal_sort(owner, &declaration.codomain, &node.sort, errors);
            },
            TheoryTermFormV1::Abstraction { binder, body } => {
                let Some(variable) = variables.get(binder.0 as usize) else {
                    errors.push(TheoryValidationError::UnknownVariable(binder.0));
                    continue;
                };
                if variable.role != TheoryVariableRoleV1::Binder {
                    errors.push(TheoryValidationError::InvalidVariableRole {
                        rule: owner.to_string(),
                        variable: variable.name.clone(),
                        expected: "Binder",
                    });
                }
                let Some(body_node) = prior_term(owner, terms, index, *body, errors) else {
                    continue;
                };
                match sorts.get(node.sort.as_str()).map(|sort| &sort.kind) {
                    Some(TheorySortKindV1::Function { domain, codomain, .. }) => {
                        require_equal_sort(owner, domain, &variable.sort, errors);
                        require_equal_sort(owner, codomain, &body_node.sort, errors);
                    },
                    _ => errors.push(TheoryValidationError::UnknownReference {
                        kind: "function sort",
                        name: node.sort.clone(),
                    }),
                }
            },
            TheoryTermFormV1::Substitution { abstraction, argument } => {
                let abstraction = prior_term(owner, terms, index, *abstraction, errors);
                let argument = prior_term(owner, terms, index, *argument, errors);
                if let (Some(abstraction), Some(argument)) = (abstraction, argument) {
                    match sorts.get(abstraction.sort.as_str()).map(|sort| &sort.kind) {
                        Some(TheorySortKindV1::Function { domain, codomain, .. }) => {
                            require_equal_sort(owner, domain, &argument.sort, errors);
                            require_equal_sort(owner, codomain, &node.sort, errors);
                        },
                        _ => errors.push(TheoryValidationError::UnknownReference {
                            kind: "substitution function sort",
                            name: abstraction.sort.clone(),
                        }),
                    }
                }
            },
            TheoryTermFormV1::Collection { elements, remainder, pathmap_mode } => {
                let collection_sort =
                    sorts
                        .get(node.sort.as_str())
                        .and_then(|sort| match &sort.kind {
                            TheorySortKindV1::Collection { kind, key, element } => {
                                Some((kind, key, element))
                            },
                            _ => None,
                        });
                let element_sort = match collection_sort {
                    Some((kind, key, element)) => match kind {
                        CollectionKind::List
                        | CollectionKind::Bag
                        | CollectionKind::Set
                        | CollectionKind::Map => {
                            if pathmap_mode.is_some() {
                                errors.push(TheoryValidationError::InvalidPathMapMode {
                                    owner: owner.to_string(),
                                    reason:
                                        "only a PathMap collection may carry PathMap mode evidence",
                                });
                            }
                            Some(element.as_str())
                        },
                        CollectionKind::PathMap => match pathmap_mode {
                            Some(PathMapModeV1::NeutralEmpty) => {
                                if !elements.is_empty() || remainder.is_some() {
                                    errors.push(TheoryValidationError::InvalidPathMapMode {
                                        owner: owner.to_string(),
                                        reason: "neutral-empty PathMap terms cannot contain entries or a remainder",
                                    });
                                }
                                None
                            },
                            Some(PathMapModeV1::Set) => match key.as_deref() {
                                Some(key) => Some(key),
                                None => {
                                    errors.push(
                                        TheoryValidationError::InvalidCollectionSignature {
                                            sort: node.sort.clone(),
                                            reason: "set-mode PathMap terms require a declared key sort",
                                        },
                                    );
                                    None
                                },
                            },
                            Some(PathMapModeV1::Map) => Some(element.as_str()),
                            None => {
                                if !elements.is_empty() || remainder.is_none() {
                                    errors.push(TheoryValidationError::InvalidPathMapMode {
                                        owner: owner.to_string(),
                                        reason: "a mode-polymorphic PathMap term must consist solely of one canonical remainder",
                                    });
                                }
                                None
                            },
                        },
                    },
                    None => {
                        errors.push(TheoryValidationError::UnknownReference {
                            kind: "collection sort",
                            name: node.sort.clone(),
                        });
                        None
                    },
                };
                if let Some(element_sort) = element_sort {
                    for element in elements {
                        if let Some(child) = prior_term(owner, terms, index, *element, errors) {
                            // A rule-only comprehension is spliced at this
                            // collection boundary, so its result has the
                            // enclosing collection sort. Ordinary children
                            // retain the declared element sort.
                            if matches!(child.form, TheoryTermFormV1::Map { .. }) {
                                require_equal_sort(owner, &node.sort, &child.sort, errors);
                            } else {
                                require_equal_sort(owner, element_sort, &child.sort, errors);
                            }
                        }
                    }
                }
                if let Some(remainder) = remainder {
                    if let Some(variable) = variables.get(remainder.0 as usize) {
                        if variable.role != TheoryVariableRoleV1::Remainder {
                            errors.push(TheoryValidationError::InvalidVariableRole {
                                rule: owner.to_string(),
                                variable: variable.name.clone(),
                                expected: "Remainder",
                            });
                        }
                        require_equal_sort(owner, &node.sort, &variable.sort, errors);
                    } else {
                        errors.push(TheoryValidationError::UnknownVariable(remainder.0));
                    }
                }
            },
            TheoryTermFormV1::Map { sources, parameters, body } => {
                let resolved_sources = sources
                    .iter()
                    .filter_map(|source| prior_term(owner, terms, index, *source, errors))
                    .collect::<Vec<_>>();
                let body = prior_term(owner, terms, index, *body, errors);
                if sources.is_empty() {
                    errors.push(TheoryValidationError::BindingArityMismatch {
                        owner: owner.to_string(),
                        expected: 1,
                        actual: 0,
                    });
                }
                for parameter in parameters {
                    match variables.get(parameter.0 as usize) {
                        None => errors.push(TheoryValidationError::UnknownVariable(parameter.0)),
                        Some(variable) if variable.role != TheoryVariableRoleV1::Binder => {
                            errors.push(TheoryValidationError::InvalidVariableRole {
                                rule: owner.to_string(),
                                variable: variable.name.clone(),
                                expected: "Binder",
                            });
                        },
                        Some(_) => {},
                    }
                }
                if resolved_sources.len() != sources.len() {
                    continue;
                }
                let Some(body) = body else {
                    continue;
                };
                let Some(TheorySortKindV1::Collection {
                    kind: _target_kind,
                    element: target_element,
                    ..
                }) = sorts.get(node.sort.as_str()).map(|sort| &sort.kind)
                else {
                    errors.push(TheoryValidationError::UnknownReference {
                        kind: "collection sort",
                        name: node.sort.clone(),
                    });
                    continue;
                };
                require_equal_sort(owner, target_element, &body.sort, errors);

                let mut source_elements = Vec::with_capacity(resolved_sources.len());
                for source in &resolved_sources {
                    match sorts.get(source.sort.as_str()).map(|sort| &sort.kind) {
                        Some(TheorySortKindV1::Collection { kind, element, .. }) => {
                            if resolved_sources.len() > 1 && *kind != CollectionKind::List {
                                errors.push(TheoryValidationError::SortMismatch {
                                    owner: owner.to_string(),
                                    expected: "ordered List source for exact zip".to_string(),
                                    actual: format!("{kind:?} source"),
                                });
                            }
                            source_elements.push(element.as_str());
                        },
                        _ => errors.push(TheoryValidationError::UnknownReference {
                            kind: "collection sort",
                            name: source.sort.clone(),
                        }),
                    }
                }
                let expected_parameters = if source_elements.len() == 1 {
                    match sorts.get(source_elements[0]).map(|sort| &sort.kind) {
                        Some(TheorySortKindV1::Product { factors }) => {
                            factors.iter().map(String::as_str).collect::<Vec<_>>()
                        },
                        _ => source_elements,
                    }
                } else {
                    source_elements
                };
                if parameters.len() != expected_parameters.len() {
                    errors.push(TheoryValidationError::BindingArityMismatch {
                        owner: owner.to_string(),
                        expected: expected_parameters.len(),
                        actual: parameters.len(),
                    });
                }
                for (parameter, expected) in parameters.iter().zip(expected_parameters) {
                    if let Some(variable) = variables.get(parameter.0 as usize) {
                        require_equal_sort(owner, expected, &variable.sort, errors);
                    }
                }
            },
            TheoryTermFormV1::Product { factors } => {
                let resolved_factors = factors
                    .iter()
                    .filter_map(|factor| prior_term(owner, terms, index, *factor, errors))
                    .collect::<Vec<_>>();
                match sorts.get(node.sort.as_str()).map(|sort| &sort.kind) {
                    Some(TheorySortKindV1::Product { factors: expected }) => {
                        if factors.len() != expected.len() {
                            errors.push(TheoryValidationError::BindingArityMismatch {
                                owner: owner.to_string(),
                                expected: expected.len(),
                                actual: factors.len(),
                            });
                        }
                        for (factor, expected) in resolved_factors.iter().zip(expected) {
                            require_equal_sort(owner, expected, &factor.sort, errors);
                        }
                    },
                    _ => errors.push(TheoryValidationError::UnknownReference {
                        kind: "product sort",
                        name: node.sort.clone(),
                    }),
                }
            },
            TheoryTermFormV1::Literal(literal) => {
                if !crate::is_canonical_theory_literal(literal) {
                    errors.push(TheoryValidationError::InvalidLiteral { owner: owner.to_string() });
                }
                let actual = literal_kind(literal);
                let expected = sorts
                    .get(node.sort.as_str())
                    .and_then(|sort| match &sort.kind {
                        TheorySortKindV1::Syntax { literal } => literal.as_ref(),
                        _ => None,
                    });
                if expected != Some(actual) {
                    errors.push(TheoryValidationError::SortMismatch {
                        owner: owner.to_string(),
                        expected: format!("{expected:?}"),
                        actual: format!("{actual:?}"),
                    });
                }
            },
        }
    }
}

fn validate_judgment_rule(
    owner: &JudgmentDeclV1,
    rule: &JudgmentRuleV1,
    sorts: &BTreeMap<&str, &TheorySortV1>,
    constructors: &BTreeMap<&str, &TheoryConstructorV1>,
    judgments: &BTreeMap<&str, &JudgmentDeclV1>,
    limits: TheoryLimitsV1,
    errors: &mut Vec<TheoryValidationError>,
) {
    let name = format!("{}::{}", owner.name, rule.name);
    if rule.conclusion.judgment != owner.name {
        errors.push(TheoryValidationError::JudgmentOwnerMismatch {
            rule: name.clone(),
            expected: owner.name.clone(),
            actual: rule.conclusion.judgment.clone(),
        });
    }
    validate_variables(&name, &rule.variables, sorts, limits, errors);
    validate_term_arena(&name, &rule.variables, &rule.terms, sorts, constructors, limits, errors);
    let term_roots = rule
        .premises
        .iter()
        .chain(std::iter::once(&rule.conclusion))
        .flat_map(|atom| atom.terms.iter().copied())
        .collect::<Vec<_>>();
    validate_comprehension_placement(&name, &rule.terms, &term_roots, errors);
    validate_comprehension_scope(&name, &rule.variables, &rule.terms, &term_roots, limits, errors);
    for atom in rule
        .premises
        .iter()
        .chain(std::iter::once(&rule.conclusion))
    {
        validate_judgment_atom(&name, atom, &rule.terms, judgments, errors);
    }
}

fn validate_comprehension_placement(
    rule: &str,
    terms: &[TheoryTermNodeV1],
    roots: &[TheoryTermId],
    errors: &mut Vec<TheoryValidationError>,
) {
    let mut invalid = BTreeSet::new();
    let mut reject_map = |term: TheoryTermId| {
        if terms
            .get(term.0 as usize)
            .is_some_and(|node| matches!(node.form, TheoryTermFormV1::Map { .. }))
        {
            invalid.insert(term.0);
        }
    };
    for root in roots {
        reject_map(*root);
    }
    for node in terms {
        match &node.form {
            TheoryTermFormV1::Variable(_)
            | TheoryTermFormV1::Collection { .. }
            | TheoryTermFormV1::Literal(_) => {},
            TheoryTermFormV1::Constructor { arguments, .. } => {
                for argument in arguments {
                    reject_map(*argument);
                }
            },
            TheoryTermFormV1::Abstraction { body, .. } => reject_map(*body),
            TheoryTermFormV1::Substitution { abstraction, argument } => {
                reject_map(*abstraction);
                reject_map(*argument);
            },
            TheoryTermFormV1::Map { sources, body, .. } => {
                for source in sources {
                    reject_map(*source);
                }
                reject_map(*body);
            },
            TheoryTermFormV1::Product { factors } => {
                for factor in factors {
                    reject_map(*factor);
                }
            },
        }
    }
    errors.extend(invalid.into_iter().map(|term| {
        TheoryValidationError::InvalidComprehensionPlacement { rule: rule.to_string(), term }
    }));
}

/// Persistent lexical frames for the sparse quotient of body-edge
/// dominance. Frame zero is the empty context. Every non-empty
/// comprehension binder group contributes one frame, so the table is bounded
/// by the already checked rule-variable count rather than the term count.
struct ComprehensionScopeFrames {
    depth: Vec<usize>,
    ancestors: Vec<Vec<usize>>,
}

impl ComprehensionScopeFrames {
    fn new(max_frames: usize) -> Self {
        let levels = (usize::BITS - max_frames.max(1).leading_zeros()).max(1) as usize;
        Self {
            depth: vec![0],
            ancestors: (0..levels).map(|_| vec![0]).collect(),
        }
    }

    fn push(&mut self, parent: usize) -> usize {
        let frame = self.depth.len();
        self.depth.push(self.depth[parent].saturating_add(1));
        self.ancestors[0].push(parent);
        for level in 1..self.ancestors.len() {
            let half = self.ancestors[level - 1][frame];
            let ancestor = self.ancestors[level - 1][half];
            self.ancestors[level].push(ancestor);
        }
        frame
    }

    fn lift(&self, mut frame: usize, distance: usize) -> usize {
        for (level, ancestors) in self.ancestors.iter().enumerate() {
            if distance & (1usize << level) != 0 {
                frame = ancestors[frame];
            }
        }
        frame
    }

    /// Greatest common lexical prefix, represented by lowest common ancestor
    /// in the persistent frame tree.
    fn meet(&self, mut left: usize, mut right: usize) -> usize {
        if self.depth[left] > self.depth[right] {
            left = self.lift(left, self.depth[left] - self.depth[right]);
        } else if self.depth[right] > self.depth[left] {
            right = self.lift(right, self.depth[right] - self.depth[left]);
        }
        if left == right {
            return left;
        }
        for level in (0..self.ancestors.len()).rev() {
            let left_ancestor = self.ancestors[level][left];
            let right_ancestor = self.ancestors[level][right];
            if left_ancestor != right_ancestor {
                left = left_ancestor;
                right = right_ancestor;
            }
        }
        self.ancestors[0][left]
    }

    fn contains(&self, ancestor: usize, context: usize) -> bool {
        self.depth[ancestor] <= self.depth[context]
            && self.lift(context, self.depth[context] - self.depth[ancestor]) == ancestor
    }
}

fn merge_comprehension_context(
    contexts: &mut [Option<usize>],
    term: TheoryTermId,
    incoming: usize,
    frames: &ComprehensionScopeFrames,
) {
    let Some(context) = contexts.get_mut(term.0 as usize) else {
        return;
    };
    *context = Some(match *context {
        Some(existing) => frames.meet(existing, incoming),
        None => incoming,
    });
}

fn inherit_comprehension_context(
    contexts: &mut [Option<usize>],
    child: TheoryTermId,
    incoming: usize,
    parent_index: usize,
    frames: &ComprehensionScopeFrames,
) {
    if (child.0 as usize) < parent_index {
        merge_comprehension_context(contexts, child, incoming, frames);
    }
}

/// Validate lexical pmap/pzip binders by computing the meet of every context
/// reaching each term in the canonical backward-reference DAG. Sources retain
/// their parent's context; only the body edge creates the simultaneous binder
/// frame. A variable occurrence is bound exactly when its owner's frame
/// dominates every path to that occurrence.
fn validate_comprehension_scope(
    rule: &str,
    variables: &[TheoryVariableV1],
    terms: &[TheoryTermNodeV1],
    roots: &[TheoryTermId],
    limits: TheoryLimitsV1,
    errors: &mut Vec<TheoryValidationError>,
) -> Vec<bool> {
    const INVALID_OWNER: usize = usize::MAX;

    let mut reference_count = roots.len();
    let mut abstraction_binders = BTreeSet::new();
    for node in terms {
        reference_count = reference_count.saturating_add(match &node.form {
            TheoryTermFormV1::Variable(_) | TheoryTermFormV1::Literal(_) => 0,
            TheoryTermFormV1::Constructor { arguments, .. } => arguments.len(),
            TheoryTermFormV1::Abstraction { binder, .. } => {
                abstraction_binders.insert(*binder);
                1
            },
            TheoryTermFormV1::Substitution { .. } => 2,
            TheoryTermFormV1::Collection { elements, .. } => elements.len(),
            TheoryTermFormV1::Map { sources, .. } => sources.len().saturating_add(1),
            TheoryTermFormV1::Product { factors } => factors.len(),
        });
    }
    if reference_count > limits.max_steps as usize {
        errors.push(TheoryValidationError::LimitExceeded {
            kind: "comprehension-scope term references",
            actual: reference_count,
            limit: limits.max_steps,
        });
        return vec![false; terms.len()];
    }

    // A canonical variable ID has at most one map owner. Keeping invalid
    // ownership unassigned ensures later occurrence accounting fails closed.
    let mut parameter_owner = vec![None; variables.len()];
    for (term_index, node) in terms.iter().enumerate() {
        let TheoryTermFormV1::Map { parameters, .. } = &node.form else {
            continue;
        };
        for parameter in parameters {
            let Some(owner) = parameter_owner.get_mut(parameter.0 as usize) else {
                continue;
            };
            let variable_name = variables
                .get(parameter.0 as usize)
                .map(|variable| variable.name.clone())
                .unwrap_or_else(|| format!("#{}", parameter.0));
            if abstraction_binders.contains(parameter) {
                errors.push(TheoryValidationError::InvalidComprehensionBinder {
                    rule: rule.to_string(),
                    variable: variable_name,
                    term: term_index as u32,
                    reason: "a map parameter cannot also bind an abstraction",
                });
                *owner = Some(INVALID_OWNER);
            } else if owner.is_some() {
                errors.push(TheoryValidationError::InvalidComprehensionBinder {
                    rule: rule.to_string(),
                    variable: variable_name,
                    term: term_index as u32,
                    reason: "a map parameter must have exactly one lexical owner",
                });
                *owner = Some(INVALID_OWNER);
            } else {
                *owner = Some(term_index);
            }
        }
    }

    for (index, variable) in variables.iter().enumerate() {
        let mut seen = BTreeSet::new();
        for binder in &variable.dependency_scope {
            if binder.0 as usize >= index
                || !seen.insert(*binder)
                || !abstraction_binders.contains(binder)
                || !variables
                    .get(binder.0 as usize)
                    .is_some_and(|row| row.role == TheoryVariableRoleV1::Binder)
            {
                errors.push(TheoryValidationError::InvalidVariableContext {
                    rule: rule.to_string(),
                    variable: variable.name.clone(),
                    reason: "dependency scopes must retain distinct prior nominal binder slots",
                });
                break;
            }
        }
    }
    for (index, node) in terms.iter().enumerate() {
        let TheoryTermFormV1::Abstraction { binder, .. } = node.form else {
            continue;
        };
        let Some(variable) = variables
            .get(binder.0 as usize)
            .filter(|row| row.local_binder)
        else {
            continue;
        };
        let owner = &mut parameter_owner[binder.0 as usize];
        if owner.is_some() {
            *owner = Some(INVALID_OWNER);
            errors.push(TheoryValidationError::InvalidVariableContext {
                rule: rule.to_string(),
                variable: variable.name.clone(),
                reason: "a local binder must have exactly one abstraction owner",
            });
        } else {
            *owner = Some(index);
        }
    }
    for variable in variables.iter().filter(|row| row.local_binder) {
        if parameter_owner
            .get(variable.id.0 as usize)
            .copied()
            .flatten()
            .is_none()
        {
            errors.push(TheoryValidationError::InvalidVariableContext {
                rule: rule.to_string(),
                variable: variable.name.clone(),
                reason: "a local binder requires an abstraction owner",
            });
        }
    }
    let mut bound_occurrences = vec![false; terms.len()];
    let mut contexts = vec![None; terms.len()];
    let mut frames = ComprehensionScopeFrames::new(variables.len().saturating_add(1));
    let mut owner_frames = vec![None; variables.len()];
    for root in roots {
        merge_comprehension_context(&mut contexts, *root, 0, &frames);
    }

    for index in (0..terms.len()).rev() {
        let Some(parent_context) = contexts[index] else {
            errors.push(TheoryValidationError::UnreachableTerm {
                rule: rule.to_string(),
                term: index as u32,
            });
            continue;
        };
        match &terms[index].form {
            TheoryTermFormV1::Variable(_) | TheoryTermFormV1::Literal(_) => {},
            TheoryTermFormV1::Constructor { arguments, .. } => {
                for child in arguments {
                    inherit_comprehension_context(
                        &mut contexts,
                        *child,
                        parent_context,
                        index,
                        &frames,
                    );
                }
            },
            TheoryTermFormV1::Abstraction { binder, body } => {
                let body_context =
                    if parameter_owner.get(binder.0 as usize).copied().flatten() == Some(index) {
                        let frame = frames.push(parent_context);
                        owner_frames[binder.0 as usize] = Some(frame);
                        bound_occurrences[index] = true;
                        frame
                    } else {
                        parent_context
                    };
                inherit_comprehension_context(&mut contexts, *body, body_context, index, &frames);
            },
            TheoryTermFormV1::Substitution { abstraction, argument } => {
                inherit_comprehension_context(
                    &mut contexts,
                    *abstraction,
                    parent_context,
                    index,
                    &frames,
                );
                inherit_comprehension_context(
                    &mut contexts,
                    *argument,
                    parent_context,
                    index,
                    &frames,
                );
            },
            TheoryTermFormV1::Collection { elements, .. } => {
                for child in elements {
                    inherit_comprehension_context(
                        &mut contexts,
                        *child,
                        parent_context,
                        index,
                        &frames,
                    );
                }
            },
            TheoryTermFormV1::Map { sources, parameters, body } => {
                for source in sources {
                    inherit_comprehension_context(
                        &mut contexts,
                        *source,
                        parent_context,
                        index,
                        &frames,
                    );
                }
                let owns_parameter = parameters.iter().any(|parameter| {
                    parameter_owner.get(parameter.0 as usize).copied().flatten() == Some(index)
                });
                let body_context = if owns_parameter {
                    let frame = frames.push(parent_context);
                    for parameter in parameters {
                        if parameter_owner.get(parameter.0 as usize).copied().flatten()
                            == Some(index)
                        {
                            owner_frames[parameter.0 as usize] = Some(frame);
                        }
                    }
                    frame
                } else {
                    parent_context
                };
                inherit_comprehension_context(&mut contexts, *body, body_context, index, &frames);
            },
            TheoryTermFormV1::Product { factors } => {
                for child in factors {
                    inherit_comprehension_context(
                        &mut contexts,
                        *child,
                        parent_context,
                        index,
                        &frames,
                    );
                }
            },
        }
    }

    for (index, node) in terms.iter().enumerate() {
        let TheoryTermFormV1::Variable(variable) = node.form else {
            continue;
        };
        let Some(owner) = parameter_owner.get(variable.0 as usize).copied().flatten() else {
            continue;
        };
        if owner == INVALID_OWNER {
            continue;
        }
        let Some(owner_frame) = owner_frames.get(variable.0 as usize).copied().flatten() else {
            continue;
        };
        let in_scope = contexts[index].is_some_and(|context| frames.contains(owner_frame, context));
        if in_scope {
            bound_occurrences[index] = true;
        } else {
            let variable_name = variables
                .get(variable.0 as usize)
                .map(|value| value.name.clone())
                .unwrap_or_else(|| format!("#{}", variable.0));
            if variables[variable.0 as usize].local_binder {
                errors.push(TheoryValidationError::InvalidVariableContext {
                    rule: rule.to_string(), variable: variable_name,
                    reason: "the occurrence is reachable without traversing its owning abstraction body edge",
                });
            } else {
                errors.push(TheoryValidationError::InvalidComprehensionBinder {
                    rule: rule.to_string(),
                    variable: variable_name,
                    term: index as u32,
                    reason:
                        "the occurrence is reachable without traversing its owning map body edge",
                });
            }
        }
    }
    bound_occurrences
}

fn validate_judgment_atom(
    owner: &str,
    atom: &JudgmentAtomV1,
    terms: &[TheoryTermNodeV1],
    judgments: &BTreeMap<&str, &JudgmentDeclV1>,
    errors: &mut Vec<TheoryValidationError>,
) {
    let Some(judgment) = judgments.get(atom.judgment.as_str()) else {
        errors.push(TheoryValidationError::UnknownReference {
            kind: "judgment",
            name: atom.judgment.clone(),
        });
        return;
    };
    if atom.terms.len() != judgment.arguments.len() {
        errors.push(TheoryValidationError::ArityMismatch {
            constructor: atom.judgment.clone(),
            expected: judgment.arguments.len(),
            actual: atom.terms.len(),
        });
    }
    for (term, expected) in atom.terms.iter().zip(&judgment.arguments) {
        if let Some(node) = term_node(owner, terms, *term, errors) {
            require_equal_sort(owner, expected, &node.sort, errors);
        }
    }
}

fn validate_premise_dependencies(
    root: usize,
    validation: &PremiseValidationContext<'_>,
    available: &mut BTreeSet<TheoryVariableId>,
    premise_uses: &mut [u8],
    errors: &mut Vec<TheoryValidationError>,
) {
    let require_available = |variable: TheoryVariableId,
                             available: &BTreeSet<TheoryVariableId>,
                             errors: &mut Vec<TheoryValidationError>| {
        if !available.contains(&variable) {
            let name = validation
                .arena
                .variables
                .get(variable.0 as usize)
                .map(|value| value.name.clone())
                .unwrap_or_else(|| format!("#{}", variable.0));
            errors.push(TheoryValidationError::PremiseDependency {
                rule: validation.rule.to_string(),
                variable: name,
            });
        }
    };
    let mut work = vec![(root, available.clone(), true)];
    while let Some((index, mut scope, is_root)) = work.pop() {
        let Some(premise) = validation.arena.premises.get(index) else {
            errors.push(TheoryValidationError::UnknownPremise(index as u32));
            continue;
        };
        if let Some(uses) = premise_uses.get_mut(index) {
            *uses = uses.saturating_add(1);
            if *uses > 1 {
                errors.push(TheoryValidationError::SharedPremise(index as u32));
            }
        }
        match &premise.form {
            TheoryPremiseFormV1::Freshness { variable, target, .. } => {
                require_available(*variable, &scope, errors);
                require_available(*target, &scope, errors);
            },
            TheoryPremiseFormV1::Transition { source, target } => {
                if !validation.allow_transition {
                    errors.push(TheoryValidationError::TransitionInEquation(
                        validation.rule.to_string(),
                    ));
                }
                require_available(*source, &scope, errors);
                if scope.contains(target) {
                    let name = validation
                        .arena
                        .variables
                        .get(target.0 as usize)
                        .map(|value| value.name.clone())
                        .unwrap_or_else(|| format!("#{}", target.0));
                    errors.push(TheoryValidationError::PremiseDependency {
                        rule: validation.rule.to_string(),
                        variable: name,
                    });
                }
                if let Some(variable) = validation.arena.variables.get(target.0 as usize) {
                    if variable.role != TheoryVariableRoleV1::Derived {
                        errors.push(TheoryValidationError::InvalidVariableRole {
                            rule: validation.rule.to_string(),
                            variable: variable.name.clone(),
                            expected: "Derived",
                        });
                    }
                    if let Some(source) = validation.arena.variables.get(source.0 as usize) {
                        require_equal_sort(validation.rule, &source.sort, &variable.sort, errors);
                    }
                } else {
                    errors.push(TheoryValidationError::UnknownVariable(target.0));
                }
                if is_root {
                    available.insert(*target);
                }
            },
            TheoryPremiseFormV1::Judgment(atom) => {
                validate_judgment_atom(
                    validation.rule,
                    atom,
                    &validation.arena.terms,
                    validation.judgments,
                    errors,
                );
                for variable in atom.terms.iter().flat_map(|term| {
                    variable_occurrences(
                        *term,
                        &validation.arena.terms,
                        validation.comprehension_bound_occurrences,
                    )
                    .into_keys()
                }) {
                    require_available(variable, &scope, errors);
                }
            },
            TheoryPremiseFormV1::ForAll { collection, parameter, body } => {
                require_available(*collection, &scope, errors);
                if body.0 as usize >= index {
                    errors.push(TheoryValidationError::NonTopologicalPremiseReference {
                        owner: index as u32,
                        target: body.0,
                    });
                }
                if let Some(parameter_decl) = validation.arena.variables.get(parameter.0 as usize) {
                    if parameter_decl.role != TheoryVariableRoleV1::Quantified {
                        errors.push(TheoryValidationError::InvalidVariableRole {
                            rule: validation.rule.to_string(),
                            variable: parameter_decl.name.clone(),
                            expected: "Quantified",
                        });
                    }
                    if let Some(collection_decl) =
                        validation.arena.variables.get(collection.0 as usize)
                    {
                        match validation
                            .sorts
                            .get(collection_decl.sort.as_str())
                            .map(|sort| &sort.kind)
                        {
                            Some(TheorySortKindV1::Collection { element, .. }) => {
                                require_equal_sort(
                                    validation.rule,
                                    element,
                                    &parameter_decl.sort,
                                    errors,
                                );
                            },
                            _ => errors.push(TheoryValidationError::UnknownReference {
                                kind: "forall collection sort",
                                name: collection_decl.sort.clone(),
                            }),
                        }
                    }
                    scope.insert(*parameter);
                } else {
                    errors.push(TheoryValidationError::UnknownVariable(parameter.0));
                }
                if validation.arena.premises.get(body.0 as usize).is_none() {
                    errors.push(TheoryValidationError::UnknownPremise(body.0));
                } else {
                    work.push((body.0 as usize, scope, false));
                }
            },
            TheoryPremiseFormV1::Intrinsic(intrinsic) => {
                intrinsic.for_each_input(|variable| {
                    require_available(variable, &scope, errors);
                });
                let mut outputs = BTreeSet::new();
                intrinsic.for_each_output(|output| {
                    if !outputs.insert(output) {
                        errors.push(TheoryValidationError::InvalidIntrinsic {
                            rule: validation.rule.to_string(),
                            reason: "intrinsic outputs must be distinct",
                        });
                    }
                    if scope.contains(&output) {
                        let name = validation
                            .arena
                            .variables
                            .get(output.0 as usize)
                            .map(|value| value.name.clone())
                            .unwrap_or_else(|| format!("#{}", output.0));
                        errors.push(TheoryValidationError::PremiseDependency {
                            rule: validation.rule.to_string(),
                            variable: name,
                        });
                    }
                    match validation.arena.variables.get(output.0 as usize) {
                        Some(variable) if variable.role != TheoryVariableRoleV1::Derived => {
                            errors.push(TheoryValidationError::InvalidVariableRole {
                                rule: validation.rule.to_string(),
                                variable: variable.name.clone(),
                                expected: "Derived",
                            });
                        },
                        Some(_) => {},
                        None => errors.push(TheoryValidationError::UnknownVariable(output.0)),
                    }
                    if is_root {
                        available.insert(output);
                    }
                });
                validate_intrinsic_sorts(validation, intrinsic, errors);
            },
            TheoryPremiseFormV1::Guard(_) => {},
        }
    }
}

fn validate_intrinsic_sorts(
    validation: &PremiseValidationContext<'_>,
    intrinsic: &TheoryIntrinsicV1,
    errors: &mut Vec<TheoryValidationError>,
) {
    let sort_of = |variable: TheoryVariableId| {
        validation
            .arena
            .variables
            .get(variable.0 as usize)
            .map(|declaration| declaration.sort.clone())
    };
    let require_same = |left: TheoryVariableId,
                        right: TheoryVariableId,
                        errors: &mut Vec<TheoryValidationError>| {
        if let (Some(left), Some(right)) = (sort_of(left), sort_of(right)) {
            require_equal_sort(validation.rule, &left, &right, errors);
        }
    };
    let require_carrier = |variable: TheoryVariableId,
                           expected: TheoryLiteralCarrierV1,
                           errors: &mut Vec<TheoryValidationError>| {
        let Some(sort) = sort_of(variable) else {
            return;
        };
        let actual = validation
            .sorts
            .get(sort.as_str())
            .and_then(|declaration| match &declaration.kind {
                TheorySortKindV1::Syntax { literal } => literal.clone(),
                _ => None,
            });
        if actual.as_ref() != Some(&expected) {
            errors.push(TheoryValidationError::SortMismatch {
                owner: format!("{} intrinsic variable #{}", validation.rule, variable.0),
                expected: format!("{expected:?} literal sort"),
                actual: format!("{actual:?}"),
            });
        }
    };
    let string = TheoryLiteralCarrierV1::String;
    let integer = TheoryLiteralCarrierV1::Integer;
    let boolean = TheoryLiteralCarrierV1::Boolean;
    match intrinsic {
        TheoryIntrinsicV1::ExactTermEq { left, right, output } => {
            require_same(*left, *right, errors);
            require_carrier(*output, boolean, errors);
        },
        TheoryIntrinsicV1::Utf8AtEnd { text, cursor, output } => {
            require_carrier(*text, string, errors);
            require_carrier(*cursor, integer, errors);
            require_carrier(*output, boolean, errors);
        },
        TheoryIntrinsicV1::Utf8ScalarAt { text, cursor, scalar, next_cursor } => {
            require_carrier(*text, string.clone(), errors);
            require_carrier(*cursor, integer.clone(), errors);
            require_carrier(*scalar, string, errors);
            require_carrier(*next_cursor, integer, errors);
        },
        TheoryIntrinsicV1::Utf8Slice { text, start, end, output } => {
            require_carrier(*text, string.clone(), errors);
            require_carrier(*start, integer.clone(), errors);
            require_carrier(*end, integer, errors);
            require_carrier(*output, string, errors);
        },
        TheoryIntrinsicV1::CheckedNatAdd { left, right, output } => {
            require_carrier(*left, integer.clone(), errors);
            require_carrier(*right, integer.clone(), errors);
            require_carrier(*output, integer, errors);
        },
        TheoryIntrinsicV1::Utf8ConcatMany { pieces, output } => {
            require_carrier(*output, string.clone(), errors);
            let Some(pieces_sort) = sort_of(*pieces) else {
                return;
            };
            match validation
                .sorts
                .get(pieces_sort.as_str())
                .map(|sort| &sort.kind)
            {
                Some(TheorySortKindV1::Collection {
                    kind: CollectionKind::List,
                    key: None,
                    element,
                }) => {
                    let element_carrier =
                        validation
                            .sorts
                            .get(element.as_str())
                            .and_then(|declaration| match &declaration.kind {
                                TheorySortKindV1::Syntax { literal } => literal.as_ref(),
                                _ => None,
                            });
                    if element_carrier != Some(&string) {
                        errors.push(TheoryValidationError::InvalidIntrinsic {
                            rule: validation.rule.to_string(),
                            reason: "Utf8ConcatMany requires a list of UTF-8 string literals",
                        });
                    }
                },
                _ => errors.push(TheoryValidationError::InvalidIntrinsic {
                    rule: validation.rule.to_string(),
                    reason: "Utf8ConcatMany requires an ordered list sort",
                }),
            }
        },
    }
}

fn variable_occurrences(
    root: TheoryTermId,
    terms: &[TheoryTermNodeV1],
    comprehension_bound_occurrences: &[bool],
) -> BTreeMap<TheoryVariableId, u8> {
    let mut node_counts = vec![0u8; terms.len()];
    if let Some(count) = node_counts.get_mut(root.0 as usize) {
        *count = 1;
    }
    let mut variables = BTreeMap::new();
    for index in (0..terms.len()).rev() {
        let count = node_counts[index];
        if count == 0 {
            continue;
        }
        let mut add_variable = |variable: TheoryVariableId| {
            let occurrences = variables.entry(variable).or_insert(0u8);
            *occurrences = occurrences.saturating_add(count).min(2);
        };
        let mut add_child = |child: TheoryTermId| {
            if let Some(occurrences) = node_counts.get_mut(child.0 as usize) {
                *occurrences = occurrences.saturating_add(count).min(2);
            }
        };
        match &terms[index].form {
            TheoryTermFormV1::Variable(variable) => {
                if !comprehension_bound_occurrences
                    .get(index)
                    .copied()
                    .unwrap_or(false)
                {
                    add_variable(*variable);
                }
            },
            TheoryTermFormV1::Constructor { arguments, .. } => {
                for child in arguments {
                    add_child(*child);
                }
            },
            TheoryTermFormV1::Abstraction { binder, body } => {
                if !comprehension_bound_occurrences
                    .get(index)
                    .copied()
                    .unwrap_or(false)
                {
                    add_variable(*binder);
                }
                add_child(*body);
            },
            TheoryTermFormV1::Substitution { abstraction, argument } => {
                add_child(*abstraction);
                add_child(*argument);
            },
            TheoryTermFormV1::Collection { elements, remainder, .. } => {
                for child in elements {
                    add_child(*child);
                }
                if let Some(remainder) = remainder {
                    add_variable(*remainder);
                }
            },
            TheoryTermFormV1::Map { sources, parameters, body } => {
                for source in sources {
                    add_child(*source);
                }
                let _ = parameters;
                add_child(*body);
            },
            TheoryTermFormV1::Product { factors } => {
                for factor in factors {
                    add_child(*factor);
                }
            },
            TheoryTermFormV1::Literal(_) => {},
        }
    }
    variables
}

fn prior_term<'a>(
    owner: &str,
    terms: &'a [TheoryTermNodeV1],
    index: usize,
    term: TheoryTermId,
    errors: &mut Vec<TheoryValidationError>,
) -> Option<&'a TheoryTermNodeV1> {
    if term.0 as usize >= index {
        errors.push(TheoryValidationError::NonTopologicalTermReference {
            owner: index as u32,
            target: term.0,
        });
        return None;
    }
    term_node(owner, terms, term, errors)
}

fn term_node<'a>(
    _owner: &str,
    terms: &'a [TheoryTermNodeV1],
    term: TheoryTermId,
    errors: &mut Vec<TheoryValidationError>,
) -> Option<&'a TheoryTermNodeV1> {
    let node = terms.get(term.0 as usize);
    if node.is_none() {
        errors.push(TheoryValidationError::UnknownTerm(term.0));
    }
    node
}

fn require_equal_sort(
    owner: &str,
    expected: &str,
    actual: &str,
    errors: &mut Vec<TheoryValidationError>,
) {
    if expected != actual {
        errors.push(TheoryValidationError::SortMismatch {
            owner: owner.to_string(),
            expected: expected.to_string(),
            actual: actual.to_string(),
        });
    }
}

fn require_declared_sort(
    name: &str,
    sorts: &BTreeMap<&str, &TheorySortV1>,
    errors: &mut Vec<TheoryValidationError>,
) {
    if !sorts.contains_key(name) {
        errors
            .push(TheoryValidationError::UnknownReference { kind: "sort", name: name.to_string() });
    }
}

fn literal_kind(literal: &TheoryLiteralV1) -> &TheoryLiteralCarrierV1 {
    static STRING: TheoryLiteralCarrierV1 = TheoryLiteralCarrierV1::String;
    static BYTES: TheoryLiteralCarrierV1 = TheoryLiteralCarrierV1::Bytes;
    static INTEGER: TheoryLiteralCarrierV1 = TheoryLiteralCarrierV1::Integer;
    static RATIONAL: TheoryLiteralCarrierV1 = TheoryLiteralCarrierV1::Rational;
    static FIXED_POINT: TheoryLiteralCarrierV1 = TheoryLiteralCarrierV1::FixedPoint;
    static FLOAT: TheoryLiteralCarrierV1 = TheoryLiteralCarrierV1::Float;
    static BOOLEAN: TheoryLiteralCarrierV1 = TheoryLiteralCarrierV1::Boolean;
    static UNIT: TheoryLiteralCarrierV1 = TheoryLiteralCarrierV1::Unit;
    match literal {
        TheoryLiteralV1::String(_) => &STRING,
        TheoryLiteralV1::Bytes(_) => &BYTES,
        TheoryLiteralV1::Integer(_) => &INTEGER,
        TheoryLiteralV1::BigInt(_) => &INTEGER,
        TheoryLiteralV1::BigRat { .. } => &RATIONAL,
        TheoryLiteralV1::FixedPoint { .. } => &FIXED_POINT,
        TheoryLiteralV1::FloatBits(_) => &FLOAT,
        TheoryLiteralV1::Boolean(_) => &BOOLEAN,
        TheoryLiteralV1::Unit => &UNIT,
    }
}

fn validate_limit(
    kind: &'static str,
    actual: usize,
    limit: u32,
    errors: &mut Vec<TheoryValidationError>,
) {
    if actual > limit as usize {
        errors.push(TheoryValidationError::LimitExceeded { kind, actual, limit });
    }
}

#[cfg(test)]
mod tests {
    mod context_compilation;
    use super::*;

    #[test]
    fn structural_language_has_separate_stable_commitments() {
        let grammar = GrammarCoreV1::new("Guest");
        let language = LanguageCoreV1::structural(grammar);
        language.validate().expect("structural language is valid");
        assert_eq!(language.theory.profile, TheoryProfileV1::StructuralOnly);
        assert_ne!(language.grammar_fingerprint().unwrap(), language.theory_fingerprint().unwrap());
        assert_eq!(language.fingerprint().unwrap(), language.fingerprint().unwrap());
    }

    #[test]
    fn theory_presence_and_flat_term_topology_fail_closed() {
        let mut theory = TheoryCoreV1::structural();
        theory.profile = TheoryProfileV1::Oslf;
        theory.cost = Some(CostDeclV1 {
            base: "G".into(),
            signature_sort: "Sig".into(),
            stack_sort: "Stack".into(),
            wrapped_sort: "Wrapped".into(),
            located_sort: "Located".into(),
            product: "product".into(),
            unit: "unit".into(),
            rules: vec![],
            grade_rules: vec![],
            eta: "eta".into(),
            mu: "mu".into(),
            map: "map".into(),
            laws: vec![],
        });
        theory.sorts.push(TheorySortV1 {
            name: "Expr".into(),
            kind: TheorySortKindV1::Syntax { literal: None },
        });
        theory.constructors.push(TheoryConstructorV1 {
            name: "Loop".into(),
            domain: vec!["Expr".into()],
            codomain: "Expr".into(),
        });
        theory.equations.push(TheoryEquationV1 {
            name: "BadLoop".into(),
            arena: TheoryRuleArenaV1 {
                variables: Vec::new(),
                terms: vec![TheoryTermNodeV1 {
                    sort: "Expr".into(),
                    form: TheoryTermFormV1::Constructor {
                        constructor: "Loop".into(),
                        arguments: vec![TheoryTermId(0)],
                    },
                }],
                premises: Vec::new(),
                premise_roots: Vec::new(),
            },
            left: TheoryTermId(0),
            right: TheoryTermId(0),
        });
        let errors = LanguageCoreV1 {
            abi: LANGUAGE_CORE_ABI_CURRENT,
            grammar: GrammarCoreV1::new("Guest"),
            theory,
        }
        .validate()
        .expect_err("invalid semantic structure must fail");
        assert!(errors.iter().any(|error| matches!(
            error,
            LanguageCoreValidationError::Theory(TheoryValidationError::CostRequiresContinued)
        )));
        assert!(errors.iter().any(|error| matches!(
            error,
            LanguageCoreValidationError::Theory(
                TheoryValidationError::NonTopologicalTermReference { owner: 0, target: 0 }
            )
        )));
    }

    fn costed_action_theory() -> TheoryCoreV1 {
        let opaque_sort = |name: &str| TheorySortV1 {
            name: name.into(),
            kind: TheorySortKindV1::Opaque { abi: format!("test/{name}/1") },
        };
        let mut theory = TheoryCoreV1::structural();
        theory.profile = TheoryProfileV1::Oslf;
        theory.sorts = [
            "Expr",
            "Sig",
            "AltSig",
            "Stack",
            "Wrapped",
            "Located",
            "Demand",
            "Channel",
            "Datum",
            "Continuation",
        ]
        .into_iter()
        .map(opaque_sort)
        .collect();
        theory.constructors.extend([
            TheoryConstructorV1 {
                name: "SigUnit".into(),
                domain: Vec::new(),
                codomain: "Sig".into(),
            },
            TheoryConstructorV1 {
                name: "SigProduct".into(),
                domain: vec!["Sig".into(), "Sig".into()],
                codomain: "Sig".into(),
            },
        ]);
        theory.effects.push(EffectDeclV1 {
            name: "pure".into(),
            class: SemanticEffectClassV1::Pure,
            requires: Vec::new(),
            emits: Vec::new(),
        });
        theory.actions.push(SemanticActionV1 {
            id: "step".into(),
            domain: vec!["Expr".into()],
            codomain: "Expr".into(),
            transition: TheoryRuleReferenceV1::Handler("test/step/1".into()),
            effect: "pure".into(),
            effect_class: SemanticEffectClassV1::Pure,
            required_rights: LanguageRights::none(),
            grade: "Sig".into(),
            execution: SemanticActionExecutionV1::OneStep,
        });
        theory.interactive = Some(InteractiveDeclV1 {
            cut: "cut".into(),
            channel_sort: "Channel".into(),
            datum_sort: "Datum".into(),
            continuation_sort: "Continuation".into(),
        });
        theory.continued = Some(ContinuedDeclV1 {
            k: "k".into(),
            kp: "kp".into(),
            ke: "ke".into(),
            k_prime: "k_prime".into(),
            near: "near".into(),
            compute: "compute".into(),
            section: "section".into(),
            wrappability: "wrappability".into(),
            quote_faithfulness: "quote_faithfulness".into(),
        });
        theory.cost = Some(CostDeclV1 {
            base: "G".into(),
            signature_sort: "Sig".into(),
            stack_sort: "Stack".into(),
            wrapped_sort: "Wrapped".into(),
            located_sort: "Located".into(),
            product: "SigProduct".into(),
            unit: "SigUnit".into(),
            rules: Vec::new(),
            grade_rules: Vec::new(),
            eta: "eta".into(),
            mu: "mu".into(),
            map: "map".into(),
            laws: Vec::new(),
        });
        theory.resource_projection = Some(ResourceProjectionV1 {
            abi: "test/resource-projection/1".into(),
            grade_sort: "Sig".into(),
            demand_sort: "Demand".into(),
            project: "project".into(),
            proof: "projection_is_exact".into(),
        });
        theory
    }

    fn costed_rewrite_theory() -> TheoryCoreV1 {
        let mut theory = costed_action_theory();
        theory.constructors.extend([TheoryConstructorV1 {
            name: "ExprAtom".into(),
            domain: Vec::new(),
            codomain: "Expr".into(),
        }]);
        theory.rewrites.push(TheoryRewriteV1 {
            name: "step_rule".into(),
            arena: TheoryRuleArenaV1 {
                variables: Vec::new(),
                terms: vec![
                    TheoryTermNodeV1 {
                        sort: "Expr".into(),
                        form: TheoryTermFormV1::Constructor {
                            constructor: "ExprAtom".into(),
                            arguments: Vec::new(),
                        },
                    },
                    TheoryTermNodeV1 {
                        sort: "Sig".into(),
                        form: TheoryTermFormV1::Constructor {
                            constructor: "SigUnit".into(),
                            arguments: Vec::new(),
                        },
                    },
                ],
                premises: Vec::new(),
                premise_roots: Vec::new(),
            },
            left: TheoryTermId(0),
            right: TheoryTermId(0),
        });
        theory
    }

    #[test]
    fn costed_rewrite_needs_a_checked_grade_root() {
        let grammar = GrammarCoreV1::new("Guest");
        let mut theory = costed_rewrite_theory();
        assert!(theory
            .validation_errors(&grammar)
            .iter()
            .any(|error| matches!(
                error,
                TheoryValidationError::MissingCostGrade { rewrite } if rewrite == "step_rule"
            )));

        theory
            .cost
            .as_mut()
            .unwrap()
            .grade_rules
            .push(CostGradeRuleV1 {
                rewrite: "step_rule".into(),
                term: TheoryTermId(1),
            });
        assert_eq!(theory.validation_errors(&grammar), Vec::new());

        theory.cost.as_mut().unwrap().grade_rules[0].term = TheoryTermId(0);
        assert!(theory
            .validation_errors(&grammar)
            .iter()
            .any(|error| matches!(
                error,
                TheoryValidationError::SortMismatch { owner, expected, actual }
                    if owner == "rewrite `step_rule` resource grade"
                        && expected == "Sig" && actual == "Expr"
            )));
    }

    #[test]
    fn cost_grade_cannot_reference_a_nonexistent_rewrite() {
        let grammar = GrammarCoreV1::new("Guest");
        let mut theory = costed_rewrite_theory();
        theory
            .cost
            .as_mut()
            .unwrap()
            .grade_rules
            .push(CostGradeRuleV1 {
                rewrite: "other_rule".into(),
                term: TheoryTermId(1),
            });
        let errors = theory.validation_errors(&grammar);
        assert!(errors.iter().any(|error| matches!(
            error,
            TheoryValidationError::UnknownReference { kind: "costed rewrite", name }
                if name == "other_rule"
        )));
        assert!(errors.iter().any(|error| matches!(
            error,
            TheoryValidationError::MissingCostGrade { rewrite } if rewrite == "step_rule"
        )));
    }

    #[test]
    fn cost_grade_may_only_use_variables_bound_by_the_same_rule() {
        let grammar = GrammarCoreV1::new("Guest");
        let mut theory = costed_rewrite_theory();
        theory.rewrites[0].arena.variables.push(TheoryVariableV1 {
            id: TheoryVariableId(0),
            name: "unmatched_signature".into(),
            sort: "Sig".into(),
            role: TheoryVariableRoleV1::Input,
            context_index: None,
            binding_role: crate::rewrite_family::binding_roles::BindingRole::OrdinaryValue,
            dependency_scope: Vec::new(),
            local_binder: false,
        });
        theory.rewrites[0].arena.terms[1].form = TheoryTermFormV1::Variable(TheoryVariableId(0));
        theory
            .cost
            .as_mut()
            .unwrap()
            .grade_rules
            .push(CostGradeRuleV1 {
                rewrite: "step_rule".into(),
                term: TheoryTermId(1),
            });
        assert!(theory
            .validation_errors(&grammar)
            .iter()
            .any(|error| matches!(
                error,
                TheoryValidationError::UnboundVariable { rule, variable }
                    if rule == "step_rule" && variable == "unmatched_signature"
            )));
    }

    #[test]
    fn cost_signature_operations_must_have_the_declared_sort_and_arity() {
        let grammar = GrammarCoreV1::new("Guest");
        let mut theory = costed_action_theory();
        assert!(theory.validation_errors(&grammar).is_empty());

        theory
            .constructors
            .retain(|constructor| constructor.name != "SigUnit");
        assert!(theory
            .validation_errors(&grammar)
            .iter()
            .any(|error| matches!(
                error,
                TheoryValidationError::UnknownReference {
                    kind: "cost signature unit",
                    name
                } if name == "SigUnit"
            )));

        theory.constructors.push(TheoryConstructorV1 {
            name: "SigUnit".into(),
            domain: Vec::new(),
            codomain: "Sig".into(),
        });
        theory
            .constructors
            .iter_mut()
            .find(|constructor| constructor.name == "SigProduct")
            .unwrap()
            .domain = vec!["Sig".into()];
        assert!(theory
            .validation_errors(&grammar)
            .iter()
            .any(|error| matches!(
                error,
                TheoryValidationError::SortMismatch { owner, .. }
                    if owner == "cost signature product `SigProduct`"
            )));
    }

    #[test]
    fn cost_signature_sort_cannot_be_a_directed_rewrite_domain() {
        let grammar = GrammarCoreV1::new("Guest");
        let mut theory = costed_action_theory();
        theory.rewrites.push(TheoryRewriteV1 {
            name: "rewrite_sig".into(),
            arena: TheoryRuleArenaV1 {
                variables: Vec::new(),
                terms: vec![TheoryTermNodeV1 {
                    sort: "Sig".into(),
                    form: TheoryTermFormV1::Constructor {
                        constructor: "SigUnit".into(),
                        arguments: Vec::new(),
                    },
                }],
                premises: Vec::new(),
                premise_roots: Vec::new(),
            },
            left: TheoryTermId(0),
            right: TheoryTermId(0),
        });
        theory
            .cost
            .as_mut()
            .unwrap()
            .grade_rules
            .push(CostGradeRuleV1 {
                rewrite: "rewrite_sig".into(),
                term: TheoryTermId(0),
            });
        assert!(theory
            .validation_errors(&grammar)
            .iter()
            .any(|error| matches!(
                error,
                TheoryValidationError::CostSignatureRewrite { rewrite }
                    if rewrite == "rewrite_sig"
            )));
    }

    #[test]
    fn action_grade_must_equal_cost_signature_sort() {
        let grammar = GrammarCoreV1::new("Guest");
        let mut theory = costed_action_theory();
        theory.resource_projection = None;
        theory.actions[0].grade = "AltSig".into();
        assert_eq!(
            theory.validation_errors(&grammar),
            vec![TheoryValidationError::SortMismatch {
                owner: "action `step` resource grade".into(),
                expected: "Sig".into(),
                actual: "AltSig".into(),
            }]
        );
    }

    #[test]
    fn action_grade_must_equal_projection_grade_sort() {
        let grammar = GrammarCoreV1::new("Guest");
        let mut theory = costed_action_theory();
        theory.cost = None;
        theory.resource_projection.as_mut().unwrap().grade_sort = "AltSig".into();
        assert_eq!(
            theory.validation_errors(&grammar),
            vec![TheoryValidationError::SortMismatch {
                owner: "action `step` projected resource grade".into(),
                expected: "AltSig".into(),
                actual: "Sig".into(),
            }]
        );
    }

    #[test]
    fn projection_grade_sort_must_equal_cost_signature_sort_without_actions() {
        let grammar = GrammarCoreV1::new("Guest");
        let mut theory = costed_action_theory();
        theory.actions.clear();
        theory.resource_projection.as_mut().unwrap().grade_sort = "AltSig".into();
        assert_eq!(
            theory.validation_errors(&grammar),
            vec![TheoryValidationError::SortMismatch {
                owner: "Cost(G) resource projection".into(),
                expected: "Sig".into(),
                actual: "AltSig".into(),
            }]
        );
    }

    fn binder(id: u32, name: &str) -> TheoryVariableV1 {
        TheoryVariableV1 {
            id: TheoryVariableId(id),
            name: name.into(),
            sort: "Expr".into(),
            role: TheoryVariableRoleV1::Binder,
            context_index: None,
            binding_role: crate::rewrite_family::binding_roles::BindingRole::OrdinaryValue,
            dependency_scope: Vec::new(),
            local_binder: false,
        }
    }

    fn variable_term(variable: u32) -> TheoryTermNodeV1 {
        TheoryTermNodeV1 {
            sort: "Expr".into(),
            form: TheoryTermFormV1::Variable(TheoryVariableId(variable)),
        }
    }

    fn unit_term() -> TheoryTermNodeV1 {
        TheoryTermNodeV1 {
            sort: "Expr".into(),
            form: TheoryTermFormV1::Literal(TheoryLiteralV1::Unit),
        }
    }

    fn collection_term(elements: Vec<u32>) -> TheoryTermNodeV1 {
        TheoryTermNodeV1 {
            sort: "List(Expr)".into(),
            form: TheoryTermFormV1::Collection {
                elements: elements.into_iter().map(TheoryTermId).collect(),
                remainder: None,
                pathmap_mode: None,
            },
        }
    }

    fn map_term(sources: Vec<u32>, parameters: Vec<u32>, body: u32) -> TheoryTermNodeV1 {
        TheoryTermNodeV1 {
            sort: "List(Expr)".into(),
            form: TheoryTermFormV1::Map {
                sources: sources.into_iter().map(TheoryTermId).collect(),
                parameters: parameters.into_iter().map(TheoryVariableId).collect(),
                body: TheoryTermId(body),
            },
        }
    }

    fn scope_analysis(
        variables: &[TheoryVariableV1],
        terms: &[TheoryTermNodeV1],
        roots: &[u32],
    ) -> (Vec<bool>, Vec<TheoryValidationError>) {
        let mut errors = Vec::new();
        let bound = validate_comprehension_scope(
            "ScopeFixture",
            variables,
            terms,
            &roots.iter().copied().map(TheoryTermId).collect::<Vec<_>>(),
            TheoryLimitsV1::default(),
            &mut errors,
        );
        (bound, errors)
    }

    #[test]
    fn comprehension_scope_is_exact_for_body_source_escape_and_shared_roots() {
        let variables = vec![binder(0, "p")];
        let valid = vec![
            variable_term(0),
            unit_term(),
            collection_term(vec![1]),
            map_term(vec![2], vec![0], 0),
            collection_term(vec![3]),
        ];
        let (bound, errors) = scope_analysis(&variables, &valid, &[4]);
        assert!(errors.is_empty(), "body-only binder must be valid: {errors:?}");
        assert!(bound[0]);
        let occurrences = variable_occurrences(TheoryTermId(4), &valid, &bound);
        assert!(!occurrences.contains_key(&TheoryVariableId(0)));

        let own_source = vec![
            variable_term(0),
            collection_term(vec![0]),
            map_term(vec![1], vec![0], 0),
            collection_term(vec![2]),
        ];
        let (bound, errors) = scope_analysis(&variables, &own_source, &[3]);
        assert!(!bound[0]);
        assert!(errors.iter().any(|error| matches!(
            error,
            TheoryValidationError::InvalidComprehensionBinder { term: 0, .. }
        )));
        assert_eq!(
            variable_occurrences(TheoryTermId(3), &own_source, &bound).get(&TheoryVariableId(0)),
            Some(&2)
        );

        let sibling_escape = vec![
            variable_term(0),
            unit_term(),
            collection_term(vec![1]),
            map_term(vec![2], vec![0], 0),
            collection_term(vec![3, 0]),
        ];
        let (bound, errors) = scope_analysis(&variables, &sibling_escape, &[4]);
        assert!(!bound[0]);
        assert!(errors.iter().any(|error| matches!(
            error,
            TheoryValidationError::InvalidComprehensionBinder { term: 0, .. }
        )));

        let (bound, errors) = scope_analysis(&variables, &valid, &[4, 0]);
        assert!(!bound[0]);
        assert!(errors.iter().any(|error| matches!(
            error,
            TheoryValidationError::InvalidComprehensionBinder { term: 0, .. }
        )));
    }

    #[test]
    fn comprehension_scope_rejects_duplicate_owners_and_unreachable_terms() {
        let variables = vec![binder(0, "p")];
        let duplicate_parameter = vec![
            variable_term(0),
            unit_term(),
            collection_term(vec![1]),
            map_term(vec![2, 2], vec![0, 0], 0),
            collection_term(vec![3]),
        ];
        let (_, errors) = scope_analysis(&variables, &duplicate_parameter, &[4]);
        assert!(errors.iter().any(|error| matches!(
            error,
            TheoryValidationError::InvalidComprehensionBinder { reason, .. }
                if *reason == "a map parameter must have exactly one lexical owner"
        )));

        let duplicate_owner = vec![
            variable_term(0),
            unit_term(),
            collection_term(vec![1]),
            map_term(vec![2], vec![0], 0),
            map_term(vec![2], vec![0], 0),
            collection_term(vec![3, 4]),
        ];
        let (_, errors) = scope_analysis(&variables, &duplicate_owner, &[5]);
        assert!(errors.iter().any(|error| matches!(
            error,
            TheoryValidationError::InvalidComprehensionBinder { reason, .. }
                if *reason == "a map parameter must have exactly one lexical owner"
        )));

        let unreachable = vec![unit_term(), unit_term()];
        let (_, errors) = scope_analysis(&[], &unreachable, &[1]);
        assert!(errors
            .iter()
            .any(|error| matches!(error, TheoryValidationError::UnreachableTerm { term: 0, .. })));
    }

    #[test]
    fn nested_comprehension_scopes_preserve_outer_binders_in_inner_sources() {
        let variables = vec![binder(0, "outer"), binder(1, "inner")];
        let terms = vec![
            variable_term(0),
            variable_term(1),
            unit_term(),
            collection_term(vec![0]),
            map_term(vec![3], vec![1], 1),
            collection_term(vec![4]),
            collection_term(vec![2]),
            map_term(vec![6], vec![0], 5),
            collection_term(vec![7]),
        ];
        let (bound, errors) = scope_analysis(&variables, &terms, &[8]);
        assert!(errors.is_empty(), "nested lexical scopes must compose: {errors:?}");
        assert!(bound[0]);
        assert!(bound[1]);

        let invalid_inner_source = vec![
            variable_term(0),
            variable_term(1),
            unit_term(),
            collection_term(vec![0, 1]),
            map_term(vec![3], vec![1], 1),
            collection_term(vec![4]),
            collection_term(vec![2]),
            map_term(vec![6], vec![0], 5),
            collection_term(vec![7]),
        ];
        let (bound, errors) = scope_analysis(&variables, &invalid_inner_source, &[8]);
        assert!(bound[0]);
        assert!(!bound[1]);
        assert!(errors.iter().any(|error| matches!(
            error,
            TheoryValidationError::InvalidComprehensionBinder { variable, term: 1, .. }
                if variable == "inner"
        )));
    }

    #[test]
    fn comprehension_scope_machine_is_stack_safe_for_twenty_thousand_frames() {
        std::thread::Builder::new()
            .stack_size(64 * 1024)
            .spawn(|| {
                const DEPTH: usize = 20_000;
                let variables = (0..DEPTH)
                    .map(|index| binder(index as u32, &format!("p{index}")))
                    .collect::<Vec<_>>();
                let mut terms = Vec::with_capacity(DEPTH + 2);
                terms.push(unit_term());
                terms.push(collection_term(vec![0]));
                let mut body = 0u32;
                for parameter in 0..DEPTH as u32 {
                    let term = terms.len() as u32;
                    terms.push(map_term(vec![1], vec![parameter], body));
                    body = term;
                }
                let (_, errors) = scope_analysis(&variables, &terms, &[body]);
                assert!(errors.is_empty(), "deep frame analysis failed: {errors:?}");
            })
            .expect("small-stack scope thread starts")
            .join()
            .expect("scope analysis must not consume native recursion");
    }

    #[test]
    fn sparse_frame_meet_matches_exhaustive_ancestor_intersection() {
        fn enumerate(
            next: usize,
            count: usize,
            parents: &mut Vec<usize>,
            check: &mut impl FnMut(&[usize]),
        ) {
            if next == count {
                check(parents);
                return;
            }
            for parent in 0..next {
                parents.push(parent);
                enumerate(next + 1, count, parents, check);
                parents.pop();
            }
        }

        for count in 1..=7 {
            enumerate(1, count, &mut Vec::new(), &mut |parents| {
                let mut frames = ComprehensionScopeFrames::new(count);
                for parent in parents {
                    frames.push(*parent);
                }
                for left in 0..count {
                    for right in 0..count {
                        let meet = frames.meet(left, right);
                        for candidate in 0..count {
                            assert_eq!(
                                frames.contains(candidate, meet),
                                frames.contains(candidate, left)
                                    && frames.contains(candidate, right),
                                "tree={parents:?}, left={left}, right={right}, candidate={candidate}",
                            );
                        }
                    }
                }
            });
        }
    }

    #[test]
    fn comprehension_placement_accepts_only_direct_collection_splices() {
        let terms = vec![
            unit_term(),
            collection_term(vec![0]),
            map_term(vec![1], vec![], 0),
            collection_term(vec![2]),
        ];
        let mut valid = Vec::new();
        validate_comprehension_placement("Valid", &terms, &[TheoryTermId(3)], &mut valid);
        assert!(valid.is_empty());

        let mut root = Vec::new();
        validate_comprehension_placement("Root", &terms, &[TheoryTermId(2)], &mut root);
        assert!(root.iter().any(|error| matches!(
            error,
            TheoryValidationError::InvalidComprehensionPlacement { term: 2, .. }
        )));
    }

    #[test]
    fn forall_premise_scope_is_checked_iteratively_and_cannot_escape() {
        let sort_values = [
            TheorySortV1 {
                name: "Expr".into(),
                kind: TheorySortKindV1::Syntax { literal: None },
            },
            TheorySortV1 {
                name: "List(Expr)".into(),
                kind: TheorySortKindV1::Collection {
                    kind: crate::CollectionKind::List,
                    key: None,
                    element: "Expr".into(),
                },
            },
        ];
        let sorts: BTreeMap<_, _> = sort_values
            .iter()
            .map(|sort| (sort.name.as_str(), sort))
            .collect();
        let judgment_values = [JudgmentDeclV1 {
            name: "Holds".into(),
            arguments: vec!["Expr".into()],
            decision: JudgmentDecisionV1::Bounded,
            rules: Vec::new(),
        }];
        let judgments: BTreeMap<_, _> = judgment_values
            .iter()
            .map(|judgment| (judgment.name.as_str(), judgment))
            .collect();
        let constructors = BTreeMap::new();
        let validation = TheoryValidationContext {
            sorts: &sorts,
            constructors: &constructors,
            judgments: &judgments,
            limits: TheoryLimitsV1::default(),
        };
        let arena = TheoryRuleArenaV1 {
            variables: vec![
                TheoryVariableV1 {
                    id: TheoryVariableId(0),
                    name: "xs".into(),
                    sort: "List(Expr)".into(),
                    role: TheoryVariableRoleV1::Input,
                    context_index: None,
                    binding_role: crate::rewrite_family::binding_roles::BindingRole::OrdinaryValue,
                    dependency_scope: Vec::new(),
                    local_binder: false,
                },
                TheoryVariableV1 {
                    id: TheoryVariableId(1),
                    name: "x".into(),
                    sort: "Expr".into(),
                    role: TheoryVariableRoleV1::Quantified,
                    context_index: None,
                    binding_role: crate::rewrite_family::binding_roles::BindingRole::OrdinaryValue,
                    dependency_scope: Vec::new(),
                    local_binder: false,
                },
            ],
            terms: vec![
                TheoryTermNodeV1 {
                    sort: "Expr".into(),
                    form: TheoryTermFormV1::Variable(TheoryVariableId(1)),
                },
                TheoryTermNodeV1 {
                    sort: "List(Expr)".into(),
                    form: TheoryTermFormV1::Variable(TheoryVariableId(0)),
                },
            ],
            premises: vec![
                crate::TheoryPremiseNodeV1 {
                    form: TheoryPremiseFormV1::Judgment(JudgmentAtomV1 {
                        judgment: "Holds".into(),
                        terms: vec![TheoryTermId(0)],
                    }),
                },
                crate::TheoryPremiseNodeV1 {
                    form: TheoryPremiseFormV1::ForAll {
                        collection: TheoryVariableId(0),
                        parameter: TheoryVariableId(1),
                        body: crate::TheoryPremiseId(0),
                    },
                },
            ],
            premise_roots: vec![crate::TheoryPremiseId(1)],
        };
        let mut errors = Vec::new();
        validate_rule_arena(
            "EveryElement",
            &arena,
            TheoryTermId(1),
            TheoryTermId(1),
            None,
            true,
            &validation,
            &mut errors,
        );
        assert!(errors.is_empty(), "scoped premise must validate: {errors:?}");

        let mut escaping = Vec::new();
        validate_rule_arena(
            "EscapingElement",
            &arena,
            TheoryTermId(1),
            TheoryTermId(0),
            None,
            true,
            &validation,
            &mut escaping,
        );
        assert!(escaping.iter().any(|error| matches!(
            error,
            TheoryValidationError::UnboundVariable { variable, .. } if variable == "x"
        )));
    }
}
