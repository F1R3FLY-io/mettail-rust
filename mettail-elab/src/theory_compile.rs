//! Structural compilation of canonical rule data into executable theory arenas.
//!
//! This module consumes the already-parsed `RhoValue` representation. It never
//! renders or reparses source. All recursive surface shapes are traversed with
//! explicit worklists, and every emitted edge points backward in its arena.

use crate::canonical::{RhoValue, ValueDecodeError};
use mettail_grammar_core as core;
use std::collections::{BTreeMap, BTreeSet};

mod rewrite_family;
mod source_registration;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum IntrinsicOpcode {
    ExactTermEq,
    Utf8AtEnd,
    Utf8ScalarAt,
    Utf8Slice,
    CheckedNatAdd,
    Utf8ConcatMany,
}

/// Shape only: the contextual compiler still owns variable availability,
/// output freshness, declared sorts, and Derived-slot allocation.
pub(crate) struct IntrinsicShape<'a> {
    opcode: IntrinsicOpcode,
    inputs: Vec<&'a str>,
    outputs: Vec<(&'a str, String)>,
}

/// Shared by presentation validation and executable rule compilation. The
/// existing sort decoder is iterative, including nested collection/functions.
pub(crate) fn decode_intrinsic_shape<'a>(
    value: &'a RhoValue,
    path: &str,
) -> Result<IntrinsicShape<'a>, ValueDecodeError> {
    let tagged = expect_list(value, path)?;
    require_len(tagged, 2, path)?;
    if expect_string(&tagged[0], &format!("{path}[0]"))? != "intrinsic" {
        return error(path, "expected intrinsic premise");
    }
    let spec_path = format!("{path}[1]");
    let spec = expect_map(&tagged[1], &spec_path)?;
    if spec.len() != 3
        || !spec.contains_key("op")
        || !spec.contains_key("inputs")
        || !spec.contains_key("outputs")
    {
        return error(&spec_path, "intrinsic requires exactly op, inputs, and outputs");
    }
    let op = required_string(spec, "op", &spec_path)?;
    let (opcode, input_arity, output_arity) = match op {
        "exact_term_eq" => (IntrinsicOpcode::ExactTermEq, 2, 1),
        "utf8_at_end" => (IntrinsicOpcode::Utf8AtEnd, 2, 1),
        "utf8_scalar_at" => (IntrinsicOpcode::Utf8ScalarAt, 2, 2),
        "utf8_slice" => (IntrinsicOpcode::Utf8Slice, 3, 1),
        "checked_nat_add" => (IntrinsicOpcode::CheckedNatAdd, 2, 1),
        "utf8_concat_many" => (IntrinsicOpcode::Utf8ConcatMany, 1, 1),
        _ => return error(format!("{spec_path}.op"), format!("unknown closed intrinsic `{op}`")),
    };
    let input_values =
        expect_list(required(spec, "inputs", &spec_path)?, &format!("{spec_path}.inputs"))?;
    let output_values =
        expect_list(required(spec, "outputs", &spec_path)?, &format!("{spec_path}.outputs"))?;
    if input_values.len() != input_arity || output_values.len() != output_arity {
        return error(
            path,
            format!("intrinsic `{op}` expects {input_arity} inputs and {output_arity} outputs"),
        );
    }
    let mut inputs = Vec::with_capacity(input_arity);
    for (index, input) in input_values.iter().enumerate() {
        inputs.push(expect_nonempty_string(input, &format!("{spec_path}.inputs[{index}]"))?);
    }
    let mut outputs = Vec::with_capacity(output_arity);
    for (index, output) in output_values.iter().enumerate() {
        let output_path = format!("{spec_path}.outputs[{index}]");
        let output = expect_list(output, &output_path)?;
        if output.len() != 3 || expect_string(&output[0], &format!("{output_path}[0]"))? != "typed"
        {
            return error(&output_path, "expected [\"typed\", name, sort]");
        }
        let name = expect_nonempty_string(&output[1], &format!("{output_path}[1]"))?;
        let sort = decode_context_sort(&output[2], &format!("{output_path}[2]"))?;
        outputs.push((name, sort));
    }
    Ok(IntrinsicShape { opcode, inputs, outputs })
}

fn decode_pathmap_mode(
    value: &RhoValue,
    path: &str,
) -> Result<Option<core::PathMapModeV1>, ValueDecodeError> {
    match value {
        RhoValue::Nil => Ok(None),
        RhoValue::String(value) => match value.as_str() {
            "neutral-empty" => Ok(Some(core::PathMapModeV1::NeutralEmpty)),
            "set" => Ok(Some(core::PathMapModeV1::Set)),
            "map" => Ok(Some(core::PathMapModeV1::Map)),
            _ => error(path, "expected neutral-empty, set, map, or Nil"),
        },
        _ => error(path, "expected neutral-empty, set, map, or Nil"),
    }
}

#[derive(Clone)]
struct Signature {
    sorts: Vec<core::TheorySortV1>,
    sort_indices: BTreeMap<String, usize>,
    constructors: BTreeMap<String, core::TheoryConstructorV1>,
    judgments: BTreeMap<String, Vec<String>>,
}

impl Signature {
    fn from_theory(theory: &core::TheoryCoreV1) -> Self {
        Self {
            sorts: theory.sorts.clone(),
            sort_indices: theory
                .sorts
                .iter()
                .enumerate()
                .map(|(index, sort)| (sort.name.clone(), index))
                .collect(),
            constructors: theory
                .constructors
                .iter()
                .map(|constructor| (constructor.name.clone(), constructor.clone()))
                .collect(),
            judgments: theory
                .judgments
                .iter()
                .map(|judgment| (judgment.name.clone(), judgment.arguments.clone()))
                .collect(),
        }
    }

    fn with_projection_host(
        theory: &core::TheoryCoreV1,
        host: &core::ProjectionHostSignatureV1,
    ) -> Result<Self, ValueDecodeError> {
        let mut signature = Self::from_theory(theory);
        let mut host_sorts = BTreeSet::new();
        for sort in &host.sorts {
            if sort.name.is_empty() || !host_sorts.insert(sort.name.as_str()) {
                return error(
                    "$.projections.host",
                    "host signature has an empty or duplicate sort name",
                );
            }
        }
        for sort in &host.sorts {
            let name = format!("host::{}", sort.name);
            let kind = match &sort.kind {
                core::TheorySortKindV1::Syntax { literal } => {
                    core::TheorySortKindV1::Syntax { literal: literal.clone() }
                },
                core::TheorySortKindV1::Collection { kind, key, element } => {
                    core::TheorySortKindV1::Collection {
                        kind: *kind,
                        key: key.as_ref().map(|value| format!("host::{value}")),
                        element: format!("host::{element}"),
                    }
                },
                core::TheorySortKindV1::Function { domain, codomain, multiple } => {
                    core::TheorySortKindV1::Function {
                        domain: format!("host::{domain}"),
                        codomain: format!("host::{codomain}"),
                        multiple: *multiple,
                    }
                },
                core::TheorySortKindV1::Product { factors } => core::TheorySortKindV1::Product {
                    factors: factors
                        .iter()
                        .map(|value| format!("host::{value}"))
                        .collect(),
                },
                core::TheorySortKindV1::RewriteGraph { endpoint, rewrites } => {
                    if !rewrites.is_empty() {
                        return error(
                            "$.projections.host",
                            "host type signature has no source rewrite roster",
                        );
                    }
                    if !host_sorts.contains(endpoint.as_str()) {
                        return error(
                            "$.projections.host",
                            format!("unknown host graph endpoint `{endpoint}`"),
                        );
                    }
                    core::TheorySortKindV1::RewriteGraph {
                        endpoint: format!("host::{endpoint}"),
                        rewrites: Vec::new(),
                    }
                },
                core::TheorySortKindV1::Opaque { abi } => {
                    core::TheorySortKindV1::Opaque { abi: abi.clone() }
                },
            };
            signature
                .sort_indices
                .insert(name.clone(), signature.sorts.len());
            signature.sorts.push(core::TheorySortV1 { name, kind });
        }
        let mut host_constructors = BTreeSet::new();
        for constructor in &host.constructors {
            if constructor.name.is_empty() || !host_constructors.insert(constructor.name.as_str()) {
                return error(
                    "$.projections.host",
                    "host signature has an empty or duplicate constructor name",
                );
            }
            if !host_sorts.contains(constructor.codomain.as_str())
                || constructor
                    .domain
                    .iter()
                    .any(|sort| !host_sorts.contains(sort.as_str()))
            {
                return error(
                    "$.projections.host",
                    "host constructor refers to an unregistered host sort",
                );
            }
            let name = format!("host::{}", constructor.name);
            signature.constructors.insert(
                name.clone(),
                core::TheoryConstructorV1 {
                    name,
                    domain: constructor
                        .domain
                        .iter()
                        .map(|sort| format!("host::{sort}"))
                        .collect(),
                    codomain: format!("host::{}", constructor.codomain),
                },
            );
        }
        Ok(signature)
    }

    fn sort(&self, name: &str) -> Option<&core::TheorySortV1> {
        self.sort_indices
            .get(name)
            .and_then(|index| self.sorts.get(*index))
    }

    fn unique_literal_sort(
        &self,
        literal: &core::TheoryLiteralV1,
        path: &str,
    ) -> Result<String, ValueDecodeError> {
        let carrier = literal_carrier(literal);
        let mut matches = self.sorts.iter().filter(|sort| {
            matches!(
                &sort.kind,
                core::TheorySortKindV1::Syntax { literal: Some(candidate) }
                    if candidate == carrier
            )
        });
        let Some(first) = matches.next() else {
            return error(path, format!("no theory sort admits the `{carrier:?}` literal carrier"));
        };
        if matches.next().is_some() {
            return error(path, "literal sort is ambiguous; supply a typed pattern context");
        }
        Ok(first.name.clone())
    }

    fn function_sort(
        &self,
        domain: &str,
        codomain: &str,
        multiple: bool,
        path: &str,
    ) -> Result<String, ValueDecodeError> {
        let mut matches = self.sorts.iter().filter(|sort| {
            matches!(
                &sort.kind,
                core::TheorySortKindV1::Function {
                    domain: candidate_domain,
                    codomain: candidate_codomain,
                    multiple: candidate_multiple,
                } if candidate_domain == domain
                    && candidate_codomain == codomain
                    && *candidate_multiple == multiple
            )
        });
        let Some(first) = matches.next() else {
            return error(
                path,
                format!("no declared function sort maps `{domain}` to `{codomain}`"),
            );
        };
        if matches.next().is_some() {
            return error(path, "function sort is ambiguous");
        }
        Ok(first.name.clone())
    }
}

/// Cross-endpoint relation rows reuse the ordinary explicit-stack rule
/// compiler. Only the two root-sort expectations differ from same-sort guest
/// rewrites; namespace-qualified host members come from a pinned signature.
#[allow(clippy::too_many_arguments)]
pub(crate) fn compile_projection_rule(
    name: &str,
    context: &RhoValue,
    premises: &RhoValue,
    left: &RhoValue,
    right: &RhoValue,
    input_sort: &str,
    output_sort: &str,
    theory: &core::TheoryCoreV1,
    host: &core::ProjectionHostSignatureV1,
    path: &str,
) -> Result<core::TheoryRewriteV1, ValueDecodeError> {
    let signature = Signature::with_projection_host(theory, host)?;
    if signature.sort(input_sort).is_none() || signature.sort(output_sort).is_none() {
        return error(path, "projection root sort is missing from a bound endpoint signature");
    }
    let mut compiler = RuleCompiler::new(&signature, theory.limits, name);
    compiler.decode_context(Some(context), &format!("{path}.context"))?;
    let input = compiler.compile_pattern(
        left,
        Some(input_sort.into()),
        Side::Left,
        &format!("{path}.left"),
    )?;
    compiler.compile_premises(Some(premises), true, &format!("{path}.premises"))?;
    let output = compiler.compile_pattern(
        right,
        Some(output_sort.into()),
        Side::Right,
        &format!("{path}.right"),
    )?;
    Ok(core::TheoryRewriteV1 {
        name: name.into(),
        arena: compiler.finish()?,
        left: input,
        right: output,
    })
}

#[derive(Debug)]
pub(crate) struct CompiledSurfaceRules {
    pub source_rewrite_start: usize,
    pub equations: Vec<core::TheoryEquationV1>,
    pub rewrites: Vec<CompiledRewriteRule>,
}

pub(crate) fn compile_surface_rules_retained(
    equations: &[RhoValue],
    rewrites: &[RhoValue],
    theory: &mut core::TheoryCoreV1,
    allow_aliases: bool,
) -> Result<CompiledSurfaceRules, ValueDecodeError> {
    let mut prepared = Vec::new();
    for (index, value) in rewrites.iter().enumerate() {
        prepared.push(crate::schema::rule_context::prepare_rewrite_sorts(
            value,
            &format!("$.rewrites[{index}]"),
            theory,
            allow_aliases,
        )?);
    }
    let reservations = source_registration::reserve_constructors(rewrites, &prepared, theory)?;
    let signature = Signature::from_theory(theory);
    let mut equation_names = BTreeSet::new();
    let mut compiled_equations = Vec::new();
    for (index, value) in equations.iter().enumerate() {
        let path = format!("$.equations[{index}]");
        if expect_map(value, &path)?.contains_key("graph") {
            return error(format!("{path}.graph"), "equations cannot select a rewrite graph");
        }
        let compiled = compile_equation(value, &path, &signature, theory.limits)?;
        if !equation_names.insert(compiled.name.clone()) {
            return error(path, format!("duplicate equation name `{}`", compiled.name));
        }
        compiled_equations.push(compiled);
    }
    let mut rewrite_names = BTreeSet::new();
    let mut compiled_rewrites = Vec::new();
    for (index, (value, context)) in rewrites.iter().zip(prepared).enumerate() {
        let path = format!("$.rewrites[{index}]");
        let source_rule_index =
            source_registration::source_position(theory.rewrites.len(), index, &path)?;
        let mut compiled = compile_rewrite(
            value,
            &path,
            &signature,
            theory.limits,
            context,
            index,
            source_rule_index,
        )?;
        compiled.constructor = reservations[index];
        if !rewrite_names.insert(compiled.rule.name.clone()) {
            return error(path, format!("duplicate rewrite name `{}`", compiled.rule.name));
        }
        compiled_rewrites.push(compiled);
    }
    let compiled = CompiledSurfaceRules {
        source_rewrite_start: theory.rewrites.len(),
        equations: compiled_equations,
        rewrites: compiled_rewrites,
    };
    compiled.source_registrations(rewrites, theory)?;
    Ok(compiled)
}

pub(crate) fn compile_surface_rules(
    equations: &[RhoValue],
    rewrites: &[RhoValue],
    theory: &mut core::TheoryCoreV1,
) -> Result<(), ValueDecodeError> {
    let destination = theory;
    let mut staged = destination.clone();
    let theory = &mut staged;
    let compiled = compile_surface_rules_retained(equations, rewrites, theory, true)?;
    if compiled.rewrites.iter().any(|rule| {
        rule.graph.is_none()
            && rule
                .plan
                .families
                .iter()
                .any(|family| family.graph.is_some())
    }) {
        return error(
            "$.rewrites",
            "bare rewrite publication cannot discard named family graph metadata",
        );
    }
    let descriptors = compiled.source_registrations(rewrites, theory)?;
    let mut registrations = Vec::new();
    registrations.try_reserve(descriptors.len()).map_err(|_| {
        ValueDecodeError::new("$.rewrites", "registration storage allocation failed")
    })?;
    for descriptor in descriptors {
        registrations.push(descriptor.to_owned()?);
    }
    theory
        .rewrite_registrations
        .try_reserve(registrations.len())
        .map_err(|_| {
            ValueDecodeError::new("$.rewrites", "registration publication allocation failed")
        })?;
    for row in &compiled.rewrites {
        let Some(name) = &row.graph else { continue };
        let sort = theory
            .sorts
            .iter_mut()
            .find(|sort| &sort.name == name)
            .ok_or_else(|| ValueDecodeError::new("$.rewrites", "registered graph is absent"))?;
        let core::TheorySortKindV1::RewriteGraph { rewrites, .. } = &mut sort.kind else {
            return error("$.rewrites", "registered sort is not a rewrite graph");
        };
        rewrites.try_reserve(1).map_err(|_| {
            ValueDecodeError::new("$.rewrites", "rewrite graph membership allocation failed")
        })?;
        rewrites.push(row.source_rule_index);
    }
    theory.rewrite_registrations.extend(registrations);
    theory.equations.extend(compiled.equations);
    theory
        .rewrites
        .extend(compiled.rewrites.into_iter().map(|row| row.rule));
    *destination = staged;
    Ok(())
}

pub(crate) fn infer_judgment_types(
    theory: &mut core::TheoryCoreV1,
) -> Result<(), ValueDecodeError> {
    let signature = Signature::from_theory(theory);
    for judgment in &mut theory.judgments {
        for rule in &mut judgment.rules {
            let path = format!("$.oslf.judgments.{}.rules.{}", judgment.name, rule.name);
            let atoms = rule
                .premises
                .iter()
                .chain(std::iter::once(&rule.conclusion))
                .cloned()
                .collect::<Vec<_>>();
            for atom in atoms {
                let argument_sorts = signature.judgments.get(&atom.judgment).ok_or_else(|| {
                    ValueDecodeError::new(&path, format!("unknown judgment `{}`", atom.judgment))
                })?;
                if atom.terms.len() != argument_sorts.len() {
                    return error(
                        &path,
                        format!(
                            "judgment `{}` expects {} terms, found {}",
                            atom.judgment,
                            argument_sorts.len(),
                            atom.terms.len()
                        ),
                    );
                }
                for (root, expected) in atom.terms.iter().zip(argument_sorts) {
                    constrain_term_arena(
                        *root,
                        expected,
                        &signature,
                        &mut rule.variables,
                        &mut rule.terms,
                        &path,
                    )?;
                }
            }
            if let Some(variable) = rule
                .variables
                .iter()
                .find(|variable| variable.sort.is_empty())
            {
                return error(
                    &path,
                    format!("cannot infer sort of judgment variable `{}`", variable.name),
                );
            }
            if rule.terms.iter().any(|term| term.sort.is_empty()) {
                return error(&path, "cannot infer every judgment term sort");
            }
        }
    }
    Ok(())
}

fn constrain_term_arena(
    root: core::TheoryTermId,
    expected: &str,
    signature: &Signature,
    variables: &mut [core::TheoryVariableV1],
    terms: &mut [core::TheoryTermNodeV1],
    path: &str,
) -> Result<(), ValueDecodeError> {
    let mut work = vec![(root, expected.to_string())];
    while let Some((term, expected)) = work.pop() {
        let node = terms.get_mut(term.0 as usize).ok_or_else(|| {
            ValueDecodeError::new(path, format!("unknown theory term #{}", term.0))
        })?;
        if node.sort.is_empty() {
            node.sort = expected.clone();
        } else if node.sort != expected {
            return error(
                path,
                format!("term #{} has sort `{}`, expected `{expected}`", term.0, node.sort),
            );
        }
        match node.form.clone() {
            core::TheoryTermFormV1::Variable(variable) => {
                let variable = variables.get_mut(variable.0 as usize).ok_or_else(|| {
                    ValueDecodeError::new(path, format!("unknown theory variable #{}", variable.0))
                })?;
                if variable.sort.is_empty() {
                    variable.sort = expected;
                } else if variable.sort != expected {
                    return error(
                        path,
                        format!(
                            "variable `{}` has sort `{}`, expected `{expected}`",
                            variable.name, variable.sort
                        ),
                    );
                }
            },
            core::TheoryTermFormV1::Constructor { constructor, arguments } => {
                let declaration = signature.constructors.get(&constructor).ok_or_else(|| {
                    ValueDecodeError::new(path, format!("unknown constructor `{constructor}`"))
                })?;
                if declaration.codomain != expected {
                    return error(
                        path,
                        format!(
                            "constructor `{constructor}` returns `{}`, expected `{expected}`",
                            declaration.codomain
                        ),
                    );
                }
                if arguments.len() != declaration.domain.len() {
                    return error(
                        path,
                        format!(
                            "constructor `{constructor}` expects {} arguments, found {}",
                            declaration.domain.len(),
                            arguments.len()
                        ),
                    );
                }
                work.extend(
                    arguments
                        .into_iter()
                        .zip(declaration.domain.iter().cloned())
                        .rev(),
                );
            },
            core::TheoryTermFormV1::Literal(_) => {},
            _ => return error(
                path,
                "the OSLF judgment value schema admits only variables, constructors, and literals",
            ),
        }
    }
    Ok(())
}

fn pattern_tag_is(value: &RhoValue, expected: &str) -> bool {
    matches!(
        value,
        RhoValue::List(values)
            if matches!(values.first(), Some(RhoValue::String(tag)) if tag == expected)
    )
}

fn pmap_sources<'a>(
    source: &'a RhoValue,
    map_path: &str,
) -> Result<(Vec<&'a RhoValue>, Vec<String>), ValueDecodeError> {
    let mut pending = vec![(source, format!("{map_path}[1]"))];
    let mut sources = Vec::new();
    let mut paths = Vec::new();
    while let Some((value, path)) = pending.pop() {
        if pattern_tag_is(value, "pzip") {
            let values = expect_list(value, &path)?;
            require_len(values, 3, &path)?;
            pending.push((&values[2], format!("{path}[2]")));
            pending.push((&values[1], format!("{path}[1]")));
        } else {
            sources.push(value);
            paths.push(path);
        }
    }
    Ok((sources, paths))
}

fn compile_equation(
    value: &RhoValue,
    path: &str,
    signature: &Signature,
    limits: core::TheoryLimitsV1,
) -> Result<core::TheoryEquationV1, ValueDecodeError> {
    let values = expect_map(value, path)?;
    let name = required_string(values, "name", path)?.to_string();
    let mut compiler = RuleCompiler::new(signature, limits, &name);
    compiler.decode_context(values.get("context"), &format!("{path}.context"))?;
    let left = compiler.compile_pattern(
        required(values, "left", path)?,
        None,
        Side::Left,
        &format!("{path}.left"),
    )?;
    compiler.compile_premises(values.get("premises"), false, &format!("{path}.premises"))?;
    let left_sort = compiler.term_sort(left)?.to_string();
    let right = compiler.compile_pattern(
        required(values, "right", path)?,
        Some(left_sort),
        Side::Right,
        &format!("{path}.right"),
    )?;
    Ok(core::TheoryEquationV1 {
        name,
        arena: compiler.finish()?,
        left,
        right,
    })
}

#[derive(Debug)]
pub(crate) struct OrdinaryBindingAssociation {
    pub context_index: usize,
    pub normalized_context_index: u32,
    pub variable: core::TheoryVariableId,
}

#[derive(Debug)]
pub(crate) struct FamilyAssociation {
    pub context_index: usize,
    pub source: core::TheoryVariableId,
    pub target: core::TheoryVariableId,
    pub premise_index: usize,
    pub premise: core::TheoryPremiseId,
    pub transition: core::TheoryPremiseNodeV1,
}

#[derive(Debug)]
pub(crate) struct CompiledRewriteRule {
    pub constructor: Option<u32>,
    pub source_index: usize,
    pub source_rule_index: u32,
    pub graph: Option<String>,
    pub original_premise_count: usize,
    pub rule: core::TheoryRewriteV1,
    pub bindings: Vec<rewrite_family::ClassifiedRewriteBinding>,
    pub plan: core::rewrite_family::RewriteFamilyPlan<String>,
    pub ordinary: Vec<OrdinaryBindingAssociation>,
    pub families: Vec<FamilyAssociation>,
}

fn compile_rewrite(
    value: &RhoValue,
    path: &str,
    signature: &Signature,
    limits: core::TheoryLimitsV1,
    prepared: Vec<crate::schema::rule_context::PreparedRewriteSorts>,
    source_index: usize,
    source_rule_index: u32,
) -> Result<CompiledRewriteRule, ValueDecodeError> {
    let graph = source_registration::source_graph(value, path)?.map(str::to_owned);
    let normalized =
        rewrite_family::normalize(value, path, signature, limits, prepared, source_index)?;
    let value = &normalized.value;
    let values = expect_map(value, path)?;
    let name = required_string(values, "name", path)?.to_string();
    let mut compiler = RuleCompiler::new(signature, limits, &name);
    compiler.decode_context(values.get("context"), &format!("{path}.context"))?;
    let left = compiler.compile_pattern(
        required(values, "left", path)?,
        None,
        Side::Left,
        &format!("{path}.left"),
    )?;
    compiler.compile_premises(values.get("premises"), true, &format!("{path}.premises"))?;
    let left_sort = compiler.term_sort(left)?.to_string();
    let right = compiler.compile_pattern(
        required(values, "right", path)?,
        Some(left_sort),
        Side::Right,
        &format!("{path}.right"),
    )?;
    let lookup = |name: &str| {
        compiler.variable_ids.get(name).copied().ok_or_else(|| {
            ValueDecodeError::new(path, format!("compiled binding `{name}` is absent"))
        })
    };
    let mut ordinary = Vec::new();
    for row in &normalized.bindings {
        if matches!(row.role, core::rewrite_family::binding_roles::BindingRole::OrdinaryValue) {
            let variable = lookup(&row.prepared.binding.name)?;
            let normalized_context_index = compiler.variables[variable.0 as usize]
                .context_index
                .ok_or_else(|| {
                    ValueDecodeError::new(path, "compiled context binding has no position")
                })?;
            ordinary.push(OrdinaryBindingAssociation {
                context_index: row.prepared.binding.context_index,
                normalized_context_index,
                variable,
            });
        }
    }
    let mut families = Vec::new();
    for (index, family) in normalized.plan.families.iter().enumerate() {
        let source = lookup(&family.source)?;
        let target = lookup(&family.target)?;
        let premise_index = normalized
            .original_premise_count
            .checked_add(index)
            .ok_or_else(|| ValueDecodeError::new(path, "family premise index overflow"))?;
        let premise = *compiler
            .premise_roots
            .get(premise_index)
            .ok_or_else(|| ValueDecodeError::new(path, "compiled family premise root is absent"))?;
        let transition = compiler
            .premises
            .get(premise.0 as usize)
            .ok_or_else(|| ValueDecodeError::new(path, "compiled family premise is absent"))?;
        if transition.form != (core::TheoryPremiseFormV1::Transition { source, target }) {
            return error(path, "compiled family premise does not match its exact bindings");
        }
        families.push(FamilyAssociation {
            context_index: family.context_index,
            source,
            target,
            premise_index,
            premise,
            transition: transition.clone(),
        });
    }
    Ok(CompiledRewriteRule {
        constructor: None,
        source_index: normalized.source_index,
        source_rule_index,
        graph,
        original_premise_count: normalized.original_premise_count,
        rule: core::TheoryRewriteV1 {
            name,
            arena: compiler.finish()?,
            left,
            right,
        },
        bindings: normalized.bindings,
        plan: normalized.plan,
        ordinary,
        families,
    })
}

/// Compile a closed result with the existing structural rule-term compiler.
/// A fresh right-hand-side environment rejects external variables and binder
/// slots, while the existing comprehension worker supplies local parameters.
pub(crate) fn compile_closed_term(
    value: &RhoValue,
    expected_sort: &str,
    theory: &core::TheoryCoreV1,
    path: &str,
) -> Result<core::ClosedTheoryTermV1, ValueDecodeError> {
    let signature = Signature::from_theory(theory);
    let mut compiler = RuleCompiler::new(&signature, theory.limits, path);
    let root =
        compiler.compile_pattern(value, Some(expected_sort.to_owned()), Side::Right, path)?;
    let arena = compiler.finish()?;
    let term = core::ClosedTheoryTermV1 {
        variables: arena.variables,
        terms: arena.terms,
        root,
    };
    let errors = term.validation_errors(path, expected_sort, theory);
    if !errors.is_empty() {
        return error(path, format!("invalid closed predicate result: {errors:?}"));
    }
    Ok(term)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Side {
    Left,
    Right,
}

struct RuleCompiler<'a> {
    signature: &'a Signature,
    limits: core::TheoryLimitsV1,
    rule: String,
    variable_ids: BTreeMap<String, core::TheoryVariableId>,
    variable_names: BTreeSet<String>,
    active_scope: Vec<core::TheoryVariableId>,
    scope_references: usize,
    variables: Vec<core::TheoryVariableV1>,
    terms: Vec<core::TheoryTermNodeV1>,
    premises: Vec<core::TheoryPremiseNodeV1>,
    premise_roots: Vec<core::TheoryPremiseId>,
}

struct EnteredAbstraction {
    binder: core::TheoryVariableId,
    name: String,
    previous: Option<core::TheoryVariableId>,
    scope_len: usize,
}

struct EnteredMapBinders {
    parameters: Vec<core::TheoryVariableId>,
    previous_bindings: Vec<(String, Option<core::TheoryVariableId>)>,
}

impl<'a> RuleCompiler<'a> {
    fn new(signature: &'a Signature, limits: core::TheoryLimitsV1, rule: &str) -> Self {
        Self {
            signature,
            limits,
            rule: rule.to_string(),
            variable_ids: BTreeMap::new(),
            variable_names: BTreeSet::new(),
            active_scope: Vec::new(),
            scope_references: 0,
            variables: Vec::new(),
            terms: Vec::new(),
            premises: Vec::new(),
            premise_roots: Vec::new(),
        }
    }

    fn finish(self) -> Result<core::TheoryRuleArenaV1, ValueDecodeError> {
        if self.variables.len() > self.limits.max_rule_variables as usize {
            return error(
                &self.rule,
                format!(
                    "rule has {} variables, limit is {}",
                    self.variables.len(),
                    self.limits.max_rule_variables
                ),
            );
        }
        Ok(core::TheoryRuleArenaV1 {
            variables: self.variables,
            terms: self.terms,
            premises: self.premises,
            premise_roots: self.premise_roots,
        })
    }

    fn decode_context(
        &mut self,
        value: Option<&RhoValue>,
        path: &str,
    ) -> Result<(), ValueDecodeError> {
        let Some(value) = value else { return Ok(()) };
        for (index, entry) in expect_list(value, path)?.iter().enumerate() {
            let entry_path = format!("{path}[{index}]");
            let entry = expect_list(entry, &entry_path)?;
            if entry.len() != 3 || expect_string(&entry[0], &format!("{entry_path}[0]"))? != "typed"
            {
                return error(&entry_path, "expected [\"typed\", name, sort]");
            }
            let name = expect_nonempty_string(&entry[1], &format!("{entry_path}[1]"))?;
            let sort = decode_context_sort(&entry[2], &format!("{entry_path}[2]"))?;
            if self.signature.sort(&sort).is_none() {
                return error(&entry_path, format!("unknown theory sort `{sort}`"));
            }
            let id =
                self.add_variable(name, &sort, core::TheoryVariableRoleV1::Input, &entry_path)?;
            self.variables[id.0 as usize].context_index =
                Some(u32::try_from(index).map_err(|_| {
                    ValueDecodeError::new(&entry_path, "context index limit exceeded")
                })?);
        }
        Ok(())
    }

    fn compile_pattern(
        &mut self,
        value: &RhoValue,
        expected: Option<String>,
        side: Side,
        path: &str,
    ) -> Result<core::TheoryTermId, ValueDecodeError> {
        enum Task<'a> {
            Visit {
                value: &'a RhoValue,
                expected: Option<String>,
                side: Side,
                allow_map_splice: bool,
                path: String,
            },
            FinishConstructor {
                name: String,
                sort: String,
                arity: usize,
            },
            FinishAbstraction {
                entered: EnteredAbstraction,
                sort: String,
            },
            FinishSubstitution {
                sort: String,
            },
            FinishProduct {
                sort: String,
                arity: usize,
            },
            PrepareMapSources {
                sources: Vec<(&'a RhoValue, String)>,
                parameters: Vec<core::TheoryVariableId>,
                side: Side,
                path: String,
            },
            VisitMapSource {
                value: &'a RhoValue,
                expected: String,
                side: Side,
                extraction: bool,
                path: String,
            },
            FinishMap {
                sort: String,
                source_count: usize,
                parameters: Vec<core::TheoryVariableId>,
                value_base: usize,
                bindings: Vec<(String, Option<core::TheoryVariableId>)>,
            },
            FinishCollection {
                sort: String,
                count: usize,
                remainder: Option<core::TheoryVariableId>,
                pathmap_mode: Option<core::PathMapModeV1>,
            },
        }

        let mut tasks = vec![Task::Visit {
            value,
            expected,
            side,
            allow_map_splice: false,
            path: path.to_string(),
        }];
        let mut values = Vec::<core::TheoryTermId>::new();
        while let Some(task) = tasks.pop() {
            match task {
                Task::Visit {
                    value: RhoValue::String(name),
                    expected,
                    side,
                    allow_map_splice: _,
                    path,
                } => {
                    let sort = match expected {
                        Some(sort) => sort,
                        None => self
                            .variable_ids
                            .get(name)
                            .and_then(|id| self.variables.get(id.0 as usize))
                            .map(|variable| variable.sort.clone())
                            .ok_or_else(|| {
                                ValueDecodeError::new(
                                    &path,
                                    format!("cannot infer sort of variable `{name}`"),
                                )
                            })?,
                    };
                    let variable = match side {
                        Side::Left => self.add_or_constrain_input(
                            name,
                            &sort,
                            core::TheoryVariableRoleV1::Input,
                            &path,
                        )?,
                        Side::Right => self.require_variable(name, &sort, &path)?,
                    };
                    values.push(self.push_term(
                        sort,
                        core::TheoryTermFormV1::Variable(variable),
                        &path,
                    )?);
                },
                Task::Visit {
                    value,
                    expected,
                    side,
                    allow_map_splice,
                    path,
                } => {
                    let tagged = expect_list(value, &path)?;
                    let tag = tagged
                        .first()
                        .ok_or_else(|| ValueDecodeError::new(&path, "empty pattern node"))?;
                    let tag = expect_nonempty_string(tag, &format!("{path}[0]"))?;
                    match tag {
                        "eval" => {
                            if tagged.len() != 3 {
                                return error(
                                    &path,
                                    "canonical executable substitution requires [\"eval\", abstraction, argument]",
                                );
                            }
                            let codomain = expected.ok_or_else(|| {
                                ValueDecodeError::new(
                                    &path,
                                    "substitution result needs an expected sort",
                                )
                            })?;
                            let domain = self.infer_root_sort(&tagged[2], &format!("{path}[2]"))?;
                            let function = self.signature.function_sort(
                                &domain,
                                &codomain,
                                false,
                                &path,
                            )?;
                            tasks.push(Task::FinishSubstitution { sort: codomain });
                            tasks.push(Task::Visit {
                                value: &tagged[2],
                                expected: Some(domain),
                                side,
                                allow_map_splice: false,
                                path: format!("{path}[2]"),
                            });
                            tasks.push(Task::Visit {
                                value: &tagged[1],
                                expected: Some(function),
                                side,
                                allow_map_splice: false,
                                path: format!("{path}[1]"),
                            });
                        },
                        "^" => {
                            require_len(tagged, 3, &path)?;
                            let function = expected.ok_or_else(|| {
                                ValueDecodeError::new(
                                    &path,
                                    "abstraction needs an expected function sort",
                                )
                            })?;
                            let (domain, codomain) = match self.signature.sort(&function) {
                                Some(core::TheorySortV1 {
                                    kind: core::TheorySortKindV1::Function {
                                        domain,
                                        codomain,
                                        multiple: false,
                                    },
                                    ..
                                }) => (domain.clone(), codomain.clone()),
                                _ => return error(&path, format!("`{function}` is not a unary function sort")),
                            };
                            let name = expect_nonempty_string(&tagged[1], &format!("{path}[1]"))?;
                            let entered = self.enter_abstraction(name, &domain, side, &format!("{path}[1]"))?;
                            tasks.push(Task::FinishAbstraction { entered, sort: function });
                            tasks.push(Task::Visit {
                                value: &tagged[2],
                                expected: Some(codomain),
                                side,
                                allow_map_splice: false,
                                path: format!("{path}[2]"),
                            });
                        },
                        "coll" | "coll_typed" => {
                            let (elements_index, remainder_index, mode_index, explicit_element) =
                                if tag == "coll" {
                                    if !matches!(tagged.len(), 3 | 4) {
                                        return error(
                                            &path,
                                            "coll expects elements, remainder, and an optional PathMap mode",
                                        );
                                    }
                                    (1, 2, (tagged.len() == 4).then_some(3), None)
                                } else {
                                    if !matches!(tagged.len(), 4 | 5) {
                                        return error(
                                            &path,
                                            "coll_typed expects an element sort, elements, remainder, and an optional PathMap mode",
                                        );
                                    }
                                    (
                                        2,
                                        3,
                                        (tagged.len() == 5).then_some(4),
                                        Some(expect_nonempty_string(
                                            &tagged[1],
                                            &format!("{path}[1]"),
                                        )?),
                                    )
                                };
                            let sort = match expected {
                                Some(sort) => sort,
                                None => self.unique_collection_sort(explicit_element, &path)?,
                            };
                            let pathmap_mode = mode_index
                                .map(|index| {
                                    decode_pathmap_mode(
                                        &tagged[index],
                                        &format!("{path}[{index}]"),
                                    )
                                })
                                .transpose()?
                                .flatten();
                            let (kind, key_sort, declared_element_sort) = match self.signature.sort(&sort) {
                                Some(core::TheorySortV1 {
                                    kind: core::TheorySortKindV1::Collection { kind, key, element },
                                    ..
                                }) => (*kind, key.clone(), element.clone()),
                                _ => return error(&path, format!("`{sort}` is not a collection sort")),
                            };
                            if kind != core::CollectionKind::PathMap && pathmap_mode.is_some() {
                                return error(
                                    &path,
                                    "only a PathMap collection may carry PathMap mode evidence",
                                );
                            }
                            let element_sort = match (kind, pathmap_mode) {
                                (
                                    core::CollectionKind::PathMap,
                                    Some(core::PathMapModeV1::Set),
                                ) => key_sort.ok_or_else(|| {
                                    ValueDecodeError::new(
                                        &path,
                                        "set-mode PathMap sort has no declared key sort",
                                    )
                                })?,
                                _ => declared_element_sort,
                            };
                            if explicit_element.is_some_and(|explicit| explicit != element_sort) {
                                return error(
                                    &path,
                                    format!("collection element sort is `{element_sort}`"),
                                );
                            }
                            let elements = expect_list(&tagged[elements_index], &format!("{path}[{elements_index}]"))?;
                            let remainder = match &tagged[remainder_index] {
                                RhoValue::Nil => None,
                                RhoValue::String(name) => Some(match side {
                                    Side::Left => self.add_or_constrain_input(
                                        name,
                                        &sort,
                                        core::TheoryVariableRoleV1::Remainder,
                                        &format!("{path}[{remainder_index}]"),
                                    )?,
                                    Side::Right => self.require_variable(
                                        name,
                                        &sort,
                                        &format!("{path}[{remainder_index}]"),
                                    )?,
                                }),
                                _ => return error(
                                    format!("{path}[{remainder_index}]"),
                                    "collection remainder must be a variable or Nil",
                                ),
                            };
                            tasks.push(Task::FinishCollection {
                                sort: sort.clone(),
                                count: elements.len(),
                                remainder,
                                pathmap_mode,
                            });
                            for (index, element) in elements.iter().enumerate().rev() {
                                let expected = if pattern_tag_is(element, "pmap") {
                                    // A comprehension is a splice, not one
                                    // element of the enclosing collection.
                                    sort.clone()
                                } else {
                                    element_sort.clone()
                                };
                                tasks.push(Task::Visit {
                                    value: element,
                                    expected: Some(expected),
                                    side,
                                    allow_map_splice: pattern_tag_is(element, "pmap"),
                                    path: format!("{path}[{elements_index}][{index}]"),
                                });
                            }
                        },
                        "lit" => {
                            require_len(tagged, 3, &path)?;
                            let declared = theory_literal_carrier(
                                &crate::schema::decode_carrier(
                                    &tagged[1],
                                    &format!("{path}[1]"),
                                )?,
                            )
                            .ok_or_else(|| {
                                ValueDecodeError::new(
                                    format!("{path}[1]"),
                                    "literal pattern requires a scalar carrier",
                                )
                            })?;
                            let literal = scalar_literal(&tagged[2], &format!("{path}[2]"))?;
                            let actual = literal_carrier(&literal);
                            if &declared != actual {
                                return error(
                                    format!("{path}[2]"),
                                    format!(
                                        "literal value has carrier `{actual:?}`, declared `{declared:?}`"
                                    ),
                                );
                            }
                            let sort = match expected {
                                Some(sort) => {
                                    let accepted = self.signature.sort(&sort).is_some_and(|sort| {
                                        matches!(
                                            &sort.kind,
                                            core::TheorySortKindV1::Syntax { literal: Some(carrier) }
                                                if carrier == &declared
                                        )
                                    });
                                    if !accepted {
                                        return error(
                                            &path,
                                            format!(
                                                "sort `{sort}` does not admit the `{declared:?}` literal carrier"
                                            ),
                                        );
                                    }
                                    sort
                                },
                                None => self.signature.unique_literal_sort(&literal, &path)?,
                            };
                            values.push(self.push_term(
                                sort,
                                core::TheoryTermFormV1::Literal(literal),
                                &path,
                            )?);
                        },
                        "product" => {
                            let sort = expected.ok_or_else(|| {
                                ValueDecodeError::new(
                                    &path,
                                    "product needs an expected product sort",
                                )
                            })?;
                            let factors = match self.signature.sort(&sort) {
                                Some(core::TheorySortV1 {
                                    kind: core::TheorySortKindV1::Product { factors },
                                    ..
                                }) => factors.clone(),
                                _ => {
                                    return error(
                                        &path,
                                        format!("`{sort}` is not a product sort"),
                                    );
                                },
                            };
                            if tagged.len().saturating_sub(1) != factors.len() {
                                return error(
                                    &path,
                                    format!(
                                        "product sort `{sort}` expects {} factors, found {}",
                                        factors.len(),
                                        tagged.len().saturating_sub(1)
                                    ),
                                );
                            }
                            tasks.push(Task::FinishProduct {
                                sort,
                                arity: factors.len(),
                            });
                            for (index, (factor, factor_sort)) in
                                tagged[1..].iter().zip(factors).enumerate().rev()
                            {
                                tasks.push(Task::Visit {
                                    value: factor,
                                    expected: Some(factor_sort),
                                    side,
                                    allow_map_splice: false,
                                    path: format!("{path}[{}]", index + 1),
                                });
                            }
                        },
                        "pzip" => {
                            return error(
                                &path,
                                "pzip is collection-comprehension metasyntax and is valid only as the source of pmap",
                            );
                        },
                        "pmap" => {
                            if !allow_map_splice {
                                return error(
                                    &path,
                                    "pmap is collection-splice metasyntax and is valid only as an element of coll or coll_typed",
                                );
                            }
                            require_len(tagged, 4, &path)?;
                            let sort = expected.ok_or_else(|| {
                                ValueDecodeError::new(
                                    &path,
                                    "pmap needs an expected target collection sort",
                                )
                            })?;
                            let target_element = match self.signature.sort(&sort) {
                                Some(core::TheorySortV1 {
                                    kind: core::TheorySortKindV1::Collection {
                                        element, ..
                                    },
                                    ..
                                }) => element.clone(),
                                _ => {
                                    return error(
                                        &path,
                                        format!("`{sort}` is not a collection sort"),
                                    );
                                },
                            };
                            let parameter_values =
                                expect_list(&tagged[2], &format!("{path}[2]"))?;
                            if parameter_values.is_empty() {
                                return error(&path, "pmap requires at least one parameter");
                            }
                            let mut parameter_names = Vec::with_capacity(parameter_values.len());
                            let mut local_names = BTreeSet::new();
                            for (index, parameter) in parameter_values.iter().enumerate() {
                                let parameter_path = format!("{path}[2][{index}]");
                                let name = expect_nonempty_string(parameter, &parameter_path)?;
                                if !local_names.insert(name.to_string()) {
                                    return error(
                                        parameter_path,
                                        format!("duplicate pmap parameter `{name}`"),
                                    );
                                }
                                parameter_names.push(name.to_string());
                            }
                            let (sources, source_paths) = pmap_sources(&tagged[1], &path)?;
                            let EnteredMapBinders {
                                parameters,
                                previous_bindings: bindings,
                            } = self.enter_map_binders(&parameter_names, &path)?;
                            let source_tasks = sources
                                .into_iter()
                                .zip(source_paths)
                                .collect::<Vec<_>>();
                            tasks.push(Task::FinishMap {
                                sort,
                                source_count: source_tasks.len(),
                                parameters: parameters.clone(),
                                value_base: values.len(),
                                bindings,
                            });
                            tasks.push(Task::PrepareMapSources {
                                sources: source_tasks,
                                parameters,
                                side,
                                path: path.clone(),
                            });
                            tasks.push(Task::Visit {
                                value: &tagged[3],
                                expected: Some(target_element),
                                side,
                                allow_map_splice: false,
                                path: format!("{path}[3]"),
                            });
                        },
                        "^*" => {
                            return error(
                                &path,
                                format!(
                                    "metasyntax `{tag}` is outside the executable Greg/Mike RuleAstV1 surface"
                                ),
                            )
                        },
                        constructor => {
                            let declaration = self.signature.constructors.get(constructor).ok_or_else(|| {
                                ValueDecodeError::new(
                                    &path,
                                    format!("unknown constructor `{constructor}`"),
                                )
                            })?;
                            if tagged.len() - 1 != declaration.domain.len() {
                                return error(
                                    &path,
                                    format!(
                                        "constructor `{constructor}` expects {} arguments, found {}",
                                        declaration.domain.len(),
                                        tagged.len() - 1
                                    ),
                                );
                            }
                            if expected.as_ref().is_some_and(|sort| sort != &declaration.codomain) {
                                return error(
                                    &path,
                                    format!(
                                        "constructor `{constructor}` returns `{}`, expected `{}`",
                                        declaration.codomain,
                                        expected.as_deref().unwrap_or_default()
                                    ),
                                );
                            }
                            tasks.push(Task::FinishConstructor {
                                name: constructor.to_string(),
                                sort: declaration.codomain.clone(),
                                arity: declaration.domain.len(),
                            });
                            for (index, (argument, sort)) in tagged[1..]
                                .iter()
                                .zip(&declaration.domain)
                                .enumerate()
                                .rev()
                            {
                                tasks.push(Task::Visit {
                                    value: argument,
                                    expected: Some(sort.clone()),
                                    side,
                                    allow_map_splice: false,
                                    path: format!("{path}[{}]", index + 1),
                                });
                            }
                        },
                    }
                },
                Task::FinishConstructor { name, sort, arity } => {
                    let start = values.len().checked_sub(arity).ok_or_else(|| {
                        ValueDecodeError::new(path, "constructor result stack underflow")
                    })?;
                    let arguments = values.drain(start..).collect();
                    values.push(self.push_term(
                        sort,
                        core::TheoryTermFormV1::Constructor { constructor: name, arguments },
                        path,
                    )?);
                },
                Task::FinishAbstraction { entered, sort } => {
                    let binder = entered.binder;
                    self.leave_abstraction(entered);
                    let body = values.pop().ok_or_else(|| {
                        ValueDecodeError::new(path, "abstraction result stack underflow")
                    })?;
                    values.push(self.push_term(
                        sort,
                        core::TheoryTermFormV1::Abstraction { binder, body },
                        path,
                    )?);
                },
                Task::FinishSubstitution { sort } => {
                    let argument = values.pop().ok_or_else(|| {
                        ValueDecodeError::new(path, "substitution argument stack underflow")
                    })?;
                    let abstraction = values.pop().ok_or_else(|| {
                        ValueDecodeError::new(path, "substitution abstraction stack underflow")
                    })?;
                    values.push(self.push_term(
                        sort,
                        core::TheoryTermFormV1::Substitution { abstraction, argument },
                        path,
                    )?);
                },
                Task::FinishProduct { sort, arity } => {
                    let start = values.len().checked_sub(arity).ok_or_else(|| {
                        ValueDecodeError::new(path, "product result stack underflow")
                    })?;
                    let factors = values.drain(start..).collect();
                    values.push(self.push_term(
                        sort,
                        core::TheoryTermFormV1::Product { factors },
                        path,
                    )?);
                },
                Task::PrepareMapSources { sources, parameters, side, path } => {
                    if sources.len() > 1 && parameters.len() != sources.len() {
                        return error(
                            &path,
                            format!(
                                "pzip has {} sources but pmap declares {} parameters",
                                sources.len(),
                                parameters.len()
                            ),
                        );
                    }
                    let mut source_sorts = Vec::with_capacity(sources.len());
                    for (index, (value, source_path)) in sources.iter().enumerate() {
                        let known = match value {
                            RhoValue::String(name) => self
                                .variable_ids
                                .get(name)
                                .and_then(|id| self.variables.get(id.0 as usize))
                                .filter(|variable| !variable.sort.is_empty())
                                .map(|variable| variable.sort.clone()),
                            _ => Some(self.infer_root_sort(value, source_path)?),
                        };
                        if known.is_none() && !(side == Side::Left && index > 0) {
                            return error(
                                source_path,
                                "the pmap driver must be bound before the comprehension",
                            );
                        }
                        if let Some(source_sort) = &known {
                            let (kind, element) = match self.signature.sort(source_sort) {
                                Some(core::TheorySortV1 {
                                    kind: core::TheorySortKindV1::Collection { kind, element, .. },
                                    ..
                                }) => (*kind, element.clone()),
                                _ => {
                                    return error(
                                        source_path,
                                        format!("`{source_sort}` is not a collection sort"),
                                    );
                                },
                            };
                            if sources.len() > 1 && kind != core::CollectionKind::List {
                                return error(
                                    source_path,
                                    "every exact-pzip source must be an ordered List",
                                );
                            }
                            if sources.len() == 1 {
                                let expected = match self.signature.sort(&element) {
                                    Some(core::TheorySortV1 {
                                        kind: core::TheorySortKindV1::Product { factors },
                                        ..
                                    }) => factors.clone(),
                                    _ => vec![element],
                                };
                                if expected.len() != parameters.len() {
                                    return error(
                                        source_path,
                                        format!(
                                            "pmap source supplies {} fields but {} parameters were declared",
                                            expected.len(),
                                            parameters.len()
                                        ),
                                    );
                                }
                                for (parameter, expected) in parameters.iter().zip(expected) {
                                    self.constrain_variable(*parameter, &expected, source_path)?;
                                }
                            } else {
                                self.constrain_variable(parameters[index], &element, source_path)?;
                            }
                        }
                        source_sorts.push(known);
                    }

                    let mut parameter_sorts = Vec::with_capacity(parameters.len());
                    for parameter in &parameters {
                        let variable =
                            self.variables.get(parameter.0 as usize).ok_or_else(|| {
                                ValueDecodeError::new(
                                    &path,
                                    format!("unknown pmap parameter #{}", parameter.0),
                                )
                            })?;
                        if variable.sort.is_empty() {
                            return error(
                                &path,
                                format!(
                                    "cannot infer sort of pmap parameter #{} from its body or source",
                                    parameter.0
                                ),
                            );
                        }
                        parameter_sorts.push(variable.sort.clone());
                    }
                    for (index, source_sort) in source_sorts.iter_mut().enumerate() {
                        if source_sort.is_none() {
                            *source_sort = Some(self.unique_collection_sort_with_kind(
                                core::CollectionKind::List,
                                &parameter_sorts[index],
                                &path,
                            )?);
                        }
                    }
                    let source_sorts = source_sorts
                        .into_iter()
                        .enumerate()
                        .map(|(index, sort)| {
                            sort.ok_or_else(|| {
                                ValueDecodeError::new(
                                    &path,
                                    format!("could not resolve pmap source sort #{index}"),
                                )
                            })
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    for (index, ((value, source_path), expected)) in
                        sources.into_iter().zip(source_sorts).enumerate().rev()
                    {
                        tasks.push(Task::VisitMapSource {
                            value,
                            expected,
                            side,
                            extraction: index > 0,
                            path: source_path,
                        });
                    }
                },
                Task::VisitMapSource { value, expected, side, extraction, path } => {
                    let unbound_extraction = match value {
                        RhoValue::String(name) => {
                            side == Side::Left
                                && extraction
                                && !self.variable_ids.contains_key(name)
                        },
                        _ => false,
                    };
                    if unbound_extraction {
                        let RhoValue::String(name) = value else {
                            return error(&path, "invalid pmap extraction source");
                        };
                        let variable = self.add_variable(
                            name,
                            &expected,
                            core::TheoryVariableRoleV1::Derived,
                            &path,
                        )?;
                        values.push(self.push_term(
                            expected,
                            core::TheoryTermFormV1::Variable(variable),
                            &path,
                        )?);
                    } else {
                        // Every driver and every non-variable correlated
                        // source must already be available.  Compiling it as
                        // a right-side reference enforces that dataflow while
                        // retaining the enclosing rule side on the Map node.
                        tasks.push(Task::Visit {
                            value,
                            expected: Some(expected),
                            side: Side::Right,
                            allow_map_splice: false,
                            path,
                        });
                    }
                },
                Task::FinishMap {
                    sort,
                    source_count,
                    parameters,
                    value_base,
                    bindings,
                } => {
                    let expected = value_base
                        .checked_add(source_count)
                        .and_then(|count| count.checked_add(1))
                        .ok_or_else(|| ValueDecodeError::new(path, "pmap value count overflow"))?;
                    if values.len() != expected {
                        return error(path, "pmap result stack shape mismatch");
                    }
                    let mut compiled = values.drain(value_base..);
                    let body = compiled.next().ok_or_else(|| {
                        ValueDecodeError::new(path, "pmap body result stack underflow")
                    })?;
                    let sources = compiled.collect::<Vec<_>>();
                    for (name, previous) in bindings.into_iter().rev() {
                        if let Some(previous) = previous {
                            self.variable_ids.insert(name, previous);
                        } else {
                            self.variable_ids.remove(&name);
                        }
                    }
                    values.push(self.push_term(
                        sort,
                        core::TheoryTermFormV1::Map { sources, parameters, body },
                        path,
                    )?);
                },
                Task::FinishCollection { sort, count, remainder, pathmap_mode } => {
                    let start = values.len().checked_sub(count).ok_or_else(|| {
                        ValueDecodeError::new(path, "collection result stack underflow")
                    })?;
                    let elements = values.drain(start..).collect();
                    values.push(self.push_term(
                        sort,
                        core::TheoryTermFormV1::Collection { elements, remainder, pathmap_mode },
                        path,
                    )?);
                },
            }
        }
        if values.len() != 1 {
            return error(path, "pattern compiler did not produce exactly one root");
        }
        Ok(values.pop().expect("checked one pattern root"))
    }

    fn compile_premises(
        &mut self,
        value: Option<&RhoValue>,
        allow_transition: bool,
        path: &str,
    ) -> Result<(), ValueDecodeError> {
        let Some(value) = value else { return Ok(()) };
        for (index, premise) in expect_list(value, path)?.iter().enumerate() {
            let root =
                self.compile_premise(premise, allow_transition, &format!("{path}[{index}]"))?;
            self.premise_roots.push(root);
        }
        Ok(())
    }

    fn compile_premise(
        &mut self,
        value: &RhoValue,
        allow_transition: bool,
        path: &str,
    ) -> Result<core::TheoryPremiseId, ValueDecodeError> {
        enum Task<'a> {
            Visit(&'a RhoValue, String),
            FinishForAll {
                collection: core::TheoryVariableId,
                parameter: core::TheoryVariableId,
                scope_start: usize,
            },
        }
        let mut tasks = vec![Task::Visit(value, path.to_string())];
        let mut values = Vec::new();
        while let Some(task) = tasks.pop() {
            let form = match task {
                Task::Visit(value, path) => {
                    let tagged = expect_list(value, &path)?;
                    let tag = tagged
                        .first()
                        .ok_or_else(|| ValueDecodeError::new(&path, "empty premise"))?;
                    match expect_nonempty_string(tag, &format!("{path}[0]"))? {
                        tag @ ("fresh" | "fresh_rest") => {
                            require_len(tagged, 3, &path)?;
                            let variable =
                                self.require_named_variable(&tagged[1], &format!("{path}[1]"))?;
                            let target =
                                self.require_named_variable(&tagged[2], &format!("{path}[2]"))?;
                            core::TheoryPremiseFormV1::Freshness {
                                variable,
                                target,
                                remainder: tag == "fresh_rest",
                            }
                        },
                        "~>" => {
                            if !allow_transition {
                                return error(
                                    &path,
                                    "transition premises are not admissible in equations",
                                );
                            }
                            require_len(tagged, 3, &path)?;
                            let source_name =
                                expect_nonempty_string(&tagged[1], &format!("{path}[1]"))?;
                            let target_name =
                                expect_nonempty_string(&tagged[2], &format!("{path}[2]"))?;
                            let source =
                                self.variable_ids.get(source_name).copied().ok_or_else(|| {
                                    ValueDecodeError::new(
                                        format!("{path}[1]"),
                                        format!(
                                            "transition source `{source_name}` is not available"
                                        ),
                                    )
                                })?;
                            if self.variable_ids.contains_key(target_name) {
                                return error(
                                    format!("{path}[2]"),
                                    format!("transition target `{target_name}` is already bound"),
                                );
                            }
                            let sort = self.variables[source.0 as usize].sort.clone();
                            let target = self.add_variable(
                                target_name,
                                &sort,
                                core::TheoryVariableRoleV1::Derived,
                                &format!("{path}[2]"),
                            )?;
                            core::TheoryPremiseFormV1::Transition { source, target }
                        },
                        "rel" => {
                            require_len(tagged, 3, &path)?;
                            let judgment =
                                expect_nonempty_string(&tagged[1], &format!("{path}[1]"))?
                                    .to_string();
                            let arguments = expect_list(&tagged[2], &format!("{path}[2]"))?;
                            let expected =
                                self.signature.judgments.get(&judgment).ok_or_else(|| {
                                    ValueDecodeError::new(
                                        format!("{path}[1]"),
                                        format!("unknown judgment `{judgment}`"),
                                    )
                                })?;
                            if arguments.len() != expected.len() {
                                return error(
                                    &path,
                                    format!(
                                        "judgment `{judgment}` expects {} arguments",
                                        expected.len()
                                    ),
                                );
                            }
                            let mut terms = Vec::new();
                            for (index, (argument, sort)) in
                                arguments.iter().zip(expected).enumerate()
                            {
                                let name = expect_nonempty_string(
                                    argument,
                                    &format!("{path}[2][{index}]"),
                                )?;
                                let variable = self.require_variable(
                                    name,
                                    sort,
                                    &format!("{path}[2][{index}]"),
                                )?;
                                terms.push(self.push_term(
                                    sort.clone(),
                                    core::TheoryTermFormV1::Variable(variable),
                                    &path,
                                )?);
                            }
                            core::TheoryPremiseFormV1::Judgment(core::JudgmentAtomV1 {
                                judgment,
                                terms,
                            })
                        },
                        "forall" => {
                            require_len(tagged, 4, &path)?;
                            let collection_name =
                                expect_nonempty_string(&tagged[1], &format!("{path}[1]"))?;
                            let collection = self
                                .variable_ids
                                .get(collection_name)
                                .copied()
                                .ok_or_else(|| {
                                    ValueDecodeError::new(
                                        format!("{path}[1]"),
                                        format!("unknown collection variable `{collection_name}`"),
                                    )
                                })?;
                            let collection_sort =
                                self.variables[collection.0 as usize].sort.clone();
                            let element_sort = match self.signature.sort(&collection_sort) {
                                Some(core::TheorySortV1 {
                                    kind: core::TheorySortKindV1::Collection { element, .. },
                                    ..
                                }) => element.clone(),
                                _ => {
                                    return error(
                                        format!("{path}[1]"),
                                        format!("`{collection_name}` is not collection-sorted"),
                                    )
                                },
                            };
                            let parameter_name =
                                expect_nonempty_string(&tagged[2], &format!("{path}[2]"))?;
                            if self.variable_ids.contains_key(parameter_name) {
                                return error(
                                    format!("{path}[2]"),
                                    format!("quantified variable `{parameter_name}` shadows an existing variable"),
                                );
                            }
                            let scope_start = self.variables.len();
                            let parameter = self.add_variable(
                                parameter_name,
                                &element_sort,
                                core::TheoryVariableRoleV1::Quantified,
                                &format!("{path}[2]"),
                            )?;
                            tasks.push(Task::FinishForAll { collection, parameter, scope_start });
                            tasks.push(Task::Visit(&tagged[3], format!("{path}[3]")));
                            continue;
                        },
                        "guard" => {
                            require_len(tagged, 2, &path)?;
                            core::TheoryPremiseFormV1::Guard(crate::schema::to_core_value(
                                &tagged[1],
                            ))
                        },
                        "intrinsic" => {
                            let shape = decode_intrinsic_shape(value, &path)?;
                            let mut input_ids = Vec::with_capacity(shape.inputs.len());
                            for (index, name) in shape.inputs.iter().copied().enumerate() {
                                input_ids.push(*self.variable_ids.get(name).ok_or_else(|| {
                                    ValueDecodeError::new(
                                        format!("{path}[1].inputs[{index}]"),
                                        format!("intrinsic input `{name}` is not available"),
                                    )
                                })?);
                            }
                            let mut output_names = BTreeSet::new();
                            for (index, (name, sort)) in shape.outputs.iter().enumerate() {
                                let output_path = format!("{path}[1].outputs[{index}]");
                                if self.signature.sort(sort).is_none() {
                                    return error(
                                        &output_path,
                                        format!("unknown theory sort `{sort}`"),
                                    );
                                }
                                if self.variable_ids.contains_key(*name)
                                    || !output_names.insert(*name)
                                {
                                    return error(
                                        &output_path,
                                        format!("intrinsic output `{name}` is not fresh"),
                                    );
                                }
                            }
                            let mut output_ids = Vec::with_capacity(shape.outputs.len());
                            for (index, (name, sort)) in shape.outputs.iter().enumerate() {
                                output_ids.push(self.add_variable(
                                    name,
                                    sort,
                                    core::TheoryVariableRoleV1::Derived,
                                    &format!("{path}[1].outputs[{index}]"),
                                )?);
                            }
                            core::TheoryPremiseFormV1::Intrinsic(match shape.opcode {
                                IntrinsicOpcode::ExactTermEq => {
                                    core::TheoryIntrinsicV1::ExactTermEq {
                                        left: input_ids[0],
                                        right: input_ids[1],
                                        output: output_ids[0],
                                    }
                                },
                                IntrinsicOpcode::Utf8AtEnd => core::TheoryIntrinsicV1::Utf8AtEnd {
                                    text: input_ids[0],
                                    cursor: input_ids[1],
                                    output: output_ids[0],
                                },
                                IntrinsicOpcode::Utf8ScalarAt => {
                                    core::TheoryIntrinsicV1::Utf8ScalarAt {
                                        text: input_ids[0],
                                        cursor: input_ids[1],
                                        scalar: output_ids[0],
                                        next_cursor: output_ids[1],
                                    }
                                },
                                IntrinsicOpcode::Utf8Slice => core::TheoryIntrinsicV1::Utf8Slice {
                                    text: input_ids[0],
                                    start: input_ids[1],
                                    end: input_ids[2],
                                    output: output_ids[0],
                                },
                                IntrinsicOpcode::CheckedNatAdd => {
                                    core::TheoryIntrinsicV1::CheckedNatAdd {
                                        left: input_ids[0],
                                        right: input_ids[1],
                                        output: output_ids[0],
                                    }
                                },
                                IntrinsicOpcode::Utf8ConcatMany => {
                                    core::TheoryIntrinsicV1::Utf8ConcatMany {
                                        pieces: input_ids[0],
                                        output: output_ids[0],
                                    }
                                },
                            })
                        },
                        tag => return error(&path, format!("unknown premise tag `{tag}`")),
                    }
                },
                Task::FinishForAll { collection, parameter, scope_start } => {
                    let body = values.pop().ok_or_else(|| {
                        ValueDecodeError::new(path, "forall premise result stack underflow")
                    })?;
                    for variable in self.variables.get(scope_start..).unwrap_or_default() {
                        if self.variable_ids.get(&variable.name) == Some(&variable.id) {
                            self.variable_ids.remove(&variable.name);
                        }
                    }
                    if self.variables.get(parameter.0 as usize).is_none() {
                        return error(
                            path,
                            "forall premise parameter was not retained in its arena",
                        );
                    }
                    core::TheoryPremiseFormV1::ForAll { collection, parameter, body }
                },
            };
            if self.premises.len() >= self.limits.max_premise_nodes as usize {
                return error(path, "premise-node limit exceeded");
            }
            let id = core::TheoryPremiseId(self.premises.len() as u32);
            self.premises.push(core::TheoryPremiseNodeV1 { form });
            values.push(id);
        }
        if values.len() != 1 {
            return error(path, "premise compiler did not produce exactly one root");
        }
        Ok(values.pop().expect("checked one premise root"))
    }

    fn infer_root_sort(&self, value: &RhoValue, path: &str) -> Result<String, ValueDecodeError> {
        match value {
            RhoValue::String(name) => self
                .variable_ids
                .get(name)
                .and_then(|id| self.variables.get(id.0 as usize))
                .map(|variable| variable.sort.clone())
                .ok_or_else(|| {
                    ValueDecodeError::new(path, format!("cannot infer sort of `{name}`"))
                }),
            RhoValue::List(values) => {
                let tag = values
                    .first()
                    .ok_or_else(|| ValueDecodeError::new(path, "empty pattern node"))?;
                let tag = expect_nonempty_string(tag, &format!("{path}[0]"))?;
                if tag == "lit" {
                    require_len(values, 3, path)?;
                    return self.signature.unique_literal_sort(
                        &scalar_literal(&values[2], &format!("{path}[2]"))?,
                        path,
                    );
                }
                self.signature
                    .constructors
                    .get(tag)
                    .map(|constructor| constructor.codomain.clone())
                    .ok_or_else(|| {
                        ValueDecodeError::new(path, format!("cannot infer root sort of `{tag}`"))
                    })
            },
            _ => error(path, "pattern must be a variable or tagged list"),
        }
    }

    fn unique_collection_sort(
        &self,
        explicit_element: Option<&str>,
        path: &str,
    ) -> Result<String, ValueDecodeError> {
        let mut matches = self.signature.sorts.iter().filter(|sort| {
            matches!(
                &sort.kind,
                core::TheorySortKindV1::Collection { element, .. }
                    if explicit_element.is_none_or(|expected| expected == element)
            )
        });
        let Some(first) = matches.next() else {
            return error(path, "no matching collection sort is declared");
        };
        if matches.next().is_some() {
            return error(
                path,
                "collection sort is ambiguous; an enclosing constructor must determine it",
            );
        }
        Ok(first.name.clone())
    }

    fn unique_collection_sort_with_kind(
        &self,
        kind: core::CollectionKind,
        element: &str,
        path: &str,
    ) -> Result<String, ValueDecodeError> {
        let mut matches = self.signature.sorts.iter().filter(|sort| {
            matches!(
                &sort.kind,
                core::TheorySortKindV1::Collection {
                    kind: candidate_kind,
                    element: candidate_element,
                    ..
                } if *candidate_kind == kind && candidate_element == element
            )
        });
        let Some(first) = matches.next() else {
            return error(
                path,
                format!("no declared {kind:?} collection has element sort `{element}`"),
            );
        };
        if matches.next().is_some() {
            return error(
                path,
                format!("{kind:?} collection sort for element `{element}` is ambiguous"),
            );
        }
        Ok(first.name.clone())
    }

    fn dependency_snapshot(
        &mut self,
        path: &str,
    ) -> Result<Vec<core::TheoryVariableId>, ValueDecodeError> {
        let references = self
            .scope_references
            .checked_add(self.active_scope.len())
            .filter(|count| *count <= self.limits.max_steps as usize)
            .ok_or_else(|| {
                ValueDecodeError::new(path, "variable dependency reference limit exceeded")
            })?;
        let snapshot = self.active_scope.clone();
        self.scope_references = references;
        Ok(snapshot)
    }

    fn enter_abstraction(
        &mut self,
        name: &str,
        sort: &str,
        side: Side,
        path: &str,
    ) -> Result<EnteredAbstraction, ValueDecodeError> {
        let mut previous = self.variable_ids.get(name).copied();
        let matched = previous.filter(|id| {
            let row = &self.variables[id.0 as usize];
            row.role == core::TheoryVariableRoleV1::Binder
                && !row.local_binder
                && !self.active_scope.contains(id)
                && self.terms.iter().any(|term| {
                    matches!(term.form,
                    core::TheoryTermFormV1::Abstraction { binder, .. } if binder == *id)
                })
        });
        let binder = if let Some(id) = matched {
            self.constrain_variable(id, sort, path)?;
            id
        } else if previous.is_none() && matches!(side, Side::Left) {
            let id = self.add_variable(name, sort, core::TheoryVariableRoleV1::Binder, path)?;
            previous = Some(id);
            id
        } else {
            if self.variables.len() >= self.limits.max_rule_variables as usize {
                return error(path, "rule-variable limit exceeded");
            }
            if self.signature.sort(sort).is_none() {
                return error(path, format!("unknown theory sort `{sort}`"));
            }
            let id = core::TheoryVariableId(self.variables.len() as u32);
            let canonical_name = format!("$binder#{}", id.0);
            if self.variable_names.contains(&canonical_name) {
                return error(path, "canonical abstraction binder identity collision");
            }
            let dependency_scope = self.dependency_snapshot(path)?;
            self.variable_names.insert(canonical_name.clone());
            self.variables.push(core::TheoryVariableV1 {
                id,
                name: canonical_name,
                sort: sort.to_string(),
                role: core::TheoryVariableRoleV1::Binder,
                context_index: None,
                binding_role: core::rewrite_family::binding_roles::BindingRole::OrdinaryValue,
                dependency_scope,
                local_binder: true,
            });
            id
        };
        let scope_len = self.active_scope.len();
        self.variable_ids.insert(name.to_string(), binder);
        self.active_scope.push(binder);
        Ok(EnteredAbstraction {
            binder,
            name: name.to_string(),
            previous,
            scope_len,
        })
    }

    fn leave_abstraction(&mut self, entered: EnteredAbstraction) {
        self.active_scope.truncate(entered.scope_len);
        if let Some(previous) = entered.previous {
            self.variable_ids.insert(entered.name, previous);
        } else {
            self.variable_ids.remove(&entered.name);
        }
    }

    fn enter_map_binders(
        &mut self,
        names: &[String],
        path: &str,
    ) -> Result<EnteredMapBinders, ValueDecodeError> {
        if self.variables.len().saturating_add(names.len())
            > self.limits.max_rule_variables as usize
        {
            return error(path, "rule-variable limit exceeded");
        }
        if self
            .active_scope
            .len()
            .checked_mul(names.len())
            .and_then(|count| count.checked_add(self.scope_references))
            .is_none_or(|count| count > self.limits.max_steps as usize)
        {
            return error(path, "variable dependency reference limit exceeded");
        }
        let mut parameters = Vec::with_capacity(names.len());
        let mut bindings = Vec::with_capacity(names.len());
        for name in names {
            let id = core::TheoryVariableId(self.variables.len() as u32);
            let canonical_name = format!("$map#{}", id.0);
            if !self.variable_names.insert(canonical_name.clone()) {
                return error(path, "canonical pmap binder identity collision");
            }
            let dependency_scope = self.dependency_snapshot(path)?;
            let previous = self.variable_ids.insert(name.clone(), id);
            self.variables.push(core::TheoryVariableV1 {
                id,
                name: canonical_name,
                sort: String::new(),
                role: core::TheoryVariableRoleV1::Binder,
                context_index: None,
                binding_role:
                    mettail_grammar_core::rewrite_family::binding_roles::BindingRole::OrdinaryValue,
                dependency_scope,
                local_binder: false,
            });
            parameters.push(id);
            bindings.push((name.clone(), previous));
        }
        Ok(EnteredMapBinders { parameters, previous_bindings: bindings })
    }

    fn constrain_variable(
        &mut self,
        id: core::TheoryVariableId,
        sort: &str,
        path: &str,
    ) -> Result<(), ValueDecodeError> {
        if self.signature.sort(sort).is_none() {
            return error(path, format!("unknown theory sort `{sort}`"));
        }
        let variable = self.variables.get_mut(id.0 as usize).ok_or_else(|| {
            ValueDecodeError::new(path, format!("unknown theory variable #{}", id.0))
        })?;
        if variable.sort.is_empty() {
            variable.sort = sort.to_string();
        } else if variable.sort != sort {
            return error(
                path,
                format!("variable #{} has sort `{}`, expected `{sort}`", id.0, variable.sort),
            );
        }
        Ok(())
    }

    fn add_or_constrain_input(
        &mut self,
        name: &str,
        sort: &str,
        role: core::TheoryVariableRoleV1,
        path: &str,
    ) -> Result<core::TheoryVariableId, ValueDecodeError> {
        if let Some(id) = self.variable_ids.get(name).copied() {
            let variable = &mut self.variables[id.0 as usize];
            if variable.sort.is_empty() {
                if self.signature.sort(sort).is_none() {
                    return error(path, format!("unknown theory sort `{sort}`"));
                }
                variable.sort = sort.to_string();
            } else if variable.sort != sort {
                return error(
                    path,
                    format!("variable `{name}` has sort `{}`, expected `{sort}`", variable.sort),
                );
            }
            if variable.role == core::TheoryVariableRoleV1::Input {
                variable.role = role;
            } else if variable.role == core::TheoryVariableRoleV1::Binder
                && role == core::TheoryVariableRoleV1::Input
            {
                // A syntactic occurrence in a map body constrains the
                // lexically introduced binder; it does not change its role.
            } else if variable.role != role {
                return error(path, format!("variable `{name}` has incompatible rule roles"));
            }
            Ok(id)
        } else {
            self.add_variable(name, sort, role, path)
        }
    }

    fn add_variable(
        &mut self,
        name: &str,
        sort: &str,
        role: core::TheoryVariableRoleV1,
        path: &str,
    ) -> Result<core::TheoryVariableId, ValueDecodeError> {
        if self.variables.len() >= self.limits.max_rule_variables as usize {
            return error(path, "rule-variable limit exceeded");
        }
        if self.variable_names.contains(name) {
            return error(path, format!("duplicate variable `{name}`"));
        }
        if self.signature.sort(sort).is_none() {
            return error(path, format!("unknown theory sort `{sort}`"));
        }
        let dependency_scope = self.dependency_snapshot(path)?;
        let id = core::TheoryVariableId(self.variables.len() as u32);
        self.variable_names.insert(name.to_string());
        self.variable_ids.insert(name.to_string(), id);
        self.variables.push(core::TheoryVariableV1 {
            id,
            name: name.to_string(),
            sort: sort.to_string(),
            role,
            context_index: None,
            binding_role:
                mettail_grammar_core::rewrite_family::binding_roles::BindingRole::OrdinaryValue,
            dependency_scope,
            local_binder: false,
        });
        Ok(id)
    }

    fn require_variable(
        &mut self,
        name: &str,
        sort: &str,
        path: &str,
    ) -> Result<core::TheoryVariableId, ValueDecodeError> {
        let id = self.variable_ids.get(name).copied().ok_or_else(|| {
            ValueDecodeError::new(path, format!("unbound right-side variable `{name}`"))
        })?;
        let variable = &mut self.variables[id.0 as usize];
        if variable.sort.is_empty() {
            if self.signature.sort(sort).is_none() {
                return error(path, format!("unknown theory sort `{sort}`"));
            }
            variable.sort = sort.to_string();
        } else if variable.sort != sort {
            return error(
                path,
                format!("variable `{name}` has sort `{}`, expected `{sort}`", variable.sort),
            );
        }
        Ok(id)
    }

    fn require_named_variable(
        &self,
        value: &RhoValue,
        path: &str,
    ) -> Result<core::TheoryVariableId, ValueDecodeError> {
        let name = expect_nonempty_string(value, path)?;
        self.variable_ids
            .get(name)
            .copied()
            .ok_or_else(|| ValueDecodeError::new(path, format!("unknown rule variable `{name}`")))
    }

    fn push_term(
        &mut self,
        sort: String,
        form: core::TheoryTermFormV1,
        path: &str,
    ) -> Result<core::TheoryTermId, ValueDecodeError> {
        if self.terms.len() >= self.limits.max_term_nodes as usize {
            return error(path, "term-node limit exceeded");
        }
        let id = core::TheoryTermId(self.terms.len() as u32);
        self.terms.push(core::TheoryTermNodeV1 { sort, form });
        Ok(id)
    }

    fn term_sort(&self, term: core::TheoryTermId) -> Result<&str, ValueDecodeError> {
        self.terms
            .get(term.0 as usize)
            .map(|term| term.sort.as_str())
            .ok_or_else(|| ValueDecodeError::new(&self.rule, "compiled term root is missing"))
    }
}

pub(crate) fn decode_context_sort(
    value: &RhoValue,
    path: &str,
) -> Result<String, ValueDecodeError> {
    enum Task<'a> {
        Visit(&'a RhoValue, String),
        FinishUnary(&'static str),
        FinishBinary(&'static str),
        FinishArrow,
    }
    let mut tasks = vec![Task::Visit(value, path.to_string())];
    let mut values = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            Task::Visit(RhoValue::String(name), _) => values.push(name.clone()),
            Task::Visit(value, path) => {
                let tagged = expect_list(value, &path)?;
                let tag = tagged
                    .first()
                    .ok_or_else(|| ValueDecodeError::new(&path, "empty sort"))?;
                match expect_nonempty_string(tag, &format!("{path}[0]"))? {
                    "arrow" => {
                        require_len(tagged, 3, &path)?;
                        tasks.push(Task::FinishArrow);
                        tasks.push(Task::Visit(&tagged[2], format!("{path}[2]")));
                        tasks.push(Task::Visit(&tagged[1], format!("{path}[1]")));
                    },
                    tag @ ("bag" | "set" | "vec") => {
                        require_len(tagged, 2, &path)?;
                        let name = match tag {
                            "bag" => "HashBag",
                            "set" => "Set",
                            _ => "List",
                        };
                        tasks.push(Task::FinishUnary(name));
                        tasks.push(Task::Visit(&tagged[1], format!("{path}[1]")));
                    },
                    tag @ ("map" | "pathmap") => {
                        require_len(tagged, 3, &path)?;
                        let name = if tag == "map" { "Map" } else { "PathMap" };
                        tasks.push(Task::FinishBinary(name));
                        tasks.push(Task::Visit(&tagged[2], format!("{path}[2]")));
                        tasks.push(Task::Visit(&tagged[1], format!("{path}[1]")));
                    },
                    tag => return error(&path, format!("unknown type-expression tag `{tag}`")),
                }
            },
            Task::FinishUnary(name) => {
                let value = values.pop().expect("unary sort value is scheduled");
                values.push(format!("{name}({value})"));
            },
            Task::FinishBinary(name) => {
                let right = values.pop().expect("binary sort right value is scheduled");
                let left = values.pop().expect("binary sort left value is scheduled");
                values.push(format!("{name}({left},{right})"));
            },
            Task::FinishArrow => {
                let codomain = values.pop().expect("arrow codomain is scheduled");
                let domain = values.pop().expect("arrow domain is scheduled");
                values.push(format!("[{domain} -> {codomain}]"));
            },
        }
    }
    if values.len() != 1 {
        return error(path, "sort decoder did not produce exactly one value");
    }
    Ok(values.pop().expect("checked one sort value"))
}

fn scalar_literal(value: &RhoValue, path: &str) -> Result<core::TheoryLiteralV1, ValueDecodeError> {
    let literal = match value {
        RhoValue::String(value) => core::TheoryLiteralV1::String(value.clone()),
        RhoValue::Bytes(value) => core::TheoryLiteralV1::Bytes(value.clone()),
        RhoValue::Integer(value) => core::TheoryLiteralV1::Integer(*value),
        RhoValue::BigInt(value) => core::TheoryLiteralV1::BigInt(value.clone()),
        RhoValue::BigRat { numerator, denominator } => core::TheoryLiteralV1::BigRat {
            numerator: numerator.clone(),
            denominator: denominator.clone(),
        },
        RhoValue::FixedPoint { unscaled, scale } => core::TheoryLiteralV1::FixedPoint {
            unscaled: unscaled.clone(),
            scale: *scale,
        },
        RhoValue::FloatBits(value) => core::TheoryLiteralV1::FloatBits(*value),
        RhoValue::Boolean(value) => core::TheoryLiteralV1::Boolean(*value),
        RhoValue::Nil => core::TheoryLiteralV1::Unit,
        _ => return error(path, "theory literal must be scalar"),
    };
    if !core::is_canonical_theory_literal(&literal) {
        return error(path, "theory literal is not canonically encoded");
    }
    Ok(literal)
}

fn literal_carrier(literal: &core::TheoryLiteralV1) -> &core::TheoryLiteralCarrierV1 {
    static STRING: core::TheoryLiteralCarrierV1 = core::TheoryLiteralCarrierV1::String;
    static BYTES: core::TheoryLiteralCarrierV1 = core::TheoryLiteralCarrierV1::Bytes;
    static INTEGER: core::TheoryLiteralCarrierV1 = core::TheoryLiteralCarrierV1::Integer;
    static RATIONAL: core::TheoryLiteralCarrierV1 = core::TheoryLiteralCarrierV1::Rational;
    static FIXED_POINT: core::TheoryLiteralCarrierV1 = core::TheoryLiteralCarrierV1::FixedPoint;
    static FLOAT: core::TheoryLiteralCarrierV1 = core::TheoryLiteralCarrierV1::Float;
    static BOOLEAN: core::TheoryLiteralCarrierV1 = core::TheoryLiteralCarrierV1::Boolean;
    static UNIT: core::TheoryLiteralCarrierV1 = core::TheoryLiteralCarrierV1::Unit;
    match literal {
        core::TheoryLiteralV1::String(_) => &STRING,
        core::TheoryLiteralV1::Bytes(_) => &BYTES,
        core::TheoryLiteralV1::Integer(_) => &INTEGER,
        core::TheoryLiteralV1::BigInt(_) => &INTEGER,
        core::TheoryLiteralV1::BigRat { .. } => &RATIONAL,
        core::TheoryLiteralV1::FixedPoint { .. } => &FIXED_POINT,
        core::TheoryLiteralV1::FloatBits(_) => &FLOAT,
        core::TheoryLiteralV1::Boolean(_) => &BOOLEAN,
        core::TheoryLiteralV1::Unit => &UNIT,
    }
}

fn theory_literal_carrier(carrier: &core::Carrier) -> Option<core::TheoryLiteralCarrierV1> {
    Some(match carrier {
        core::Carrier::Dynamic | core::Carrier::Collection(_) => return None,
        core::Carrier::Builtin(core::BuiltinCarrier::Boolean) => {
            core::TheoryLiteralCarrierV1::Boolean
        },
        core::Carrier::Builtin(core::BuiltinCarrier::Integer) => {
            core::TheoryLiteralCarrierV1::Integer
        },
        core::Carrier::Builtin(core::BuiltinCarrier::Rational) => {
            core::TheoryLiteralCarrierV1::Rational
        },
        core::Carrier::Builtin(core::BuiltinCarrier::FixedPoint) => {
            core::TheoryLiteralCarrierV1::FixedPoint
        },
        core::Carrier::Builtin(core::BuiltinCarrier::Float) => core::TheoryLiteralCarrierV1::Float,
        core::Carrier::Builtin(core::BuiltinCarrier::String) => {
            core::TheoryLiteralCarrierV1::String
        },
        core::Carrier::Builtin(core::BuiltinCarrier::Bytes) => core::TheoryLiteralCarrierV1::Bytes,
        core::Carrier::Extern { urn } => core::TheoryLiteralCarrierV1::External(urn.clone()),
        core::Carrier::HostOpaque { stable_name } => {
            core::TheoryLiteralCarrierV1::HostOpaque(stable_name.clone())
        },
    })
}

fn expect_map<'a>(
    value: &'a RhoValue,
    path: &str,
) -> Result<&'a BTreeMap<String, RhoValue>, ValueDecodeError> {
    match value {
        RhoValue::Map(values) => Ok(values),
        _ => error(path, "expected map"),
    }
}

fn expect_list<'a>(value: &'a RhoValue, path: &str) -> Result<&'a [RhoValue], ValueDecodeError> {
    match value {
        RhoValue::List(values) => Ok(values),
        _ => error(path, "expected list"),
    }
}

fn expect_string<'a>(value: &'a RhoValue, path: &str) -> Result<&'a str, ValueDecodeError> {
    match value {
        RhoValue::String(value) => Ok(value),
        _ => error(path, "expected string"),
    }
}

fn expect_nonempty_string<'a>(
    value: &'a RhoValue,
    path: &str,
) -> Result<&'a str, ValueDecodeError> {
    let value = expect_string(value, path)?;
    if value.is_empty() {
        error(path, "expected non-empty string")
    } else {
        Ok(value)
    }
}

fn required<'a>(
    values: &'a BTreeMap<String, RhoValue>,
    key: &str,
    path: &str,
) -> Result<&'a RhoValue, ValueDecodeError> {
    values
        .get(key)
        .ok_or_else(|| ValueDecodeError::new(format!("{path}.{key}"), "missing required key"))
}

fn required_string<'a>(
    values: &'a BTreeMap<String, RhoValue>,
    key: &str,
    path: &str,
) -> Result<&'a str, ValueDecodeError> {
    expect_nonempty_string(required(values, key, path)?, &format!("{path}.{key}"))
}

fn require_len(values: &[RhoValue], expected: usize, path: &str) -> Result<(), ValueDecodeError> {
    if values.len() == expected {
        Ok(())
    } else {
        error(path, format!("expected {expected} items, found {}", values.len()))
    }
}

fn error<T>(path: impl Into<String>, message: impl Into<String>) -> Result<T, ValueDecodeError> {
    Err(ValueDecodeError::new(path, message))
}

#[cfg(test)]
mod tests {
    mod context_compilation;
    mod intrinsic_shape;

    use super::*;

    #[test]
    fn exact_scalar_literals_compile_without_narrowing_or_scale_loss() {
        let huge = RhoValue::BigInt(vec![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
        let integer = scalar_literal(&huge, "integer").unwrap();
        assert_eq!(
            integer,
            core::TheoryLiteralV1::BigInt(vec![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
        );
        assert_eq!(literal_carrier(&integer), &core::TheoryLiteralCarrierV1::Integer);

        let rational = scalar_literal(
            &RhoValue::BigRat {
                numerator: vec![0xff],
                denominator: vec![3],
            },
            "rational",
        )
        .unwrap();
        assert_eq!(
            rational,
            core::TheoryLiteralV1::BigRat {
                numerator: vec![0xff],
                denominator: vec![3]
            }
        );
        assert_eq!(literal_carrier(&rational), &core::TheoryLiteralCarrierV1::Rational);

        let fixed =
            scalar_literal(&RhoValue::FixedPoint { unscaled: vec![0], scale: 7 }, "fixed").unwrap();
        assert_eq!(fixed, core::TheoryLiteralV1::FixedPoint { unscaled: vec![0], scale: 7 });
        assert_eq!(literal_carrier(&fixed), &core::TheoryLiteralCarrierV1::FixedPoint);

        assert!(scalar_literal(&RhoValue::BigInt(vec![0, 1]), "integer").is_err());
        assert!(scalar_literal(
            &RhoValue::BigRat { numerator: vec![2], denominator: vec![4] },
            "rational"
        )
        .is_err());
    }

    fn string(value: &str) -> RhoValue {
        RhoValue::String(value.to_string())
    }

    fn list(values: impl IntoIterator<Item = RhoValue>) -> RhoValue {
        RhoValue::List(values.into_iter().collect())
    }

    fn map(values: impl IntoIterator<Item = (&'static str, RhoValue)>) -> RhoValue {
        RhoValue::Map(
            values
                .into_iter()
                .map(|(name, value)| (name.to_string(), value))
                .collect(),
        )
    }

    fn theory() -> core::TheoryCoreV1 {
        let mut theory = core::TheoryCoreV1::structural();
        theory.profile = core::TheoryProfileV1::Oslf;
        theory.sorts = vec![
            core::TheorySortV1 {
                name: "Expr".into(),
                kind: core::TheorySortKindV1::Syntax { literal: None },
            },
            core::TheorySortV1 {
                name: "Int".into(),
                kind: core::TheorySortKindV1::Syntax {
                    literal: Some(core::TheoryLiteralCarrierV1::Integer),
                },
            },
            core::TheorySortV1 {
                name: "List(Expr)".into(),
                kind: core::TheorySortKindV1::Collection {
                    kind: core::CollectionKind::List,
                    key: None,
                    element: "Expr".into(),
                },
            },
            core::TheorySortV1 {
                name: "Pair(Expr,Int)".into(),
                kind: core::TheorySortKindV1::Product {
                    factors: vec!["Expr".into(), "Int".into()],
                },
            },
            core::TheorySortV1 {
                name: "Map(Expr,Int)".into(),
                kind: core::TheorySortKindV1::Collection {
                    kind: core::CollectionKind::Map,
                    key: Some("Expr".into()),
                    element: "Pair(Expr,Int)".into(),
                },
            },
        ];
        theory.constructors.push(core::TheoryConstructorV1 {
            name: "Wrap".into(),
            domain: vec!["Expr".into()],
            codomain: "Expr".into(),
        });
        theory.constructors.push(core::TheoryConstructorV1 {
            name: "Environment".into(),
            domain: vec!["Map(Expr,Int)".into()],
            codomain: "Expr".into(),
        });
        theory.judgments.push(core::JudgmentDeclV1 {
            name: "Holds".into(),
            arguments: vec!["Expr".into()],
            decision: core::JudgmentDecisionV1::Bounded,
            rules: Vec::new(),
        });
        theory
    }

    #[test]
    fn surface_rules_compile_to_dense_typed_arenas_without_source_reparse() {
        let equation = map([
            ("name", string("WrapIdentity")),
            ("left", list([string("Wrap"), string("x")])),
            ("right", list([string("Wrap"), string("x")])),
        ]);
        let rewrite = map([
            ("name", string("Unwrap")),
            ("left", list([string("Wrap"), string("x")])),
            ("right", string("x")),
        ]);
        let mut theory = theory();
        compile_surface_rules(&[equation], &[rewrite], &mut theory).expect("rules compile");

        assert_eq!(theory.equations.len(), 1);
        assert_eq!(theory.rewrites.len(), 1);
        let arena = &theory.rewrites[0].arena;
        assert_eq!(arena.variables[0].id, core::TheoryVariableId(0));
        assert_eq!(arena.variables[0].sort, "Expr");
        assert!(matches!(
            arena.terms[theory.rewrites[0].left.0 as usize].form,
            core::TheoryTermFormV1::Constructor { ref constructor, .. }
                if constructor == "Wrap"
        ));
        assert!(matches!(
            arena.terms[theory.rewrites[0].right.0 as usize].form,
            core::TheoryTermFormV1::Variable(core::TheoryVariableId(0))
        ));
    }

    #[test]
    fn canonical_intrinsic_premise_has_closed_opcode_and_fresh_typed_outputs() {
        let mut compiled = theory();
        compiled.sorts.extend([
            core::TheorySortV1 {
                name: "Text".into(),
                kind: core::TheorySortKindV1::Syntax {
                    literal: Some(core::TheoryLiteralCarrierV1::String),
                },
            },
            core::TheorySortV1 {
                name: "Bool".into(),
                kind: core::TheorySortKindV1::Syntax {
                    literal: Some(core::TheoryLiteralCarrierV1::Boolean),
                },
            },
        ]);
        let rewrite = map([
            ("name", string("ReadScalar")),
            (
                "context",
                list([
                    list([string("typed"), string("text"), string("Text")]),
                    list([string("typed"), string("cursor"), string("Int")]),
                ]),
            ),
            (
                "premises",
                list([list([
                    string("intrinsic"),
                    map([
                        ("op", string("utf8_scalar_at")),
                        ("inputs", list([string("text"), string("cursor")])),
                        (
                            "outputs",
                            list([
                                list([string("typed"), string("scalar"), string("Text")]),
                                list([string("typed"), string("next"), string("Int")]),
                            ]),
                        ),
                    ]),
                ])]),
            ),
            ("left", string("text")),
            ("right", string("scalar")),
        ]);

        compile_surface_rules(&[], &[rewrite], &mut compiled).expect("intrinsic compiles");
        let arena = &compiled.rewrites[0].arena;
        assert!(matches!(
            arena.premises[0].form,
            core::TheoryPremiseFormV1::Intrinsic(core::TheoryIntrinsicV1::Utf8ScalarAt {
                text: core::TheoryVariableId(0),
                cursor: core::TheoryVariableId(1),
                scalar: core::TheoryVariableId(2),
                next_cursor: core::TheoryVariableId(3),
            })
        ));
        assert_eq!(arena.variables[2].role, core::TheoryVariableRoleV1::Derived);
        assert_eq!(arena.variables[3].role, core::TheoryVariableRoleV1::Derived);
    }

    #[test]
    fn canonical_intrinsic_rejects_unknown_opcodes_and_nonfresh_outputs() {
        let base = |op: &str, output: &str| {
            map([
                ("name", string("BadIntrinsic")),
                (
                    "context",
                    list([
                        list([string("typed"), string("x"), string("Int")]),
                        list([string("typed"), string("y"), string("Int")]),
                    ]),
                ),
                (
                    "premises",
                    list([list([
                        string("intrinsic"),
                        map([
                            ("op", string(op)),
                            ("inputs", list([string("x"), string("y")])),
                            (
                                "outputs",
                                list([list([string("typed"), string(output), string("Int")])]),
                            ),
                        ]),
                    ])]),
                ),
                ("left", string("x")),
                ("right", string("x")),
            ])
        };
        let unknown = compile_surface_rules(&[], &[base("host_callback", "z")], &mut theory())
            .expect_err("arbitrary callbacks are not intrinsic opcodes");
        assert!(unknown.message.contains("unknown closed intrinsic"), "{unknown:?}");

        let nonfresh = compile_surface_rules(&[], &[base("checked_nat_add", "x")], &mut theory())
            .expect_err("intrinsic outputs must be fresh");
        assert!(nonfresh.message.contains("is not fresh"), "{nonfresh:?}");
    }

    #[test]
    fn forall_parameters_are_lexical_and_cannot_escape_to_the_rhs() {
        let context =
            list([list([string("typed"), string("xs"), list([string("vec"), string("Expr")])])]);
        let premise = list([
            string("forall"),
            string("xs"),
            string("x"),
            list([string("rel"), string("Holds"), list([string("x")])]),
        ]);
        let good = map([
            ("name", string("EveryElement")),
            ("context", context.clone()),
            ("premises", list([premise.clone()])),
            ("left", string("xs")),
            ("right", string("xs")),
        ]);
        let mut compiled = theory();
        compile_surface_rules(&[], &[good], &mut compiled).expect("scoped premise compiles");
        let arena = &compiled.rewrites[0].arena;
        assert_eq!(arena.premises.len(), 2);
        assert!(matches!(
            arena.premises[1].form,
            core::TheoryPremiseFormV1::ForAll {
                collection: core::TheoryVariableId(0),
                parameter: core::TheoryVariableId(1),
                body: core::TheoryPremiseId(0),
            }
        ));

        let escaping = map([
            ("name", string("EscapingElement")),
            ("context", context),
            ("premises", list([premise])),
            ("left", string("xs")),
            ("right", string("x")),
        ]);
        let error = compile_surface_rules(&[], &[escaping], &mut theory())
            .expect_err("quantified variable cannot escape its premise");
        assert!(error.message.contains("unbound right-side variable `x`"), "{error:?}");

        let local_transition = list([
            string("forall"),
            string("xs"),
            string("x"),
            list([string("~>"), string("x"), string("y")]),
        ]);
        let derived_escape = map([
            ("name", string("EscapingDerivedElement")),
            (
                "context",
                list([list([
                    string("typed"),
                    string("xs"),
                    list([string("vec"), string("Expr")]),
                ])]),
            ),
            ("premises", list([local_transition])),
            ("left", string("xs")),
            ("right", string("y")),
        ]);
        let error = compile_surface_rules(&[], &[derived_escape], &mut theory())
            .expect_err("a transition target inside forall cannot escape its lexical body");
        assert!(error.message.contains("unbound right-side variable `y`"), "{error:?}");
    }

    #[test]
    fn literal_carriers_arity_and_rule_names_fail_closed() {
        let integer = list([string("lit"), string("i64"), RhoValue::Integer(7)]);
        let valid =
            map([("name", string("Seven")), ("left", integer.clone()), ("right", integer.clone())]);
        compile_surface_rules(std::slice::from_ref(&valid), &[], &mut theory())
            .expect("matching scalar carrier compiles");

        let mismatched_literal = map([
            ("name", string("BadCarrier")),
            ("left", list([string("lit"), string("bool"), RhoValue::Integer(7)])),
            ("right", integer),
        ]);
        let error = compile_surface_rules(&[mismatched_literal], &[], &mut theory())
            .expect_err("declared and actual literal carriers must agree");
        assert!(error.message.contains("declared `Boolean`"), "{error:?}");

        let bad_arity = map([
            ("name", string("BadArity")),
            ("left", list([string("Wrap")])),
            ("right", list([string("Wrap")])),
        ]);
        let error = compile_surface_rules(&[bad_arity], &[], &mut theory())
            .expect_err("constructor arity must be exact");
        assert!(error.message.contains("expects 1 arguments"), "{error:?}");

        let error = compile_surface_rules(&[valid.clone(), valid], &[], &mut theory())
            .expect_err("rule names must be unique within their namespace");
        assert!(error.message.contains("duplicate equation name"), "{error:?}");
    }

    #[test]
    fn product_compiles_only_against_its_exact_structural_sort() {
        let pair = list([
            string("product"),
            string("key"),
            list([string("lit"), string("i64"), RhoValue::Integer(7)]),
        ]);
        let environment =
            list([string("Environment"), list([string("coll"), list([pair]), RhoValue::Nil])]);
        let rule = map([
            ("name", string("EnvironmentIdentity")),
            ("left", environment.clone()),
            ("right", environment),
        ]);
        let mut compiled = theory();
        compile_surface_rules(&[rule], &[], &mut compiled).expect("typed product compiles");

        let arena = &compiled.equations[0].arena;
        let product = arena
            .terms
            .iter()
            .find(|term| matches!(term.form, core::TheoryTermFormV1::Product { .. }))
            .expect("the product entry must remain structural");
        assert_eq!(product.sort, "Pair(Expr,Int)");
        let core::TheoryTermFormV1::Product { factors } = &product.form else {
            unreachable!("selected a product term")
        };
        assert_eq!(arena.terms[factors[0].0 as usize].sort, "Expr");
        assert_eq!(arena.terms[factors[1].0 as usize].sort, "Int");

        let invalid = map([
            ("name", string("NotAProduct")),
            (
                "left",
                list([string("Wrap"), list([string("product"), string("x"), string("y")])]),
            ),
            ("right", list([string("Wrap"), string("x")])),
        ]);
        let error = compile_surface_rules(&[invalid], &[], &mut theory())
            .expect_err("product must reject a non-product expected sort");
        assert!(error.message.contains("not a product sort"), "{error:?}");

        let stray_zip = map([
            ("name", string("StrayZip")),
            ("left", list([string("Wrap"), list([string("pzip"), string("x"), string("y")])])),
            ("right", list([string("Wrap"), string("x")])),
        ]);
        let error = compile_surface_rules(&[stray_zip], &[], &mut theory())
            .expect_err("pzip outside pmap must remain non-publishable metasyntax");
        assert!(error.message.contains("valid only as the source of pmap"), "{error:?}");
    }

    #[test]
    fn collection_comprehension_binders_are_lexical_in_canonical_theory() {
        let mut compiled = core::TheoryCoreV1::structural();
        compiled.profile = core::TheoryProfileV1::Oslf;
        compiled.sorts = vec![
            core::TheorySortV1 {
                name: "Key".into(),
                kind: core::TheorySortKindV1::Opaque { abi: "test/key/1".into() },
            },
            core::TheorySortV1 {
                name: "Value".into(),
                kind: core::TheorySortKindV1::Opaque { abi: "test/value/1".into() },
            },
            core::TheorySortV1 {
                name: "Entry".into(),
                kind: core::TheorySortKindV1::Product {
                    factors: vec!["Key".into(), "Value".into()],
                },
            },
            core::TheorySortV1 {
                name: "Map(Key,Value)".into(),
                kind: core::TheorySortKindV1::Collection {
                    kind: core::CollectionKind::Map,
                    key: Some("Key".into()),
                    element: "Entry".into(),
                },
            },
        ];
        let context = list([list([
            string("typed"),
            string("environment"),
            list([string("map"), string("Key"), string("Value")]),
        ])]);
        let comprehension = list([
            string("pmap"),
            string("environment"),
            list([string("key"), string("value")]),
            list([string("product"), string("key"), string("value")]),
        ]);
        let left = list([string("coll"), list([comprehension]), RhoValue::Nil]);
        let right = string("environment");
        let rule = map([
            ("name", string("EliminateEnvironmentComprehension")),
            ("context", context),
            ("left", left),
            ("right", right),
        ]);
        compile_surface_rules(&[], &[rule], &mut compiled)
            .expect("Greg/Mike pmap syntax elaborates to canonical rule metasyntax");
        core::LanguageCoreV1 {
            abi: core::LANGUAGE_CORE_ABI_CURRENT,
            grammar: core::GrammarCoreV1::new("ComprehensionFixture"),
            theory: compiled,
        }
        .validate()
        .expect("map parameters are lexical row binders, not non-linear rule variables");

        let context = list([list([
            string("typed"),
            string("environment"),
            list([string("map"), string("Expr"), string("Int")]),
        ])]);
        let misplaced = map([
            ("name", string("MisplacedComprehension")),
            ("context", context),
            (
                "left",
                list([
                    string("Environment"),
                    list([
                        string("pmap"),
                        string("environment"),
                        list([string("key"), string("value")]),
                        list([string("product"), string("key"), string("value")]),
                    ]),
                ]),
            ),
            ("right", list([string("Environment"), string("environment")])),
        ]);
        let error = compile_surface_rules(&[], &[misplaced], &mut theory())
            .expect_err("pmap cannot become an ordinary object-language constructor child");
        assert!(error.message.contains("collection-splice metasyntax"), "{error:?}");
    }
}

#[cfg(test)]
mod graph_carrier_tests {
    use super::*;

    #[test]
    fn graph_carrier_host_types_keep_qualified_endpoint_without_guest_members() {
        let theory = core::TheoryCoreV1::structural();
        let mut host = core::ProjectionHostSignatureV1 {
            signature_fingerprint: [1; 32],
            codec_profile_fingerprint: [2; 32],
            constructors: Vec::new(),
            sorts: vec![
                core::TheorySortV1 {
                    name: "P".into(),
                    kind: core::TheorySortKindV1::Opaque { abi: "p/1".into() },
                },
                core::TheorySortV1 {
                    name: "R".into(),
                    kind: core::TheorySortKindV1::RewriteGraph {
                        endpoint: "P".into(),
                        rewrites: Vec::new(),
                    },
                },
            ],
        };
        let signature = Signature::with_projection_host(&theory, &host).unwrap();
        assert_eq!(
            signature.sorts[1],
            core::TheorySortV1 {
                name: "host::R".into(),
                kind: core::TheorySortKindV1::RewriteGraph {
                    endpoint: "host::P".into(),
                    rewrites: Vec::new()
                }
            }
        );
        host.sorts[1].kind =
            core::TheorySortKindV1::RewriteGraph { endpoint: "P".into(), rewrites: vec![0] };
        assert!(Signature::with_projection_host(&theory, &host).is_err());
        host.sorts[1].kind = core::TheorySortKindV1::RewriteGraph {
            endpoint: "Missing".into(),
            rewrites: Vec::new(),
        };
        assert!(Signature::with_projection_host(&theory, &host).is_err());
    }
}
