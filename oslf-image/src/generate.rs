//! From a canonical language value and a logic declaration to the image.

use crate::collection::{self, Inside};
use crate::term::{malformed, Term};
use crate::{
    Collection, ConstructorSignature, GenerationError, Hypothesis, IntrinsicPremise, Limits,
    LogicDeclaration, LogicImage, ObservedConstructor, Observes, Reactive, Report, Rule, Schema,
    Sort, Status, TypedVariable,
};
use mettail_elab::canonical::RhoValue;
use std::collections::BTreeMap;

/// One declared constructor. `arguments` holds `None` for an argument that
/// binds or whose sort this generator does not read; such a constructor is
/// not first-order.
pub(crate) struct Constructor {
    pub(crate) label: String,
    pub(crate) result: String,
    pub(crate) arguments: Vec<Option<Sort>>,
}

impl Constructor {
    fn first_order(&self) -> bool {
        self.arguments.iter().all(Option::is_some)
    }
}

/// Generate the logic image of `theory` under `declaration` (R-GEN-1).
///
/// `theory` is the canonical language value of one closed theory, as the
/// theory's record stores it. Nothing is parsed from source (R-IN-1). The
/// result is a function of the two arguments alone.
pub fn generate(
    theory: &RhoValue,
    declaration: &LogicDeclaration,
) -> Result<LogicImage, GenerationError> {
    if declaration.collection != Collection::Set {
        return Err(GenerationError::UnsupportedCollection(declaration.collection));
    }
    let RhoValue::Map(fields) = theory else {
        return Err(malformed("$", "a language value must be a map"));
    };
    match fields.get("mettail") {
        Some(RhoValue::String(tag)) if tag.starts_with("language/") => {},
        _ => return Err(malformed("$.mettail", "expected a `language/n` schema tag")),
    }
    for key in ["extends", "includes", "mixins"] {
        if fields.contains_key(key) {
            return Err(malformed(
                &format!("$.{key}"),
                "the value names other languages; the image is generated from a closed value only",
            ));
        }
    }
    let name = match fields.get("name") {
        Some(RhoValue::String(name)) => name.clone(),
        _ => return Err(malformed("$.name", "expected the theory's name")),
    };

    let mut sorts = decode_sorts(fields.get("types"))?;
    let mut constructors = decode_constructors(fields.get("terms"))?;
    // A step is of a sort the theory declares: a ground sort has no rule.
    let tau = sorts.clone();
    crate::ground::resolve(&mut sorts, &mut constructors, fields.get("terms"));
    let table: BTreeMap<&str, &Constructor> =
        constructors.iter().map(|c| (c.label.as_str(), c)).collect();
    let equation_count = match fields.get("equations") {
        None => 0,
        Some(RhoValue::List(items)) => items.len(),
        Some(_) => return Err(malformed("$.equations", "expected a list")),
    };

    let observed = observed_constructors(&declaration.observes, &constructors)?;

    let mut rules = Vec::new();
    let mut schemata = Vec::new();
    let mut reactive: BTreeMap<&str, Vec<u32>> = BTreeMap::new();
    let mut congruence_rules = Vec::new();
    let mut unrecognised = Vec::new();
    let rewrites = match fields.get("rewrites") {
        None => &[][..],
        Some(RhoValue::List(items)) => items.as_slice(),
        Some(_) => return Err(malformed("$.rewrites", "expected a list")),
    };
    for (index, rewrite) in rewrites.iter().enumerate() {
        let raw = RawRule::decode(rewrite, &format!("$.rewrites[{index}]"))?;
        if raw.transitions.is_empty() {
            let rule = proper_rule(raw, &table)?;
            let rule_index = rules.len();
            if rule.withheld.is_none() {
                schemata.extend(schemata_of(rule_index, &rule, &table)?);
            }
            rules.push(rule);
        } else {
            match congruence_position(&raw) {
                Ok((constructor, position)) => {
                    let Some(declared) = table.get(constructor.as_str()) else {
                        return Err(GenerationError::IllTyped {
                            rule: raw.name,
                            message: format!("unknown constructor `{constructor}`"),
                        });
                    };
                    let positions = reactive.entry(declared.label.as_str()).or_default();
                    if !positions.contains(&position) {
                        positions.push(position);
                        positions.sort_unstable();
                    }
                    congruence_rules.push(raw.name);
                },
                Err(reason) => unrecognised.push((raw.name, reason)),
            }
        }
    }

    let mut reactive_by_sort: Vec<(String, Vec<Reactive>)> = Vec::new();
    for sort in &sorts {
        let entries: Vec<Reactive> = constructors
            .iter()
            .filter(|c| &c.result == sort)
            .filter_map(|c| {
                reactive.get(c.label.as_str()).map(|positions| Reactive {
                    constructor: c.label.clone(),
                    positions: positions.clone(),
                })
            })
            .collect();
        if !entries.is_empty() {
            reactive_by_sort.push((sort.clone(), entries));
        }
    }

    let report = report(equation_count, &rules, congruence_rules, unrecognised);
    Ok(LogicImage {
        theory: name,
        theory_commitment: theory.fingerprint(),
        declaration: declaration.clone(),
        tau,
        sorts,
        signature: constructors
            .iter()
            .map(|c| ConstructorSignature {
                label: c.label.clone(),
                result: c.result.clone(),
                arguments: c.arguments.clone(),
            })
            .collect(),
        observed,
        rules,
        schemata,
        reactive: reactive_by_sort,
        limits: decode_limits(fields.get("oslf")),
        report,
    })
}

fn decode_sorts(value: Option<&RhoValue>) -> Result<Vec<String>, GenerationError> {
    let items = match value {
        None => return Ok(Vec::new()),
        Some(RhoValue::List(items)) => items,
        Some(_) => return Err(malformed("$.types", "expected a list")),
    };
    let mut sorts = Vec::with_capacity(items.len());
    for (index, item) in items.iter().enumerate() {
        match item {
            RhoValue::Map(fields) => match fields.get("name") {
                Some(RhoValue::String(name)) => sorts.push(name.clone()),
                _ => return Err(malformed(&format!("$.types[{index}].name"), "expected a name")),
            },
            RhoValue::String(name) => sorts.push(name.clone()),
            _ => return Err(malformed(&format!("$.types[{index}]"), "expected a type")),
        }
    }
    Ok(sorts)
}

fn decode_sort(value: &RhoValue) -> Option<Sort> {
    match value {
        RhoValue::String(name) => Some(Sort::Named(name.clone())),
        RhoValue::List(items) => match items.as_slice() {
            [RhoValue::String(kind), RhoValue::String(of)]
                if matches!(kind.as_str(), "bag" | "set" | "vec") =>
            {
                Some(Sort::Collection { kind: kind.clone(), of: of.clone() })
            },
            [RhoValue::String(kind), RhoValue::String(key), RhoValue::String(value)]
                if matches!(kind.as_str(), "map" | "pathmap") =>
            {
                Some(Sort::Map {
                    kind: kind.clone(),
                    key: key.clone(),
                    value: value.clone(),
                })
            },
            _ => None,
        },
        _ => None,
    }
}

fn decode_constructors(value: Option<&RhoValue>) -> Result<Vec<Constructor>, GenerationError> {
    let items = match value {
        None => return Ok(Vec::new()),
        Some(RhoValue::List(items)) => items,
        Some(_) => return Err(malformed("$.terms", "expected a list")),
    };
    let mut constructors = Vec::with_capacity(items.len());
    for (index, item) in items.iter().enumerate() {
        let path = format!("$.terms[{index}]");
        let RhoValue::Map(fields) = item else {
            return Err(malformed(&path, "expected a term declaration"));
        };
        let (Some(RhoValue::String(label)), Some(RhoValue::String(result))) =
            (fields.get("label"), fields.get("category"))
        else {
            return Err(malformed(&path, "expected `label` and `category`"));
        };
        // A grouping production leaves no node in a term, so it is no
        // constructor of the image: no pattern can name it.
        if fields.get("grouping") == Some(&RhoValue::Boolean(true)) {
            continue;
        }
        let context = match fields.get("context") {
            None => &[][..],
            Some(RhoValue::List(context)) => context.as_slice(),
            Some(_) => return Err(malformed(&format!("{path}.context"), "expected a list")),
        };
        let mut arguments = Vec::with_capacity(context.len());
        for (at, binding) in context.iter().enumerate() {
            let RhoValue::List(parts) = binding else {
                return Err(malformed(&format!("{path}.context[{at}]"), "expected a binding"));
            };
            arguments.push(match parts.as_slice() {
                [RhoValue::String(kind), RhoValue::String(_), sort] if kind == "param" => {
                    decode_sort(sort)
                },
                _ => None,
            });
        }
        constructors.push(Constructor {
            label: label.clone(),
            result: result.clone(),
            arguments,
        });
    }
    Ok(constructors)
}

fn observed_constructors(
    observes: &Observes,
    constructors: &[Constructor],
) -> Result<Vec<ObservedConstructor>, GenerationError> {
    let open = |c: &Constructor| ObservedConstructor {
        label: c.label.clone(),
        result: c.result.clone(),
        arguments: c.arguments.iter().flatten().cloned().collect(),
    };
    match observes {
        Observes::None => Ok(Vec::new()),
        Observes::All => Ok(constructors
            .iter()
            .filter(|c| c.first_order())
            .map(open)
            .collect()),
        Observes::Listed(labels) => {
            for label in labels {
                match constructors.iter().find(|c| &c.label == label) {
                    None => return Err(GenerationError::UnknownObservedConstructor(label.clone())),
                    Some(c) if !c.first_order() => {
                        return Err(GenerationError::ObservedConstructorBinds(label.clone()))
                    },
                    Some(_) => {},
                }
            }
            // Declaration order, so that the order of `observes` is not part
            // of the image.
            Ok(constructors
                .iter()
                .filter(|c| labels.contains(&c.label))
                .map(open)
                .collect())
        },
    }
}

struct RawRule {
    name: String,
    left: Term,
    right: Term,
    context: Vec<TypedVariable>,
    transitions: Vec<(String, String)>,
    intrinsics: Vec<IntrinsicPremise>,
}

impl RawRule {
    fn decode(value: &RhoValue, path: &str) -> Result<RawRule, GenerationError> {
        let RhoValue::Map(fields) = value else {
            return Err(malformed(path, "expected a rewrite rule"));
        };
        let Some(RhoValue::String(name)) = fields.get("name") else {
            return Err(malformed(&format!("{path}.name"), "expected the rule's name"));
        };
        let left = match fields.get("left") {
            Some(value) => Term::decode(value, &format!("{path}.left"))?,
            None => return Err(malformed(&format!("{path}.left"), "missing")),
        };
        let right = match fields.get("right") {
            Some(value) => Term::decode(value, &format!("{path}.right"))?,
            None => return Err(malformed(&format!("{path}.right"), "missing")),
        };
        let mut context = Vec::new();
        if let Some(value) = fields.get("context") {
            let RhoValue::List(items) = value else {
                return Err(malformed(&format!("{path}.context"), "expected a list"));
            };
            for (index, item) in items.iter().enumerate() {
                context.push(typed_variable(item, &format!("{path}.context[{index}]"))?);
            }
        }
        let mut transitions = Vec::new();
        let mut intrinsics = Vec::new();
        if let Some(value) = fields.get("premises") {
            let RhoValue::List(items) = value else {
                return Err(malformed(&format!("{path}.premises"), "expected a list"));
            };
            for (index, item) in items.iter().enumerate() {
                let here = format!("{path}.premises[{index}]");
                let RhoValue::List(parts) = item else {
                    return Err(malformed(&here, "expected a premise"));
                };
                match parts.as_slice() {
                    [RhoValue::String(kind), RhoValue::String(source), RhoValue::String(target)]
                        if kind == "~>" =>
                    {
                        transitions.push((source.clone(), target.clone()));
                    },
                    [RhoValue::String(kind), RhoValue::Map(body)] if kind == "intrinsic" => {
                        intrinsics.push(intrinsic(body, &here)?);
                    },
                    _ => return Err(malformed(&here, "a premise this generator does not read")),
                }
            }
        }
        Ok(RawRule {
            name: name.clone(),
            left,
            right,
            context,
            transitions,
            intrinsics,
        })
    }
}

fn typed_variable(value: &RhoValue, path: &str) -> Result<TypedVariable, GenerationError> {
    if let RhoValue::List(parts) = value {
        if let [RhoValue::String(kind), RhoValue::String(name), sort] = parts.as_slice() {
            if kind == "typed" {
                if let Some(sort) = decode_sort(sort) {
                    return Ok(TypedVariable { name: name.clone(), sort });
                }
            }
        }
    }
    Err(malformed(path, "expected `[typed, name, sort]` with a first-order sort"))
}

fn intrinsic(
    body: &BTreeMap<String, RhoValue>,
    path: &str,
) -> Result<IntrinsicPremise, GenerationError> {
    let Some(RhoValue::String(op)) = body.get("op") else {
        return Err(malformed(&format!("{path}.op"), "expected the intrinsic's name"));
    };
    let mut inputs = Vec::new();
    if let Some(RhoValue::List(items)) = body.get("inputs") {
        for item in items {
            match item {
                RhoValue::String(name) => inputs.push(name.clone()),
                _ => return Err(malformed(&format!("{path}.inputs"), "expected variable names")),
            }
        }
    }
    let mut outputs = Vec::new();
    if let Some(RhoValue::List(items)) = body.get("outputs") {
        for (index, item) in items.iter().enumerate() {
            outputs.push(typed_variable(item, &format!("{path}.outputs[{index}]"))?);
        }
    }
    Ok(IntrinsicPremise { op: op.clone(), inputs, outputs })
}

/// The reactive position a congruence rule declares, or why the rule is not
/// one. A congruence rule is `if S ~> T then (C a.. S b..) ~> (C a.. T b..)`:
/// one transition premise, no intrinsic premise, a left-hand side that is one
/// constructor applied to distinct variables, and a right-hand side that
/// differs from it only in having the premise's target where the left has its
/// source.
fn congruence_position(rule: &RawRule) -> Result<(String, u32), String> {
    if !rule.intrinsics.is_empty() {
        return Err("it has an intrinsic premise beside its transition premise".into());
    }
    let [(source, target)] = rule.transitions.as_slice() else {
        return Err("it has more than one transition premise".into());
    };
    let (Term::Apply(left_label, left), Term::Apply(right_label, right)) =
        (&rule.left, &rule.right)
    else {
        return Err("its two sides are not constructor applications".into());
    };
    if left_label != right_label || left.len() != right.len() {
        return Err("its two sides are headed by different constructors".into());
    }
    let mut seen = Vec::new();
    for argument in left {
        match argument {
            Term::Variable(name) if !seen.contains(&name) => seen.push(name),
            Term::Variable(_) => return Err("its left-hand side repeats a variable".into()),
            _ => return Err("its left-hand side is deeper than one constructor".into()),
        }
    }
    let Some(position) = left
        .iter()
        .position(|a| a == &Term::Variable(source.clone()))
    else {
        return Err("the source of its premise is not an argument of its left-hand side".into());
    };
    for (index, (l, r)) in left.iter().zip(right).enumerate() {
        let expected = if index == position {
            Term::Variable(target.clone())
        } else {
            l.clone()
        };
        if r != &expected {
            return Err(
                "its right-hand side is not its left-hand side with the premise's target in \
                 place of its source"
                    .into(),
            );
        }
    }
    Ok((left_label.clone(), position as u32))
}

/// Sort every variable of `term`, checking it against the constructor table.
fn sort_term(
    rule: &str,
    term: &Term,
    expected: Option<&Sort>,
    table: &BTreeMap<&str, &Constructor>,
    sorts: &mut Vec<TypedVariable>,
) -> Result<(), GenerationError> {
    let ill = |message: String| GenerationError::IllTyped { rule: rule.to_string(), message };
    match term {
        Term::Variable(name) => {
            let Some(expected) = expected else {
                return Ok(());
            };
            match sorts.iter().find(|v| &v.name == name) {
                Some(known) if &known.sort != expected => Err(ill(format!(
                    "variable `{name}` is used at sort {} and at sort {expected}",
                    known.sort
                ))),
                Some(_) => Ok(()),
                None => {
                    sorts.push(TypedVariable {
                        name: name.clone(),
                        sort: expected.clone(),
                    });
                    Ok(())
                },
            }
        },
        Term::Apply(label, arguments) => {
            if let Some(leaf) = collection::leaf(label, arguments, expected) {
                return leaf.map_err(ill);
            }
            if let Some(children) = collection::children(label, arguments, expected) {
                for (child, sort) in children.map_err(ill)? {
                    sort_term(rule, child, Some(&sort), table, sorts)?;
                }
                return Ok(());
            }
            let Some(constructor) = table.get(label.as_str()) else {
                return Err(ill(format!("unknown constructor `{label}`")));
            };
            if let Some(expected) = expected {
                if expected != &Sort::Named(constructor.result.clone()) {
                    return Err(ill(format!(
                        "`{label}` builds a {} where a {expected} is required",
                        constructor.result
                    )));
                }
            }
            if constructor.arguments.len() != arguments.len() {
                return Err(ill(format!(
                    "`{label}` takes {} arguments and is given {}",
                    constructor.arguments.len(),
                    arguments.len()
                )));
            }
            for (argument, sort) in arguments.iter().zip(&constructor.arguments) {
                sort_term(rule, argument, sort.as_ref(), table, sorts)?;
            }
            Ok(())
        },
        Term::Literal(_) | Term::Hole | Term::Other { .. } => Ok(()),
    }
}

fn proper_rule(
    raw: RawRule,
    table: &BTreeMap<&str, &Constructor>,
) -> Result<Rule, GenerationError> {
    let Term::Apply(root, _) = &raw.left else {
        // A left-hand side that is a bare variable or a literal has no sort
        // this generator can read and no proper subterm.
        return Ok(Rule {
            name: raw.name,
            sort: String::new(),
            left: raw.left,
            right: raw.right,
            variables: Vec::new(),
            intrinsics: raw.intrinsics,
            withheld: Some("its left-hand side is not a constructor application".into()),
        });
    };
    let Some(constructor) = table.get(root.as_str()) else {
        return Err(GenerationError::IllTyped {
            rule: raw.name,
            message: format!("unknown constructor `{root}`"),
        });
    };
    let sort = constructor.result.clone();
    let mut withheld = raw
        .left
        .first_other()
        .map(|kind| format!("its left-hand side contains a `{kind}` form"));
    // The rule's own typing context comes first, so that an authored sort and
    // an inferred one are compared.
    let mut variables = raw.context.clone();
    sort_term(&raw.name, &raw.left, None, table, &mut variables)?;
    let left_names = raw.left.variables();
    let mut left_variables = Vec::new();
    for name in &left_names {
        match variables.iter().find(|v| v.name == *name) {
            Some(variable) => left_variables.push(variable.clone()),
            None => {
                withheld.get_or_insert_with(|| {
                    format!("variable `{name}` stands at a position whose sort is not first-order")
                });
            },
        }
    }
    // The right-hand side must type too. Its extra variables are outputs of
    // intrinsic premises.
    for premise in &raw.intrinsics {
        for output in &premise.outputs {
            if !variables.iter().any(|v| v.name == output.name) {
                variables.push(output.clone());
            }
        }
    }
    sort_term(&raw.name, &raw.right, Some(&Sort::Named(sort.clone())), table, &mut variables)?;
    Ok(Rule {
        name: raw.name,
        sort,
        left: raw.left,
        right: raw.right,
        variables: left_variables,
        intrinsics: raw.intrinsics,
        withheld,
    })
}

/// The label schemata of one rule (R-GEN-2): one per proper subterm
/// occurrence of its left-hand side, in pre-order.
fn schemata_of(
    rule_index: usize,
    rule: &Rule,
    table: &BTreeMap<&str, &Constructor>,
) -> Result<Vec<Schema>, GenerationError> {
    let mut out = Vec::new();
    for position in rule.left.proper_positions() {
        if rule.left.at(&position).is_some_and(collection::is_entry) {
            continue;
        }
        let hole_sort =
            sort_at(&rule.left, &position, table).ok_or_else(|| GenerationError::IllTyped {
                rule: rule.name.clone(),
                message: "a position of the left-hand side has no first-order sort".into(),
            })?;
        let pattern = rule
            .left
            .at(&position)
            .expect("position came from this term")
            .clone();
        let context = rule.left.with_hole_at(&position);
        let in_pattern = pattern.variables();
        let typed = |name: &str| {
            rule.variables
                .iter()
                .find(|v| v.name == name)
                .cloned()
                .expect("every left-hand variable was sorted")
        };
        let mut parameters = Vec::new();
        let mut shared = Vec::new();
        for name in context.variables() {
            if in_pattern.contains(&name) {
                shared.push(typed(name));
            } else {
                parameters.push(typed(name));
            }
        }
        out.push(Schema {
            rule: rule_index,
            position,
            context,
            hole_sort,
            parameters,
            shared,
            pattern,
        });
    }
    Ok(out)
}

/// The sort the constructor table requires at `position` of `term`.
fn sort_at(term: &Term, position: &[u32], table: &BTreeMap<&str, &Constructor>) -> Option<Sort> {
    if position.is_empty() {
        return None;
    }
    let mut term = term;
    let mut here = Inside::Sort(None);
    for &index in position {
        let Term::Apply(label, arguments) = term else {
            return None;
        };
        here = match table.get(label.as_str()) {
            Some(constructor) => Inside::Sort(constructor.arguments.get(index as usize)?.clone()),
            None => collection::child_sort(label, index as usize, &here)?,
        };
        term = arguments.get(index as usize)?;
    }
    match here {
        Inside::Sort(sort) => sort,
        Inside::Entry { .. } => None,
    }
}

fn decode_limits(oslf: Option<&RhoValue>) -> Option<Limits> {
    let RhoValue::Map(oslf) = oslf? else {
        return None;
    };
    let RhoValue::Map(limits) = oslf.get("limits")? else {
        return None;
    };
    let entries: Vec<(String, i128)> = limits
        .iter()
        .filter_map(|(key, value)| match value {
            RhoValue::Integer(value) => Some((key.clone(), *value)),
            _ => None,
        })
        .collect();
    Some(Limits { entries })
}

fn report(
    equation_count: usize,
    rules: &[Rule],
    congruence_rules: Vec<String>,
    unrecognised: Vec<(String, String)>,
) -> Report {
    let mut twins: Vec<Vec<String>> = Vec::new();
    let mut grouped = vec![false; rules.len()];
    for (index, rule) in rules.iter().enumerate() {
        if grouped[index] {
            continue;
        }
        let mut group = vec![rule.name.clone()];
        for (other_index, other) in rules.iter().enumerate().skip(index + 1) {
            if !grouped[other_index] && other.left == rule.left && other.right == rule.right {
                grouped[other_index] = true;
                group.push(other.name.clone());
            }
        }
        if group.len() > 1 {
            twins.push(group);
        }
    }
    let equations = if equation_count == 0 {
        Hypothesis {
            name: "equations-finitary",
            status: Status::Established,
            note: "the theory has no equations".into(),
        }
    } else {
        Hypothesis {
            name: "equations-finitary",
            status: Status::NotChecked,
            note: format!(
                "{equation_count} equations are stored with the theory and are not interpreted; \
                 no class was determined for them"
            ),
        }
    };
    Report {
        equations_interpreted: false,
        equation_count,
        adequacy_claimed: false,
        hypotheses: vec![
            Hypothesis {
                name: "declared-cut",
                status: Status::NotChecked,
                note: "the theory language has no declaration of a cut".into(),
            },
            equations,
            Hypothesis {
                name: "observation-first-order",
                status: Status::Established,
                note: "a binding constructor is refused in observes".into(),
            },
        ],
        congruence_rules,
        unrecognised_conditional_rules: unrecognised,
        rules_with_intrinsics: rules
            .iter()
            .filter(|r| !r.intrinsics.is_empty())
            .map(|r| r.name.clone())
            .collect(),
        twin_rules: twins,
    }
}
