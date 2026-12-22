//! The image as a canonical value. Its bytes are what the digest covers.

use crate::{LogicImage, Observes, Sort, TypedVariable, LOGIC_IMAGE_SCHEMA};
use mettail_elab::canonical::RhoValue;
use std::collections::BTreeMap;

pub(crate) fn s(text: &str) -> RhoValue {
    RhoValue::String(text.to_string())
}

pub(crate) fn map<const N: usize>(entries: [(&str, RhoValue); N]) -> RhoValue {
    RhoValue::Map(
        entries
            .into_iter()
            .map(|(k, v)| (k.to_string(), v))
            .collect::<BTreeMap<_, _>>(),
    )
}

pub(crate) fn list(items: impl IntoIterator<Item = RhoValue>) -> RhoValue {
    RhoValue::List(items.into_iter().collect())
}

fn strings(items: &[String]) -> RhoValue {
    list(items.iter().map(|item| s(item)))
}

pub(crate) fn sort(sort: &Sort) -> RhoValue {
    match sort {
        Sort::Named(name) => s(name),
        Sort::Collection { kind, of } => list([s(kind), s(of)]),
        Sort::Map { kind, key, value } => list([s(kind), s(key), s(value)]),
    }
}

pub(crate) fn variables(items: &[TypedVariable]) -> RhoValue {
    list(items.iter().map(|v| list([s(&v.name), sort(&v.sort)])))
}

pub(crate) fn integer(value: usize) -> RhoValue {
    RhoValue::Integer(value as i128)
}

pub(crate) fn image_to_value(image: &LogicImage) -> RhoValue {
    let observes = match &image.declaration.observes {
        Observes::None => s("none"),
        Observes::All => s("all"),
        Observes::Listed(labels) => strings(labels),
    };
    let report = &image.report;
    map([
        ("schema", s(LOGIC_IMAGE_SCHEMA)),
        (
            "theory",
            map([
                ("name", s(&image.theory)),
                ("commitment", RhoValue::Bytes(image.theory_commitment.to_vec())),
            ]),
        ),
        (
            "declaration",
            map([
                ("collection", s(image.declaration.collection.spelling())),
                ("observes", observes),
            ]),
        ),
        ("sorts", strings(&image.sorts)),
        (
            "signature",
            list(image.signature.iter().map(|c| {
                map([
                    ("label", s(&c.label)),
                    ("result", s(&c.result)),
                    (
                        "arguments",
                        list(
                            c.arguments
                                .iter()
                                .map(|a| a.as_ref().map(sort).unwrap_or(RhoValue::Nil)),
                        ),
                    ),
                ])
            })),
        ),
        (
            "observed",
            list(image.observed.iter().map(|c| {
                map([
                    ("label", s(&c.label)),
                    ("result", s(&c.result)),
                    ("arguments", list(c.arguments.iter().map(sort))),
                ])
            })),
        ),
        (
            "rules",
            list(image.rules.iter().map(|rule| {
                map([
                    ("name", s(&rule.name)),
                    ("sort", s(&rule.sort)),
                    ("left", rule.left.encode()),
                    ("right", rule.right.encode()),
                    ("variables", variables(&rule.variables)),
                    (
                        "intrinsics",
                        list(rule.intrinsics.iter().map(|premise| {
                            map([
                                ("op", s(&premise.op)),
                                ("inputs", strings(&premise.inputs)),
                                ("outputs", variables(&premise.outputs)),
                            ])
                        })),
                    ),
                    ("withheld", rule.withheld.as_deref().map(s).unwrap_or(RhoValue::Nil)),
                ])
            })),
        ),
        (
            "schemata",
            list(image.schemata.iter().map(|schema| {
                map([
                    ("rule", integer(schema.rule)),
                    ("position", list(schema.position.iter().map(|&i| integer(i as usize)))),
                    ("context", schema.context.encode()),
                    ("hole_sort", sort(&schema.hole_sort)),
                    ("parameters", variables(&schema.parameters)),
                    ("shared", variables(&schema.shared)),
                    ("pattern", schema.pattern.encode()),
                ])
            })),
        ),
        ("tau", strings(&image.tau)),
        (
            "reactive",
            list(image.reactive.iter().map(|(sort, entries)| {
                map([
                    ("sort", s(sort)),
                    (
                        "constructors",
                        list(entries.iter().map(|entry| {
                            map([
                                ("constructor", s(&entry.constructor)),
                                (
                                    "positions",
                                    list(entry.positions.iter().map(|&i| integer(i as usize))),
                                ),
                            ])
                        })),
                    ),
                ])
            })),
        ),
        (
            "limits",
            match &image.limits {
                None => RhoValue::Nil,
                Some(limits) => RhoValue::Map(
                    limits
                        .entries
                        .iter()
                        .map(|(k, v)| (k.clone(), RhoValue::Integer(*v)))
                        .collect(),
                ),
            },
        ),
        (
            "report",
            map([
                ("equations_interpreted", RhoValue::Boolean(report.equations_interpreted)),
                ("equation_count", integer(report.equation_count)),
                ("adequacy_claimed", RhoValue::Boolean(report.adequacy_claimed)),
                (
                    "hypotheses",
                    list(report.hypotheses.iter().map(|h| {
                        map([
                            ("name", s(h.name)),
                            ("status", s(h.status.spelling())),
                            ("note", s(&h.note)),
                        ])
                    })),
                ),
                ("congruence_rules", strings(&report.congruence_rules)),
                (
                    "unrecognised_conditional_rules",
                    list(
                        report
                            .unrecognised_conditional_rules
                            .iter()
                            .map(|(name, reason)| list([s(name), s(reason)])),
                    ),
                ),
                ("rules_with_intrinsics", strings(&report.rules_with_intrinsics)),
                ("twin_rules", list(report.twin_rules.iter().map(|group| strings(group)))),
            ]),
        ),
    ])
}
