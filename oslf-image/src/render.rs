//! The line-oriented rendering of an image.

use crate::{LogicImage, Observes, TypedVariable, LOGIC_IMAGE_SCHEMA};
use std::fmt::Write;

fn variables(list: &[TypedVariable]) -> String {
    if list.is_empty() {
        return "-".into();
    }
    list.iter()
        .map(|v| format!("{}:{}", v.name, v.sort))
        .collect::<Vec<_>>()
        .join(" ")
}

fn words(list: &[String]) -> String {
    if list.is_empty() {
        "-".into()
    } else {
        list.join(" ")
    }
}

pub(crate) fn position(position: &[u32]) -> String {
    position
        .iter()
        .map(u32::to_string)
        .collect::<Vec<_>>()
        .join(".")
}

pub(crate) fn render(image: &LogicImage) -> String {
    let mut out = String::new();
    let w = &mut out;
    writeln!(w, "logic image {LOGIC_IMAGE_SCHEMA}").unwrap();
    writeln!(w, "theory {}", image.theory).unwrap();
    writeln!(w, "collection {}", image.declaration.collection.spelling()).unwrap();
    match &image.declaration.observes {
        Observes::None => writeln!(w, "observes none").unwrap(),
        Observes::All => writeln!(w, "observes all").unwrap(),
        Observes::Listed(labels) => writeln!(w, "observes {}", words(labels)).unwrap(),
    }
    writeln!(w, "sorts {}", words(&image.sorts)).unwrap();
    writeln!(w, "signature").unwrap();
    for constructor in &image.signature {
        let arguments: Vec<String> = constructor
            .arguments
            .iter()
            .map(|s| {
                s.as_ref()
                    .map(|s| s.to_string())
                    .unwrap_or_else(|| "^".into())
            })
            .collect();
        writeln!(w, "  {} : {} -> {}", constructor.label, words(&arguments), constructor.result)
            .unwrap();
    }
    writeln!(w, "observed").unwrap();
    for constructor in &image.observed {
        let arguments: Vec<String> = constructor
            .arguments
            .iter()
            .map(|s| s.to_string())
            .collect();
        writeln!(w, "  {} : {} -> {}", constructor.label, words(&arguments), constructor.result)
            .unwrap();
    }
    writeln!(w, "rules").unwrap();
    for (index, rule) in image.rules.iter().enumerate() {
        writeln!(
            w,
            "  {index} {} : {} | {} ~> {} | {}",
            rule.name,
            rule.sort,
            rule.left,
            rule.right,
            variables(&rule.variables)
        )
        .unwrap();
        for premise in &rule.intrinsics {
            writeln!(
                w,
                "    intrinsic {}({}) => {}",
                premise.op,
                premise.inputs.join(" "),
                variables(&premise.outputs)
            )
            .unwrap();
        }
        if let Some(reason) = &rule.withheld {
            writeln!(w, "    withheld: {reason}").unwrap();
        }
    }
    writeln!(w, "schemata").unwrap();
    for schema in &image.schemata {
        writeln!(
            w,
            "  {} @{} | {} | hole {} | parameters {} | shared {} | pattern {}",
            image.rules[schema.rule].name,
            position(&schema.position),
            schema.context,
            schema.hole_sort,
            variables(&schema.parameters),
            variables(&schema.shared),
            schema.pattern
        )
        .unwrap();
    }
    writeln!(w, "tau {}", words(&image.tau)).unwrap();
    writeln!(w, "reactive").unwrap();
    for (sort, entries) in &image.reactive {
        for entry in entries {
            let positions: Vec<String> = entry.positions.iter().map(u32::to_string).collect();
            writeln!(w, "  {sort} : {} {}", entry.constructor, positions.join(" ")).unwrap();
        }
    }
    match &image.limits {
        None => writeln!(w, "limits -").unwrap(),
        Some(limits) => {
            let entries: Vec<String> = limits
                .entries
                .iter()
                .map(|(k, v)| format!("{k}={v}"))
                .collect();
            writeln!(w, "limits {}", words(&entries)).unwrap();
        },
    }
    let report = &image.report;
    let yes_no = |b: bool| if b { "yes" } else { "no" };
    writeln!(w, "report").unwrap();
    writeln!(w, "  equations-interpreted {}", yes_no(report.equations_interpreted)).unwrap();
    writeln!(w, "  equations {}", report.equation_count).unwrap();
    writeln!(w, "  adequacy-claimed {}", yes_no(report.adequacy_claimed)).unwrap();
    for hypothesis in &report.hypotheses {
        writeln!(
            w,
            "  hypothesis {} {}: {}",
            hypothesis.name,
            hypothesis.status.spelling(),
            hypothesis.note
        )
        .unwrap();
    }
    writeln!(w, "  congruence-rules {}", words(&report.congruence_rules)).unwrap();
    writeln!(w, "  unrecognised-conditional-rules").unwrap();
    for (name, reason) in &report.unrecognised_conditional_rules {
        writeln!(w, "    {name}: {reason}").unwrap();
    }
    writeln!(w, "  rules-with-intrinsics {}", words(&report.rules_with_intrinsics)).unwrap();
    let twins: Vec<String> = report.twin_rules.iter().map(|g| g.join("=")).collect();
    writeln!(w, "  twin-rules {}", words(&twins)).unwrap();
    out
}
