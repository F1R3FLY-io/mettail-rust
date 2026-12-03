use super::{BehavioralPred, QuantifiedDomain, Quantifier};
use crate::behavioral_algebra::BehavioralFormula;

enum LowerTask<'pred> {
    Visit(&'pred BehavioralPred),
    Quantified {
        quantifier: Quantifier,
        var: &'pred str,
        domain: &'pred Option<QuantifiedDomain>,
        value_base: usize,
    },
    And(usize),
    Or(usize),
    Not(usize),
    Implies(usize),
}

pub(super) fn to_behavioral_formula(root: &BehavioralPred) -> Option<BehavioralFormula> {
    let mut tasks = vec![LowerTask::Visit(root)];
    let mut values = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            LowerTask::Visit(BehavioralPred::Top) => values.push(BehavioralFormula::Top),
            LowerTask::Visit(BehavioralPred::RelationQuery { relation_name, args, negated }) => {
                let relation = BehavioralFormula::Relation {
                    name: relation_name.clone(),
                    args: args.iter().map(super::to_arg).collect(),
                };
                values.push(if *negated {
                    BehavioralFormula::Not(Box::new(relation))
                } else {
                    relation
                });
            },
            LowerTask::Visit(BehavioralPred::Quantified { quantifier, var, domain, body }) => {
                let value_base = values.len();
                tasks.push(LowerTask::Quantified {
                    quantifier: *quantifier,
                    var,
                    domain,
                    value_base,
                });
                tasks.push(LowerTask::Visit(body));
            },
            LowerTask::Visit(BehavioralPred::And(left, right)) => {
                push_lower_binary(&mut tasks, &values, LowerTask::And, left, right);
            },
            LowerTask::Visit(BehavioralPred::Or(left, right)) => {
                push_lower_binary(&mut tasks, &values, LowerTask::Or, left, right);
            },
            LowerTask::Visit(BehavioralPred::Not(inner)) => {
                let value_base = values.len();
                tasks.push(LowerTask::Not(value_base));
                tasks.push(LowerTask::Visit(inner));
            },
            LowerTask::Visit(BehavioralPred::Implies(left, right)) => {
                push_lower_binary(&mut tasks, &values, LowerTask::Implies, left, right);
            },
            LowerTask::Visit(BehavioralPred::AcMatch { .. }) => return None,
            LowerTask::Quantified { quantifier, var, domain, value_base } => {
                let body = values
                    .pop()
                    .expect("behavioral lowering lost a quantified body");
                values.truncate(value_base);
                let fields = (var.to_owned(), super::to_qdomain(domain.as_ref()));
                values.push(match quantifier {
                    Quantifier::ForAll => BehavioralFormula::Forall {
                        var: fields.0,
                        domain: fields.1,
                        body: Box::new(body),
                    },
                    Quantifier::Exists => BehavioralFormula::Exists {
                        var: fields.0,
                        domain: fields.1,
                        body: Box::new(body),
                    },
                });
            },
            LowerTask::And(value_base) => {
                finish_lower_binary(&mut values, value_base, |left, right| {
                    BehavioralFormula::And(Box::new(left), Box::new(right))
                })
            },
            LowerTask::Or(value_base) => {
                finish_lower_binary(&mut values, value_base, |left, right| {
                    BehavioralFormula::Or(Box::new(left), Box::new(right))
                })
            },
            LowerTask::Not(value_base) => {
                let inner = values
                    .pop()
                    .expect("behavioral lowering lost a negated operand");
                values.truncate(value_base);
                values.push(BehavioralFormula::Not(Box::new(inner)));
            },
            LowerTask::Implies(value_base) => {
                finish_lower_binary(&mut values, value_base, |left, right| {
                    BehavioralFormula::Or(
                        Box::new(BehavioralFormula::Not(Box::new(left))),
                        Box::new(right),
                    )
                })
            },
        }
    }
    debug_assert_eq!(values.len(), 1);
    values.pop()
}

fn push_lower_binary<'pred>(
    tasks: &mut Vec<LowerTask<'pred>>,
    values: &[BehavioralFormula],
    finish: impl FnOnce(usize) -> LowerTask<'pred>,
    left: &'pred BehavioralPred,
    right: &'pred BehavioralPred,
) {
    tasks.push(finish(values.len()));
    tasks.push(LowerTask::Visit(right));
    tasks.push(LowerTask::Visit(left));
}

fn finish_lower_binary(
    values: &mut Vec<BehavioralFormula>,
    value_base: usize,
    build: impl FnOnce(BehavioralFormula, BehavioralFormula) -> BehavioralFormula,
) {
    let right = values
        .pop()
        .expect("behavioral lowering lost a right operand");
    let left = values
        .pop()
        .expect("behavioral lowering lost a left operand");
    values.truncate(value_base);
    values.push(build(left, right));
}
