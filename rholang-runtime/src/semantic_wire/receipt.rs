//! The V1 finite-depth schema checked by SemanticReceiptWire.v. Resource tag 2
//! extends it with the checked Cost(G) normalization trace modeled by
//! CheckedCostImage.v; tags 0 and 1 and the enclosing receipt stay unchanged.
//!
//! Tuple materialization reserves one logical value descriptor and eight bytes
//! per child slot before allocation. Owned byte vectors move into the wire;
//! copying a fingerprint or decoding a borrowed byte vector separately charges
//! its bytes. Every variable roster is iterative. Receipt work fields are data,
//! never recharged as execution. This is transport, not proof verification.

use super::{decode_u32, decode_u64, encode_u64, SemanticWireError, VALUE_DESCRIPTOR_BYTES};
use crate::language_install::{exact_expr, exact_list, wire_list};
use crate::semantic_service::{SemanticServiceResult, SemanticStepResult};
use mettail_dovetail_runtime::{
    SemanticGradedNormalizationHopReceiptV2, SemanticGradedNormalizationProofReceiptV2,
    SemanticIntrinsicOpcodeV1, SemanticIntrinsicReceiptV1, SemanticJudgmentProofReceipt,
    SemanticJudgmentProofStep, SemanticNormalizationHopReceiptV1,
    SemanticNormalizationStepReceiptV1, SemanticPremiseReceipt, SemanticResourceReceipt,
    SemanticTransitionReceipt,
};
use mettail_grammar_core::{
    SemanticEffectClassV1, TheoryActionId, TheoryEffectId, TheoryJudgmentId,
    TheoryJudgmentRuleProgramId, TheoryRuleProgramId, TheorySortId,
};
use mettail_rholang_codegen::{DynamicReflectionError, ReflectedCodecBudget};
use models::rhoapi::{expr::ExprInstance, Par};
use models::rust::utils::new_gbytearray_par;

type Result<T> = std::result::Result<T, SemanticWireError>;

#[cfg(test)]
mod tuple_tests;

pub(super) fn slots<T, C: FnMut() -> bool>(
    length: usize,
    visit: usize,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<Vec<T>> {
    let bytes = length
        .checked_mul(8)
        .and_then(|n| n.checked_add(VALUE_DESCRIPTOR_BYTES))
        .ok_or(DynamicReflectionError::PayloadByteLimit)?;
    budget.charge(visit, bytes)?;
    let mut out = Vec::new();
    out.try_reserve_exact(length)
        .map_err(|_| DynamicReflectionError::AllocationFailed)?;
    Ok(out)
}

pub(super) struct Encoder<'a, 'b, C> {
    pub(super) budget: &'a mut ReflectedCodecBudget<'b, C>,
}

pub(super) struct TupleFields<const N: usize> {
    values: Vec<Par>,
}

impl<const N: usize> TupleFields<N> {
    pub(super) fn push(&mut self, value: Par) -> Result<()> {
        if self.values.len() >= N {
            return Err(SemanticWireError::Shape("tuple field overflow"));
        }
        self.values.push(value);
        Ok(())
    }

    fn finish(self) -> Result<Par> {
        if self.values.len() != N {
            return Err(SemanticWireError::Shape("tuple field count"));
        }
        Ok(wire_list(self.values))
    }
}

impl<C: FnMut() -> bool> Encoder<'_, '_, C> {
    pub(super) fn uint(&mut self, n: impl Into<u64>) -> Result<Par> {
        encode_u64(n.into(), self.budget)
    }

    pub(super) fn tuple<const N: usize>(
        &mut self,
        fields: impl FnOnce(&mut Self, &mut TupleFields<N>) -> Result<()>,
    ) -> Result<Par> {
        let mut out = TupleFields { values: slots(N, 1, self.budget)? };
        fields(self, &mut out)?;
        out.finish()
    }

    pub(super) fn roster<T>(
        &mut self,
        items: Vec<T>,
        mut encode: impl FnMut(&mut Self, T) -> Result<Par>,
    ) -> Result<Par> {
        let mut out = slots(items.len(), 1, self.budget)?;
        for item in items {
            out.push(encode(self, item)?);
        }
        Ok(wire_list(out))
    }

    pub(super) fn bytes(&mut self, bytes: Vec<u8>) -> Result<Par> {
        self.budget.charge(1, VALUE_DESCRIPTOR_BYTES)?;
        Ok(new_gbytearray_par(bytes, Vec::new(), false))
    }

    pub(super) fn fingerprint(&mut self, bytes: [u8; 32]) -> Result<Par> {
        self.budget.charge(33, VALUE_DESCRIPTOR_BYTES + 32)?;
        let mut out = Vec::new();
        out.try_reserve_exact(32)
            .map_err(|_| DynamicReflectionError::AllocationFailed)?;
        out.extend_from_slice(&bytes);
        Ok(new_gbytearray_par(out, Vec::new(), false))
    }

    fn optional_uint(&mut self, value: Option<u64>) -> Result<Par> {
        match value {
            None => self.tuple::<1>(|e, fields| {
                fields.push(e.uint(0u32)?)?;
                Ok(())
            }),
            Some(value) => self.tuple::<2>(|e, fields| {
                fields.push(e.uint(1u32)?)?;
                fields.push(e.uint(value)?)?;
                Ok(())
            }),
        }
    }

    fn judgment_proof_step(&mut self, step: SemanticJudgmentProofStep) -> Result<Par> {
        self.tuple::<4>(|e, fields| {
            fields.push(e.uint(step.activation)?)?;
            fields.push(e.uint(step.rule.0)?)?;
            fields.push(e.optional_uint(step.parent_activation)?)?;
            fields.push(e.optional_uint(step.premise_index.map(u64::from))?)?;
            Ok(())
        })
    }

    fn judgment_proof(&mut self, proof: SemanticJudgmentProofReceipt) -> Result<Par> {
        self.tuple::<7>(|e, fields| {
            fields.push(e.fingerprint(proof.language_fingerprint)?)?;
            fields.push(e.fingerprint(proof.theory_fingerprint)?)?;
            fields.push(e.fingerprint(proof.image_fingerprint)?)?;
            fields.push(e.uint(proof.judgment.0)?)?;
            fields.push(e.roster(proof.arguments, Self::bytes)?)?;
            fields.push(e.roster(proof.steps, Self::judgment_proof_step)?)?;
            fields.push(e.uint(proof.work)?)?;
            Ok(())
        })
    }

    pub(super) fn premise(&mut self, p: SemanticPremiseReceipt) -> Result<Par> {
        let tag = premise_tag(&p);
        match p {
            SemanticPremiseReceipt::Freshness { rule, premise } => self.tuple::<3>(|e, fields| {
                fields.push(e.uint(tag)?)?;
                fields.push(e.uint(rule.0)?)?;
                fields.push(e.uint(premise)?)?;
                Ok(())
            }),
            SemanticPremiseReceipt::Transition { rule, premise, child_rule } => {
                self.tuple::<4>(|e, fields| {
                    fields.push(e.uint(tag)?)?;
                    fields.push(e.uint(rule.0)?)?;
                    fields.push(e.uint(premise)?)?;
                    fields.push(e.uint(child_rule.0)?)?;
                    Ok(())
                })
            },
            SemanticPremiseReceipt::Judgment {
                rule,
                premise,
                judgment,
                proofs,
                proof_steps,
            } => self.tuple::<6>(|e, fields| {
                fields.push(e.uint(tag)?)?;
                fields.push(e.uint(rule.0)?)?;
                fields.push(e.uint(premise)?)?;
                fields.push(e.uint(judgment.0)?)?;
                fields.push(e.uint(proofs)?)?;
                fields.push(e.uint(proof_steps)?)?;
                Ok(())
            }),
            SemanticPremiseReceipt::JudgmentProof { rule, premise, proof } => {
                self.tuple::<4>(|e, fields| {
                    fields.push(e.uint(tag)?)?;
                    fields.push(e.uint(rule.0)?)?;
                    fields.push(e.uint(premise)?)?;
                    fields.push(e.judgment_proof(proof)?)?;
                    Ok(())
                })
            },
            SemanticPremiseReceipt::ForAll { rule, premise, elements } => {
                self.tuple::<4>(|e, fields| {
                    fields.push(e.uint(tag)?)?;
                    fields.push(e.uint(rule.0)?)?;
                    fields.push(e.uint(premise)?)?;
                    fields.push(e.uint(elements)?)?;
                    Ok(())
                })
            },
            SemanticPremiseReceipt::Intrinsic { rule, premise, receipt } => {
                self.tuple::<7>(|e, fields| {
                    fields.push(e.uint(tag)?)?;
                    fields.push(e.uint(rule.0)?)?;
                    fields.push(e.uint(premise)?)?;
                    fields.push(e.uint(opcode_tag(receipt.opcode))?)?;
                    fields.push(e.roster(receipt.inputs, Self::bytes)?)?;
                    fields.push(e.roster(receipt.outputs, Self::bytes)?)?;
                    fields.push(e.uint(receipt.work)?)?;
                    Ok(())
                })
            },
            SemanticPremiseReceipt::Guard {
                rule,
                premise,
                guard_commitment,
                evidence_commitment,
            } => self.tuple::<5>(|e, fields| {
                fields.push(e.uint(tag)?)?;
                fields.push(e.uint(rule.0)?)?;
                fields.push(e.uint(premise)?)?;
                fields.push(e.fingerprint(guard_commitment)?)?;
                fields.push(e.fingerprint(evidence_commitment)?)?;
                Ok(())
            }),
        }
    }

    fn step(&mut self, s: SemanticNormalizationStepReceiptV1) -> Result<Par> {
        self.tuple::<4>(|e, fields| {
            fields.push(e.uint(s.rule.0)?)?;
            fields.push(e.bytes(s.before)?)?;
            fields.push(e.bytes(s.after)?)?;
            fields.push(e.roster(s.premises, Self::premise)?)?;
            Ok(())
        })
    }

    pub(super) fn hop(&mut self, h: SemanticNormalizationHopReceiptV1) -> Result<Par> {
        self.tuple::<4>(|e, fields| {
            fields.push(e.bytes(h.before)?)?;
            fields.push(e.bytes(h.after)?)?;
            fields.push(e.roster(h.exhaustive_proofs, Self::step)?)?;
            fields.push(e.uint(h.charged_work)?)?;
            Ok(())
        })
    }

    fn graded_proof(&mut self, proof: SemanticGradedNormalizationProofReceiptV2) -> Result<Par> {
        self.tuple::<2>(|e, fields| {
            fields.push(e.step(proof.proof)?)?;
            fields.push(e.bytes(proof.grade)?)?;
            Ok(())
        })
    }

    fn graded_hop(&mut self, hop: SemanticGradedNormalizationHopReceiptV2) -> Result<Par> {
        self.tuple::<5>(|e, fields| {
            fields.push(e.bytes(hop.before)?)?;
            fields.push(e.bytes(hop.after)?)?;
            fields.push(e.roster(hop.exhaustive_proofs, Self::graded_proof)?)?;
            fields.push(e.uint(hop.selected_proof as u64)?)?;
            fields.push(e.uint(hop.charged_work)?)?;
            Ok(())
        })
    }

    pub(super) fn resource(&mut self, r: SemanticResourceReceipt) -> Result<Par> {
        match r {
            SemanticResourceReceipt::NoSemanticGrade => self.tuple::<1>(|e, fields| {
                fields.push(e.uint(0_u32)?)?;
                Ok(())
            }),
            SemanticResourceReceipt::Checked {
                grade_sort,
                grade,
                cost_image_fingerprint,
            } => self.tuple::<4>(|e, fields| {
                fields.push(e.uint(1_u32)?)?;
                fields.push(e.uint(grade_sort.0)?)?;
                fields.push(e.bytes(grade)?)?;
                fields.push(e.fingerprint(cost_image_fingerprint)?)?;
                Ok(())
            }),
            SemanticResourceReceipt::CheckedTraceV2 {
                grade_sort,
                grade,
                cost_image_fingerprint,
                entry_grade,
                hops,
            } => self.tuple::<6>(|e, fields| {
                fields.push(e.uint(2_u32)?)?;
                fields.push(e.uint(grade_sort.0)?)?;
                fields.push(e.bytes(grade)?)?;
                fields.push(e.fingerprint(cost_image_fingerprint)?)?;
                fields.push(e.bytes(entry_grade)?)?;
                fields.push(e.roster(hops, Self::graded_hop)?)?;
                Ok(())
            }),
        }
    }

    fn receipt(&mut self, r: SemanticTransitionReceipt) -> Result<Par> {
        self.tuple::<13>(|e, fields| {
            fields.push(e.fingerprint(r.language_fingerprint)?)?;
            fields.push(e.fingerprint(r.theory_fingerprint)?)?;
            fields.push(e.fingerprint(r.image_fingerprint)?)?;
            fields.push(e.uint(r.action.0)?)?;
            fields.push(e.uint(r.rule.0)?)?;
            fields.push(e.bytes(r.input)?)?;
            fields.push(e.bytes(r.output)?)?;
            fields.push(e.uint(r.effect.0)?)?;
            fields.push(e.uint(effect_tag(r.effect_class))?)?;
            fields.push(e.resource(r.resource)?)?;
            fields.push(e.roster(r.premises, Self::premise)?)?;
            fields.push(e.roster(r.normalization_hops, Self::hop)?)?;
            fields.push(e.uint(r.work)?)?;
            Ok(())
        })
    }
}

pub(super) fn premise_tag(premise: &SemanticPremiseReceipt) -> u32 {
    match premise {
        SemanticPremiseReceipt::Freshness { .. } => 0,
        SemanticPremiseReceipt::Transition { .. } => 1,
        SemanticPremiseReceipt::Judgment { .. } => 2,
        SemanticPremiseReceipt::ForAll { .. } => 3,
        SemanticPremiseReceipt::Intrinsic { .. } => 4,
        SemanticPremiseReceipt::Guard { .. } => 5,
        SemanticPremiseReceipt::JudgmentProof { .. } => 6,
    }
}

pub(super) fn opcode_tag(opcode: SemanticIntrinsicOpcodeV1) -> u32 {
    match opcode {
        SemanticIntrinsicOpcodeV1::ExactTermEq => 0,
        SemanticIntrinsicOpcodeV1::Utf8AtEnd => 1,
        SemanticIntrinsicOpcodeV1::Utf8ScalarAt => 2,
        SemanticIntrinsicOpcodeV1::Utf8Slice => 3,
        SemanticIntrinsicOpcodeV1::CheckedNatAdd => 4,
        SemanticIntrinsicOpcodeV1::Utf8ConcatMany => 5,
    }
}

pub(super) fn effect_tag(effect: SemanticEffectClassV1) -> u32 {
    match effect {
        SemanticEffectClassV1::Pure => 0,
        SemanticEffectClassV1::Structural => 1,
        SemanticEffectClassV1::Behavioral => 2,
        SemanticEffectClassV1::Resource => 3,
        SemanticEffectClassV1::External => 4,
    }
}

pub(super) struct Decoder<'a, 'b, C> {
    pub(super) budget: &'a mut ReflectedCodecBudget<'b, C>,
}

impl<C: FnMut() -> bool> Decoder<'_, '_, C> {
    pub(super) fn uint(&mut self, value: &Par) -> Result<u64> {
        decode_u64(value, self.budget)
    }
    fn coordinate(&mut self, value: &Par) -> Result<u32> {
        decode_u32(value, self.budget)
    }

    fn literal(&mut self, value: &Par) -> Result<()> {
        self.budget.charge(1, 0)?;
        if !value.locally_free.is_empty() || value.connective_used {
            return Err(SemanticWireError::Shape("receipt has nonliteral metadata"));
        }
        Ok(())
    }

    pub(super) fn list<'v>(&mut self, value: &'v Par) -> Result<&'v [Par]> {
        self.literal(value)?;
        match exact_expr(value) {
            Some(ExprInstance::EListBody(list))
                if list.locally_free.is_empty() && !list.connective_used =>
            {
                exact_list(value).ok_or(SemanticWireError::Shape("expected an exact receipt list"))
            },
            _ => Err(SemanticWireError::Shape("expected a closed receipt list")),
        }
    }

    pub(super) fn tuple<'v, const N: usize>(&mut self, value: &'v Par) -> Result<&'v [Par; N]> {
        self.list(value)?
            .try_into()
            .map_err(|_| SemanticWireError::Shape("receipt tuple arity"))
    }

    pub(super) fn roster<T>(
        &mut self,
        value: &Par,
        mut decode: impl FnMut(&mut Self, &Par) -> Result<T>,
    ) -> Result<Vec<T>> {
        let values = self.list(value)?;
        let mut out = slots(values.len(), 0, self.budget)?;
        for value in values {
            out.push(decode(self, value)?);
        }
        Ok(out)
    }

    fn borrowed_bytes<'v>(&mut self, value: &'v Par) -> Result<&'v [u8]> {
        self.literal(value)?;
        match exact_expr(value) {
            Some(ExprInstance::GByteArray(bytes)) => Ok(bytes),
            _ => Err(SemanticWireError::Shape("expected receipt bytes")),
        }
    }

    pub(super) fn bytes(&mut self, value: &Par) -> Result<Vec<u8>> {
        let bytes = self.borrowed_bytes(value)?;
        let reservation = bytes
            .len()
            .checked_add(VALUE_DESCRIPTOR_BYTES)
            .ok_or(DynamicReflectionError::PayloadByteLimit)?;
        self.budget.charge(bytes.len(), reservation)?;
        let mut out = Vec::new();
        out.try_reserve_exact(bytes.len())
            .map_err(|_| DynamicReflectionError::AllocationFailed)?;
        out.extend_from_slice(bytes);
        Ok(out)
    }

    pub(super) fn fingerprint(&mut self, value: &Par) -> Result<[u8; 32]> {
        let bytes = self.borrowed_bytes(value)?;
        let bytes: &[u8; 32] = bytes
            .try_into()
            .map_err(|_| SemanticWireError::Shape("expected 32-byte commitment"))?;
        self.budget.charge(32, 32)?;
        Ok(*bytes)
    }

    fn optional_uint(&mut self, value: &Par) -> Result<Option<u64>> {
        let (tag, payload) = self
            .list(value)?
            .split_first()
            .ok_or(SemanticWireError::Shape("empty optional coordinate"))?;
        match (self.coordinate(tag)?, payload) {
            (0, []) => Ok(None),
            (1, [value]) => Ok(Some(self.uint(value)?)),
            _ => Err(SemanticWireError::Shape("optional coordinate tag or arity")),
        }
    }

    fn judgment_proof_step(&mut self, value: &Par) -> Result<SemanticJudgmentProofStep> {
        let [activation, rule, parent, premise] = self.tuple(value)?;
        let premise_index = self
            .optional_uint(premise)?
            .map(|value| {
                u32::try_from(value)
                    .map_err(|_| SemanticWireError::Shape("proof premise coordinate overflow"))
            })
            .transpose()?;
        Ok(SemanticJudgmentProofStep {
            activation: self.uint(activation)?,
            rule: TheoryJudgmentRuleProgramId(self.coordinate(rule)?),
            parent_activation: self.optional_uint(parent)?,
            premise_index,
        })
    }

    fn judgment_proof(&mut self, value: &Par) -> Result<SemanticJudgmentProofReceipt> {
        let [language, theory, image, judgment, arguments, steps, work] = self.tuple(value)?;
        Ok(SemanticJudgmentProofReceipt {
            language_fingerprint: self.fingerprint(language)?,
            theory_fingerprint: self.fingerprint(theory)?,
            image_fingerprint: self.fingerprint(image)?,
            judgment: TheoryJudgmentId(self.coordinate(judgment)?),
            arguments: self.roster(arguments, Self::bytes)?,
            steps: self.roster(steps, Self::judgment_proof_step)?,
            work: self.uint(work)?,
        })
    }

    pub(super) fn premise(&mut self, value: &Par) -> Result<SemanticPremiseReceipt> {
        let (tag, payload) = self
            .list(value)?
            .split_first()
            .ok_or(SemanticWireError::Shape("empty premise"))?;
        Ok(match (self.coordinate(tag)?, payload) {
            (0, [rule, premise]) => SemanticPremiseReceipt::Freshness {
                rule: TheoryRuleProgramId(self.coordinate(rule)?),
                premise: self.coordinate(premise)?,
            },
            (1, [rule, premise, child]) => SemanticPremiseReceipt::Transition {
                rule: TheoryRuleProgramId(self.coordinate(rule)?),
                premise: self.coordinate(premise)?,
                child_rule: TheoryRuleProgramId(self.coordinate(child)?),
            },
            (2, [rule, premise, judgment, proofs, steps]) => SemanticPremiseReceipt::Judgment {
                rule: TheoryRuleProgramId(self.coordinate(rule)?),
                premise: self.coordinate(premise)?,
                judgment: TheoryJudgmentId(self.coordinate(judgment)?),
                proofs: self.coordinate(proofs)?,
                proof_steps: self.coordinate(steps)?,
            },
            (6, [rule, premise, proof]) => SemanticPremiseReceipt::JudgmentProof {
                rule: TheoryRuleProgramId(self.coordinate(rule)?),
                premise: self.coordinate(premise)?,
                proof: self.judgment_proof(proof)?,
            },
            (3, [rule, premise, elements]) => SemanticPremiseReceipt::ForAll {
                rule: TheoryRuleProgramId(self.coordinate(rule)?),
                premise: self.coordinate(premise)?,
                elements: self.coordinate(elements)?,
            },
            (4, [rule, premise, opcode, inputs, outputs, work]) => {
                SemanticPremiseReceipt::Intrinsic {
                    rule: TheoryRuleProgramId(self.coordinate(rule)?),
                    premise: self.coordinate(premise)?,
                    receipt: SemanticIntrinsicReceiptV1 {
                        opcode: match self.coordinate(opcode)? {
                            0 => SemanticIntrinsicOpcodeV1::ExactTermEq,
                            1 => SemanticIntrinsicOpcodeV1::Utf8AtEnd,
                            2 => SemanticIntrinsicOpcodeV1::Utf8ScalarAt,
                            3 => SemanticIntrinsicOpcodeV1::Utf8Slice,
                            4 => SemanticIntrinsicOpcodeV1::CheckedNatAdd,
                            5 => SemanticIntrinsicOpcodeV1::Utf8ConcatMany,
                            _ => return Err(SemanticWireError::Shape("unknown intrinsic opcode")),
                        },
                        inputs: self.roster(inputs, Self::bytes)?,
                        outputs: self.roster(outputs, Self::bytes)?,
                        work: self.uint(work)?,
                    },
                }
            },
            (5, [rule, premise, guard, evidence]) => SemanticPremiseReceipt::Guard {
                rule: TheoryRuleProgramId(self.coordinate(rule)?),
                premise: self.coordinate(premise)?,
                guard_commitment: self.fingerprint(guard)?,
                evidence_commitment: self.fingerprint(evidence)?,
            },
            _ => return Err(SemanticWireError::Shape("unknown premise tag or arity")),
        })
    }

    fn step(&mut self, value: &Par) -> Result<SemanticNormalizationStepReceiptV1> {
        let [rule, before, after, premises] = self.tuple(value)?;
        Ok(SemanticNormalizationStepReceiptV1 {
            rule: TheoryRuleProgramId(self.coordinate(rule)?),
            before: self.bytes(before)?,
            after: self.bytes(after)?,
            premises: self.roster(premises, Self::premise)?,
        })
    }

    pub(super) fn hop(&mut self, value: &Par) -> Result<SemanticNormalizationHopReceiptV1> {
        let [before, after, proofs, work] = self.tuple(value)?;
        Ok(SemanticNormalizationHopReceiptV1 {
            before: self.bytes(before)?,
            after: self.bytes(after)?,
            exhaustive_proofs: self.roster(proofs, Self::step)?,
            charged_work: self.uint(work)?,
        })
    }

    fn graded_proof(&mut self, value: &Par) -> Result<SemanticGradedNormalizationProofReceiptV2> {
        let [proof, grade] = self.tuple(value)?;
        Ok(SemanticGradedNormalizationProofReceiptV2 {
            proof: self.step(proof)?,
            grade: self.bytes(grade)?,
        })
    }

    fn graded_hop(&mut self, value: &Par) -> Result<SemanticGradedNormalizationHopReceiptV2> {
        let [before, after, proofs, selected, work] = self.tuple(value)?;
        let selected_proof = usize::try_from(self.uint(selected)?)
            .map_err(|_| SemanticWireError::Shape("graded proof ordinal overflow"))?;
        Ok(SemanticGradedNormalizationHopReceiptV2 {
            before: self.bytes(before)?,
            after: self.bytes(after)?,
            exhaustive_proofs: self.roster(proofs, Self::graded_proof)?,
            selected_proof,
            charged_work: self.uint(work)?,
        })
    }

    pub(super) fn resource(&mut self, value: &Par) -> Result<SemanticResourceReceipt> {
        let (tag, payload) = self
            .list(value)?
            .split_first()
            .ok_or(SemanticWireError::Shape("empty resource"))?;
        Ok(match (self.coordinate(tag)?, payload) {
            (0, []) => SemanticResourceReceipt::NoSemanticGrade,
            (1, [sort, grade, image]) => SemanticResourceReceipt::Checked {
                grade_sort: TheorySortId(self.coordinate(sort)?),
                grade: self.bytes(grade)?,
                cost_image_fingerprint: self.fingerprint(image)?,
            },
            (2, [sort, grade, image, entry_grade, hops]) => {
                SemanticResourceReceipt::CheckedTraceV2 {
                    grade_sort: TheorySortId(self.coordinate(sort)?),
                    grade: self.bytes(grade)?,
                    cost_image_fingerprint: self.fingerprint(image)?,
                    entry_grade: self.bytes(entry_grade)?,
                    hops: self.roster(hops, Self::graded_hop)?,
                }
            },
            _ => return Err(SemanticWireError::Shape("unknown resource tag or arity")),
        })
    }

    fn receipt(&mut self, value: &Par) -> Result<SemanticTransitionReceipt> {
        let [language, theory, image, action, rule, input, output, effect, class, resource, premises, hops, work] =
            self.tuple(value)?;
        self.budget.charge(0, VALUE_DESCRIPTOR_BYTES)?;
        Ok(SemanticTransitionReceipt {
            language_fingerprint: self.fingerprint(language)?,
            theory_fingerprint: self.fingerprint(theory)?,
            image_fingerprint: self.fingerprint(image)?,
            action: TheoryActionId(self.coordinate(action)?),
            rule: TheoryRuleProgramId(self.coordinate(rule)?),
            input: self.bytes(input)?,
            output: self.bytes(output)?,
            effect: TheoryEffectId(self.coordinate(effect)?),
            effect_class: match self.coordinate(class)? {
                0 => SemanticEffectClassV1::Pure,
                1 => SemanticEffectClassV1::Structural,
                2 => SemanticEffectClassV1::Behavioral,
                3 => SemanticEffectClassV1::Resource,
                4 => SemanticEffectClassV1::External,
                _ => return Err(SemanticWireError::Shape("unknown effect class")),
            },
            resource: self.resource(resource)?,
            premises: self.roster(premises, Self::premise)?,
            normalization_hops: self.roster(hops, Self::hop)?,
            work: self.uint(work)?,
        })
    }
}

/// Move a complete neutral receipt into its version-one structural wire form.
/// No result ordering, semantic verification or publication is performed here.
pub fn encode_receipt_v1<C: FnMut() -> bool>(
    receipt: SemanticTransitionReceipt,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<Par> {
    let encoded = Encoder { budget }.receipt(receipt)?;
    budget.charge(0, 0)?;
    Ok(encoded)
}

/// Encode one exact directed-rewrite witness for a public lookahead trace
/// marker. This reuses the receipt codec's bounded, canonical step schema;
/// equal target terms do not erase distinct rule or premise evidence.
pub(crate) fn encode_normalization_step_v1<C: FnMut() -> bool>(
    step: SemanticNormalizationStepReceiptV1,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<Par> {
    let encoded = Encoder { budget }.step(step)?;
    budget.charge(0, 0)?;
    Ok(encoded)
}

/// Consume fresh, already validated and charged graph step results in kernel ordinal order.
/// Each closed successor term moves beside its complete step receipt. Equal successors with
/// distinct rules or premises stay distinct. This boundary does not authorize publication.
pub(crate) fn encode_step_results_v1<C: FnMut() -> bool>(
    results: Vec<SemanticStepResult>,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<Par> {
    let encoded = Encoder { budget }.roster(results, |e, result| {
        e.budget.charge(1, 0)?;
        if !result.term.locally_free.is_empty() || result.term.connective_used {
            return Err(SemanticWireError::Shape("graph step result term is not closed"));
        }
        e.tuple::<2>(|e, fields| {
            fields.push(result.term)?;
            fields.push(e.step(result.receipt)?)?;
            Ok(())
        })
    })?;
    budget.charge(0, 0)?;
    Ok(encoded)
}

/// Consume fresh, already validated and charged service results. Whole-record
/// sorting retains all occurrences; each closed term then moves beside its
/// complete receipt. On any error all private output is dropped, never returned
/// as a successful prefix. This boundary does not authorize publication.
pub(crate) fn encode_results_v1<C: FnMut() -> bool>(
    mut results: Vec<SemanticServiceResult>,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<Par> {
    super::sort_results(&mut results, budget)?;
    let encoded = Encoder { budget }.roster(results, |e, result| {
        e.budget.charge(1, 0)?;
        if !result.term.locally_free.is_empty() || result.term.connective_used {
            return Err(SemanticWireError::Shape("semantic result term is not closed"));
        }
        e.tuple::<2>(|e, fields| {
            fields.push(result.term)?;
            fields.push(e.receipt(result.receipt)?)?;
            Ok(())
        })
    })?;
    budget.charge(0, 0)?;
    Ok(encoded)
}

/// Preallocate the owned producer's singleton payload before execution can
/// exhaust its allowance. The final push consumes this capacity without a
/// second reservation; the enclosing completion envelope is prepaid separately.
pub(crate) fn reserve_reply_payload<C: FnMut() -> bool>(
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<Vec<Par>> {
    slots(1, 1, budget)
}

/// Decode every field with bounded allocations. A decoded receipt is data,
/// never evidence that a semantic transition occurred or authority to execute it.
pub fn decode_receipt_v1<C: FnMut() -> bool>(
    value: &Par,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<SemanticTransitionReceipt> {
    let receipt = Decoder { budget }.receipt(value)?;
    budget.charge(0, 0)?;
    Ok(receipt)
}

/// One result of a proven graph step reply (`rho:mettail:flt:step`). The term is borrowed from
/// the reply; the step receipt is decoded completely.
pub struct DecodedStepResult<'a> {
    pub term: &'a Par,
    pub receipt: SemanticNormalizationStepReceiptV1,
}

/// Decode the proven body of a graph step reply, the inverse of `encode_step_results_v1`:
/// `[term, step-receipt]` pairs in kernel ordinal order, with bounded allocations. A decoded
/// step receipt is data, never evidence that a step occurred or authority to execute it.
pub fn decode_step_results_v1<'a, C: FnMut() -> bool>(
    value: &'a Par,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<Vec<DecodedStepResult<'a>>> {
    let mut decoder = Decoder { budget };
    let values = decoder.list(value)?;
    let mut decoded = slots(values.len(), 0, decoder.budget)?;
    for value in values {
        let [term, receipt] = decoder.tuple(value)?;
        decoder.budget.charge(1, 0)?;
        if !term.locally_free.is_empty() || term.connective_used {
            return Err(SemanticWireError::Shape("graph step result term is not closed"));
        }
        decoded.push(DecodedStepResult { term, receipt: decoder.step(receipt)? });
    }
    budget.charge(0, 0)?;
    Ok(decoded)
}

#[cfg(test)]
#[path = "receipt/results_tests.rs"]
mod results_tests;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::semantic_service::tests::transport_receipt;
    use models::rhoapi::EList;
    use models::rust::utils::new_gint_par;

    fn encode(
        r: SemanticTransitionReceipt,
        wl: u64,
        bl: usize,
        stop: usize,
    ) -> (Result<Par>, u64, usize, usize) {
        let mut work = 7;
        let mut calls = 0;
        let mut cancel = || {
            calls += 1;
            calls == stop
        };
        let mut budget = ReflectedCodecBudget::new(&mut work, wl, bl, &mut cancel);
        let result = encode_receipt_v1(r, &mut budget);
        let remaining = budget.finish();
        (result, work, bl - remaining, calls)
    }

    fn decode(
        p: &Par,
        wl: u64,
        bl: usize,
        stop: usize,
    ) -> (Result<SemanticTransitionReceipt>, u64, usize, usize) {
        let mut work = 7;
        let mut calls = 0;
        let mut cancel = || {
            calls += 1;
            calls == stop
        };
        let mut budget = ReflectedCodecBudget::new(&mut work, wl, bl, &mut cancel);
        let result = decode_receipt_v1(p, &mut budget);
        let remaining = budget.finish();
        (result, work, bl - remaining, calls)
    }

    fn list_mut(value: &mut Par) -> &mut EList {
        match value.exprs[0]
            .expr_instance
            .as_mut()
            .expect("fixture expression")
        {
            ExprInstance::EListBody(list) => list,
            _ => panic!("fixture list"),
        }
    }

    #[test]
    fn normalization_step_marker_reuses_exact_bounded_receipt_schema() {
        let step = transport_receipt().normalization_hops[0].exhaustive_proofs[0].clone();
        let mut work = 0;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, 1_000_000, 1_000_000, &mut cancel);
        let marker = encode_normalization_step_v1(step.clone(), &mut budget)
            .expect("exact rewrite witness marker");
        let encoded_bytes = 1_000_000 - budget.finish();
        let encoded_work = work;
        let mut decode_work = 0;
        let mut decode_cancel = || false;
        let mut decode_budget =
            ReflectedCodecBudget::new(&mut decode_work, 1_000_000, 1_000_000, &mut decode_cancel);
        assert_eq!(Decoder { budget: &mut decode_budget }.step(&marker), Ok(step.clone()));
        let mut exact_work = 0;
        let mut exact_cancel = || false;
        let mut exact_budget = ReflectedCodecBudget::new(
            &mut exact_work,
            encoded_work,
            encoded_bytes,
            &mut exact_cancel,
        );
        assert_eq!(encode_normalization_step_v1(step, &mut exact_budget), Ok(marker));
    }

    /// The graph step reply body round-trips in kernel ordinal order: the encoder does not sort,
    /// and equal terms with distinct receipts stay distinct. A body that is not a list of pairs
    /// is refused.
    #[test]
    fn graph_step_results_round_trip_in_kernel_order_with_complete_receipts() {
        let step = transport_receipt().normalization_hops[0].exhaustive_proofs[0].clone();
        let results = || -> Vec<SemanticStepResult> {
            [(2_u8, 0_u8), (1, 0), (1, 1)]
                .into_iter()
                .map(|(term, after)| {
                    let mut receipt = step.clone();
                    receipt.after = vec![term, after];
                    SemanticStepResult {
                        term: new_gint_par(i64::from(term), Vec::new(), false),
                        receipt,
                    }
                })
                .collect()
        };
        let mut work = 0;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, 1_000_000, 1_000_000, &mut cancel);
        let encoded =
            encode_step_results_v1(results(), &mut budget).expect("closed step results encode");
        let decoded =
            decode_step_results_v1(&encoded, &mut budget).expect("the encoded step body decodes");
        let expected = results();
        assert_eq!(decoded.len(), expected.len());
        for (decoded, expected) in decoded.iter().zip(&expected) {
            assert_eq!(decoded.term, &expected.term);
            assert_eq!(decoded.receipt, expected.receipt);
        }
        let not_a_list = new_gint_par(7, Vec::new(), false);
        assert!(decode_step_results_v1(&not_a_list, &mut budget).is_err());
    }

    #[test]
    fn semantic_wire_receipt_preserves_every_variant_field_and_duplicate() {
        for effect in [
            SemanticEffectClassV1::Pure,
            SemanticEffectClassV1::Structural,
            SemanticEffectClassV1::Behavioral,
            SemanticEffectClassV1::Resource,
            SemanticEffectClassV1::External,
        ] {
            for opcode in [
                SemanticIntrinsicOpcodeV1::ExactTermEq,
                SemanticIntrinsicOpcodeV1::Utf8AtEnd,
                SemanticIntrinsicOpcodeV1::Utf8ScalarAt,
                SemanticIntrinsicOpcodeV1::Utf8Slice,
                SemanticIntrinsicOpcodeV1::CheckedNatAdd,
                SemanticIntrinsicOpcodeV1::Utf8ConcatMany,
            ] {
                for checked in [false, true] {
                    let mut original = transport_receipt();
                    original.effect_class = effect;
                    original.action = TheoryActionId(u32::MAX);
                    original.rule = TheoryRuleProgramId(u32::MAX);
                    original.effect = TheoryEffectId(u32::MAX);
                    if checked {
                        original.resource = SemanticResourceReceipt::Checked {
                            grade_sort: TheorySortId(u32::MAX),
                            grade: vec![0, 255],
                            cost_image_fingerprint: [255; 32],
                        };
                    }
                    if let SemanticPremiseReceipt::Intrinsic { receipt, .. } =
                        &mut original.premises[4]
                    {
                        receipt.opcode = opcode;
                    } else {
                        panic!("intrinsic fixture");
                    }
                    original.premises.push(original.premises[0].clone());
                    let (encoded, ew, eb, _) = encode(original.clone(), 1_000_000, 1_000_000, 0);
                    let encoded = encoded.expect("complete receipt");
                    assert_eq!(exact_list(&encoded).expect("root tuple").len(), 13);
                    assert!(ew < 10_000 && eb < 100_000, "u64::MAX work is data, not a charge");
                    let (decoded, _, _, _) = decode(&encoded, 1_000_000, 1_000_000, 0);
                    let decoded = decoded.expect("all fields");
                    assert_eq!(decoded, original);
                    assert_eq!(encode(decoded, 1_000_000, 1_000_000, 0).0, Ok(encoded));
                }
            }
        }
    }

    #[test]
    fn semantic_wire_preserves_selected_proof_and_complete_graded_roster_v2() {
        let mut original = transport_receipt();
        let step = original.normalization_hops[0].exhaustive_proofs[0].clone();
        original.resource = SemanticResourceReceipt::CheckedTraceV2 {
            grade_sort: TheorySortId(7),
            grade: vec![3, 4],
            cost_image_fingerprint: [7; 32],
            entry_grade: vec![1],
            hops: vec![SemanticGradedNormalizationHopReceiptV2 {
                before: step.before.clone(),
                after: step.after.clone(),
                exhaustive_proofs: vec![
                    SemanticGradedNormalizationProofReceiptV2 {
                        proof: step.clone(),
                        grade: vec![1],
                    },
                    SemanticGradedNormalizationProofReceiptV2 { proof: step, grade: vec![2] },
                ],
                selected_proof: 1,
                charged_work: 9,
            }],
        };
        let (encoded, _, _, _) = encode(original.clone(), 1_000_000, 1_000_000, 0);
        let encoded = encoded.expect("checked V2 encode");
        let (decoded, _, _, _) = decode(&encoded, 1_000_000, 1_000_000, 0);
        assert_eq!(decoded, Ok(original));
    }

    #[test]
    fn semantic_wire_receipt_enforces_exact_budgets_and_every_cancellation_boundary() {
        let original = transport_receipt();
        let (wire, ew, eb, ec) = encode(original.clone(), 1_000_000, 1_000_000, 0);
        let wire = wire.expect("baseline encode");
        assert_eq!(encode(original.clone(), ew, eb, 0).0, Ok(wire.clone()));
        for (wl, bl, reason) in [
            (ew - 1, eb, DynamicReflectionError::WorkLimit),
            (ew, eb - 1, DynamicReflectionError::PayloadByteLimit),
        ] {
            let (result, used, bytes, _) = encode(original.clone(), wl, bl, 0);
            assert_eq!(result, Err(SemanticWireError::Resource(reason)));
            assert!(used >= 7 && used <= wl && bytes <= bl);
        }
        for stop in 1..=ec {
            let (result, used, bytes, _) = encode(original.clone(), ew, eb, stop);
            assert_eq!(result, Err(SemanticWireError::Resource(DynamicReflectionError::Cancelled)));
            assert!(used >= 7 && used <= ew && bytes <= eb);
        }
        let (decoded, dw, db, dc) = decode(&wire, 1_000_000, 1_000_000, 0);
        assert_eq!(decoded, Ok(original.clone()));
        assert_eq!(decode(&wire, dw, db, 0).0, Ok(original));
        for (wl, bl, reason) in [
            (dw - 1, db, DynamicReflectionError::WorkLimit),
            (dw, db - 1, DynamicReflectionError::PayloadByteLimit),
        ] {
            let (result, used, bytes, _) = decode(&wire, wl, bl, 0);
            assert_eq!(result, Err(SemanticWireError::Resource(reason)));
            assert!(used >= 7 && used <= wl && bytes <= bl);
        }
        for stop in 1..=dc {
            let (result, used, bytes, _) = decode(&wire, dw, db, stop);
            assert_eq!(result, Err(SemanticWireError::Resource(DynamicReflectionError::Cancelled)));
            assert!(used >= 7 && used <= dw && bytes <= db);
        }
    }

    #[test]
    fn semantic_wire_receipt_rejects_wrong_shape_tags_metadata_and_commitments() {
        let wire = encode(transport_receipt(), 1_000_000, 1_000_000, 0)
            .0
            .expect("fixture");
        let mut malformed = Vec::new();
        let mut value = wire.clone();
        list_mut(&mut value).ps.pop();
        malformed.push(value);
        let mut value = wire.clone();
        list_mut(&mut value).ps.push(Par::default());
        malformed.push(value);
        let mut value = wire.clone();
        list_mut(&mut value).locally_free.push(1);
        malformed.push(value);
        let mut value = wire.clone();
        list_mut(&mut value).connective_used = true;
        malformed.push(value);
        let mut value = wire.clone();
        list_mut(&mut value).remainder = Some(Default::default());
        malformed.push(value);
        for index in [0, 1, 2] {
            let mut value = wire.clone();
            list_mut(&mut value).ps[index] = new_gbytearray_par(vec![0; 31], Vec::new(), false);
            malformed.push(value);
        }
        let mut value = wire.clone();
        list_mut(&mut value).ps[8] = new_gint_par(5, Vec::new(), false);
        malformed.push(value);
        let mut value = wire.clone();
        list_mut(&mut list_mut(&mut value).ps[9])
            .ps
            .push(Par::default());
        malformed.push(value);
        let mut value = wire.clone();
        let premises = list_mut(&mut list_mut(&mut value).ps[10]);
        list_mut(&mut premises.ps[0]).ps[0] = new_gint_par(6, Vec::new(), false);
        malformed.push(value);
        let mut value = wire.clone();
        let premises = list_mut(&mut list_mut(&mut value).ps[10]);
        list_mut(&mut premises.ps[4]).ps[3] = new_gint_par(6, Vec::new(), false);
        malformed.push(value);
        let mut value = wire.clone();
        list_mut(&mut value).ps[10]
            .conditionals
            .push(Default::default());
        malformed.push(value);
        let mut value = wire;
        value.sends.push(Default::default());
        malformed.push(value);
        for value in malformed {
            assert!(decode(&value, 1_000_000, 1_000_000, 0).0.is_err());
        }
    }

    #[test]
    fn semantic_wire_receipt_large_rosters_are_stack_safe() {
        std::thread::Builder::new()
            .stack_size(128 * 1024)
            .spawn(|| {
                let mut receipt = transport_receipt();
                receipt.premises = vec![
                    SemanticPremiseReceipt::Freshness {
                        rule: TheoryRuleProgramId(7),
                        premise: 9,
                    };
                    10_000
                ];
                let encoded = encode(receipt.clone(), 10_000_000, 10_000_000, 0)
                    .0
                    .expect("encode roster");
                assert_eq!(decode(&encoded, 10_000_000, 10_000_000, 0).0, Ok(receipt));
            })
            .expect("small stack thread")
            .join()
            .expect("stack-safe receipt transport");
    }
}
