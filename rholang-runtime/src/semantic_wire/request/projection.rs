use super::*;
use crate::semantic_service::ProjectionResultPolicy;
use mettail_grammar_core::ProjectionDirectionV1;

pub(crate) struct OwnedProjectionRequest {
    fields: [Par; 8],
    pub(crate) direction: ProjectionDirectionV1,
    pub(crate) result_policy: ProjectionResultPolicy,
    pub(crate) limits: SemanticServiceLimits,
}

impl OwnedProjectionRequest {
    pub(crate) fn decode<C: FnMut() -> bool>(
        mut payload: Vec<Par>,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<Self, SemanticWireError> {
        budget.charge(1, 0)?;
        if payload.len() != 1 {
            return Err(SemanticWireError::Shape("projection call requires one datum"));
        }
        let mut datum = payload.pop().expect("singleton checked");
        let mut decoder = Decoder { budget };
        let [version, _handle, projection, direction, _input, policy, limits, _reply] =
            decoder.tuple(&datum)?;
        if decoder.uint(version)? != 3 {
            return Err(SemanticWireError::Shape("projection request version"));
        }
        decoder.budget.charge(1, 0)?;
        if !projection.locally_free.is_empty() || projection.connective_used {
            return Err(SemanticWireError::Shape("projection selector has nonliteral metadata"));
        }
        let name = exact_string(projection)
            .ok_or(SemanticWireError::Shape("projection selector must be a string"))?;
        if name.is_empty() {
            return Err(SemanticWireError::Shape("empty projection selector"));
        }
        decoder.budget.charge(name.len(), 0)?;
        let direction = match decoder.uint(direction)? {
            0 => ProjectionDirectionV1::GuestToHost,
            1 => ProjectionDirectionV1::HostToGuest,
            _ => return Err(SemanticWireError::Shape("unknown projection direction")),
        };
        let result_policy = match decoder.uint(policy)? {
            0 => ProjectionResultPolicy::Relation,
            1 => ProjectionResultPolicy::UniqueValue,
            _ => return Err(SemanticWireError::Shape("unknown projection result policy")),
        };
        let limits = if decoder.list(limits)?.is_empty() {
            SemanticServiceLimits::default()
        } else {
            decode_limits_v1(limits, decoder.budget)?
        };
        decoder.budget.charge(8, 0)?;
        let Some(ExprInstance::EListBody(list)) = datum.exprs[0].expr_instance.as_mut() else {
            unreachable!("exact tuple view established the unique list expression")
        };
        let fields = std::mem::take(&mut list.ps)
            .try_into()
            .map_err(|_| SemanticWireError::Shape("projection request arity"))?;
        Ok(Self { fields, direction, result_policy, limits })
    }

    pub(crate) fn handle(&self) -> &Par {
        &self.fields[1]
    }

    pub(crate) fn projection(&self) -> &str {
        exact_string(&self.fields[2]).expect("validated projection name")
    }

    pub(crate) fn input(&self) -> &Par {
        &self.fields[4]
    }

    pub(crate) fn into_reply(self) -> Par {
        let [_, _, _, _, _, _, _, reply] = self.fields;
        reply
    }
}

#[cfg(test)]
mod tests;
