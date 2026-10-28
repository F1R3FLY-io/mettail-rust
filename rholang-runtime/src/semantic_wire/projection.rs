use super::receipt::{slots, Decoder, Encoder};
use super::SemanticWireError;
use crate::semantic_service::ProjectionServiceOutput;
use mettail_dovetail_runtime::SemanticProjectionReceipt;
use mettail_rholang_codegen::ReflectedCodecBudget;
use models::rhoapi::Par;

type Result<T> = std::result::Result<T, SemanticWireError>;

pub(crate) fn encode_projection_result_v3<C: FnMut() -> bool>(
    result: ProjectionServiceOutput,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<Par> {
    let mut encoder = Encoder { budget };
    let encoded = match result {
        ProjectionServiceOutput::Unmapped => encoder.tuple::<1>(|e, fields| {
            fields.push(e.uint(0u8)?)?;
            Ok(())
        })?,
        ProjectionServiceOutput::Ambiguous => encoder.tuple::<1>(|e, fields| {
            fields.push(e.uint(1u8)?)?;
            Ok(())
        })?,
        ProjectionServiceOutput::Selected { results, selected_index } => {
            encoder.budget.charge(1, 0)?;
            if results.is_empty() || selected_index.is_some_and(|index| index != 0) {
                return Err(SemanticWireError::Shape("invalid projection selection"));
            }
            encoder.tuple::<3>(|e, fields| {
                let tag = e.uint(2u8)?;
                let rows = e.roster(results, |e, result| {
                    e.budget.charge(1, 0)?;
                    if !result.term.locally_free.is_empty() || result.term.connective_used {
                        return Err(SemanticWireError::Shape(
                            "projection result term is not closed",
                        ));
                    }
                    e.tuple::<2>(|e, fields| {
                        fields.push(result.term)?;
                        fields.push(e.projection_receipt(result.receipt)?)?;
                        Ok(())
                    })
                })?;
                let selected = match selected_index {
                    None => e.tuple::<1>(|e, fields| {
                        fields.push(e.uint(0u8)?)?;
                        Ok(())
                    })?,
                    Some(0) => e.tuple::<2>(|e, fields| {
                        fields.push(e.uint(1u8)?)?;
                        fields.push(e.uint(0u8)?)?;
                        Ok(())
                    })?,
                    Some(_) => unreachable!("selection checked before encoding"),
                };
                fields.push(tag)?;
                fields.push(rows)?;
                fields.push(selected)?;
                Ok(())
            })?
        },
    };
    encoder.budget.charge(0, 0)?;
    Ok(encoded)
}

#[derive(Debug)]
pub struct DecodedProjectionRow<'a> {
    pub term: &'a Par,
    pub receipt: SemanticProjectionReceipt,
}

#[derive(Debug)]
pub enum DecodedProjectionResult<'a> {
    Unmapped,
    Ambiguous,
    Selected {
        results: Vec<DecodedProjectionRow<'a>>,
        selected_index: Option<usize>,
    },
}

pub fn decode_projection_result_v3<'a, C: FnMut() -> bool>(
    value: &'a Par,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<DecodedProjectionResult<'a>> {
    let mut decoder = Decoder { budget };
    let fields = decoder.list(value)?;
    let result = match fields {
        [tag] => match decoder.uint(tag)? {
            0 => DecodedProjectionResult::Unmapped,
            1 => DecodedProjectionResult::Ambiguous,
            _ => return Err(SemanticWireError::Shape("unknown projection decision")),
        },
        [tag, rows, selected] => {
            if decoder.uint(tag)? != 2 {
                return Err(SemanticWireError::Shape("unknown projection selection"));
            }
            let selected_index = match decoder.list(selected)? {
                [tag] if decoder.uint(tag)? == 0 => None,
                [tag, index] if decoder.uint(tag)? == 1 && decoder.uint(index)? == 0 => Some(0),
                _ => return Err(SemanticWireError::Shape("invalid projection selected index")),
            };
            let rows = decoder.list(rows)?;
            if rows.is_empty() {
                return Err(SemanticWireError::Shape("empty projection selection"));
            }
            let mut results = slots(rows.len(), 0, decoder.budget)?;
            for row in rows {
                let [term, receipt] = decoder.tuple(row)?;
                decoder.budget.charge(1, 0)?;
                if !term.locally_free.is_empty() || term.connective_used {
                    return Err(SemanticWireError::Shape("projection result term is not closed"));
                }
                results.push(DecodedProjectionRow {
                    term,
                    receipt: decoder.projection_receipt(receipt)?,
                });
            }
            DecodedProjectionResult::Selected { results, selected_index }
        },
        _ => return Err(SemanticWireError::Shape("projection result arity")),
    };
    decoder.budget.charge(0, 0)?;
    Ok(result)
}

#[cfg(test)]
mod tests;
