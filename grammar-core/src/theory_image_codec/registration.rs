use super::*;
use crate::rewrite_family::{BindingOrigin, RewriteFamilyLocation, RewriteSide};
use crate::{TheoryRewriteBindingV1, TheoryRewriteRegistrationImageV1};

pub(super) fn encode<S: ImageSink>(
    sink: &mut S,
    row: &TheoryRewriteRegistrationImageV1,
) -> Result<(), TheoryImageError> {
    write_u32(sink, row.constructor.0)?;
    write_u32(sink, row.source)?;
    write_u32(sink, row.program.0)?;
    write_u32(sink, row.graph.0)?;
    write_u32(sink, row.original_premise_count)?;
    write_count(sink, row.context.len())?;
    for entry in &row.context {
        write_u32(sink, entry.context_index)?;
        write_string(sink, &entry.name)?;
        sink.write(&entry.original_type)?;
        write_optional_u32(sink, entry.value_sort.map(|sort| sort.0))?;
        write_optional_u32(sink, entry.call_index)?;
        match &entry.binding {
            TheoryRewriteBindingV1::Ordinary { variable, normalized_context_index } => {
                write_u8(sink, 0)?;
                write_u32(sink, variable.0)?;
                write_u32(sink, *normalized_context_index)?;
            },
            TheoryRewriteBindingV1::Family {
                source,
                target,
                premise_index,
                premise,
                domains,
                result,
                plan,
            } => {
                write_u8(sink, 1)?;
                write_u32(sink, source.0)?;
                write_u32(sink, target.0)?;
                write_u32(sink, *premise_index)?;
                write_u32(sink, premise.0)?;
                write_ids(sink, domains, |sort| sort.0)?;
                write_u32(sink, result.0)?;
                write_count(sink, plan.context_index)?;
                write_string(sink, &plan.source)?;
                write_string(sink, &plan.target)?;
                write_optional_u32(sink, plan.graph.map(|sort| sort.0))?;
                location(sink, &plan.source_location)?;
                location(sink, &plan.target_location)?;
                origins(sink, &plan.scope)?;
                origins(sink, &plan.arguments)?;
            },
        }
    }
    Ok(())
}

fn location<S: ImageSink>(
    sink: &mut S,
    location: &RewriteFamilyLocation,
) -> Result<(), TheoryImageError> {
    match location {
        RewriteFamilyLocation::Pattern { side, occurrence, path } => {
            write_u8(sink, 0)?;
            write_u8(
                sink,
                match side {
                    RewriteSide::Left => 0,
                    RewriteSide::Right => 1,
                },
            )?;
            write_count(sink, *occurrence)?;
            write_count(sink, path.len())?;
            for index in path {
                write_count(sink, *index)?;
            }
        },
        RewriteFamilyLocation::Context(index) => {
            write_u8(sink, 1)?;
            write_count(sink, *index)?;
        },
        RewriteFamilyLocation::External(index) => {
            write_u8(sink, 2)?;
            write_count(sink, *index)?;
        },
    }
    Ok(())
}

fn origins<S: ImageSink>(sink: &mut S, origins: &[BindingOrigin]) -> Result<(), TheoryImageError> {
    write_count(sink, origins.len())?;
    for origin in origins {
        match origin {
            BindingOrigin::Context { context_index } => {
                write_u8(sink, 0)?;
                write_count(sink, *context_index)?;
            },
            BindingOrigin::Binder {
                left_occurrence,
                right_occurrence,
                binder_index,
            } => {
                write_u8(sink, 1)?;
                write_count(sink, *left_occurrence)?;
                write_count(sink, *right_occurrence)?;
                write_count(sink, *binder_index)?;
            },
        }
    }
    Ok(())
}

struct SourceComparisonSink<'a, 'b>(&'a mut ImageReader<'b>);

impl ImageSink for SourceComparisonSink<'_, '_> {
    fn write(&mut self, expected: &[u8]) -> Result<(), TheoryImageError> {
        if self.0.read_exact(expected.len())? != expected {
            return Err(TheoryImageError::SourceMismatch {
                kind: "rewrite registration bytes",
                index: 0,
            });
        }
        Ok(())
    }
}

pub(super) fn decode(
    reader: &mut ImageReader<'_>,
    language: &LanguageCoreV1,
) -> Result<Vec<TheoryRewriteRegistrationImageV1>, TheoryImageError> {
    let count = reader.read_exact_count(
        language.theory.rewrite_registrations.len(),
        "rewrite registration count",
    )?;
    reader.require_width(count, 24)?;
    let rows = crate::compile_rewrite_registration_images(&language.theory)?;
    for row in &rows {
        encode(&mut SourceComparisonSink(reader), row)?;
    }
    Ok(rows)
}

#[cfg(test)]
mod tests;
