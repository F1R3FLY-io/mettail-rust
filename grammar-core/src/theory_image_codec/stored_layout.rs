use super::*;
use crate::{SourceSemanticFieldKind, StoredLayout, StoredLayoutOrigin, StoredLayoutRole};

pub(super) fn encode<S: ImageSink>(
    sink: &mut S,
    row: &StoredLayout<TheorySortId, TheoryConstructorId>,
) -> Result<(), TheoryImageError> {
    write_u32(sink, row.category.0)?;
    write_u8(sink, row.local_tag)?;
    match row.origin {
        StoredLayoutOrigin::Authored {
            constructor,
            occurrence,
            production,
            rule,
        } => {
            write_u8(sink, 0)?;
            write_u32(sink, constructor.0)?;
            write_u32(sink, occurrence)?;
            write_u32(sink, production.0)?;
            write_u32(sink, rule.0)?;
        },
        StoredLayoutOrigin::Generated { role, home, domain } => {
            write_u8(sink, 1)?;
            write_u8(
                sink,
                match role {
                    StoredLayoutRole::Var => 0,
                    StoredLayoutRole::Literal => 1,
                    StoredLayoutRole::Lam => 2,
                    StoredLayoutRole::MLam => 3,
                    StoredLayoutRole::Apply => 4,
                    StoredLayoutRole::MApply => 5,
                },
            )?;
            write_u32(sink, home.0)?;
            write_optional_u32(sink, domain.map(|category| category.0))?;
        },
    }
    write_bool(sink, row.engine.is_some())?;
    if let Some((category, rule)) = row.engine {
        write_u16(sink, category)?;
        write_u16(sink, rule)?;
    }
    write_u32(sink, row.result_sort.0)?;
    write_count(sink, row.fields.len())?;
    for field in &row.fields {
        write_u32(sink, field.slot)?;
        match field.shape.kind {
            SourceSemanticFieldKind::Term(category) => {
                write_u8(sink, 0)?;
                write_u32(sink, category.0)?;
            },
            SourceSemanticFieldKind::Collection { category, kind } => {
                write_u8(sink, 1)?;
                write_u32(sink, category.0)?;
                write_u8(sink, encode_collection_kind(kind))?;
            },
            SourceSemanticFieldKind::Text => write_u8(sink, 2)?,
            SourceSemanticFieldKind::GuestBody => write_u8(sink, 3)?,
            SourceSemanticFieldKind::Predicate => write_u8(sink, 4)?,
            SourceSemanticFieldKind::Scope { domain, body, multiple } => {
                write_u8(sink, 5)?;
                write_u32(sink, domain.0)?;
                write_u32(sink, body.0)?;
                write_bool(sink, multiple)?;
            },
        }
        write_bool(sink, field.shape.optional)?;
        write_optional_u32(sink, field.nominal_sort.map(|sort| sort.0))?;
        write_optional_u32(sink, field.argument_ordinal)?;
    }
    Ok(())
}

pub(super) fn decode(
    reader: &mut ImageReader<'_>,
    language: &LanguageCoreV1,
) -> Result<Vec<StoredLayout<TheorySortId, TheoryConstructorId>>, TheoryImageError> {
    let count =
        reader.read_exact_count(language.theory.stored_layouts.len(), "stored layout count")?;
    reader.require_width(count, 21)?;
    let rows = crate::compile_stored_layout_images(&language.theory)?;
    for row in &rows {
        encode(&mut SourceComparisonSink { reader, kind: "stored layout bytes" }, row)?;
    }
    Ok(rows)
}
