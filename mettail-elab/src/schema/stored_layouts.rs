use super::{core, ensure_theory_sort, insert_theory_sort, BTreeMap, TypeExpr, ValueDecodeError};
use mettail_prattail::wpda_owned::{
    semantic_roster::{derive_from_synthesis, SourceSemanticVariant},
    PreparationBudget,
};
use mettail_prattail::wpda_rule_analysis::{
    authored::AuthoredRuleReader,
    authored_synthesis::derive_authored_rules,
    field_layout::{argument_ordinal_in, field_layout_in, FieldSlotSource},
};

fn invalid(reason: impl Into<String>) -> ValueDecodeError {
    ValueDecodeError::new("$.oslf.stored_layouts", reason)
}

fn position(value: usize) -> Result<u32, ValueDecodeError> {
    u32::try_from(value).map_err(|_| invalid("stored layout position exceeds u32"))
}

pub(super) fn ensure_function_sort(
    domain: &str,
    codomain: &str,
    multiple: bool,
    theory: &mut core::TheoryCoreV1,
    indices: &mut BTreeMap<String, usize>,
) -> Result<String, ValueDecodeError> {
    let name = if multiple {
        format!("[*{domain} -> {codomain}]")
    } else {
        format!("[{domain} -> {codomain}]")
    };
    insert_theory_sort(
        name.clone(),
        core::TheorySortKindV1::Function {
            domain: domain.into(),
            codomain: codomain.into(),
            multiple,
        },
        theory,
        indices,
    )?;
    Ok(name)
}

/// Prepares the source stored-layout table and refuses a language whose original
/// semantic roster is unavailable. A refusal leaves `language` unchanged.
pub fn prepare_source_stored_layouts(
    language: &mut core::LanguageCoreV1,
) -> Result<(), ValueDecodeError> {
    match prepare_available_source_stored_layouts(language)? {
        true => Ok(()),
        false => Err(invalid("original semantic roster is unavailable")),
    }
}

/// Prepares the source stored-layout table when the original semantic roster is
/// available, and returns whether it was.
///
/// The roster is unavailable for the whole grammar when it cannot model one authored
/// field: a Map parameter whose key and value categories differ, or a keyed PathMap
/// parameter. `Ok(false)` leaves `language` unchanged, so such a language publishes no
/// source table. Unavailability is not a refusal: public lowering accepted these
/// languages before `c58d15e4` wired this producer into it, and
/// `grammar-core/docs/rewrite-families.md` lists `Map(A, B)` and `PathMap(A, B)` among
/// the accepted rule-context types. Source publication then refuses each term of such a
/// language, because its selected source layout is absent.
pub(super) fn prepare_available_source_stored_layouts(
    language: &mut core::LanguageCoreV1,
) -> Result<bool, ValueDecodeError> {
    if language.theory.profile != core::TheoryProfileV1::Oslf {
        return if language.theory.stored_layouts.is_empty() {
            Ok(true)
        } else {
            Err(invalid("structural language contains stored layouts"))
        };
    }
    if !language.theory.stored_layouts.is_empty() {
        return Err(invalid("source layout production cannot replace a supplied table"));
    }
    let grammar = &language.grammar;
    let source_occurrences = grammar
        .wpda_original_occurrences
        .as_ref()
        .ok_or_else(|| invalid("original occurrence roster is unavailable"))?;
    let mut budget = PreparationBudget::new(core::ParserImageAdmissionLimits::default());
    budget
        .occurrences(source_occurrences.len())
        .map_err(|error| invalid(format!("source preparation refused: {error:?}")))?;
    let occurrences = source_occurrences
        .iter()
        .map(|id| usize::try_from(id.0).map_err(|_| invalid("production position exceeds usize")))
        .collect::<Result<Vec<_>, _>>()?;
    let synthesis = derive_authored_rules(grammar, &occurrences, |event| budget.event(event))
        .map_err(|error| invalid(format!("source synthesis refused: {error:?}")))?;
    // Changed because an unavailable roster means "no source table", not a refused
    // language. The strict caller above keeps the diagnostic. Before this change an
    // unavailable roster returned that diagnostic here.
    let Some(roster) = derive_from_synthesis(grammar, &occurrences, &synthesis) else {
        return Ok(false);
    };
    let store = grammar
        .authored
        .as_ref()
        .ok_or_else(|| invalid("original authored store is unavailable"))?;
    let reader = AuthoredRuleReader::new(store)
        .map_err(|error| invalid(format!("original source reader refused: {error:?}")))?;
    let selected_reader = AuthoredRuleReader::new(&synthesis.store)
        .map_err(|error| invalid(format!("selected source reader refused: {error:?}")))?;
    let mut theory = language.theory.clone();
    let mut indices = theory
        .sorts
        .iter()
        .enumerate()
        .map(|(index, sort)| (sort.name.clone(), index))
        .collect::<BTreeMap<_, _>>();
    let mut rows = Vec::new();
    for (engine_category, (category, variants)) in
        roster.categories.iter().zip(&roster.variants).enumerate()
    {
        let engine_category =
            u16::try_from(engine_category).map_err(|_| invalid("engine category exceeds u16"))?;
        for (tag, variant) in variants.iter().copied().enumerate() {
            let local_tag = u8::try_from(tag).map_err(|_| invalid("semantic tag exceeds u8"))?;
            let selected = roster
                .source_rules
                .iter()
                .filter(|((home, _), row)| *home == engine_category && row.local_tag == local_tag)
                .collect::<Vec<_>>();
            match variant {
                SourceSemanticVariant::Authored { occurrence, .. } => {
                    let production_index = *occurrences
                        .get(occurrence)
                        .ok_or_else(|| invalid("original occurrence is unavailable"))?;
                    let production = grammar
                        .productions
                        .get(production_index)
                        .ok_or_else(|| invalid("original production is unavailable"))?;
                    let rule_id = production
                        .authored
                        .ok_or_else(|| invalid("original rule is unavailable"))?;
                    let Some(core::AuthoredNode::Rule(rule)) = store.get(rule_id.0) else {
                        return Err(invalid("original rule is invalid"));
                    };
                    let constructor = theory
                        .constructors
                        .iter()
                        .find(|row| row.name == production.label)
                        .ok_or_else(|| invalid("original constructor declaration is unavailable"))?
                        .clone();
                    if selected.is_empty() {
                        return Err(invalid("authored variant has no original engine row"));
                    }
                    for (engine, selected) in selected {
                        let mut fields = Vec::new();
                        if !selected.fields.is_empty() {
                            if let Some(params) = rule.term_context {
                                let layout = field_layout_in(&reader, params, rule.syntax_pattern);
                                if layout.slots.len() != selected.fields.len() {
                                    return Err(invalid(
                                        "selected field width differs from the original layout",
                                    ));
                                }
                                for (slot, (source, shape)) in
                                    layout.slots.iter().zip(&selected.fields).enumerate()
                                {
                                    let ordinal = argument_ordinal_in(&reader, params, source);
                                    let nominal_sort = ordinal.map(|ordinal| constructor.domain.get(ordinal).cloned().ok_or_else(|| invalid("selected field has no declared semantic argument"))).transpose()?;
                                    fields.push(core::StoredLayoutField {
                                        slot: position(slot)?,
                                        shape: *shape,
                                        nominal_sort,
                                        argument_ordinal: ordinal.map(position).transpose()?,
                                    });
                                }
                            } else {
                                let payload = synthesis
                                    .per_category
                                    .get(engine.0 as usize)
                                    .and_then(|rows| rows.get(engine.1 as usize))
                                    .ok_or_else(|| {
                                        invalid("selected legacy source row is unavailable")
                                    })?;
                                let Some(core::AuthoredNode::Rule(normalized)) =
                                    synthesis.store.get(payload.rule.0)
                                else {
                                    return Err(invalid("selected legacy rule is invalid"));
                                };
                                let types = if let Some(params) = normalized.term_context {
                                    let layout = field_layout_in(
                                        &selected_reader,
                                        params,
                                        normalized.syntax_pattern,
                                    );
                                    if layout.slots.len() != selected.fields.len() {
                                        return Err(invalid("normalized legacy field width differs from the selected layout"));
                                    }
                                    layout.slots.iter().map(|slot| {
                                        let FieldSlotSource::Param(param) = slot.source else { return Err(invalid("normalized legacy field has no source parameter")); };
                                        let ty = match synthesis.store.get(param.0) {
                                            Some(core::AuthoredNode::Param(core::AuthoredParam::Simple { ty, .. } | core::AuthoredParam::Abstraction { ty, .. })) => *ty,
                                            _ => return Err(invalid("normalized legacy parameter differs from the original recipe")),
                                        };
                                        legacy_type(&synthesis.store, ty, store, rule)
                                    }).collect::<Result<Vec<_>, _>>()?
                                } else {
                                    normalized
                                        .items
                                        .iter()
                                        .filter_map(|item| match item {
                                            core::AuthoredLegacyItem::Terminal(_) => None,
                                            core::AuthoredLegacyItem::NonTerminal {
                                                ident,
                                                kind: core::AuthoredNonTerminalKind::Category,
                                            } => Some(
                                                source_name(&synthesis.store, *ident)
                                                    .map(TypeExpr::Base),
                                            ),
                                            core::AuthoredLegacyItem::Collection {
                                                kind,
                                                element,
                                                ..
                                            } => Some(
                                                source_name(&synthesis.store, *element).and_then(
                                                    |name| {
                                                        legacy_collection(*kind, name, store, rule)
                                                    },
                                                ),
                                            ),
                                            _ => Some(Err(invalid(
                                                "unchanged legacy source field is unsupported",
                                            ))),
                                        })
                                        .collect::<Result<Vec<_>, _>>()?
                                };
                                if types.len() != selected.fields.len() {
                                    return Err(invalid("legacy source field width differs from the selected layout"));
                                }
                                for (slot, (ty, shape)) in
                                    types.iter().zip(&selected.fields).enumerate()
                                {
                                    let nominal_sort =
                                        ensure_theory_sort(ty, &mut theory, &mut indices)?;
                                    fields.push(core::StoredLayoutField {
                                        slot: position(slot)?,
                                        shape: *shape,
                                        nominal_sort: Some(nominal_sort),
                                        argument_ordinal: None,
                                    });
                                }
                            }
                        }
                        rows.push(core::StoredLayout {
                            category: category.category,
                            local_tag,
                            origin: core::StoredLayoutOrigin::Authored {
                                constructor: constructor.name.clone(),
                                occurrence: position(occurrence)?,
                                production: production.id,
                                rule: rule_id,
                            },
                            engine: Some(*engine),
                            result_sort: constructor.codomain.clone(),
                            fields,
                        });
                    }
                },
                variant => {
                    let mut row = generated_row(
                        grammar,
                        category.category,
                        local_tag,
                        variant,
                        &mut theory,
                        &mut indices,
                    )?;
                    if selected.is_empty() {
                        rows.push(row);
                    } else {
                        for (engine, selected) in selected {
                            if !row
                                .fields
                                .iter()
                                .map(|field| field.shape)
                                .eq(selected.fields.iter().copied())
                            {
                                return Err(invalid(
                                    "generated source fields differ from their original recipe",
                                ));
                            }
                            row.engine = Some(*engine);
                            rows.push(row.clone());
                        }
                    }
                },
            }
        }
    }
    theory.stored_layouts = rows;
    let original = std::mem::replace(&mut language.theory, theory);
    if let Err(errors) = language.validate() {
        language.theory = original;
        return Err(invalid(format!("stored source declarations are invalid: {errors:?}")));
    }
    Ok(true)
}

fn source_name(
    store: &core::AuthoredRuleStore,
    id: core::AuthoredNameId,
) -> Result<String, ValueDecodeError> {
    match store.get(id.0) {
        Some(core::AuthoredNode::Name(name)) => Ok(name.spelling.clone()),
        _ => Err(invalid("legacy source name is invalid")),
    }
}

fn legacy_collection(
    kind: core::CollectionKind,
    name: String,
    original_store: &core::AuthoredRuleStore,
    original: &core::AuthoredRule,
) -> Result<TypeExpr, ValueDecodeError> {
    if !original.items.iter().any(|item| matches!(item, core::AuthoredLegacyItem::Collection { kind: actual, element, .. } if *actual == kind && matches!(original_store.get(element.0), Some(core::AuthoredNode::Name(element)) if element.spelling == name))) {
        return Err(invalid("legacy collection differs from its original BNF source item"));
    }
    let value = matches!(kind, core::CollectionKind::Map | core::CollectionKind::PathMap)
        .then(|| Box::new(TypeExpr::Base(name.clone())));
    Ok(TypeExpr::Collection(kind, Box::new(TypeExpr::Base(name)), value))
}

fn legacy_type(
    store: &core::AuthoredRuleStore,
    ty: core::AuthoredTypeId,
    original_store: &core::AuthoredRuleStore,
    original: &core::AuthoredRule,
) -> Result<TypeExpr, ValueDecodeError> {
    let base = |ty: core::AuthoredTypeId| match store.get(ty.0) {
        Some(core::AuthoredNode::Type(core::AuthoredType::Base(name))) => source_name(store, *name),
        _ => Err(invalid("normalized legacy type does not retain an original base name")),
    };
    match store.get(ty.0) {
        Some(core::AuthoredNode::Type(core::AuthoredType::Base(name))) => {
            source_name(store, *name).map(TypeExpr::Base)
        },
        Some(core::AuthoredNode::Type(core::AuthoredType::Collection { kind, element })) => {
            base(*element).and_then(|name| legacy_collection(*kind, name, original_store, original))
        },
        Some(core::AuthoredNode::Type(core::AuthoredType::Arrow { domain, codomain })) => {
            Ok(TypeExpr::Arrow(
                Box::new(TypeExpr::Base(base(*domain)?)),
                Box::new(TypeExpr::Base(base(*codomain)?)),
            ))
        },
        _ => Err(invalid("normalized legacy type differs from the original recipe")),
    }
}

fn generated_row(
    grammar: &core::GrammarCoreV1,
    home: core::CategoryId,
    local_tag: u8,
    variant: SourceSemanticVariant,
    theory: &mut core::TheoryCoreV1,
    indices: &mut BTreeMap<String, usize>,
) -> Result<core::StoredLayout<String, String>, ValueDecodeError> {
    use core::{SourceSemanticFieldKind as K, StoredLayoutRole as R};

    use SourceSemanticVariant as V;
    let home_name = grammar
        .categories
        .get(home.0 as usize)
        .filter(|category| category.id == home)
        .ok_or_else(|| invalid("unknown generated home category"))?
        .name
        .clone();
    let (role, domain) = match variant {
        V::Var => (R::Var, None),
        V::Literal => (R::Literal, None),
        V::Lam(domain) => (R::Lam, Some(domain)),
        V::MLam(domain) => (R::MLam, Some(domain)),
        V::Apply(domain) => (R::Apply, Some(domain)),
        V::MApply(domain) => (R::MApply, Some(domain)),
        V::Authored { .. } => return Err(invalid("authored row reached generated producer")),
    };
    let mut fields = Vec::new();
    let mut result_sort = home_name.clone();
    let mut push = |kind, nominal_sort| -> Result<(), ValueDecodeError> {
        fields.push(core::StoredLayoutField {
            slot: position(fields.len())?,
            shape: core::SourceSemanticField { kind, optional: false },
            nominal_sort: Some(nominal_sort),
            argument_ordinal: None,
        });
        Ok(())
    };
    match role {
        R::Var => {},
        R::Literal => {
            if let core::Carrier::Collection(carrier) = &grammar.categories[home.0 as usize].carrier
            {
                let element = &carrier.key;
                let category = grammar
                    .categories
                    .iter()
                    .find(|category| category.name == *element)
                    .ok_or_else(|| invalid("unknown native collection element"))?
                    .id;
                let ty = TypeExpr::Collection(
                    carrier.kind,
                    Box::new(TypeExpr::Base(carrier.key.clone())),
                    carrier
                        .value
                        .as_ref()
                        .map(|value| Box::new(TypeExpr::Base(value.clone()))),
                );
                let nominal = ensure_theory_sort(&ty, theory, indices)?;
                push(K::Collection { category, kind: carrier.kind }, nominal)?;
            }
        },
        R::Lam | R::MLam | R::Apply | R::MApply => {
            let domain = domain.ok_or_else(|| invalid("missing generated domain"))?;
            let domain_name = grammar
                .categories
                .get(domain.0 as usize)
                .filter(|category| category.id == domain)
                .ok_or_else(|| invalid("unknown generated domain"))?
                .name
                .clone();
            let multiple = matches!(role, R::MLam | R::MApply);
            let function =
                ensure_function_sort(&domain_name, &home_name, multiple, theory, indices)?;
            if matches!(role, R::Lam | R::MLam) {
                result_sort = function.clone();
                push(K::Scope { domain, body: home, multiple }, function)?;
            } else {
                push(K::Term(home), function)?;
                if multiple {
                    let list = ensure_theory_sort(
                        &TypeExpr::Multi(Box::new(TypeExpr::Base(domain_name))),
                        theory,
                        indices,
                    )?;
                    push(
                        K::Collection {
                            category: domain,
                            kind: core::CollectionKind::List,
                        },
                        list,
                    )?;
                } else {
                    push(K::Term(domain), domain_name)?;
                }
            }
        },
    }
    Ok(core::StoredLayout {
        category: home,
        local_tag,
        origin: core::StoredLayoutOrigin::Generated { role, home, domain },
        engine: None,
        result_sort,
        fields,
    })
}
