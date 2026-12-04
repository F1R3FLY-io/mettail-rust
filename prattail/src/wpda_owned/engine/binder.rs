use super::*;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wpda_rule_analysis::binder::CollectionSepInfo;
    use proptest::prelude::*;

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(64))]

        #[test]
        fn generated_owned_scope_slot_metadata(
            rows in prop::collection::vec((any::<bool>(), 0u8..8, prop::collection::vec(any::<bool>(), 0..6)), 1..8),
            nested in any::<bool>(),
        ) {
            let positions: Vec<_> = rows.iter().map(|(collection, slot, children)| {
                BinderPosition::BinderListLoop {
                    separator: ",".into(),
                    close: ")".into(),
                    inner_positions: children.iter().map(|splice| {
                        if *splice {
                            BinderPosition::ParamParse {
                                cat: "Expr".into(),
                                collection: Some(CollectionSepInfo {
                                    separator: "|".into(), close: "]".into(), elem_cat: "Expr".into(),
                                    key_val_separator: None, slot_idx: *slot,
                                }),
                            }
                        } else {
                            BinderPosition::BinderIdent
                        }
                    }).collect(),
                    collection_param_cat: collection.then(|| "Expr".into()),
                    allow_empty: true,
                    allow_multi: true,
                    slot_idx: *slot,
                }
            }).collect();
            let positions = if nested {
                vec![BinderPosition::OptionalGroup {
                    positions, group_idx: 0, first_token_set: vec!["(".into()],
                }]
            } else {
                positions
            };
            let sites = try_traversal_sites(&positions).unwrap();
            for slot in 0..9 {
                prop_assert_eq!(class3_collection(&sites, slot),
                    rows.iter().any(|(collection, expected, _)| *collection && *expected == slot));
            }
            for (frame, (collection, slot, children)) in rows.iter().enumerate() {
                for sub_pos in 0..children.len() as u32 + 3 {
                    let expected = sub_pos.checked_sub(2)
                        .and_then(|index| children.get(index as usize))
                        .filter(|splice| **splice && *collection).map(|_| *slot);
                    prop_assert_eq!(post_splice(&sites, frame as u32, sub_pos), expected);
                }
            }
            prop_assert_eq!(post_splice(&sites, rows.len() as u32, 2), None);
        }
    }
}

use crate::wpda_rule_analysis::binder::traversal::{
    try_traversal_sites, TraversalMarkerCoordinate as Coordinate, TraversalResume, TraversalSites,
};

pub(super) fn prepare_sites<'grammar, P>(
    descriptors: &'grammar OwnedWpdaDescriptors<P>,
    category: u16,
    rule: u16,
    shape: Option<&'grammar BinderShape>,
    admit: &mut impl FnMut(usize) -> Result<(), OwnedEngineError>,
) -> Result<Option<TraversalSites<'grammar>>, OwnedEngineError> {
    let unsupported = |feature| OwnedEngineError::Unsupported { category, rule, feature };
    let markers = &descriptors.traversal_markers;
    let optional_count = markers
        .optional_metadata
        .iter()
        .filter(|row| row.1 == category && row.2 == rule)
        .count();
    let binder_count = markers
        .binder_metadata
        .iter()
        .filter(|row| row.1 == category && row.2 == rule)
        .count();
    let Some(shape) = shape else {
        return if optional_count == 0 && binder_count == 0 {
            Ok(None)
        } else {
            Err(unsupported("marker without original binder shape"))
        };
    };
    if descriptors.synthesis.categories.get(usize::from(category)) != Some(&shape.result_cat)
        || shape
            .body_cat
            .as_ref()
            .is_some_and(|cat| !descriptors.synthesis.categories.contains(cat))
    {
        return Err(unsupported("binder source category mismatch"));
    }
    admit(shape.positions.len())?;
    let mut pending: Vec<_> = shape
        .positions
        .iter()
        .map(|position| (position, true))
        .collect();
    let mut count = 0usize;
    let mut lists = 0usize;
    let mut optionals = 0usize;
    while let Some((position, top_level)) = pending.pop() {
        count = count
            .checked_add(1)
            .ok_or_else(|| unsupported("binder position capacity"))?;
        match position {
            BinderPosition::Literal(_)
            | BinderPosition::IdentTextCapture { .. }
            | BinderPosition::TokenKindCapture { .. }
            | BinderPosition::GuestBodyCapture { .. }
            | BinderPosition::GuardSlot => {},
            BinderPosition::BinderIdent if !top_level => {},
            BinderPosition::ParamParse { cat, collection } => {
                if !descriptors.synthesis.categories.contains(cat) {
                    return Err(OwnedEngineError::Source(format!(
                        "unknown operand category {cat}"
                    )));
                }
                if let Some(info) = collection {
                    if !descriptors
                        .collections
                        .iter()
                        .any(|row| row.key == (category, rule, info.slot_idx))
                    {
                        return Err(unsupported("missing original collection slot descriptor"));
                    }
                }
            },
            BinderPosition::BinderListLoop {
                inner_positions, collection_param_cat, ..
            } => {
                if collection_param_cat
                    .as_ref()
                    .is_some_and(|cat| !descriptors.synthesis.categories.contains(cat))
                {
                    return Err(unsupported("unknown binder collection category"));
                }
                lists = lists
                    .checked_add(1)
                    .ok_or_else(|| unsupported("binder frame capacity"))?;
                admit(inner_positions.len())?;
                pending.extend(inner_positions.iter().map(|position| (position, false)));
            },
            BinderPosition::OptionalGroup { positions, .. } => {
                optionals = optionals
                    .checked_add(1)
                    .ok_or_else(|| unsupported("optional frame capacity"))?;
                admit(positions.len())?;
                pending.extend(positions.iter().map(|position| (position, false)));
            },
            _ => return Err(unsupported("guard/guest or unclassified binder position")),
        }
    }
    let slots = lists
        .checked_mul(2)
        .and_then(|n| n.checked_add(optionals))
        .and_then(|n| n.checked_add(count))
        .ok_or_else(|| unsupported("binder site capacity"))?;
    admit(slots)?;
    let sites = try_traversal_sites(&shape.positions)
        .map_err(|error| OwnedEngineError::Source(format!("{error:?}")))?;
    let expected_optionals = sites
        .optionals
        .iter()
        .try_fold(0usize, |count, site| count.checked_add(site.positions.len().checked_add(2)?));
    let expected_binders = sites.binder_lists.iter().try_fold(0usize, |count, site| {
        count.checked_add(site.inner_positions.len().checked_add(2)?)
    });
    if expected_optionals != Some(optional_count) || expected_binders != Some(binder_count) {
        return Err(unsupported("original traversal marker count mismatch"));
    }
    for site in &sites.optionals {
        for sub_pos in 0..=site.positions.len() + 1 {
            let coordinate = Coordinate::Optional {
                group_idx: site.group_idx,
                sub_pos: u32::try_from(sub_pos)
                    .map_err(|_| unsupported("optional marker width"))?,
            };
            if !descriptors
                .traversal_markers
                .ids
                .contains_key(&(category, rule, coordinate))
            {
                return Err(unsupported("missing original optional marker"));
            }
        }
    }
    for site in &sites.binder_lists {
        for sub_pos in 0..=site.inner_positions.len() + 1 {
            let coordinate = Coordinate::BinderList {
                frame_idx: site.frame_idx,
                sub_pos: u32::try_from(sub_pos).map_err(|_| unsupported("binder marker width"))?,
            };
            if !descriptors
                .traversal_markers
                .ids
                .contains_key(&(category, rule, coordinate))
            {
                return Err(unsupported("missing original binder marker"));
            }
        }
    }
    Ok(Some(sites))
}

pub(super) fn class3_collection(sites: &TraversalSites<'_>, slot: u8) -> bool {
    sites
        .binder_lists
        .iter()
        .any(|site| site.collection_param_cat.is_some() && site.slot_idx == slot)
}

pub(super) fn validate_markers<P>(
    descriptors: &OwnedWpdaDescriptors<P>,
) -> Result<(), OwnedEngineError> {
    let markers = &descriptors.traversal_markers;
    let failure = || OwnedEngineError::Source("original traversal marker mismatch".into());
    let categories = descriptors.synthesis.categories.len();
    if descriptors.synthesis.per_category.len() != categories
        || descriptors.binder_shapes.len() != categories
        || descriptors.binder_scoped_categories.len() != categories
        || descriptors
            .binder_shapes
            .iter()
            .zip(&descriptors.synthesis.per_category)
            .any(|(shapes, rules)| shapes.len() != rules.len())
    {
        return Err(OwnedEngineError::Source("original binder cache width mismatch".into()));
    }
    if markers
        .optional_metadata
        .len()
        .checked_add(markers.binder_metadata.len())
        != Some(markers.ids.len())
    {
        return Err(failure());
    }
    for (&(category, rule, coordinate), &marker) in &markers.ids {
        if descriptors
            .binder_shapes
            .get(usize::from(category))
            .and_then(|rows| rows.get(usize::from(rule)))
            .is_none()
            || usize::try_from(marker)
                .ok()
                .is_none_or(|marker| marker >= markers.ids.len())
        {
            return Err(failure());
        }
        let (rows, other, expected) = match coordinate {
            Coordinate::Optional { group_idx, sub_pos } => (
                &markers.optional_metadata,
                &markers.binder_metadata,
                (marker, category, rule, group_idx, sub_pos),
            ),
            Coordinate::BinderList { frame_idx, sub_pos } => (
                &markers.binder_metadata,
                &markers.optional_metadata,
                (marker, category, rule, frame_idx, sub_pos),
            ),
        };
        if rows.iter().filter(|row| row.0 == marker).count() != 1
            || !rows.contains(&expected)
            || other.iter().any(|row| row.0 == marker)
        {
            return Err(failure());
        }
    }
    Ok(())
}

fn post_splice(sites: &TraversalSites<'_>, frame: u32, sub_pos: u32) -> Option<u8> {
    let site = sites
        .binder_lists
        .iter()
        .find(|site| site.frame_idx == frame)?;
    site.collection_param_cat.as_ref()?;
    let index = usize::try_from(sub_pos.checked_sub(2)?).ok()?;
    matches!(
        site.inner_positions.get(index),
        Some(BinderPosition::ParamParse { collection: Some(_), .. })
    )
    .then_some(site.slot_idx)
}

impl<P> OwnedWpdaEngine<'_, P> {
    fn resume_symbol(
        &self,
        category: u16,
        rule: u16,
        bp: u8,
        resume: TraversalResume,
    ) -> StackSymbolV2 {
        match resume {
            TraversalResume::Rule { next_pos } => {
                StackSymbolV2::rule_at(category, rule, next_pos, Some(bp))
            },
            TraversalResume::Optional { group_idx, next_sub_pos } => {
                StackSymbolV2::optional_group_at(
                    self.descriptors.traversal_markers.id(
                        category,
                        rule,
                        Coordinate::Optional { group_idx, sub_pos: next_sub_pos },
                    ),
                    bp,
                )
            },
            TraversalResume::BinderList { frame_idx, next_sub_pos } => {
                StackSymbolV2::binder_list_loop_at(
                    self.descriptors.traversal_markers.id(
                        category,
                        rule,
                        Coordinate::BinderList { frame_idx, sub_pos: next_sub_pos },
                    ),
                    bp,
                )
            },
        }
    }

    pub(super) fn binder_marker_metadata(&self, marker: u32) -> Option<(u16, u16, u32, u32)> {
        self.descriptors
            .traversal_markers
            .binder_metadata
            .iter()
            .find(|row| row.0 == marker)
            .map(|row| (row.1, row.2, row.3, row.4))
    }

    pub(super) fn optional_marker_metadata(&self, marker: u32) -> Option<(u16, u16, u32, u32)> {
        self.descriptors
            .traversal_markers
            .optional_metadata
            .iter()
            .find(|row| row.0 == marker)
            .map(|row| (row.1, row.2, row.3, row.4))
    }

    pub(super) fn binder_post_splice(
        &self,
        category: u16,
        rule: u16,
        frame: u32,
        sub_pos: u32,
    ) -> Option<u8> {
        post_splice(self.row(category, rule)?.sites.as_ref()?, frame, sub_pos)
    }

    pub(super) fn binder_list_entry(
        &self,
        category: u16,
        rule: u16,
        bp: u8,
        position: &BinderPosition,
    ) -> WpdaStepAction<LexicographicWeight> {
        let BinderPosition::BinderListLoop {
            close,
            collection_param_cat,
            allow_empty,
            allow_multi,
            slot_idx,
            ..
        } = position
        else {
            return WpdaStepAction::Idle;
        };
        let Some(sites) = self.row(category, rule).and_then(|row| row.sites.as_ref()) else {
            return WpdaStepAction::Idle;
        };
        let Some(frame) = sites
            .binder_frame_indices
            .get(&(position as *const BinderPosition))
            .copied()
        else {
            return WpdaStepAction::Idle;
        };
        let Some(site) = sites
            .binder_lists
            .iter()
            .find(|site| site.frame_idx == frame)
        else {
            return WpdaStepAction::Idle;
        };
        let resume = || self.resume_symbol(category, rule, bp, site.resume);
        if !allow_empty && !allow_multi && collection_param_cat.is_none() {
            binder::list_entry_single(resume, one)
        } else if collection_param_cat.is_some() {
            if *allow_empty {
                binder::list_entry_collection_allow_empty(
                    category, rule, frame, bp, close, resume, cost, *slot_idx,
                )
            } else {
                binder::list_entry_collection(
                    category, rule, frame, bp, close, resume, cost, *slot_idx,
                )
            }
        } else if *allow_empty {
            binder::list_entry_plain_allow_empty(category, rule, frame, bp, close, resume, cost)
        } else {
            binder::list_entry_plain(category, rule, frame, bp, close, resume, cost)
        }
    }

    pub(super) fn binder_list_step(
        &self,
        category: u16,
        rule: u16,
        frame: u32,
        bp: u8,
        sub_pos: u32,
        pos: usize,
        tokens: &dyn WpdaTokenSource,
    ) -> WpdaStepAction<LexicographicWeight> {
        let Some(site) = self
            .row(category, rule)
            .and_then(|row| row.sites.as_ref())
            .and_then(|sites| {
                sites
                    .binder_lists
                    .iter()
                    .find(|site| site.frame_idx == frame)
            })
        else {
            return WpdaStepAction::Idle;
        };
        if site.collection_param_cat.is_none() {
            return if sub_pos == 0 {
                binder::list_plain_head(
                    category,
                    rule,
                    frame,
                    bp,
                    tokens,
                    pos,
                    site.close,
                    site.separator,
                    || self.resume_symbol(category, rule, bp, site.resume),
                    cost,
                )
            } else {
                WpdaStepAction::Idle
            };
        }
        if sub_pos == 0 {
            return binder::list_collection_head(
                category,
                rule,
                frame,
                bp,
                tokens,
                pos,
                site.close,
                site.separator,
                self.descriptors.traversal_markers.id(
                    category,
                    rule,
                    Coordinate::BinderList { frame_idx: frame, sub_pos: 1 },
                ),
                cost,
            );
        }
        if usize::try_from(sub_pos).ok() == Some(site.inner_positions.len() + 1) {
            return binder::list_complete(category, rule, frame, bp, one);
        }
        let Some(item) = sub_pos
            .checked_sub(1)
            .and_then(|n| site.inner_positions.get(n as usize))
        else {
            return WpdaStepAction::Idle;
        };
        let next = sub_pos + 1;
        let symbol = || {
            self.resume_symbol(
                category,
                rule,
                bp,
                TraversalResume::BinderList { frame_idx: frame, next_sub_pos: next },
            )
        };
        let state = || WpdaState::BinderListLoop {
            result_src_idx: category,
            rule_idx: rule,
            frame_idx: frame,
            outer_bp: bp,
            sub_pos: next,
        };
        match item {
            BinderPosition::Literal(text) => binder::position_literal(symbol, state, text, one),
            BinderPosition::IdentTextCapture { .. } | BinderPosition::TokenKindCapture { .. } => {
                let name = match item {
                    BinderPosition::TokenKindCapture { kind_name, .. } => kind_name.as_str(),
                    _ => "Ident",
                };
                binder::token_capture_and_replace(
                    tokens,
                    pos,
                    name,
                    symbol,
                    state,
                    lex_w_alt_with_len,
                )
            },
            BinderPosition::BinderIdent => binder::position_binder_ident(symbol, state, one),
            BinderPosition::ParamParse { cat, .. } => binder::position_parameter(
                symbol,
                self.category_index(cat).expect("admitted operand category"),
                pos,
                one,
            ),
            BinderPosition::OptionalGroup { group_idx, .. } => {
                binder::rule_optional(category, rule, *group_idx, bp)
            },
            BinderPosition::BinderListLoop { .. } => {
                self.binder_list_entry(category, rule, bp, item)
            },
            BinderPosition::GuestBodyCapture {
                open_kind, nested_open_kinds, close_kind, ..
            } => binder::position_guest_body(
                symbol,
                state,
                open_kind,
                || nested_open_kinds.clone(),
                close_kind,
                one,
            ),
            BinderPosition::GuardSlot => binder::position_guard(symbol, state, one),
            _ => unreachable!("constructor rejects unsupported binder positions"),
        }
    }

    pub(super) fn optional_step(
        &self,
        category: u16,
        rule: u16,
        group: u32,
        sub_pos: u32,
        bp: u8,
        pos: usize,
        tokens: &dyn WpdaTokenSource,
    ) -> WpdaStepAction<LexicographicWeight> {
        let Some(site) = self
            .row(category, rule)
            .and_then(|row| row.sites.as_ref())
            .and_then(|sites| sites.optionals.iter().find(|site| site.group_idx == group))
        else {
            return WpdaStepAction::Idle;
        };
        let resume = || self.resume_symbol(category, rule, bp, site.resume);
        if sub_pos == 0 {
            return binder::optional_start(
                category,
                rule,
                group,
                bp,
                self.descriptors.traversal_markers.id(
                    category,
                    rule,
                    Coordinate::Optional { group_idx: group, sub_pos: 1 },
                ),
                resume,
                || WpdaState::Unwinding,
                cost,
            );
        }
        if usize::try_from(sub_pos).ok() == Some(site.positions.len() + 1) {
            return binder::optional_complete(resume, || WpdaState::Unwinding, one);
        }
        let Some(item) = sub_pos
            .checked_sub(1)
            .and_then(|n| site.positions.get(n as usize))
        else {
            return WpdaStepAction::Idle;
        };
        let next = sub_pos + 1;
        let marker = self.descriptors.traversal_markers.id(
            category,
            rule,
            Coordinate::Optional { group_idx: group, sub_pos: next },
        );
        let symbol = || StackSymbolV2::optional_group_at(marker, bp);
        let state = || WpdaState::OptionalGroup {
            result_src_idx: category,
            rule_idx: rule,
            group_idx: group,
            sub_pos: next,
            outer_bp: bp,
        };
        match item {
            BinderPosition::Literal(text) => binder::position_literal(symbol, state, text, one),
            BinderPosition::IdentTextCapture { .. } | BinderPosition::TokenKindCapture { .. } => {
                let name = match item {
                    BinderPosition::TokenKindCapture { kind_name, .. } => kind_name.as_str(),
                    _ => "Ident",
                };
                binder::token_capture_and_replace(
                    tokens,
                    pos,
                    name,
                    symbol,
                    state,
                    lex_w_alt_with_len,
                )
            },
            BinderPosition::BinderIdent => {
                binder::optional_ident(marker, bp, category, rule, group, next, one)
            },
            BinderPosition::ParamParse { cat, collection: None } => binder::position_parameter(
                symbol,
                self.category_index(cat).expect("admitted operand category"),
                pos,
                one,
            ),
            BinderPosition::ParamParse { collection: Some(info), .. } => {
                binder::optional_collection(marker, bp, category, rule, info.slot_idx, pos, one)
            },
            BinderPosition::OptionalGroup { group_idx, .. } => {
                binder::rule_optional(category, rule, *group_idx, bp)
            },
            BinderPosition::BinderListLoop { .. } => {
                self.binder_list_entry(category, rule, bp, item)
            },
            BinderPosition::GuestBodyCapture {
                open_kind, nested_open_kinds, close_kind, ..
            } => binder::position_guest_body(
                symbol,
                state,
                open_kind,
                || nested_open_kinds.clone(),
                close_kind,
                one,
            ),
            BinderPosition::GuardSlot => binder::position_guard(symbol, state, one),
            _ => unreachable!("constructor rejects unsupported binder positions"),
        }
    }
}
