use super::{
    InstalledHostProfileSnapshot, InstalledLanguage, LanguageRight, VerifiedProjectedImageV1,
};
use crate::{
    ProjectedTheorySemanticImageV1, ProjectionBodyV1, ProjectionDirectionV1,
    ProjectionHostProfileDigestsV1, ProjectionHostScalarCodecDescriptorV1,
    ProjectionHostScalarCodecEntryV1, ProjectionHostScalarDomainV1, ProjectionHostScalarRouteV1,
    ProjectionRelationBodyImageV1, ProjectionRelationImageV1, TheoryLiteralCarrierV1,
    TheoryProjectionV1, TheorySortId, TheorySortKindImageV1, TheorySortKindV1, TheorySortV1,
};

#[derive(Debug, PartialEq, Eq)]
pub enum ScalarProjectionSelectionError<E> {
    InvalidSelection(&'static str),
    InvalidEvidence(&'static str),
    MissingSemanticImage,
    AllocationFailed,
    Resource(E),
}

pub struct CheckedScalarProjectionV1 {
    image: VerifiedProjectedImageV1,
    relation_index: usize,
    scalar: ProjectionHostScalarCodecEntryV1,
    semantic_key_abi: Option<u16>,
}

fn singleton_name<'a, E>(
    names: impl Iterator<Item = &'a str>,
    requested: &str,
    charge: &mut impl FnMut(usize, usize) -> Result<(), E>,
) -> Result<Option<usize>, ScalarProjectionSelectionError<E>> {
    charge(requested.len(), 0).map_err(ScalarProjectionSelectionError::Resource)?;
    let mut selected = None;
    for (index, name) in names.enumerate() {
        charge(1, 0).map_err(ScalarProjectionSelectionError::Resource)?;
        charge(name.len(), 0).map_err(ScalarProjectionSelectionError::Resource)?;
        if name == requested && selected.replace(index).is_some() {
            return Err(ScalarProjectionSelectionError::InvalidEvidence(
                "duplicate scalar projection selection",
            ));
        }
    }
    Ok(selected)
}

/// A projection relation that [`select_projection_relation`] selected, with
/// the coordinates of its guest and host endpoints.
pub(super) struct SelectedProjectionRelation<'a> {
    pub(super) witness: VerifiedProjectedImageV1,
    pub(super) declaration: &'a TheoryProjectionV1,
    pub(super) relation_index: usize,
    pub(super) guest_index: usize,
    pub(super) guest_sort: TheorySortId,
    pub(super) host_index: usize,
    pub(super) host_coordinate: usize,
    pub(super) host_sort: TheorySortId,
}

/// Charge `comparison_work`, then require that the selected host profile is
/// the one that the trusted codec was compiled for; otherwise refuse with
/// `refusal`. The scalar (V1) and the complete (V3) selectors share this
/// profile comparison (`docs/design/plans/gslt-projection-rules.md`: the
/// checked factory "shares selection and profile comparison").
pub(super) fn require_compiled_profile<E>(
    comparison_work: usize,
    matches: impl FnOnce() -> bool,
    refusal: &'static str,
    mut charge: impl FnMut(usize, usize) -> Result<(), E>,
) -> Result<(), ScalarProjectionSelectionError<E>> {
    charge(comparison_work, 0).map_err(ScalarProjectionSelectionError::Resource)?;
    if !matches() {
        return Err(ScalarProjectionSelectionError::InvalidSelection(refusal));
    }
    Ok(())
}

/// Select the compiled relation of projection `name` in `direction`, and check
/// that it binds the declared guest sort, the declared host sort of
/// `host_sorts` and the host profile `digests`. The host sort is at coordinate
/// guest sort count plus its index in `host_sorts`. The scalar (V1) and the
/// complete (V3) selectors share these steps. Every step is charged before it
/// runs.
pub(super) fn select_projection_relation<'a, E>(
    installed: &'a InstalledLanguage,
    host_sorts: &[TheorySortV1],
    digests: &ProjectionHostProfileDigestsV1,
    name: &str,
    direction: ProjectionDirectionV1,
    mut charge: impl FnMut(usize, usize) -> Result<(), E>,
) -> Result<SelectedProjectionRelation<'a>, ScalarProjectionSelectionError<E>> {
    use ScalarProjectionSelectionError as Error;

    let core = installed
        .projected_core()
        .ok_or(Error::InvalidSelection("installed language has no projections"))?;
    charge(1, 0).map_err(Error::Resource)?;
    let witness = installed
        .verified_projected_image()
        .ok_or(Error::MissingSemanticImage)?;
    let image = witness.image();
    let index =
        singleton_name(core.projections.iter().map(|item| item.name.as_str()), name, &mut charge)?
            .ok_or(Error::InvalidSelection("unknown projection name"))?;
    let projection =
        u32::try_from(index).map_err(|_| Error::InvalidSelection("projection index overflow"))?;
    let declaration = &core.projections[index];
    charge(declaration.directions.len(), 0).map_err(Error::Resource)?;
    if !declaration.directions.contains(&direction) {
        return Err(Error::InvalidSelection("projection direction is not declared"));
    }
    let mut relation_index = None;
    for (index, relation) in image.relations.iter().enumerate() {
        charge(1, 0).map_err(Error::Resource)?;
        if relation.projection == projection
            && relation.direction == direction
            && relation_index.replace(index).is_some()
        {
            return Err(Error::InvalidEvidence("duplicate projection direction"));
        }
    }
    let relation_index =
        relation_index.ok_or(Error::InvalidSelection("projection direction is not declared"))?;
    let relation = &image.relations[relation_index];
    let guest_index = singleton_name(
        installed
            .language_core()
            .theory
            .sorts
            .iter()
            .map(|sort| sort.name.as_str()),
        &declaration.guest_category,
        &mut charge,
    )?
    .ok_or(Error::InvalidEvidence("projection guest endpoint"))?;
    let host_index = singleton_name(
        host_sorts.iter().map(|sort| sort.name.as_str()),
        &declaration.host.category,
        &mut charge,
    )?
    .ok_or(Error::InvalidSelection("host endpoint is not registered"))?;
    let host_coordinate = installed
        .language_core()
        .theory
        .sorts
        .len()
        .checked_add(host_index)
        .ok_or(Error::InvalidEvidence("host sort overflow"))?;
    let host_sort = TheorySortId(
        u32::try_from(host_coordinate).map_err(|_| Error::InvalidEvidence("host sort overflow"))?,
    );
    let guest_sort = TheorySortId(
        u32::try_from(guest_index).map_err(|_| Error::InvalidEvidence("guest sort overflow"))?,
    );
    let expected = match direction {
        ProjectionDirectionV1::GuestToHost => (guest_sort, host_sort),
        ProjectionDirectionV1::HostToGuest => (host_sort, guest_sort),
    };
    charge(6, 0).map_err(Error::Resource)?;
    if (relation.input_sort, relation.output_sort) != expected
        || image.projected_language_fingerprint != installed.commitment().language_fingerprint
        || installed
            .projected_host_profile()
            .map(|handle| handle.fingerprint())
            != Some(digests.profile_fingerprint)
        || image.host_signature_fingerprint != digests.signature_fingerprint
        || image.host_codec_profile_fingerprint != digests.codec_profile_fingerprint
        || declaration.host.signature_fingerprint != image.host_signature_fingerprint
        || declaration.host.codec_profile_fingerprint != image.host_codec_profile_fingerprint
    {
        return Err(Error::InvalidEvidence("projection endpoint binding"));
    }
    Ok(SelectedProjectionRelation {
        witness,
        declaration,
        relation_index,
        guest_index,
        guest_sort,
        host_index,
        host_coordinate,
        host_sort,
    })
}

/// The rights that the selected relation needs. A carrier body needs `Match`
/// and `Construct`, and a guest sort, a guest image sort and a host sort of
/// `host_sorts` that are literals of `carrier`. `None` means that the host
/// endpoint is not a literal, which a carrier body refuses. A rules body needs
/// the rights of its dispatch action. The scalar (V1) and the complete (V3)
/// selectors share this rule.
pub(super) fn projection_rights<E>(
    installed: &InstalledLanguage,
    selected: &SelectedProjectionRelation<'_>,
    carrier: Option<&TheoryLiteralCarrierV1>,
    host_sorts: &[TheorySortV1],
    mut charge: impl FnMut(usize, usize) -> Result<(), E>,
) -> Result<Vec<LanguageRight>, ScalarProjectionSelectionError<E>> {
    use ScalarProjectionSelectionError as Error;

    let image = selected.witness.image();
    let relation = &image.relations[selected.relation_index];
    let mut required = Vec::new();
    match (&selected.declaration.body, &relation.body, relation.dispatch_action) {
        (ProjectionBodyV1::Carrier, ProjectionRelationBodyImageV1::Carrier, None) => {
            let carrier = carrier.ok_or(Error::InvalidSelection(
                "a carrier projection needs a literal host endpoint",
            ))?;
            let guest_image_sort = image
                .execution
                .sorts
                .get(selected.guest_index)
                .ok_or(Error::InvalidEvidence("guest image sort is absent"))?;
            charge(3, 0).map_err(Error::Resource)?;
            if guest_image_sort.id != selected.guest_sort
                || !matches!(&guest_image_sort.kind, TheorySortKindImageV1::Syntax { literal: Some(guest) } if guest == carrier)
                || !matches!(&installed.language_core().theory.sorts[selected.guest_index].kind, TheorySortKindV1::Syntax { literal: Some(guest) } if guest == carrier)
                || !matches!(&host_sorts[selected.host_index].kind, TheorySortKindV1::Syntax { literal: Some(host) } if host == carrier)
            {
                return Err(Error::InvalidEvidence("carrier projection endpoint kinds"));
            }
            charge(2, 2).map_err(Error::Resource)?;
            required
                .try_reserve_exact(2)
                .map_err(|_| Error::AllocationFailed)?;
            required.extend([LanguageRight::Match, LanguageRight::Construct]);
        },
        (ProjectionBodyV1::Rules(_), ProjectionRelationBodyImageV1::Rules(_), Some(action_id)) => {
            let action = image
                .execution
                .actions
                .get(action_id.0 as usize)
                .filter(|action| action.id == action_id)
                .ok_or(Error::InvalidEvidence("projection dispatch action is invalid"))?;
            let count = action.required_rights.iter().count();
            charge(count, count).map_err(Error::Resource)?;
            required
                .try_reserve_exact(count)
                .map_err(|_| Error::AllocationFailed)?;
            required.extend(action.required_rights.iter());
        },
        _ => return Err(Error::InvalidEvidence("projection body and dispatch action disagree")),
    }
    Ok(required)
}

impl CheckedScalarProjectionV1 {
    pub fn select<E>(
        installed: &InstalledLanguage,
        host: &InstalledHostProfileSnapshot,
        compiled: &InstalledHostProfileSnapshot,
        comparison_work: usize,
        name: &str,
        direction: ProjectionDirectionV1,
        mut charge: impl FnMut(usize, usize) -> Result<(), E>,
    ) -> Result<(Self, Vec<LanguageRight>), ScalarProjectionSelectionError<E>> {
        use ScalarProjectionSelectionError as Error;

        require_compiled_profile(
            comparison_work,
            || host.record() == compiled.record() && host.manifest() == compiled.manifest(),
            "selected host profile has no matching compiled scalar codec",
            &mut charge,
        )?;
        let record = host.record();
        let selected = select_projection_relation(
            installed,
            &record.payload.sorts,
            &record.claimed_digests,
            name,
            direction,
            &mut charge,
        )?;
        let descriptor_bytes = &record.payload.codec.descriptor;
        charge(descriptor_bytes.len(), descriptor_bytes.len()).map_err(Error::Resource)?;
        let mut descriptor: ProjectionHostScalarCodecDescriptorV1 =
            postcard::from_bytes(descriptor_bytes)
                .map_err(|_| Error::InvalidEvidence("registered scalar descriptor is invalid"))?;
        let entry_index = singleton_name(
            descriptor.entries.iter().map(|entry| entry.sort.as_str()),
            &selected.declaration.host.category,
            &mut charge,
        )?
        .ok_or(Error::InvalidSelection("host scalar codec is unavailable"))?;
        let entry = &descriptor.entries[entry_index];
        if entry.domain != ProjectionHostScalarDomainV1::GroundLiteralOnly
            || !matches!(entry.route, ProjectionHostScalarRouteV1::SemanticTransit { .. })
        {
            return Err(Error::InvalidSelection("host scalar codec domain"));
        }
        match (&entry.carrier, entry.native_type.as_str()) {
            (TheoryLiteralCarrierV1::Boolean, "bool") | (TheoryLiteralCarrierV1::String, "str") => {
            },
            _ => return Err(Error::InvalidSelection("unsupported host scalar codec")),
        }
        let host_image_sort = selected
            .witness
            .image()
            .execution
            .sorts
            .get(selected.host_coordinate)
            .ok_or(Error::InvalidEvidence("host image sort is absent"))?;
        if host_image_sort.id != selected.host_sort
            || !matches!(&host_image_sort.kind, TheorySortKindImageV1::Syntax { literal: Some(carrier) } if *carrier == entry.carrier)
        {
            return Err(Error::InvalidEvidence("host scalar image carrier"));
        }
        let required = projection_rights(
            installed,
            &selected,
            Some(&entry.carrier),
            &record.payload.sorts,
            &mut charge,
        )?;
        let scalar = descriptor.entries.swap_remove(entry_index);
        Ok((
            Self {
                image: selected.witness,
                relation_index: selected.relation_index,
                scalar,
                semantic_key_abi: descriptor.semantic_key_abi,
            },
            required,
        ))
    }

    pub fn image(&self) -> &ProjectedTheorySemanticImageV1 {
        self.image.image()
    }

    pub fn same_image(&self, image: &ProjectedTheorySemanticImageV1) -> bool {
        self.image.same_image(image)
    }

    pub fn relation_index(&self) -> usize {
        self.relation_index
    }

    pub fn relation(&self) -> &ProjectionRelationImageV1 {
        &self.image().relations[self.relation_index]
    }

    pub fn scalar_entry(&self) -> &ProjectionHostScalarCodecEntryV1 {
        &self.scalar
    }

    pub fn semantic_key_abi(&self) -> Option<u16> {
        self.semantic_key_abi
    }

    pub fn is_carrier(&self) -> bool {
        matches!(self.relation().body, ProjectionRelationBodyImageV1::Carrier)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    fn text() -> impl Strategy<Value = String> {
        prop::collection::vec(any::<char>(), 0..16).prop_map(|chars| chars.into_iter().collect())
    }

    proptest! {
        #[test]
        fn singleton_selection_matches_complete_roster(
            requested in text(),
            rows in prop::collection::vec((any::<bool>(), text()), 0..32),
        ) {
            let names: Vec<_> = rows.into_iter()
                .map(|(matching, name)| if matching { requested.clone() } else { name })
                .collect();
            let matches: Vec<_> = names.iter().enumerate()
                .filter_map(|(index, name)| (name == &requested).then_some(index))
                .collect();
            let result = singleton_name(names.iter().map(String::as_str), &requested,
                &mut |_, _| Ok::<(), ()>(()));
            match matches.as_slice() {
                [] => prop_assert_eq!(result, Ok(None)),
                [index] => prop_assert_eq!(result, Ok(Some(*index))),
                _ => prop_assert!(matches!(result,
                    Err(ScalarProjectionSelectionError::InvalidEvidence(_)))),
            }
        }

        #[test]
        fn singleton_selection_cannot_publish_before_the_roster_finishes(
            requested in text(),
            tail in prop::collection::vec(text(), 1..24),
        ) {
            let names: Vec<_> = std::iter::once(requested.clone())
                .chain(tail.into_iter().map(|name| format!("{requested}\0{name}")))
                .collect();
            let mut events = Vec::new();
            prop_assert_eq!(singleton_name(names.iter().map(String::as_str), &requested,
                &mut |work, payload| {
                    events.push((work, payload));
                    Ok::<(), usize>(())
                }), Ok(Some(0)));
            for cut in 0..events.len() {
                let mut accepted = Vec::new();
                let result = singleton_name(names.iter().map(String::as_str), &requested,
                    &mut |work, payload| {
                        if accepted.len() == cut {
                            return Err(cut);
                        }
                        accepted.push((work, payload));
                        Ok(())
                    });
                prop_assert_eq!(result, Err(ScalarProjectionSelectionError::Resource(cut)));
                prop_assert_eq!(accepted.as_slice(), &events[..cut]);
            }
        }

        #[test]
        fn equal_duplicate_after_unrelated_names_refuses(
            requested in text(),
            middle in prop::collection::vec(text(), 0..32),
        ) {
            let names: Vec<_> = std::iter::once(requested.clone())
                .chain(middle.into_iter().map(|name| format!("{requested}\0{name}")))
                .chain(std::iter::once(requested.clone()))
                .collect();
            let result = singleton_name(names.iter().map(String::as_str), &requested,
                &mut |_, _| Ok::<(), ()>(()));
            prop_assert!(matches!(result,
                Err(ScalarProjectionSelectionError::InvalidEvidence(_))));
        }
    }
}
