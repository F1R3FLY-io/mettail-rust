//! Selection of one projection relation whose host is a complete (V3) host
//! profile.
//!
//! [`CheckedHostProjectionV3::select`] shares its selection, profile
//! comparison and rights steps with [`super::CheckedScalarProjectionV1::select`]
//! through the functions of `scalar_projection.rs`, as the owner design states
//! (`docs/design/plans/gslt-projection-rules.md`: the checked factory "shares
//! selection and profile comparison"). Only the host endpoint differs: the V1
//! selector accepts Boolean and String carriers of its scalar descriptor, and
//! this selector accepts any category of the complete host signature, or one
//! of its inert sorts.

use super::scalar_projection::{
    projection_rights, require_compiled_profile, select_projection_relation,
};
use super::{
    InstalledCompleteHostProfileSnapshotV3, InstalledLanguage, LanguageRight,
    ScalarProjectionSelectionError, VerifiedProjectedImageV1,
};
use crate::{
    CategoryId, HostAuxiliarySortV3, HostCategoryRoleV3, ProjectedTheorySemanticImageV1,
    ProjectionDirectionV1, ProjectionHostCompleteProfileRecordV3, ProjectionRelationBodyImageV1,
    ProjectionRelationImageV1, TheoryLiteralCarrierV1, TheorySortId, TheorySortKindImageV1,
    TheorySortKindV1,
};

/// The host side of a selected projection relation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HostEndpointV3 {
    /// A literal category of the host: one literal of `carrier`.
    Scalar { carrier: TheoryLiteralCarrierV1 },
    /// An object or closed-data category of the host, at its installed sort.
    Structural { sort: TheorySortId },
    /// An inert value of the object category `category`: a Bytes literal in
    /// the inert codec of the profile.
    Inert { category: CategoryId },
}

/// The endpoint of the host sort at `host_index` of a complete host
/// signature, whose installed sort is `host_sort`. The sorts are the category
/// sorts, then the auxiliary sorts. Only the categories and the inert sorts
/// are endpoints.
fn host_endpoint_v3(
    record: &ProjectionHostCompleteProfileRecordV3,
    host_index: usize,
    host_sort: TheorySortId,
) -> Option<HostEndpointV3> {
    let payload = &record.payload;
    match payload.categories.get(host_index) {
        Some(route) => match (route.role, &payload.signature.sorts.get(host_index)?.kind) {
            (
                HostCategoryRoleV3::Literal { .. },
                TheorySortKindV1::Syntax { literal: Some(carrier) },
            ) => Some(HostEndpointV3::Scalar { carrier: carrier.clone() }),
            (HostCategoryRoleV3::Object | HostCategoryRoleV3::ClosedData, _) => {
                Some(HostEndpointV3::Structural { sort: host_sort })
            },
            (HostCategoryRoleV3::Literal { .. }, _) => None,
        },
        None => match payload
            .auxiliaries
            .get(host_index.checked_sub(payload.categories.len())?)?
        {
            HostAuxiliarySortV3::Inert { category } => {
                Some(HostEndpointV3::Inert { category: *category })
            },
            _ => None,
        },
    }
}

/// True when the installed sort of an endpoint has the kind of the endpoint.
fn endpoint_image_kind(endpoint: &HostEndpointV3, kind: &TheorySortKindImageV1) -> bool {
    match (endpoint, kind) {
        (
            HostEndpointV3::Scalar { carrier },
            TheorySortKindImageV1::Syntax { literal: Some(image) },
        ) => image == carrier,
        (HostEndpointV3::Structural { .. }, TheorySortKindImageV1::Syntax { literal: None }) => {
            true
        },
        (
            HostEndpointV3::Inert { .. },
            TheorySortKindImageV1::Syntax {
                literal: Some(TheoryLiteralCarrierV1::Bytes),
            },
        ) => true,
        _ => false,
    }
}

/// One checked projection relation of an installed language and its complete
/// host endpoint. It keeps the exact installed image, so a consumer can check
/// that a later image is the same one.
pub struct CheckedHostProjectionV3 {
    image: VerifiedProjectedImageV1,
    relation_index: usize,
    endpoint: HostEndpointV3,
    semantic_key_abi: u16,
}

impl CheckedHostProjectionV3 {
    /// Select the compiled relation of projection `name` in `direction`.
    ///
    /// `host` is the snapshot of the selected host binding and `compiled` the
    /// snapshot that the trusted codec was compiled for; both must be equal.
    /// The selection, the profile comparison and the rights are the shared
    /// steps of the scalar selector. The host endpoint is the declared host
    /// sort of the complete host signature, at coordinate guest sort count
    /// plus host index; it must be a category or an inert sort, and its
    /// installed sort must have the kind of the endpoint. A carrier body needs
    /// a literal endpoint (a scalar, or the Bytes literal of an inert sort).
    /// Every step is charged before it runs.
    pub fn select<E>(
        installed: &InstalledLanguage,
        host: &InstalledCompleteHostProfileSnapshotV3,
        compiled: &InstalledCompleteHostProfileSnapshotV3,
        comparison_work: usize,
        name: &str,
        direction: ProjectionDirectionV1,
        mut charge: impl FnMut(usize, usize) -> Result<(), E>,
    ) -> Result<(Self, Vec<LanguageRight>), ScalarProjectionSelectionError<E>> {
        use ScalarProjectionSelectionError as Error;

        require_compiled_profile(
            comparison_work,
            || host.record() == compiled.record() && host.manifest() == compiled.manifest(),
            "selected host profile has no matching compiled complete codec",
            &mut charge,
        )?;
        let record = host.record();
        let host_sorts = &record.payload.signature.sorts;
        let selected = select_projection_relation(
            installed,
            host_sorts,
            &record.claimed_digests,
            name,
            direction,
            &mut charge,
        )?;
        let endpoint = host_endpoint_v3(record, selected.host_index, selected.host_sort)
            .ok_or(Error::InvalidSelection("host endpoint is not a category or an inert sort"))?;
        charge(1, 0).map_err(Error::Resource)?;
        let host_image_sort = selected
            .witness
            .image()
            .execution
            .sorts
            .get(selected.host_coordinate)
            .ok_or(Error::InvalidEvidence("host image sort is absent"))?;
        if host_image_sort.id != selected.host_sort
            || !endpoint_image_kind(&endpoint, &host_image_sort.kind)
        {
            return Err(Error::InvalidEvidence("host image sort kind"));
        }
        let carrier = match &endpoint {
            HostEndpointV3::Scalar { carrier } => Some(carrier),
            HostEndpointV3::Inert { .. } => Some(&TheoryLiteralCarrierV1::Bytes),
            HostEndpointV3::Structural { .. } => None,
        };
        let required = projection_rights(installed, &selected, carrier, host_sorts, &mut charge)?;
        Ok((
            Self {
                image: selected.witness,
                relation_index: selected.relation_index,
                endpoint,
                semantic_key_abi: record.payload.codec.semantic_key_abi,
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

    pub fn endpoint(&self) -> &HostEndpointV3 {
        &self.endpoint
    }

    pub fn semantic_key_abi(&self) -> u16 {
        self.semantic_key_abi
    }

    pub fn is_carrier(&self) -> bool {
        matches!(self.relation().body, ProjectionRelationBodyImageV1::Carrier)
    }
}

#[cfg(test)]
mod tests {
    use super::super::{bind_complete_host_routes_v3, InstallLanguageError};
    use super::*;
    use crate::host_complete_profile::tests::{fixture_payload_with_text, TEXT};
    use crate::semantic_term::withheld_tests::{DATA, TERM};
    use crate::{
        InstalledHostRoutesV3, TheoryConstructorId, TheoryConstructorImageV1,
        TheoryJudgmentPatternAutomatonV1, TheoryPatternAutomatonV1, TheoryResourceProfileV1,
        TheorySemanticImageV1, TheorySortImageV1, PROJECTED_THEORY_IMAGE_ABI_V1,
        THEORY_IMAGE_COMPILER_ABI_CURRENT, THEORY_PRIMITIVE_SUBSTRATE_ABI_CURRENT,
        THEORY_SEMANTIC_IMAGE_ABI_CURRENT,
    };
    use std::collections::BTreeMap;

    fn record() -> ProjectionHostCompleteProfileRecordV3 {
        ProjectionHostCompleteProfileRecordV3::new(fixture_payload_with_text())
            .expect("fixture record")
    }

    /// The installed kind of a host signature sort, with sort names replaced
    /// by their installed IDs, as the projection compiler writes it.
    fn image_kind(
        kind: &TheorySortKindV1,
        ids: &BTreeMap<&str, TheorySortId>,
    ) -> TheorySortKindImageV1 {
        let id = |name: &String| ids[name.as_str()];
        match kind {
            TheorySortKindV1::Syntax { literal } => {
                TheorySortKindImageV1::Syntax { literal: literal.clone() }
            },
            TheorySortKindV1::Collection { kind, key, element } => {
                TheorySortKindImageV1::Collection {
                    kind: *kind,
                    key: key.as_ref().map(id),
                    element: id(element),
                }
            },
            TheorySortKindV1::Product { factors } => TheorySortKindImageV1::Product {
                factors: factors.iter().map(id).collect(),
            },
            other => panic!("the complete host signature has no {other:?} sort"),
        }
    }

    /// A base image with two guest sorts and one guest constructor, and the
    /// projected image that appends the host signature of `record`.
    fn images(
        record: &ProjectionHostCompleteProfileRecordV3,
    ) -> (TheorySemanticImageV1, ProjectedTheorySemanticImageV1) {
        let base = TheorySemanticImageV1 {
            abi: THEORY_SEMANTIC_IMAGE_ABI_CURRENT,
            compiler_abi: THEORY_IMAGE_COMPILER_ABI_CURRENT,
            primitive_substrate_abi: THEORY_PRIMITIVE_SUBSTRATE_ABI_CURRENT,
            language_fingerprint: [1; 32],
            grammar_fingerprint: [2; 32],
            theory_fingerprint: [3; 32],
            resource_profile: TheoryResourceProfileV1::Uncosted,
            sorts: vec![
                TheorySortImageV1 {
                    id: TheorySortId(0),
                    kind: TheorySortKindImageV1::Syntax { literal: None },
                },
                TheorySortImageV1 {
                    id: TheorySortId(1),
                    kind: TheorySortKindImageV1::Syntax {
                        literal: Some(TheoryLiteralCarrierV1::String),
                    },
                },
            ],
            constructors: vec![TheoryConstructorImageV1 {
                id: TheoryConstructorId(0),
                domain: Vec::new(),
                codomain: TheorySortId(0),
                grammar: None,
            }],
            rules: Vec::new(),
            rewrite_registrations: Vec::new(),
            stored_layouts: Vec::new(),
            patterns: TheoryPatternAutomatonV1::default(),
            judgments: Vec::new(),
            judgment_rules: Vec::new(),
            judgment_patterns: TheoryJudgmentPatternAutomatonV1::default(),
            actions: Vec::new(),
        };
        let signature = &record.payload.signature;
        let mut ids = BTreeMap::new();
        for (index, sort) in signature.sorts.iter().enumerate() {
            let id = u32::try_from(base.sorts.len() + index).expect("small sort roster");
            ids.insert(sort.name.as_str(), TheorySortId(id));
        }
        let mut execution = base.clone();
        for sort in &signature.sorts {
            execution.sorts.push(TheorySortImageV1 {
                id: ids[sort.name.as_str()],
                kind: image_kind(&sort.kind, &ids),
            });
        }
        for (index, constructor) in signature.constructors.iter().enumerate() {
            let id = u32::try_from(base.constructors.len() + index).expect("small roster");
            execution.constructors.push(TheoryConstructorImageV1 {
                id: TheoryConstructorId(id),
                domain: constructor
                    .domain
                    .iter()
                    .map(|name| ids[name.as_str()])
                    .collect(),
                codomain: ids[constructor.codomain.as_str()],
                grammar: None,
            });
        }
        let projected = ProjectedTheorySemanticImageV1 {
            abi: PROJECTED_THEORY_IMAGE_ABI_V1,
            projected_language_fingerprint: [4; 32],
            base_image_fingerprint: [5; 32],
            base_rule_count: 0,
            host_signature_fingerprint: signature.signature_fingerprint,
            host_codec_profile_fingerprint: signature.codec_profile_fingerprint,
            execution,
            relations: Vec::new(),
        };
        (base, projected)
    }

    fn refusal(result: Result<InstalledHostRoutesV3, InstallLanguageError>) -> String {
        match result {
            Err(InstallLanguageError::InvalidProjection(reason)) => reason,
            other => panic!("expected an invalid projection, got {other:?}"),
        }
    }

    #[test]
    fn host_routes_are_dense_arrays_of_installed_coordinates() {
        let record = record();
        let payload = &record.payload;
        let (base, projected) = images(&record);
        let routes = bind_complete_host_routes_v3(&base, &projected, &record).expect("host routes");
        // Base sorts 0 and 1; the categories Term, Data and Text are 2, 3, 4.
        assert_eq!(routes.category_sorts, [TheorySortId(2), TheorySortId(3), TheorySortId(4)]);
        let auxiliary_sorts: Vec<_> = (0..payload.auxiliaries.len())
            .map(|index| TheorySortId(u32::try_from(5 + index).expect("small roster")))
            .collect();
        assert_eq!(routes.auxiliary_sorts, auxiliary_sorts);
        // The base constructor is 0; the seven operator constructors follow.
        // The literal operator of Text has none.
        let mut operators: Vec<_> = (1..=7).map(|id| Some(TheoryConstructorId(id))).collect();
        operators.push(None);
        assert_eq!(routes.operator_constructors, operators);
        // Then the `None` and `Some` pairs of the optional sorts.
        let mut next = 8;
        for (auxiliary, pair) in payload
            .auxiliaries
            .iter()
            .zip(&routes.optional_constructors)
        {
            match (auxiliary.is_optional(), pair) {
                (true, Some([none, some])) => {
                    assert_eq!(
                        (*none, *some),
                        (TheoryConstructorId(next), TheoryConstructorId(next + 1))
                    );
                    next += 2;
                },
                (false, None) => {},
                other => panic!("unexpected optional route {other:?} for {auxiliary:?}"),
            }
        }
        assert_eq!(next as usize, projected.execution.constructors.len());
    }

    #[test]
    fn host_routes_refuse_a_suffix_that_is_not_the_host_signature() {
        let record = record();
        let (base, projected) = images(&record);

        let mut longer = projected.clone();
        let extra =
            TheorySortId(u32::try_from(longer.execution.sorts.len()).expect("small roster"));
        longer.execution.sorts.push(TheorySortImageV1 {
            id: extra,
            kind: TheorySortKindImageV1::Syntax { literal: None },
        });
        assert_eq!(
            refusal(bind_complete_host_routes_v3(&base, &longer, &record)),
            "complete host signature does not exactly fill the projected suffix"
        );

        let mut moved = projected.clone();
        moved.execution.sorts.swap(2, 3);
        assert_eq!(
            refusal(bind_complete_host_routes_v3(&base, &moved, &record)),
            "complete host sort coordinate mismatch"
        );

        let mut retyped = projected;
        let last = retyped.execution.constructors.len() - 1;
        retyped.execution.constructors[last].codomain = TheorySortId(0);
        assert_eq!(
            refusal(bind_complete_host_routes_v3(&base, &retyped, &record)),
            "complete host constructor signature mismatch"
        );
    }

    #[test]
    fn host_endpoints_are_categories_and_inert_sorts() {
        let record = record();
        let payload = &record.payload;
        let sort = TheorySortId(9);
        let index_of = |name: &str| {
            payload
                .signature
                .sorts
                .iter()
                .position(|candidate| candidate.name == name)
                .expect("a host sort")
        };
        // The host sort of a category has the index of the category.
        for (category, name) in [(TERM, "Term"), (DATA, "Data"), (TEXT, "Text")] {
            assert_eq!(index_of(name), category.0 as usize, "{name}");
        }
        assert_eq!(
            host_endpoint_v3(&record, TERM.0 as usize, sort),
            Some(HostEndpointV3::Structural { sort })
        );
        assert_eq!(
            host_endpoint_v3(&record, DATA.0 as usize, sort),
            Some(HostEndpointV3::Structural { sort })
        );
        assert_eq!(
            host_endpoint_v3(&record, TEXT.0 as usize, sort),
            Some(HostEndpointV3::Scalar { carrier: TheoryLiteralCarrierV1::String })
        );
        assert_eq!(
            host_endpoint_v3(&record, index_of("Withheld::Inert::Term"), sort),
            Some(HostEndpointV3::Inert { category: TERM })
        );
        for name in ["Withheld::Option::Term", "Withheld::Sequence::Term", "Withheld::Index"] {
            assert_eq!(host_endpoint_v3(&record, index_of(name), sort), None, "{name}");
        }
        assert_eq!(host_endpoint_v3(&record, payload.signature.sorts.len(), sort), None);
    }

    #[test]
    fn endpoint_image_kinds_match_their_endpoints() {
        let string = TheoryLiteralCarrierV1::String;
        let syntax = |literal| TheorySortKindImageV1::Syntax { literal };
        let scalar = HostEndpointV3::Scalar { carrier: string.clone() };
        let structural = HostEndpointV3::Structural { sort: TheorySortId(2) };
        let inert = HostEndpointV3::Inert { category: TERM };
        assert!(endpoint_image_kind(&scalar, &syntax(Some(string.clone()))));
        assert!(!endpoint_image_kind(&scalar, &syntax(Some(TheoryLiteralCarrierV1::Bytes))));
        assert!(!endpoint_image_kind(&scalar, &syntax(None)));
        assert!(endpoint_image_kind(&structural, &syntax(None)));
        assert!(!endpoint_image_kind(&structural, &syntax(Some(string))));
        assert!(endpoint_image_kind(&inert, &syntax(Some(TheoryLiteralCarrierV1::Bytes))));
        assert!(!endpoint_image_kind(&inert, &syntax(None)));
    }
}
