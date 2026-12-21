//! Installation of complete host profiles (profile ABI 3).
//!
//! A complete record is data. Only a live table handle that is bound to an
//! independently compiled provider conveys authority. The provider supplies
//! the record and every artifact that the record names. Installation compares
//! each of them with the record before it takes the write lock, and it checks
//! the provider again under the lock.

use super::*;
use crate::{
    HostCompleteCodecIdentityV3, ProjectionHostCompleteProfileRecordV3,
    SemanticMachineAdmissionLimits, SemanticMachineImageV1, SemanticSignatureV1,
    PARSER_IMAGE_ABI_V1,
};

/// Implemented by trusted node code for one language version, not by a Theory
/// or Module source value. Each method returns compiled data of that
/// implementation. `compiled_record` is emitted with the executable codec from
/// a checked language definition.
pub trait ProjectionHostCompleteCodecProviderV3: Send + Sync {
    /// The canonical bytes of the compiled record.
    fn compiled_record(&self) -> &[u8];
    /// The language version of the compiled codec.
    fn language_version(&self) -> &str;
    /// The checked grammar of the language.
    fn grammar(&self) -> &GrammarCoreV1;
    /// The parser image ABI of the language.
    fn parser_abi(&self) -> u16;
    /// The complete semantic signature of the language.
    fn semantic_signature(&self) -> &SemanticSignatureV1;
    /// The machine image of the language.
    fn machine_image(&self) -> &SemanticMachineImageV1;
    /// The identity of the executable codec.
    fn codec_identity(&self) -> &HostCompleteCodecIdentityV3;
    fn capability_manifest(&self, key: &RuntimeCapabilityKey) -> Option<RuntimeCapabilityManifest>;
}

/// The rights of a complete binding: exactly bridging and reflection.
fn complete_profile_rights() -> LanguageRights {
    LanguageRights::from_rights([LanguageRight::Bridge, LanguageRight::ReflectAst])
}

/// A complete binding: its record and provider beside the entry core that the
/// V1, V2 and V3 entries share (manifest, ceiling, identity, epoch, seal and
/// revocation).
pub(in crate::installed) struct CompleteHostProfileEntryV3 {
    record: Arc<ProjectionHostCompleteProfileRecordV3>,
    provider: Arc<dyn ProjectionHostCompleteCodecProviderV3>,
    pub(super) core: HostProfileEntryCore,
}

impl CompleteHostProfileEntryV3 {
    pub(in crate::installed) fn authorizes(
        &self,
        registry_id: u64,
        handle: &InstalledHostProfileHandle,
        right: LanguageRight,
    ) -> bool {
        self.core.admits(registry_id, handle, right) && self.provider_agrees()
    }

    /// The provider still compiles this record, this codec and this manifest.
    fn provider_agrees(&self) -> bool {
        self.record
            .canonical_bytes()
            .is_ok_and(|bytes| self.provider.compiled_record() == bytes)
            && *self.provider.codec_identity() == self.record.payload.codec
            && self.provider.capability_manifest(&self.core.manifest.key)
                == Some(self.core.manifest.clone())
    }
}

/// A snapshot of a live complete binding. Authorize the handle again
/// immediately before a result is published: a revocation can follow the
/// snapshot.
#[derive(Clone, Debug)]
pub struct InstalledCompleteHostProfileSnapshotV3 {
    record: Arc<ProjectionHostCompleteProfileRecordV3>,
    manifest: RuntimeCapabilityManifest,
}

impl InstalledCompleteHostProfileSnapshotV3 {
    pub fn record(&self) -> &ProjectionHostCompleteProfileRecordV3 {
        &self.record
    }

    pub fn manifest(&self) -> &RuntimeCapabilityManifest {
        &self.manifest
    }

    pub fn raw_signature(
        &self,
    ) -> Result<ProjectionHostSignatureV1, ProjectionHostCompleteProfileErrorV3> {
        self.record.raw_signature()
    }
}

/// True when a live profile of `language`, of any ABI, has another fingerprint
/// than `fingerprint`.
fn live_profile_of_another_fingerprint(
    state: &InstalledState,
    language: &str,
    fingerprint: [u8; 32],
) -> bool {
    state
        .host_profiles
        .values()
        .any(|entry| !entry.core.revoked && entry.record.payload.language_name == language)
        || state
            .compound_host_profiles
            .values()
            .any(|entry| !entry.core.revoked && entry.record.payload.language_name == language)
        || state
            .complete_host_profiles
            .iter()
            .any(|(existing, entry)| {
                *existing != fingerprint
                    && !entry.core.revoked
                    && entry.record.payload.language == language
            })
}

impl InstalledLanguageTable {
    /// Bind a complete host profile. The granted rights are exactly `Bridge`
    /// and `ReflectAst`. Before the write lock, the record must be canonical,
    /// and its version, grammar, parser ABI, provider epoch, codec, semantic
    /// signature, machine image and capability manifest must equal those of
    /// the provider. Under the lock, no other live profile of the language may
    /// exist, of any ABI, and the provider must be unchanged. A second install
    /// of the same record with the same provider returns the live grant.
    pub fn install_complete_host_profile_v3(
        &self,
        provider: Arc<dyn ProjectionHostCompleteCodecProviderV3>,
        granted_rights: LanguageRights,
        provider_epoch: u64,
    ) -> Result<InstalledHostProfileGrant, HostProfileInstallError> {
        use HostProfileInstallError as Error;
        if granted_rights != complete_profile_rights() {
            return Err(Error::InvalidRights);
        }
        let record_bytes = provider.compiled_record().to_vec();
        let record = ProjectionHostCompleteProfileRecordV3::decode_canonical(&record_bytes)
            .map_err(Error::InvalidCompleteRecord)?;
        let payload = &record.payload;
        if payload.version != provider.language_version() {
            return Err(Error::WrongVersion);
        }
        let grammar = provider.grammar();
        let grammar_matches = grammar
            .fingerprint()
            .is_ok_and(|fingerprint| fingerprint == payload.grammar_fingerprint)
            && grammar.name == payload.language
            && grammar.categories.len() == payload.categories.len()
            && grammar
                .categories
                .iter()
                .zip(&payload.categories)
                .all(|(category, route)| {
                    category.id == route.category && category.name == route.name
                });
        if !grammar_matches {
            return Err(Error::WrongGrammar);
        }
        if payload.parser_abi != provider.parser_abi() || payload.parser_abi != PARSER_IMAGE_ABI_V1
        {
            return Err(Error::WrongParserAbi);
        }
        if payload.codec.provider_epoch != provider_epoch {
            return Err(Error::WrongProviderEpoch);
        }
        if payload.codec != *provider.codec_identity() {
            return Err(Error::WrongCodec);
        }
        // A V3 codec is built-in only, so the signature needs no external codec.
        let bindings = RuntimeCapabilityBindings::default();
        let signature = provider.semantic_signature();
        let signature_matches = signature.validate(grammar, &bindings).is_ok()
            && signature.abi == payload.semantic_signature_abi
            && signature
                .fingerprint()
                .is_ok_and(|fingerprint| fingerprint == payload.semantic_signature_fingerprint)
            && signature.atom_schemas == payload.atom_schemas
            && signature.operators.len() == payload.operators.len()
            && signature
                .operators
                .iter()
                .zip(&payload.operators)
                .all(|(declaration, route)| *declaration == route.declaration);
        if !signature_matches {
            return Err(Error::WrongSemanticSignature);
        }
        let machine = provider.machine_image();
        let machine_matches = machine.abi == payload.machine_abi
            && machine
                .fingerprint(
                    signature,
                    grammar,
                    &bindings,
                    SemanticMachineAdmissionLimits::default(),
                )
                .is_ok_and(|fingerprint| fingerprint == payload.machine_fingerprint);
        if !machine_matches {
            return Err(Error::WrongMachineImage);
        }
        let manifest = bind_structural_codec_manifest(
            payload.grammar_fingerprint,
            &payload.codec.provider_abi,
            payload.codec.executable_commitment,
            |requested| provider.capability_manifest(requested),
        )?;

        let fingerprint = record.claimed_digests.profile_fingerprint;
        let mut state = self.state.write().map_err(|_| Error::Poisoned)?;
        if state.host_profiles.contains_key(&fingerprint)
            || state.compound_host_profiles.contains_key(&fingerprint)
        {
            return Err(Error::ConflictingVersion);
        }
        // Check the provider again at publication, so a provider that changed
        // while validation was in flight cannot publish a stale binding.
        if provider.compiled_record() != record_bytes.as_slice()
            || payload.codec != *provider.codec_identity()
            || provider.capability_manifest(&manifest.key) != Some(manifest.clone())
        {
            return Err(Error::ProviderChanged);
        }
        // A live binding owns its language, whatever its ABI.
        if live_profile_of_another_fingerprint(&state, &payload.language, fingerprint) {
            return Err(Error::ConflictingVersion);
        }
        if let Some(existing) = state.complete_host_profiles.get(&fingerprint) {
            if !existing.core.revoked {
                if *existing.record != record
                    || existing.core.manifest != manifest
                    || existing.core.ceiling != granted_rights
                    || !Arc::ptr_eq(&existing.provider, &provider)
                {
                    return Err(Error::ConflictingVersion);
                }
                return Ok(existing.core.grant(self.registry_id, fingerprint));
            }
        }
        let previous_epoch = state
            .complete_host_profiles
            .get(&fingerprint)
            .map(|old| old.core.epoch);
        let core = HostProfileEntryCore::publish(
            previous_epoch,
            &mut state.next_entry_id,
            manifest,
            granted_rights,
        )?;
        let entry = CompleteHostProfileEntryV3 { record: Arc::new(record), provider, core };
        let grant = entry.core.grant(self.registry_id, fingerprint);
        state.complete_host_profiles.insert(fingerprint, entry);
        Ok(grant)
    }

    /// Return a snapshot only for a live, sealed, sufficiently authorized
    /// handle of a complete binding whose provider is unchanged. Authorize
    /// again immediately before a result is published.
    pub fn authorize_complete_host_profile_v3(
        &self,
        handle: &InstalledHostProfileHandle,
        required: &[LanguageRight],
    ) -> Result<InstalledCompleteHostProfileSnapshotV3, HostProfileAccessError> {
        let state = self
            .state
            .read()
            .map_err(|_| HostProfileAccessError::Poisoned)?;
        if state.host_profiles.contains_key(&handle.fingerprint)
            || state
                .compound_host_profiles
                .contains_key(&handle.fingerprint)
        {
            return Err(HostProfileAccessError::WrongProfileVersion);
        }
        let entry = self.valid_complete_host_profile_entry_v3(&state, handle, required)?;
        Ok(InstalledCompleteHostProfileSnapshotV3 {
            record: Arc::clone(&entry.record),
            manifest: entry.core.manifest.clone(),
        })
    }

    /// True when `handle` names a complete binding of this table, live or
    /// revoked. Projection compilation uses it to choose the complete path;
    /// the authorization that follows checks the handle itself.
    pub(in crate::installed) fn holds_complete_host_profile(
        &self,
        handle: &InstalledHostProfileHandle,
    ) -> Result<bool, HostProfileAccessError> {
        let state = self
            .state
            .read()
            .map_err(|_| HostProfileAccessError::Poisoned)?;
        Ok(state
            .complete_host_profiles
            .contains_key(&handle.fingerprint))
    }

    pub(super) fn valid_complete_host_profile_entry_v3<'a>(
        &self,
        state: &'a InstalledState,
        handle: &InstalledHostProfileHandle,
        required: &[LanguageRight],
    ) -> Result<&'a CompleteHostProfileEntryV3, HostProfileAccessError> {
        let entry = state
            .complete_host_profiles
            .get(&handle.fingerprint)
            .ok_or(HostProfileAccessError::UnknownHandle)?;
        entry
            .core
            .check_handle(self.registry_id, handle, required)?;
        if !entry.provider_agrees() {
            return Err(HostProfileAccessError::ProviderChanged);
        }
        Ok(entry)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host_complete_profile::tests::{fixture_codec, fixture_payload};
    use crate::{
        Carrier, Category, MachineFieldProjectionV1, MachineOperatorTemplateV1,
        ProjectionHostCodecProfileV1, ProjectionHostCoverageV1, ProjectionHostProfilePayloadV1,
        RuntimeLogicalCost, TheoryLiteralCarrierV1, TheorySortKindV1, TheorySortV1,
        PROJECTION_HOST_CODEC_ABI_V1, PROJECTION_HOST_PROFILE_ABI_V1,
    };

    /// The provider epoch of the fixture codec.
    const EPOCH: u64 = 4;

    struct TestProvider {
        record: Vec<u8>,
        version: String,
        grammar: GrammarCoreV1,
        signature: SemanticSignatureV1,
        machine: SemanticMachineImageV1,
        codec: HostCompleteCodecIdentityV3,
        manifest: Mutex<Option<RuntimeCapabilityManifest>>,
    }

    impl ProjectionHostCompleteCodecProviderV3 for TestProvider {
        fn compiled_record(&self) -> &[u8] {
            &self.record
        }

        fn language_version(&self) -> &str {
            &self.version
        }

        fn grammar(&self) -> &GrammarCoreV1 {
            &self.grammar
        }

        fn parser_abi(&self) -> u16 {
            PARSER_IMAGE_ABI_V1
        }

        fn semantic_signature(&self) -> &SemanticSignatureV1 {
            &self.signature
        }

        fn machine_image(&self) -> &SemanticMachineImageV1 {
            &self.machine
        }

        fn codec_identity(&self) -> &HostCompleteCodecIdentityV3 {
            &self.codec
        }

        fn capability_manifest(
            &self,
            key: &RuntimeCapabilityKey,
        ) -> Option<RuntimeCapabilityManifest> {
            self.manifest
                .lock()
                .expect("manifest lock")
                .as_ref()
                .filter(|manifest| &manifest.key == key)
                .cloned()
        }
    }

    /// A provider that compiles the record of the inert-edge fixture.
    fn provider() -> TestProvider {
        let (grammar, signature, machine) = crate::semantic_machine::withheld_tests::fixture();
        let record =
            ProjectionHostCompleteProfileRecordV3::new(fixture_payload()).expect("fixture record");
        let codec = fixture_codec();
        assert_eq!(codec.provider_epoch, EPOCH);
        let manifest = RuntimeCapabilityManifest {
            key: RuntimeCapabilityKey::structural_codec(
                record.payload.grammar_fingerprint,
                codec.provider_abi.clone(),
            ),
            code_commitment: codec.executable_commitment,
            abi: codec.provider_abi.clone(),
            effects: [RuntimeEffect::Reflect].into(),
            cost: RuntimeLogicalCost::default(),
        };
        TestProvider {
            record: record.canonical_bytes().expect("canonical fixture record"),
            version: record.payload.version.clone(),
            grammar,
            signature,
            machine,
            codec,
            manifest: Mutex::new(Some(manifest)),
        }
    }

    fn install(
        table: &InstalledLanguageTable,
        provider: TestProvider,
    ) -> Result<InstalledHostProfileGrant, HostProfileInstallError> {
        table.install_complete_host_profile_v3(Arc::new(provider), complete_profile_rights(), EPOCH)
    }

    /// A scalar (V1) provider of `language`.
    struct ScalarProvider {
        record: Vec<u8>,
        manifest: RuntimeCapabilityManifest,
        descriptor: Vec<u8>,
    }

    impl ProjectionHostCodecProvider for ScalarProvider {
        fn compiled_record(&self) -> &[u8] {
            &self.record
        }

        fn capability_manifest(
            &self,
            key: &RuntimeCapabilityKey,
        ) -> Option<RuntimeCapabilityManifest> {
            Some(self.manifest.clone()).filter(|manifest| &manifest.key == key)
        }

        fn admits_exact_descriptor(&self, descriptor: &[u8]) -> bool {
            descriptor == self.descriptor
        }
    }

    fn scalar_provider(language: &str) -> Arc<ScalarProvider> {
        let record = ProjectionHostProfileRecordV1::new(ProjectionHostProfilePayloadV1 {
            profile_abi: PROJECTION_HOST_PROFILE_ABI_V1,
            language_name: language.into(),
            language_version: "1.0.0".into(),
            definition_fingerprint: "checked-fixture".into(),
            grammar_fingerprint: [3; 32],
            coverage: ProjectionHostCoverageV1::ExactFragment,
            sorts: vec![TheorySortV1 {
                name: "Bool".into(),
                kind: TheorySortKindV1::Syntax {
                    literal: Some(TheoryLiteralCarrierV1::Boolean),
                },
            }],
            constructors: Vec::new(),
            codec: ProjectionHostCodecProfileV1 {
                codec_abi: PROJECTION_HOST_CODEC_ABI_V1,
                provider_abi: "checked-provider/1".into(),
                implementation_commitment: [4; 32],
                descriptor: vec![1, 2, 3],
            },
        })
        .expect("scalar record");
        let manifest = RuntimeCapabilityManifest {
            key: RuntimeCapabilityKey::structural_codec(
                record.payload.grammar_fingerprint,
                record.payload.codec.provider_abi.clone(),
            ),
            code_commitment: record.payload.codec.implementation_commitment,
            abi: record.payload.codec.provider_abi.clone(),
            effects: [RuntimeEffect::Reflect].into(),
            cost: RuntimeLogicalCost::default(),
        };
        Arc::new(ScalarProvider {
            record: record.canonical_bytes().expect("canonical scalar record"),
            manifest,
            descriptor: record.payload.codec.descriptor.clone(),
        })
    }

    #[test]
    fn a_complete_binding_installs_authorizes_and_revokes() {
        let table = super::super::super::tests::runtime_test_table();
        let provider: Arc<dyn ProjectionHostCompleteCodecProviderV3> = Arc::new(provider());
        let grant = table
            .install_complete_host_profile_v3(
                Arc::clone(&provider),
                complete_profile_rights(),
                EPOCH,
            )
            .expect("complete install");
        let snapshot = table
            .authorize_complete_host_profile_v3(&grant.handle, &[LanguageRight::Bridge])
            .expect("authorized snapshot");
        assert_eq!(snapshot.record().payload, fixture_payload());
        assert_eq!(
            snapshot.raw_signature().expect("raw host signature"),
            fixture_payload().signature
        );
        // The scalar and compound paths do not know the handle.
        assert_eq!(
            table
                .authorize_host_profile(&grant.handle, &[LanguageRight::Bridge])
                .err(),
            Some(HostProfileAccessError::UnknownHandle)
        );
        assert_eq!(
            table
                .authorize_compound_host_profile_v2(&grant.handle, &[LanguageRight::Bridge])
                .err(),
            Some(HostProfileAccessError::UnknownHandle)
        );
        assert!(table
            .holds_complete_host_profile(&grant.handle)
            .expect("table state"));
        // The same record and provider return the live grant again.
        let again = table
            .install_complete_host_profile_v3(
                Arc::clone(&provider),
                complete_profile_rights(),
                EPOCH,
            )
            .expect("repeated install");
        assert_eq!(again.handle, grant.handle);

        // Publication checks the guest and the complete binding together.
        let guest = super::super::super::tests::install(
            &table,
            LanguageRights::from_rights([LanguageRight::ReflectAst]),
        );
        let mut commits = 0;
        table
            .with_authorized_language_and_host(
                &guest.handle,
                &[LanguageRight::ReflectAst],
                &grant.handle,
                &[LanguageRight::Bridge],
                || commits += 1,
            )
            .expect("publication");
        assert_eq!(commits, 1);

        table
            .revoke_host_profile(grant.revocation)
            .expect("revocation");
        assert_eq!(
            table
                .authorize_complete_host_profile_v3(&grant.handle, &[LanguageRight::Bridge])
                .err(),
            Some(HostProfileAccessError::Revoked)
        );
        assert_eq!(
            table.with_authorized_language_and_host(
                &guest.handle,
                &[LanguageRight::ReflectAst],
                &grant.handle,
                &[LanguageRight::Bridge],
                || commits += 1,
            ),
            Err(LanguageAndHostAccessError::Host(HostProfileAccessError::Revoked))
        );
        assert_eq!(commits, 1);
        assert_eq!(
            table.revoke_host_profile(again.revocation),
            Err(HostProfileAccessError::Revoked)
        );

        // An install after revocation starts a new epoch: the old handle is stale.
        let renewed = table
            .install_complete_host_profile_v3(
                Arc::clone(&provider),
                complete_profile_rights(),
                EPOCH,
            )
            .expect("install after revocation");
        assert_ne!(renewed.handle, grant.handle);
        assert_eq!(
            table
                .authorize_complete_host_profile_v3(&grant.handle, &[LanguageRight::Bridge])
                .err(),
            Some(HostProfileAccessError::UnknownHandle)
        );
        assert!(table
            .authorize_complete_host_profile_v3(&renewed.handle, &[LanguageRight::Bridge])
            .is_ok());
    }

    #[test]
    fn install_requires_exactly_the_bridge_and_reflection_rights() {
        let table = super::super::super::tests::runtime_test_table();
        for rights in [
            LanguageRights::none(),
            LanguageRights::from_rights([LanguageRight::Bridge]),
            LanguageRights::from_rights([
                LanguageRight::Bridge,
                LanguageRight::ReflectAst,
                LanguageRight::Parse,
            ]),
        ] {
            assert_eq!(
                table
                    .install_complete_host_profile_v3(Arc::new(provider()), rights, EPOCH)
                    .err(),
                Some(HostProfileInstallError::InvalidRights)
            );
        }
    }

    #[test]
    fn install_compares_every_identity_field_with_the_provider() {
        use HostProfileInstallError as Error;
        let table = super::super::super::tests::runtime_test_table();
        let refused = |change: fn(&mut TestProvider), epoch: u64| {
            let mut changed = provider();
            change(&mut changed);
            table
                .install_complete_host_profile_v3(
                    Arc::new(changed),
                    complete_profile_rights(),
                    epoch,
                )
                .err()
        };
        assert_eq!(
            refused(|provider| provider.record.push(0), EPOCH),
            Some(Error::InvalidCompleteRecord(
                ProjectionHostCompleteProfileErrorV3::NoncanonicalEncoding
            ))
        );
        assert_eq!(
            refused(|provider| provider.version.push_str("-next"), EPOCH),
            Some(Error::WrongVersion)
        );
        assert_eq!(
            refused(|provider| provider.grammar.name.push('!'), EPOCH),
            Some(Error::WrongGrammar)
        );
        assert_eq!(refused(|_| {}, EPOCH + 1), Some(Error::WrongProviderEpoch));
        assert_eq!(
            refused(|provider| provider.codec.inert_par_codec_abi.push('!'), EPOCH),
            Some(Error::WrongCodec)
        );
        assert_eq!(
            refused(|provider| provider.signature.operators[0].stable_discriminant = 8, EPOCH),
            Some(Error::WrongSemanticSignature)
        );
        assert_eq!(
            refused(
                |provider| {
                    provider.machine.operators[0].fields[0] = MachineFieldProjectionV1::Unit {
                        leaf: MachineOperatorTemplateV1 {
                            stable_discriminant: 112,
                            fixed_payload_segments: Vec::new(),
                            label: "withheld-112".into(),
                        },
                    };
                },
                EPOCH
            ),
            Some(Error::WrongMachineImage)
        );
        assert_eq!(
            refused(
                |provider| {
                    let mut manifest = provider.manifest.lock().expect("manifest lock");
                    if let Some(manifest) = manifest.as_mut() {
                        manifest.code_commitment[0] ^= 1;
                    }
                },
                EPOCH
            ),
            Some(Error::ManifestMismatch)
        );
        let key = RuntimeCapabilityKey::structural_codec(
            fixture_payload().grammar_fingerprint,
            fixture_codec().provider_abi,
        );
        assert_eq!(
            refused(|provider| *provider.manifest.lock().expect("manifest lock") = None, EPOCH),
            Some(Error::Capability(RuntimeCapabilityError::Missing(Box::new(key))))
        );
    }

    /// A provider of the next version of the fixture language.
    fn next_version_provider() -> TestProvider {
        let mut provider = provider();
        let mut payload = fixture_payload();
        payload.version = "2.0.0".into();
        let record = ProjectionHostCompleteProfileRecordV3::new(
            payload
                .with_derived_signature()
                .expect("derived host signature"),
        )
        .expect("next version record");
        provider.record = record
            .canonical_bytes()
            .expect("canonical next version record");
        provider.version = record.payload.version.clone();
        provider
    }

    #[test]
    fn a_complete_install_refuses_a_live_binding_of_its_language() {
        let table = super::super::super::tests::runtime_test_table();
        let bridge = complete_profile_rights();
        let scalar = scalar_provider("Withheld");
        let bytes = scalar.record.clone();
        let live_scalar = table
            .install_host_profile(&bytes, scalar, bridge.clone())
            .expect("scalar install");
        assert_eq!(
            install(&table, provider()).err(),
            Some(HostProfileInstallError::ConflictingVersion)
        );
        // A live profile of another language does not conflict.
        let other = scalar_provider("Other");
        let bytes = other.record.clone();
        table
            .install_host_profile(&bytes, other, bridge)
            .expect("a scalar profile of another language");
        table
            .revoke_host_profile(live_scalar.revocation)
            .expect("scalar revocation");
        let complete =
            install(&table, provider()).expect("a complete install after the scalar revocation");
        // Another complete record of the language waits for the revocation.
        assert_eq!(
            install(&table, next_version_provider()).err(),
            Some(HostProfileInstallError::ConflictingVersion)
        );
        table
            .revoke_host_profile(complete.revocation)
            .expect("complete revocation");
        install(&table, next_version_provider()).expect("the next version after the revocation");
    }

    #[test]
    fn authorization_checks_rights_and_the_provider_again() {
        let table = super::super::super::tests::runtime_test_table();
        let provider = Arc::new(provider());
        let grant = table
            .install_complete_host_profile_v3(provider.clone(), complete_profile_rights(), EPOCH)
            .expect("complete install");
        let reflect_only = grant
            .handle
            .attenuate(&LanguageRights::from_rights([LanguageRight::ReflectAst]));
        assert_eq!(
            table
                .authorize_complete_host_profile_v3(&reflect_only, &[LanguageRight::Bridge])
                .err(),
            Some(HostProfileAccessError::InsufficientRights)
        );
        assert!(table
            .authorize_complete_host_profile_v3(&reflect_only, &[LanguageRight::ReflectAst])
            .is_ok());
        *provider.manifest.lock().expect("manifest lock") = None;
        assert_eq!(
            table
                .authorize_complete_host_profile_v3(&grant.handle, &[LanguageRight::Bridge])
                .err(),
            Some(HostProfileAccessError::ProviderChanged)
        );
    }

    struct NoParse;

    impl StaticParserAdapter for NoParse {
        fn parse(
            &self,
            _source: &str,
            _category: Option<CategoryId>,
            _host: &dyn RuntimeHost,
            _policy: RuntimePolicy,
        ) -> Result<Vec<WeightedParse>, RuntimeError> {
            Ok(Vec::new())
        }
    }

    #[test]
    fn a_static_language_install_creates_no_host_binding() {
        let table = InstalledLanguageTable::new();
        let mut core = GrammarCoreV1::new("Withheld");
        core.categories.push(Category {
            id: CategoryId(0),
            name: "Term".into(),
            carrier: Carrier::Dynamic,
            primary: true,
            admits_variables: false,
            scalar: None,
        });
        let language = table
            .install_static(
                core,
                Arc::new(NoParse),
                "typed-test/1",
                LanguageRights::from_rights([LanguageRight::Parse]),
                "compile-time/1",
                "unicode-test/1",
                "caps/1",
                [0; 32],
            )
            .expect("static install");
        assert!(table
            .parse(
                &language.handle,
                "anything",
                None,
                &crate::DefaultRuntimeHost,
                RuntimePolicy::default(),
            )
            .expect("parse through the static adapter")
            .is_empty());
        {
            let state = table.state.read().expect("installed state");
            assert!(state.host_profiles.is_empty());
            assert!(state.compound_host_profiles.is_empty());
            assert!(state.complete_host_profiles.is_empty());
        }
        // A host binding needs its own provider install beside the language.
        let complete = install(&table, provider()).expect("complete install");
        assert!(table
            .authorize_complete_host_profile_v3(&complete.handle, &[LanguageRight::Bridge])
            .is_ok());
    }
}
