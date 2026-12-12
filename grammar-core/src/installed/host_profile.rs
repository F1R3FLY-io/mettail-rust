//! Sealed admission of checked host profiles into the existing installation
//! table. Profile bytes and fingerprints are data; only a live table handle
//! bound to an independently compiled provider conveys authority.

use super::*;
use crate::{
    ProjectionHostCompleteProfileErrorV3, ProjectionHostCompoundCodecDescriptorV2,
    ProjectionHostCompoundProfileErrorV2, ProjectionHostCompoundProfileRecordV2,
    ProjectionHostProfileErrorV1, ProjectionHostProfileRecordV1, ProjectionHostSignatureV1,
    RuntimeCapabilityKey, RuntimeCapabilityManifest, RuntimeCapabilityRequirement,
};

mod complete;
pub use complete::*;

/// Implemented by trusted node code, not by a Theory/Module source value.
/// The implementation must reject descriptors for which its executable codec
/// is not exact. `compiled_record` is emitted with that implementation from a
/// checked language definition; merely supplying matching source bytes is not
/// sufficient to implement this trait in a Rholang application.
pub trait ProjectionHostCodecProvider: Send + Sync {
    fn compiled_record(&self) -> &[u8];
    fn capability_manifest(&self, key: &RuntimeCapabilityKey) -> Option<RuntimeCapabilityManifest>;
    fn admits_exact_descriptor(&self, descriptor: &[u8]) -> bool;
}

/// Independently compiled V2 route implementation. A generated compound
/// descriptor is only candidate data until this trusted provider checks every
/// selected category/operator ID, tag, origin, and field schema it accepts.
pub trait ProjectionHostCompoundCodecProviderV2: Send + Sync {
    fn compiled_record(&self) -> &[u8];
    fn capability_manifest(&self, key: &RuntimeCapabilityKey) -> Option<RuntimeCapabilityManifest>;
    fn admits_exact_descriptor(&self, descriptor: &ProjectionHostCompoundCodecDescriptorV2)
        -> bool;
}

#[derive(Clone)]
pub struct InstalledHostProfileHandle {
    registry_id: u64,
    entry_id: u64,
    epoch: u64,
    fingerprint: [u8; 32],
    rights: LanguageRights,
    seal: Arc<HandleSeal>,
}

impl InstalledHostProfileHandle {
    pub fn fingerprint(&self) -> [u8; 32] {
        self.fingerprint
    }

    pub fn rights(&self) -> &LanguageRights {
        &self.rights
    }

    pub fn attenuate(&self, requested: &LanguageRights) -> Self {
        let mut reduced = self.clone();
        reduced.rights = self.rights.attenuate(requested);
        reduced
    }
}

impl fmt::Debug for InstalledHostProfileHandle {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("InstalledHostProfileHandle")
            .field("fingerprint", &self.fingerprint)
            .field("rights", &self.rights)
            .finish_non_exhaustive()
    }
}

impl PartialEq for InstalledHostProfileHandle {
    fn eq(&self, other: &Self) -> bool {
        self.registry_id == other.registry_id
            && self.entry_id == other.entry_id
            && self.epoch == other.epoch
            && self.fingerprint == other.fingerprint
            && self.rights == other.rights
            && Arc::ptr_eq(&self.seal, &other.seal)
    }
}

impl Eq for InstalledHostProfileHandle {}

pub struct HostProfileRevocationAuthority {
    registry_id: u64,
    entry_id: u64,
    fingerprint: [u8; 32],
    seal: Arc<HandleSeal>,
}

impl fmt::Debug for HostProfileRevocationAuthority {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("HostProfileRevocationAuthority")
            .field("fingerprint", &self.fingerprint)
            .finish_non_exhaustive()
    }
}

#[derive(Debug)]
pub struct InstalledHostProfileGrant {
    pub handle: InstalledHostProfileHandle,
    pub revocation: HostProfileRevocationAuthority,
}

#[derive(Clone, Debug)]
pub struct InstalledHostProfileSnapshot {
    record: Arc<ProjectionHostProfileRecordV1>,
    manifest: RuntimeCapabilityManifest,
}

#[derive(Clone, Debug)]
pub struct InstalledCompoundHostProfileSnapshotV2 {
    record: Arc<ProjectionHostCompoundProfileRecordV2>,
    manifest: RuntimeCapabilityManifest,
}

impl InstalledCompoundHostProfileSnapshotV2 {
    pub fn record(&self) -> &ProjectionHostCompoundProfileRecordV2 {
        &self.record
    }

    pub fn manifest(&self) -> &RuntimeCapabilityManifest {
        &self.manifest
    }

    pub fn raw_signature(
        &self,
    ) -> Result<ProjectionHostSignatureV1, ProjectionHostCompoundProfileErrorV2> {
        self.record.payload.raw_signature()
    }
}

impl InstalledHostProfileSnapshot {
    pub fn record(&self) -> &ProjectionHostProfileRecordV1 {
        &self.record
    }

    pub fn manifest(&self) -> &RuntimeCapabilityManifest {
        &self.manifest
    }

    pub fn raw_signature(&self) -> Result<ProjectionHostSignatureV1, ProjectionHostProfileErrorV1> {
        self.record.payload.raw_signature()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HostProfileInstallError {
    InvalidRecord(ProjectionHostProfileErrorV1),
    InvalidCompoundRecord(ProjectionHostCompoundProfileErrorV2),
    ProviderRecordMismatch,
    ProviderCodecRefused,
    Capability(RuntimeCapabilityError),
    ManifestMismatch,
    ProviderChanged,
    InvalidRights,
    ConflictingVersion,
    IdentifierExhausted,
    Poisoned,
    /// The complete (V3) record is not canonical or not valid.
    InvalidCompleteRecord(ProjectionHostCompleteProfileErrorV3),
    /// The V3 record names another language version than the provider.
    WrongVersion,
    /// The V3 record names another grammar, language or category roster than
    /// the provider grammar.
    WrongGrammar,
    /// The V3 record names another parser ABI than the provider or the current
    /// parser image ABI.
    WrongParserAbi,
    /// The V3 record was compiled for another provider epoch.
    WrongProviderEpoch,
    /// The V3 codec identity differs from the provider codec identity.
    WrongCodec,
    /// The V3 record does not describe the provider semantic signature.
    WrongSemanticSignature,
    /// The V3 record does not describe the provider machine image.
    WrongMachineImage,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HostProfileAccessError {
    UnknownHandle,
    WrongProfileVersion,
    Revoked,
    InsufficientRights,
    ProviderChanged,
    Poisoned,
}

/// A display publication depends on both an installed guest and the selected
/// host codec. These are checked under the same registry read guard, so either
/// revocation prevents publication without a time-of-check/time-of-use gap.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LanguageAndHostAccessError {
    Language(LanguageAccessError),
    Host(HostProfileAccessError),
}

/// The state that every installed host-profile entry has, whatever its profile
/// ABI: the bound structural-codec manifest, the rights ceiling, the entry
/// identity, the epoch, the seal and the revocation flag. The V1, V2 and V3
/// entries keep their own record and provider beside it, so the handle checks,
/// the grant, the revocation and the publication of a new entry have one
/// implementation.
struct HostProfileEntryCore {
    manifest: RuntimeCapabilityManifest,
    ceiling: LanguageRights,
    entry_id: u64,
    epoch: u64,
    seal: Arc<HandleSeal>,
    revoked: bool,
}

impl HostProfileEntryCore {
    /// A new live entry at the next epoch after `previous_epoch` (1 for a new
    /// fingerprint), with the next entry id of the table and a new seal. An
    /// exhausted identifier changes nothing.
    fn publish(
        previous_epoch: Option<u64>,
        next_entry_id: &mut u64,
        manifest: RuntimeCapabilityManifest,
        ceiling: LanguageRights,
    ) -> Result<Self, HostProfileInstallError> {
        let epoch = previous_epoch.map_or(Ok(1u64), |epoch| {
            epoch
                .checked_add(1)
                .ok_or(HostProfileInstallError::IdentifierExhausted)
        })?;
        let entry_id = *next_entry_id;
        *next_entry_id = next_entry_id
            .checked_add(1)
            .ok_or(HostProfileInstallError::IdentifierExhausted)?;
        Ok(Self {
            manifest,
            ceiling,
            entry_id,
            epoch,
            seal: Arc::new(HandleSeal),
            revoked: false,
        })
    }

    /// The checks of `authorizes` that do not read the provider.
    fn admits(
        &self,
        registry_id: u64,
        handle: &InstalledHostProfileHandle,
        right: LanguageRight,
    ) -> bool {
        !self.revoked
            && handle.registry_id == registry_id
            && handle.entry_id == self.entry_id
            && handle.epoch == self.epoch
            && Arc::ptr_eq(&handle.seal, &self.seal)
            && handle.rights.is_subset_of(&self.ceiling)
            && handle.rights.contains(right)
    }

    /// The checks of an authorization before its provider check, in order:
    /// the handle names this entry of this table (`UnknownHandle`), the entry
    /// is live (`Revoked`), and the handle rights are within the ceiling and
    /// contain every required right (`InsufficientRights`).
    fn check_handle(
        &self,
        registry_id: u64,
        handle: &InstalledHostProfileHandle,
        required: &[LanguageRight],
    ) -> Result<(), HostProfileAccessError> {
        if handle.registry_id != registry_id
            || handle.entry_id != self.entry_id
            || handle.epoch != self.epoch
            || !Arc::ptr_eq(&handle.seal, &self.seal)
        {
            return Err(HostProfileAccessError::UnknownHandle);
        }
        if self.revoked {
            return Err(HostProfileAccessError::Revoked);
        }
        if !handle.rights.is_subset_of(&self.ceiling)
            || required.iter().any(|right| !handle.rights.contains(*right))
        {
            return Err(HostProfileAccessError::InsufficientRights);
        }
        Ok(())
    }

    fn grant(&self, registry_id: u64, fingerprint: [u8; 32]) -> InstalledHostProfileGrant {
        InstalledHostProfileGrant {
            handle: InstalledHostProfileHandle {
                registry_id,
                entry_id: self.entry_id,
                epoch: self.epoch,
                fingerprint,
                rights: self.ceiling.clone(),
                seal: Arc::clone(&self.seal),
            },
            revocation: HostProfileRevocationAuthority {
                registry_id,
                entry_id: self.entry_id,
                fingerprint,
                seal: Arc::clone(&self.seal),
            },
        }
    }

    /// Revoke the entry that `authority` names. A second revocation is
    /// refused.
    fn revoke(
        &mut self,
        registry_id: u64,
        authority: &HostProfileRevocationAuthority,
    ) -> Result<(), HostProfileAccessError> {
        if authority.registry_id != registry_id
            || authority.entry_id != self.entry_id
            || !Arc::ptr_eq(&authority.seal, &self.seal)
        {
            return Err(HostProfileAccessError::UnknownHandle);
        }
        if self.revoked {
            return Err(HostProfileAccessError::Revoked);
        }
        self.revoked = true;
        Ok(())
    }
}

/// Bind the structural-codec capability `provider_abi` of the grammar
/// `grammar_fingerprint` through the provider, and require that the bound
/// manifest has that ABI and `code_commitment`. The V1, V2 and V3 installs
/// share this security check.
fn bind_structural_codec_manifest(
    grammar_fingerprint: [u8; 32],
    provider_abi: &str,
    code_commitment: [u8; 32],
    capability_manifest: impl FnMut(&RuntimeCapabilityKey) -> Option<RuntimeCapabilityManifest>,
) -> Result<RuntimeCapabilityManifest, HostProfileInstallError> {
    let key = RuntimeCapabilityKey::structural_codec(grammar_fingerprint, provider_abi);
    let requirement = RuntimeCapabilityRequirement {
        key: key.clone(),
        effect: RuntimeEffect::Reflect,
    };
    let bindings = RuntimeCapabilityBindings::bind(&[requirement], capability_manifest)
        .map_err(HostProfileInstallError::Capability)?;
    let manifest = bindings
        .get(&key)
        .cloned()
        .ok_or(HostProfileInstallError::ManifestMismatch)?;
    if manifest.abi != provider_abi || manifest.code_commitment != code_commitment {
        return Err(HostProfileInstallError::ManifestMismatch);
    }
    Ok(manifest)
}

pub(super) struct HostProfileEntry {
    pub(super) record: Arc<ProjectionHostProfileRecordV1>,
    provider: Arc<dyn ProjectionHostCodecProvider>,
    core: HostProfileEntryCore,
}

impl HostProfileEntry {
    pub(super) fn authorizes(
        &self,
        registry_id: u64,
        handle: &InstalledHostProfileHandle,
        right: LanguageRight,
    ) -> bool {
        self.core.admits(registry_id, handle, right)
            && self
                .record
                .canonical_bytes()
                .is_ok_and(|bytes| self.provider.compiled_record() == bytes)
            && self
                .provider
                .admits_exact_descriptor(&self.record.payload.codec.descriptor)
            && self.provider.capability_manifest(&self.core.manifest.key)
                == Some(self.core.manifest.clone())
    }
}

pub(super) struct CompoundHostProfileEntry {
    pub(super) record: Arc<ProjectionHostCompoundProfileRecordV2>,
    provider: Arc<dyn ProjectionHostCompoundCodecProviderV2>,
    core: HostProfileEntryCore,
}

impl CompoundHostProfileEntry {
    pub(super) fn authorizes(
        &self,
        registry_id: u64,
        handle: &InstalledHostProfileHandle,
        right: LanguageRight,
    ) -> bool {
        self.core.admits(registry_id, handle, right)
            && self
                .record
                .canonical_bytes()
                .is_ok_and(|bytes| self.provider.compiled_record() == bytes)
            && self
                .provider
                .admits_exact_descriptor(&self.record.payload.codec.descriptor)
            && self.provider.capability_manifest(&self.core.manifest.key)
                == Some(self.core.manifest.clone())
    }
}

impl InstalledLanguageTable {
    /// Verify data claims and compiled-provider evidence before entering the
    /// write lock. The final nominal-version conflict check and publication
    /// share the same lock as language installation.
    pub fn install_host_profile(
        &self,
        record_bytes: &[u8],
        provider: Arc<dyn ProjectionHostCodecProvider>,
        granted_rights: LanguageRights,
    ) -> Result<InstalledHostProfileGrant, HostProfileInstallError> {
        if !granted_rights
            .iter()
            .all(|right| matches!(right, LanguageRight::Bridge | LanguageRight::ReflectAst))
        {
            return Err(HostProfileInstallError::InvalidRights);
        }
        let record = ProjectionHostProfileRecordV1::decode_canonical(record_bytes)
            .map_err(HostProfileInstallError::InvalidRecord)?;
        let compiled = ProjectionHostProfileRecordV1::decode_canonical(provider.compiled_record())
            .map_err(HostProfileInstallError::InvalidRecord)?;
        if compiled != record {
            return Err(HostProfileInstallError::ProviderRecordMismatch);
        }
        if !provider.admits_exact_descriptor(&record.payload.codec.descriptor) {
            return Err(HostProfileInstallError::ProviderCodecRefused);
        }
        let manifest = bind_structural_codec_manifest(
            record.payload.grammar_fingerprint,
            &record.payload.codec.provider_abi,
            record.payload.codec.implementation_commitment,
            |requested| provider.capability_manifest(requested),
        )?;

        let fingerprint = record.claimed_digests.profile_fingerprint;
        let mut state = self
            .state
            .write()
            .map_err(|_| HostProfileInstallError::Poisoned)?;
        if state.compound_host_profiles.contains_key(&fingerprint) {
            return Err(HostProfileInstallError::ConflictingVersion);
        }
        // The capability binder already compares two provider snapshots. Also
        // recheck at publication, so a provider that changed while validation
        // was in flight cannot publish a stale binding.
        if provider.compiled_record() != record_bytes
            || !provider.admits_exact_descriptor(&record.payload.codec.descriptor)
            || provider.capability_manifest(&manifest.key) != Some(manifest.clone())
        {
            return Err(HostProfileInstallError::ProviderChanged);
        }
        if state
            .host_profiles
            .iter()
            .any(|(existing_fingerprint, existing)| {
                !existing.core.revoked
                    && *existing_fingerprint != fingerprint
                    && existing.record.payload.language_name == record.payload.language_name
                    && existing.record.payload.language_version == record.payload.language_version
            })
        {
            return Err(HostProfileInstallError::ConflictingVersion);
        }
        if let Some(existing) = state.host_profiles.get(&fingerprint) {
            if !existing.core.revoked {
                if *existing.record != record
                    || existing.core.manifest != manifest
                    || existing.core.ceiling != granted_rights
                    || !Arc::ptr_eq(&existing.provider, &provider)
                {
                    return Err(HostProfileInstallError::ConflictingVersion);
                }
                return Ok(existing.core.grant(self.registry_id, fingerprint));
            }
        }
        let previous_epoch = state
            .host_profiles
            .get(&fingerprint)
            .map(|old| old.core.epoch);
        let core = HostProfileEntryCore::publish(
            previous_epoch,
            &mut state.next_entry_id,
            manifest,
            granted_rights,
        )?;
        let entry = HostProfileEntry { record: Arc::new(record), provider, core };
        let grant = entry.core.grant(self.registry_id, fingerprint);
        state.host_profiles.insert(fingerprint, entry);
        Ok(grant)
    }

    /// Separate V2 compound-profile admission. Its record cannot be decoded
    /// or installed as a V1 scalar profile; the provider is independently
    /// compiled trusted code and must accept the exact full route descriptor.
    pub fn install_compound_host_profile_v2(
        &self,
        record_bytes: &[u8],
        provider: Arc<dyn ProjectionHostCompoundCodecProviderV2>,
        granted_rights: LanguageRights,
    ) -> Result<InstalledHostProfileGrant, HostProfileInstallError> {
        if !granted_rights
            .iter()
            .all(|right| matches!(right, LanguageRight::Bridge | LanguageRight::ReflectAst))
        {
            return Err(HostProfileInstallError::InvalidRights);
        }
        let record = ProjectionHostCompoundProfileRecordV2::decode_canonical(record_bytes)
            .map_err(HostProfileInstallError::InvalidCompoundRecord)?;
        let compiled =
            ProjectionHostCompoundProfileRecordV2::decode_canonical(provider.compiled_record())
                .map_err(HostProfileInstallError::InvalidCompoundRecord)?;
        if compiled != record {
            return Err(HostProfileInstallError::ProviderRecordMismatch);
        }
        if !provider.admits_exact_descriptor(&record.payload.codec.descriptor) {
            return Err(HostProfileInstallError::ProviderCodecRefused);
        }
        let manifest = bind_structural_codec_manifest(
            record.payload.grammar_fingerprint,
            &record.payload.codec.provider_abi,
            record.payload.codec.implementation_commitment,
            |requested| provider.capability_manifest(requested),
        )?;
        let fingerprint = record.claimed_digests.profile_fingerprint;
        let mut state = self
            .state
            .write()
            .map_err(|_| HostProfileInstallError::Poisoned)?;
        if state.host_profiles.contains_key(&fingerprint) {
            return Err(HostProfileInstallError::ConflictingVersion);
        }
        if provider.compiled_record() != record_bytes
            || !provider.admits_exact_descriptor(&record.payload.codec.descriptor)
            || provider.capability_manifest(&manifest.key) != Some(manifest.clone())
        {
            return Err(HostProfileInstallError::ProviderChanged);
        }
        if state
            .compound_host_profiles
            .iter()
            .any(|(existing_fingerprint, existing)| {
                !existing.core.revoked
                    && *existing_fingerprint != fingerprint
                    && existing.record.payload.language_name == record.payload.language_name
                    && existing.record.payload.language_version == record.payload.language_version
            })
        {
            return Err(HostProfileInstallError::ConflictingVersion);
        }
        if let Some(existing) = state.compound_host_profiles.get(&fingerprint) {
            if !existing.core.revoked {
                if *existing.record != record
                    || existing.core.manifest != manifest
                    || existing.core.ceiling != granted_rights
                    || !Arc::ptr_eq(&existing.provider, &provider)
                {
                    return Err(HostProfileInstallError::ConflictingVersion);
                }
                return Ok(existing.core.grant(self.registry_id, fingerprint));
            }
        }
        let previous_epoch = state
            .compound_host_profiles
            .get(&fingerprint)
            .map(|old| old.core.epoch);
        let core = HostProfileEntryCore::publish(
            previous_epoch,
            &mut state.next_entry_id,
            manifest,
            granted_rights,
        )?;
        let entry = CompoundHostProfileEntry { record: Arc::new(record), provider, core };
        let grant = entry.core.grant(self.registry_id, fingerprint);
        state.compound_host_profiles.insert(fingerprint, entry);
        Ok(grant)
    }

    /// Return a snapshot only for a live, sealed, sufficiently authorized
    /// handle. Users must call this again immediately before publishing a
    /// result, because revocation can occur after the snapshot is obtained.
    pub fn authorize_host_profile(
        &self,
        handle: &InstalledHostProfileHandle,
        required: &[LanguageRight],
    ) -> Result<InstalledHostProfileSnapshot, HostProfileAccessError> {
        let state = self
            .state
            .read()
            .map_err(|_| HostProfileAccessError::Poisoned)?;
        if state
            .compound_host_profiles
            .contains_key(&handle.fingerprint)
        {
            return Err(HostProfileAccessError::WrongProfileVersion);
        }
        let entry = self.valid_host_profile_entry(&state, handle, required)?;
        Ok(InstalledHostProfileSnapshot {
            record: Arc::clone(&entry.record),
            manifest: entry.core.manifest.clone(),
        })
    }

    pub fn authorize_compound_host_profile_v2(
        &self,
        handle: &InstalledHostProfileHandle,
        required: &[LanguageRight],
    ) -> Result<InstalledCompoundHostProfileSnapshotV2, HostProfileAccessError> {
        let state = self
            .state
            .read()
            .map_err(|_| HostProfileAccessError::Poisoned)?;
        if state.host_profiles.contains_key(&handle.fingerprint) {
            return Err(HostProfileAccessError::WrongProfileVersion);
        }
        let entry = self.valid_compound_host_profile_entry(&state, handle, required)?;
        Ok(InstalledCompoundHostProfileSnapshotV2 {
            record: Arc::clone(&entry.record),
            manifest: entry.core.manifest.clone(),
        })
    }

    /// Recheck both independently revocable capabilities around publication.
    /// The callback moves prepared data only; it must not evaluate user code.
    pub fn with_authorized_language_and_host<R>(
        &self,
        language: &InstalledLanguageHandle,
        language_rights: &[LanguageRight],
        host: &InstalledHostProfileHandle,
        host_rights: &[LanguageRight],
        publish: impl FnOnce() -> R,
    ) -> Result<R, LanguageAndHostAccessError> {
        let state = self
            .state
            .read()
            .map_err(|_| LanguageAndHostAccessError::Host(HostProfileAccessError::Poisoned))?;
        self.valid_entry(&state, language)
            .map_err(LanguageAndHostAccessError::Language)?;
        for right in language_rights {
            if !language.rights.contains(*right) {
                return Err(LanguageAndHostAccessError::Language(
                    LanguageAccessError::MissingRight(*right),
                ));
            }
        }
        self.valid_any_host_profile(&state, host, host_rights)
            .map_err(LanguageAndHostAccessError::Host)?;
        Ok(publish())
    }

    /// Revalidate every guest and optional host capability for one prepared
    /// multi-atom publication while holding a single registry read guard.
    /// The callback moves prepared results; it must not run guest evaluation.
    pub fn with_authorized_batch_and_hosts<'a, R>(
        &self,
        requests: impl IntoIterator<
            Item = (
                &'a InstalledLanguageHandle,
                &'a [LanguageRight],
                Option<(&'a InstalledHostProfileHandle, &'a [LanguageRight])>,
            ),
        >,
        publish: impl FnOnce() -> R,
    ) -> Result<R, LanguageAndHostAccessError> {
        let state = self
            .state
            .read()
            .map_err(|_| LanguageAndHostAccessError::Host(HostProfileAccessError::Poisoned))?;
        for (language, language_rights, host) in requests {
            self.valid_entry(&state, language)
                .map_err(LanguageAndHostAccessError::Language)?;
            for right in language_rights {
                if !language.rights.contains(*right) {
                    return Err(LanguageAndHostAccessError::Language(
                        LanguageAccessError::MissingRight(*right),
                    ));
                }
            }
            if let Some((host, host_rights)) = host {
                self.valid_any_host_profile(&state, host, host_rights)
                    .map_err(LanguageAndHostAccessError::Host)?;
            }
        }
        Ok(publish())
    }

    fn valid_host_profile_entry<'a>(
        &self,
        state: &'a InstalledState,
        handle: &InstalledHostProfileHandle,
        required: &[LanguageRight],
    ) -> Result<&'a HostProfileEntry, HostProfileAccessError> {
        let entry = state
            .host_profiles
            .get(&handle.fingerprint)
            .ok_or(HostProfileAccessError::UnknownHandle)?;
        entry
            .core
            .check_handle(self.registry_id, handle, required)?;
        if entry.provider.compiled_record()
            != entry
                .record
                .canonical_bytes()
                .map_err(|_| HostProfileAccessError::ProviderChanged)?
            || !entry
                .provider
                .admits_exact_descriptor(&entry.record.payload.codec.descriptor)
            || entry.provider.capability_manifest(&entry.core.manifest.key)
                != Some(entry.core.manifest.clone())
        {
            return Err(HostProfileAccessError::ProviderChanged);
        }
        Ok(entry)
    }

    fn valid_compound_host_profile_entry<'a>(
        &self,
        state: &'a InstalledState,
        handle: &InstalledHostProfileHandle,
        required: &[LanguageRight],
    ) -> Result<&'a CompoundHostProfileEntry, HostProfileAccessError> {
        let entry = state
            .compound_host_profiles
            .get(&handle.fingerprint)
            .ok_or(HostProfileAccessError::UnknownHandle)?;
        entry
            .core
            .check_handle(self.registry_id, handle, required)?;
        if entry.provider.compiled_record()
            != entry
                .record
                .canonical_bytes()
                .map_err(|_| HostProfileAccessError::ProviderChanged)?
            || !entry
                .provider
                .admits_exact_descriptor(&entry.record.payload.codec.descriptor)
            || entry.provider.capability_manifest(&entry.core.manifest.key)
                != Some(entry.core.manifest.clone())
        {
            return Err(HostProfileAccessError::ProviderChanged);
        }
        Ok(entry)
    }

    fn valid_any_host_profile(
        &self,
        state: &InstalledState,
        handle: &InstalledHostProfileHandle,
        required: &[LanguageRight],
    ) -> Result<(), HostProfileAccessError> {
        if state.host_profiles.contains_key(&handle.fingerprint) {
            self.valid_host_profile_entry(state, handle, required)?;
        } else if state
            .complete_host_profiles
            .contains_key(&handle.fingerprint)
        {
            self.valid_complete_host_profile_entry_v3(state, handle, required)?;
        } else {
            self.valid_compound_host_profile_entry(state, handle, required)?;
        }
        Ok(())
    }

    pub fn revoke_host_profile(
        &self,
        authority: HostProfileRevocationAuthority,
    ) -> Result<(), HostProfileAccessError> {
        let mut state = self
            .state
            .write()
            .map_err(|_| HostProfileAccessError::Poisoned)?;
        if let Some(entry) = state.host_profiles.get_mut(&authority.fingerprint) {
            entry.core.revoke(self.registry_id, &authority)?;
        } else if let Some(entry) = state.complete_host_profiles.get_mut(&authority.fingerprint) {
            entry.core.revoke(self.registry_id, &authority)?;
        } else {
            let entry = state
                .compound_host_profiles
                .get_mut(&authority.fingerprint)
                .ok_or(HostProfileAccessError::UnknownHandle)?;
            entry.core.revoke(self.registry_id, &authority)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ProjectionHostCodecProfileV1, ProjectionHostCoverageV1, ProjectionHostProfilePayloadV1,
        RuntimeLogicalCost, TheorySortKindV1, TheorySortV1, PROJECTION_HOST_CODEC_ABI_V1,
        PROJECTION_HOST_PROFILE_ABI_V1,
    };

    struct TestProvider {
        record: Vec<u8>,
        manifest: Mutex<Option<RuntimeCapabilityManifest>>,
        descriptor: Vec<u8>,
    }

    impl ProjectionHostCodecProvider for TestProvider {
        fn compiled_record(&self) -> &[u8] {
            &self.record
        }

        fn capability_manifest(
            &self,
            key: &RuntimeCapabilityKey,
        ) -> Option<RuntimeCapabilityManifest> {
            self.manifest
                .lock()
                .unwrap()
                .as_ref()
                .filter(|m| &m.key == key)
                .cloned()
        }

        fn admits_exact_descriptor(&self, descriptor: &[u8]) -> bool {
            descriptor == self.descriptor
        }
    }

    fn fixture() -> (Vec<u8>, Arc<TestProvider>) {
        let record = ProjectionHostProfileRecordV1::new(ProjectionHostProfilePayloadV1 {
            profile_abi: PROJECTION_HOST_PROFILE_ABI_V1,
            language_name: "Rholang".into(),
            language_version: "1.4-preview.1".into(),
            definition_fingerprint: "checked-fixture".into(),
            grammar_fingerprint: [3; 32],
            coverage: ProjectionHostCoverageV1::ExactFragment,
            sorts: vec![TheorySortV1 {
                name: "Bool".into(),
                kind: TheorySortKindV1::Syntax {
                    literal: Some(crate::TheoryLiteralCarrierV1::Boolean),
                },
            }],
            constructors: vec![],
            codec: ProjectionHostCodecProfileV1 {
                codec_abi: PROJECTION_HOST_CODEC_ABI_V1,
                provider_abi: "checked-provider/1".into(),
                implementation_commitment: [4; 32],
                descriptor: vec![1, 2, 3],
            },
        })
        .unwrap();
        let key = RuntimeCapabilityKey::structural_codec(
            record.payload.grammar_fingerprint,
            record.payload.codec.provider_abi.clone(),
        );
        let provider = Arc::new(TestProvider {
            record: record.canonical_bytes().unwrap(),
            manifest: Mutex::new(Some(RuntimeCapabilityManifest {
                key,
                code_commitment: record.payload.codec.implementation_commitment,
                abi: record.payload.codec.provider_abi.clone(),
                effects: [RuntimeEffect::Reflect].into(),
                cost: RuntimeLogicalCost::default(),
            })),
            descriptor: record.payload.codec.descriptor.clone(),
        });
        (provider.record.clone(), provider)
    }

    fn bridge_rights() -> LanguageRights {
        LanguageRights::from_rights([LanguageRight::Bridge, LanguageRight::ReflectAst])
    }

    #[test]
    fn combined_display_guard_rechecks_both_revocable_handles() {
        let table = super::super::tests::runtime_test_table();
        let guest = super::super::tests::install(
            &table,
            LanguageRights::from_rights([LanguageRight::ReflectAst]),
        );
        let (bytes, provider) = fixture();
        let host = table
            .install_host_profile(&bytes, provider, bridge_rights())
            .unwrap();
        let mut commits = 0;
        table
            .with_authorized_language_and_host(
                &guest.handle,
                &[LanguageRight::ReflectAst],
                &host.handle,
                &[LanguageRight::Bridge],
                || commits += 1,
            )
            .unwrap();
        assert_eq!(commits, 1);
        assert_eq!(
            table.with_authorized_language_and_host(
                &guest.handle,
                &[LanguageRight::Bridge],
                &host.handle,
                &[LanguageRight::Bridge],
                || commits += 1,
            ),
            Err(LanguageAndHostAccessError::Language(LanguageAccessError::MissingRight(
                LanguageRight::Bridge
            )))
        );
        assert_eq!(commits, 1);

        table.revoke_host_profile(host.revocation).unwrap();
        assert_eq!(
            table.with_authorized_language_and_host(
                &guest.handle,
                &[LanguageRight::ReflectAst],
                &host.handle,
                &[LanguageRight::Bridge],
                || commits += 1,
            ),
            Err(LanguageAndHostAccessError::Host(HostProfileAccessError::Revoked))
        );
        assert_eq!(commits, 1);
        table.revoke(guest.revocation).unwrap();
        assert_eq!(
            table.with_authorized_language_and_host(
                &guest.handle,
                &[LanguageRight::ReflectAst],
                &host.handle,
                &[LanguageRight::Bridge],
                || commits += 1,
            ),
            Err(LanguageAndHostAccessError::Language(LanguageAccessError::StaleHandle))
        );
        assert_eq!(commits, 1);
    }

    #[test]
    fn batch_publication_rechecks_optional_host_handles_atomically() {
        let table = super::super::tests::runtime_test_table();
        let guest = super::super::tests::install(
            &table,
            LanguageRights::from_rights([LanguageRight::Observe]),
        );
        let (bytes, provider) = fixture();
        let host = table
            .install_host_profile(&bytes, provider, bridge_rights())
            .expect("checked host profile");
        let host_handle = host.handle.clone();
        let requests = || {
            [
                (&guest.handle, &[LanguageRight::Observe][..], None),
                (
                    &guest.handle,
                    &[LanguageRight::Observe][..],
                    Some((&host_handle, &[LanguageRight::Bridge][..])),
                ),
            ]
        };
        let mut commits = 0;
        assert_eq!(table.with_authorized_batch_and_hosts(requests(), || commits += 1), Ok(()));
        assert_eq!(commits, 1);
        assert_eq!(
            table.with_authorized_batch_and_hosts(
                [
                    (&guest.handle, &[LanguageRight::Observe][..], None),
                    (&guest.handle, &[LanguageRight::Reduce][..], None),
                ],
                || commits += 1,
            ),
            Err(LanguageAndHostAccessError::Language(LanguageAccessError::MissingRight(
                LanguageRight::Reduce
            )))
        );
        assert_eq!(commits, 1);
        table
            .revoke_host_profile(host.revocation)
            .expect("revoke selected host profile");
        assert_eq!(
            table.with_authorized_batch_and_hosts(requests(), || commits += 1),
            Err(LanguageAndHostAccessError::Host(HostProfileAccessError::Revoked))
        );
        assert_eq!(commits, 1, "no prefix of a failed batch can publish");
    }

    #[test]
    fn host_profile_admission_is_sealed_stable_attenuable_and_revocable() {
        let table = InstalledLanguageTable::new();
        let (bytes, provider) = fixture();
        let grant = table
            .install_host_profile(&bytes, provider.clone(), bridge_rights())
            .unwrap();
        let duplicate = table
            .install_host_profile(&bytes, provider.clone(), bridge_rights())
            .unwrap();
        assert_eq!(grant.handle.entry_id, duplicate.handle.entry_id);
        assert_eq!(grant.handle.epoch, duplicate.handle.epoch);
        assert!(Arc::ptr_eq(&grant.handle.seal, &duplicate.handle.seal));
        assert!(table
            .authorize_host_profile(&grant.handle, &[LanguageRight::Bridge])
            .is_ok());
        let attenuated = grant
            .handle
            .attenuate(&LanguageRights::from_rights([LanguageRight::ReflectAst]));
        assert_eq!(
            table
                .authorize_host_profile(&attenuated, &[LanguageRight::Bridge])
                .unwrap_err(),
            HostProfileAccessError::InsufficientRights
        );
        assert_eq!(
            InstalledLanguageTable::new()
                .authorize_host_profile(&grant.handle, &[])
                .unwrap_err(),
            HostProfileAccessError::UnknownHandle
        );
        table.revoke_host_profile(grant.revocation).unwrap();
        assert_eq!(
            table
                .authorize_host_profile(&grant.handle, &[])
                .unwrap_err(),
            HostProfileAccessError::Revoked
        );
        let fresh = table
            .install_host_profile(&bytes, provider, bridge_rights())
            .unwrap();
        assert_ne!(fresh.handle.entry_id, grant.handle.entry_id);
        assert_ne!(fresh.handle.epoch, grant.handle.epoch);
        assert!(table
            .authorize_host_profile(&fresh.handle, &[LanguageRight::Bridge])
            .is_ok());
        assert_eq!(
            table
                .authorize_host_profile(&grant.handle, &[])
                .unwrap_err(),
            HostProfileAccessError::UnknownHandle
        );
    }

    #[test]
    fn host_profile_rejects_wrong_record_provider_and_manifest_before_publish() {
        let table = InstalledLanguageTable::new();
        let (bytes, provider) = fixture();
        assert_eq!(
            table
                .install_host_profile(&bytes, provider.clone(), LanguageRights::all())
                .unwrap_err(),
            HostProfileInstallError::InvalidRights
        );
        let mut tampered = bytes.clone();
        tampered.push(0);
        assert!(matches!(
            table.install_host_profile(&tampered, provider.clone(), bridge_rights()),
            Err(HostProfileInstallError::InvalidRecord(_))
        ));
        let mut changed = ProjectionHostProfileRecordV1::decode_canonical(&bytes)
            .unwrap()
            .payload;
        changed.language_version = "1.4-preview.2".into();
        let changed = ProjectionHostProfileRecordV1::new(changed)
            .unwrap()
            .canonical_bytes()
            .unwrap();
        assert_eq!(
            table
                .install_host_profile(&changed, provider.clone(), bridge_rights())
                .unwrap_err(),
            HostProfileInstallError::ProviderRecordMismatch
        );
        let other = Arc::new(TestProvider {
            record: bytes.clone(),
            manifest: Mutex::new(provider.manifest.lock().unwrap().clone()),
            descriptor: vec![9],
        });
        assert_eq!(
            table
                .install_host_profile(&bytes, other, bridge_rights())
                .unwrap_err(),
            HostProfileInstallError::ProviderCodecRefused
        );
        provider
            .manifest
            .lock()
            .unwrap()
            .as_mut()
            .unwrap()
            .code_commitment = [5; 32];
        assert_eq!(
            table
                .install_host_profile(&bytes, provider.clone(), bridge_rights())
                .unwrap_err(),
            HostProfileInstallError::ManifestMismatch
        );
        assert_eq!(table.installed_count().unwrap(), 0);
        provider
            .manifest
            .lock()
            .unwrap()
            .as_mut()
            .unwrap()
            .code_commitment = [4; 32];
        let grant = table
            .install_host_profile(&bytes, provider.clone(), bridge_rights())
            .unwrap();
        provider
            .manifest
            .lock()
            .unwrap()
            .as_mut()
            .unwrap()
            .code_commitment = [5; 32];
        assert_eq!(
            table
                .authorize_host_profile(&grant.handle, &[])
                .unwrap_err(),
            HostProfileAccessError::ProviderChanged
        );
    }

    #[test]
    fn duplicate_profile_from_distinct_provider_is_not_authorized_as_same_epoch() {
        let table = InstalledLanguageTable::new();
        let (bytes, provider) = fixture();
        table
            .install_host_profile(&bytes, provider.clone(), bridge_rights())
            .unwrap();
        let distinct = Arc::new(TestProvider {
            record: bytes.clone(),
            manifest: Mutex::new(provider.manifest.lock().unwrap().clone()),
            descriptor: provider.descriptor.clone(),
        });
        assert_eq!(
            table
                .install_host_profile(&bytes, distinct, bridge_rights())
                .unwrap_err(),
            HostProfileInstallError::ConflictingVersion
        );
    }
}
