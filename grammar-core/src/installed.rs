use crate::{
    cost_image::InstalledValidatedCostImageV1, runtime_capability_requirements, CategoryId,
    CheckedFiniteGradeRosterV2, ConstructorId, CostImageError, CostImageV1, DefaultRuntimeHost,
    FundingProjectionSelectorV2, GrammarCoreV1, ImageError, LanguageCoreV1,
    ParserImageAdmissionLimits, ParserImageV1, ProjectedLanguageCoreV1,
    ProjectedTheorySemanticImageV1, ProjectionDirectionV1, ProjectionHostCompoundProfileRecordV2,
    ProjectionHostSignatureV1, RuntimeCapabilityBindings, RuntimeCapabilityError, RuntimeEffect,
    RuntimeError, RuntimeHost, RuntimeLexicalSession, RuntimeParser, RuntimePolicy,
    RuntimeTemplateHole, RuntimeTemplatePiece, SemanticFieldSchemaV1, SyntaxItem,
    TheoryConstructorId, TheoryImageAdmissionLimits, TheoryImageError, TheorySemanticImageV1,
    TheorySortId, TokenDecoder, VerifiedCostImageV1, WeightedParse, PROJECTED_THEORY_IMAGE_ABI_V1,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, OnceLock, RwLock};
use std::thread::ThreadId;

static NEXT_REGISTRY_ID: AtomicU64 = AtomicU64::new(1);

mod host_profile;
pub use host_profile::*;

mod complete_projection;
pub use complete_projection::*;

mod scalar_projection;
pub use scalar_projection::*;

/// Independently attenuable authority over one installed language.
///
/// Proof search, live-space administration, and factory administration are
/// intentionally absent: possessing grammar authority must not imply any of
/// those authorities.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum LanguageRight {
    Parse,
    Construct,
    Match,
    Observe,
    ReflectAst,
    Reduce,
    Bridge,
    Publish,
    Introspect,
    Check,
    SearchProof,
    Spend,
}

impl LanguageRight {
    pub const fn name(self) -> &'static str {
        match self {
            Self::Parse => "Parse",
            Self::Construct => "Construct",
            Self::Match => "Match",
            Self::Observe => "Observe",
            Self::ReflectAst => "ReflectAst",
            Self::Reduce => "Reduce",
            Self::Bridge => "Bridge",
            Self::Publish => "Publish",
            Self::Introspect => "Introspect",
            Self::Check => "Check",
            Self::SearchProof => "SearchProof",
            Self::Spend => "Spend",
        }
    }

    pub fn from_name(name: &str) -> Option<Self> {
        Some(match name {
            "Parse" => Self::Parse,
            "Construct" => Self::Construct,
            "Match" => Self::Match,
            "Observe" => Self::Observe,
            "ReflectAst" => Self::ReflectAst,
            "Reduce" => Self::Reduce,
            "Bridge" => Self::Bridge,
            "Publish" => Self::Publish,
            "Introspect" => Self::Introspect,
            "Check" => Self::Check,
            "SearchProof" => Self::SearchProof,
            "Spend" => Self::Spend,
            _ => return None,
        })
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct LanguageRights(BTreeSet<LanguageRight>);

impl LanguageRights {
    pub fn none() -> Self {
        Self::default()
    }

    pub fn all() -> Self {
        Self(
            [
                LanguageRight::Parse,
                LanguageRight::Construct,
                LanguageRight::Match,
                LanguageRight::Observe,
                LanguageRight::ReflectAst,
                LanguageRight::Reduce,
                LanguageRight::Bridge,
                LanguageRight::Publish,
                LanguageRight::Introspect,
                LanguageRight::Check,
                LanguageRight::SearchProof,
                LanguageRight::Spend,
            ]
            .into_iter()
            .collect(),
        )
    }

    /// Useful-by-default native FLT request profile. These are requests only:
    /// installation still intersects them with authority supplied by the host.
    /// Bridge, publication, and raw introspection remain explicit opt-ins.
    pub fn native_flt_default() -> Self {
        Self::from_rights([
            LanguageRight::Parse,
            LanguageRight::Construct,
            LanguageRight::Match,
            LanguageRight::Observe,
            LanguageRight::ReflectAst,
            LanguageRight::Reduce,
        ])
    }

    pub fn from_rights(rights: impl IntoIterator<Item = LanguageRight>) -> Self {
        Self(rights.into_iter().collect())
    }

    pub fn contains(&self, right: LanguageRight) -> bool {
        self.0.contains(&right)
    }

    pub fn is_subset_of(&self, other: &Self) -> bool {
        self.0.is_subset(&other.0)
    }

    pub fn attenuate(&self, requested: &Self) -> Self {
        Self(self.0.intersection(&requested.0).copied().collect())
    }

    pub fn iter(&self) -> impl Iterator<Item = LanguageRight> + '_ {
        self.0.iter().copied()
    }

    fn extend(&mut self, additional: &Self) {
        self.0.extend(additional.0.iter().copied());
    }
}

struct HandleSeal;

/// An unforgeable, process-local capability. Semantic fingerprints and aliases
/// are deliberately insufficient to construct this value.
#[derive(Clone)]
pub struct InstalledLanguageHandle {
    registry_id: u64,
    entry_id: u64,
    epoch: u64,
    fingerprint: [u8; 32],
    rights: LanguageRights,
    seal: Arc<HandleSeal>,
}

impl InstalledLanguageHandle {
    pub fn fingerprint(&self) -> [u8; 32] {
        self.fingerprint
    }

    pub fn rights(&self) -> &LanguageRights {
        &self.rights
    }

    /// Attenuation is intersection, so it can never invent authority.
    pub fn attenuate(&self, requested: &LanguageRights) -> Self {
        let mut output = self.clone();
        output.rights = self.rights.attenuate(requested);
        output
    }
}

impl fmt::Debug for InstalledLanguageHandle {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("InstalledLanguageHandle")
            .field("fingerprint", &self.fingerprint)
            .field("rights", &self.rights)
            .finish_non_exhaustive()
    }
}

impl PartialEq for InstalledLanguageHandle {
    fn eq(&self, other: &Self) -> bool {
        self.registry_id == other.registry_id
            && self.entry_id == other.entry_id
            && self.epoch == other.epoch
            && self.fingerprint == other.fingerprint
            && self.rights == other.rights
            && Arc::ptr_eq(&self.seal, &other.seal)
    }
}

impl Eq for InstalledLanguageHandle {}

/// Separate revocation authority. It is never conveyed by attenuation or by
/// any [`LanguageRight`].
pub struct LanguageRevocationAuthority {
    registry_id: u64,
    entry_id: u64,
    fingerprint: [u8; 32],
    seal: Arc<HandleSeal>,
}

impl fmt::Debug for LanguageRevocationAuthority {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("LanguageRevocationAuthority")
            .field("fingerprint", &self.fingerprint)
            .finish_non_exhaustive()
    }
}

pub struct InstalledLanguageGrant {
    pub handle: InstalledLanguageHandle,
    pub revocation: LanguageRevocationAuthority,
}

/// One fully prepared run-time language submitted to an atomic table commit.
/// Validation and parser-image admission still happen before the table lock.
pub struct RuntimeLanguageInstall {
    pub core: GrammarCoreV1,
    pub image: ParserImageV1,
    pub granted_rights: LanguageRights,
}

/// One complete runtime language and both verified artifacts submitted to an
/// atomic table commit. The language is authoritative; images are derived,
/// replaceable caches bound back to its exact fingerprints.
pub struct ExecutableLanguageInstall {
    pub language: LanguageCoreV1,
    pub parser_image: ParserImageV1,
    pub semantic_image: TheorySemanticImageV1,
    pub granted_rights: LanguageRights,
}

/// A projected guest keeps the V1 parser grammar but installs a distinct
/// semantic identity and one selected, host-bound projection image.
pub struct ExecutableProjectedLanguageInstall {
    pub projected: ProjectedLanguageCoreV1,
    pub parser_image: ParserImageV1,
    pub host_profile: InstalledHostProfileHandle,
    pub granted_rights: LanguageRights,
}

/// Additive V2 funding selection over the unchanged V1 projected artifact.
/// The selector is authored data; only an independently installed verifier
/// can bind its proof and resource-logic ABIs to executable host code.
pub struct ExecutableFundingProjectedLanguageInstallV2 {
    pub projected: ProjectedLanguageCoreV1,
    pub selector: FundingProjectionSelectorV2,
    pub parser_image: ParserImageV1,
    pub host_profile: InstalledHostProfileHandle,
    pub granted_rights: LanguageRights,
}

/// A Module may export ordinary and host-projected languages together. Both
/// variants enter one prepared batch and one all-or-nothing table commit.
pub enum ExecutableLanguageInstallRequest {
    Legacy(ExecutableLanguageInstall),
    Projected(ExecutableProjectedLanguageInstall),
    FundingProjectedV2(ExecutableFundingProjectedLanguageInstallV2),
}

/// Trusted node implementation for the selected grade interpretation proof.
/// Matching authored ABI strings alone never installs this verifier. The
/// implementation receives the exact compiled source cost and base images,
/// and must check that every accepted projected output has the canonical host
/// demand-program meaning under its typed codec.
pub trait FundingProjectionVerifierV2: Send + Sync {
    fn resource_logic_abi(&self) -> &str;
    fn bound_verifier_abi(&self) -> &str;
    fn projection_proof_abi(&self) -> &str;
    fn projection_proof_commitment(&self) -> [u8; 32];
    fn verify_selected_projection(
        &self,
        selector: &FundingProjectionSelectorV2,
        projected: &ProjectedLanguageCoreV1,
        base_image: &TheorySemanticImageV1,
        cost_image: &CostImageV1,
        image: &ProjectedTheorySemanticImageV1,
        host: &ProjectionHostCompoundProfileRecordV2,
    ) -> bool;
}

/// Trusted compiler supplied by the node, not by a Theory or Registry value.
/// It reuses the common projected semantic image compiler. No source parser or
/// second evaluator is introduced at this boundary.
pub trait ProjectionImageCompiler: Send + Sync {
    fn compile_projected(
        &self,
        language: &ProjectedLanguageCoreV1,
        host: &ProjectionHostSignatureV1,
        limits: TheoryImageAdmissionLimits,
    ) -> Result<(TheorySemanticImageV1, ProjectedTheorySemanticImageV1), String>;
}

struct ProjectedBundleInstall {
    core: ProjectedLanguageCoreV1,
    host_profile: InstalledHostProfileHandle,
    funding_selector: Option<FundingProjectionSelectorV2>,
}

struct RuntimeLanguageBundleInstall {
    language: LanguageCoreV1,
    parser_image: ParserImageV1,
    semantic_image: Option<TheorySemanticImageV1>,
    projected: Option<ProjectedBundleInstall>,
    granted_rights: LanguageRights,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InstalledParserKind {
    RuntimeImage,
    StaticTyped { adapter_abi: String },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InstallCommitment {
    pub language_fingerprint: [u8; 32],
    /// Distinct projected identity when this is a host-bound GSLT extension.
    pub projected_language_fingerprint: Option<[u8; 32]>,
    pub host_profile_fingerprint: Option<[u8; 32]>,
    pub grammar_fingerprint: [u8; 32],
    pub theory_fingerprint: [u8; 32],
    pub parser_image_fingerprint: Option<[u8; 32]>,
    pub semantic_image_fingerprint: Option<[u8; 32]>,
    pub cost_image_fingerprint: Option<[u8; 32]>,
    /// None for every V1 installation. A V2 value commits to the exact
    /// selected relation, proof ABI/commitment, and unchanged projected core.
    pub funding_selector_fingerprint: Option<[u8; 32]>,
    pub parser_kind: InstalledParserKind,
    /// Semantic epoch of the injected runtime implementation. Static adapters
    /// retain their existing ABI/cache commitment and carry no runtime epoch.
    pub runtime_backend_commitment: Option<[u8; 32]>,
    pub compiler_abi: String,
    pub unicode_abi: String,
    pub semantic_image_abi: Option<u16>,
    pub semantic_compiler_abi: Option<u16>,
    pub primitive_substrate_abi: Option<u16>,
    pub parser_limits_fingerprint: Option<[u8; 32]>,
    pub semantic_limits_fingerprint: Option<[u8; 32]>,
    pub capability_abi: String,
    /// Exact code/ABI/effect/cost manifests selected from injected host
    /// authority for this fingerprint-scoped runtime language.
    pub capability_manifest_fingerprint: [u8; 32],
    pub policy_fingerprint: [u8; 32],
    /// Conservative effects that must be authorized before parser execution.
    pub effect_rights: LanguageRights,
}

/// Adapter used by compile-time grammars. Implementations may call their
/// generated typed parser directly; registration adds no branch to that hot
/// path. Runtime parsers use the separate admitted factory boundary below.
pub trait StaticParserAdapter: Send + Sync {
    fn parse(
        &self,
        source: &str,
        category: Option<CategoryId>,
        host: &dyn RuntimeHost,
        policy: RuntimePolicy,
    ) -> Result<Vec<WeightedParse>, RuntimeError>;

    fn parse_template(
        &self,
        _pieces: &[RuntimeTemplatePiece],
        _holes: &[RuntimeTemplateHole],
        _category: Option<CategoryId>,
        _host: &dyn RuntimeHost,
        _policy: RuntimePolicy,
    ) -> Result<Vec<WeightedParse>, RuntimeError> {
        Err(RuntimeError::InvalidTemplate(
            "static parser adapter does not expose structural template parsing",
        ))
    }

    /// Opt in to symbolic-template memoization with a stable semantic epoch.
    /// The value must change before equal inputs can produce different parses.
    /// Stateful or effectful adapters should retain the safe default of `None`.
    fn template_cache_commitment(&self) -> Option<[u8; 32]> {
        None
    }

    /// Rights induced by host callbacks reachable from this trusted static
    /// adapter. Generated pure parsers keep the empty default; adapters that
    /// evaluate or delegate must declare `Reduce` and/or `Bridge`.
    fn required_effect_rights(&self) -> LanguageRights {
        LanguageRights::none()
    }
}

/// Borrowed receipt from the original executable-image admission gate.
/// Private fields prevent unchecked construction; immutable borrows keep the
/// verified grammar/image pair fixed while a factory prepares its backend.
/// This receipt confers no language rights or host capability bindings.
pub struct RuntimeParserAdmission<'a> {
    grammar: &'a GrammarCoreV1,
    image: &'a ParserImageV1,
    limits: ParserImageAdmissionLimits,
}

impl<'a> RuntimeParserAdmission<'a> {
    /// Admit an input for direct factory use through the same verifier used by
    /// installed languages. Backend preparation does not repeat verification.
    /// Limits cover the verifier's executable-image structure checks; the
    /// separate encoded-byte limit belongs to wire decoding, not this gate.
    pub fn verify(
        grammar: &'a GrammarCoreV1,
        image: &'a ParserImageV1,
        compiler_abi: &str,
        unicode_abi: &str,
        limits: ParserImageAdmissionLimits,
    ) -> Result<Self, ImageError> {
        image.verify_executable_with_limits(grammar, compiler_abi, unicode_abi, limits)?;
        Ok(Self { grammar, image, limits })
    }

    pub fn grammar(&self) -> &'a GrammarCoreV1 {
        self.grammar
    }

    pub fn admitted_grammar(&self) -> crate::AdmittedRuntimeGrammar<'a> {
        crate::AdmittedRuntimeGrammar::from_admission(self)
    }

    pub fn image(&self) -> &'a ParserImageV1 {
        self.image
    }

    pub fn limits(&self) -> ParserImageAdmissionLimits {
        self.limits
    }
}

/// Trusted implementation injected by an upper crate. Preparation receives the
/// already-verified artifact and must own all retained metadata before return.
/// It executes before the table write lock and cannot publish partial batches.
pub trait RuntimeParserFactory: Send + Sync {
    /// Must change whenever equal admitted inputs can have different semantics.
    /// The table snapshots this epoch into installation and template-cache keys.
    fn semantic_commitment(&self) -> [u8; 32];

    fn prepare(
        &self,
        admission: RuntimeParserAdmission<'_>,
    ) -> Result<Arc<dyn RuntimeParserBackend>, RuntimeError>;
}

/// A prepared recognizer borrowing the original authorized lexical session.
/// The session exposes the existing token decoder and native reduction worker;
/// this interface neither rebinds host capabilities nor rebuilds descriptors.
pub trait RuntimeParserBackend: std::any::Any + Send + Sync {
    fn parse(
        &self,
        session: &RuntimeLexicalSession<'_, '_, '_>,
        category: Option<CategoryId>,
        policy: RuntimePolicy,
    ) -> Result<Vec<WeightedParse>, RuntimeError>;
}

enum InstalledParser {
    Runtime {
        image: Arc<ParserImageV1>,
        admission_limits: ParserImageAdmissionLimits,
        backend: Arc<dyn RuntimeParserBackend>,
        epoch: [u8; 32],
    },
    Static(Arc<dyn StaticParserAdapter>),
}

type SymbolicTemplateCacheKey = [u8; 32];

struct CachedSymbolicTemplate {
    parses: Arc<Vec<WeightedParse>>,
    weight: usize,
}

#[derive(Default)]
struct SymbolicTemplateCacheState {
    entries: BTreeMap<SymbolicTemplateCacheKey, CachedSymbolicTemplate>,
    oldest_first: VecDeque<SymbolicTemplateCacheKey>,
    retained_weight: usize,
    flights: BTreeMap<SymbolicTemplateCacheKey, Arc<SymbolicTemplateFlight>>,
}

impl SymbolicTemplateCacheState {
    fn evict_oldest(&mut self) {
        let Some(key) = self.oldest_first.pop_front() else {
            self.entries.clear();
            self.retained_weight = 0;
            return;
        };
        if let Some(entry) = self.entries.remove(&key) {
            self.retained_weight = self.retained_weight.saturating_sub(entry.weight);
        }
    }

    fn trim_to(&mut self, capacity: usize, max_weight: usize) {
        while self.entries.len() > capacity || self.retained_weight > max_weight {
            self.evict_oldest();
        }
    }

    fn insert(
        &mut self,
        key: SymbolicTemplateCacheKey,
        parses: Arc<Vec<WeightedParse>>,
        weight: usize,
        capacity: usize,
        max_weight: usize,
    ) {
        if capacity == 0 || weight > max_weight || self.entries.contains_key(&key) {
            return;
        }
        while self.entries.len() >= capacity
            || self.retained_weight.saturating_add(weight) > max_weight
        {
            if self.entries.is_empty() {
                return;
            }
            self.evict_oldest();
        }
        self.retained_weight = self.retained_weight.saturating_add(weight);
        self.oldest_first.push_back(key);
        self.entries
            .insert(key, CachedSymbolicTemplate { parses, weight });
    }
}

#[derive(Default)]
struct SymbolicTemplateCache {
    state: Mutex<SymbolicTemplateCacheState>,
}

enum SymbolicTemplateCacheProbe {
    Hit(Arc<Vec<WeightedParse>>),
    Flight(Arc<SymbolicTemplateFlight>),
    Bypass,
}

impl SymbolicTemplateCache {
    fn probe(
        &self,
        key: SymbolicTemplateCacheKey,
        capacity: usize,
        max_weight: usize,
    ) -> SymbolicTemplateCacheProbe {
        let mut state = recover_lock(&self.state);
        state.trim_to(capacity, max_weight);
        if let Some(entry) = state.entries.get(&key) {
            return SymbolicTemplateCacheProbe::Hit(entry.parses.clone());
        }
        if let Some(flight) = state.flights.get(&key) {
            return SymbolicTemplateCacheProbe::Flight(flight.clone());
        }
        if capacity == 0 || max_weight == 0 || state.flights.len() >= capacity {
            return SymbolicTemplateCacheProbe::Bypass;
        }
        let flight = Arc::new(SymbolicTemplateFlight::new());
        state.flights.insert(key, flight.clone());
        SymbolicTemplateCacheProbe::Flight(flight)
    }

    fn retain_success(
        &self,
        key: SymbolicTemplateCacheKey,
        parses: Arc<Vec<WeightedParse>>,
        capacity: usize,
        max_weight: usize,
    ) {
        let weight = symbolic_template_weight(&parses);
        recover_lock(&self.state).insert(key, parses, weight, capacity, max_weight);
    }

    fn remove_flight(&self, key: SymbolicTemplateCacheKey, flight: &Arc<SymbolicTemplateFlight>) {
        let mut state = recover_lock(&self.state);
        if state
            .flights
            .get(&key)
            .is_some_and(|current| Arc::ptr_eq(current, flight))
        {
            state.flights.remove(&key);
        }
    }
}

struct SymbolicTemplateFlight {
    state: Mutex<SymbolicTemplateFlightState>,
    ready: Condvar,
}

impl SymbolicTemplateFlight {
    fn new() -> Self {
        Self {
            state: Mutex::new(SymbolicTemplateFlightState::Idle),
            ready: Condvar::new(),
        }
    }
}

enum SymbolicTemplateFlightState {
    Idle,
    Running(ThreadId),
    Complete(SymbolicTemplateFlightOutcome),
}

enum SymbolicTemplateFlightOutcome {
    Stable(Result<Arc<Vec<WeightedParse>>, RuntimeError>),
    RetryUncached,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct TemplateSemanticCommitments {
    parser: [u8; 32],
    host: [u8; 32],
}

fn recover_lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
}

fn symbolic_template_weight(parses: &Vec<WeightedParse>) -> usize {
    let mut weight = parses
        .capacity()
        .saturating_mul(std::mem::size_of::<WeightedParse>());
    let mut heap = crate::runtime_source::RetainedHeap::new();
    for parse in parses {
        heap.add_dynamic(&parse.syntax);
        heap.add_dynamic(&parse.value);
        if let Some(source) = &parse.source {
            heap.add_source(source);
        }
        weight = weight.saturating_add(parse.weight.retained_heap_weight());
    }
    weight.saturating_add(heap.finish())
}

/// Check structural composition once before either image becomes immutable
/// installed state. Rechecking the whole prefix on every live call would add
/// unmetered work without strengthening the installed commitment.
fn projected_retains_exact_base(
    projected: &ProjectedTheorySemanticImageV1,
    base: &TheorySemanticImageV1,
) -> Result<bool, TheoryImageError> {
    let execution = &projected.execution;
    Ok(projected.base_image_fingerprint == base.fingerprint()?
        && projected.base_rule_count as usize == base.rules.len()
        && execution.abi == base.abi
        && execution.compiler_abi == base.compiler_abi
        && execution.primitive_substrate_abi == base.primitive_substrate_abi
        && execution.grammar_fingerprint == base.grammar_fingerprint
        && execution.theory_fingerprint == base.theory_fingerprint
        && execution.resource_profile == base.resource_profile
        && execution.sorts.get(..base.sorts.len()) == Some(base.sorts.as_slice())
        && execution.constructors.get(..base.constructors.len())
            == Some(base.constructors.as_slice())
        && execution.rules.get(..base.rules.len()) == Some(base.rules.as_slice())
        && execution.stored_layouts == base.stored_layouts
        && execution.judgments == base.judgments
        && execution.judgment_rules == base.judgment_rules
        && execution.judgment_patterns == base.judgment_patterns
        && execution.actions.get(..base.actions.len()) == Some(base.actions.as_slice()))
}

/// Bind every appended host sort/constructor to the exact generated V2
/// category/constructor census. The payload constructor name is itself the
/// fully qualified checked route label; no source-term or receipt decoding is
/// involved. Unknown or unbound host constructors cannot cross this route.
fn bind_compound_host_routes_v2(
    base: &TheorySemanticImageV1,
    projected: &ProjectedTheorySemanticImageV1,
    host: &ProjectionHostCompoundProfileRecordV2,
) -> Result<
    (
        Vec<InstalledHostSortRouteV2>,
        Vec<InstalledHostConstructorRouteV2>,
        Vec<InstalledHostSequenceRouteV2>,
    ),
    InstallLanguageError,
> {
    let payload = &host.payload;
    let descriptor = &payload.codec.descriptor;
    let execution = &projected.execution;
    let sequence_constructor_count =
        descriptor.sequences.len().checked_mul(2).ok_or_else(|| {
            InstallLanguageError::InvalidProjection(
                "compound sequence constructor count overflow".into(),
            )
        })?;
    let expected_sort_count = descriptor
        .categories
        .len()
        .checked_add(descriptor.sequences.len())
        .ok_or_else(|| {
            InstallLanguageError::InvalidProjection("compound sort count overflow".into())
        })?;
    let expected_constructor_count = descriptor
        .operators
        .len()
        .checked_add(sequence_constructor_count)
        .ok_or_else(|| {
            InstallLanguageError::InvalidProjection("compound constructor count overflow".into())
        })?;
    if execution.sorts.len() != base.sorts.len().saturating_add(payload.sorts.len())
        || execution.constructors.len()
            != base
                .constructors
                .len()
                .saturating_add(payload.constructors.len())
        || expected_sort_count != payload.sorts.len()
        || expected_constructor_count != payload.constructors.len()
    {
        return Err(InstallLanguageError::InvalidProjection(
            "compound host signature does not exactly fill the projected suffix".into(),
        ));
    }
    let mut sort_ids = BTreeMap::new();
    let mut sort_routes = Vec::with_capacity(payload.sorts.len());
    for (index, declaration) in payload
        .sorts
        .iter()
        .take(descriptor.categories.len())
        .enumerate()
    {
        let Some(route) = descriptor
            .categories
            .iter()
            .find(|route| route.name == declaration.name)
        else {
            return Err(InstallLanguageError::InvalidProjection(
                "compound host sort lacks an exact generated category route".into(),
            ));
        };
        let offset = base.sorts.len().checked_add(index).ok_or_else(|| {
            InstallLanguageError::InvalidProjection("host sort coordinate overflow".into())
        })?;
        let sort = TheorySortId(u32::try_from(offset).map_err(|_| {
            InstallLanguageError::InvalidProjection("host sort coordinate overflow".into())
        })?);
        if execution.sorts.get(offset).map(|item| item.id) != Some(sort)
            || sort_ids.insert(declaration.name.as_str(), sort).is_some()
        {
            return Err(InstallLanguageError::InvalidProjection(
                "compound host sort coordinate mismatch".into(),
            ));
        }
        sort_routes.push(InstalledHostSortRouteV2 { sort, category: route.category });
    }
    // Ordinary selected constructors may have sequence-valued fields, so the
    // exact list sort IDs must be in the domain map before their signatures
    // are checked. Nil/Cons constructors are validated below.
    for (index, route) in descriptor.sequences.iter().enumerate() {
        let payload_index = descriptor
            .categories
            .len()
            .checked_add(index)
            .ok_or_else(|| {
                InstallLanguageError::InvalidProjection("compound sequence sort overflow".into())
            })?;
        let declaration = payload.sorts.get(payload_index).ok_or_else(|| {
            InstallLanguageError::InvalidProjection("compound sequence sort missing".into())
        })?;
        let offset = base.sorts.len().checked_add(payload_index).ok_or_else(|| {
            InstallLanguageError::InvalidProjection("compound sequence sort overflow".into())
        })?;
        let sort = TheorySortId(u32::try_from(offset).map_err(|_| {
            InstallLanguageError::InvalidProjection("compound sequence sort overflow".into())
        })?);
        if declaration.name != route.sort_name
            || execution.sorts.get(offset).map(|item| item.id) != Some(sort)
            || sort_ids.insert(declaration.name.as_str(), sort).is_some()
        {
            return Err(InstallLanguageError::InvalidProjection(
                "compound sequence sort coordinate mismatch".into(),
            ));
        }
    }
    let mut constructor_routes = Vec::with_capacity(payload.constructors.len());
    let mut used_operators = BTreeSet::new();
    for (index, declaration) in payload
        .constructors
        .iter()
        .take(descriptor.operators.len())
        .enumerate()
    {
        let Some(route) = descriptor
            .operators
            .iter()
            .find(|route| route.label == declaration.name)
        else {
            return Err(InstallLanguageError::InvalidProjection(
                "compound host constructor lacks an exact generated route".into(),
            ));
        };
        if !used_operators.insert(route.operator) {
            return Err(InstallLanguageError::InvalidProjection(
                "compound host constructor route is not one-to-one".into(),
            ));
        }
        let Some(&codomain) = sort_ids.get(declaration.codomain.as_str()) else {
            return Err(InstallLanguageError::InvalidProjection(
                "compound host constructor codomain is not a selected category".into(),
            ));
        };
        if !sort_routes
            .iter()
            .any(|sort| sort.sort == codomain && sort.category == route.category)
        {
            return Err(InstallLanguageError::InvalidProjection(
                "compound host constructor category mismatch".into(),
            ));
        }
        let mut domain = Vec::with_capacity(declaration.domain.len());
        for name in &declaration.domain {
            domain.push(*sort_ids.get(name.as_str()).ok_or_else(|| {
                InstallLanguageError::InvalidProjection(
                    "compound host constructor child is outside the selected signature".into(),
                )
            })?);
        }
        let offset = base.constructors.len().checked_add(index).ok_or_else(|| {
            InstallLanguageError::InvalidProjection("host constructor coordinate overflow".into())
        })?;
        let constructor = TheoryConstructorId(u32::try_from(offset).map_err(|_| {
            InstallLanguageError::InvalidProjection("host constructor coordinate overflow".into())
        })?);
        let Some(compiled) = execution.constructors.get(offset) else {
            return Err(InstallLanguageError::InvalidProjection(
                "compound host constructor missing from projected suffix".into(),
            ));
        };
        if compiled.id != constructor
            || compiled.codomain != codomain
            || compiled.domain != domain
            || compiled.grammar.is_some()
        {
            return Err(InstallLanguageError::InvalidProjection(
                "compound host constructor signature mismatch".into(),
            ));
        }
        constructor_routes.push(InstalledHostConstructorRouteV2 {
            constructor,
            category: route.category,
            host_constructor: route.constructor,
            codomain,
            domain,
            fields: route.fields.clone(),
        });
    }
    let mut sequence_routes = Vec::with_capacity(descriptor.sequences.len());
    for (index, route) in descriptor.sequences.iter().enumerate() {
        let payload_sort_index =
            descriptor
                .categories
                .len()
                .checked_add(index)
                .ok_or_else(|| {
                    InstallLanguageError::InvalidProjection(
                        "compound sequence sort overflow".into(),
                    )
                })?;
        let declaration = payload.sorts.get(payload_sort_index).ok_or_else(|| {
            InstallLanguageError::InvalidProjection("compound sequence sort missing".into())
        })?;
        let sort_offset = base
            .sorts
            .len()
            .checked_add(payload_sort_index)
            .ok_or_else(|| {
                InstallLanguageError::InvalidProjection("compound sequence sort overflow".into())
            })?;
        let sort = TheorySortId(u32::try_from(sort_offset).map_err(|_| {
            InstallLanguageError::InvalidProjection("compound sequence sort overflow".into())
        })?);
        let element = descriptor
            .categories
            .iter()
            .find(|category| category.category == route.element)
            .and_then(|category| sort_ids.get(category.name.as_str()).copied())
            .ok_or_else(|| {
                InstallLanguageError::InvalidProjection("compound sequence element missing".into())
            })?;
        if declaration.name != route.sort_name
            || execution.sorts.get(sort_offset).map(|item| item.id) != Some(sort)
            || sort_ids.get(declaration.name.as_str()) != Some(&sort)
        {
            return Err(InstallLanguageError::InvalidProjection(
                "compound sequence sort coordinate mismatch".into(),
            ));
        }
        let constructor_index = descriptor
            .operators
            .len()
            .checked_add(index.checked_mul(2).ok_or_else(|| {
                InstallLanguageError::InvalidProjection(
                    "compound sequence constructor overflow".into(),
                )
            })?)
            .ok_or_else(|| {
                InstallLanguageError::InvalidProjection(
                    "compound sequence constructor overflow".into(),
                )
            })?;
        let mut installed = [TheoryConstructorId(0); 2];
        for (part, (name, domain)) in
            [(&route.nil_name, Vec::new()), (&route.cons_name, vec![element, sort])]
                .into_iter()
                .enumerate()
        {
            let offset = base
                .constructors
                .len()
                .checked_add(constructor_index.checked_add(part).ok_or_else(|| {
                    InstallLanguageError::InvalidProjection(
                        "compound sequence constructor overflow".into(),
                    )
                })?)
                .ok_or_else(|| {
                    InstallLanguageError::InvalidProjection(
                        "compound sequence constructor overflow".into(),
                    )
                })?;
            let id = TheoryConstructorId(u32::try_from(offset).map_err(|_| {
                InstallLanguageError::InvalidProjection(
                    "compound sequence constructor overflow".into(),
                )
            })?);
            let declared =
                payload
                    .constructors
                    .get(constructor_index.checked_add(part).ok_or_else(|| {
                        InstallLanguageError::InvalidProjection(
                            "compound sequence constructor overflow".into(),
                        )
                    })?);
            let compiled = execution.constructors.get(offset);
            if declared.map(|item| item.name.as_str()) != Some(name.as_str())
                || compiled.is_none_or(|item| {
                    item.id != id
                        || item.codomain != sort
                        || item.domain != domain
                        || item.grammar.is_some()
                })
            {
                return Err(InstallLanguageError::InvalidProjection(
                    "compound sequence Nil/Cons coordinate mismatch".into(),
                ));
            }
            installed[part] = id;
        }
        sequence_routes.push(InstalledHostSequenceRouteV2 {
            element_category: route.element,
            element,
            sort,
            nil: installed[0],
            cons: installed[1],
        });
    }
    Ok((sort_routes, constructor_routes, sequence_routes))
}

/// Bind every appended host sort and constructor of a complete (V3) profile
/// to its route. The host signature fills the projected suffix in order: the
/// category sorts, then the auxiliary sorts; the constructors of the
/// operators of non-literal categories, then the `None` and `Some`
/// constructors of the optional auxiliary sorts. Each one must sit at its
/// coordinate with its declared signature.
fn bind_complete_host_routes_v3(
    base: &TheorySemanticImageV1,
    projected: &ProjectedTheorySemanticImageV1,
    host: &crate::ProjectionHostCompleteProfileRecordV3,
) -> Result<InstalledHostRoutesV3, InstallLanguageError> {
    let invalid = |reason: &str| InstallLanguageError::InvalidProjection(reason.into());
    let payload = &host.payload;
    let signature = &payload.signature;
    let execution = &projected.execution;
    if execution.sorts.len() != base.sorts.len().saturating_add(signature.sorts.len())
        || execution.constructors.len()
            != base
                .constructors
                .len()
                .saturating_add(signature.constructors.len())
        || signature.sorts.len()
            != payload
                .categories
                .len()
                .saturating_add(payload.auxiliaries.len())
    {
        return Err(invalid("complete host signature does not exactly fill the projected suffix"));
    }
    let mut sort_ids = BTreeMap::new();
    let mut sorts = Vec::with_capacity(signature.sorts.len());
    for (index, declaration) in signature.sorts.iter().enumerate() {
        let offset = base.sorts.len().saturating_add(index);
        let sort = TheorySortId(
            u32::try_from(offset).map_err(|_| invalid("host sort coordinate overflow"))?,
        );
        if execution.sorts.get(offset).map(|item| item.id) != Some(sort)
            || sort_ids.insert(declaration.name.as_str(), sort).is_some()
        {
            return Err(invalid("complete host sort coordinate mismatch"));
        }
        sorts.push(sort);
    }
    let sort_of = |name: &String| {
        sort_ids
            .get(name.as_str())
            .copied()
            .ok_or_else(|| invalid("complete host constructor names an unknown sort"))
    };
    let mut constructors = Vec::with_capacity(signature.constructors.len());
    for (index, declaration) in signature.constructors.iter().enumerate() {
        let offset = base.constructors.len().saturating_add(index);
        let constructor = TheoryConstructorId(
            u32::try_from(offset).map_err(|_| invalid("host constructor coordinate overflow"))?,
        );
        let codomain = sort_of(&declaration.codomain)?;
        let mut domain = Vec::with_capacity(declaration.domain.len());
        for name in &declaration.domain {
            domain.push(sort_of(name)?);
        }
        match execution.constructors.get(offset) {
            Some(compiled)
                if compiled.id == constructor
                    && compiled.codomain == codomain
                    && compiled.domain == domain
                    && compiled.grammar.is_none() => {},
            _ => return Err(invalid("complete host constructor signature mismatch")),
        }
        constructors.push(constructor);
    }
    let (category_sorts, auxiliary_sorts) = sorts.split_at(payload.categories.len());
    let mut roster = constructors.into_iter();
    let mut operator_constructors = Vec::with_capacity(payload.operators.len());
    for route in &payload.operators {
        operator_constructors.push(match route.theory_constructor {
            Some(_) => Some(
                roster
                    .next()
                    .ok_or_else(|| invalid("complete host constructor roster is short"))?,
            ),
            None => None,
        });
    }
    let mut optional_constructors = Vec::with_capacity(payload.auxiliaries.len());
    for auxiliary in &payload.auxiliaries {
        optional_constructors.push(match auxiliary.is_optional() {
            true => match (roster.next(), roster.next()) {
                (Some(none), Some(some)) => Some([none, some]),
                _ => return Err(invalid("complete host constructor roster is short")),
            },
            false => None,
        });
    }
    if roster.next().is_some() {
        return Err(invalid("complete host constructor roster is long"));
    }
    Ok(InstalledHostRoutesV3 {
        category_sorts: category_sorts.to_vec(),
        auxiliary_sorts: auxiliary_sorts.to_vec(),
        operator_constructors,
        optional_constructors,
    })
}

pub struct InstalledLanguage {
    language: Arc<LanguageCoreV1>,
    parser: InstalledParser,
    semantic_image: Option<Arc<TheorySemanticImageV1>>,
    /// Exact original image retained when the executable image appends host
    /// projection rules. Cost(G) grades are checked only against this image.
    base_semantic_image: Option<Arc<TheorySemanticImageV1>>,
    cost_image: Option<InstalledValidatedCostImageV1>,
    projected: Option<InstalledProjectionBundle>,
    commitment: InstallCommitment,
    effect_rights: LanguageRights,
    capability_bindings: RuntimeCapabilityBindings,
    symbolic_template_cache: SymbolicTemplateCache,
    /// One artifact that a consumer crate derives from this installed language and retains
    /// with it. The installed language is immutable, so the artifact is a function of it.
    derived_artifact: OnceLock<Arc<dyn std::any::Any + Send + Sync>>,
}

#[derive(PartialEq)]
struct InstalledProjectionBundle {
    core: Arc<ProjectedLanguageCoreV1>,
    image: Arc<ProjectedTheorySemanticImageV1>,
    /// Computed once from this exact image at installation, and compared with
    /// the independent semantic-image commitment before publication.
    execution_fingerprint: [u8; 32],
    host_profile: InstalledHostProfileHandle,
    funding: Option<InstalledFundingProjectionBindingV2>,
    /// The checked coordinates of a complete (V3) host profile. `None` for a
    /// scalar or compound host profile.
    host_routes: Option<Arc<InstalledHostRoutesV3>>,
}

/// Sealed install-time funding interpretation identity, not a balance or
/// permit. Every use must recheck the live host handle and checked grade root.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InstalledFundingProjectionBindingV2 {
    pub selector: FundingProjectionSelectorV2,
    pub selector_fingerprint: [u8; 32],
    pub projection: u32,
    pub host_proc_sort: TheorySortId,
    /// Exact finite-generator induction premise for the first certified V2
    /// fragment.  This is not a host funding bound or a supply witness.
    pub finite_grade_roster: CheckedFiniteGradeRosterV2,
    /// Checked once against the immutable appended host signature. These IDs
    /// let the result projector build a generated typed tree without matching
    /// source strings or parsing exact-key bytes at runtime.
    pub host_sorts: Vec<InstalledHostSortRouteV2>,
    pub host_constructors: Vec<InstalledHostConstructorRouteV2>,
    pub host_sequences: Vec<InstalledHostSequenceRouteV2>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InstalledHostSortRouteV2 {
    pub sort: TheorySortId,
    pub category: CategoryId,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InstalledHostConstructorRouteV2 {
    pub constructor: TheoryConstructorId,
    pub category: CategoryId,
    pub host_constructor: ConstructorId,
    pub codomain: TheorySortId,
    pub domain: Vec<TheorySortId>,
    pub fields: Vec<SemanticFieldSchemaV1>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InstalledHostSequenceRouteV2 {
    pub element_category: CategoryId,
    pub element: TheorySortId,
    pub sort: TheorySortId,
    pub nil: TheoryConstructorId,
    pub cons: TheoryConstructorId,
}

/// The installed theory coordinates of a complete (V3) host profile, by
/// route. They are checked once against the appended host signature of the
/// projected image, so a host codec reads its sort and constructor IDs here
/// and never matches names at runtime.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InstalledHostRoutesV3 {
    /// The host sort of each category, by category index.
    pub category_sorts: Vec<TheorySortId>,
    /// The host sort of each auxiliary sort, in the order of the record.
    pub auxiliary_sorts: Vec<TheorySortId>,
    /// The host constructor of each operator, by operator index. `None` for
    /// the operator of a literal category.
    pub operator_constructors: Vec<Option<TheoryConstructorId>>,
    /// The `None` and `Some` constructors of each optional auxiliary sort, by
    /// auxiliary index. `None` for the other auxiliary sorts.
    pub optional_constructors: Vec<Option<[TheoryConstructorId; 2]>>,
}

/// Sealed Arc-owned projected image validated at installation. The kernel may
/// reuse its fingerprint only for this exact Arc allocation; an equal but
/// independently supplied image still takes the accounted hash path.
pub struct VerifiedProjectedImageV1 {
    image: Arc<ProjectedTheorySemanticImageV1>,
    execution_fingerprint: [u8; 32],
}

impl VerifiedProjectedImageV1 {
    pub fn image(&self) -> &ProjectedTheorySemanticImageV1 {
        &self.image
    }

    pub fn execution_fingerprint(&self) -> [u8; 32] {
        self.execution_fingerprint
    }

    pub fn same_image(&self, image: &ProjectedTheorySemanticImageV1) -> bool {
        std::ptr::eq(self.image.as_ref(), image)
    }
}

impl InstalledLanguage {
    pub fn core(&self) -> &GrammarCoreV1 {
        &self.language.grammar
    }

    /// Returns the artifact of type `T` that a consumer crate retained with this installed
    /// language. The result is `None` when no artifact of that type is retained.
    pub fn derived_artifact<T: std::any::Any + Send + Sync>(&self) -> Option<Arc<T>> {
        self.derived_artifact
            .get()
            .and_then(|retained| Arc::clone(retained).downcast::<T>().ok())
    }

    /// Retains one artifact that a consumer crate derived from this installed language.
    ///
    /// The installed language is immutable. The artifact is therefore a function of it, and
    /// two derivations give equal artifacts. The first retained artifact stays for the life
    /// of the installed language. The result is the retained artifact when it has type `T`.
    /// When the installed language retains an artifact of another type, the result is the
    /// given artifact, and the installed language does not retain it.
    pub fn retain_derived_artifact<T: std::any::Any + Send + Sync>(
        &self,
        artifact: Arc<T>,
    ) -> Arc<T> {
        let retained = self
            .derived_artifact
            .get_or_init(|| -> Arc<dyn std::any::Any + Send + Sync> { artifact.clone() });
        Arc::clone(retained).downcast::<T>().unwrap_or(artifact)
    }

    pub fn language_core(&self) -> &LanguageCoreV1 {
        &self.language
    }

    pub fn semantic_image(&self) -> Option<&TheorySemanticImageV1> {
        self.semantic_image.as_deref()
    }

    pub fn base_semantic_image(&self) -> Option<&TheorySemanticImageV1> {
        self.base_semantic_image
            .as_deref()
            .or_else(|| self.semantic_image())
    }

    pub fn cost_image(&self) -> Option<&CostImageV1> {
        self.cost_image
            .as_ref()
            .map(InstalledValidatedCostImageV1::image)
    }

    /// Borrow the install-time-validated immutable source and image only when
    /// the admission profile and install commitment still match. No full
    /// semantic-image traversal or fingerprint recomputation occurs per call.
    /// An absent Cost(G) image is an error, never a zero-cost result.
    pub fn verified_cost_image(
        &self,
        limits: TheoryImageAdmissionLimits,
    ) -> Result<Option<VerifiedCostImageV1<'_>>, CostImageError> {
        if self.language.theory.cost.is_none() {
            return Ok(None);
        }
        let witness = self
            .cost_image
            .as_ref()
            .ok_or(CostImageError::MissingInstalledImage)?;
        if let Some(projected) = self.projected_image() {
            if projected.base_image_fingerprint != witness.image().semantic_image_fingerprint {
                return Err(CostImageError::FingerprintMismatch("projected base image"));
            }
        }
        if self.commitment.semantic_limits_fingerprint != Some(witness.limits_fingerprint()) {
            return Err(CostImageError::FingerprintMismatch("install admission profile"));
        }
        if self.commitment.cost_image_fingerprint != Some(witness.fingerprint()) {
            return Err(CostImageError::FingerprintMismatch("install commitment"));
        }
        witness.verified(limits).map(Some)
    }

    pub fn projected_core(&self) -> Option<&ProjectedLanguageCoreV1> {
        self.projected.as_ref().map(|bundle| bundle.core.as_ref())
    }

    pub fn projected_image(&self) -> Option<&ProjectedTheorySemanticImageV1> {
        self.projected.as_ref().map(|bundle| bundle.image.as_ref())
    }

    pub fn verified_projected_image(&self) -> Option<VerifiedProjectedImageV1> {
        let bundle = self.projected.as_ref()?;
        (self.commitment.semantic_image_fingerprint == Some(bundle.execution_fingerprint)).then(
            || VerifiedProjectedImageV1 {
                image: Arc::clone(&bundle.image),
                execution_fingerprint: bundle.execution_fingerprint,
            },
        )
    }

    pub fn projected_host_profile(&self) -> Option<&InstalledHostProfileHandle> {
        self.projected.as_ref().map(|bundle| &bundle.host_profile)
    }

    /// The checked theory coordinates of the complete (V3) host profile of
    /// the projections, when they bind one.
    pub fn projected_host_routes(&self) -> Option<&InstalledHostRoutesV3> {
        self.projected.as_ref()?.host_routes.as_deref()
    }

    pub fn funding_projection_v2(&self) -> Option<&InstalledFundingProjectionBindingV2> {
        let bundle = self.projected.as_ref()?;
        let binding = bundle.funding.as_ref()?;
        (self.commitment.funding_selector_fingerprint == Some(binding.selector_fingerprint))
            .then_some(binding)
    }

    pub fn commitment(&self) -> &InstallCommitment {
        &self.commitment
    }

    pub fn parser_image(&self) -> Option<&ParserImageV1> {
        match &self.parser {
            InstalledParser::Runtime { image, .. } => Some(image),
            InstalledParser::Static(_) => None,
        }
    }

    pub fn runtime_parser_context(
        &self,
    ) -> Option<(RuntimeParserAdmission<'_>, &dyn RuntimeParserBackend)> {
        match &self.parser {
            InstalledParser::Runtime { image, admission_limits, backend, .. } => Some((
                RuntimeParserAdmission {
                    grammar: &self.language.grammar,
                    image,
                    limits: *admission_limits,
                },
                backend.as_ref(),
            )),
            InstalledParser::Static(_) => None,
        }
    }

    fn operation_rights(&self, base: &[LanguageRight]) -> Vec<LanguageRight> {
        let mut rights = Vec::with_capacity(base.len() + self.effect_rights.0.len());
        for right in base.iter().copied().chain(self.effect_rights.iter()) {
            if !rights.contains(&right) {
                rights.push(right);
            }
        }
        rights
    }

    fn parse(
        &self,
        source: &str,
        category: Option<CategoryId>,
        host: &dyn RuntimeHost,
        policy: RuntimePolicy,
    ) -> Result<Vec<WeightedParse>, RuntimeError> {
        match &self.parser {
            InstalledParser::Runtime { image, admission_limits, backend, .. } => {
                let policy = self.effective_runtime_policy(policy);
                let admission = RuntimeParserAdmission {
                    grammar: &self.language.grammar,
                    image,
                    limits: *admission_limits,
                };
                let parser = RuntimeParser::from_admission_with_bindings(
                    admission,
                    host,
                    policy,
                    self.capability_bindings.clone(),
                )?;
                parser.validate_category(category)?;
                let session = parser.lexical_session(source)?;
                backend.parse(&session, category, policy)
            },
            InstalledParser::Static(adapter) => adapter.parse(source, category, host, policy),
        }
    }

    fn parse_template_uncached(
        &self,
        pieces: &[RuntimeTemplatePiece],
        holes: &[RuntimeTemplateHole],
        category: Option<CategoryId>,
        host: &dyn RuntimeHost,
        policy: RuntimePolicy,
    ) -> Result<Vec<WeightedParse>, RuntimeError> {
        match &self.parser {
            InstalledParser::Runtime { image, admission_limits, backend, .. } => {
                let policy = self.effective_runtime_policy(policy);
                let admission = RuntimeParserAdmission {
                    grammar: &self.language.grammar,
                    image,
                    limits: *admission_limits,
                };
                let parser = RuntimeParser::from_admission_with_bindings(
                    admission,
                    host,
                    policy,
                    self.capability_bindings.clone(),
                )?;
                parser.validate_category(category)?;
                let session = parser.lexical_template_session(pieces, holes)?;
                let parsed = backend.parse(&session, category, policy)?;
                crate::runtime::consistent_template_parses(parsed, holes)
            },
            InstalledParser::Static(adapter) => {
                adapter.parse_template(pieces, holes, category, host, policy)
            },
        }
    }

    fn template_semantic_commitments(
        &self,
        host: &dyn RuntimeHost,
    ) -> Option<TemplateSemanticCommitments> {
        let parser = match &self.parser {
            InstalledParser::Runtime { epoch, .. } => *epoch,
            InstalledParser::Static(adapter) => adapter.template_cache_commitment()?,
        };
        Some(TemplateSemanticCommitments {
            parser,
            host: host.semantic_cache_commitment()?,
        })
    }

    fn effective_runtime_policy(&self, mut policy: RuntimePolicy) -> RuntimePolicy {
        let limits = self.language.grammar.limits;
        policy.max_input_bytes = policy.max_input_bytes.min(limits.max_input_bytes);
        policy.max_parse_items = policy.max_parse_items.min(limits.max_parse_items);
        policy.max_forest_nodes = policy.max_forest_nodes.min(limits.max_forest_nodes);
        policy.max_semantic_results = policy.max_semantic_results.min(limits.max_semantic_results);
        policy
    }

    fn parse_template(
        &self,
        pieces: &[RuntimeTemplatePiece],
        holes: &[RuntimeTemplateHole],
        category: Option<CategoryId>,
        host: &dyn RuntimeHost,
        policy: RuntimePolicy,
    ) -> Result<Vec<WeightedParse>, RuntimeError> {
        let Some(commitments) = self.template_semantic_commitments(host) else {
            return self.parse_template_uncached(pieces, holes, category, host, policy);
        };
        let capacity =
            usize::try_from(policy.max_symbolic_template_cache_entries).unwrap_or(usize::MAX);
        let max_weight =
            usize::try_from(policy.max_symbolic_template_cache_weight).unwrap_or(usize::MAX);
        if capacity == 0 || max_weight == 0 {
            return self.parse_template_uncached(pieces, holes, category, host, policy);
        }
        let key = self.symbolic_template_cache_key(commitments, pieces, holes, category, policy);
        match self
            .symbolic_template_cache
            .probe(key, capacity, max_weight)
        {
            SymbolicTemplateCacheProbe::Hit(parses) => {
                if self.template_semantic_commitments(host) == Some(commitments) {
                    Ok(parses.as_ref().clone())
                } else {
                    self.parse_template_uncached(pieces, holes, category, host, policy)
                }
            },
            SymbolicTemplateCacheProbe::Bypass => {
                self.parse_template_uncached(pieces, holes, category, host, policy)
            },
            SymbolicTemplateCacheProbe::Flight(flight) => self.run_template_flight(
                key,
                flight,
                commitments,
                pieces,
                holes,
                category,
                host,
                policy,
                capacity,
                max_weight,
            ),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn run_template_flight(
        &self,
        key: SymbolicTemplateCacheKey,
        flight: Arc<SymbolicTemplateFlight>,
        commitments: TemplateSemanticCommitments,
        pieces: &[RuntimeTemplatePiece],
        holes: &[RuntimeTemplateHole],
        category: Option<CategoryId>,
        host: &dyn RuntimeHost,
        policy: RuntimePolicy,
        capacity: usize,
        max_weight: usize,
    ) -> Result<Vec<WeightedParse>, RuntimeError> {
        let requester = std::thread::current().id();
        loop {
            let mut state = recover_lock(&flight.state);
            match &*state {
                SymbolicTemplateFlightState::Idle => {
                    *state = SymbolicTemplateFlightState::Running(requester);
                    drop(state);
                    break;
                },
                SymbolicTemplateFlightState::Running(owner) if *owner == requester => {
                    return Err(RuntimeError::TemplateCacheCycle);
                },
                SymbolicTemplateFlightState::Running(_) => {
                    state = flight
                        .ready
                        .wait(state)
                        .unwrap_or_else(std::sync::PoisonError::into_inner);
                    drop(state);
                },
                SymbolicTemplateFlightState::Complete(outcome) => {
                    if self.template_semantic_commitments(host) != Some(commitments) {
                        drop(state);
                        return self.parse_template_uncached(pieces, holes, category, host, policy);
                    }
                    return match outcome {
                        SymbolicTemplateFlightOutcome::Stable(result) => result
                            .as_ref()
                            .map(|parses| parses.as_ref().clone())
                            .map_err(Clone::clone),
                        SymbolicTemplateFlightOutcome::RetryUncached => {
                            drop(state);
                            self.parse_template_uncached(pieces, holes, category, host, policy)
                        },
                    };
                },
            }
        }

        let parsed = self
            .parse_template_uncached(pieces, holes, category, host, policy)
            .map(Arc::new);
        let stable = self.template_semantic_commitments(host) == Some(commitments);
        if stable {
            if let Ok(parses) = &parsed {
                self.symbolic_template_cache.retain_success(
                    key,
                    parses.clone(),
                    capacity,
                    max_weight,
                );
            }
        }
        {
            let mut state = recover_lock(&flight.state);
            *state = SymbolicTemplateFlightState::Complete(if stable {
                SymbolicTemplateFlightOutcome::Stable(parsed.clone())
            } else {
                SymbolicTemplateFlightOutcome::RetryUncached
            });
            flight.ready.notify_all();
        }
        self.symbolic_template_cache.remove_flight(key, &flight);
        parsed.map(|parses| parses.as_ref().clone())
    }

    fn symbolic_template_cache_key(
        &self,
        commitments: TemplateSemanticCommitments,
        pieces: &[RuntimeTemplatePiece],
        holes: &[RuntimeTemplateHole],
        category: Option<CategoryId>,
        policy: RuntimePolicy,
    ) -> SymbolicTemplateCacheKey {
        let mut hasher = blake3::Hasher::new();
        hash_cache_field(&mut hasher, b"mettail-symbolic-template-cache-key/1");
        hash_cache_field(&mut hasher, &self.commitment.language_fingerprint);
        match &self.commitment.parser_kind {
            InstalledParserKind::RuntimeImage => hash_cache_field(&mut hasher, b"runtime"),
            InstalledParserKind::StaticTyped { adapter_abi } => {
                hash_cache_field(&mut hasher, b"static");
                hash_cache_field(&mut hasher, adapter_abi.as_bytes());
            },
        }
        hash_cache_field(&mut hasher, self.commitment.compiler_abi.as_bytes());
        hash_cache_field(&mut hasher, self.commitment.unicode_abi.as_bytes());
        hash_cache_field(&mut hasher, self.commitment.capability_abi.as_bytes());
        hash_cache_field(&mut hasher, &self.commitment.capability_manifest_fingerprint);
        hash_cache_field(&mut hasher, &self.commitment.policy_fingerprint);
        for right in self.commitment.effect_rights.iter() {
            hash_cache_field(&mut hasher, right.name().as_bytes());
        }
        hash_cache_field(&mut hasher, &commitments.parser);
        hash_cache_field(&mut hasher, &commitments.host);
        hash_cache_field(&mut hasher, &policy.max_input_bytes.to_be_bytes());
        hash_cache_field(&mut hasher, &policy.max_parse_items.to_be_bytes());
        hash_cache_field(&mut hasher, &policy.max_forest_nodes.to_be_bytes());
        hash_cache_field(&mut hasher, &policy.max_semantic_results.to_be_bytes());
        hash_cache_field(&mut hasher, &policy.max_capture_bindings.to_be_bytes());
        hash_cache_field(&mut hasher, &policy.max_symbolic_template_cache_entries.to_be_bytes());
        hash_cache_field(&mut hasher, &policy.max_symbolic_template_cache_weight.to_be_bytes());
        hash_cache_field(&mut hasher, &policy.max_lexer_mode_depth.to_be_bytes());
        hash_cache_field(&mut hasher, &policy.max_foreign_nesting.to_be_bytes());
        hash_cache_field(&mut hasher, &policy.max_lexer_states.to_be_bytes());
        hash_cache_field(&mut hasher, &policy.max_lexer_edges.to_be_bytes());
        hash_cache_field(&mut hasher, &policy.max_lexer_work.to_be_bytes());
        match category {
            Some(category) => {
                hash_cache_field(&mut hasher, b"category");
                hash_cache_field(&mut hasher, &category.0.to_be_bytes());
            },
            None => hash_cache_field(&mut hasher, b"default-category"),
        }
        hash_cache_field(&mut hasher, &(pieces.len() as u64).to_be_bytes());
        for piece in pieces {
            match piece {
                RuntimeTemplatePiece::Text(text) => {
                    hash_cache_field(&mut hasher, b"text");
                    hash_cache_field(&mut hasher, text.as_bytes());
                },
                RuntimeTemplatePiece::Hole(id) => {
                    hash_cache_field(&mut hasher, b"hole");
                    hash_cache_field(&mut hasher, &id.to_be_bytes());
                },
            }
        }
        hash_cache_field(&mut hasher, &(holes.len() as u64).to_be_bytes());
        for hole in holes {
            hash_cache_field(&mut hasher, &hole.id.to_be_bytes());
            match hole.category {
                Some(category) => {
                    hash_cache_field(&mut hasher, b"typed");
                    hash_cache_field(&mut hasher, &category.0.to_be_bytes());
                },
                None => hash_cache_field(&mut hasher, b"inferred"),
            }
        }
        *hasher.finalize().as_bytes()
    }
}

fn hash_cache_field(hasher: &mut blake3::Hasher, bytes: &[u8]) {
    hasher.update(&(bytes.len() as u64).to_be_bytes());
    hasher.update(bytes);
}

struct InstalledEntry {
    id: u64,
    epoch: u64,
    revoked: bool,
    maximum_rights: LanguageRights,
    seal: Arc<HandleSeal>,
    language: Arc<InstalledLanguage>,
}

#[derive(Default)]
struct InstalledState {
    next_entry_id: u64,
    entries: BTreeMap<[u8; 32], InstalledEntry>,
    host_profiles: BTreeMap<[u8; 32], host_profile::HostProfileEntry>,
    compound_host_profiles: BTreeMap<[u8; 32], host_profile::CompoundHostProfileEntry>,
    complete_host_profiles: BTreeMap<[u8; 32], host_profile::CompleteHostProfileEntryV3>,
}

impl InstalledState {
    fn authorizes_host_profile(
        &self,
        registry_id: u64,
        handle: &InstalledHostProfileHandle,
        right: LanguageRight,
    ) -> bool {
        self.host_profiles
            .get(&handle.fingerprint())
            .is_some_and(|entry| entry.authorizes(registry_id, handle, right))
            || self
                .compound_host_profiles
                .get(&handle.fingerprint())
                .is_some_and(|entry| entry.authorizes(registry_id, handle, right))
            || self
                .complete_host_profiles
                .get(&handle.fingerprint())
                .is_some_and(|entry| entry.authorizes(registry_id, handle, right))
    }

    fn contains_host_profile(&self, fingerprint: [u8; 32]) -> bool {
        self.host_profiles.contains_key(&fingerprint)
            || self.compound_host_profiles.contains_key(&fingerprint)
            || self.complete_host_profiles.contains_key(&fingerprint)
    }
}

/// Fingerprint-indexed table shared by dynamic and compile-time grammars.
/// Validation and compilation occur before the write lock; the final duplicate
/// check and publication are one atomic commit.
pub struct InstalledLanguageTable {
    registry_id: u64,
    state: RwLock<InstalledState>,
    runtime_factory: Option<Arc<dyn RuntimeParserFactory>>,
    projection_compiler: Option<Arc<dyn ProjectionImageCompiler>>,
    funding_projection_verifier: Option<Arc<dyn FundingProjectionVerifierV2>>,
}

impl Default for InstalledLanguageTable {
    fn default() -> Self {
        Self::new()
    }
}

impl InstalledLanguageTable {
    pub fn new() -> Self {
        let registry_id = NEXT_REGISTRY_ID.fetch_add(1, Ordering::Relaxed);
        assert!(registry_id != 0, "installed-language registry identifier exhausted");
        Self {
            registry_id,
            state: RwLock::new(InstalledState::default()),
            runtime_factory: None,
            projection_compiler: None,
            funding_projection_verifier: None,
        }
    }

    /// Supply the runtime implementation without adding an upward dependency
    /// to grammar-core. `new()` remains valid for static-only installations.
    pub fn with_runtime_factory(factory: Arc<dyn RuntimeParserFactory>) -> Self {
        Self {
            runtime_factory: Some(factory),
            ..Self::new()
        }
    }

    pub fn with_runtime_and_projection_compiler(
        factory: Arc<dyn RuntimeParserFactory>,
        compiler: Arc<dyn ProjectionImageCompiler>,
    ) -> Self {
        Self {
            runtime_factory: Some(factory),
            projection_compiler: Some(compiler),
            ..Self::new()
        }
    }

    pub fn with_runtime_projection_and_funding_verifier(
        factory: Arc<dyn RuntimeParserFactory>,
        compiler: Arc<dyn ProjectionImageCompiler>,
        verifier: Arc<dyn FundingProjectionVerifierV2>,
    ) -> Self {
        Self {
            runtime_factory: Some(factory),
            projection_compiler: Some(compiler),
            funding_projection_verifier: Some(verifier),
            ..Self::new()
        }
    }

    pub fn installed_count(&self) -> Result<usize, LanguageAccessError> {
        self.state
            .read()
            .map(|state| {
                state
                    .entries
                    .values()
                    .filter(|entry| !entry.revoked)
                    .count()
            })
            .map_err(|_| LanguageAccessError::Poisoned)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn install_runtime(
        &self,
        core: GrammarCoreV1,
        image: ParserImageV1,
        granted_rights: LanguageRights,
        compiler_abi: &str,
        unicode_abi: &str,
        capability_abi: &str,
        policy_fingerprint: [u8; 32],
    ) -> Result<InstalledLanguageGrant, InstallLanguageError> {
        self.install_runtime_batch(
            vec![RuntimeLanguageInstall { core, image, granted_rights }],
            compiler_abi,
            unicode_abi,
            capability_abi,
            policy_fingerprint,
        )?
        .into_iter()
        .next()
        .ok_or(InstallLanguageError::EmptyBatch)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn install_runtime_with_host(
        &self,
        core: GrammarCoreV1,
        image: ParserImageV1,
        granted_rights: LanguageRights,
        compiler_abi: &str,
        unicode_abi: &str,
        capability_abi: &str,
        policy_fingerprint: [u8; 32],
        host: &dyn RuntimeHost,
    ) -> Result<InstalledLanguageGrant, InstallLanguageError> {
        self.install_runtime_batch_with_host(
            vec![RuntimeLanguageInstall { core, image, granted_rights }],
            compiler_abi,
            unicode_abi,
            capability_abi,
            policy_fingerprint,
            host,
        )?
        .into_iter()
        .next()
        .ok_or(InstallLanguageError::EmptyBatch)
    }

    /// Admit every image before acquiring the table lock, then publish the
    /// entire set in one commit. A conflict, malformed image, or identifier
    /// exhaustion leaves both new entries and rights ceilings unchanged.
    pub fn install_runtime_batch(
        &self,
        requests: Vec<RuntimeLanguageInstall>,
        compiler_abi: &str,
        unicode_abi: &str,
        capability_abi: &str,
        policy_fingerprint: [u8; 32],
    ) -> Result<Vec<InstalledLanguageGrant>, InstallLanguageError> {
        self.install_runtime_batch_with_host(
            requests,
            compiler_abi,
            unicode_abi,
            capability_abi,
            policy_fingerprint,
            &DefaultRuntimeHost,
        )
    }

    /// Resolve and revalidate every external callback manifest before taking
    /// the table lock. The full batch either publishes with exact bindings or
    /// leaves the table unchanged.
    pub fn install_runtime_batch_with_host(
        &self,
        requests: Vec<RuntimeLanguageInstall>,
        compiler_abi: &str,
        unicode_abi: &str,
        capability_abi: &str,
        policy_fingerprint: [u8; 32],
        host: &dyn RuntimeHost,
    ) -> Result<Vec<InstalledLanguageGrant>, InstallLanguageError> {
        let requests = requests
            .into_iter()
            .map(|request| RuntimeLanguageBundleInstall {
                language: LanguageCoreV1::structural(request.core),
                parser_image: request.image,
                semantic_image: None,
                projected: None,
                granted_rights: request.granted_rights,
            })
            .collect();
        self.install_runtime_language_batch_with_host(
            requests,
            compiler_abi,
            unicode_abi,
            capability_abi,
            policy_fingerprint,
            ParserImageAdmissionLimits::default(),
            None,
            host,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn install_executable_runtime(
        &self,
        language: LanguageCoreV1,
        parser_image: ParserImageV1,
        semantic_image: TheorySemanticImageV1,
        granted_rights: LanguageRights,
        compiler_abi: &str,
        unicode_abi: &str,
        capability_abi: &str,
        policy_fingerprint: [u8; 32],
        semantic_limits: TheoryImageAdmissionLimits,
    ) -> Result<InstalledLanguageGrant, InstallLanguageError> {
        self.install_executable_runtime_batch(
            vec![ExecutableLanguageInstall {
                language,
                parser_image,
                semantic_image,
                granted_rights,
            }],
            compiler_abi,
            unicode_abi,
            capability_abi,
            policy_fingerprint,
            semantic_limits,
        )?
        .into_iter()
        .next()
        .ok_or(InstallLanguageError::EmptyBatch)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn install_executable_runtime_batch(
        &self,
        requests: Vec<ExecutableLanguageInstall>,
        compiler_abi: &str,
        unicode_abi: &str,
        capability_abi: &str,
        policy_fingerprint: [u8; 32],
        semantic_limits: TheoryImageAdmissionLimits,
    ) -> Result<Vec<InstalledLanguageGrant>, InstallLanguageError> {
        self.install_executable_runtime_batch_with_host(
            requests,
            compiler_abi,
            unicode_abi,
            capability_abi,
            policy_fingerprint,
            semantic_limits,
            &DefaultRuntimeHost,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn install_executable_runtime_batch_with_host(
        &self,
        requests: Vec<ExecutableLanguageInstall>,
        compiler_abi: &str,
        unicode_abi: &str,
        capability_abi: &str,
        policy_fingerprint: [u8; 32],
        semantic_limits: TheoryImageAdmissionLimits,
        host: &dyn RuntimeHost,
    ) -> Result<Vec<InstalledLanguageGrant>, InstallLanguageError> {
        self.install_executable_runtime_batch_with_artifact_limits_and_host(
            requests,
            compiler_abi,
            unicode_abi,
            capability_abi,
            policy_fingerprint,
            ParserImageAdmissionLimits::default(),
            semantic_limits,
            host,
        )
    }

    /// Admit parser and semantic artifacts under the exact host policy, then
    /// publish the complete batch atomically.
    #[allow(clippy::too_many_arguments)]
    pub fn install_executable_runtime_batch_with_artifact_limits_and_host(
        &self,
        requests: Vec<ExecutableLanguageInstall>,
        compiler_abi: &str,
        unicode_abi: &str,
        capability_abi: &str,
        policy_fingerprint: [u8; 32],
        parser_limits: ParserImageAdmissionLimits,
        semantic_limits: TheoryImageAdmissionLimits,
        host: &dyn RuntimeHost,
    ) -> Result<Vec<InstalledLanguageGrant>, InstallLanguageError> {
        let requests = requests
            .into_iter()
            .map(|request| RuntimeLanguageBundleInstall {
                language: request.language,
                parser_image: request.parser_image,
                semantic_image: Some(request.semantic_image),
                projected: None,
                granted_rights: request.granted_rights,
            })
            .collect();
        self.install_runtime_language_batch_with_host(
            requests,
            compiler_abi,
            unicode_abi,
            capability_abi,
            policy_fingerprint,
            parser_limits,
            Some(semantic_limits),
            host,
        )
    }

    /// Compile and publish projected guests under the same parser/runtime
    /// factory and atomic table commit as ordinary languages. The compiler is
    /// trusted node code injected into this table, never a callback from DDL.
    #[allow(clippy::too_many_arguments)]
    pub fn install_projected_runtime_batch_with_artifact_limits_and_host(
        &self,
        requests: Vec<ExecutableProjectedLanguageInstall>,
        compiler_abi: &str,
        unicode_abi: &str,
        capability_abi: &str,
        policy_fingerprint: [u8; 32],
        parser_limits: ParserImageAdmissionLimits,
        semantic_limits: TheoryImageAdmissionLimits,
        host: &dyn RuntimeHost,
    ) -> Result<Vec<InstalledLanguageGrant>, InstallLanguageError> {
        self.install_executable_mixed_runtime_batch_with_artifact_limits_and_host(
            requests
                .into_iter()
                .map(ExecutableLanguageInstallRequest::Projected)
                .collect(),
            compiler_abi,
            unicode_abi,
            capability_abi,
            policy_fingerprint,
            parser_limits,
            semantic_limits,
            host,
        )
    }

    /// Install only V2 selected funding projections. An unconfigured trusted
    /// proof verifier refuses the entire atomic batch; V1 projection installs
    /// retain their original independent path and fingerprint.
    #[allow(clippy::too_many_arguments)]
    pub fn install_funding_projected_runtime_batch_v2_with_artifact_limits_and_host(
        &self,
        requests: Vec<ExecutableFundingProjectedLanguageInstallV2>,
        compiler_abi: &str,
        unicode_abi: &str,
        capability_abi: &str,
        policy_fingerprint: [u8; 32],
        parser_limits: ParserImageAdmissionLimits,
        semantic_limits: TheoryImageAdmissionLimits,
        host: &dyn RuntimeHost,
    ) -> Result<Vec<InstalledLanguageGrant>, InstallLanguageError> {
        self.install_executable_mixed_runtime_batch_with_artifact_limits_and_host(
            requests
                .into_iter()
                .map(ExecutableLanguageInstallRequest::FundingProjectedV2)
                .collect(),
            compiler_abi,
            unicode_abi,
            capability_abi,
            policy_fingerprint,
            parser_limits,
            semantic_limits,
            host,
        )
    }

    /// One atomic transaction for mixed ordinary/projected Module exports.
    #[allow(clippy::too_many_arguments)]
    pub fn install_executable_mixed_runtime_batch_with_artifact_limits_and_host(
        &self,
        requests: Vec<ExecutableLanguageInstallRequest>,
        compiler_abi: &str,
        unicode_abi: &str,
        capability_abi: &str,
        policy_fingerprint: [u8; 32],
        parser_limits: ParserImageAdmissionLimits,
        semantic_limits: TheoryImageAdmissionLimits,
        host: &dyn RuntimeHost,
    ) -> Result<Vec<InstalledLanguageGrant>, InstallLanguageError> {
        let requests = requests
            .into_iter()
            .map(|request| match request {
                ExecutableLanguageInstallRequest::Legacy(request) => RuntimeLanguageBundleInstall {
                    language: request.language,
                    parser_image: request.parser_image,
                    semantic_image: Some(request.semantic_image),
                    projected: None,
                    granted_rights: request.granted_rights,
                },
                ExecutableLanguageInstallRequest::Projected(request) => {
                    RuntimeLanguageBundleInstall {
                        language: request.projected.base.clone(),
                        parser_image: request.parser_image,
                        semantic_image: None,
                        projected: Some(ProjectedBundleInstall {
                            core: request.projected,
                            host_profile: request.host_profile,
                            funding_selector: None,
                        }),
                        granted_rights: request.granted_rights,
                    }
                },
                ExecutableLanguageInstallRequest::FundingProjectedV2(request) => {
                    RuntimeLanguageBundleInstall {
                        language: request.projected.base.clone(),
                        parser_image: request.parser_image,
                        semantic_image: None,
                        projected: Some(ProjectedBundleInstall {
                            core: request.projected,
                            host_profile: request.host_profile,
                            funding_selector: Some(request.selector),
                        }),
                        granted_rights: request.granted_rights,
                    }
                },
            })
            .collect();
        self.install_runtime_language_batch_with_host(
            requests,
            compiler_abi,
            unicode_abi,
            capability_abi,
            policy_fingerprint,
            parser_limits,
            Some(semantic_limits),
            host,
        )
    }

    fn compile_bound_projection(
        &self,
        projected: ProjectedBundleInstall,
        base: &LanguageCoreV1,
        limits: TheoryImageAdmissionLimits,
    ) -> Result<
        (
            [u8; 32],
            TheorySemanticImageV1,
            TheorySemanticImageV1,
            InstalledProjectionBundle,
        ),
        InstallLanguageError,
    > {
        projected
            .core
            .validate_header()
            .map_err(|error| InstallLanguageError::InvalidProjection(format!("{error:?}")))?;
        if projected.core.base != *base {
            return Err(InstallLanguageError::InvalidProjection(
                "projected base differs from the admitted parser language".into(),
            ));
        }
        let compound_profile = if projected.funding_selector.is_some() {
            Some(
                self.authorize_compound_host_profile_v2(
                    &projected.host_profile,
                    &[LanguageRight::Bridge],
                )
                .map_err(InstallLanguageError::HostProfile)?,
            )
        } else {
            None
        };
        // A complete (V3) binding is chosen by its handle. A funding selector
        // stays on the compound (V2) profile.
        let complete_profile = if compound_profile.is_none()
            && self
                .holds_complete_host_profile(&projected.host_profile)
                .map_err(InstallLanguageError::HostProfile)?
        {
            Some(
                self.authorize_complete_host_profile_v3(
                    &projected.host_profile,
                    &[LanguageRight::Bridge],
                )
                .map_err(InstallLanguageError::HostProfile)?,
            )
        } else {
            None
        };
        let signature = if let Some(profile) = &compound_profile {
            profile.raw_signature().map_err(|error| {
                InstallLanguageError::InvalidProjection(format!(
                    "compound host signature: {error:?}"
                ))
            })?
        } else if let Some(profile) = &complete_profile {
            profile.raw_signature().map_err(|error| {
                InstallLanguageError::InvalidProjection(format!(
                    "complete host signature: {error:?}"
                ))
            })?
        } else {
            self.authorize_host_profile(&projected.host_profile, &[LanguageRight::Bridge])
                .map_err(InstallLanguageError::HostProfile)?
                .raw_signature()
                .map_err(|error| {
                    InstallLanguageError::InvalidProjection(format!("host signature: {error:?}"))
                })?
        };
        let compiler = self
            .projection_compiler
            .as_ref()
            .ok_or(InstallLanguageError::MissingProjectionCompiler)?;
        let (base_image, image) = compiler
            .compile_projected(&projected.core, &signature, limits)
            .map_err(InstallLanguageError::InvalidProjection)?;
        base_image
            .validate(base, limits)
            .map_err(InstallLanguageError::InvalidTheoryImage)?;
        let fingerprint = projected
            .core
            .fingerprint()
            .map_err(|error| InstallLanguageError::InvalidProjection(error.to_string()))?;
        if image.abi != PROJECTED_THEORY_IMAGE_ABI_V1
            || image.projected_language_fingerprint != fingerprint
            || image.execution.language_fingerprint != fingerprint
            || image.host_signature_fingerprint != signature.signature_fingerprint
            || image.host_codec_profile_fingerprint != signature.codec_profile_fingerprint
            || !projected_retains_exact_base(&image, &base_image)
                .map_err(InstallLanguageError::InvalidTheoryImage)?
        {
            return Err(InstallLanguageError::InvalidProjection(
                "trusted compiler returned an image for a different guest or host".into(),
            ));
        }
        // The complete host signature is the appended suffix of the image.
        // Bind each route to its theory coordinates once, here.
        let host_routes = match &complete_profile {
            Some(profile) => {
                Some(Arc::new(bind_complete_host_routes_v3(&base_image, &image, profile.record())?))
            },
            None => None,
        };
        let funding = if let Some(selector) = projected.funding_selector {
            let selected = selector
                .validate_declaration(&projected.core)
                .map_err(|error| {
                    InstallLanguageError::InvalidProjection(format!("funding selector: {error:?}"))
                })?;
            // The host resource logic consumes a canonical process, not a
            // scalar signature or a Boolean stand-in. A later carrier ABI
            // may generalize this only with a separately reviewed lowering.
            if selector.host_demand_category != "Proc" {
                return Err(InstallLanguageError::InvalidProjection(
                    "funding selector must end at the host Proc carrier".into(),
                ));
            }
            let projection = u32::try_from(selected).map_err(|_| {
                InstallLanguageError::InvalidProjection(
                    "funding selector coordinate overflow".into(),
                )
            })?;
            let mut relations = image.relations.iter().filter(|relation| {
                relation.projection == projection
                    && relation.direction == ProjectionDirectionV1::GuestToHost
            });
            if relations.next().is_none() || relations.next().is_some() {
                return Err(InstallLanguageError::InvalidProjection(
                    "funding selector has no unique compiled relation".into(),
                ));
            }
            let verifier = self.funding_projection_verifier.as_ref().ok_or_else(|| {
                InstallLanguageError::InvalidProjection(
                    "funding selector lacks a trusted installed verifier".into(),
                )
            })?;
            let cost_image = CostImageV1::compile(base, &base_image, limits)
                .map_err(InstallLanguageError::InvalidCostImage)?
                .ok_or_else(|| {
                    InstallLanguageError::InvalidProjection(
                        "funding selector has no checked source cost image".into(),
                    )
                })?;
            let finite_grade_roster = CheckedFiniteGradeRosterV2::check(
                &selector,
                &projected.core,
                &base_image,
                &cost_image,
                &image,
                limits,
            )
            .map_err(|error| {
                InstallLanguageError::InvalidProjection(format!(
                    "funding grade is outside the finite certified fragment: {error:?}"
                ))
            })?;
            let checked_host = compound_profile.as_ref().ok_or_else(|| {
                InstallLanguageError::InvalidProjection(
                    "funding selector has no installed compound host profile".into(),
                )
            })?;
            let (host_sorts, host_constructors, host_sequences) =
                bind_compound_host_routes_v2(&base_image, &image, checked_host.record())?;
            let routes = &checked_host.record().payload.codec.descriptor;
            if ![
                (routes.proc_category, "Proc"),
                (routes.cost_signature_category, "CostSig"),
                (routes.cost_stack_category, "CostStack"),
            ]
            .into_iter()
            .all(|(category, name)| {
                routes
                    .categories
                    .iter()
                    .any(|route| route.category == category && route.name == name)
            }) {
                return Err(InstallLanguageError::InvalidProjection(
                    "compound host profile lacks exact Proc/CostSig/CostStack routes".into(),
                ));
            }
            let host_proc_sort = host_sorts
                .iter()
                .find(|route| route.category == routes.proc_category)
                .map(|route| route.sort)
                .ok_or_else(|| {
                    InstallLanguageError::InvalidProjection(
                        "compound host Proc sort has no installed route".into(),
                    )
                })?;
            if verifier.resource_logic_abi() != selector.resource_logic_abi
                || verifier.bound_verifier_abi() != selector.bound_verifier_abi
                || verifier.projection_proof_abi() != selector.projection_proof_abi
                || verifier.projection_proof_commitment() != selector.projection_proof_commitment
                || !verifier.verify_selected_projection(
                    &selector,
                    &projected.core,
                    &base_image,
                    &cost_image,
                    &image,
                    checked_host.record(),
                )
            {
                return Err(InstallLanguageError::InvalidProjection(
                    "funding selector proof or host implementation mismatch".into(),
                ));
            }
            let selector_fingerprint = selector.fingerprint(&projected.core).map_err(|error| {
                InstallLanguageError::InvalidProjection(format!(
                    "funding selector fingerprint: {error}"
                ))
            })?;
            Some(InstalledFundingProjectionBindingV2 {
                selector,
                selector_fingerprint,
                projection,
                host_proc_sort,
                finite_grade_roster,
                host_sorts,
                host_constructors,
                host_sequences,
            })
        } else {
            None
        };
        // Compilation is outside the write lock. Revocation during that work
        // fails here and again inside the atomic commit lock.
        if compound_profile.is_some() {
            self.authorize_compound_host_profile_v2(
                &projected.host_profile,
                &[LanguageRight::Bridge],
            )
            .map_err(InstallLanguageError::HostProfile)?;
        } else if complete_profile.is_some() {
            self.authorize_complete_host_profile_v3(
                &projected.host_profile,
                &[LanguageRight::Bridge],
            )
            .map_err(InstallLanguageError::HostProfile)?;
        } else {
            self.authorize_host_profile(&projected.host_profile, &[LanguageRight::Bridge])
                .map_err(InstallLanguageError::HostProfile)?;
        }
        let execution_fingerprint = image
            .execution
            .fingerprint()
            .map_err(InstallLanguageError::InvalidTheoryImage)?;
        let execution = image.execution.clone();
        Ok((
            fingerprint,
            execution,
            base_image,
            InstalledProjectionBundle {
                core: Arc::new(projected.core),
                image: Arc::new(image),
                execution_fingerprint,
                host_profile: projected.host_profile,
                funding,
                host_routes,
            },
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn install_runtime_language_batch_with_host(
        &self,
        requests: Vec<RuntimeLanguageBundleInstall>,
        compiler_abi: &str,
        unicode_abi: &str,
        capability_abi: &str,
        policy_fingerprint: [u8; 32],
        parser_limits: ParserImageAdmissionLimits,
        semantic_limits: Option<TheoryImageAdmissionLimits>,
        host: &dyn RuntimeHost,
    ) -> Result<Vec<InstalledLanguageGrant>, InstallLanguageError> {
        if requests.is_empty() {
            return Err(InstallLanguageError::EmptyBatch);
        }
        let mut prepared = Vec::with_capacity(requests.len());
        for request in requests {
            let installed_language = Arc::new(request.language);
            installed_language
                .validate()
                .map_err(InstallLanguageError::InvalidLanguage)?;
            reject_runtime_source(&installed_language.grammar)?;
            let admission = RuntimeParserAdmission::verify(
                &installed_language.grammar,
                &request.parser_image,
                compiler_abi,
                unicode_abi,
                parser_limits,
            )
            .map_err(InstallLanguageError::InvalidImage)?;
            let mut language_fingerprint = installed_language
                .fingerprint()
                .map_err(InstallLanguageError::EncodeCore)?;
            let mut semantic_image = request.semantic_image;
            let mut base_semantic_image = None;
            let mut projected_bundle = None;
            if let Some(projected) = request.projected {
                if semantic_image.is_some() {
                    return Err(InstallLanguageError::SemanticArtifactPolicyMismatch);
                }
                let limits =
                    semantic_limits.ok_or(InstallLanguageError::SemanticArtifactPolicyMismatch)?;
                let (fingerprint, execution, base, bundle) =
                    self.compile_bound_projection(projected, &installed_language, limits)?;
                language_fingerprint = fingerprint;
                semantic_image = Some(execution);
                base_semantic_image = Some(base);
                projected_bundle = Some(bundle);
            }
            let grammar_fingerprint = installed_language
                .grammar_fingerprint()
                .map_err(InstallLanguageError::EncodeCore)?;
            let theory_fingerprint = installed_language
                .theory_fingerprint()
                .map_err(InstallLanguageError::EncodeCore)?;
            let parser_image_fingerprint = request
                .parser_image
                .fingerprint()
                .map_err(InstallLanguageError::EncodeParserImage)?;
            let (
                semantic_image_fingerprint,
                semantic_image_abi,
                semantic_compiler_abi,
                primitive_substrate_abi,
                semantic_limits_fingerprint,
            ) = match (&semantic_image, semantic_limits) {
                (Some(image), Some(limits)) => {
                    if projected_bundle.is_none() {
                        image
                            .validate(&installed_language, limits)
                            .map_err(InstallLanguageError::InvalidTheoryImage)?;
                    }
                    (
                        Some(
                            image
                                .fingerprint()
                                .map_err(InstallLanguageError::InvalidTheoryImage)?,
                        ),
                        Some(image.abi),
                        Some(image.compiler_abi),
                        Some(image.primitive_substrate_abi),
                        Some(limits.fingerprint()),
                    )
                },
                (None, None) => (None, None, None, None, None),
                _ => return Err(InstallLanguageError::SemanticArtifactPolicyMismatch),
            };
            if projected_bundle.as_ref().is_some_and(|bundle| {
                semantic_image_fingerprint != Some(bundle.execution_fingerprint)
            }) {
                return Err(InstallLanguageError::InvalidProjection(
                    "installed execution differs from validated projected image".into(),
                ));
            }
            // Cost(G) grades refer to the original directed rewrite programs.
            // The projected compiler retains its exact checked base image;
            // never attach grade roots to appended host-crossing rules.
            let installed_semantic_image = semantic_image.map(Arc::new);
            let installed_base_semantic_image = base_semantic_image.map(Arc::new);
            let cost_source = installed_base_semantic_image
                .as_ref()
                .or(installed_semantic_image.as_ref());
            let cost_image = match (cost_source, semantic_limits) {
                (Some(image), Some(limits)) => InstalledValidatedCostImageV1::compile(
                    Arc::clone(&installed_language),
                    Arc::clone(image),
                    limits,
                )
                .map_err(InstallLanguageError::InvalidCostImage)?,
                _ => None,
            };
            let cost_image_fingerprint = cost_image
                .as_ref()
                .map(InstalledValidatedCostImageV1::fingerprint);
            let requirements =
                runtime_capability_requirements(&installed_language.grammar, grammar_fingerprint)
                    .map_err(InstallLanguageError::Capability)?;
            let capability_bindings =
                RuntimeCapabilityBindings::bind(&requirements, |key| host.capability_manifest(key))
                    .map_err(InstallLanguageError::Capability)?;
            let capability_manifest_fingerprint = capability_bindings
                .commitment()
                .map_err(InstallLanguageError::Capability)?;
            let effect_rights =
                runtime_effect_rights(&installed_language.grammar, &capability_bindings);
            let factory = self
                .runtime_factory
                .as_ref()
                .ok_or(InstallLanguageError::MissingRuntimeFactory)?;
            let epoch = factory.semantic_commitment();
            let backend = factory
                .prepare(admission)
                .map_err(InstallLanguageError::RuntimeBackend)?;
            let commitment = InstallCommitment {
                language_fingerprint,
                projected_language_fingerprint: projected_bundle
                    .as_ref()
                    .map(|_| language_fingerprint),
                host_profile_fingerprint: projected_bundle
                    .as_ref()
                    .map(|bundle: &InstalledProjectionBundle| bundle.host_profile.fingerprint()),
                grammar_fingerprint,
                theory_fingerprint,
                parser_image_fingerprint: Some(parser_image_fingerprint),
                semantic_image_fingerprint,
                cost_image_fingerprint,
                funding_selector_fingerprint: projected_bundle
                    .as_ref()
                    .and_then(|bundle| bundle.funding.as_ref())
                    .map(|binding| binding.selector_fingerprint),
                parser_kind: InstalledParserKind::RuntimeImage,
                runtime_backend_commitment: Some(epoch),
                compiler_abi: compiler_abi.into(),
                unicode_abi: unicode_abi.into(),
                semantic_image_abi,
                semantic_compiler_abi,
                primitive_substrate_abi,
                parser_limits_fingerprint: Some(parser_limits.fingerprint()),
                semantic_limits_fingerprint,
                capability_abi: capability_abi.into(),
                capability_manifest_fingerprint,
                policy_fingerprint,
                effect_rights: effect_rights.clone(),
            };
            prepared.push((
                language_fingerprint,
                request.granted_rights,
                InstalledLanguage {
                    language: installed_language,
                    parser: InstalledParser::Runtime {
                        image: Arc::new(request.parser_image),
                        admission_limits: parser_limits,
                        backend,
                        epoch,
                    },
                    semantic_image: installed_semantic_image,
                    base_semantic_image: installed_base_semantic_image,
                    cost_image,
                    projected: projected_bundle,
                    commitment,
                    effect_rights,
                    capability_bindings,
                    symbolic_template_cache: SymbolicTemplateCache::default(),
                    derived_artifact: OnceLock::new(),
                },
            ));
        }
        self.commit_batch(prepared)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn install_static(
        &self,
        core: GrammarCoreV1,
        adapter: Arc<dyn StaticParserAdapter>,
        adapter_abi: &str,
        granted_rights: LanguageRights,
        compiler_abi: &str,
        unicode_abi: &str,
        capability_abi: &str,
        policy_fingerprint: [u8; 32],
    ) -> Result<InstalledLanguageGrant, InstallLanguageError> {
        core.validate()
            .map_err(InstallLanguageError::InvalidGrammar)?;
        let language = LanguageCoreV1::structural(core);
        language
            .validate()
            .map_err(InstallLanguageError::InvalidLanguage)?;
        let language_fingerprint = language
            .fingerprint()
            .map_err(InstallLanguageError::EncodeCore)?;
        let grammar_fingerprint = language
            .grammar_fingerprint()
            .map_err(InstallLanguageError::EncodeCore)?;
        let theory_fingerprint = language
            .theory_fingerprint()
            .map_err(InstallLanguageError::EncodeCore)?;
        let effect_rights = adapter.required_effect_rights();
        let capability_bindings = RuntimeCapabilityBindings::default();
        let commitment = InstallCommitment {
            language_fingerprint,
            projected_language_fingerprint: None,
            host_profile_fingerprint: None,
            grammar_fingerprint,
            theory_fingerprint,
            parser_image_fingerprint: None,
            semantic_image_fingerprint: None,
            cost_image_fingerprint: None,
            funding_selector_fingerprint: None,
            parser_kind: InstalledParserKind::StaticTyped { adapter_abi: adapter_abi.into() },
            runtime_backend_commitment: None,
            compiler_abi: compiler_abi.into(),
            unicode_abi: unicode_abi.into(),
            semantic_image_abi: None,
            semantic_compiler_abi: None,
            primitive_substrate_abi: None,
            parser_limits_fingerprint: None,
            semantic_limits_fingerprint: None,
            capability_abi: capability_abi.into(),
            capability_manifest_fingerprint: capability_bindings
                .commitment()
                .map_err(InstallLanguageError::Capability)?,
            policy_fingerprint,
            effect_rights: effect_rights.clone(),
        };
        self.commit(
            language_fingerprint,
            granted_rights,
            InstalledLanguage {
                language: Arc::new(language),
                parser: InstalledParser::Static(adapter),
                semantic_image: None,
                base_semantic_image: None,
                cost_image: None,
                projected: None,
                commitment,
                effect_rights,
                capability_bindings,
                symbolic_template_cache: SymbolicTemplateCache::default(),
                derived_artifact: OnceLock::new(),
            },
        )
    }

    fn commit(
        &self,
        fingerprint: [u8; 32],
        granted_rights: LanguageRights,
        language: InstalledLanguage,
    ) -> Result<InstalledLanguageGrant, InstallLanguageError> {
        self.commit_batch(vec![(fingerprint, granted_rights, language)])?
            .into_iter()
            .next()
            .ok_or(InstallLanguageError::EmptyBatch)
    }

    fn commit_batch(
        &self,
        requests: Vec<([u8; 32], LanguageRights, InstalledLanguage)>,
    ) -> Result<Vec<InstalledLanguageGrant>, InstallLanguageError> {
        if requests.is_empty() {
            return Err(InstallLanguageError::EmptyBatch);
        }
        let mut state = self
            .state
            .write()
            .map_err(|_| InstallLanguageError::Poisoned)?;

        // Validate the complete transaction before mutating either an entry or
        // an existing entry's maximum-rights ceiling.
        let mut unique = BTreeMap::<[u8; 32], usize>::new();
        for (index, (fingerprint, _, language)) in requests.iter().enumerate() {
            if let Some(projected) = &language.projected {
                if !state.contains_host_profile(projected.host_profile.fingerprint()) {
                    return Err(InstallLanguageError::HostProfile(
                        HostProfileAccessError::UnknownHandle,
                    ));
                }
                if !state.authorizes_host_profile(
                    self.registry_id,
                    &projected.host_profile,
                    LanguageRight::Bridge,
                ) {
                    return Err(InstallLanguageError::HostProfile(HostProfileAccessError::Revoked));
                }
            }
            if let Some(previous) = unique.insert(*fingerprint, index) {
                let previous_language = &requests[previous].2;
                if previous_language.language != language.language
                    || previous_language.semantic_image != language.semantic_image
                    || previous_language.projected != language.projected
                    || previous_language.commitment != language.commitment
                {
                    return Err(InstallLanguageError::ConflictingInstallation(*fingerprint));
                }
            }
            if let Some(entry) = state
                .entries
                .get(fingerprint)
                .filter(|entry| !entry.revoked)
            {
                if entry.language.language != language.language
                    || entry.language.semantic_image != language.semantic_image
                    || entry.language.projected != language.projected
                    || entry.language.commitment != language.commitment
                {
                    return Err(InstallLanguageError::ConflictingInstallation(*fingerprint));
                }
            }
        }
        let fresh_count = unique
            .keys()
            .filter(|fingerprint| {
                state
                    .entries
                    .get(*fingerprint)
                    .is_none_or(|entry| entry.revoked)
            })
            .count();
        let fresh_count =
            u64::try_from(fresh_count).map_err(|_| InstallLanguageError::EntryIdExhausted)?;
        state
            .next_entry_id
            .checked_add(fresh_count)
            .ok_or(InstallLanguageError::EntryIdExhausted)?;

        let mut grants = Vec::with_capacity(requests.len());
        for (fingerprint, granted_rights, language) in requests {
            if let Some(entry) = state
                .entries
                .get_mut(&fingerprint)
                .filter(|entry| !entry.revoked)
            {
                // An identical verified commitment reuses the sealed entry.
                // Rights stay on returned handles; extending this host-controlled
                // ceiling does not amplify any handle already in circulation.
                entry.maximum_rights.extend(&granted_rights);
                grants.push(InstalledLanguageGrant {
                    handle: InstalledLanguageHandle {
                        registry_id: self.registry_id,
                        entry_id: entry.id,
                        epoch: entry.epoch,
                        fingerprint,
                        rights: granted_rights,
                        seal: entry.seal.clone(),
                    },
                    revocation: LanguageRevocationAuthority {
                        registry_id: self.registry_id,
                        entry_id: entry.id,
                        fingerprint,
                        seal: entry.seal.clone(),
                    },
                });
                continue;
            }

            state.next_entry_id += 1;
            let id = state.next_entry_id;
            let seal = Arc::new(HandleSeal);
            let epoch = 0;
            state.entries.insert(
                fingerprint,
                InstalledEntry {
                    id,
                    epoch,
                    revoked: false,
                    maximum_rights: granted_rights.clone(),
                    seal: seal.clone(),
                    language: Arc::new(language),
                },
            );
            grants.push(InstalledLanguageGrant {
                handle: InstalledLanguageHandle {
                    registry_id: self.registry_id,
                    entry_id: id,
                    epoch,
                    fingerprint,
                    rights: granted_rights,
                    seal: seal.clone(),
                },
                revocation: LanguageRevocationAuthority {
                    registry_id: self.registry_id,
                    entry_id: id,
                    fingerprint,
                    seal,
                },
            });
        }
        Ok(grants)
    }

    pub fn authorize(
        &self,
        handle: &InstalledLanguageHandle,
        right: LanguageRight,
    ) -> Result<Arc<InstalledLanguage>, LanguageAccessError> {
        self.authorize_all(handle, &[right])
    }

    /// Authorize every independent right against one immutable registry
    /// snapshot. This prevents a multi-right operation from observing rights
    /// from different revocation generations.
    pub fn authorize_all(
        &self,
        handle: &InstalledLanguageHandle,
        rights: &[LanguageRight],
    ) -> Result<Arc<InstalledLanguage>, LanguageAccessError> {
        let state = self
            .state
            .read()
            .map_err(|_| LanguageAccessError::Poisoned)?;
        let entry = self.valid_entry(&state, handle)?;
        for right in rights {
            if !handle.rights.contains(*right) {
                return Err(LanguageAccessError::MissingRight(*right));
            }
        }
        Ok(entry.language.clone())
    }

    /// Run `operation` while the installed-language read guard remains live.
    /// Revocation therefore cannot interleave between authorization and an
    /// adapter's atomic state commit.
    pub fn with_authorized<R>(
        &self,
        handle: &InstalledLanguageHandle,
        right: LanguageRight,
        operation: impl FnOnce(&InstalledLanguage) -> R,
    ) -> Result<R, LanguageAccessError> {
        self.with_authorized_all(handle, &[right], operation)
    }

    /// Run `operation` while every requested right and the installed-language
    /// epoch are protected by one registry read guard.
    pub fn with_authorized_all<R>(
        &self,
        handle: &InstalledLanguageHandle,
        rights: &[LanguageRight],
        operation: impl FnOnce(&InstalledLanguage) -> R,
    ) -> Result<R, LanguageAccessError> {
        let state = self
            .state
            .read()
            .map_err(|_| LanguageAccessError::Poisoned)?;
        let entry = self.valid_entry(&state, handle)?;
        for right in rights {
            if !handle.rights.contains(*right) {
                return Err(LanguageAccessError::MissingRight(*right));
            }
        }
        Ok(operation(&entry.language))
    }

    /// Revalidate a prepared multi-atom operation under one registry read
    /// guard. No recursive acquisition is needed when several atoms belong
    /// to the same owner. The caller supplies a mutation, never an evaluator.
    pub fn with_authorized_batch<'a, R>(
        &self,
        requests: impl IntoIterator<Item = (&'a InstalledLanguageHandle, &'a [LanguageRight])>,
        operation: impl FnOnce() -> R,
    ) -> Result<R, LanguageAccessError> {
        let state = self
            .state
            .read()
            .map_err(|_| LanguageAccessError::Poisoned)?;
        for (handle, rights) in requests {
            self.valid_entry(&state, handle)?;
            for right in rights {
                if !handle.rights.contains(*right) {
                    return Err(LanguageAccessError::MissingRight(*right));
                }
            }
        }
        Ok(operation())
    }

    fn valid_entry<'a>(
        &self,
        state: &'a InstalledState,
        handle: &InstalledLanguageHandle,
    ) -> Result<&'a InstalledEntry, LanguageAccessError> {
        if handle.registry_id != self.registry_id {
            return Err(LanguageAccessError::WrongRegistry);
        }
        let entry = state
            .entries
            .get(&handle.fingerprint)
            .ok_or(LanguageAccessError::UnknownLanguage)?;
        if entry.id != handle.entry_id
            || entry.epoch != handle.epoch
            || !Arc::ptr_eq(&entry.seal, &handle.seal)
        {
            return Err(LanguageAccessError::StaleHandle);
        }
        if entry.revoked {
            return Err(LanguageAccessError::Revoked);
        }
        if !handle.rights.is_subset_of(&entry.maximum_rights) {
            return Err(LanguageAccessError::AmplifiedHandle);
        }
        if let Some(projected) = &entry.language.projected {
            if !state.authorizes_host_profile(
                self.registry_id,
                &projected.host_profile,
                LanguageRight::Bridge,
            ) {
                return Err(LanguageAccessError::HostProfileUnavailable);
            }
        }
        Ok(entry)
    }

    pub fn parse(
        &self,
        handle: &InstalledLanguageHandle,
        source: &str,
        category: Option<CategoryId>,
        host: &dyn RuntimeHost,
        policy: RuntimePolicy,
    ) -> Result<Vec<WeightedParse>, InstalledParseError> {
        let language = self
            .authorize(handle, LanguageRight::Parse)
            .map_err(InstalledParseError::Access)?;
        let rights = language.operation_rights(&[LanguageRight::Parse]);
        let language = self
            .authorize_all(handle, &rights)
            .map_err(InstalledParseError::Access)?;
        let parsed = language.parse(source, category, host, policy);
        // Parsing may call injected host capabilities, so do not hold the
        // registry lock across it. Revalidate the same sealed epoch before any
        // result becomes observable; revocation during parsing fails closed.
        self.authorize_all(handle, &rights)
            .map_err(InstalledParseError::Access)?;
        parsed.map_err(InstalledParseError::Parse)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn parse_template(
        &self,
        handle: &InstalledLanguageHandle,
        pieces: &[RuntimeTemplatePiece],
        holes: &[RuntimeTemplateHole],
        category: Option<CategoryId>,
        host: &dyn RuntimeHost,
        policy: RuntimePolicy,
        operation: LanguageRight,
    ) -> Result<Vec<WeightedParse>, InstalledParseError> {
        let language = self
            .authorize(handle, LanguageRight::Parse)
            .map_err(InstalledParseError::Access)?;
        let rights = language.operation_rights(&[LanguageRight::Parse, operation]);
        let language = self
            .authorize_all(handle, &rights)
            .map_err(InstalledParseError::Access)?;
        let parsed = language.parse_template(pieces, holes, category, host, policy);
        self.authorize_all(handle, &rights)
            .map_err(InstalledParseError::Access)?;
        parsed.map_err(InstalledParseError::Parse)
    }

    pub fn revoke(
        &self,
        authority: LanguageRevocationAuthority,
    ) -> Result<(), LanguageAccessError> {
        if authority.registry_id != self.registry_id {
            return Err(LanguageAccessError::WrongRegistry);
        }
        let mut state = self
            .state
            .write()
            .map_err(|_| LanguageAccessError::Poisoned)?;
        let entry = state
            .entries
            .get_mut(&authority.fingerprint)
            .ok_or(LanguageAccessError::UnknownLanguage)?;
        if entry.id != authority.entry_id || !Arc::ptr_eq(&entry.seal, &authority.seal) {
            return Err(LanguageAccessError::StaleHandle);
        }
        if entry.revoked {
            return Err(LanguageAccessError::Revoked);
        }
        entry.revoked = true;
        entry.epoch = entry
            .epoch
            .checked_add(1)
            .ok_or(LanguageAccessError::EpochExhausted)?;
        Ok(())
    }
}

/// Compute the effect row once during installation. Nested syntax is scanned
/// with an explicit worklist; parser operations later check only the resulting
/// fixed-size right set.
fn runtime_effect_rights(
    core: &GrammarCoreV1,
    capability_bindings: &RuntimeCapabilityBindings,
) -> LanguageRights {
    let reduce = core.tokens.iter().any(|token| {
        matches!(token.decoder, TokenDecoder::Capability(_)) || token.evaluation.is_some()
    }) || core
        .reductions
        .iter()
        .any(|reduction| reduction.evaluation.is_some());
    let mut bridge = false;
    let mut pending = Vec::new();
    for production in core.productions.iter().rev() {
        pending.extend(production.syntax.iter().rev());
    }
    while let Some(item) = pending.pop() {
        match item {
            SyntaxItem::ForeignLanguage { .. } => bridge = true,
            SyntaxItem::Repeat { body, .. }
            | SyntaxItem::Sequence(body)
            | SyntaxItem::Zip { body, .. }
            | SyntaxItem::Optional(body) => pending.extend(body.iter().rev()),
            SyntaxItem::Separated { source, .. } => pending.push(source),
            SyntaxItem::Mapped { source, body, .. } => {
                pending.push(source);
                pending.extend(body.iter().rev());
            },
            SyntaxItem::Token(_)
            | SyntaxItem::Category { .. }
            | SyntaxItem::CaptureIdent { .. }
            | SyntaxItem::CaptureToken { .. }
            | SyntaxItem::Binder { .. }
            | SyntaxItem::Collection { .. }
            | SyntaxItem::Guard { .. } => {},
        }
        if reduce && bridge {
            break;
        }
    }
    let mut rights = Vec::with_capacity(2);
    if reduce {
        rights.push(LanguageRight::Reduce);
    }
    if bridge {
        rights.push(LanguageRight::Bridge);
    }
    for manifest in capability_bindings.iter() {
        for effect in &manifest.effects {
            let right = match effect {
                RuntimeEffect::Reduce => LanguageRight::Reduce,
                RuntimeEffect::Bridge => LanguageRight::Bridge,
                RuntimeEffect::Reflect => LanguageRight::ReflectAst,
            };
            if !rights.contains(&right) {
                rights.push(right);
            }
        }
    }
    LanguageRights::from_rights(rights)
}

fn reject_runtime_source(core: &GrammarCoreV1) -> Result<(), InstallLanguageError> {
    let token = core
        .tokens
        .iter()
        .find(|token| matches!(token.evaluation, Some(crate::NativeEvaluation::Source { .. })));
    if let Some(token) = token {
        return Err(InstallLanguageError::NativeSourceForbidden(format!("token `{}`", token.name)));
    }
    if let Some((index, _)) = core.reductions.iter().enumerate().find(|(_, reduction)| {
        matches!(reduction.evaluation, Some(crate::NativeEvaluation::Source { .. }))
    }) {
        return Err(InstallLanguageError::NativeSourceForbidden(format!("reduction {index}")));
    }
    Ok(())
}

/// Lexical aliases are deliberately outside the installed table. Resolving an
/// alias only returns a capability already placed in this scope.
#[derive(Default)]
pub struct LanguageAliasScope {
    aliases: BTreeMap<String, InstalledLanguageHandle>,
}

impl LanguageAliasScope {
    pub fn bind(
        &mut self,
        alias: impl Into<String>,
        handle: InstalledLanguageHandle,
    ) -> Result<(), AliasError> {
        let alias = alias.into();
        if alias.is_empty() {
            return Err(AliasError::Empty);
        }
        if self.aliases.contains_key(&alias) {
            return Err(AliasError::Duplicate(alias));
        }
        self.aliases.insert(alias, handle);
        Ok(())
    }

    pub fn resolve(&self, alias: &str) -> Option<InstalledLanguageHandle> {
        self.aliases.get(alias).cloned()
    }
}

#[derive(Debug)]
pub enum InstallLanguageError {
    MissingRuntimeFactory,
    MissingProjectionCompiler,
    InvalidProjection(String),
    HostProfile(HostProfileAccessError),
    RuntimeBackend(RuntimeError),
    InvalidGrammar(Vec<crate::ValidationError>),
    InvalidLanguage(Vec<crate::LanguageCoreValidationError>),
    NativeSourceForbidden(String),
    InvalidImage(ImageError),
    InvalidTheoryImage(TheoryImageError),
    InvalidCostImage(CostImageError),
    EncodeCore(postcard::Error),
    EncodeParserImage(postcard::Error),
    SemanticArtifactPolicyMismatch,
    Capability(RuntimeCapabilityError),
    ConflictingInstallation([u8; 32]),
    EntryIdExhausted,
    EmptyBatch,
    Poisoned,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LanguageAccessError {
    WrongRegistry,
    UnknownLanguage,
    StaleHandle,
    Revoked,
    MissingRight(LanguageRight),
    AmplifiedHandle,
    /// A projected guest cannot outlive its separately revocable host codec.
    HostProfileUnavailable,
    EpochExhausted,
    Poisoned,
}

#[derive(Debug)]
pub enum InstalledParseError {
    Access(LanguageAccessError),
    Parse(RuntimeError),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AliasError {
    Empty,
    Duplicate(String),
}

#[cfg(test)]
mod tests {
    use super::*;
    mod runtime_backend;
    #[test]
    fn projected_prefix_rejects_late_stored_layout_change() {
        use crate::*;
        let mut base = TheorySemanticImageV1 {
            abi: THEORY_SEMANTIC_IMAGE_ABI_CURRENT,
            compiler_abi: THEORY_IMAGE_COMPILER_ABI_CURRENT,
            primitive_substrate_abi: THEORY_PRIMITIVE_SUBSTRATE_ABI_CURRENT,
            language_fingerprint: [1; 32],
            grammar_fingerprint: [2; 32],
            theory_fingerprint: [3; 32],
            resource_profile: TheoryResourceProfileV1::Uncosted,
            sorts: Vec::new(),
            constructors: Vec::new(),
            rules: Vec::new(),
            rewrite_registrations: Vec::new(),
            stored_layouts: Vec::new(),
            patterns: TheoryPatternAutomatonV1::default(),
            judgments: Vec::new(),
            judgment_rules: Vec::new(),
            judgment_patterns: TheoryJudgmentPatternAutomatonV1::default(),
            actions: Vec::new(),
        };
        for local_tag in 0..3 {
            base.stored_layouts.push(StoredLayout {
                category: CategoryId(0),
                local_tag,
                origin: StoredLayoutOrigin::Generated {
                    role: StoredLayoutRole::Var,
                    home: CategoryId(0),
                    domain: None,
                },
                engine: Some((0, u16::from(local_tag))),
                result_sort: TheorySortId(0),
                fields: Vec::new(),
            });
        }
        let mut projected = ProjectedTheorySemanticImageV1 {
            abi: PROJECTED_THEORY_IMAGE_ABI_V1,
            projected_language_fingerprint: [4; 32],
            base_image_fingerprint: base.fingerprint().unwrap(),
            base_rule_count: 0,
            host_signature_fingerprint: [5; 32],
            host_codec_profile_fingerprint: [6; 32],
            execution: base.clone(),
            relations: Vec::new(),
        };
        assert!(projected_retains_exact_base(&projected, &base).unwrap());
        projected
            .execution
            .stored_layouts
            .last_mut()
            .unwrap()
            .result_sort = TheorySortId(1);
        assert!(!projected_retains_exact_base(&projected, &base).unwrap());
        projected.execution.stored_layouts = base.stored_layouts.clone();
        projected.execution.stored_layouts.pop();
        assert!(!projected_retains_exact_base(&projected, &base).unwrap());
    }
    use crate::{
        normalize_runtime_engine, AdmissionBudget, AdmissionCertificate, AdmissionChecker,
        AdmissionDecision, AdmissionRefutation, AdmissionRequest, AdmissionTheorem,
        AdmissionUndetermined, AdmissionUsage, Carrier, Category, IndexWidth, LexerImage,
        LexerState, ParserImageKind, ProvenAdmission, SpaceRight, SpaceRights,
        StructuralTheoremChecker, TermHash, TheoremChannelDescriptor, TheoremChannelError,
        TheoremChannelKernel, TypedPatternDescriptor, PARSER_IMAGE_ABI_V1, PARSER_IMAGE_MAGIC,
    };

    const COMPILER: &str = "registry-test/1";
    const UNICODE: &str = "unicode-test/1";

    /// Registry/authority fixtures explicitly inject a recording backend.
    /// They do not exercise or stand in for shared WPDA recognition tests.
    pub(super) fn runtime_test_table() -> InstalledLanguageTable {
        InstalledLanguageTable::with_runtime_factory(Arc::new(
            runtime_backend::RecordingFactory::default(),
        ))
    }

    fn core(name: &str) -> GrammarCoreV1 {
        let mut core = GrammarCoreV1::new(name);
        core.categories.push(Category {
            id: CategoryId(0),
            name: "Term".into(),
            carrier: Carrier::Dynamic,
            primary: true,
            admits_variables: false,
            scalar: None,
        });
        core
    }

    fn image(core: &GrammarCoreV1) -> ParserImageV1 {
        let engine = normalize_runtime_engine(core).expect("normalize");
        ParserImageV1 {
            magic: PARSER_IMAGE_MAGIC,
            abi: PARSER_IMAGE_ABI_V1,
            compiler_abi: COMPILER.into(),
            unicode_version: UNICODE.into(),
            core_fingerprint: core.fingerprint().expect("fingerprint"),
            kind: ParserImageKind::Executable,
            index_width: IndexWidth::for_max(engine.nonterminal_count as usize),
            exact: true,
            lexer: LexerImage {
                mode_starts: vec![0],
                states: vec![LexerState {
                    transition_start: 0,
                    transition_len: 0,
                    accept: Vec::new(),
                }],
                transitions: Vec::new(),
            },
            reductions: Vec::new(),
            engine,
            limits: core.limits,
        }
    }

    pub(super) fn install(
        table: &InstalledLanguageTable,
        rights: LanguageRights,
    ) -> InstalledLanguageGrant {
        let core = core("T");
        let image = image(&core);
        table
            .install_runtime(core, image, rights, COMPILER, UNICODE, "caps/1", [7; 32])
            .expect("install")
    }

    struct ManifestHost {
        code_commitment: [u8; 32],
    }

    impl RuntimeHost for ManifestHost {
        fn capability_manifest(
            &self,
            key: &crate::RuntimeCapabilityKey,
        ) -> Option<crate::RuntimeCapabilityManifest> {
            Some(crate::RuntimeCapabilityManifest {
                key: key.clone(),
                code_commitment: self.code_commitment,
                abi: "installed-manifest-test/1".into(),
                effects: [RuntimeEffect::Reduce].into_iter().collect(),
                cost: crate::RuntimeLogicalCost {
                    base: 1,
                    per_input_byte: 1,
                    per_value: 0,
                    maximum: 1_024,
                },
            })
        }
    }

    fn capability_core() -> GrammarCoreV1 {
        let mut grammar = core("CapabilityBound");
        grammar
            .capabilities
            .insert(crate::Capability::TokenDecoder("test/decoder".into()));
        grammar.tokens.push(crate::TokenDefinition {
            id: crate::TokenId(0),
            name: "external".into(),
            pattern: crate::TokenPattern::Literal("x".into()),
            category: None,
            evaluation: None,
            priority: 0,
            mode: crate::ModeId(0),
            channel: "main".into(),
            transition: crate::ModeTransition::default(),
            decoder: crate::TokenDecoder::Capability("test/decoder".into()),
            reservation: crate::Reservation::None,
        });
        grammar.modes[0].token_ids.push(crate::TokenId(0));
        grammar
    }

    #[test]
    fn runtime_installation_binds_exact_host_manifests_atomically() {
        let table = runtime_test_table();
        let grammar = capability_core();
        let mut parser_image = image(&grammar);
        parser_image.lexer.states = vec![
            LexerState {
                transition_start: 0,
                transition_len: 1,
                accept: Vec::new(),
            },
            LexerState {
                transition_start: 1,
                transition_len: 0,
                accept: vec![crate::TokenId(0)],
            },
        ];
        parser_image.lexer.transitions =
            vec![crate::LexerTransition { start: b'x', end: b'x', target: 1 }];
        assert!(matches!(
            table.install_runtime(
                grammar.clone(),
                parser_image.clone(),
                LanguageRights::all(),
                COMPILER,
                UNICODE,
                "caps/1",
                [7; 32],
            ),
            Err(InstallLanguageError::Capability(RuntimeCapabilityError::Missing(_)))
        ));
        assert_eq!(table.installed_count().expect("count"), 0);

        let first_host = ManifestHost { code_commitment: [1; 32] };
        let first = table
            .install_runtime_with_host(
                grammar.clone(),
                parser_image.clone(),
                LanguageRights::all(),
                COMPILER,
                UNICODE,
                "caps/1",
                [7; 32],
                &first_host,
            )
            .expect("bind first manifest");
        let changed_host = ManifestHost { code_commitment: [2; 32] };
        assert!(matches!(
            table.install_runtime_with_host(
                grammar,
                parser_image,
                LanguageRights::all(),
                COMPILER,
                UNICODE,
                "caps/1",
                [7; 32],
                &changed_host,
            ),
            Err(InstallLanguageError::ConflictingInstallation(_))
        ));
        assert_eq!(table.installed_count().expect("count"), 1);
        assert!(table.authorize(&first.handle, LanguageRight::Parse).is_ok());
    }

    #[test]
    fn attenuation_cannot_amplify_or_invent_rights() {
        let table = runtime_test_table();
        let grant = install(
            &table,
            LanguageRights::from_rights([LanguageRight::Parse, LanguageRight::Match]),
        );
        let requested = LanguageRights::from_rights([
            LanguageRight::Parse,
            LanguageRight::Reduce,
            LanguageRight::Publish,
        ]);
        let attenuated = grant.handle.attenuate(&requested);
        assert!(attenuated.rights().contains(LanguageRight::Parse));
        assert!(!attenuated.rights().contains(LanguageRight::Match));
        assert!(!attenuated.rights().contains(LanguageRight::Reduce));
        assert!(!attenuated.rights().contains(LanguageRight::Publish));
        assert!(table.authorize(&attenuated, LanguageRight::Parse).is_ok());
        assert!(matches!(
            table.authorize(&attenuated, LanguageRight::Reduce),
            Err(LanguageAccessError::MissingRight(LanguageRight::Reduce))
        ));
    }

    #[test]
    fn revocation_invalidates_every_preexisting_handle_epoch() {
        let table = runtime_test_table();
        let grant = install(&table, LanguageRights::all());
        let clone = grant.handle.clone();
        table.revoke(grant.revocation).expect("revoke");
        assert!(matches!(
            table.authorize(&clone, LanguageRight::Parse),
            Err(LanguageAccessError::StaleHandle)
        ));
    }

    #[test]
    fn identical_install_is_single_flight_with_per_request_rights() {
        let table = runtime_test_table();
        let semantic_core = core("T");
        let parser_image = image(&semantic_core);
        let first = table
            .install_runtime(
                semantic_core.clone(),
                parser_image.clone(),
                LanguageRights::all(),
                COMPILER,
                UNICODE,
                "caps/1",
                [7; 32],
            )
            .expect("first install");
        let replay = table
            .install_runtime(
                semantic_core,
                parser_image,
                LanguageRights::none(),
                COMPILER,
                UNICODE,
                "caps/1",
                [7; 32],
            )
            .expect("identical replay reuses the installed entry");
        assert!(!replay.handle.rights().contains(LanguageRight::Parse));
        assert!(matches!(
            table.authorize(&replay.handle, LanguageRight::Parse),
            Err(LanguageAccessError::MissingRight(LanguageRight::Parse))
        ));
        assert!(table.authorize(&first.handle, LanguageRight::Parse).is_ok());
        table
            .revoke(replay.revocation)
            .expect("shared entry revokes once");
        assert!(matches!(
            table.authorize(&first.handle, LanguageRight::Parse),
            Err(LanguageAccessError::StaleHandle)
        ));
    }

    #[test]
    fn conflicting_policy_commitment_cannot_replace_an_installed_entry() {
        let table = runtime_test_table();
        let semantic_core = core("T");
        let parser_image = image(&semantic_core);
        let first = table
            .install_runtime(
                semantic_core.clone(),
                parser_image.clone(),
                LanguageRights::all(),
                COMPILER,
                UNICODE,
                "caps/1",
                [7; 32],
            )
            .expect("first install");
        let conflict = table.install_runtime(
            semantic_core,
            parser_image,
            LanguageRights::all(),
            COMPILER,
            UNICODE,
            "caps/1",
            [8; 32],
        );
        assert!(matches!(conflict, Err(InstallLanguageError::ConflictingInstallation(_))));
        assert!(table.authorize(&first.handle, LanguageRight::Parse).is_ok());
    }

    #[test]
    fn runtime_batch_publishes_every_language_in_one_commit() {
        let table = runtime_test_table();
        let left = core("Left");
        let right = core("Right");
        let grants = table
            .install_runtime_batch(
                vec![
                    RuntimeLanguageInstall {
                        image: image(&left),
                        core: left,
                        granted_rights: LanguageRights::from_rights([LanguageRight::Parse]),
                    },
                    RuntimeLanguageInstall {
                        image: image(&right),
                        core: right,
                        granted_rights: LanguageRights::from_rights([LanguageRight::Parse]),
                    },
                ],
                COMPILER,
                UNICODE,
                "caps/1",
                [7; 32],
            )
            .expect("batch install");

        assert_eq!(grants.len(), 2);
        assert_eq!(table.installed_count().expect("count"), 2);
        assert!(grants
            .iter()
            .all(|grant| table.authorize(&grant.handle, LanguageRight::Parse).is_ok()));
    }

    #[test]
    fn runtime_batch_with_a_late_invalid_image_publishes_no_prefix() {
        let table = runtime_test_table();
        let left = core("Left");
        let right = core("Right");
        let mut invalid_right_image = image(&right);
        invalid_right_image.core_fingerprint = [0xff; 32];

        let result = table.install_runtime_batch(
            vec![
                RuntimeLanguageInstall {
                    image: image(&left),
                    core: left,
                    granted_rights: LanguageRights::all(),
                },
                RuntimeLanguageInstall {
                    image: invalid_right_image,
                    core: right,
                    granted_rights: LanguageRights::all(),
                },
            ],
            COMPILER,
            UNICODE,
            "caps/1",
            [7; 32],
        );

        assert!(matches!(result, Err(InstallLanguageError::InvalidImage(_))));
        assert_eq!(table.installed_count().expect("count"), 0);
    }

    #[test]
    fn runtime_batch_conflict_publishes_nothing_and_changes_no_rights() {
        let table = runtime_test_table();
        let existing_core = core("Existing");
        let existing = table
            .install_runtime(
                existing_core.clone(),
                image(&existing_core),
                LanguageRights::from_rights([LanguageRight::Parse]),
                COMPILER,
                UNICODE,
                "caps/1",
                [7; 32],
            )
            .expect("existing install");
        let fresh = core("Fresh");
        let result = table.install_runtime_batch(
            vec![
                RuntimeLanguageInstall {
                    image: image(&fresh),
                    core: fresh,
                    granted_rights: LanguageRights::all(),
                },
                RuntimeLanguageInstall {
                    image: image(&existing_core),
                    core: existing_core,
                    granted_rights: LanguageRights::all(),
                },
            ],
            COMPILER,
            UNICODE,
            "caps/1",
            [8; 32],
        );

        assert!(matches!(result, Err(InstallLanguageError::ConflictingInstallation(_))));
        assert_eq!(table.installed_count().expect("count"), 1);
        assert!(table
            .authorize(&existing.handle, LanguageRight::Parse)
            .is_ok());
        assert!(matches!(
            table.authorize(&existing.handle, LanguageRight::Bridge),
            Err(LanguageAccessError::MissingRight(LanguageRight::Bridge))
        ));
    }

    #[test]
    fn revoked_language_can_be_reinstalled_with_a_fresh_seal() {
        let table = runtime_test_table();
        let first = install(&table, LanguageRights::all());
        let stale = first.handle.clone();
        table
            .revoke(first.revocation)
            .expect("revoke first generation");

        let second = install(&table, LanguageRights::all());
        assert_ne!(stale, second.handle);
        assert!(matches!(
            table.authorize(&stale, LanguageRight::Parse),
            Err(LanguageAccessError::StaleHandle)
        ));
        assert!(table
            .authorize(&second.handle, LanguageRight::Parse)
            .is_ok());
    }

    #[test]
    fn aliases_are_lexical_capability_bindings_not_fingerprint_lookups() {
        let table = runtime_test_table();
        let grant = install(&table, LanguageRights::all());
        let mut scope = LanguageAliasScope::default();
        scope.bind("calc", grant.handle.clone()).expect("bind");
        assert_eq!(scope.resolve("calc"), Some(grant.handle));
        assert!(scope.resolve("unknown").is_none());
    }

    struct StaticAdapter;

    impl StaticParserAdapter for StaticAdapter {
        fn parse(
            &self,
            _source: &str,
            _category: Option<CategoryId>,
            _host: &dyn RuntimeHost,
            _policy: RuntimePolicy,
        ) -> Result<Vec<WeightedParse>, RuntimeError> {
            Ok(vec![WeightedParse {
                source: None,
                syntax: crate::DynamicValue::Unit,
                value: crate::DynamicValue::Unit,
                weight: crate::ParseWeight::Exact {
                    cost: crate::ExactParseCost::default(),
                    rank: crate::DerivationRank::default(),
                },
                production: Some(crate::ProductionId(0)),
            }])
        }
    }

    #[test]
    fn static_adapter_uses_the_same_capability_table() {
        let table = InstalledLanguageTable::new();
        let grant = table
            .install_static(
                core("Static"),
                Arc::new(StaticAdapter),
                "typed-test/1",
                LanguageRights::from_rights([LanguageRight::Parse]),
                "compile-time/1",
                UNICODE,
                "caps/1",
                [0; 32],
            )
            .expect("install static");
        let parsed = table
            .parse(
                &grant.handle,
                "anything",
                None,
                &crate::DefaultRuntimeHost,
                RuntimePolicy::default(),
            )
            .expect("parse through typed adapter");
        assert_eq!(parsed[0].value, crate::DynamicValue::Unit);
    }

    struct EffectfulStaticAdapter {
        calls: std::sync::atomic::AtomicUsize,
    }

    impl StaticParserAdapter for EffectfulStaticAdapter {
        fn parse(
            &self,
            _source: &str,
            _category: Option<CategoryId>,
            _host: &dyn RuntimeHost,
            _policy: RuntimePolicy,
        ) -> Result<Vec<WeightedParse>, RuntimeError> {
            self.calls.fetch_add(1, Ordering::SeqCst);
            Ok(vec![unit_weighted_parse()])
        }

        fn required_effect_rights(&self) -> LanguageRights {
            LanguageRights::from_rights([LanguageRight::Reduce, LanguageRight::Bridge])
        }
    }

    #[test]
    fn parser_effects_are_authorized_before_static_adapter_execution() {
        let table = InstalledLanguageTable::new();
        let adapter = Arc::new(EffectfulStaticAdapter {
            calls: std::sync::atomic::AtomicUsize::new(0),
        });
        let grant = table
            .install_static(
                core("EffectfulStatic"),
                adapter.clone(),
                "typed-effect-test/1",
                LanguageRights::from_rights([LanguageRight::Parse]),
                "compile-time/1",
                UNICODE,
                "caps/1",
                [31; 32],
            )
            .expect("install effectful adapter");
        assert!(matches!(
            table.parse(
                &grant.handle,
                "anything",
                None,
                &crate::DefaultRuntimeHost,
                RuntimePolicy::default(),
            ),
            Err(InstalledParseError::Access(LanguageAccessError::MissingRight(
                LanguageRight::Reduce
            )))
        ));
        assert_eq!(adapter.calls.load(Ordering::SeqCst), 0);

        let table = InstalledLanguageTable::new();
        let adapter = Arc::new(EffectfulStaticAdapter {
            calls: std::sync::atomic::AtomicUsize::new(0),
        });
        let grant = table
            .install_static(
                core("EffectfulStatic"),
                adapter.clone(),
                "typed-effect-test/1",
                LanguageRights::from_rights([LanguageRight::Parse, LanguageRight::Reduce]),
                "compile-time/1",
                UNICODE,
                "caps/1",
                [31; 32],
            )
            .expect("install adapter without bridge right");
        assert!(matches!(
            table.parse(
                &grant.handle,
                "anything",
                None,
                &crate::DefaultRuntimeHost,
                RuntimePolicy::default(),
            ),
            Err(InstalledParseError::Access(LanguageAccessError::MissingRight(
                LanguageRight::Bridge
            )))
        ));
        assert_eq!(adapter.calls.load(Ordering::SeqCst), 0);
    }

    #[test]
    fn runtime_effect_profile_scans_nested_syntax_iteratively() {
        let mut grammar = core("EffectProfile");
        grammar.tokens.push(crate::TokenDefinition {
            id: crate::TokenId(0),
            name: "effectful".into(),
            pattern: crate::TokenPattern::Literal("x".into()),
            category: Some(CategoryId(0)),
            evaluation: Some(crate::NativeEvaluation::Operator("neg".into())),
            priority: 0,
            mode: crate::ModeId(0),
            channel: "main".into(),
            transition: crate::ModeTransition::default(),
            decoder: crate::TokenDecoder::Text,
            reservation: crate::Reservation::None,
        });
        let mut nested = SyntaxItem::ForeignLanguage {
            slot: "guest".into(),
            open: "{{".into(),
            close: "}}".into(),
        };
        for _ in 0..2_000 {
            nested = SyntaxItem::Optional(vec![nested]);
        }
        grammar.productions.push(crate::Production {
            authored: None,
            id: crate::ProductionId(0),
            constructor: crate::ConstructorId(0),
            label: "NestedForeign".into(),
            result: CategoryId(0),
            syntax: vec![nested],
            precedence: crate::Precedence::default(),
            classification: crate::ProductionClass::default(),
            reduction: 0,
            provenance: None,
        });

        let rights = runtime_effect_rights(&grammar, &RuntimeCapabilityBindings::default());
        assert!(rights.contains(LanguageRight::Reduce));
        assert!(rights.contains(LanguageRight::Bridge));
        std::mem::forget(grammar);
    }

    #[test]
    fn symbolic_template_cache_counts_retained_source() {
        let mut parses = vec![unit_weighted_parse()];
        let original = symbolic_template_weight(&parses);
        let source = crate::RuntimeSource::new(crate::RuntimeSourceNode {
            origin: crate::RuntimeSourceOrigin {
                grammar_fingerprint: [7; 32],
                category: crate::CategoryId(0),
                engine_category: 0,
                engine_rule: Some(0),
                production: Some(crate::ProductionId(0)),
                authored: None,
                span: crate::SourceSpan::default(),
            },
            kind: crate::RuntimeSourceKind::Leaf {
                syntax: crate::DynamicValue::Text("source payload".repeat(32)),
                value: crate::DynamicValue::Integer(7),
            },
        });
        let retained = source.retained_heap_weight();
        assert!(retained > 0);
        parses[0].source = Some(source);
        assert_eq!(symbolic_template_weight(&parses), original + retained);
    }

    #[test]
    fn symbolic_template_cache_counts_shared_carriers_once_across_results() {
        let mut text = String::with_capacity(97);
        text.push_str("shared");
        let source_weight = std::mem::size_of::<crate::RuntimeSourceNode>()
            + 2 * std::mem::size_of::<usize>()
            + text.capacity();
        let source = crate::RuntimeSource::new(crate::RuntimeSourceNode {
            origin: crate::RuntimeSourceOrigin {
                grammar_fingerprint: [7; 32],
                category: crate::CategoryId(0),
                engine_category: 0,
                engine_rule: Some(0),
                production: Some(crate::ProductionId(0)),
                authored: None,
                span: crate::SourceSpan::default(),
            },
            kind: crate::RuntimeSourceKind::Leaf {
                syntax: crate::DynamicValue::Text(text),
                value: crate::DynamicValue::Integer(7),
            },
        });
        let mut parses = Vec::with_capacity(5);
        for _ in 0..3 {
            let mut parse = unit_weighted_parse();
            parse.source = Some(source.clone());
            parse.syntax = crate::DynamicValue::Source {
                source: source.clone(),
                projection: crate::RuntimeSourceProjection::Syntax,
            };
            parse.value = crate::DynamicValue::Source {
                source: source.clone(),
                projection: crate::RuntimeSourceProjection::Value,
            };
            parses.push(parse);
        }
        let expected = parses.capacity() * std::mem::size_of::<WeightedParse>() + source_weight;
        assert_eq!(symbolic_template_weight(&parses), expected);
    }

    fn unit_weighted_parse() -> WeightedParse {
        WeightedParse {
            source: None,
            syntax: crate::DynamicValue::Unit,
            value: crate::DynamicValue::Unit,
            weight: crate::ParseWeight::Exact {
                cost: crate::ExactParseCost::default(),
                rank: crate::DerivationRank::default(),
            },
            production: Some(crate::ProductionId(0)),
        }
    }

    struct CountingTemplateAdapter {
        calls: std::sync::atomic::AtomicUsize,
        commitment: Option<[u8; 32]>,
        release: Option<Arc<(Mutex<bool>, Condvar)>>,
    }

    impl CountingTemplateAdapter {
        fn committed() -> Self {
            Self {
                calls: std::sync::atomic::AtomicUsize::new(0),
                commitment: Some([17; 32]),
                release: None,
            }
        }

        fn calls(&self) -> usize {
            self.calls.load(Ordering::SeqCst)
        }
    }

    impl StaticParserAdapter for CountingTemplateAdapter {
        fn parse(
            &self,
            _source: &str,
            _category: Option<CategoryId>,
            _host: &dyn RuntimeHost,
            _policy: RuntimePolicy,
        ) -> Result<Vec<WeightedParse>, RuntimeError> {
            Ok(vec![unit_weighted_parse()])
        }

        fn parse_template(
            &self,
            _pieces: &[RuntimeTemplatePiece],
            _holes: &[RuntimeTemplateHole],
            _category: Option<CategoryId>,
            _host: &dyn RuntimeHost,
            _policy: RuntimePolicy,
        ) -> Result<Vec<WeightedParse>, RuntimeError> {
            self.calls.fetch_add(1, Ordering::SeqCst);
            if let Some(release) = &self.release {
                let (lock, ready) = release.as_ref();
                let mut released = recover_lock(lock);
                while !*released {
                    released = ready
                        .wait(released)
                        .unwrap_or_else(std::sync::PoisonError::into_inner);
                }
            }
            Ok(vec![unit_weighted_parse()])
        }

        fn template_cache_commitment(&self) -> Option<[u8; 32]> {
            self.commitment
        }
    }

    fn install_template_adapter(
        table: &InstalledLanguageTable,
        adapter: Arc<CountingTemplateAdapter>,
    ) -> InstalledLanguageGrant {
        table
            .install_static(
                core("CachedStatic"),
                adapter,
                "typed-template-test/1",
                LanguageRights::from_rights([
                    LanguageRight::Parse,
                    LanguageRight::Construct,
                    LanguageRight::Match,
                ]),
                "compile-time/1",
                UNICODE,
                "caps/1",
                [19; 32],
            )
            .expect("install template adapter")
    }

    fn parse_static_template(
        table: &InstalledLanguageTable,
        handle: &InstalledLanguageHandle,
        text: &str,
        host: &dyn RuntimeHost,
        policy: RuntimePolicy,
    ) -> Result<Vec<WeightedParse>, InstalledParseError> {
        table.parse_template(
            handle,
            &[RuntimeTemplatePiece::Text(text.into())],
            &[],
            None,
            host,
            policy,
            LanguageRight::Construct,
        )
    }

    #[test]
    fn identical_symbolic_templates_are_memoized_once() {
        let table = InstalledLanguageTable::new();
        let adapter = Arc::new(CountingTemplateAdapter::committed());
        let grant = install_template_adapter(&table, adapter.clone());
        let policy = RuntimePolicy::default();

        parse_static_template(&table, &grant.handle, "x", &crate::DefaultRuntimeHost, policy)
            .expect("first template parse");
        parse_static_template(&table, &grant.handle, "x", &crate::DefaultRuntimeHost, policy)
            .expect("cached template parse");

        assert_eq!(adapter.calls(), 1);
    }

    #[test]
    fn symbolic_template_cache_commits_each_lexical_resource_limit() {
        let table = InstalledLanguageTable::new();
        let adapter = Arc::new(CountingTemplateAdapter::committed());
        let grant = install_template_adapter(&table, adapter.clone());
        let baseline = RuntimePolicy::default();
        let mut policies = [baseline; 4];
        policies[1].max_lexer_states -= 1;
        policies[2].max_lexer_edges -= 1;
        policies[3].max_lexer_work -= 1;
        for policy in policies {
            for _ in 0..2 {
                parse_static_template(
                    &table,
                    &grant.handle,
                    "x",
                    &crate::DefaultRuntimeHost,
                    policy,
                )
                .expect("template parse under exact policy");
            }
        }
        assert_eq!(adapter.calls(), 4, "different limits cannot reuse an earlier policy's result");
    }

    #[test]
    fn symbolic_template_cache_is_fifo_bounded_and_zero_disables_it() {
        let table = InstalledLanguageTable::new();
        let adapter = Arc::new(CountingTemplateAdapter::committed());
        let grant = install_template_adapter(&table, adapter.clone());
        let one_entry = RuntimePolicy {
            max_symbolic_template_cache_entries: 1,
            ..RuntimePolicy::default()
        };

        parse_static_template(&table, &grant.handle, "x", &crate::DefaultRuntimeHost, one_entry)
            .expect("cache x");
        parse_static_template(&table, &grant.handle, "y", &crate::DefaultRuntimeHost, one_entry)
            .expect("cache y and evict x");
        parse_static_template(&table, &grant.handle, "x", &crate::DefaultRuntimeHost, one_entry)
            .expect("reparse evicted x");
        assert_eq!(adapter.calls(), 3);

        let mut disabled = one_entry;
        disabled.max_symbolic_template_cache_entries = 0;
        parse_static_template(&table, &grant.handle, "z", &crate::DefaultRuntimeHost, disabled)
            .expect("uncached z");
        parse_static_template(&table, &grant.handle, "z", &crate::DefaultRuntimeHost, disabled)
            .expect("uncached z again");
        assert_eq!(adapter.calls(), 5);
    }

    #[test]
    fn symbolic_template_cache_rejects_results_over_its_weight_budget() {
        let table = InstalledLanguageTable::new();
        let adapter = Arc::new(CountingTemplateAdapter::committed());
        let grant = install_template_adapter(&table, adapter.clone());
        let policy = RuntimePolicy {
            max_symbolic_template_cache_weight: 1,
            ..RuntimePolicy::default()
        };

        parse_static_template(&table, &grant.handle, "x", &crate::DefaultRuntimeHost, policy)
            .expect("oversize parse");
        parse_static_template(&table, &grant.handle, "x", &crate::DefaultRuntimeHost, policy)
            .expect("oversize parse is not retained");
        assert_eq!(adapter.calls(), 2);
    }

    struct UncommittedHost;

    impl RuntimeHost for UncommittedHost {}

    #[test]
    fn uncommitted_host_or_adapter_bypasses_symbolic_memoization() {
        let table = InstalledLanguageTable::new();
        let adapter = Arc::new(CountingTemplateAdapter::committed());
        let grant = install_template_adapter(&table, adapter.clone());
        let policy = RuntimePolicy::default();
        parse_static_template(&table, &grant.handle, "x", &UncommittedHost, policy)
            .expect("uncommitted host parse");
        parse_static_template(&table, &grant.handle, "x", &UncommittedHost, policy)
            .expect("uncommitted host parse again");
        assert_eq!(adapter.calls(), 2);

        let table = InstalledLanguageTable::new();
        let adapter = Arc::new(CountingTemplateAdapter {
            calls: std::sync::atomic::AtomicUsize::new(0),
            commitment: None,
            release: None,
        });
        let grant = install_template_adapter(&table, adapter.clone());
        parse_static_template(&table, &grant.handle, "x", &crate::DefaultRuntimeHost, policy)
            .expect("uncommitted adapter parse");
        parse_static_template(&table, &grant.handle, "x", &crate::DefaultRuntimeHost, policy)
            .expect("uncommitted adapter parse again");
        assert_eq!(adapter.calls(), 2);
    }

    struct CountingCommittedHost {
        commitment_reads: std::sync::atomic::AtomicUsize,
        epoch: AtomicU64,
    }

    impl RuntimeHost for CountingCommittedHost {
        fn semantic_cache_commitment(&self) -> Option<[u8; 32]> {
            self.commitment_reads.fetch_add(1, Ordering::SeqCst);
            let mut commitment = [0; 32];
            commitment[..8].copy_from_slice(&self.epoch.load(Ordering::SeqCst).to_be_bytes());
            Some(commitment)
        }
    }

    #[test]
    fn concurrent_identical_templates_share_one_in_flight_parse() {
        let table = Arc::new(InstalledLanguageTable::new());
        let release = Arc::new((Mutex::new(false), Condvar::new()));
        let adapter = Arc::new(CountingTemplateAdapter {
            calls: std::sync::atomic::AtomicUsize::new(0),
            commitment: Some([17; 32]),
            release: Some(release.clone()),
        });
        let grant = install_template_adapter(&table, adapter.clone());
        let host = Arc::new(CountingCommittedHost {
            commitment_reads: std::sync::atomic::AtomicUsize::new(0),
            epoch: AtomicU64::new(1),
        });
        let first_table = table.clone();
        let first_handle = grant.handle.clone();
        let first_host = host.clone();
        let first = std::thread::spawn(move || {
            parse_static_template(
                &first_table,
                &first_handle,
                "x",
                first_host.as_ref(),
                RuntimePolicy::default(),
            )
        });
        while adapter.calls() == 0 {
            std::thread::yield_now();
        }

        let second_table = table.clone();
        let second_handle = grant.handle.clone();
        let second_host = host.clone();
        let second = std::thread::spawn(move || {
            parse_static_template(
                &second_table,
                &second_handle,
                "x",
                second_host.as_ref(),
                RuntimePolicy::default(),
            )
        });
        while host.commitment_reads.load(Ordering::SeqCst) < 2 {
            std::thread::yield_now();
        }
        assert_eq!(adapter.calls(), 1);
        {
            let (lock, ready) = release.as_ref();
            *recover_lock(lock) = true;
            ready.notify_all();
        }
        first.join().expect("first worker").expect("first parse");
        second.join().expect("second worker").expect("second parse");
        assert_eq!(adapter.calls(), 1);
    }

    #[test]
    fn changing_the_host_semantic_epoch_invalidates_the_cache_key() {
        let table = InstalledLanguageTable::new();
        let adapter = Arc::new(CountingTemplateAdapter::committed());
        let grant = install_template_adapter(&table, adapter.clone());
        let host = CountingCommittedHost {
            commitment_reads: std::sync::atomic::AtomicUsize::new(0),
            epoch: AtomicU64::new(1),
        };
        let policy = RuntimePolicy::default();

        parse_static_template(&table, &grant.handle, "x", &host, policy).expect("epoch one parse");
        parse_static_template(&table, &grant.handle, "x", &host, policy)
            .expect("epoch one cache hit");
        host.epoch.store(2, Ordering::SeqCst);
        parse_static_template(&table, &grant.handle, "x", &host, policy).expect("epoch two parse");

        assert_eq!(adapter.calls(), 2);
    }

    struct ReentrantTemplateAdapter {
        table: Arc<InstalledLanguageTable>,
        handle: Mutex<Option<InstalledLanguageHandle>>,
    }

    impl StaticParserAdapter for ReentrantTemplateAdapter {
        fn parse(
            &self,
            _source: &str,
            _category: Option<CategoryId>,
            _host: &dyn RuntimeHost,
            _policy: RuntimePolicy,
        ) -> Result<Vec<WeightedParse>, RuntimeError> {
            Ok(vec![unit_weighted_parse()])
        }

        fn parse_template(
            &self,
            pieces: &[RuntimeTemplatePiece],
            holes: &[RuntimeTemplateHole],
            category: Option<CategoryId>,
            _host: &dyn RuntimeHost,
            policy: RuntimePolicy,
        ) -> Result<Vec<WeightedParse>, RuntimeError> {
            let handle = recover_lock(&self.handle)
                .clone()
                .expect("test handle installed before parsing");
            match self.table.parse_template(
                &handle,
                pieces,
                holes,
                category,
                &crate::DefaultRuntimeHost,
                policy,
                LanguageRight::Construct,
            ) {
                Err(InstalledParseError::Parse(error)) => Err(error),
                Err(InstalledParseError::Access(error)) => {
                    Err(RuntimeError::Reduction(format!("unexpected access error: {error:?}")))
                },
                Ok(_) => Err(RuntimeError::Reduction(
                    "reentrant template parse unexpectedly succeeded".into(),
                )),
            }
        }

        fn template_cache_commitment(&self) -> Option<[u8; 32]> {
            Some([23; 32])
        }
    }

    #[test]
    fn same_thread_same_key_reentry_is_rejected_without_recursion() {
        let table = Arc::new(InstalledLanguageTable::new());
        let adapter = Arc::new(ReentrantTemplateAdapter {
            table: table.clone(),
            handle: Mutex::new(None),
        });
        let grant = table
            .install_static(
                core("ReentrantStatic"),
                adapter.clone(),
                "typed-template-reentrant-test/1",
                LanguageRights::from_rights([LanguageRight::Parse, LanguageRight::Construct]),
                "compile-time/1",
                UNICODE,
                "caps/1",
                [29; 32],
            )
            .expect("install reentrant adapter");
        *recover_lock(&adapter.handle) = Some(grant.handle.clone());

        assert!(matches!(
            parse_static_template(
                &table,
                &grant.handle,
                "x",
                &crate::DefaultRuntimeHost,
                RuntimePolicy::default(),
            ),
            Err(InstalledParseError::Parse(RuntimeError::TemplateCacheCycle))
        ));
    }

    struct RevokeDuringParseAdapter {
        table: Arc<InstalledLanguageTable>,
        authority: std::sync::Mutex<Option<LanguageRevocationAuthority>>,
    }

    impl StaticParserAdapter for RevokeDuringParseAdapter {
        fn parse(
            &self,
            _source: &str,
            _category: Option<CategoryId>,
            _host: &dyn RuntimeHost,
            _policy: RuntimePolicy,
        ) -> Result<Vec<WeightedParse>, RuntimeError> {
            let authority = self
                .authority
                .lock()
                .expect("test revocation slot")
                .take()
                .expect("test installs revocation authority before parsing");
            self.table
                .revoke(authority)
                .expect("revocation during parse");
            Ok(vec![WeightedParse {
                source: None,
                syntax: crate::DynamicValue::Unit,
                value: crate::DynamicValue::Unit,
                weight: crate::ParseWeight::Exact {
                    cost: crate::ExactParseCost::default(),
                    rank: crate::DerivationRank::default(),
                },
                production: Some(crate::ProductionId(0)),
            }])
        }
    }

    #[test]
    fn revocation_during_parse_discards_the_unpublishable_result() {
        let table = Arc::new(InstalledLanguageTable::new());
        let adapter = Arc::new(RevokeDuringParseAdapter {
            table: table.clone(),
            authority: std::sync::Mutex::new(None),
        });
        let grant = table
            .install_static(
                core("RevocationRace"),
                adapter.clone(),
                "typed-test/1",
                LanguageRights::from_rights([LanguageRight::Parse]),
                "compile-time/1",
                UNICODE,
                "caps/1",
                [0; 32],
            )
            .expect("install revocation-race adapter");
        *adapter.authority.lock().expect("test revocation slot") = Some(grant.revocation);

        assert!(matches!(
            table.parse(
                &grant.handle,
                "anything",
                None,
                &crate::DefaultRuntimeHost,
                RuntimePolicy::default(),
            ),
            Err(InstalledParseError::Access(LanguageAccessError::StaleHandle))
        ));
    }

    fn theorem_kernel(language: [u8; 32], rights: SpaceRights) -> TheoremChannelKernel {
        let membership = AdmissionTheorem::membership(CategoryId(0));
        theorem_kernel_with(language, membership, membership, rights, 16)
    }

    fn theorem_kernel_with(
        language: [u8; 32],
        channel_theorem: AdmissionTheorem,
        space_theorem: AdmissionTheorem,
        rights: SpaceRights,
        proof_cache_capacity: usize,
    ) -> TheoremChannelKernel {
        theorem_kernel_with_budget(
            language,
            channel_theorem,
            space_theorem,
            rights,
            AdmissionBudget::structural(),
            proof_cache_capacity,
        )
    }

    fn theorem_kernel_with_budget(
        language: [u8; 32],
        channel_theorem: AdmissionTheorem,
        space_theorem: AdmissionTheorem,
        rights: SpaceRights,
        admission_budget: AdmissionBudget,
        proof_cache_capacity: usize,
    ) -> TheoremChannelKernel {
        TheoremChannelKernel::new(
            TheoremChannelDescriptor::new(language, CategoryId(0), channel_theorem, space_theorem)
                .expect("channel descriptor"),
            rights,
            Arc::new(StructuralTheoremChecker::default()),
            admission_budget,
            proof_cache_capacity,
        )
    }

    #[derive(Debug)]
    struct AlwaysUndeterminedChecker;

    impl AdmissionChecker for AlwaysUndeterminedChecker {
        fn checker_abi(&self) -> &str {
            "test-undetermined-checker/1"
        }

        fn limit_profile(&self) -> &str {
            "test-undetermined-limits/1"
        }

        fn check(&self, _request: AdmissionRequest<'_>) -> AdmissionDecision {
            AdmissionDecision::Undetermined {
                reason: AdmissionUndetermined::CheckerDefined(7),
                usage: AdmissionUsage::new(1, 0),
            }
        }
    }

    #[derive(Debug)]
    struct EvidenceChecker;

    impl AdmissionChecker for EvidenceChecker {
        fn checker_abi(&self) -> &str {
            "test-evidence-checker/1"
        }

        fn limit_profile(&self) -> &str {
            "test-evidence-limits/1"
        }

        fn check(&self, request: AdmissionRequest<'_>) -> AdmissionDecision {
            AdmissionDecision::Proven(ProvenAdmission::from_checked_certificate(
                AdmissionCertificate::from_checked_evidence(
                    request.term,
                    request.theorem,
                    self.checker_abi(),
                    self.limit_profile(),
                    vec![0xa5],
                ),
                AdmissionUsage::new(1, 1),
            ))
        }
    }

    #[test]
    fn theorem_channel_revalidates_space_epoch_before_mutation() {
        let table = runtime_test_table();
        let grant = install(
            &table,
            LanguageRights::from_rights([
                LanguageRight::Publish,
                LanguageRight::Match,
                LanguageRight::Check,
            ]),
        );
        let kernel = theorem_kernel(grant.handle.fingerprint(), SpaceRights::all());
        let prepared = kernel
            .prepare_produce(&table, &grant.handle, TermHash([4; 32]))
            .expect("prepare admitted produce");
        kernel.revoke().expect("revoke channel authority");
        let mut called = false;
        assert!(matches!(
            kernel.commit_produce(&table, prepared, |_| called = true),
            Err(TheoremChannelError::StaleEpoch)
        ));
        assert!(!called, "rejection must not invoke the mutation callback");
    }

    #[test]
    fn proof_cache_hit_cannot_bypass_language_revocation() {
        let table = runtime_test_table();
        let grant = install(
            &table,
            LanguageRights::from_rights([
                LanguageRight::Publish,
                LanguageRight::Match,
                LanguageRight::Check,
            ]),
        );
        let kernel = theorem_kernel(grant.handle.fingerprint(), SpaceRights::all());
        let prepared = kernel
            .prepare_produce(&table, &grant.handle, TermHash([5; 32]))
            .expect("prepare fills the proof cache");
        table
            .revoke(grant.revocation)
            .expect("revoke installed language");
        let mut called = false;
        assert!(matches!(
            kernel.commit_produce(&table, prepared, |_| called = true),
            Err(TheoremChannelError::LanguageAccess(LanguageAccessError::StaleHandle))
        ));
        assert!(!called, "cached proof truth is not live authority");
    }

    #[test]
    fn proof_cache_hit_cannot_replace_check_authority() {
        let table = runtime_test_table();
        let grant = install(
            &table,
            LanguageRights::from_rights([LanguageRight::Publish, LanguageRight::Check]),
        );
        let kernel = theorem_kernel(grant.handle.fingerprint(), SpaceRights::all());
        let term_hash = TermHash([51; 32]);
        kernel
            .prepare_produce(&table, &grant.handle, term_hash)
            .expect("authorized check fills the exact proof cache");
        let publish_only = grant
            .handle
            .attenuate(&LanguageRights::from_rights([LanguageRight::Publish]));
        assert!(matches!(
            kernel.prepare_produce(&table, &publish_only, term_hash),
            Err(TheoremChannelError::LanguageAccess(LanguageAccessError::MissingRight(
                LanguageRight::Check
            )))
        ));
    }

    #[test]
    fn bounded_admission_exhaustion_is_undetermined_and_fails_closed() {
        let table = runtime_test_table();
        let grant = install(
            &table,
            LanguageRights::from_rights([LanguageRight::Publish, LanguageRight::Check]),
        );
        let theorem = AdmissionTheorem::membership(CategoryId(0));
        let kernel = theorem_kernel_with_budget(
            grant.handle.fingerprint(),
            theorem,
            theorem,
            SpaceRights::all(),
            AdmissionBudget::new(0, 0),
            16,
        );
        assert!(matches!(
            kernel.prepare_produce(&table, &grant.handle, TermHash([52; 32])),
            Err(TheoremChannelError::AdmissionUndetermined {
                reason: AdmissionUndetermined::WorkBudgetExhausted { required: 1, available: 0 },
                ..
            })
        ));
    }

    #[test]
    fn theorem_channel_dispatches_through_the_neutral_checker_interface() {
        let table = runtime_test_table();
        let grant = install(
            &table,
            LanguageRights::from_rights([LanguageRight::Publish, LanguageRight::Check]),
        );
        let theorem = AdmissionTheorem::membership(CategoryId(0));
        let kernel = TheoremChannelKernel::new(
            TheoremChannelDescriptor::new(
                grant.handle.fingerprint(),
                CategoryId(0),
                theorem,
                theorem,
            )
            .expect("channel descriptor"),
            SpaceRights::all(),
            Arc::new(AlwaysUndeterminedChecker),
            AdmissionBudget::structural(),
            16,
        );
        assert!(matches!(
            kernel.prepare_produce(&table, &grant.handle, TermHash([56; 32])),
            Err(TheoremChannelError::AdmissionUndetermined {
                reason: AdmissionUndetermined::CheckerDefined(7),
                ..
            })
        ));
    }

    #[test]
    fn neutral_checker_can_return_bounded_evidence_across_the_module_boundary() {
        let table = runtime_test_table();
        let grant = install(
            &table,
            LanguageRights::from_rights([LanguageRight::Publish, LanguageRight::Check]),
        );
        let theorem = AdmissionTheorem::membership(CategoryId(0));
        let kernel = TheoremChannelKernel::new(
            TheoremChannelDescriptor::new(
                grant.handle.fingerprint(),
                CategoryId(0),
                theorem,
                theorem,
            )
            .expect("channel descriptor"),
            SpaceRights::all(),
            Arc::new(EvidenceChecker),
            AdmissionBudget::new(1, 1),
            16,
        );
        let message = kernel
            .commit_produce(
                &table,
                kernel
                    .prepare_produce(&table, &grant.handle, TermHash([57; 32]))
                    .expect("evidence-bearing admission prepares"),
                |message| message,
            )
            .expect("evidence-bearing admission commits");
        assert_eq!(message.certificate().evidence(), &[0xa5]);
        assert_eq!(message.proof().usage(), AdmissionUsage::new(1, 1));
    }

    #[test]
    fn presented_certificate_mismatch_is_refuted_before_prepare() {
        let table = runtime_test_table();
        let grant = install(
            &table,
            LanguageRights::from_rights([LanguageRight::Publish, LanguageRight::Check]),
        );
        let kernel = theorem_kernel(grant.handle.fingerprint(), SpaceRights::all());
        let first = kernel
            .commit_produce(
                &table,
                kernel
                    .prepare_produce(&table, &grant.handle, TermHash([53; 32]))
                    .expect("first proof"),
                |message| message,
            )
            .expect("first admission");
        assert!(matches!(
            kernel.prepare_produce_with_certificate(
                &table,
                &grant.handle,
                TermHash([54; 32]),
                Some(first.certificate()),
            ),
            Err(TheoremChannelError::AdmissionRefuted {
                reason: AdmissionRefutation::CertificateMismatch,
                ..
            })
        ));
    }

    #[test]
    fn language_revocation_cannot_interleave_with_atomic_commit_callback() {
        let table = Arc::new(runtime_test_table());
        let grant = install(
            &table,
            LanguageRights::from_rights([LanguageRight::Publish, LanguageRight::Check]),
        );
        let handle = grant.handle.clone();
        let kernel = Arc::new(theorem_kernel(handle.fingerprint(), SpaceRights::all()));
        let prepared = kernel
            .prepare_produce(&table, &handle, TermHash([55; 32]))
            .expect("prepare before concurrent revocation");
        let (entered_tx, entered_rx) = std::sync::mpsc::channel();
        let (release_tx, release_rx) = std::sync::mpsc::channel();
        let commit_table = table.clone();
        let commit_kernel = kernel.clone();
        let commit_thread = std::thread::spawn(move || {
            commit_kernel.commit_produce(&commit_table, prepared, |_| {
                assert!(
                    commit_table.state.try_write().is_err(),
                    "registry revocation lock must remain excluded through the callback",
                );
                entered_tx.send(()).expect("announce guarded callback");
                release_rx.recv().expect("release guarded callback");
            })
        });
        entered_rx.recv().expect("commit callback entered");

        let (attempt_tx, attempt_rx) = std::sync::mpsc::channel();
        let (revoked_tx, revoked_rx) = std::sync::mpsc::channel();
        let revoke_table = table.clone();
        let revoke_thread = std::thread::spawn(move || {
            attempt_tx.send(()).expect("announce revocation attempt");
            let result = revoke_table.revoke(grant.revocation);
            revoked_tx.send(result).expect("publish revocation result");
        });
        attempt_rx.recv().expect("revocation thread started");
        assert!(matches!(revoked_rx.try_recv(), Err(std::sync::mpsc::TryRecvError::Empty)));
        release_tx.send(()).expect("complete atomic callback");
        commit_thread
            .join()
            .expect("commit thread")
            .expect("commit succeeds before revocation");
        revoked_rx
            .recv()
            .expect("revocation result")
            .expect("revocation succeeds after callback");
        revoke_thread.join().expect("revocation thread");
        assert!(matches!(
            table.authorize(&handle, LanguageRight::Publish),
            Err(LanguageAccessError::StaleHandle)
        ));
    }

    #[test]
    fn theorem_channel_rejects_a_capable_handle_for_another_language() {
        let table = runtime_test_table();
        let channel_language = install(
            &table,
            LanguageRights::from_rights([
                LanguageRight::Publish,
                LanguageRight::Match,
                LanguageRight::Check,
            ]),
        );
        let other_core = core("OtherLanguage");
        let other_language = table
            .install_runtime(
                other_core.clone(),
                image(&other_core),
                LanguageRights::from_rights([
                    LanguageRight::Publish,
                    LanguageRight::Match,
                    LanguageRight::Check,
                ]),
                COMPILER,
                UNICODE,
                "caps/1",
                [7; 32],
            )
            .expect("install other language");
        let kernel = theorem_kernel(channel_language.handle.fingerprint(), SpaceRights::all());
        assert!(matches!(
            kernel.prepare_produce(&table, &other_language.handle, TermHash([42; 32])),
            Err(TheoremChannelError::LanguageMismatch)
        ));

        let message = kernel
            .commit_produce(
                &table,
                kernel
                    .prepare_produce(&table, &channel_language.handle, TermHash([43; 32]))
                    .expect("prepare channel message"),
                |message| message,
            )
            .expect("commit channel message");
        let pattern = TypedPatternDescriptor::new(
            channel_language.handle.fingerprint(),
            CategoryId(0),
            [44; 32],
            None,
            Vec::new(),
            0,
        )
        .expect("capture-free pattern");
        assert!(matches!(
            kernel.prepare_consume(&table, &other_language.handle, &message, &pattern, &[]),
            Err(TheoremChannelError::LanguageMismatch)
        ));
    }

    #[test]
    fn typed_consume_carries_checked_message_and_capture_evidence() {
        let table = runtime_test_table();
        let grant = install(
            &table,
            LanguageRights::from_rights([
                LanguageRight::Publish,
                LanguageRight::Match,
                LanguageRight::Check,
            ]),
        );
        let language = grant.handle.fingerprint();
        let kernel = theorem_kernel(language, SpaceRights::all());
        let term_hash = TermHash([6; 32]);
        let prepared = kernel
            .prepare_produce(&table, &grant.handle, term_hash)
            .expect("prepare produce");
        let message = kernel
            .commit_produce(&table, prepared, |message| message)
            .expect("commit produce");
        let capture_hash = TermHash([7; 32]);
        let pattern = TypedPatternDescriptor::new(
            language,
            CategoryId(0),
            [8; 32],
            Some(term_hash),
            vec![CategoryId(0)],
            8,
        )
        .expect("typed pattern");
        let prepared = kernel
            .prepare_consume(&table, &grant.handle, &message, &pattern, &[capture_hash])
            .expect("prepare typed match");
        let evidence = kernel
            .commit_consume(&table, prepared, |evidence| evidence)
            .expect("commit consume");
        assert_eq!(evidence.pattern_id(), pattern.id());
        assert_eq!(evidence.message(), &message);
        assert_eq!(evidence.captures().len(), 1);
        assert_eq!(evidence.captures()[0].term().term_hash(), capture_hash);
    }

    #[test]
    fn zero_capacity_proof_cache_is_semantics_inert() {
        let table = runtime_test_table();
        let grant = install(
            &table,
            LanguageRights::from_rights([
                LanguageRight::Publish,
                LanguageRight::Match,
                LanguageRight::Check,
            ]),
        );
        let kernel = theorem_kernel_with(
            grant.handle.fingerprint(),
            AdmissionTheorem::membership(CategoryId(0)),
            AdmissionTheorem::membership(CategoryId(0)),
            SpaceRights::all(),
            0,
        );
        let prepared = kernel
            .prepare_produce(&table, &grant.handle, TermHash([9; 32]))
            .expect("proof checking must not depend on cache insertion");
        let message = kernel
            .commit_produce(&table, prepared, |message| message)
            .expect("cache-free produce commits");
        let pattern = TypedPatternDescriptor::new(
            grant.handle.fingerprint(),
            CategoryId(0),
            [10; 32],
            None,
            Vec::new(),
            0,
        )
        .expect("capture-free pattern");
        let prepared = kernel
            .prepare_consume(&table, &grant.handle, &message, &pattern, &[])
            .expect("cache-free consume prepares");
        kernel
            .commit_consume(&table, prepared, |_| ())
            .expect("cache-free consume commits");
    }

    #[test]
    fn theorem_reindexing_checks_the_target_predicate_and_recertifies() {
        let table = runtime_test_table();
        let grant = install(
            &table,
            LanguageRights::from_rights([
                LanguageRight::Publish,
                LanguageRight::Match,
                LanguageRight::Check,
            ]),
        );
        let language = grant.handle.fingerprint();
        let membership = AdmissionTheorem::membership(CategoryId(0));
        let source = theorem_kernel_with(language, membership, membership, SpaceRights::all(), 4);
        let accepted_hash = TermHash([11; 32]);
        let message = source
            .commit_produce(
                &table,
                source
                    .prepare_produce(&table, &grant.handle, accepted_hash)
                    .expect("membership produce"),
                |message| message,
            )
            .expect("membership commit");
        let exact = AdmissionTheorem::exact(CategoryId(0), accepted_hash);
        let target = theorem_kernel_with(language, exact, membership, SpaceRights::all(), 4);
        let pattern =
            TypedPatternDescriptor::new(language, CategoryId(0), [12; 32], None, Vec::new(), 0)
                .expect("capture-free pattern");
        let checked = target
            .prepare_consume(&table, &grant.handle, &message, &pattern, &[])
            .expect("matching exact theorem is proved locally");
        let evidence = target
            .commit_consume(&table, checked, |evidence| evidence)
            .expect("reindexed consume");
        assert_eq!(evidence.message().certificate().theorem(), exact);

        let rejecting = theorem_kernel_with(
            language,
            AdmissionTheorem::exact(CategoryId(0), TermHash([13; 32])),
            membership,
            SpaceRights::all(),
            4,
        );
        assert!(matches!(
            rejecting.prepare_consume(&table, &grant.handle, &message, &pattern, &[]),
            Err(TheoremChannelError::AdmissionRefuted {
                reason: AdmissionRefutation::TheoremDoesNotHold,
                ..
            })
        ));
    }

    #[test]
    fn consume_revalidates_space_epoch_before_mutation() {
        let table = runtime_test_table();
        let grant = install(
            &table,
            LanguageRights::from_rights([
                LanguageRight::Publish,
                LanguageRight::Match,
                LanguageRight::Check,
            ]),
        );
        let kernel = theorem_kernel(grant.handle.fingerprint(), SpaceRights::all());
        let message = kernel
            .commit_produce(
                &table,
                kernel
                    .prepare_produce(&table, &grant.handle, TermHash([14; 32]))
                    .expect("prepare produce"),
                |message| message,
            )
            .expect("commit produce");
        let pattern = TypedPatternDescriptor::new(
            grant.handle.fingerprint(),
            CategoryId(0),
            [15; 32],
            None,
            Vec::new(),
            0,
        )
        .expect("capture-free pattern");
        let prepared = kernel
            .prepare_consume(&table, &grant.handle, &message, &pattern, &[])
            .expect("prepare consume");
        kernel
            .attenuate_space_rights(&SpaceRights::from_rights([SpaceRight::Produce]))
            .expect("remove consume authority");
        let mut called = false;
        assert!(matches!(
            kernel.commit_consume(&table, prepared, |_| called = true),
            Err(TheoremChannelError::StaleEpoch)
        ));
        assert!(!called, "stale consume must not reach the mutation callback");
    }
}
