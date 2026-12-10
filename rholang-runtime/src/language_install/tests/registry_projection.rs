//! Installation by URI of a Registry module with a `language/4` export.
//!
//! The Registry graph check of the RegistryModule arm lowers no export. The
//! installer lowers each export of the entry and binds a `language/4` export
//! to the compiled Rholang host profile, exactly as it does for an inline DDL
//! module. These tests check the positive case and the refusal controls.

use super::*;
use crate::host_profile::RholangHostProfileError;
use mettail_elab::module::CanonicalModuleDependency;

const BASE_URI: &str = "rho:test:registry-base";
const FLAG_URI: &str = "rho:test:registry-flag";

const BASE_SOURCE: &str = r#"Module RegistryBase {
    Theory Base() { Types { BaseExpr; } Terms { BaseLiteral . |- "base" : BaseExpr; } }
    theory Base()
}"#;

const FLAG_SOURCE: &str = r#"import "rho:test:registry-base" as base
Module RegistryFlag {
    Theory FlagTheory() {
        Types { noadmit Flag; noadmit Holder; }
        Terms {
            On . |- "on" : Flag;
            Off . |- "off" : Flag;
            Box . flag: Flag |- "box" "(" flag ")" : Holder;
            Check . flag: Flag |- "check" "(" flag ")" : Flag;
        }
        Rewrites {
            CheckOn : (Check (On)) ~> (On);
            CheckOff : (Check (Off)) ~> (Off);
            projection Identity : Flag <~> host::Bool {
                OnIdentity : (On) <~> true;
                OffIdentity : (Off) <~> false;
            }
        }
    }
    theory FlagTheory()
    theory base.Base()
}"#;

fn registry(
    modules: impl IntoIterator<Item = (&'static str, RegistryModuleValue)>,
    trust_error: Option<&str>,
) -> MemoryRegistry {
    MemoryRegistry {
        modules: modules
            .into_iter()
            .map(|(uri, record)| (uri.to_owned(), record))
            .collect(),
        languages: HashMap::new(),
        trust_error: trust_error.map(str::to_owned),
    }
}

/// Elaborate the projected entry as the node startup pin elaborates a
/// published DDL `Module`: under its Registry URI, with the host signature of
/// a live installer, and with its import resolved through the Registry.
fn published_flag(base: &RegistryModuleValue) -> RegistryModuleValue {
    let service = LanguageInstallService::new(
        Arc::new(registry([(BASE_URI, base.clone())], None)),
        LanguageInstallPolicy::default(),
    );
    let (_, host_profile) = service
        .builtin_host_profile_binding()
        .expect("compiled Rholang host profile is available");
    let host_signature = host_profile
        .raw_signature()
        .expect("compiled Rholang host signature is checked");
    let InstallCandidate::Ddl(ParsedDdl::Module(module)) = rholang_ddl_candidate(FLAG_SOURCE)
    else {
        panic!("the projected fixture lowers to a module declaration")
    };
    let resolver = RegistryResolver::new(RegistryLanguageReader(service.registry.as_ref()));
    let elaborated = mettail_elab::elaborate_module_ast_at_with_host(
        &ModuleRef::Registry(FLAG_URI.into()),
        module,
        &resolver,
        &host_signature,
    )
    .expect("the projected module elaborates under its Registry URI");
    let canonical = CanonicalModuleValue::from_rho_value(&elaborated.canonical_value)
        .expect("the elaborator emits module/1");
    RegistryModuleValue::new(String::new(), canonical, RhoValue::Nil)
}

fn export_fingerprints(batch: &InstalledLanguageBatchReceipt) -> Vec<(String, [u8; 32])> {
    let mut fingerprints = Vec::with_capacity(batch.exports.len());
    fingerprints.extend(
        batch
            .exports
            .iter()
            .map(|export| (export.name.clone(), export.receipt.fingerprint)),
    );
    fingerprints
}

#[test]
fn registry_module_reference_installs_projected_exports_with_the_installer_host_binding() {
    let base = registry_module(BASE_SOURCE);
    let flag = published_flag(&base);
    assert_eq!(
        flag.dependencies,
        vec![CanonicalModuleDependency {
            reference: ModuleRef::Registry(BASE_URI.into()),
            commitment: base.content_commitment().expect("the base record commits"),
        }]
    );
    assert_eq!(
        flag.exports
            .get("FlagTheory")
            .and_then(canonical_value_schema),
        Some("language/4")
    );

    let service = LanguageInstallService::new(
        Arc::new(registry([(BASE_URI, base.clone()), (FLAG_URI, flag)], None)),
        LanguageInstallPolicy::default(),
    );
    let batch = service
        .install_all(InstallCandidate::RegistryModule(FLAG_URI.into()))
        .expect("a Registry module with a projection export installs by URI");
    assert_eq!(batch.module_name.as_deref(), Some("RegistryFlag"));
    let names = batch
        .exports
        .iter()
        .map(|export| export.name.as_str())
        .collect::<Vec<_>>();
    assert_eq!(names, ["FlagTheory", "Base"]);
    let projected = service
        .table()
        .authorize(&batch.exports[0].receipt.handle, LanguageRight::Construct)
        .expect("the projected export is admitted");
    let core = projected
        .projected_core()
        .expect("the export installed by URI keeps its projections");
    assert_eq!(core.projections.len(), 1);
    assert_eq!(core.projections[0].name, "Identity");
    let legacy = service
        .table()
        .authorize(&batch.exports[1].receipt.handle, LanguageRight::Construct)
        .expect("the re-exported base language is admitted");
    assert!(legacy.projected_core().is_none());

    let inline = LanguageInstallService::new(
        Arc::new(registry([(BASE_URI, base)], None)),
        LanguageInstallPolicy::default(),
    )
    .install_all(rholang_ddl_candidate(FLAG_SOURCE))
    .expect("the same module installs inline");
    assert_eq!(export_fingerprints(&batch), export_fingerprints(&inline));
}

#[test]
fn registry_module_reference_refuses_projected_exports_without_a_host_binding() {
    let base = registry_module(BASE_SOURCE);
    let flag = published_flag(&base);
    let mut service = LanguageInstallService::new(
        Arc::new(registry([(BASE_URI, base), (FLAG_URI, flag)], None)),
        LanguageInstallPolicy::default(),
    );
    let grant = std::mem::replace(
        &mut service.builtin_host_profile,
        Err(RholangHostProfileError::UnsupportedGeneratedFragment("test authority consumed")),
    )
    .expect("compiled host profile was installed");
    service
        .table()
        .revoke_host_profile(grant.revocation)
        .expect("the compiled host profile revokes");
    match service.install_all(InstallCandidate::RegistryModule(FLAG_URI.into())) {
        Err(InstallServiceError::HostProfile(_)) => {},
        Err(error) => panic!("a projected export needs the installer host binding, got {error}"),
        Ok(batch) => panic!("a projected export installed without a host binding: {batch:?}"),
    }
    assert_eq!(service.installed_count().expect("control plane readable"), 0);
    assert_eq!(service.table().installed_count().expect("table readable"), 0);
}

#[test]
fn registry_module_reference_keeps_graph_refusals_for_projected_modules() {
    let base = registry_module(BASE_SOURCE);
    let flag = published_flag(&base);
    let mut stale =
        CanonicalModuleValue::from_rho_value(&flag.module).expect("the record carries module/1");
    match stale.dependencies.as_mut_slice() {
        [dependency] => dependency.commitment = [0; 32],
        other => panic!("the projected module depends on the base only, got {other:?}"),
    }
    let stale = RegistryModuleValue::new(String::new(), stale, RhoValue::Nil);
    for (modules, trust_error, refusal) in [
        (
            vec![(BASE_URI, base.clone()), (FLAG_URI, stale)],
            None,
            "content commitment mismatch",
        ),
        (vec![(FLAG_URI, flag.clone())], None, "was not found"),
        (
            vec![(BASE_URI, base), (FLAG_URI, flag)],
            Some("signature threshold not met"),
            "signature threshold not met",
        ),
    ] {
        let service = LanguageInstallService::new(
            Arc::new(registry(modules, trust_error)),
            LanguageInstallPolicy::default(),
        );
        match service.install_all(InstallCandidate::RegistryModule(FLAG_URI.into())) {
            Err(error) => {
                assert!(error.to_string().contains(refusal), "expected `{refusal}`, got {error}")
            },
            Ok(batch) => panic!("the projected module must refuse ({refusal}), got {batch:?}"),
        }
        assert_eq!(service.installed_count().expect("control plane readable"), 0);
        assert_eq!(service.table().installed_count().expect("table readable"), 0);
    }
}
