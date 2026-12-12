use std::{env, process::Command};

/// Development-only switch; see the TEMPORARY note in `main`.
const UNAUDITED_OPT_IN: &str = "METTAIL_CHECKED_PROFILE_UNAUDITED";

fn main() {
    println!("cargo:rustc-check-cfg=cfg(mettail_checked_fx_profile)");
    println!("cargo:rustc-check-cfg=cfg(mettail_checked_native_comparison_profile)");
    println!("cargo:rustc-check-cfg=cfg(mettail_checked_profile_unaudited)");
    for name in [
        UNAUDITED_OPT_IN,
        "RUSTC",
        "RUSTC_WRAPPER",
        "RUSTC_WORKSPACE_WRAPPER",
        "CARGO_ENCODED_RUSTFLAGS",
        "CARGO_UNSTABLE_BUILD_STD",
    ] {
        println!("cargo:rerun-if-env-changed={name}");
    }
    // This profile is for the audited, trusted standard toolchain, not an
    // attestation of arbitrary compiler wrappers or rebuilt/replaced core.
    if ["RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER", "CARGO_UNSTABLE_BUILD_STD"]
        .iter()
        .any(|name| env::var_os(name).is_some_and(|value| !value.is_empty()))
    {
        return;
    }
    let flags = env::var("CARGO_ENCODED_RUSTFLAGS").unwrap_or_default();
    if flags.contains("sysroot") || flags.contains("build-std") || flags.contains("--extern") {
        return;
    }
    if env::var("CARGO_CFG_TARGET_ARCH").as_deref() != Ok("x86_64")
        || env::var("CARGO_CFG_TARGET_POINTER_WIDTH").as_deref() != Ok("64")
    {
        return;
    }
    let Some(rustc) = env::var_os("RUSTC") else {
        return;
    };
    println!("cargo:rerun-if-changed={}", rustc.to_string_lossy());
    let Ok(version) = Command::new(rustc).arg("-vV").output() else {
        return;
    };
    if !version.status.success() {
        return;
    }
    let version = String::from_utf8_lossy(&version.stdout);
    let audited = version
        .lines()
        .any(|line| line == "commit-hash: 2e2b193f8ada105f27608b7be81c293e0d7292cb");
    // TEMPORARY (f1r3lang-ca, decision log docs/f1r3lang-ca/decisions/P0-2.md):
    // a development opt-in that turns the checked profile on for a compiler
    // whose standard library has NOT been audited. It is not an audit and it
    // records no compiler as audited. It must be removed before anything
    // leaves the f1r3lang-ca branches. The wrapper, sysroot and target
    // refusals above still apply; only the compiler-revision condition is
    // relaxed, and only when the variable is exactly "1".
    let opted_in = env::var(UNAUDITED_OPT_IN).as_deref() == Ok("1");
    if audited || opted_in {
        println!("cargo:rustc-cfg=mettail_checked_fx_profile");
        println!("cargo:rustc-cfg=mettail_checked_native_comparison_profile");
    }
    if opted_in && !audited {
        let compiler = version
            .lines()
            .find_map(|line| line.strip_prefix("commit-hash: "))
            .unwrap_or("unknown");
        println!("cargo:rustc-cfg=mettail_checked_profile_unaudited");
        println!(
            "cargo:warning=UNAUDITED CHECKED PROFILE: {UNAUDITED_OPT_IN}=1 enables checked \
             hashing and comparison on compiler {compiler}, whose standard library has not been \
             audited. Work allowances are unverified for this compiler. Development builds only."
        );
    }
}
