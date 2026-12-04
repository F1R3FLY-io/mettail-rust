#[path = "build/native_comparison_profile.rs"]
mod native_comparison_profile;

fn main() {
    println!("cargo:rerun-if-changed=build/native_comparison_profile.rs");
    println!("cargo:rustc-check-cfg=cfg(mettail_checked_native_comparison_profile)");
    if native_comparison_profile::supported() {
        println!("cargo:rustc-cfg=mettail_checked_native_comparison_profile");
    }
}
