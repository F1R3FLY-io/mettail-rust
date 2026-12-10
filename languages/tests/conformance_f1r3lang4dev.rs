//! Syntax conformance against the developer document (tranche P2-1): the control-flow
//! listings (`*.rho`) of `tests/conformance/f1r3lang4dev/`, run unaltered through the
//! generated Rholang parser (`Proc::parse`). The Module/Theory listings are covered by
//! `mettail-elab/tests/conformance_f1r3lang4dev.rs`, which also checks the corpus against
//! its manifest.
//!
//! A listing that fails to parse is NOT a test failure: the outcome per listing is the
//! output of the tranche. The test fails only when an outcome differs from the checked-in
//! baseline `results-rho.tsv`. Regenerate it with `F1R3LANG4DEV_BLESS=1`.
//!
//! This test lives in `languages` and not in `rholang-syntax` because, at the base of this
//! branch (dd3bc6c), `parser-macros` does not compile: its shared source uses `blake3`,
//! which its manifest does not declare. Run with
//! `cargo test -p languages --no-default-features --features rholang --test conformance_f1r3lang4dev`.

#![cfg(feature = "rholang")]

use mettail_languages::rholang::Proc;
use std::fmt::Write as _;
use std::path::PathBuf;

fn corpus_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../tests/conformance/f1r3lang4dev")
}

/// The `kind` recorded in manifest.json for `file`, read without a JSON dependency.
fn kind_of(manifest: &str, file: &str) -> String {
    let at = manifest.find(&format!("\"file\": \"{file}\"")).expect("file is in the manifest");
    let rest = &manifest[at..];
    let key = "\"kind\": \"";
    let start = rest.find(key).expect("kind follows file") + key.len();
    rest[start..].split('"').next().expect("kind value").to_string()
}

#[test]
fn rho_listings_against_the_existing_parser() {
    let manifest = std::fs::read_to_string(corpus_dir().join("manifest.json")).expect("manifest");
    let mut files: Vec<String> = std::fs::read_dir(corpus_dir())
        .expect("corpus directory")
        .map(|entry| entry.expect("entry").file_name().to_string_lossy().into_owned())
        .filter(|name| name.ends_with(".rho"))
        .collect();
    files.sort();

    let mut table = String::from("id\tkind\tparse\n");
    for file in &files {
        let source = std::fs::read_to_string(corpus_dir().join(file)).expect("listing");
        mettail_runtime::clear_var_cache();
        let outcome = match Proc::parse(&source) {
            Ok(_) => "pass".to_string(),
            Err(error) => format!("fail: {error:?}"),
        };
        writeln!(
            table,
            "{}\t{}\t{}",
            file.trim_end_matches(".rho"),
            kind_of(&manifest, file),
            outcome.replace(['\t', '\n', '\r'], " ")
        )
        .expect("write to string");
    }
    println!("{table}");

    let baseline = corpus_dir().join("results-rho.tsv");
    if std::env::var_os("F1R3LANG4DEV_BLESS").is_some() {
        std::fs::write(&baseline, &table).expect("write baseline");
        return;
    }
    // No baseline is checked in yet: this test could not be built in the session that wrote
    // it (see tests/conformance/f1r3lang4dev/README.md). Until one is blessed, report only.
    match std::fs::read_to_string(&baseline) {
        Ok(expected) => assert_eq!(table, expected, "outcomes changed against results-rho.tsv"),
        Err(_) => eprintln!("no results-rho.tsv baseline; run once with F1R3LANG4DEV_BLESS=1"),
    }
}
