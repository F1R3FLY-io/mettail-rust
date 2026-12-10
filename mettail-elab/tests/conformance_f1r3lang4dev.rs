//! Syntax conformance against the developer document (tranche P2-1).
//!
//! The corpus under `tests/conformance/f1r3lang4dev/` holds every code listing of parts 1
//! and 2 of `publications/MeTTaIL4WorkingDev/f1r3lang4dev`, byte for byte. This test runs
//! the Module/Theory listings (`*.module`) through the existing frontend, unaltered, and
//! records what happens. A listing that fails to parse or elaborate is NOT a test failure:
//! the outcome per listing is the output of the tranche. The test fails only when
//!
//!   * the corpus no longer matches its manifest (a listing was edited), or
//!   * an outcome differs from the checked-in baseline `results-module.tsv`.
//!
//! Regenerate the baseline with `F1R3LANG4DEV_BLESS=1 cargo test -p mettail-elab --test
//! conformance_f1r3lang4dev`.
//!
//! Three entry points are tried on each listing, in this order:
//!
//!   parse_module  `mettail_elab::parse::parse_module`, the module-file parser
//!   parse_theory  `mettail_elab::parse::parse_theory`, one standalone `Theory`
//!   elaborate     `mettail_elab::elaborate`, with a resolver that holds the listing
//!                 under its own file name and nothing else

use mettail_elab::parse::{parse_module, parse_theory};
use mettail_elab::resolve::{MemResolver, ModuleRef};
use std::fmt::Write as _;
use std::path::PathBuf;

fn corpus_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../tests/conformance/f1r3lang4dev")
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// One line, tabs and newlines flattened, so a diagnostic fits a TSV cell.
fn cell(text: &str) -> String {
    text.replace(['\t', '\n', '\r'], " ")
}

struct Listing {
    id: String,
    file: String,
    kind: String,
    blake3: String,
}

fn manifest() -> Vec<Listing> {
    let raw = std::fs::read_to_string(corpus_dir().join("manifest.json")).expect("manifest.json");
    let value: serde_json::Value = serde_json::from_str(&raw).expect("manifest is JSON");
    value["listings"]
        .as_array()
        .expect("listings array")
        .iter()
        .map(|entry| Listing {
            id: entry["id"].as_str().expect("id").to_string(),
            file: entry["file"].as_str().expect("file").to_string(),
            kind: entry["kind"].as_str().expect("kind").to_string(),
            blake3: entry["blake3"].as_str().expect("blake3").to_string(),
        })
        .collect()
}

#[test]
fn corpus_matches_its_manifest() {
    let listings = manifest();
    assert_eq!(listings.len(), 14, "parts 1 and 2 contain fourteen listings");
    for listing in &listings {
        let bytes = std::fs::read(corpus_dir().join(&listing.file))
            .unwrap_or_else(|error| panic!("{}: {error}", listing.file));
        assert_eq!(
            hex(blake3::hash(&bytes).as_bytes()),
            listing.blake3,
            "{} differs from the manifest: a listing must not be altered",
            listing.file
        );
    }
}

#[test]
fn module_listings_against_the_existing_frontend() {
    let mut table = String::from("id\tkind\tparse_module\tparse_theory\telaborate\n");
    for listing in manifest().iter().filter(|l| l.file.ends_with(".module")) {
        let source = std::fs::read_to_string(corpus_dir().join(&listing.file)).expect("listing");

        let as_module = match parse_module(&source) {
            Ok(module) => format!("pass: Module {} with {} item(s)", module.name, module.items.len()),
            Err(diag) => format!("fail: {diag}"),
        };
        let as_theory = match parse_theory(&source) {
            Ok(_) => "pass".to_string(),
            Err(diag) => format!("fail: {diag}"),
        };
        let resolver = MemResolver::new().with(&listing.file, &source);
        let reference = ModuleRef::parse(&listing.file).expect("listing file name is a reference");
        let elaborated = match mettail_elab::elaborate(&reference, &resolver) {
            Ok(p) => format!(
                "pass: {} type(s), {} term(s), {} equation(s), {} rewrite(s)",
                p.types.len(),
                p.terms.len(),
                p.equations.len(),
                p.rewrites.len()
            ),
            Err(diag) => format!("fail: {diag}"),
        };
        writeln!(
            table,
            "{}\t{}\t{}\t{}\t{}",
            listing.id,
            listing.kind,
            cell(&as_module),
            cell(&as_theory),
            cell(&elaborated)
        )
        .expect("write to string");
    }
    println!("{table}");

    let baseline = corpus_dir().join("results-module.tsv");
    if std::env::var_os("F1R3LANG4DEV_BLESS").is_some() {
        std::fs::write(&baseline, &table).expect("write baseline");
        return;
    }
    let expected = std::fs::read_to_string(&baseline)
        .expect("results-module.tsv is checked in; regenerate with F1R3LANG4DEV_BLESS=1");
    assert_eq!(table, expected, "outcomes changed against results-module.tsv");
}
