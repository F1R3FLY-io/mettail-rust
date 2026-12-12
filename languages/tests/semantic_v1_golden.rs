//! Golden V1 semantic artifacts of the generated languages (report 24,
//! section 5).
//!
//! The ABI 2 forms are appended variants: signature ABI 2, machine image ABI
//! 2, the `Rational` and `FixedPoint` atoms, the inert origin and the
//! `Withheld` field. A language that uses none of them must keep byte-identical
//! V1 artifacts. For each language this test pins the semantic key ABI, the
//! byte length and fingerprint of the grammar, and the byte length and BLAKE3
//! digest of the exact signature and machine-image bytes. The digests are the
//! grammar-core fingerprints, which hash the exact bytes because the test
//! first checks that both artifacts re-encode to their bytes. A language
//! without artifacts pins its refusal text.
//!
//! - Capture (batch B0, before the B1 edits):
//!   `METTAIL_BLESS=1 cargo test -p languages --test semantic_v1_golden`
//!   writes `tests/golden/semantic_v1.txt`.
//! - Pin (batch B2): the same command without `METTAIL_BLESS` compares.
//!
//! Rholang is not pinned here: B1 lowers its `Vec<u8>` carrier to the Bytes
//! carrier, so its grammar changes on purpose, and B2 pins it again with the
//! complete host profile.
#![cfg(feature = "all-languages")]

use std::fmt::Write as _;

use mettail_grammar_core::{
    GrammarCoreV1, RuntimeCapabilityBindings, SemanticMachineAdmissionLimits,
    SemanticMachineImageV1, SemanticSignatureV1,
};
use mettail_runtime::Language;

const GOLDEN_PATH: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/golden/semantic_v1.txt");

fn hex(bytes: &[u8]) -> String {
    let mut text = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        write!(text, "{byte:02x}").expect("write to a String");
    }
    text
}

/// One golden line: the identity of the V1 artifacts of `language`.
fn golden_line(language: &dyn Language) -> String {
    let name = language.name();
    let metadata = language.metadata();
    let Some(artifacts) = metadata.generated_semantic_artifacts_v1() else {
        return format!("{name} refusal={:?}", metadata.generated_semantic_artifact_refusal_v1());
    };
    let grammar: GrammarCoreV1 =
        postcard::from_bytes(artifacts.grammar_core_postcard).expect("grammar postcard");
    let signature: SemanticSignatureV1 =
        postcard::from_bytes(artifacts.semantic_signature_postcard).expect("signature postcard");
    assert_eq!(
        postcard::to_allocvec(&signature).expect("signature re-encoding"),
        artifacts.semantic_signature_postcard,
        "{name}: the signature bytes are canonical postcard"
    );
    let bindings = RuntimeCapabilityBindings::default();
    let limits = SemanticMachineAdmissionLimits::default();
    let machine = SemanticMachineImageV1::decode(
        artifacts.semantic_machine_image,
        &signature,
        &grammar,
        &bindings,
        limits,
    )
    .expect("machine image");
    assert_eq!(
        machine
            .encode(&signature, &grammar, &bindings, limits)
            .expect("machine re-encoding"),
        artifacts.semantic_machine_image,
        "{name}: the machine bytes are canonical"
    );
    format!(
        "{name} key_abi={:?} grammar_bytes={} grammar={} signature_abi={} signature_bytes={} \
         signature={} machine_abi={} machine_bytes={} machine={}",
        artifacts.semantic_key_abi,
        artifacts.grammar_core_postcard.len(),
        hex(&grammar.fingerprint().expect("grammar fingerprint")),
        signature.abi,
        artifacts.semantic_signature_postcard.len(),
        hex(&signature.fingerprint().expect("signature fingerprint")),
        machine.abi,
        artifacts.semantic_machine_image.len(),
        hex(&machine
            .fingerprint(&signature, &grammar, &bindings, limits)
            .expect("machine fingerprint")),
    )
}

#[test]
fn v1_semantic_artifacts_stay_byte_identical() {
    let languages: [&dyn Language; 12] = [
        &mettail_languages::ambient::AmbientLanguage,
        &mettail_languages::calculator::CalculatorLanguage,
        &mettail_languages::json::JsonLanguage,
        &mettail_languages::lambda::LambdaLanguage,
        &mettail_languages::monoid::MonoidLanguage,
        &mettail_languages::pi::PiLanguage,
        &mettail_languages::turing::TuringLanguage,
        &mettail_languages::basemath::BaseMathLanguage,
        &mettail_languages::extmath::ExtMathLanguage,
        &mettail_languages::importedmath::ImportedMathLanguage,
        &mettail_languages::mixedmath::MixedMathLanguage,
        &mettail_languages::composition::composed_lang::CalcLambdaLanguage,
    ];
    let mut actual = String::new();
    for language in languages {
        actual.push_str(&golden_line(language));
        actual.push('\n');
    }
    if std::env::var_os("METTAIL_BLESS").is_some() {
        let path = std::path::Path::new(GOLDEN_PATH);
        std::fs::create_dir_all(path.parent().expect("the golden file has a directory"))
            .expect("create the golden directory");
        std::fs::write(path, &actual).expect("write the golden file");
        return;
    }
    let expected = std::fs::read_to_string(GOLDEN_PATH).unwrap_or_else(|error| {
        panic!("read {GOLDEN_PATH} ({error}); capture it with METTAIL_BLESS=1 before the B1 edits")
    });
    assert_eq!(actual, expected, "V1 semantic artifacts changed");
}
