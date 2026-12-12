//! Re-run the MeTTaIL column of the P0-4 grammar parity audit.
//!
//! Reads `docs/f1r3lang-ca/audits/P0-4-cases.tsv` (id, construct, input, ...) and
//! parses each input with the generated Rholang parser. Prints one TSV row per
//! case: id, `accepts` or `rejects`, and either the outermost constructor of the
//! parsed term or the first line of the parse error.
//!
//! This is a reporting tool, not a gate: it asserts nothing about the verdicts.
//!
//!     cargo run -p mettail-rholang-syntax --example parity_audit -- <cases.tsv>

use mettail_rholang_syntax::rholang::Proc;

fn main() {
    let path = std::env::args()
        .nth(1)
        .unwrap_or_else(|| "docs/f1r3lang-ca/audits/P0-4-cases.tsv".to_string());
    let cases = std::fs::read_to_string(&path).expect("cases file should be readable");
    println!("id\tmettail\tdetail");
    for line in cases.lines().skip(1) {
        let mut fields = line.split('\t');
        let (Some(id), Some(_construct), Some(input)) =
            (fields.next(), fields.next(), fields.next())
        else {
            continue;
        };
        let input = input.replace("\\n", "\n");
        // The parser runs on a large-stack thread so a deep or pathological input
        // reports a failure for its own row instead of ending the run.
        let owned = input.clone();
        let outcome = std::thread::Builder::new()
            .stack_size(256 * 1024 * 1024)
            .spawn(move || match Proc::parse(&owned) {
                Ok(term) => {
                    let shown = format!("{term:?}");
                    let head: String = shown
                        .chars()
                        .take_while(|c| c.is_alphanumeric() || *c == '_')
                        .collect();
                    ("accepts", head)
                },
                Err(error) => {
                    let shown = format!("{error:?}").replace(['\n', '\t'], " ");
                    ("rejects", shown.chars().take(160).collect())
                },
            })
            .expect("parser thread should start")
            .join();
        match outcome {
            Ok((verdict, detail)) => println!("{id}\t{verdict}\t{detail}"),
            Err(_) => println!("{id}\tpanics\tparser thread panicked"),
        }
    }
}
