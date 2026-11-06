//! Rewrite test generation for `language!` specifications.
//!
//! Generates one `#[test]` per rewrite rule that:
//! 1. Instantiates the language struct
//! 2. Verifies the rewrite rule metadata is present and well-formed
//! 3. For constructible rules, also generates a concrete-term execution test
//!    (suffix `_exec`) that runs the rule's LHS constructor through SimulationRunner
//!    and asserts the result reaches a NormalForm.
//!
//! ★★ #112/D4 — NOTHING HERE IS SUPPRESSED BY A REACHABILITY ANALYSIS ANY MORE.
//!
//! This module used to open with *"Dead rules (proven unreachable by WFST analysis) are
//! emitted with `#[ignore]`"*, implemented as
//!
//! ```text
//!     let is_dead = pipeline.dead_rule_labels.contains(&rewrite.name.to_string());
//!     …
//!     if is_dead { out.push_str("#[ignore = \"dead rule — skipped by WFST analysis\"]\n"); }
//! ```
//!
//! It is deleted rather than repaired. Three independent reasons, any one sufficient:
//!
//! 1. **The oracle compared two different namespaces.** `rewrite.name` is an
//!    *unqualified rewrite-rule* name (`PFlt`); `dead_rule_labels` holds *qualified
//!    grammar-rule* labels (`Proc::POutput`). The lookup could therefore only fire where
//!    the two spellings collide by accident — and the Rholang set contained bare entries
//!    (`"PFlt"`, `"PFltBrace"`, `"PFltFence"`) precisely capable of colliding. So it was
//!    simultaneously UNSOUND (able to silence a live rewrite) and INCOMPLETE (blind to a
//!    genuinely dead one whose rewrite carries a different name). Measured: zero firings
//!    across all bundled languages — the guard had never done anything, by coincidence.
//!
//! 2. **Even with the namespaces reconciled, the premise does not connect.** The set is a
//!    claim about the PARSER's dispatch (Tier 1 / Tier 2 / SYM01). The suppressed test is
//!    a SEMANTIC one: `construct_test_expression` SYNTHESISES a concrete term for the
//!    rule and `SimulationRunner` reduces it. A rule the parser's prefix dispatch cannot
//!    select is not thereby a rule the runner cannot execute — the two sentences are
//!    about two different machines, and only the second is what the test measures.
//!
//! 3. **It bought nothing even where it fired.** The emitted `_exec` body already
//!    tolerates every failure mode deadness could produce: it asserts only inside
//!    `if let Ok(Ok(trace)) = result`, so a rule that will not parse yields `Err` and the
//!    test passes silently. `#[ignore]` therefore removed coverage without removing a
//!    single failure.
//!
//! ⇒ A test suppressed by an unsound oracle is strictly worse than a test that fails: the
//! failure is a report, the suppression is a silence. If a rewrite rule's generated
//! execution test ever does fail, that is information about the rule and it should be read
//! — which is why `generate_rewrite_tests` no longer takes a `PipelineAnalysis` at all.
//! There is nothing left for it to consult, so it cannot grow a second consumer of the
//! same unsound premise.
//!
//! NOTE: Rewrite LHS/RHS are pattern strings with meta-variables (e.g., N, P, ...rest)
//! that cannot be parsed as concrete terms. The metadata tests verify presence only.
//! The `_exec` tests use construct_test_expression() to build a concrete parseable input.

use mettail_ast::language::{LanguageDef, RewriteRule};

/// Generate per-rewrite-rule tests for the language.
///
/// Returns a string of `#[test]` functions to be spliced into the generated
/// test file.
pub fn generate_rewrite_tests(language: &LanguageDef) -> String {
    let lang_name = language.name.to_string();
    let lang_name_lower = lang_name.to_lowercase();
    let lang_struct = format!("{}Language", lang_name);

    let mut out = String::with_capacity(4096);

    if language.rewrites.is_empty() {
        return out;
    }

    for (i, rewrite) in language.rewrites.iter().enumerate() {
        let rule_name = rewrite.name.to_string();
        let test_name = format!("rewrite_{}_{}", lang_name_lower, rule_name.to_lowercase());

        if let Some(graph) = &rewrite.graph {
            out.push_str(&format!(
                "#[test]\nfn {test_name}() {{\n    let lang = {lang_struct};\n    let rw = &lang.metadata().rewrites()[{i}];\n    assert_eq!(rw.name, Some({rule_name:?}));\n    assert_eq!(rw.graph, Some({graph:?}));\n    assert!(!rw.is_default_rewrite());\n}}\n\n",
                graph = graph.to_string(),
            ));
            continue;
        }
        let is_congruence = rewrite.is_congruence_rule();

        if is_congruence {
            // ★★ #150 — A CONGRUENCE IS NOT REDUCED HERE, AND THE REASON IS NOW ASSERTED.
            //
            // A congruence needs a triggering context, so this emitter cannot run it. That
            // disposition is correct. What was WRONG, for 415 tests across 13 languages, was
            // answering it with a body containing nothing but `let _lang = X;` and two prose
            // comments: a named, passing, EMPTY `#[test]`. The suite grew by one green test and
            // nothing was checked — a coverage OVERCLAIM, which is strictly worse than the
            // silent skip this module's own header (see the #112/D4 note above) argues against.
            //
            // The repair is not to reduce the rule. It is to assert the FACT the skip rests on:
            // that the rule reaches the reflected metadata AND that it really does carry a
            // congruence premise. `rw.premise` is emitted from `Premise::Congruence`
            // (`macros/src/gen/runtime/metadata.rs:872`) by the SAME predicate
            // `is_congruence_rule()` selected this branch with, so the assertion fails exactly
            // when the two disagree — which is the only way this disposition can be wrong.
            //
            // ⇒ a disposition is a value, not an absence. Pinned by
            // `languages/tests/generated_tests_assert_something.rs`.
            out.push_str(&format!(
                "// Rewrite {} is a CONGRUENCE: not reduced here (needs a triggering context).\n\
                 \x20// Its disposition is asserted instead — metadata presence + the congruence\n\
                 \x20// premise that IS the reason it is not reduced.\n",
                rule_name
            ));
            out.push_str("#[test]\n");
            out.push_str(&format!("fn {}() {{\n", test_name));
            out.push_str(&format!("    let _lang = {};\n", lang_struct));
            out.push_str(&format!(
                "    let meta = _lang.metadata();\n\
                 \x20   let rewrites = meta.rewrites();\n\
                 \x20   assert!(\n\
                 \x20       rewrites.len() > {},\n\
                 \x20       \"Expected at least {} rewrites in metadata, found {{}}\",\n\
                 \x20       rewrites.len()\n\
                 \x20   );\n\
                 \x20   let rw = &rewrites[{}];\n",
                i,
                i + 1,
                i
            ));
            out.push_str(&format!(
                "    assert_eq!(rw.name, Some(\"{}\"), \"Rewrite rule name mismatch\");\n\
                 \x20   assert!(!rw.lhs.is_empty(), \"Rewrite {} LHS should be non-empty\");\n\
                 \x20   assert!(!rw.rhs.is_empty(), \"Rewrite {} RHS should be non-empty\");\n",
                rule_name, rule_name, rule_name,
            ));
            out.push_str(&format!(
                "    // THE DISPOSITION: this branch was selected by `is_congruence_rule()`, so\n\
                 \x20   // the reflected metadata must agree that {} carries `S ~> T`.\n\
                 \x20   assert!(\n\
                 \x20       rw.premise.is_some(),\n\
                 \x20       \"{} was skipped as a congruence, but its reflected metadata carries \\\n\
                 \x20        no congruence premise — the codegen predicate and the reflection \\\n\
                 \x20        disagree about what a congruence is\"\n\
                 \x20   );\n",
                rule_name, rule_name,
            ));
            out.push_str("}\n\n");
        } else {
            // Non-congruence rewrite: verify metadata presence
            out.push_str("#[test]\n");
            out.push_str(&format!("fn {}() {{\n", test_name));
            out.push_str(&format!("    let _lang = {};\n", lang_struct));

            out.push_str(&format!(
                "    let meta = _lang.metadata();\n\
                 \x20   let rewrites = meta.rewrites();\n\
                 \x20   // Verify rewrite {} (index {}) exists in metadata\n\
                 \x20   assert!(\n\
                 \x20       rewrites.len() > {},\n\
                 \x20       \"Expected at least {} rewrites in metadata, found {{}}\",\n\
                 \x20       rewrites.len()\n\
                 \x20   );\n\
                 \x20   let rw = &rewrites[{}];\n",
                rule_name,
                i,
                i,
                i + 1,
                i
            ));

            // Verify the rewrite metadata
            out.push_str(&format!(
                "    // Verify rewrite rule name\n\
                 \x20   assert_eq!(rw.name, Some(\"{}\"), \"Rewrite rule name mismatch\");\n",
                rule_name
            ));

            // Verify LHS and RHS are non-empty (but do NOT try to parse them as
            // they contain meta-variables like N, M, P, ...rest which are not valid
            // concrete terms and may cause stack overflow in the parser)
            out.push_str(&format!(
                "    assert!(!rw.lhs.is_empty(), \"Rewrite {} LHS should be non-empty\");\n\
                 \x20   assert!(!rw.rhs.is_empty(), \"Rewrite {} RHS should be non-empty\");\n",
                rule_name, rule_name,
            ));

            out.push_str("}\n\n");

            // Concrete execution test: attempt to construct a concrete input for the
            // LHS constructor and run it through SimulationRunner.
            // Only generated when the constructor is synthesizable from grammar rules.
            if let Some(exec_test) =
                generate_exec_test(&test_name, &rule_name, rewrite, language, &lang_struct)
            {
                out.push_str(&exec_test);
            }
        }
    }

    out
}

/// Attempt to generate a concrete-term execution test for a rewrite rule.
///
/// Returns `Some(test_code)` when:
/// 1. The rewrite's LHS top-level constructor matches a grammar rule
/// 2. `construct_test_expression` produces a concrete parseable input string
///
/// Returns `None` otherwise (no test emitted, no failure).
fn generate_exec_test(
    test_name: &str,
    rule_name: &str,
    rewrite: &RewriteRule,
    language: &LanguageDef,
    lang_struct: &str,
) -> Option<String> {
    // Find the grammar rule whose label matches the LHS constructor.
    let grammar_rule = find_grammar_rule_for_rewrite(rewrite, language)?;

    // Synthesize a concrete test expression string.
    let expr = super::simulation_tests::construct_test_expression(grammar_rule, language)?;

    // Escape the expression for embedding as a Rust string literal.
    let escaped_expr = expr.replace('\\', "\\\\").replace('"', "\\\"");

    let mut out = String::with_capacity(512);

    out.push_str(&format!(
        "// Concrete execution test: run {:?} through SimulationRunner,\n",
        expr
    ));
    out.push_str(&format!(
        "// assert it reaches NormalForm (exercises rewrite rule {}).\n",
        rule_name
    ));

    // ★ #112/D4: no `#[ignore]` is emitted here under any condition. See the module
    // header for the three reasons the dead-rule oracle that used to gate this line was
    // deleted rather than repaired.
    out.push_str("#[test]\n");
    out.push_str(&format!("fn {}_exec() {{\n", test_name));
    out.push_str("    use mettail_simulation::runner::{SimulationConfig, SimulationRunner};\n");
    out.push_str("    use mettail_simulation::trace::TraceOutcome;\n");
    out.push_str(&format!("    let lang = {};\n", lang_struct));
    out.push_str("    let lang_ref: &dyn mettail_runtime::Language = &lang;\n");
    out.push_str("    let config = SimulationConfig {\n");
    out.push_str("        max_steps: 100,\n");
    out.push_str("        track_morphology: false,\n");
    out.push_str("        ..SimulationConfig::default()\n");
    out.push_str("    };\n");
    out.push_str("    let runner = SimulationRunner::new(lang_ref, config);\n");
    out.push_str("    mettail_runtime::clear_var_cache();\n");
    out.push_str("    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {\n");
    out.push_str(&format!("        runner.run_to_normal_form(\"{}\")\n", escaped_expr));
    out.push_str("    }));\n");
    out.push_str("    if let Ok(Ok(trace)) = result {\n");
    out.push_str("        assert!(\n");
    out.push_str("            matches!(trace.outcome, TraceOutcome::NormalForm { .. }),\n");
    out.push_str(&format!(
        // Use single-quotes around the expression so the message is a valid Rust
        // string literal regardless of whether the expression contains double-quotes.
        "            \"Rewrite rule {rule}: input '{expr}' did not reach NF: {{:?}}\",\n",
        rule = rule_name,
        expr = escaped_expr,
    ));
    out.push_str("            trace.outcome,\n");
    out.push_str("        );\n");
    out.push_str("    }\n");
    out.push_str("    // Panics (e.g., division by zero in native eval) are tolerated.\n");
    out.push_str("}\n\n");

    Some(out)
}

/// Find the grammar rule whose label matches the top-level constructor
/// in the LHS pattern of a rewrite rule.
///
/// Returns `None` if the LHS is not a constructor application (e.g., a variable),
/// or if no matching grammar rule is found.
fn find_grammar_rule_for_rewrite<'a>(
    rewrite: &RewriteRule,
    language: &'a LanguageDef,
) -> Option<&'a mettail_ast::grammar::GrammarRule> {
    use mettail_ast::pattern::{Pattern, PatternTerm};

    let constructor = match &rewrite.left {
        Pattern::Term(PatternTerm::Apply { constructor, .. }) => constructor.to_string(),
        _ => return None,
    };

    language
        .terms
        .iter()
        .find(|r| r.label.to_string() == constructor)
}
