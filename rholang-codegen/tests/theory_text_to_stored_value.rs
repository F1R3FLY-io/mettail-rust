//! Theory text to the stored value, end to end, outside the node.
//!
//! Text is elaborated (`mettail-elab`), compiled to a parser image and installed
//! (`prattail`, `mettail-grammar-core`), a term template is parsed through the
//! installed-language table, the parse is converted to a `GroundTerm` (with a budget), and the
//! `GroundTerm` is reflected to the `Par` a node stores or matches on.
//!
//! Depends on `mettail-elab`, `mettail-grammar-core`, `prattail`, this crate and the
//! node's `models`. Not on `languages`, `macros` or the node's `rholang`.
//!
//!     cargo test -p rholang-codegen --test theory_text_to_stored_value -- --nocapture

use std::collections::BTreeMap;
use std::sync::Arc;

use mettail_grammar_core::{
    CategoryId, DefaultRuntimeHost, GrammarCoreV1, InstalledLanguageGrant,
    InstalledLanguageTable, LanguageRight, LanguageRights, RuntimePolicy, RuntimeTemplateHole,
    RuntimeTemplatePiece,
};
use mettail_prattail::runtime_backend::{
    compile_parser_image, RUNTIME_COMPILER_ABI, RUNTIME_UNICODE_ABI,
};
use mettail_prattail::wpda_owned::backend::SharedWpdaRuntimeFactory;
use mettail_rholang_codegen::{
    dynamic_syntax_to_ground_term, dynamic_syntax_to_ground_term_with_budget,
    reflect_flt_pattern, reflect_ground_term_par, DynamicReflectionError, FltHole, GroundTerm,
    ReflectedCodecBudget,
};
use models::rhoapi::expr::ExprInstance;
use models::rhoapi::g_unforgeable::UnfInstance;
use models::rhoapi::var::{VarInstance, WildcardMsg};
use models::rhoapi::Par;

/// Repeated from `rholang-runtime` (`LANGUAGE_CAPABILITY_ABI_V1`), which depends on the
/// node's `rholang` crate and is not a dependency of this test.
const CAPABILITY_ABI: &str = "mettail-language-capability/1";
/// The hole's name in the `GroundTerm`. The template names holes by number; the caller
/// supplies the number-to-name map.
const HOLE: &str = "h";

const MONOID: &str = r#"
Theory Monoid() {
  Types { Elem; }
  Exports { Elem; }
  Terms {
    One  . |- "1" : Elem;
    Mult . x:Elem, y:Elem |- "(" x "*" y ")" : Elem;
  }
  Equations {
    (Mult (Mult x y) z) == (Mult x (Mult y z));
    (Mult x (One)) == x;
    (Mult (One) x) == x;
  }
}
"#;

struct Installed {
    table: InstalledLanguageTable,
    grant: InstalledLanguageGrant,
    core: GrammarCoreV1,
    elem: CategoryId,
    /// The string every reflected tag of this language carries.
    fingerprint: String,
}

/// The reflected-tag form of a language fingerprint. Repeated from the private
/// `grammar_fingerprint_label` of `rholang-runtime`.
fn fingerprint_label(fingerprint: [u8; 32]) -> String {
    let mut label = String::from("mettail-grammar-core-v1:");
    for byte in fingerprint {
        label.push_str(&format!("{byte:02x}"));
    }
    label
}

fn install(theory: &str, capability_abi: &str, policy_fingerprint: [u8; 32]) -> Installed {
    let language = mettail_elab::elaborate_theory_language(theory).expect("the theory elaborates");
    let core = language.grammar_core;
    let elem = core
        .categories
        .iter()
        .find(|category| category.name == "Elem")
        .expect("Elem is a category")
        .id;
    let image = compile_parser_image(&core).expect("parser image compiles");
    let table = InstalledLanguageTable::with_runtime_factory(Arc::new(SharedWpdaRuntimeFactory));
    let grant = table
        .install_runtime(
            core.clone(),
            image,
            LanguageRights::from_rights([LanguageRight::Parse, LanguageRight::Construct]),
            RUNTIME_COMPILER_ABI,
            RUNTIME_UNICODE_ABI,
            capability_abi,
            policy_fingerprint,
        )
        .expect("the language installs");
    let fingerprint = fingerprint_label(grant.handle.fingerprint());
    Installed { table, grant, core, elem, fingerprint }
}

fn install_monoid() -> Installed {
    install(MONOID, CAPABILITY_ABI, [0; 32])
}

/// Template text to a `GroundTerm`: `parse_template`, then `dynamic_syntax_to_ground_term`.
fn ground_term(installed: &Installed, pieces: &[RuntimeTemplatePiece], declared: bool) -> GroundTerm {
    let holes: Vec<RuntimeTemplateHole> = declared
        .then(|| RuntimeTemplateHole { id: 0, category: Some(installed.elem) })
        .into_iter()
        .collect();
    let parses = installed
        .table
        .parse_template(
            &installed.grant.handle,
            pieces,
            &holes,
            Some(installed.elem),
            &DefaultRuntimeHost,
            RuntimePolicy::default(),
            LanguageRight::Construct,
        )
        .expect("the template parses");
    assert_eq!(parses.len(), 1, "the grammar is unambiguous");
    let hole_names: BTreeMap<u32, String> =
        if declared { BTreeMap::from([(0, HOLE.to_string())]) } else { BTreeMap::new() };
    // The backend returns a parse as a lazy `DynamicValue::Source`. The unbudgeted
    // `dynamic_syntax_to_ground_term` refuses that form (`SourceValuePublication`); reading
    // a source needs a work and byte allowance, so the budgeted entry is the one to call.
    assert_eq!(
        dynamic_syntax_to_ground_term(&parses[0].syntax, &installed.core, &hole_names),
        Err(DynamicReflectionError::SourceValuePublication),
        "the unbudgeted conversion does not read a source-form parse"
    );
    let mut work = 0;
    let mut cancelled = || false;
    let mut budget = ReflectedCodecBudget::new(&mut work, 1_000_000, 1_000_000, &mut cancelled);
    dynamic_syntax_to_ground_term_with_budget(
        &parses[0].syntax,
        &installed.core,
        &hole_names,
        &mut budget,
    )
    .expect("the parse converts to a ground term")
}

fn text(source: &str) -> RuntimeTemplatePiece {
    RuntimeTemplatePiece::Text(source.to_string())
}

// ── Reading a reflected Par ──────────────────────────────────────────────────────────

/// The elements of a `Par` that is exactly one list expression.
fn list_elements(par: &Par) -> &[Par] {
    assert_eq!(par.exprs.len(), 1, "a reflected node is one expression: {par:?}");
    assert!(par.unforgeables.is_empty() && par.sends.is_empty() && par.receives.is_empty());
    match par.exprs[0].expr_instance.as_ref() {
        Some(ExprInstance::EListBody(list)) => {
            assert!(list.remainder.is_none(), "a reflected node has no list remainder");
            &list.ps
        },
        other => panic!("a reflected node is an EList, found {other:?}"),
    }
}

/// The id bytes of a `Par` that is exactly one `GPrivate`.
fn private_id(par: &Par) -> &[u8] {
    assert!(par.exprs.is_empty(), "a tag is not an expression: {par:?}");
    assert_eq!(par.unforgeables.len(), 1, "a tag is one unforgeable name: {par:?}");
    match par.unforgeables[0].unf_instance.as_ref() {
        Some(UnfInstance::GPrivateBody(private)) => &private.id,
        other => panic!("a tag is a GPrivate, found {other:?}"),
    }
}

/// The id a tag for `label` must carry: the protobuf encoding of the string
/// `mettail.term.<fingerprint>.<label>` (field 1, length-delimited).
fn expected_tag_id(fingerprint: &str, label: &str) -> Vec<u8> {
    let name = format!("mettail.term.{fingerprint}.{label}");
    assert!(name.len() < 128, "single-byte length prefix");
    let mut id = vec![0x0a, name.len() as u8];
    id.extend_from_slice(name.as_bytes());
    id
}

fn assert_tag(par: &Par, fingerprint: &str, label: &str) {
    assert_eq!(private_id(par), expected_tag_id(fingerprint, label), "tag for {label}");
}

fn var_instance(par: &Par) -> &VarInstance {
    assert_eq!(par.exprs.len(), 1, "a variable is one expression: {par:?}");
    match par.exprs[0].expr_instance.as_ref() {
        Some(ExprInstance::EVarBody(var)) => var
            .v
            .as_ref()
            .and_then(|v| v.var_instance.as_ref())
            .expect("a variable has an instance"),
        other => panic!("expected a variable, found {other:?}"),
    }
}

fn assert_free_var(par: &Par, level: i32) {
    assert_eq!(var_instance(par), &VarInstance::FreeVar(level));
}

fn assert_wildcard(par: &Par) {
    assert_eq!(var_instance(par), &VarInstance::Wildcard(WildcardMsg {}));
}

/// `One` reflected as a stored value: `[tag One, ^gnd]`.
fn assert_ground_one(par: &Par, fingerprint: &str) {
    let elements = list_elements(par);
    assert_eq!(elements.len(), 2, "One has no children: tag and marker only");
    assert_tag(&elements[0], fingerprint, "One");
    assert_tag(&elements[1], fingerprint, "^gnd");
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

// ── The tests ─────────────────────────────────────────────────────────────────────────

#[test]
fn a_ground_term_reflects_to_tagged_lists_with_ground_markers() {
    let installed = install_monoid();
    let term = ground_term(&installed, &[text("(1 * (1 * 1))")], false);
    assert_eq!(term.constructor, "Mult");
    assert_eq!(term.children.len(), 2);

    let par = reflect_ground_term_par(&term, &installed.fingerprint);
    let fp = installed.fingerprint.as_str();

    // Mult(One, Mult(One, One)) is [tag Mult, ^gnd, <One>, <Mult(One, One)>].
    let outer = list_elements(&par);
    assert_eq!(outer.len(), 4, "tag, marker, two children");
    assert_tag(&outer[0], fp, "Mult");
    assert_tag(&outer[1], fp, "^gnd");
    assert_ground_one(&outer[2], fp);
    let inner = list_elements(&outer[3]);
    assert_eq!(inner.len(), 4);
    assert_tag(&inner[0], fp, "Mult");
    assert_tag(&inner[1], fp, "^gnd");
    assert_ground_one(&inner[2], fp);
    assert_ground_one(&inner[3], fp);

    // A stored value mentions no variable.
    assert!(!par.connective_used);
    assert!(par.locally_free.iter().all(|byte| *byte == 0));

    println!("language fingerprint label: {fp}");
    println!("tag string for Mult:        mettail.term.{fp}.Mult");
    println!("tag GPrivate id for Mult:   {}", hex(private_id(&outer[0])));
    println!("tag GPrivate id for One:    {}", hex(private_id(&list_elements(&outer[2])[0])));
    println!("marker GPrivate id (^gnd):  {}", hex(private_id(&outer[1])));
}

#[test]
fn a_template_with_one_hole_reflects_to_a_pattern_with_a_free_variable() {
    let installed = install_monoid();
    let pieces = [text("("), RuntimeTemplatePiece::Hole(0), text(" * 1)")];
    let term = ground_term(&installed, &pieces, true);
    let fp = installed.fingerprint.as_str();

    let reflection = reflect_flt_pattern(&term, &[FltHole::new(HOLE)], fp).expect("reflects");

    // [tag Mult, _, FreeVar(0), <One>]: the node holds a hole, so its marker slot is a
    // wildcard; the hole-free child keeps its real ^gnd marker.
    let elements = list_elements(&reflection.pattern);
    assert_eq!(elements.len(), 4);
    assert_tag(&elements[0], fp, "Mult");
    assert_wildcard(&elements[1]);
    assert_free_var(&elements[2], 0);
    assert_ground_one(&elements[3], fp);

    assert_eq!(reflection.free_count, 1);
    assert_eq!(reflection.hole_bindings, [(HOLE.to_string(), 0)]);
    assert!(reflection.linearity_guards.is_empty());
    assert!(reflection.pattern.connective_used, "a pattern with a variable is a connective");
}

#[test]
fn a_repeated_hole_binds_two_free_variables_and_one_linearity_guard() {
    let installed = install_monoid();
    let pieces = [
        text("("),
        RuntimeTemplatePiece::Hole(0),
        text(" * "),
        RuntimeTemplatePiece::Hole(0),
        text(")"),
    ];
    let term = ground_term(&installed, &pieces, true);
    let fp = installed.fingerprint.as_str();

    let reflection = reflect_flt_pattern(&term, &[FltHole::new(HOLE)], fp).expect("reflects");

    // [tag Mult, _, FreeVar(0), FreeVar(1)], with the guard "level 1 equals level 0".
    let elements = list_elements(&reflection.pattern);
    assert_eq!(elements.len(), 4);
    assert_tag(&elements[0], fp, "Mult");
    assert_wildcard(&elements[1]);
    assert_free_var(&elements[2], 0);
    assert_free_var(&elements[3], 1);

    assert_eq!(reflection.free_count, 2, "one free variable per occurrence");
    assert_eq!(reflection.hole_bindings, [(HOLE.to_string(), 0), (HOLE.to_string(), 1)]);
    assert_eq!(reflection.linearity_guards, [(0, 1)]);
}

#[test]
fn a_hole_under_a_hole_free_sibling_leaves_the_sibling_ground() {
    let installed = install_monoid();
    // ((1 * 1) * ${0}): the left child has no hole and must reflect exactly as a stored value.
    let pieces = [text("((1 * 1) * "), RuntimeTemplatePiece::Hole(0), text(")")];
    let term = ground_term(&installed, &pieces, true);
    let fp = installed.fingerprint.as_str();
    let reflection = reflect_flt_pattern(&term, &[FltHole::new(HOLE)], fp).expect("reflects");
    let elements = list_elements(&reflection.pattern);
    let stored = reflect_ground_term_par(&term.children[0], fp);
    assert_eq!(elements[2], stored, "a hole-free subtree is byte-identical to the stored value");
    assert_tag(&list_elements(&elements[2])[1], fp, "^gnd");
    assert_free_var(&elements[3], 0);
}

/// Which install inputs reach the fingerprint that goes into every tag.
#[test]
fn the_tag_fingerprint_depends_on_the_grammar_and_not_on_capability_or_policy() {
    let base = install(MONOID, CAPABILITY_ABI, [0; 32]);
    let other_capability = install(MONOID, "some-other-capability-abi/9", [0; 32]);
    let other_policy = install(MONOID, CAPABILITY_ABI, [7; 32]);
    assert_eq!(base.grant.handle.fingerprint(), other_capability.grant.handle.fingerprint());
    assert_eq!(base.grant.handle.fingerprint(), other_policy.grant.handle.fingerprint());

    // Nor do the rights granted at install.
    let language = mettail_elab::elaborate_theory_language(MONOID).expect("elaborates");
    let image = compile_parser_image(&language.grammar_core).expect("image compiles");
    let all_rights = InstalledLanguageTable::with_runtime_factory(Arc::new(SharedWpdaRuntimeFactory))
        .install_runtime(
            language.grammar_core,
            image,
            LanguageRights::all(),
            RUNTIME_COMPILER_ABI,
            RUNTIME_UNICODE_ABI,
            CAPABILITY_ABI,
            [0; 32],
        )
        .expect("installs");
    assert_eq!(base.grant.handle.fingerprint(), all_rights.handle.fingerprint());

    // Both inputs are recorded, in the install commitment, which the tag does not carry.
    let commitment = |installed: &Installed| {
        let language = installed
            .table
            .authorize(&installed.grant.handle, LanguageRight::Parse)
            .expect("Parse was granted");
        let commitment = language.commitment();
        (commitment.capability_abi.clone(), commitment.policy_fingerprint)
    };
    assert_eq!(commitment(&other_capability).0, "some-other-capability-abi/9");
    assert_eq!(commitment(&other_policy).1, [7; 32]);

    // A different grammar gives a different fingerprint, and so different tags.
    let renamed = install(&MONOID.replace("Mult", "Times"), CAPABILITY_ABI, [0; 32]);
    assert_ne!(base.grant.handle.fingerprint(), renamed.grant.handle.fingerprint());

    // An equation is not part of the parser grammar. Record whether it reaches the fingerprint.
    let fewer_equations = install(
        &MONOID.replace("(Mult (One) x) == x;", ""),
        CAPABILITY_ABI,
        [0; 32],
    );
    println!(
        "dropping one equation changes the tag fingerprint: {}",
        base.grant.handle.fingerprint() != fewer_equations.grant.handle.fingerprint()
    );
    println!(
        "dropping one equation changes GrammarCoreV1::fingerprint(): {}",
        base.core.fingerprint().expect("the core encodes")
            != fewer_equations.core.fingerprint().expect("the core encodes")
    );
    // The install used here wraps the grammar in a structural language core with an empty
    // theory. The elaborated language also carries its full language core.
    let full = mettail_elab::elaborate_theory_language(MONOID).expect("elaborates");
    let structural = mettail_grammar_core::LanguageCoreV1::structural(full.grammar_core.clone());
    assert_eq!(
        structural.fingerprint().expect("encodes"),
        base.grant.handle.fingerprint(),
        "the tag fingerprint is the structural language core's"
    );
    println!(
        "handle fingerprint equals the full language core's fingerprint: {}",
        full.language_core.fingerprint().expect("encodes") == base.grant.handle.fingerprint()
    );
    println!(
        "handle fingerprint equals GrammarCoreV1::fingerprint(): {}",
        base.core.fingerprint().expect("the core encodes") == base.grant.handle.fingerprint()
    );
}
