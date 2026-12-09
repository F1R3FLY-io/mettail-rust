use super::*;

mod projections;

const ACTION_SOURCE: &str = include_str!("../../../tests/fixtures/regex_gslt_with_actions.rho");
const DATA_FREE_SOURCE: &str = include_str!("../../../tests/fixtures/regex_gslt.rho");

fn embedded_regex_declaration(application: &str) -> String {
    let marker = "            Module RegexGSLT {";
    assert_eq!(application.matches(marker).count(), 1, "one embedded Regex module");
    let start = application.find(marker).expect("embedded module start");
    let close = application[start..]
        .find("\n            }, *published) |")
        .expect("embedded module closes before install publication");
    let mut declaration = application[start..start + close]
        .lines()
        .map(|line| {
            if line.is_empty() {
                ""
            } else {
                line.strip_prefix("            ")
                    .expect("module line indentation")
            }
        })
        .collect::<Vec<_>>()
        .join("\n");
    declaration.push_str("\n}");
    declaration
}

#[test]
fn practical_regex_guest_boolean_uses_its_authored_where_projection() {
    use mettail_prattail::algebra_tower::Sat3;

    let runtime = RholangLanguageRuntime::new(Arc::new(LanguageInstallService::new(
        Arc::new(MemoryRegistry::default()),
        LanguageInstallPolicy::default(),
    )));
    let batch = runtime
        .install_all(rholang_ddl_candidate(DATA_FREE_SOURCE))
        .expect("complete Regex theory installs");
    let token = &batch.exports[0].handle;
    for (source, expected) in [("yes", Sat3::Sat), ("no", Sat3::Unsat)] {
        let input = runtime
            .construct_template(
                token,
                &[RuntimeTemplatePiece::Text(source.into())],
                &[],
                Some("Bool"),
                &BTreeMap::new(),
            )
            .expect("declared Regex Boolean term");
        let evidence = runtime.prepare_where_predicate(
            token,
            &input,
            "Bool",
            0,
            0,
            SemanticServiceLimits::default(),
            || false,
        );
        assert_eq!(evidence.verdict(), expected, "{source}: {:?}", evidence.error());
    }
}

/// The checked native-trace replay decides a guard through
/// `check_commit_by_reference` (node `native_candidate/selection.rs`). The trait
/// default calls `check_commit`, which has no language runtime, so it leaves an
/// installed predicate undecided and refuses even the datum that
/// `prepare_commit` admits. The demo's guard
/// `where regex:Computation`fullMatch(a(b|c)+,${text:Text})`` must get the
/// same answer from both hooks.
#[test]
fn practical_regex_where_guard_check_by_reference_agrees_with_prepare_commit() {
    use crate::guard_par_substrate::SubstrateGuardMatcher;
    use models::rhoapi::{
        tagged_continuation::TaggedCont, BindPattern, ListParWithRandom, TaggedContinuation,
    };
    use models::rust::utils::new_boundvar_par;
    use rspace_plus_plus::rspace::r#match::Match;

    struct TraitDefault<'a>(&'a SubstrateGuardMatcher);

    impl Match<BindPattern, ListParWithRandom, TaggedContinuation> for TraitDefault<'_> {
        fn get(
            &self,
            pattern: &BindPattern,
            data: &ListParWithRandom,
        ) -> Option<ListParWithRandom> {
            self.0.get(pattern, data)
        }

        fn check_commit(&self, k: &TaggedContinuation, matched: &[&ListParWithRandom]) -> bool {
            self.0.check_commit(k, matched)
        }
    }

    let runtime = Arc::new(RholangLanguageRuntime::new(Arc::new(LanguageInstallService::new(
        Arc::new(MemoryRegistry::default()),
        LanguageInstallPolicy::default(),
    ))));
    let batch = runtime
        .install_all(rholang_ddl_candidate(DATA_FREE_SOURCE))
        .expect("the demo's Regex module installs");
    let guard = crate::guard_predicate::encode_flt_predicate_descriptor(
        batch.exports[0].handle.clone(),
        &[
            RuntimeTemplatePiece::Text("fullMatch(a(b|c)+,".into()),
            RuntimeTemplatePiece::Hole(0),
            RuntimeTemplatePiece::Text(")".into()),
        ],
        &[NamedRuntimeTemplateHole {
            id: 0,
            name: "text".into(),
            category: Some("Text".into()),
        }],
        "Computation",
        &BTreeMap::from([("text".into(), new_boundvar_par(0, Vec::new(), false))]),
    );
    let continuation = TaggedContinuation {
        tagged_cont: Some(TaggedCont::ScalaBodyRef(718)),
        guard: Some(guard),
        cost_authority: None,
    };
    let matcher = SubstrateGuardMatcher::with_language_runtime(runtime);
    let refusals = matcher.refusals();
    for (text, admitted) in [("abcb", true), ("ax", false)] {
        let datum = ListParWithRandom {
            pars: vec![new_gstring_par(text.into(), Vec::new(), false)],
            random_state: vec![4; 32],
            ..ListParWithRandom::default()
        };
        assert_eq!(matcher.prepare_commit(&continuation, &[&datum]).is_some(), admitted, "{text}");
        assert_eq!(matcher.check_commit_by_reference(&continuation, &[&datum]), admitted, "{text}");
        assert!(refusals.is_empty(), "{text}: the predicate is decided: {:?}", refusals.take());
        assert!(!TraitDefault(&matcher).check_commit_by_reference(&continuation, &[&datum]));
        assert!(!refusals.take().is_empty(), "{text}: the trait default leaves it undecided");
    }
}

#[test]
fn practical_regex_default_mode_tokens_have_original_wpda_observations() {
    let service = LanguageInstallService::new(
        Arc::new(MemoryRegistry::default()),
        LanguageInstallPolicy::default(),
    );
    let batch = service
        .install_all(rholang_ddl_candidate(ACTION_SOURCE))
        .expect("declared Regex theory installs");
    assert_eq!(
        batch.exports[0].receipt.requested_rights,
        LanguageRights::native_flt_default(),
        "omitting the redundant rights row keeps the exact requested-right set"
    );
    let installed = service
        .table()
        .authorize(&batch.exports[0].receipt.handle, LanguageRight::Parse)
        .expect("installed grammar");
    let core = installed.core();
    let observations = core
        .wpda_token_observations
        .as_ref()
        .expect("original token observations");
    for token in &core.tokens {
        if token.mode == mettail_grammar_core::ModeId(0) && token.channel == "main" {
            assert!(
                observations
                    .get(token.id.0 as usize)
                    .and_then(Option::as_ref)
                    .is_some(),
                "default-mode token {:?} {} {:?} lacks its original WPDA observation",
                token.id,
                token.name,
                token.pattern
            );
        }
    }
}

#[test]
fn practical_regex_full_match_input_has_canonical_closed_heads() {
    let runtime = RholangLanguageRuntime::new(Arc::new(LanguageInstallService::new(
        Arc::new(MemoryRegistry::default()),
        LanguageInstallPolicy::default(),
    )));
    let batch = runtime
        .install_all(rholang_ddl_candidate(ACTION_SOURCE))
        .expect("complete practical regex declaration installs");
    let token = &batch.exports[0].handle;
    let handle = runtime
        .resolve(token, LanguageRight::Construct)
        .expect("construct right");
    let installed = runtime
        .service
        .table()
        .authorize(&handle, LanguageRight::Construct)
        .expect("installed grammar");
    let category = resolve_required_category(installed.core(), "Computation").expect("sort");
    let text_category = resolve_required_category(installed.core(), "Text").expect("hole sort");
    let pieces = [
        RuntimeTemplatePiece::Text("fullMatch(a(b|c)+,".into()),
        RuntimeTemplatePiece::Hole(0),
        RuntimeTemplatePiece::Text(")".into()),
    ];
    let parses = runtime
        .service
        .parse_template(
            &handle,
            &pieces,
            &[RuntimeTemplateHole { id: 0, category: Some(text_category) }],
            Some(category),
            LanguageRight::Construct,
            runtime.host.as_ref(),
        )
        .expect("complete template parse family");
    let distinct_syntax = parses
        .iter()
        .map(|parse| &parse.syntax)
        .collect::<std::collections::HashSet<_>>()
        .len();
    let distinct_values = parses
        .iter()
        .map(|parse| &parse.value)
        .collect::<std::collections::HashSet<_>>()
        .len();
    assert_eq!(distinct_syntax, 1, "grouping must have one structural meaning");
    assert_eq!(distinct_values, 1, "grouping must have one semantic value");
    let bool_category = resolve_required_category(installed.core(), "Bool").expect("sort");
    let bool_family = runtime
        .service
        .parse(&handle, "yes", Some(bool_category), runtime.host.as_ref())
        .expect("declared Boolean constructor parses");
    // Changed on 2026-12-09 (F1R3Lang M1 gate G1, cluster A). A parse is a source value since
    // 2026-12-01. The check reads the root constructor through the source view, which gives the
    // same event for a source value and for a term value.
    assert!(bool_family.iter().all(|parse| matches!(
        parse.syntax.view().next(),
        Some(Ok(mettail_grammar_core::RuntimeSourceViewEvent::Value(
            mettail_grammar_core::RuntimeSourceViewValue::Term {
                head: mettail_grammar_core::RuntimeSourceHead::Constructor(constructor),
                ..
            },
        ))) if installed.core().productions.iter().any(|production| {
            production.constructor == constructor && production.label == "BTrue"
        })
    )));
    let input = text_computation(&runtime, token, &["fullMatch(a(b|c)+,", ")"], &["abcb"]);
    let owner = grammar_fingerprint_label(handle.fingerprint());
    let mut work = 0;
    let mut cancel = || false;
    let mut budget = mettail_rholang_codegen::ReflectedCodecBudget::new(
        &mut work,
        1_000_000,
        1_000_000,
        &mut cancel,
    );
    let context = mettail_rholang_codegen::ReflectedPositionalContext::new(&owner, &mut budget)
        .expect("canonical owner");
    let mut nodes = vec![(&input, 0usize)];
    while let Some((node, depth)) = nodes.pop() {
        let head = context
            .view(node, &mut budget)
            .expect("bounded view")
            .unwrap_or_else(|| {
                panic!(
                "noncanonical reflected node at depth {depth}; complete parses={}, expressions={}",
                parses.len(),
                node.exprs.len()
            )
            });
        nodes.extend(head.children().iter().map(|child| (child, depth + 1)));
    }
}

/// Returns the constructor, the span and the field count of the root term of `value`, and
/// then the same facts for each direct field of that root. An entry is `None` when the value
/// at that place is not a constructor term. The source view gives the same events for a
/// source value and for a term value.
fn root_and_field_heads(
    value: &DynamicValue,
) -> Vec<Option<(mettail_grammar_core::ConstructorId, mettail_grammar_core::SourceSpan, usize)>> {
    use mettail_grammar_core::{RuntimeSourceHead, RuntimeSourceViewEvent, RuntimeSourceViewValue};
    let mut heads = Vec::new();
    let mut depth = 0usize;
    for event in value.view() {
        match event.expect("complete source view") {
            RuntimeSourceViewEvent::Value(value) => {
                depth += 1;
                let head = match value {
                    RuntimeSourceViewValue::Term {
                        head: RuntimeSourceHead::Constructor(constructor),
                        span,
                        fields,
                        ..
                    } => Some((constructor, span, fields)),
                    _ => None,
                };
                match (depth, head) {
                    (1, Some((_, _, fields))) => {
                        heads.reserve_exact(1 + fields);
                        heads.push(head);
                    },
                    (1 | 2, _) => heads.push(head),
                    _ => {},
                }
            },
            RuntimeSourceViewEvent::End => depth -= 1,
        }
    }
    heads
}

#[test]
fn practical_regex_search_alt_concat_template_parses() {
    use mettail_grammar_core::{DynamicTerm, SourceSpan};
    use mettail_prattail::automata::lex_weight::BP_TIER_CROSSCAT_PROJECTION;
    use mettail_prattail::automata::semiring::Semiring;
    use mettail_prattail::wpda_runtime::{lex_one, lex_w};

    let runtime = RholangLanguageRuntime::new(Arc::new(LanguageInstallService::new(
        Arc::new(MemoryRegistry::default()),
        LanguageInstallPolicy::default(),
    )));
    let batch = runtime
        .install_all(rholang_ddl_candidate(ACTION_SOURCE))
        .expect("complete practical regex declaration installs");
    let token = &batch.exports[0].handle;
    let handle = runtime
        .resolve(token, LanguageRight::Construct)
        .expect("construct right");
    let installed = runtime
        .service
        .table()
        .authorize(&handle, LanguageRight::Construct)
        .expect("installed grammar");
    let pattern = resolve_required_category(installed.core(), "Pattern").expect("sort");
    let computation = resolve_required_category(installed.core(), "Computation").expect("sort");
    let text = resolve_required_category(installed.core(), "Text").expect("sort");
    let parser = mettail_grammar_core::RuntimeParser::new(
        installed.core(),
        installed.parser_image().expect("runtime parser image"),
        &installed.commitment().compiler_abi,
        &installed.commitment().unicode_abi,
        runtime.host.as_ref(),
    )
    .expect("admitted parser");
    let label = |constructor| {
        installed
            .core()
            .productions
            .iter()
            .find(|production| production.constructor == constructor)
            .map(|production| production.label.as_str())
    };
    assert_eq!(pattern, mettail_grammar_core::CategoryId(0));
    assert_eq!(
        installed
            .core()
            .productions
            .iter()
            .filter(|row| row.result == pattern)
            .position(|row| row.label == "PLiteral"),
        Some(3),
        "source-derived projection weight coordinates"
    );
    let term = |name: &str, start, end, fields| {
        let production = installed
            .core()
            .productions
            .iter()
            .find(|row| row.label == name)
            .expect("declared Pattern constructor");
        assert_eq!(production.result, pattern);
        DynamicValue::Term(Box::new(DynamicTerm {
            category: pattern,
            constructor: production.constructor,
            fields,
            span: SourceSpan { start, end },
        }))
    };
    let literal = |text: &str, start, end| {
        term("PLiteral", start, end, vec![DynamicValue::Text(text.into())])
    };
    let projection = lex_w(BP_TIER_CROSSCAT_PROJECTION, 0, 3);
    let expected_weight =
        (0..3).fold(lex_one().with_open_len(1), |weight, _| weight.times(&projection));
    for (source, concat_side, concat_span) in [
        ("a|aa", 1, mettail_grammar_core::SourceSpan { start: 2, end: 4 }),
        ("a|ab", 1, mettail_grammar_core::SourceSpan { start: 2, end: 4 }),
        ("aa|a", 0, mettail_grammar_core::SourceSpan { start: 0, end: 2 }),
    ] {
        let forest = parser
            .parse_category(source, pattern)
            .expect("original forest reference must recognize the same complete input");
        let family = runtime.service.parse(&handle, source, Some(pattern), runtime.host.as_ref())
            .unwrap_or_else(|error| panic!("{source}: shared WPDA failed while original forest returned {} complete readings: {error:?}", forest.len()));
        assert_eq!(family.len(), 1, "one complete shared reading for {source}");
        assert_eq!(forest.len(), 1, "one complete reference reading for {source}");
        assert_eq!(family[0].syntax, forest[0].syntax, "exact constructor family for {source}");
        assert_eq!(family[0].value, forest[0].value, "exact semantic result for {source}");
        let expected = if concat_side == 1 {
            term(
                "PAlt",
                0,
                4,
                vec![
                    literal("a", 0, 1),
                    term("PConcat", 2, 4, vec![literal("a", 2, 3), literal(&source[3..4], 3, 4)]),
                ],
            )
        } else {
            term(
                "PAlt",
                0,
                4,
                vec![
                    term("PConcat", 0, 2, vec![literal("a", 0, 1), literal("a", 1, 2)]),
                    literal("a", 3, 4),
                ],
            )
        };
        assert_eq!(family[0].syntax, expected, "source-derived complete syntax for {source}");
        assert_eq!(family[0].value, expected, "source-derived complete value for {source}");
        assert_eq!(
            family[0].weight.shared_wpda(),
            Some(&expected_weight),
            "complete weight for {source}"
        );
        // Changed on 2026-12-09 (F1R3Lang M1 gate G1, cluster A). A parse is a source value since
        // 2026-12-01. These checks read the root and its operands through the source view. Before
        // this change they accepted only the term carrier.
        let heads = root_and_field_heads(&family[0].syntax);
        let Some(&Some((root, root_span, root_arity))) = heads.first() else {
            panic!("alternation must retain its constructor root for {source}")
        };
        assert_eq!(label(root), Some("PAlt"), "{source}");
        assert_eq!(root_span, mettail_grammar_core::SourceSpan { start: 0, end: 4 });
        assert_eq!(root_arity, 2, "alternation arity for {source}");
        assert_eq!(heads.len(), 3, "alternation operands for {source}");
        let Some(&Some((concat, concat_actual_span, concat_arity))) = heads.get(1 + concat_side)
        else {
            panic!("alternation must retain its concatenation operand for {source}")
        };
        assert_eq!(label(concat), Some("PConcat"), "{source}");
        assert_eq!(concat_actual_span, concat_span, "{source}");
        assert_eq!(concat_arity, 2, "concatenation arity for {source}");
    }
    let holes = [RuntimeTemplateHole { id: 0, category: Some(text) }];
    for (name, before, after) in [
        ("search input", "search(a|aa,", ")"),
        ("search output", "doneMatch(found(0,2,", "))"),
    ] {
        let pieces = [
            RuntimeTemplatePiece::Text(before.into()),
            RuntimeTemplatePiece::Hole(0),
            RuntimeTemplatePiece::Text(after.into()),
        ];
        let family = runtime.service.parse_template(
            &handle,
            &pieces,
            &holes,
            Some(computation),
            LanguageRight::Construct,
            runtime.host.as_ref(),
        );
        assert!(family.is_ok(), "{name}: {family:?}");
    }
}

#[test]
fn practical_regex_gslt_application_contains_the_checked_declaration_and_parses_once() {
    let application = include_str!("../../../tests/fixtures/regex_gslt_application.rho");
    let declaration = embedded_regex_declaration(application);
    assert_eq!(
        declaration,
        DATA_FREE_SOURCE.trim(),
        "the indented application embeds the service-tested declaration exactly"
    );
    assert!(
        !application.contains("    Data({"),
        "the application uses authored GSLT rules only"
    );
    let _program = Proc::parse_via_wpda(application)
        .expect("one generated host parse includes the complete DDL and qualified FLT uses");
}

#[test]
fn practical_regex_declarations_group_tokens_first_and_projections_last() {
    let application = include_str!("../../../tests/fixtures/regex_gslt_application.rho");
    let embedded = embedded_regex_declaration(application);
    for (name, source) in [
        ("data-free module", DATA_FREE_SOURCE),
        ("action compatibility module", ACTION_SOURCE),
        ("embedded application module", embedded.as_str()),
    ] {
        let terms = source
            .split_once("    Terms {")
            .and_then(|(_, rest)| rest.split_once("\n    }"))
            .map(|(body, _)| body)
            .expect("Regex Terms block");
        let mut saw_term = false;
        let mut token_count = 0;
        for line in terms.lines().map(str::trim).filter(|line| !line.is_empty()) {
            if line.starts_with("token ") {
                assert!(!saw_term, "{name}: token regex follows a term");
                token_count += 1;
            } else {
                saw_term = true;
            }
        }
        assert_eq!(token_count, 2, "{name}: Scalar and Nat token regexes");

        let rewrites = source
            .split_once("    Rewrites {")
            .and_then(|(_, rest)| rest.split_once("\n    }"))
            .map(|(body, _)| body)
            .expect("Regex Rewrites block");
        let mut past_first_projection = false;
        let mut projection_headers = Vec::new();
        for line in rewrites
            .lines()
            .filter(|line| line.starts_with("      ") && !line.starts_with("        "))
        {
            let entry = line.trim();
            if entry.starts_with("projection ") {
                past_first_projection = true;
                projection_headers.push(entry);
            } else if entry != "}" && !entry.is_empty() {
                assert!(!past_first_projection, "{name}: rewrite follows a projection");
            }
        }
        assert_eq!(
            projection_headers,
            [
                "projection GuestBoolean : Bool <~> host::Bool {",
                "projection CompletedBoolean : Computation ~> host::Bool {",
                "projection TerminalVerdict : TerminalQuery ~> host::Bool {",
            ],
            "{name}: guest-to-host projections share the host::Bool target group"
        );
    }
}

#[test]
fn authored_regex_limits_preserve_the_data_faithful_canonical_module() {
    const AUTHORED_TRAILER: &str = r#"        ]
      }
    })
    Options {
      Semantics {
        Limits {
          max_term_nodes = 16384;
          max_proof_nodes = 16384;
          max_frontier = 256;
          max_grade_bits = 128;
        }
      }
    }"#;
    const DATA_TRAILER: &str = r#"        ],
        "limits":{"max_term_nodes":16384,"max_proof_nodes":16384,"max_frontier":256,"max_grade_bits":128}
      }
    })"#;
    assert_eq!(ACTION_SOURCE.matches(AUTHORED_TRAILER).count(), 1);
    let data_faithful = ACTION_SOURCE.replacen(AUTHORED_TRAILER, DATA_TRAILER, 1);
    let service = LanguageInstallService::new(
        Arc::new(MemoryRegistry::default()),
        LanguageInstallPolicy::default(),
    );
    let (_, host_profile) = service
        .builtin_host_profile_binding()
        .expect("compiled Rholang host profile is available");
    let host_signature = host_profile
        .raw_signature()
        .expect("compiled Rholang host signature is checked");

    let canonical = |source: &str| {
        let InstallCandidate::Ddl(ParsedDdl::Module(module)) = rholang_ddl_candidate(source) else {
            panic!("Regex fixture must lower to a module declaration")
        };
        let elaborated = mettail_elab::elaborate_module_ast_with_host(
            module,
            &mettail_elab::resolve::MemResolver::new(),
            &host_signature,
        )
        .expect("Regex module elaborates");
        assert_eq!(
            elaborated.exports[0]
                .language
                .language_core
                .theory
                .limits
                .max_steps,
            mettail_grammar_core::TheoryLimitsV1::default().max_steps,
            "omitted max_steps receives the checked theory default"
        );
        elaborated.canonical_value
    };
    assert_eq!(canonical(ACTION_SOURCE), canonical(&data_faithful));
}

fn text_computation(
    runtime: &RholangLanguageRuntime,
    token: &Par,
    fragments: &[&str],
    text_values: &[&str],
) -> Par {
    assert_eq!(fragments.len(), text_values.len() + 1);
    let handle = runtime
        .resolve(token, LanguageRight::Construct)
        .expect("construct authority");
    let installed = runtime
        .service
        .table()
        .authorize(&handle, LanguageRight::Construct)
        .expect("installed language");
    let owner = grammar_fingerprint_label(handle.fingerprint());
    let mut pieces = Vec::with_capacity(fragments.len() + text_values.len());
    let mut holes = Vec::with_capacity(text_values.len());
    let mut fills = BTreeMap::new();
    for (index, fragment) in fragments.iter().enumerate() {
        pieces.push(RuntimeTemplatePiece::Text((*fragment).into()));
        if let Some(text) = text_values.get(index) {
            let id = u32::try_from(index).expect("small test hole index");
            let name = format!("text{index}");
            let ground = dynamic_syntax_to_ground_term(
                &mettail_grammar_core::DynamicValue::Text((*text).into()),
                installed.core(),
                &BTreeMap::new(),
            )
            .expect("native text reflection");
            fills.insert(
                name.clone(),
                mettail_rholang_codegen::reflect_ground_term_par(&ground, &owner),
            );
            holes.push(NamedRuntimeTemplateHole { id, name, category: Some("Text".into()) });
            pieces.push(RuntimeTemplatePiece::Hole(id));
        }
    }
    runtime
        .construct_template(token, &pieces, &holes, Some("Computation"), &fills)
        .expect("declared application computation with structural Text holes")
}

#[test]
fn practical_regex_guest_text_is_exact_and_native_text_holes_preserve_whitespace() {
    let runtime = RholangLanguageRuntime::new(Arc::new(LanguageInstallService::new(
        Arc::new(MemoryRegistry::default()),
        LanguageInstallPolicy::default(),
    )));
    let batch = runtime
        .install_all(rholang_ddl_candidate(ACTION_SOURCE))
        .expect("the application's unchanged inline grammar installs");
    let token = &batch.exports[0].handle;
    let holes = [NamedRuntimeTemplateHole {
        id: 0,
        name: "text".into(),
        category: Some("Text".into()),
    }];
    let text = " \tλ\n${not_a_hole:Text}` ";
    let fills = BTreeMap::from([("text".into(), new_gstring_par(text.into(), Vec::new(), false))]);
    for prefix in ["fullMatch(a(b|c)+,", "search(λ+,"] {
        let pieces = [
            RuntimeTemplatePiece::Text(prefix.into()),
            RuntimeTemplatePiece::Hole(0),
            RuntimeTemplatePiece::Text(")".into()),
        ];
        let actual = runtime
            .construct_template(token, &pieces, &holes, Some("Computation"), &fills)
            .expect("declared guest syntax accepts structural native Text fills");
        let expected = text_computation(&runtime, token, &[prefix, ")"], &[text]);
        assert_eq!(actual.cmp(&expected), std::cmp::Ordering::Equal);
        let spaced = [
            RuntimeTemplatePiece::Text(format!("{prefix} ")),
            RuntimeTemplatePiece::Hole(0),
            RuntimeTemplatePiece::Text(")".into()),
        ];
        // Changed on 2026-12-09 (F1R3Lang M1 gate G1, cluster A). The image lexer skips the
        // default whitespace prefix since 2026-12-04 (task 14798), as the generated lexer does.
        // A formatting space before a hole is therefore not a lexical error, and the spaced text
        // denotes the same computation. Before this change the test required a lexical refusal
        // at the space. The hole value keeps its whitespace as data.
        let spaced_actual = runtime
            .construct_template(token, &spaced, &holes, Some("Computation"), &fills)
            .expect("the default whitespace prefix before a hole is not guest syntax");
        assert_eq!(spaced_actual.cmp(&expected), std::cmp::Ordering::Equal);
    }
}

fn assert_regex_observation(
    runtime: &RholangLanguageRuntime,
    token: &Par,
    name: &str,
    input: &Par,
    expected: &Par,
) -> u64 {
    let report = runtime.execute_semantic(
        SemanticServiceRequest {
            handle: token,
            operation: SemanticOperation::Observe(name),
            input,
            limits: SemanticServiceLimits::default(),
        },
        || false,
    );
    let outputs = report.outcome.unwrap_or_else(|error| {
        panic!("{name}: {error:?}; work={}, kernel={:?}", report.work, report.kernel_work)
    });
    assert_eq!(outputs.len(), 1, "{name}: one complete deterministic observation");
    if outputs[0].term.cmp(expected) != std::cmp::Ordering::Equal {
        eprintln!("{name}: actual={:?}", outputs[0].term);
        eprintln!("{name}: expected={expected:?}");
    }
    assert_eq!(
        outputs[0].term.cmp(expected),
        std::cmp::Ordering::Equal,
        "{name}: exact complete structural result including metadata"
    );
    report.work
}

#[test]
fn authored_regex_terminal_judgments_observe_all_result_categories_without_actions() {
    let runtime = RholangLanguageRuntime::new(Arc::new(LanguageInstallService::new(
        Arc::new(MemoryRegistry::default()),
        LanguageInstallPolicy::default(),
    )));
    let batch = runtime
        .install_all(rholang_ddl_candidate(DATA_FREE_SOURCE))
        .expect("complete Regex theory installs");
    let handle = &batch.exports[0].handle;
    let observe = |label: &str, terminal_judgment: &str, input: &Par, expected: &Par| {
        let report = runtime.execute_relation_observation(
            RelationObservationRequest {
                handle,
                relation_category: "Computation",
                terminal_judgment,
                terminal_projection: "TerminalVerdict",
                input,
                limits: SemanticServiceLimits::default(),
            },
            || false,
        );
        let results = report.outcome.unwrap_or_else(|error| {
            panic!("{label}: {error:?}; work={}; kernel={:?}", report.work, report.kernel_work)
        });
        assert_eq!(results.len(), 1, "{label}: one admitted complete normal form");
        assert_eq!(results[0].term.cmp(expected), std::cmp::Ordering::Equal, "{label}");
        assert!(!results[0].terminal_receipts.is_empty());
        assert!(!results[0].projection_receipts.is_empty());
    };
    for (text, expected_text) in [("abcb", "doneBool(yes)"), ("ax", "doneBool(no)")] {
        let input = text_computation(&runtime, handle, &["fullMatch(a(b|c)+,", ")"], &[text]);
        let expected = computation(&runtime, handle, expected_text);
        observe("full match", "CheckBooleanTerminal", &input, &expected);
    }
    observe(
        "nullable",
        "CheckBooleanTerminal",
        &computation(&runtime, handle, "nullable(())"),
        &computation(&runtime, handle, "doneBool(yes)"),
    );
    observe(
        "derivative",
        "CheckPatternTerminal",
        &computation(&runtime, handle, "derivative(a,a+)"),
        &computation(&runtime, handle, "donePattern(a*)"),
    );
    observe(
        "search",
        "CheckMatchTerminal",
        &text_computation(&runtime, handle, &["search(a+,", ")"], &["xaaab"]),
        &text_computation(&runtime, handle, &["doneMatch(found(1,4,", "))"], &["aaa"]),
    );
    for (operation, expected_text) in [("replaceFirst", "bxc"), ("replaceAll", "xbx")] {
        let input = text_computation(
            &runtime,
            handle,
            &[&format!("{operation}(a+,literal("), "),", ")"],
            &[
                "x",
                if operation == "replaceFirst" {
                    "baac"
                } else {
                    "aaba"
                },
            ],
        );
        let expected = text_computation(&runtime, handle, &["doneText(", ")"], &[expected_text]);
        observe(operation, "CheckTextTerminal", &input, &expected);
    }
}

/// The four typed receive patterns that `regex_gslt_application.rho` applies to Regex kernel
/// results. A theory-bearing pattern with a text piece is published by the pattern mode of
/// `publish_source`. Each pattern must match the exact term that
/// `rho:mettail:flt:observe-relation` returns and capture exactly its hole: the template
/// constructed from the capture is that term again.
#[test]
fn practical_regex_typed_receive_patterns_match_observed_relation_results() {
    use crate::guard_par_substrate::SubstrateGuardMatcher;
    use models::rhoapi::expr::ExprInstance;
    use models::rhoapi::{BindPattern, ListParWithRandom};
    use models::rust::utils::{new_elist_par, new_freevar_par, new_wildcard_par};
    use rspace_plus_plus::rspace::r#match::Match;

    let runtime = Arc::new(RholangLanguageRuntime::new(Arc::new(LanguageInstallService::new(
        Arc::new(MemoryRegistry::default()),
        LanguageInstallPolicy::default(),
    ))));
    let batch = runtime
        .install_all(rholang_ddl_candidate(DATA_FREE_SOURCE))
        .expect("complete Regex theory installs");
    let handle = &batch.exports[0].handle;
    let matcher = SubstrateGuardMatcher::with_language_runtime(Arc::clone(&runtime));
    let receive = |pattern: &BindPattern, subject: &Par| {
        matcher.get(
            pattern,
            &ListParWithRandom {
                pars: vec![subject.clone()],
                random_state: Vec::new(),
                ..ListParWithRandom::default()
            },
        )
    };
    let mut prepared = Vec::new();
    for (judgment, input, [prefix, suffix], (name, category)) in [
        (
            "CheckPatternTerminal",
            computation(&runtime, handle, "derivative(a,a+)"),
            ["donePattern(", ")"],
            ("pattern", "Pattern"),
        ),
        (
            "CheckMatchTerminal",
            text_computation(&runtime, handle, &["search(λ+,", ")"], &["éλλx"]),
            ["doneMatch(found(2,6,", "))"],
            ("found", "Text"),
        ),
        (
            "CheckTextTerminal",
            text_computation(
                &runtime,
                handle,
                &["replaceFirst(a+,literal(", "),", ")"],
                &["x", "aaba"],
            ),
            ["doneText(", ")"],
            ("output", "Text"),
        ),
        (
            "CheckTextTerminal",
            text_computation(
                &runtime,
                handle,
                &["replaceAll(a+,literal(", "),", ")"],
                &["x", "aaba"],
            ),
            ["doneText(", ")"],
            ("output", "Text"),
        ),
    ] {
        let report = runtime.execute_relation_observation(
            RelationObservationRequest {
                handle,
                relation_category: "Computation",
                terminal_judgment: judgment,
                terminal_projection: "TerminalVerdict",
                input: &input,
                limits: SemanticServiceLimits::default(),
            },
            || false,
        );
        let results = report.outcome.unwrap_or_else(|error| {
            panic!("{judgment}: {error:?}; work={}; kernel={:?}", report.work, report.kernel_work)
        });
        assert_eq!(results.len(), 1, "{judgment}: one admitted complete normal form");
        let result = results[0].term.clone();
        let label = format!("{prefix}${{{name}:{category}}}{suffix}");
        let pieces = [
            RuntimeTemplatePiece::Text(prefix.into()),
            RuntimeTemplatePiece::Hole(0),
            RuntimeTemplatePiece::Text(suffix.into()),
        ];
        let holes = [NamedRuntimeTemplateHole {
            id: 0,
            name: name.into(),
            category: Some(category.into()),
        }];
        let token = runtime
            .prepare_pattern(handle, &pieces, &holes, Some("Computation"))
            .unwrap_or_else(|error| panic!("{label}: {error:?}"));
        let envelope = crate::language_install::dynamic_flt_pattern_token_pattern(token.clone());
        let pattern = BindPattern {
            patterns: vec![envelope],
            remainder: None,
            free_count: 1,
        };
        let captures = receive(&pattern, &result)
            .unwrap_or_else(|| panic!("{label} matches the observed {result:?}"));
        assert_eq!(captures.pars.len(), 1, "{label}: one typed capture");
        let filled = runtime
            .construct_template(
                handle,
                &pieces,
                &holes,
                Some("Computation"),
                &BTreeMap::from([(name.to_string(), captures.pars[0].clone())]),
            )
            .unwrap_or_else(|error| panic!("{label}: the capture fills its hole: {error:?}"));
        assert_eq!(filled.cmp(&result), std::cmp::Ordering::Equal, "{label}: exact capture");
        prepared.push((token, pattern, result));
    }
    // A pattern binds only its hole: another result constructor and other ground fields of
    // the same constructor do not match.
    assert!(receive(&prepared[2].1, &prepared[0].2).is_none(), "doneText is not donePattern");
    assert!(
        receive(&prepared[0].1, &prepared[1].2).is_none(),
        "donePattern is not doneMatch"
    );
    let other_span = text_computation(&runtime, handle, &["doneMatch(found(1,4,", "))"], &["λλ"]);
    assert!(receive(&prepared[1].1, &other_span).is_none(), "the span 2,6 is ground");
    // The exact form: the observed result's own constructor tag, a wildcard in its marker slot
    // and the binder of the hole. `reflect_flt_pattern` gives a template the same form.
    let (token, _, result) = &prepared[3];
    let [node] = result.exprs.as_slice() else {
        panic!("one reflected doneText node: {result:?}");
    };
    let Some(ExprInstance::EListBody(list)) = &node.expr_instance else {
        panic!("a reflected doneText node: {result:?}");
    };
    assert_eq!(list.ps.len(), 3, "doneText: tag, marker and text");
    let elements = vec![
        list.ps[0].clone(),
        new_wildcard_par(Vec::new(), true),
        new_freevar_par(0, Vec::new()),
    ];
    let expected = new_elist_par(elements, Vec::new(), true, None, Vec::new(), true);
    let resolved = runtime
        .resolve_prepared_pattern(token)
        .expect("the prepared pattern is live");
    assert_eq!(resolved.pattern().patterns, vec![expected]);
    assert_eq!(resolved.pattern().free_count, 1);
}

#[test]
fn practical_regex_gslt_full_match_search_and_replacement_application_matrix() {
    let runtime = RholangLanguageRuntime::new(Arc::new(LanguageInstallService::new(
        Arc::new(MemoryRegistry::default()),
        LanguageInstallPolicy::default(),
    )));
    let batch = runtime
        .install_all(rholang_ddl_candidate(ACTION_SOURCE))
        .expect("complete practical regex declaration installs");
    let token = &batch.exports[0].handle;
    for (pattern, text, matches) in [
        ("a(b|c)+", "abcb", true),
        ("a(b|c)+", "ax", false),
        ("a(b|c)+", "xab", false),
        (".", "\n", true),
        ("a{2,3}", "a", false),
        ("a{2,3}", "aaa", true),
        ("a{2,3}", "aaaa", false),
        ("a{3,2}", "aaa", false),
        ("()", "", true),
        ("a", "", false),
        ("()", "a", false),
        ("é", "e\u{301}", false),
        ("λ+", "λλ", true),
    ] {
        let prefix = format!("fullMatch({pattern},");
        let input = text_computation(&runtime, token, &[&prefix, ")"], &[text]);
        let expected = computation(
            &runtime,
            token,
            if matches {
                "doneBool(yes)"
            } else {
                "doneBool(no)"
            },
        );
        let work = assert_regex_observation(&runtime, token, "FullMatch", &input, &expected);
        eprintln!("FullMatch({pattern:?},{text:?}) = {matches}; work={work}");
    }
    for (pattern, text, expected_span) in [
        ("a+", "xaaab", Some((1, 4, "aaa"))),
        ("a|aa", "aa", Some((0, 2, "aa"))),
        ("a+", "bc", None),
        ("λ+", "éλλx", Some((2, 6, "λλ"))),
        ("()", "ab", Some((0, 0, ""))),
        ("()", "", Some((0, 0, ""))),
    ] {
        let prefix = format!("search({pattern},");
        let input = text_computation(&runtime, token, &[&prefix, ")"], &[text]);
        let expected = match expected_span {
            Some((start, end, matched)) => {
                let prefix = format!("doneMatch(found({start},{end},");
                text_computation(&runtime, token, &[&prefix, "))"], &[matched])
            },
            None => computation(&runtime, token, "doneMatch(noMatch)"),
        };
        let work = assert_regex_observation(&runtime, token, "Search", &input, &expected);
        eprintln!("Search({pattern:?},{text:?}) = {expected_span:?}; work={work}");
    }
    for (name, operation, pattern, text, output) in [
        ("ReplaceFirst", "replaceFirst", "a+", "baac", "bxc"),
        ("ReplaceAll", "replaceAll", "a+", "aaba", "xbx"),
        ("ReplaceFirst", "replaceFirst", "a+", "bc", "bc"),
        ("ReplaceAll", "replaceAll", "()", "ab", "xaxbx"),
        ("ReplaceAll", "replaceAll", "()", "λ", "xλx"),
        ("ReplaceAll", "replaceAll", "a*", "a", "xx"),
        ("ReplaceAll", "replaceAll", "()", "", "x"),
    ] {
        let prefix = format!("{operation}({pattern},literal(");
        let input = text_computation(&runtime, token, &[&prefix, "),", ")"], &["x", text]);
        let expected = text_computation(&runtime, token, &["doneText(", ")"], &[output]);
        let work = assert_regex_observation(&runtime, token, name, &input, &expected);
        eprintln!("{name}({pattern:?},{text:?}) = {output:?}; work={work}");
    }
    let input = text_computation(
        &runtime,
        token,
        &["replaceFirst(a+,append(literal(", "),append(whole,literal(", "))),", ")"],
        &["[", "]", "baac"],
    );
    let expected = text_computation(&runtime, token, &["doneText(", ")"], &["b[aa]c"]);
    assert_regex_observation(&runtime, token, "ReplaceFirst", &input, &expected);
}

#[test]
fn practical_regex_gslt_full_match_result_is_controlled_by_the_declared_driver() {
    let original = "FullNullableDone : (FullNullable (NDone B)) ~> (DoneBool B);";
    let replacement = "FullNullableDone : (FullNullable (NDone B)) ~> (DoneBool (BFalse));";
    assert_eq!(ACTION_SOURCE.matches(original).count(), 1);
    let changed = ACTION_SOURCE.replace(original, replacement);
    let runtime = RholangLanguageRuntime::new(Arc::new(LanguageInstallService::new(
        Arc::new(MemoryRegistry::default()),
        LanguageInstallPolicy::default(),
    )));
    let mut commitments = Vec::with_capacity(2);
    for (source, result) in [(ACTION_SOURCE, "doneBool(yes)"), (changed.as_str(), "doneBool(no)")] {
        let batch = runtime
            .install_all(rholang_ddl_candidate(source))
            .expect("independent inline application declaration");
        let token = &batch.exports[0].handle;
        commitments.push(
            runtime
                .resolve(token, LanguageRight::Observe)
                .expect("observation authority")
                .fingerprint(),
        );
        let input = text_computation(&runtime, token, &["fullMatch(a,", ")"], &["a"]);
        let expected = computation(&runtime, token, result);
        assert_regex_observation(&runtime, token, "FullMatch", &input, &expected);
    }
    assert_ne!(
        commitments[0], commitments[1],
        "changed declared semantics has a distinct full-language owner"
    );
}

#[test]
fn practical_regex_gslt_application_limits_refuse_without_partial_results() {
    let runtime = RholangLanguageRuntime::new(Arc::new(LanguageInstallService::new(
        Arc::new(MemoryRegistry::default()),
        LanguageInstallPolicy::default(),
    )));
    let batch = runtime
        .install_all(rholang_ddl_candidate(ACTION_SOURCE))
        .expect("inline declaration");
    let token = &batch.exports[0].handle;
    for (name, fragments, texts, expected_fragments, expected_texts) in [
        (
            "FullMatch",
            vec!["fullMatch(a+,", ")"],
            vec!["aaa"],
            vec!["doneBool(yes)"],
            vec![],
        ),
        (
            "Search",
            vec!["search(a|aa,", ")"],
            vec!["aa"],
            vec!["doneMatch(found(0,2,", "))"],
            vec!["aa"],
        ),
        (
            "ReplaceAll",
            vec!["replaceAll((),literal(", "),", ")"],
            vec!["x", "λ"],
            vec!["doneText(", ")"],
            vec!["xλx"],
        ),
    ] {
        let input = text_computation(&runtime, token, &fragments, &texts);
        let expected = text_computation(&runtime, token, &expected_fragments, &expected_texts);
        let work = assert_regex_observation(&runtime, token, name, &input, &expected);
        for (limit, succeeds) in [(0, false), (work - 1, false), (work, true)] {
            let mut limits = SemanticServiceLimits::default();
            limits.execution.work = limit;
            let report = runtime.execute_semantic(
                SemanticServiceRequest {
                    handle: token,
                    operation: SemanticOperation::Observe(name),
                    input: &input,
                    limits,
                },
                || false,
            );
            assert!(report.work <= limit, "{name}: shared work bound");
            if succeeds {
                let result = report.outcome.expect("exact measured work allowance");
                assert_eq!(result.len(), 1);
                assert_eq!(result[0].term.cmp(&expected), std::cmp::Ordering::Equal);
            } else {
                assert!(report.outcome.is_err(), "{name}: bounded refusal, no successful prefix");
            }
        }
        let cancelled = runtime.execute_semantic(
            SemanticServiceRequest {
                handle: token,
                operation: SemanticOperation::Observe(name),
                input: &input,
                limits: SemanticServiceLimits::default(),
            },
            || true,
        );
        assert!(cancelled.outcome.is_err(), "{name}: cancellation cannot commit a result");
    }
}

fn computation(runtime: &RholangLanguageRuntime, token: &Par, source: &str) -> Par {
    runtime
        .construct_template(
            token,
            &[RuntimeTemplatePiece::Text(source.into())],
            &[],
            Some("Computation"),
            &BTreeMap::new(),
        )
        .unwrap_or_else(|error| panic!("declared computation {source}: {error:?}"))
}

#[test]
fn practical_regex_gslt_executes_declared_rules_through_the_generated_rholang_entrypoint() {
    let runtime = RholangLanguageRuntime::new(Arc::new(LanguageInstallService::new(
        Arc::new(MemoryRegistry::default()),
        LanguageInstallPolicy::default(),
    )));
    let started = std::time::Instant::now();
    eprintln!("Regex: parse inline declaration");
    let candidate = rholang_ddl_candidate(ACTION_SOURCE);
    eprintln!("Regex: install declaration at {:?}", started.elapsed());
    let batch = runtime
        .install_all(candidate)
        .expect("practical regex declaration installs through the actual inline DDL path");
    assert_eq!(batch.exports.len(), 1);
    assert_eq!(batch.exports[0].name, "Regex");
    let token = &batch.exports[0].handle;
    eprintln!("Regex: installation complete at {:?}", started.elapsed());
    for (source, action, expected) in [
        ("nullable((?!))", "nullable", "doneBool(no)"),
        ("nullable(())", "nullable", "doneBool(yes)"),
        ("nullable(a)", "nullable", "doneBool(no)"),
        ("nullable(.)", "nullable", "doneBool(no)"),
        ("nullable((a))", "nullable", "doneBool(no)"),
        ("nullable(a|())", "nullable", "doneBool(yes)"),
        ("nullable(a())", "nullable", "doneBool(no)"),
        ("nullable(a*)", "nullable", "doneBool(yes)"),
        ("nullable(a+)", "nullable", "doneBool(no)"),
        ("nullable(a?)", "nullable", "doneBool(yes)"),
        ("derivative(a,a+)", "derivative", "donePattern(a*)"),
        ("nullable(a{2,3})", "nullable", "doneBool(no)"),
        ("nullable(a{0,0})", "nullable", "doneBool(yes)"),
        ("nullable(a{3,2})", "nullable", "doneBool(no)"),
        ("nullable(λ?)", "nullable", "doneBool(yes)"),
        ("derivative(a,(?!))", "derivative", "donePattern((?!))"),
        ("derivative(a,())", "derivative", "donePattern((?!))"),
        ("derivative(a,a)", "derivative", "donePattern(())"),
        ("derivative(a,b)", "derivative", "donePattern((?!))"),
        ("derivative(λ,.)", "derivative", "donePattern(())"),
        ("derivative(λ,λ)", "derivative", "donePattern(())"),
        ("derivative(a,a|b)", "derivative", "donePattern(())"),
        ("derivative(a,ab)", "derivative", "donePattern(b)"),
        ("derivative(b,ab)", "derivative", "donePattern((?!))"),
        ("derivative(b,a?b)", "derivative", "donePattern(())"),
        ("derivative(a,a*)", "derivative", "donePattern(a*)"),
    ] {
        eprintln!("{source}: construct request at {:?}", started.elapsed());
        let input = runtime
            .construct_template(
                token,
                &[RuntimeTemplatePiece::Text(source.into())],
                &[],
                Some("Computation"),
                &BTreeMap::new(),
            )
            .unwrap_or_else(|error| panic!("declared request {source} must parse: {error:?}"));
        eprintln!("{source}: construct expected result at {:?}", started.elapsed());
        let expected = runtime
            .construct_template(
                token,
                &[RuntimeTemplatePiece::Text(expected.into())],
                &[],
                Some("Computation"),
                &BTreeMap::new(),
            )
            .expect("declared result syntax");
        eprintln!("{source}: execute at {:?}", started.elapsed());
        let report = runtime.execute_semantic(
            SemanticServiceRequest {
                handle: token,
                operation: SemanticOperation::Reduce(action),
                input: &input,
                limits: SemanticServiceLimits::default(),
            },
            || false,
        );
        let outputs = report.outcome.unwrap_or_else(|error| {
            panic!(
                "{source}: {error:?}; total work={}, kernel work={:?}",
                report.work, report.kernel_work
            )
        });
        assert_eq!(outputs.len(), 1, "{source}: deterministic declared result");
        assert_eq!(outputs[0].term, expected, "{source}: complete structural result");
        eprintln!("{source}: exact result verified; work={}", report.work);
    }
}

#[test]
fn practical_regex_gslt_declared_rule_controls_observation() {
    let original = "NullableAny : (NEval (PAny) K) ~> (NReturn (BFalse) K);";
    let replacement = "NullableAny : (NEval (PAny) K) ~> (NReturn (BTrue) K);";
    assert_eq!(ACTION_SOURCE.matches(original).count(), 1);
    // Separate application specifications, each parsed once through the host
    // entrypoint. This test mutation is not runtime source rewriting.
    let changed = ACTION_SOURCE.replace(original, replacement);
    let runtime = RholangLanguageRuntime::new(Arc::new(LanguageInstallService::new(
        Arc::new(MemoryRegistry::default()),
        LanguageInstallPolicy::default(),
    )));
    let mut commitments = Vec::with_capacity(2);
    for (source, expected) in [(ACTION_SOURCE, "doneBool(no)"), (changed.as_str(), "doneBool(yes)")]
    {
        let batch = runtime
            .install_all(rholang_ddl_candidate(source))
            .expect("inline declaration");
        let token = &batch.exports[0].handle;
        commitments.push(
            runtime
                .resolve(token, LanguageRight::Observe)
                .expect("observation authority")
                .fingerprint(),
        );
        let input = computation(&runtime, token, "nullable(.)");
        let expected = computation(&runtime, token, expected);
        let report = runtime.execute_semantic(
            SemanticServiceRequest {
                handle: token,
                operation: SemanticOperation::Observe("Nullable"),
                input: &input,
                limits: SemanticServiceLimits::default(),
            },
            || false,
        );
        let outputs = report.outcome.expect("declared observation completes");
        assert_eq!(outputs.len(), 1);
        assert_eq!(
            outputs[0].term.cmp(&expected),
            std::cmp::Ordering::Equal,
            "the declaration determines the complete answer, including metadata"
        );
    }
    assert_ne!(commitments[0], commitments[1], "semantic changes have distinct owners");
}

#[test]
fn practical_regex_gslt_scalar_holes_admit_singletons_and_refuse_other_text() {
    let runtime = RholangLanguageRuntime::new(Arc::new(LanguageInstallService::new(
        Arc::new(MemoryRegistry::default()),
        LanguageInstallPolicy::default(),
    )));
    let batch = runtime
        .install_all(rholang_ddl_candidate(ACTION_SOURCE))
        .expect("inline declaration");
    let token = &batch.exports[0].handle;
    let handle = runtime
        .resolve(token, LanguageRight::Construct)
        .expect("construct authority");
    let installed = runtime
        .service
        .table()
        .authorize(&handle, LanguageRight::Construct)
        .expect("installed language");
    let owner = grammar_fingerprint_label(handle.fingerprint());
    for text in ["a", "λ", "€", "🙂", "", "ab", "λ🙂"] {
        let ground = dynamic_syntax_to_ground_term(
            &mettail_grammar_core::DynamicValue::Text(text.into()),
            installed.core(),
            &BTreeMap::new(),
        )
        .expect("native text reflection");
        let fill = mettail_rholang_codegen::reflect_ground_term_par(&ground, &owner);
        for (prefix, suffix, action) in
            [("nullable(", ")", "nullable"), ("derivative(", ",a)", "derivative")]
        {
            let input = runtime
                .construct_template(
                    token,
                    &[
                        RuntimeTemplatePiece::Text(prefix.into()),
                        RuntimeTemplatePiece::Hole(0),
                        RuntimeTemplatePiece::Text(suffix.into()),
                    ],
                    &[NamedRuntimeTemplateHole {
                        id: 0,
                        name: "scalar".into(),
                        category: Some("Scalar".into()),
                    }],
                    Some("Computation"),
                    &BTreeMap::from([("scalar".into(), fill.clone())]),
                )
                .unwrap_or_else(|error| {
                    let parser = mettail_grammar_core::RuntimeParser::new(
                        installed.core(),
                        installed.parser_image().expect("runtime parser image"),
                        &installed.commitment().compiler_abi,
                        &installed.commitment().unicode_abi,
                        runtime.host.as_ref(),
                    )
                    .expect("admitted reference parser");
                    let reference = parser.parse_template(
                        &[
                            RuntimeTemplatePiece::Text(prefix.into()),
                            RuntimeTemplatePiece::Hole(0),
                            RuntimeTemplatePiece::Text(suffix.into()),
                        ],
                        &[RuntimeTemplateHole { id: 0, category: Some(resolve_required_category(installed.core(), "Scalar").expect("Scalar category")) }],
                        Some(resolve_required_category(installed.core(), "Computation").expect("Computation category")),
                    ).map(|family| family.len());
                    panic!("{action}({text:?}) shared template parse failed: {error:?}; original forest: {reference:?}");
                });
            let request = |limits| SemanticServiceRequest {
                handle: token,
                operation: SemanticOperation::Reduce(action),
                input: &input,
                limits,
            };
            let report =
                runtime.execute_semantic(request(SemanticServiceLimits::default()), || false);
            if text.chars().count() == 1 {
                let expected = match (action, text) {
                    ("nullable", _) => "doneBool(no)",
                    (_, "a") => "donePattern(())",
                    _ => "donePattern((?!))",
                };
                let outputs = report.outcome.expect("singleton scalar admission");
                assert_eq!(outputs.len(), 1);
                assert_eq!(outputs[0].term, computation(&runtime, token, expected));
                let mut zero = SemanticServiceLimits::default();
                zero.execution.work = 0;
                let refused = runtime.execute_semantic(request(zero), || false);
                assert!(matches!(
                    refused.outcome,
                    Err(InstalledSemanticError::Resource(
                        mettail_rholang_codegen::DynamicReflectionError::WorkLimit
                    ))
                ));
                assert_eq!(refused.work, 0);
            } else {
                assert!(
                    matches!(
                        report.outcome,
                        Err(InstalledSemanticError::Refuted(
                            mettail_dovetail_runtime::SemanticMatchRefutation::StuckNonterminal
                        ))
                    ),
                    "{action}({text:?}): {:?}",
                    report.outcome
                );
            }
            eprintln!("{action} scalar hole {text:?}: admission/refusal verified");
        }
    }
}

#[test]
fn practical_regex_gslt_structural_repeat_bounds_preserve_native_nat_variable_policy() {
    use mettail_grammar_core::{DynamicTerm, DynamicValue, SourceSpan};
    let runtime = RholangLanguageRuntime::new(Arc::new(LanguageInstallService::new(
        Arc::new(MemoryRegistry::default()),
        LanguageInstallPolicy::default(),
    )));
    let batch = runtime
        .install_all(rholang_ddl_candidate(ACTION_SOURCE))
        .expect("inline declaration");
    let token = &batch.exports[0].handle;
    let handle = runtime
        .resolve(token, LanguageRight::Construct)
        .expect("construct authority");
    let installed = runtime
        .service
        .table()
        .authorize(&handle, LanguageRight::Construct)
        .expect("installed language");
    let core = installed.core();
    assert!(
        !core
            .categories
            .iter()
            .find(|category| category.name == "Nat")
            .expect("Nat category")
            .admits_variables
    );
    let term = |label: &str, fields| {
        let production = core
            .productions
            .iter()
            .find(|production| production.label == label)
            .expect("declared constructor");
        DynamicValue::Term(Box::new(DynamicTerm {
            category: production.result,
            constructor: production.constructor,
            fields,
            span: SourceSpan::default(),
        }))
    };
    let owner = grammar_fingerprint_label(handle.fingerprint());
    for (lower, upper, expected) in
        [(0, 2, Some(true)), (2, 2, Some(false)), (-1, 2, None), (0, -1, None)]
    {
        let pattern = term(
            "PRepeat",
            vec![
                term("PLiteral", vec![DynamicValue::Text("a".into())]),
                DynamicValue::Integer(lower),
                DynamicValue::Integer(upper),
            ],
        );
        let ground = dynamic_syntax_to_ground_term(&pattern, core, &BTreeMap::new())
            .expect("structural pattern reflection");
        let fill = mettail_rholang_codegen::reflect_ground_term_par(&ground, &owner);
        let input = runtime
            .construct_template(
                token,
                &[
                    RuntimeTemplatePiece::Text("nullable(".into()),
                    RuntimeTemplatePiece::Hole(0),
                    RuntimeTemplatePiece::Text(")".into()),
                ],
                &[NamedRuntimeTemplateHole {
                    id: 0,
                    name: "pattern".into(),
                    category: Some("Pattern".into()),
                }],
                Some("Computation"),
                &BTreeMap::from([("pattern".into(), fill)]),
            )
            .expect("whole Pattern hole is authorized independently of guest variables");
        let report = runtime.execute_semantic(
            SemanticServiceRequest {
                handle: token,
                operation: SemanticOperation::Reduce("nullable"),
                input: &input,
                limits: SemanticServiceLimits::default(),
            },
            || false,
        );
        match expected {
            Some(value) => {
                let outputs = report.outcome.expect("nonnegative bounds complete");
                assert_eq!(outputs.len(), 1);
                assert_eq!(
                    outputs[0].term.cmp(&computation(
                        &runtime,
                        token,
                        if value {
                            "doneBool(yes)"
                        } else {
                            "doneBool(no)"
                        }
                    )),
                    std::cmp::Ordering::Equal
                );
            },
            None => assert!(
                matches!(
                    report.outcome,
                    Err(InstalledSemanticError::Refuted(
                        mettail_dovetail_runtime::SemanticMatchRefutation::StuckNonterminal
                    ))
                ),
                "negative bounds must not fabricate a Boolean: {:?}",
                report.outcome
            ),
        }
        eprintln!("repeat bounds ({lower},{upper}): result/refusal verified");
    }
}
