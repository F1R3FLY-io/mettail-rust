fn compact(value: &impl std::fmt::Display) -> String {
    value
        .to_string()
        .chars()
        .filter(|c| !c.is_whitespace())
        .collect()
}
fn single<T>(name: &str, body: T) -> Scope<Binder<String>, Arc<T>> {
    Scope::from_parts_unsafe(Binder(FreeVar::fresh_named(name.to_owned())), Arc::new(body))
}
fn multiple<T>(count: usize, body: T) -> Scope<Vec<Binder<String>>, Arc<T>> {
    Scope::from_parts_unsafe(
        (0..count)
            .map(|index| Binder(FreeVar::fresh_named(format!("y{index}"))))
            .collect(),
        Arc::new(body),
    )
}
proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]
    #[test]
    fn activated_surface_keeps_permutations_repeats_and_capture_identity(a in "[a-z]{1,8}", b in "[a-z]{1,8}") {
        let term = || Arc::new(Term::T(a.clone()));
        let name = || Arc::new(Name::N(b.clone()));
        prop_assert_eq!(compact(&Case::Pair(name(), term())), format!("pair({b},{a})"));
        prop_assert_eq!(compact(&Case::Repeated(term(), Arc::new(Term::T(b.clone())))), format!("repeat({a},{b})"));
        prop_assert_eq!(compact(&Case::Collision(b.clone(), term())), format!("capture({b},{a})"));
    }
    #[test]
    fn activated_scope_display_uses_each_physical_body(a in "[a-z]{1,8}", b in "[a-z]{1,8}", c in "[a-z]{1,8}", arity in 0usize..6) {
        let value = Case::Scopes(single("x", Term::T(a.clone())), single("z", Name::N(c.clone())), multiple(arity, Term::T(b.clone())));
        let names = (0..arity).map(|index| format!("y{index}")).collect::<Vec<_>>().join(",");
        prop_assert_eq!(compact(&value), format!("scopes(x:{a},z:{c},{names}:{b})"));
        let Case::Scopes(first, third, selected) = &value else { unreachable!() };
        prop_assert_eq!(first.inner().unsafe_body.as_ref(), &Term::T(a));
        prop_assert_eq!(third.inner().unsafe_body.as_ref(), &Name::N(c));
        prop_assert_eq!(selected.inner().unsafe_body.as_ref(), &Term::T(b));
        prop_assert_eq!(selected.inner().unsafe_pattern.len(), arity);
    }
    #[test]
    fn activated_optional_scopes_preserve_presence_and_empty_binders(first in any::<bool>(), second in any::<bool>(), arity in 0usize..6) {
        let value = Case::Optional(first.then(|| single("x", Term::T("a".to_owned()))),
            second.then(|| multiple(arity, Term::T("b".to_owned()))), Arc::new(Term::T("t".to_owned())));
        let names = (0..arity).map(|index| format!("y{index}")).collect::<Vec<_>>().join(",");
        prop_assert_eq!(compact(&value), format!("optional{}{}(t)",
            if first { "(x:a)" } else { "" }, if second { format!("[{names}:b]") } else { String::new() }));
    }
    #[test]
    fn activated_nested_optional_capture_keeps_independent_presence(outer in any::<bool>(), inner in any::<bool>(), text in "[a-z]{1,8}") {
        let value = Case::Nested(outer.then(|| text.clone()), (outer && inner).then(|| single("x", Term::T("a".to_owned()))));
        prop_assert_eq!(compact(&value), if outer { format!("nested{{{text}{}}}", if inner { "(x:a)" } else { "" }) } else { "nested".to_owned() });
    }
    #[test]
    fn activated_native_eval_uses_storage_order_and_optional_values(a in -100i64..100, b in -100i64..100, text in "[a-z]{1,8}", present in any::<bool>()) {
        let value = native::Scalar::Combine(text.clone(), Arc::new(native::scalar(b)), Arc::new(native::scalar(a)), single("x", native::scalar(999)));
        prop_assert_eq!(value.try_eval(), Some(a * 100 + b + text.len() as i64));
        let optional = native::Scalar::Optional(present.then(|| text.clone()), present.then(|| Arc::new(native::scalar(a))));
        prop_assert_eq!(optional.try_eval(), Some(if present { a + text.len() as i64 } else { 0 }));
    }
    #[test]
    fn activated_scope_storage_preserves_outer_depth_and_free_identity(depth in 0u32..16, index in 0u32..8, free in any::<bool>()) {
        let identity = FreeVar::fresh_named("outer".to_owned());
        let original = if free { OrdVar(Var::Free(identity.clone())) } else {
            OrdVar(Var::Bound(BoundVar { scope: moniker::ScopeOffset(depth), binder: moniker::BinderIndex(index), pretty_name: Some("outer".to_owned()) }))
        };
        let value = Case::Scopes(single("x", variable(original.clone())), single("z", Name::N("name".to_owned())), multiple(0, variable(original.clone())));
        let Case::Scopes(first, _, selected) = &value else { unreachable!() };
        prop_assert_eq!(first.inner().unsafe_body.as_ref(), &variable(original.clone()));
        prop_assert_eq!(selected.inner().unsafe_body.as_ref(), &variable(original));
    }
    #[test]
    fn activated_optional_guest_and_guard_render_exact_payload(present in any::<bool>(), body in "[a-z]{1,8}") {
        let mut guest = mettail_runtime::FltNode::new("selector".to_owned(), "Category".to_owned(), body.clone(), vec![], 0).unwrap();
        guest = mettail_runtime::FltNode::from_structural_parts("selector".to_owned(), "Category".to_owned(),
            "<".to_owned(), body.clone(), vec![], guest.pieces, ">".to_owned(), 0).unwrap();
        let value = Case::Guest(present.then(|| Arc::new(guest)), present.then_some(mettail_runtime::BehavioralPred::Top));
        prop_assert_eq!(compact(&value), if present { format!("guest(<{body}>,true())") } else { "guest".to_owned() });
    }

    #[test]
    fn activated_operand_precedence_follows_occurrences(a in "[a-z]{1,8}", b in "[a-z]{1,8}", c in "[a-z]{1,8}") {
        let repeated = |text: &String| Arc::new(RepeatedExpr::RepeatedAtom(text.clone()));
        let repeated_pair = || Arc::new(RepeatedExpr::RepeatedMinus(repeated(&b), repeated(&c)));
        prop_assert_eq!(RepeatedExpr::RepeatedMinus(repeated(&a), repeated_pair()).to_string(), format!("{a} - ({b} - {c})"));
        prop_assert_eq!(RepeatedExpr::RepeatedMinus(repeated_pair(), repeated(&a)).to_string(), format!("{b} - {c} - {a}"));
        let reordered = |text: &String| Arc::new(ReorderedExpr::ReorderedAtom(text.clone()));
        let reordered_pair = || Arc::new(ReorderedExpr::ReorderedMinus(reordered(&b), reordered(&c)));
        prop_assert_eq!(ReorderedExpr::ReorderedMinus(reordered(&a), reordered_pair()).to_string(), format!("{a} - ({b} - {c})"));
        prop_assert_eq!(ReorderedExpr::ReorderedMinus(reordered_pair(), reordered(&a)).to_string(), format!("{b} - {c} - {a}"));
    }
    #[test]
    fn activated_exact_capture_and_binder_spacing(a in "[a-z]{1,8}", b in "[a-z]{1,8}", arity in 0usize..6) {
        prop_assert_eq!(Case::Captures(a.clone(), b.clone()).to_string(), format!("captures({a} , {b})"));
        let value = Case::Trailing(multiple(arity, Term::T(a.clone())));
        let suffix = if arity == 0 { String::new() } else {
            format!(",{}", (0..arity).map(|index| format!("y{index}")).collect::<Vec<_>>().join(" , "))
        };
        prop_assert_eq!(value.to_string(), format!("trailing {a}{suffix}"));
    }

    #[test]
    fn activated_binder_substitution_retains_opaque_payloads(text in "[a-z]{1,8}", present in any::<bool>(), arity in 0usize..6, replacement in -100i64..100) {
        let identity = FreeVar::fresh_named("free".to_owned());
        let body = || native::variable(OrdVar(Var::Free(identity.clone())));
        let result = native::scalar(replacement);
        let token = present.then(|| text.clone());
        let single_value = native::Scalar::OptionalSingle(token.clone(), single("x", body())).substitute(&identity, &result);
        let native::Scalar::OptionalSingle(actual, scope) = &single_value else { unreachable!() };
        prop_assert_eq!(actual, &token);
        prop_assert_eq!(scope.inner().unsafe_body.as_ref(), &result);
        let multiple_value = native::Scalar::OptionalMultiple(token.clone(), multiple(arity, body())).substitute(&identity, &result);
        let native::Scalar::OptionalMultiple(actual, scope) = &multiple_value else { unreachable!() };
        prop_assert_eq!(actual, &token);
        prop_assert_eq!(scope.inner().unsafe_body.as_ref(), &result);
        prop_assert_eq!(scope.inner().unsafe_pattern.len(), arity);
        let guest = present.then(|| Arc::new(mettail_runtime::FltNode::new("selector".to_owned(), "Category".to_owned(), text.clone(), vec![], 0).unwrap()));
        let single_value = native::Scalar::GuestSingle(guest.clone(), single("x", body())).substitute(&identity, &result);
        let native::Scalar::GuestSingle(actual, scope) = &single_value else { unreachable!() };
        prop_assert_eq!(actual.as_ref().map(|value| &value.body_src), guest.as_ref().map(|value| &value.body_src));
        if let (Some(actual), Some(expected)) = (&actual, &guest) { prop_assert!(Arc::ptr_eq(actual, expected)); }
        prop_assert_eq!(scope.inner().unsafe_body.as_ref(), &result);
        let multiple_value = native::Scalar::GuestMultiple(guest.clone(), multiple(arity, body())).substitute(&identity, &result);
        let native::Scalar::GuestMultiple(actual, scope) = &multiple_value else { unreachable!() };
        prop_assert_eq!(actual.as_ref().map(|value| &value.body_src), guest.as_ref().map(|value| &value.body_src));
        if let (Some(actual), Some(expected)) = (&actual, &guest) { prop_assert!(Arc::ptr_eq(actual, expected)); }
        prop_assert_eq!(scope.inner().unsafe_body.as_ref(), &result);
        prop_assert_eq!(scope.inner().unsafe_pattern.len(), arity);
    }
    #[test]
    fn activated_environment_cast_skips_repeated_and_capture_fields(name in "[a-z]{1,8}", value in "[a-z]{1,8}") {
        let mut env = ScopeActivationEnv::new();
        env.term.0.insert(name.clone(), Term::T(value.clone()));
        let result = case_variable(OrdVar(Var::Free(FreeVar::fresh_named(name)))).substitute_env_no_normalize(&env);
        let Case::Single(actual) = &result else { panic!("environment cast selected a multi-field constructor") };
        prop_assert_eq!(actual.as_ref(), &Term::T(value));
    }

}

fn free_term(name: &str) -> Term {
    variable(OrdVar(Var::Free(FreeVar::fresh_named(name.to_owned()))))
}
fn free_name(name: &str) -> Name {
    name_variable(OrdVar(Var::Free(FreeVar::fresh_named(name.to_owned()))))
}
fn collected_term_names(term: &Term) -> Vec<(String, mettail_runtime::TermType)> {
    let mut result = Vec::new();
    ScopeActivationLanguage::collect_all_term_vars(
        term,
        term,
        &mut result,
        &mut std::collections::HashSet::new(),
    );
    result
        .into_iter()
        .map(|entry| (entry.name, entry.ty))
        .collect()
}
proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]
    #[test]
    fn physical_inference_preserves_categories_occurrences_and_capture_siblings(suffix in "[a-z]{1,8}") {
        let left = format!("left{suffix}");
        let right = format!("right{suffix}");
        let pair = Case::Pair(Arc::new(free_name(&left)), Arc::new(free_term(&right)));
        for (name, expected) in [(&left, VarCategory::Name), (&right, VarCategory::Term)] {
            prop_assert_eq!(pair.infer_var_category(name), Some(expected));
            prop_assert_eq!(pair.infer_var_type(name), Some(InferredType::Base(expected)));
        }
        let repeated = Case::Repeated(Arc::new(free_term(&left)), Arc::new(free_term(&right)));
        for name in [&left, &right] {
            prop_assert_eq!(repeated.infer_var_category(name), Some(VarCategory::Term));
            prop_assert_eq!(repeated.infer_var_type(name), Some(InferredType::Base(VarCategory::Term)));
        }
        let captured = Case::Collision(left.clone(), Arc::new(free_term(&right)));
        prop_assert_eq!(captured.infer_var_category(&right), Some(VarCategory::Term));
        prop_assert_eq!(captured.infer_var_type(&right), Some(InferredType::Base(VarCategory::Term)));
        prop_assert_eq!(captured.infer_var_type(&left), None);
        let same = Case::Pair(Arc::new(free_name(&left)), Arc::new(free_term(&left)));
        prop_assert_eq!(same.infer_var_category(&left), Some(VarCategory::Name));
        prop_assert_eq!(same.infer_var_type(&left), Some(InferredType::Base(VarCategory::Name)));
    }
    #[test]
    fn physical_inference_observes_each_present_scope_body(first in any::<bool>(), second in any::<bool>(), arity in 0usize..5) {
        let optional = Case::Optional(first.then(|| single("x", free_term("first"))),
            second.then(|| multiple(arity, free_term("second"))), Arc::new(free_term("tail")));
        for (name, present) in [("first", first), ("second", second), ("tail", true)] {
            prop_assert_eq!(optional.infer_var_category(name), present.then_some(VarCategory::Term));
            prop_assert_eq!(optional.infer_var_type(name), present.then_some(InferredType::Base(VarCategory::Term)));
        }
        let required = Case::Scopes(single("x", free_term("first")), single("z", free_name("foreign")), multiple(arity, free_term("second")));
        for (name, category) in [("first", VarCategory::Term), ("foreign", VarCategory::Name), ("second", VarCategory::Term)] {
            prop_assert_eq!(required.infer_var_category(name), Some(category));
            prop_assert_eq!(required.infer_var_type(name), Some(InferredType::Base(category)));
        }
        let nested = Case::Nested(Some("text".to_owned()), first.then(|| single("x", free_term("nested"))));
        prop_assert_eq!(nested.infer_var_category("nested"), first.then_some(VarCategory::Term));
        prop_assert_eq!(nested.infer_var_type("nested"), first.then_some(InferredType::Base(VarCategory::Term)));
    }
    #[test]
    fn physical_collection_keeps_capture_scope_presence_and_first_seen_order(present in any::<bool>(), arity in 0usize..5, duplicate in any::<bool>()) {
        let tail = if duplicate { "first" } else { "tail" };
        let value = Term::TermScopes("opaque".to_owned(), present.then(|| multiple(arity, free_term("many"))),
            Arc::new(free_term(tail)), single("x", free_term("first")));
        let mut expected = Vec::new();
        if present {
            expected.extend((0..arity).map(|i| (format!("y{i}"), mettail_runtime::TermType::Base("Name".to_owned()))));
            expected.push(("many".to_owned(), mettail_runtime::TermType::Base("Term".to_owned())));
        }
        expected.push((tail.to_owned(), mettail_runtime::TermType::Base("Term".to_owned())));
        expected.push(("x".to_owned(), mettail_runtime::TermType::Base("Name".to_owned())));
        if !duplicate { expected.push(("first".to_owned(), mettail_runtime::TermType::Base("Term".to_owned()))); }
        prop_assert_eq!(collected_term_names(&value), expected);
        let repeated = Term::TermRepeat(Arc::new(free_term("first")), Arc::new(free_term(tail)));
        let mut expected = vec![("first".to_owned(), mettail_runtime::TermType::Base("Term".to_owned()))];
        if !duplicate { expected.push((tail.to_owned(), mettail_runtime::TermType::Base("Term".to_owned()))); }
        prop_assert_eq!(collected_term_names(&repeated), expected);
        let foreign = Case::Pair(Arc::new(free_name("foreign")), Arc::new(free_term("other")));
        let mut result = Vec::new();
        ScopeActivationLanguage::collect_all_case_vars(&foreign, &foreign, &mut result, &mut std::collections::HashSet::new());
        prop_assert!(result.is_empty());
    }
    #[test]
    fn indexed_matching_keeps_occurrence_bindings_in_both_field_orders(first in "[a-z]{1,8}", second in "[a-z]{1,8}", present in any::<bool>()) {
        let ground = Case::Optional(present.then(|| single("g", Term::T(first.clone()))), None, Arc::new(Term::T(second.clone())));
        let pattern = Case::Optional(present.then(|| single("p", free_term("same"))), None, Arc::new(free_term("same")));
        let matched = ground.match_pattern(&pattern).unwrap();
        let mut expected = Vec::new();
        if present { expected.push(("same".to_owned(), Term::T(first.clone()))); }
        expected.push(("same".to_owned(), Term::T(second.clone())));
        prop_assert_eq!(&matched.term_bindings, &expected);
        prop_assert_eq!(matched.get_term("same"), Some(&expected[0].1));
        let ground = Case::OptionalAfter(Arc::new(Term::T(second.clone())), present.then(|| single("g", Term::T(first.clone()))));
        let pattern = Case::OptionalAfter(Arc::new(free_term("same")), present.then(|| single("p", free_term("same"))));
        let matched = ground.match_pattern(&pattern).unwrap();
        let mut expected = vec![("same".to_owned(), Term::T(second))];
        if present { expected.push(("same".to_owned(), Term::T(first))); }
        prop_assert_eq!(&matched.term_bindings, &expected);
        prop_assert_eq!(matched.get_term("same"), Some(&expected[0].1));
    }
    #[test]
    fn indexed_matching_preserves_optional_and_multiple_scope_refusals(ground_present in any::<bool>(), pattern_present in any::<bool>(), ground_arity in 0usize..5, pattern_arity in 0usize..5, equal_body in any::<bool>()) {
        let ground = Case::Optional(None, ground_present.then(|| multiple(ground_arity, Term::T("a".to_owned()))), Arc::new(Term::T("tail".to_owned())));
        let pattern = Case::Optional(None, pattern_present.then(|| multiple(pattern_arity, Term::T(if equal_body { "a" } else { "b" }.to_owned()))), Arc::new(Term::T("tail".to_owned())));
        prop_assert_eq!(ground.match_pattern(&pattern).is_some(), ground_present == pattern_present && (!ground_present || (ground_arity == pattern_arity && equal_body)));
        let ground_single = Case::OptionalAfter(Arc::new(Term::T("tail".to_owned())), ground_present.then(|| single("g", Term::T("a".to_owned()))));
        let pattern_single = Case::OptionalAfter(Arc::new(Term::T("tail".to_owned())), pattern_present.then(|| single("p", Term::T(if equal_body { "a" } else { "b" }.to_owned()))));
        prop_assert_eq!(ground_single.match_pattern(&pattern_single).is_some(), ground_present == pattern_present && (!ground_present || equal_body));
        let required = Case::Scopes(single("g", Term::T("a".to_owned())), single("z", Name::N("name".to_owned())), multiple(ground_arity, Term::T("b".to_owned())));
        let pattern = Case::Scopes(single("p", free_term("same")), single("different", free_name("name")), multiple(pattern_arity, free_term("same")));
        let matched = required.match_pattern(&pattern);
        prop_assert_eq!(matched.is_some(), ground_arity == pattern_arity);
        if let Some(bindings) = matched {
            prop_assert_eq!(bindings.term_bindings, vec![("same".to_owned(), Term::T("a".to_owned())), ("same".to_owned(), Term::T("b".to_owned()))]);
            prop_assert_eq!(bindings.name_bindings, vec![("name".to_owned(), Name::N("name".to_owned()))]);
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]
    #[test]
    fn physical_exhaustive_generation_retains_occurrences_categories_and_optional_positions(suffix in "[a-z]{1,4}") {
        let vars = vec![format!("left{suffix}"), format!("right{suffix}")];
        let leaves = GenerationContext::new(vars.clone(), 0, 1).generate_all();
        let values = Case::generate_terms(&vars, 1, 1);
        let term_leaves = &leaves.term_by_depth[&0];
        let name_leaves = &leaves.name_by_depth[&0];
        let mut repeated = std::collections::HashSet::new();
        let mut pairs = std::collections::HashSet::new();
        let mut interleaved = 0;
        let mut scopes = 0;
        for value in &values {
            match &value {
                Case::Repeated(left, right) => {
                    prop_assert!(term_leaves.contains(left.as_ref()) && term_leaves.contains(right.as_ref()));
                    repeated.insert((left.clone(), right.clone()));
                },
                Case::Pair(name, term) => {
                    prop_assert!(name_leaves.contains(name.as_ref()) && term_leaves.contains(term.as_ref()));
                    pairs.insert((name.clone(), term.clone()));
                },
                Case::Interleaved(name, token, absent, term) => {
                    prop_assert!(name_leaves.contains(name.as_ref()) && term_leaves.contains(term.as_ref()));
                    prop_assert!(!token.is_empty() && token.bytes().all(|byte| byte.is_ascii_lowercase()));
                    prop_assert!(absent.is_none());
                    interleaved += 1;
                },
                Case::Optional(first, second, _) => prop_assert!(first.is_none() && second.is_none()),
                Case::OptionalAfter(_, absent) => prop_assert!(absent.is_none()),
                Case::Nested(capture, scope) => prop_assert!(capture.is_none() && scope.is_none()),
                Case::Guest(body, guard) => prop_assert!(body.is_none() && guard.is_none()),
                Case::Scopes(first, third, selected) => {
                    prop_assert!(matches!(selected.inner().unsafe_pattern.len(), 1 | 2));
                    let first_body: &Term = first.inner().unsafe_body.as_ref();
                    let third_body: &Name = third.inner().unsafe_body.as_ref();
                    let selected_body: &Term = selected.inner().unsafe_body.as_ref();
                    prop_assert!(!first_body.to_string().is_empty());
                    prop_assert!(!third_body.to_string().is_empty());
                    prop_assert!(!selected_body.to_string().is_empty());
                    scopes += 1;
                },
                _ => {},
            }
        }
        prop_assert_eq!(repeated.len(), term_leaves.len() * term_leaves.len());
        prop_assert_eq!(pairs.len(), name_leaves.len() * term_leaves.len());
        prop_assert_eq!(interleaved, name_leaves.len() * term_leaves.len());
        prop_assert!(scopes > 0);
        let zero = Case::generate_terms(&vars, 0, 1);
        let mut identifiers = std::collections::HashSet::new();
        for value in &zero {
            if let Case::Identifiers(token, absent, first, second) = value {
                prop_assert!(absent.is_none());
                prop_assert!(!token.is_empty() && token.bytes().all(|byte| byte.is_ascii_lowercase()));
                prop_assert!(!first.is_empty() && !second.is_empty());
                identifiers.insert((first.clone(), second.clone()));
            }
        }
        prop_assert!(!identifiers.is_empty());
        let first: std::collections::HashSet<_> = identifiers.iter().map(|(value, _)| value).collect();
        prop_assert_eq!(identifiers.len(), first.len() * first.len());
    }

    #[test]
    fn physical_random_generation_preserves_sampling_presence_and_seed(seed in any::<u64>()) {
        let vars = vec!["left".to_owned(), "right".to_owned()];
        for offset in 0..128u64 {
            let current = seed.wrapping_add(offset);
            let value = Case::generate_random_at_depth_with_seed(&vars, 1, 1, current);
            prop_assert_eq!(&value, &Case::generate_random_at_depth_with_seed(&vars, 1, 1, current));
            match &value {
                Case::Interleaved(_, token, absent, _) => {
                    prop_assert!(absent.is_none());
                    prop_assert!(!token.is_empty() && token.bytes().all(|byte| byte.is_ascii_lowercase()));
                },
                Case::Scopes(_, _, multiple) => {
                    prop_assert!((1..=3).contains(&multiple.inner().unsafe_pattern.len()));
                },
                Case::Optional(first, second, _) => prop_assert!(first.is_none() && second.is_none()),
                Case::OptionalAfter(_, absent) => prop_assert!(absent.is_none()),
                _ => {},
            }
            let zero = Case::generate_random_at_depth_with_seed(&vars, 0, 1, current);
            if let Case::Identifiers(token, absent, first, second) = &zero {
                prop_assert!(absent.is_none());
                prop_assert!(!token.is_empty() && token.bytes().all(|byte| byte.is_ascii_lowercase()));
                prop_assert!(!first.is_empty() && !second.is_empty());
            }
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]
    #[test]
    fn scope_filter_keeps_presence_home_category_and_pattern_independence(present in any::<bool>(), arity in 0usize..5, binder in "[a-z]{1,8}") {
        let injected = || Term::NameAsTerm(Arc::new(Name::N("name".to_owned())));
        let plain = || Term::T("term".to_owned());
        prop_assert!(injected().is_uniformly_auto_injected());
        let optional = Term::TermMaybe(present.then(|| single(&binder, injected())), Arc::new(plain()));
        prop_assert_eq!(optional.is_uniformly_auto_injected(), present);
        let required = Term::TermScopes("tag".to_owned(), None, Arc::new(plain()), single(&binder, injected()));
        prop_assert!(required.is_uniformly_auto_injected());
        let multi = Term::TermScopes("tag".to_owned(), present.then(|| multiple(arity, injected())), Arc::new(plain()), single(&binder, plain()));
        prop_assert_eq!(multi.is_uniformly_auto_injected(), present);
        let renamed = Term::TermScopes("tag".to_owned(), present.then(|| multiple(arity, injected())), Arc::new(plain()), single("different", plain()));
        prop_assert_eq!(multi.is_uniformly_auto_injected(), renamed.is_uniformly_auto_injected());
        let foreign = Case::Scopes(single(&binder, injected()), single(&binder, Name::TermAsName(Arc::new(plain()))), multiple(arity, injected()));
        prop_assert!(!foreign.is_uniformly_auto_injected());
        let free = Term::NameAsTerm(Arc::new(free_name("free")));
        let nonground = Term::TermMaybe(Some(single(&binder, free)), Arc::new(plain()));
        prop_assert!(!nonground.is_uniformly_auto_injected());
    }

    #[test]
    fn opaque_prefix_drop_releases_scope_bodies_and_guest_payloads(text in "[a-z]{1,8}", arity in 0usize..5, present in any::<bool>()) {
        let body = Arc::new(Term::T(text.clone()));
        let weak = Arc::downgrade(&body);
        let scope = Scope::from_parts_unsafe(Binder(FreeVar::fresh_named("x".to_owned())), body);
        drop(Case::DropSingle(text.clone(), scope));
        prop_assert!(weak.upgrade().is_none());
        let body = Arc::new(Term::T(text.clone()));
        let weak = Arc::downgrade(&body);
        let binders = (0..arity).map(|i| Binder(FreeVar::fresh_named(format!("x{i}")))).collect();
        drop(Case::DropMultiple(text.clone(), Scope::from_parts_unsafe(binders, body)));
        prop_assert!(weak.upgrade().is_none());
        let guest = Arc::new(mettail_runtime::FltNode::new("selector".to_owned(), "Category".to_owned(), text, vec![], 0).unwrap());
        let weak = Arc::downgrade(&guest);
        let value = native::Scalar::GuestSingle(present.then(|| guest.clone()), single("x", native::scalar(1)));
        let other = native::Scalar::GuestMultiple(present.then(|| guest.clone()), multiple(arity, native::scalar(2)));
        drop(guest);
        prop_assert_eq!(weak.upgrade().is_some(), present);
        drop(value);
        prop_assert_eq!(weak.upgrade().is_some(), present);
        drop(other);
        prop_assert!(weak.upgrade().is_none());
    }
}
