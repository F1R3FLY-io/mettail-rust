#[derive(Default, Debug, PartialEq, Eq)]
struct Stream(Vec<u8>);
impl Hasher for Stream {
    fn finish(&self) -> u64 {
        panic!("exact stream comparison")
    }
    fn write(&mut self, bytes: &[u8]) {
        self.0.extend_from_slice(bytes);
    }
}
fn exact(value: &Case) -> Stream {
    let mut stream = Stream::default();
    value.hash(&mut stream);
    stream
}
fn semantic(value: &Case) -> Stream {
    let mut stream = Stream::default();
    value.semantic_hash(&mut stream);
    stream
}
fn pattern() -> Binder<String> {
    Binder(FreeVar::fresh_unnamed())
}
fn single(body: Term) -> Single {
    Scope::from_parts_unsafe(pattern(), Arc::new(body))
}
fn multiple(body: Term, arity: usize) -> Multiple {
    Scope::from_parts_unsafe((0..arity).map(|_| pattern()).collect(), Arc::new(body))
}
fn body(depth: usize, free: bool) -> Term {
    let leaf = if free {
        variable(OrdVar(Var::Free(FreeVar::fresh_named("free".to_owned()))))
    } else {
        Term::Z
    };
    (0..depth).fold(leaf, |term, _| Term::S(Arc::new(term)))
}
fn fields(a: bool, b: bool, arity: usize, term: &Term) -> Case {
    Case::Fields(
        a.then(|| single(term.clone())),
        Arc::new(term.clone()),
        b.then(|| multiple(term.clone(), arity)),
    )
}
fn rename_patterns(value: &Case) -> Case {
    let Case::Fields(a, term, b) = value else {
        panic!("field fixture")
    };
    Case::Fields(
        a.as_ref().map(|s| single((*s.inner().unsafe_body).clone())),
        term.clone(),
        b.as_ref()
            .map(|s| multiple((*s.inner().unsafe_body).clone(), s.inner().unsafe_pattern.len())),
    )
}
struct Trace(std::cell::RefCell<Vec<String>>);
impl SourceProfile for Trace {
    type Role = usize;
    fn fields(
        &self,
        constructor: SourceConstructor,
    ) -> Option<&'static [Option<fn(usize) -> usize>]> {
        self.0
            .borrow_mut()
            .push(constructor.constructor_name().to_owned());
        match constructor.constructor_name() {
            "Empty" | "Z" => Some(&[]),
            "S" | "Maybe" => Some(&[Some(|r| r + 1)]),
            "Fields" | "Prefix" | "MultiPrefix" => {
                Some(&[Some(|r| r + 1), Some(|r| r + 2), Some(|r| r + 3)])
            },
            _ => None,
        }
    }
}
proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]
    #[test]
    fn indexed_identity_and_normalization_preserve_exact_fields(a in any::<bool>(), b in any::<bool>(), arity in 0usize..6, depth in 0usize..12, free in any::<bool>()) {
        let value = fields(a, b, arity, &body(depth, free));
        let copy = value.clone();
        prop_assert_eq!(&value, &copy);
        prop_assert_eq!(value.cmp(&copy), std::cmp::Ordering::Equal);
        prop_assert_eq!(exact(&value), exact(&copy));
        prop_assert!(value.try_eq_iterative(&copy, &mut |_, _| Ok::<_, ()>(())).unwrap());
        prop_assert_eq!(value.try_cmp_iterative(&copy, &mut |_, _| Ok::<_, ()>(())).unwrap(), value.cmp(&copy));
        let mut checked = mettail_runtime::CheckedFxHasher::default();
        value.try_hash_iterative(&mut checked, &mut |_, _| Ok::<_, ()>(())).unwrap();
        let mut ordinary = mettail_runtime::CheckedFxHasher::default();
        value.hash(&mut ordinary);
        prop_assert_eq!(checked.finish(), ordinary.finish());
        let normalized = value.normalize();
        prop_assert_eq!(&normalized, &value);
        prop_assert_eq!(exact(&normalized), exact(&value));
    }
    #[test]
    fn indexed_semantic_identity_ignores_patterns_but_keeps_presence_and_arity(a in any::<bool>(), b in any::<bool>(), arity in 0usize..6, depth in 0usize..8) {
        let value = fields(a, b, arity, &body(depth, false));
        prop_assert_eq!(semantic(&value), semantic(&rename_patterns(&value)));
        prop_assert_ne!(semantic(&fields(false, false, 0, &Term::Z)), semantic(&fields(false, true, arity, &Term::Z)));
        prop_assert_ne!(semantic(&fields(false, true, arity, &Term::Z)), semantic(&fields(false, true, arity + 1, &Term::Z)));
    }
    #[test]
    fn indexed_observations_visit_only_present_bodies(a in any::<bool>(), b in any::<bool>(), arity in 0usize..6, depth in 0usize..8, free in any::<bool>()) {
        let value = fields(a, b, arity, &body(depth, free));
        prop_assert_eq!(value.term_depth(), depth as u32 + 1);
        prop_assert_eq!(value.is_ground(), !free);
        let Case::Fields(first, term, last) = &value else { unreachable!() };
        prop_assert_eq!(format!("{:?}", value), format!("Fields({:?}, {:?}, {:?})", first.as_ref().map(scope_debug), term, last.as_ref().map(scope_debug)));
        let absent = Case::Maybe(None);
        prop_assert_eq!(absent.term_depth(), 1);
        prop_assert!(absent.is_ground());
    }
    #[test]
    fn indexed_source_occurrences_follow_field_order(a in any::<bool>(), b in any::<bool>(), arity in 0usize..6) {
        let value = Case::Fields(a.then(|| single(Term::Z)), Arc::new(Term::S(Arc::new(Term::Z))), b.then(|| multiple(Term::S(Arc::new(Term::S(Arc::new(Term::Z)))), arity)));
        let trace = Trace(std::cell::RefCell::new(Vec::new()));
        value.try_check_source_profile(0, &trace, &mut |_, _| Ok::<_, ()>(())).unwrap();
        let mut expected = vec!["Fields".to_owned()];
        if a { expected.push("Z".to_owned()); }
        expected.extend(["S".to_owned(), "Z".to_owned()]);
        if b { expected.extend(["S".to_owned(), "S".to_owned(), "Z".to_owned()]); }
        prop_assert_eq!(trace.0.into_inner(), expected);
    }
    #[test]
    fn indexed_selected_scope_keeps_pattern_mode_and_prefix_order(a in any::<bool>(), b in any::<bool>(), arity in 0usize..6, depth in 0usize..8) {
        let first = a.then(|| single(body(depth, false)));
        let second = b.then(|| multiple(body(depth + 1, false), arity));
        let value = Case::Prefix(first.clone(), second.clone(), single(body(depth + 2, true)));
        prop_assert_eq!(value.normalize(), value);
        let value = Case::MultiPrefix(first, second, multiple(body(depth + 3, true), arity));
        prop_assert_eq!(value.normalize(), value);
    }
}
#[test]
fn indexed_source_refusal_does_not_visit_scope_body() {
    let value = Case::Maybe(Some(single(Term::Z)));
    let trace = Trace(std::cell::RefCell::new(Vec::new()));
    assert!(value
        .try_check_source_profile(0, &trace, &mut |_, _| Err::<(), _>(()))
        .is_err());
    assert!(trace.0.into_inner().is_empty());
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]
    #[test]
    fn indexed_scope_sequence_offsets_follow_expanded_prefix(a in any::<bool>(), length in 0usize..8) {
        let scope = a.then(|| single(body(2, false)));
        let sequence: Vec<_> = (0..length).map(|i| body(i, false)).collect();
        let value = Case::Sequence(scope.clone(), sequence.clone());
        prop_assert_eq!(value.normalize(), value);
        let value = Case::ScopeSequence(scope, sequence, single(body(3, true)));
        prop_assert_eq!(value.normalize(), value);
    }
}

fn bound_term(scope: u32, index: u32) -> Term {
    variable(OrdVar(Var::Bound(BoundVar {
        scope: moniker::ScopeOffset(scope),
        binder: moniker::BinderIndex(index),
        pretty_name: None,
    })))
}

struct ScopeDebug<'a, P>(&'a P, &'a Term);
impl<P: std::fmt::Debug> std::fmt::Debug for ScopeDebug<'_, P> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Scope")
            .field("pattern", self.0)
            .field("body", self.1)
            .finish()
    }
}
fn scope_debug<P>(scope: &Scope<P, Arc<Term>>) -> ScopeDebug<'_, P> {
    ScopeDebug(&scope.inner().unsafe_pattern, scope.inner().unsafe_body.as_ref())
}
