// Checked comparison and hash oracles for the declared map `![HashMap<Key, Value>] as Map`,
// whose key and value categories differ.
//
// This file is not a module of any crate. The library test module
// `macros/tests/support/declared_map_consumers.rs` parses it with `syn` and splices its items
// after the code that the generators emit for the `DeclaredMapConsumers` language. That emitted
// prelude supplies every name used here: the categories `Key`, `Value`, `Boxed` and `Map`, the
// constructor helper `map_variable`, `Arc`, `Hash`, `Hasher`, the `mettail_runtime` items and the
// proptest prelude. Write only items and `//` or `///` comments: an inner attribute or a `//!`
// comment would land in the middle of the emitted file, which then fails to parse.
//
// The oracles moved here from `generated_declared_map_checked_operations_preserve_refusal` in
// `macros/tests/support/declared_map_categories.rs`, because `language!` emits neither
// `CheckedIterativeComparison` nor `CheckedIterativeHash` for a generated language. The checked
// copy oracle and the source iteration oracle remain in that file.
// `scripts/verify-declared-map-consumers.sh` compiles and runs the emitted file.

/// The exact declared factors: the key category differs from the value category.
type Pairs = HashMapLit<Key, Value>;

/// One generated pair, wrapped `depth` times. Each level nests the pair in a native map literal
/// under `Key::KeyNested` and in an authored map field under `Value::ValueEntries`.
fn nested_pair(key: bool, value: bool, depth: usize) -> (Key, Value) {
    let mut pair = (
        match key {
            true => Key::K1,
            false => Key::K0,
        },
        match value {
            true => Value::V1,
            false => Value::V0,
        },
    );
    for _ in 0..depth {
        let inner: Pairs = [pair].into_iter().collect();
        pair = (Key::KeyNested(Arc::new(Map::MapLit(inner.clone()))), Value::ValueEntries(inner));
    }
    pair
}

/// The generated entries in insertion order. A later entry replaces the value of an equal key.
fn pairs(entries: &[(bool, bool)], depth: usize) -> Pairs {
    entries
        .iter()
        .map(|&(key, value)| nested_pair(key, value, depth))
        .collect()
}

/// One pair whose key and value each hold the free `variable` in a nested `Map` child.
fn variable_pairs(variable: &FreeVar<String>) -> Pairs {
    let key = Key::KeyNested(Arc::new(map_variable(OrdVar(Var::Free(variable.clone())))));
    let value = Value::ValueNested(Arc::new(map_variable(OrdVar(Var::Free(variable.clone())))));
    [(key, value)].into_iter().collect()
}

/// The same pairs after `variable` is closed at the outermost scope. `moniker` closes each exact
/// key factor and value factor; no generated checked operation takes part.
fn closed_pairs(open: &Pairs, variable: &FreeVar<String>) -> Pairs {
    let binders = vec![Binder(variable.clone())];
    let state = moniker::ScopeState::new();
    open.iter()
        .map(|(key, value)| {
            let (mut key, mut value) = (key.clone(), value.clone());
            key.close_term(state, &binders);
            value.close_term(state, &binders);
            (key, value)
        })
        .collect()
}

fn binding_refusal(error: BindingFailure<usize>) -> usize {
    match error {
        BindingFailure::Reservation(stop) => stop,
        other => panic!("unexpected binding refusal: {other:?}"),
    }
}

fn comparison_refusal(error: NativeComparisonFailure<usize>) -> usize {
    match error {
        NativeComparisonFailure::Admission(error) => binding_refusal(error),
        other => panic!("unexpected comparison refusal: {other:?}"),
    }
}

fn hash_refusal(error: KeyHashFailure<usize>) -> usize {
    match error {
        KeyHashFailure::Admission(error) => binding_refusal(error),
        other => panic!("unexpected hash refusal: {other:?}"),
    }
}

/// The refusal-prefix oracle.
///
/// The reference run grants every reservation, must return `expected`, and records its
/// `(work, units)` charges. Then one run per recorded reservation refuses exactly that
/// reservation. Each refused run must return its own refusal marker and must have observed
/// exactly the reference charges up to and including the refused one.
fn checked_outcomes<T: Eq + std::fmt::Debug>(
    expected: T,
    mut run: impl FnMut(&mut dyn FnMut(usize, usize) -> Result<(), usize>) -> Result<T, usize>,
) {
    let mut trace = Vec::new();
    let actual = run(&mut |work, units| {
        trace.push((work, units));
        Ok(())
    })
    .expect("a run whose reservations are all granted completes");
    assert_eq!(actual, expected);
    assert!(!trace.is_empty(), "every checked operation reserves at least once");
    for stop in 1..=trace.len() {
        let mut observed = Vec::with_capacity(stop);
        let result = run(&mut |work, units| {
            observed.push((work, units));
            match observed.len() == stop {
                true => Err(stop),
                false => Ok(()),
            }
        });
        assert_eq!(result, Err(stop));
        assert_eq!(observed, trace[..stop]);
    }
}

/// Checked equality and ordering of `source` against `other`, and the checked hash of `source`,
/// each against the ordinary generated operation and each under the refusal-prefix oracle.
fn assert_checked_comparison_and_hash<T>(source: &T, other: &T)
where
    T: CheckedIterativeComparison + CheckedIterativeHash,
{
    checked_outcomes(source == other, |reserve| {
        source
            .try_eq_iterative(other, &mut |work, units| reserve(work, units))
            .map_err(comparison_refusal)
    });
    checked_outcomes(source.cmp(other), |reserve| {
        source
            .try_cmp_iterative(other, &mut |work, units| reserve(work, units))
            .map_err(comparison_refusal)
    });
    let mut ordinary = CheckedFxHasher::default();
    source.hash(&mut ordinary);
    checked_outcomes(ordinary.finish(), |reserve| {
        let mut checked = CheckedFxHasher::default();
        source
            .try_hash_iterative(&mut checked, &mut |work, units| reserve(work, units))
            .map_err(hash_refusal)?;
        Ok(checked.finish())
    });
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    // The native literal `Map::MapLit` and the authored field `Boxed::Authored`, each against a
    // copy whose `K0` entry is `V1`. That copy equals the source only when the source already
    // maps `K0` to `V1`, so both the equal and the unequal results occur.
    #[test]
    fn declared_map_checked_comparison_and_hash_preserve_refusal(
        entries in proptest::collection::vec((any::<bool>(), any::<bool>()), 0..4),
        depth in 0usize..2,
    ) {
        prop_assert!(mettail_runtime::CHECKED_NATIVE_COMPARISON_PROFILE_AVAILABLE);
        prop_assert!(mettail_runtime::CHECKED_FX_PROFILE_AVAILABLE);
        let source = pairs(&entries, depth);
        let mut changed = source.clone();
        changed.insert(Key::K0, Value::V1);
        let native = Map::MapLit(source.clone());
        let other_native = Map::MapLit(changed.clone());
        assert_checked_comparison_and_hash(&native, &other_native);
        let authored = Boxed::Authored(source);
        let other_authored = Boxed::Authored(changed);
        assert_checked_comparison_and_hash(&authored, &other_authored);
    }

    // The operands of the checked Close and Open copies: a term with a free variable under both
    // factors, and the same term after that variable is closed. The checked copy oracle itself
    // remains in `declared_map_categories.rs`.
    #[test]
    fn declared_map_free_and_closed_variables_checked_comparison_and_hash_preserve_refusal(
        entries in proptest::collection::vec((any::<bool>(), any::<bool>()), 0..4),
        depth in 0usize..2,
    ) {
        prop_assert!(mettail_runtime::CHECKED_NATIVE_COMPARISON_PROFILE_AVAILABLE);
        prop_assert!(mettail_runtime::CHECKED_FX_PROFILE_AVAILABLE);
        let authored = Boxed::Authored(pairs(&entries, depth));
        let variable: FreeVar<String> = FreeVar::fresh_named("checked-map");
        let open_pairs = variable_pairs(&variable);
        let closed = Boxed::Authored(closed_pairs(&open_pairs, &variable));
        let variables = Boxed::Authored(open_pairs);
        prop_assert_ne!(&closed, &variables, "closing binds the variable under both factors");
        assert_checked_comparison_and_hash(&variables, &authored);
        assert_checked_comparison_and_hash(&closed, &authored);
    }

    // The homogeneous control `HashMap(Key, Key)`, compared with itself.
    #[test]
    fn homogeneous_declared_map_checked_comparison_and_hash_preserve_refusal(
        entries in proptest::collection::vec((any::<bool>(), any::<bool>()), 0..4),
        depth in 0usize..2,
    ) {
        prop_assert!(mettail_runtime::CHECKED_NATIVE_COMPARISON_PROFILE_AVAILABLE);
        prop_assert!(mettail_runtime::CHECKED_FX_PROFILE_AVAILABLE);
        let source = pairs(&entries, depth);
        let homogeneous: HashMapLit<Key, Key> = source
            .iter()
            .map(|(key, _)| (key.clone(), key.clone()))
            .collect();
        let same = Boxed::Homogeneous(homogeneous);
        assert_checked_comparison_and_hash(&same, &same);
    }
}
