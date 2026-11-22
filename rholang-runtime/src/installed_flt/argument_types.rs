use super::InstalledFltBindingError as Error;
use mettail_grammar_core::{
    AuthoredNode, AuthoredRuleStore, AuthoredType, AuthoredTypeId, CollectionKind, LanguageCoreV1,
    TheorySemanticImageV1, TheorySortId, TheorySortKindImageV1, TheorySortKindV1,
};
use mettail_rholang_codegen::{DynamicReflectionError, ReflectedCodecBudget};

#[derive(Clone, Copy)]
struct TypeTask {
    ty: AuthoredTypeId,
    expected: TheorySortId,
    multiple: bool,
}

fn invalid(reason: &'static str) -> Error {
    Error::InconsistentBinding(reason)
}

fn push<C: FnMut() -> bool>(
    tasks: &mut Vec<TypeTask>,
    task: TypeTask,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), Error> {
    budget.charge(1, 9)?;
    tasks
        .try_reserve_exact(1)
        .map_err(|_| DynamicReflectionError::AllocationFailed)?;
    tasks.push(task);
    Ok(())
}

fn type_root<'a, C: FnMut() -> bool>(
    store: &'a AuthoredRuleStore,
    mut ty: AuthoredTypeId,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<&'a AuthoredType, Error> {
    loop {
        budget.charge(1, 0)?;
        match store.get(ty.0) {
            Some(AuthoredNode::Type(AuthoredType::Refined { base, .. })) => ty = *base,
            Some(AuthoredNode::Type(ty)) => return Ok(ty),
            _ => return Err(invalid("authored argument type handle")),
        }
    }
}

fn sort_kind<'a, C: FnMut() -> bool>(
    language: &LanguageCoreV1,
    image: &'a TheorySemanticImageV1,
    expected: TheorySortId,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<&'a TheorySortKindImageV1, Error> {
    budget.charge(1, 0)?;
    language
        .theory
        .sorts
        .get(expected.0 as usize)
        .ok_or_else(|| invalid("argument source sort"))?;
    budget.charge(1, 0)?;
    let sort = image
        .sorts
        .get(expected.0 as usize)
        .filter(|sort| sort.id == expected)
        .ok_or_else(|| invalid("argument image sort"))?;
    Ok(&sort.kind)
}

pub(super) fn check_argument_type<C: FnMut() -> bool>(
    language: &LanguageCoreV1,
    image: &TheorySemanticImageV1,
    store: &AuthoredRuleStore,
    ty: AuthoredTypeId,
    expected: TheorySortId,
    multiple: bool,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), Error> {
    let mut tasks = Vec::new();
    push(&mut tasks, TypeTask { ty, expected, multiple }, budget)?;
    while let Some(TypeTask { ty, expected, multiple }) = tasks.pop() {
        let ty = type_root(store, ty, budget)?;
        let kind = sort_kind(language, image, expected, budget)?;
        if multiple && !matches!(ty, AuthoredType::Arrow { .. }) {
            return Err(invalid("multiple parameter requires an authored Arrow"));
        }
        match ty {
            AuthoredType::Base(name) => {
                budget.charge(1, 0)?;
                let Some(AuthoredNode::Name(name)) = store.get(name.0) else {
                    return Err(invalid("authored argument type name"));
                };
                budget.charge(1, 0)?;
                let declared = &language.theory.sorts[expected.0 as usize].name;
                budget.charge(name.spelling.len().max(declared.len()), 0)?;
                if name.spelling != *declared {
                    return Err(invalid("argument nominal sort name"));
                }
            },
            AuthoredType::Arrow { domain, codomain } => {
                let TheorySortKindImageV1::Function {
                    domain: expected_domain,
                    codomain: expected_codomain,
                    multiple: expected_multiple,
                } = kind
                else {
                    return Err(invalid("argument Function sort"));
                };
                if multiple != *expected_multiple {
                    return Err(invalid("argument Function multiple flag"));
                }
                let domain = match type_root(store, *domain, budget)? {
                    AuthoredType::MultiBinder { inner } if multiple => *inner,
                    AuthoredType::MultiBinder { .. } => {
                        return Err(invalid(
                            "argument MultiBinder requires an explicit multiple scope",
                        ));
                    },
                    _ => *domain,
                };
                push(
                    &mut tasks,
                    TypeTask {
                        ty: *codomain,
                        expected: *expected_codomain,
                        multiple: false,
                    },
                    budget,
                )?;
                push(
                    &mut tasks,
                    TypeTask {
                        ty: domain,
                        expected: *expected_domain,
                        multiple: false,
                    },
                    budget,
                )?;
            },
            AuthoredType::Collection { kind: authored_kind, element } => {
                let TheorySortKindImageV1::Collection { kind, key: None, element: expected } = kind
                else {
                    return Err(invalid("argument collection sort"));
                };
                if authored_kind != kind
                    || !matches!(
                        kind,
                        CollectionKind::List | CollectionKind::Bag | CollectionKind::Set
                    )
                {
                    return Err(invalid("argument collection kind"));
                }
                push(
                    &mut tasks,
                    TypeTask {
                        ty: *element,
                        expected: *expected,
                        multiple: false,
                    },
                    budget,
                )?;
            },
            AuthoredType::Map { key, value } | AuthoredType::KeyedPathMap { key, value } => {
                let authored_kind = if matches!(ty, AuthoredType::Map { .. }) {
                    CollectionKind::Map
                } else {
                    CollectionKind::PathMap
                };
                let TheorySortKindImageV1::Collection { kind, key: Some(expected_key), element } =
                    kind
                else {
                    return Err(invalid("argument keyed collection sort"));
                };
                if authored_kind != *kind {
                    return Err(invalid("argument keyed collection kind"));
                }
                let TheorySortKindImageV1::Product { factors } =
                    sort_kind(language, image, *element, budget)?
                else {
                    return Err(invalid("argument keyed collection product"));
                };
                budget.charge(2, 0)?;
                let [product_key, expected_value] = factors.as_slice() else {
                    return Err(invalid("argument keyed collection product arity"));
                };
                if product_key != expected_key {
                    return Err(invalid("argument keyed collection product key"));
                }
                push(
                    &mut tasks,
                    TypeTask {
                        ty: *value,
                        expected: *expected_value,
                        multiple: false,
                    },
                    budget,
                )?;
                push(
                    &mut tasks,
                    TypeTask {
                        ty: *key,
                        expected: *expected_key,
                        multiple: false,
                    },
                    budget,
                )?;
            },
            AuthoredType::Multi { inner } => {
                let TheorySortKindImageV1::Collection {
                    kind: CollectionKind::List,
                    key: None,
                    element,
                } = kind
                else {
                    return Err(invalid("argument Multi list sort"));
                };
                push(
                    &mut tasks,
                    TypeTask {
                        ty: *inner,
                        expected: *element,
                        multiple: false,
                    },
                    budget,
                )?;
            },
            AuthoredType::MultiBinder { .. } => {
                return Err(invalid("argument MultiBinder outside an explicit multiple scope"));
            },
            AuthoredType::Unsupported { .. } => {
                return Err(invalid("unsupported authored argument type"))
            },
            AuthoredType::Refined { .. } => unreachable!(),
        }
    }
    Ok(())
}

pub(super) fn check_guard_type<C: FnMut() -> bool>(
    language: &LanguageCoreV1,
    image: &TheorySemanticImageV1,
    expected: TheorySortId,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), Error> {
    let kind = sort_kind(language, image, expected, budget)?;
    budget.charge(1, 0)?;
    let source = &language.theory.sorts[expected.0 as usize];
    budget.charge(source.name.len().max("mettail:sort:guard/1".len()), 0)?;
    if source.name != "mettail:sort:guard/1" {
        return Err(invalid("guard nominal sort name"));
    }
    budget.charge(1, 0)?;
    let (TheorySortKindV1::Opaque { abi: source_abi }, TheorySortKindImageV1::Opaque { abi }) =
        (&source.kind, kind)
    else {
        return Err(invalid("guard Opaque sort"));
    };
    budget.charge(source_abi.len().max("mettail:guard-value/1".len()), 0)?;
    if source_abi != "mettail:guard-value/1" {
        return Err(invalid("guard source Opaque ABI"));
    }
    budget.charge(abi.len().max("mettail:guard-value/1".len()), 0)?;
    if abi != "mettail:guard-value/1" {
        return Err(invalid("guard image Opaque ABI"));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use mettail_dovetail_runtime::compile_theory_semantic_image;
    use mettail_grammar_core::{
        AuthoredName, AuthoredNameId, GrammarCoreV1, TheoryImageAdmissionLimits, TheoryProfileV1,
        TheorySortKindV1, TheorySortV1,
    };
    use proptest::prelude::*;

    struct Fixture {
        language: LanguageCoreV1,
        store: AuthoredRuleStore,
        names: [AuthoredNameId; 2],
        types: [AuthoredTypeId; 2],
    }

    impl Fixture {
        fn new(salt: u16) -> Self {
            let mut language = LanguageCoreV1::structural(GrammarCoreV1::new("ArgumentTypes"));
            language.theory.profile = TheoryProfileV1::Oslf;
            let mut store = AuthoredRuleStore::new();
            let mut names = Vec::new();
            let mut types = Vec::new();
            for index in 0..2 {
                let spelling = format!("Nominal{salt}_{index}");
                language.theory.sorts.push(TheorySortV1 {
                    name: spelling.clone(),
                    kind: TheorySortKindV1::Opaque { abi: "nominal/1".into() },
                });
                let name = AuthoredNameId(
                    store
                        .try_push(AuthoredNode::Name(AuthoredName {
                            spelling,
                            equality_class: index,
                        }))
                        .unwrap(),
                );
                names.push(name);
                types.push(AuthoredTypeId(
                    store
                        .try_push(AuthoredNode::Type(AuthoredType::Base(name)))
                        .unwrap(),
                ));
            }
            Self {
                language,
                store,
                names: names.try_into().unwrap(),
                types: types.try_into().unwrap(),
            }
        }

        fn ty(&mut self, ty: AuthoredType) -> AuthoredTypeId {
            AuthoredTypeId(self.store.try_push(AuthoredNode::Type(ty)).unwrap())
        }

        fn refined(&mut self, mut ty: AuthoredTypeId, depth: usize) -> AuthoredTypeId {
            for index in 0..depth {
                ty = self.ty(AuthoredType::Refined {
                    variable: self.names[index % 2],
                    base: ty,
                    predicate: format!("retained-{index}"),
                });
            }
            ty
        }

        fn sort(&mut self, kind: TheorySortKindV1) -> TheorySortId {
            let id = self.language.theory.sorts.len();
            self.language
                .theory
                .sorts
                .push(TheorySortV1 { name: format!("Derived{id}"), kind });
            TheorySortId(id as u32)
        }

        fn name(&self, id: TheorySortId) -> String {
            self.language.theory.sorts[id.0 as usize].name.clone()
        }

        fn image(&self) -> TheorySemanticImageV1 {
            compile_theory_semantic_image(&self.language, TheoryImageAdmissionLimits::default())
                .unwrap()
        }
    }

    fn check(
        fixture: &Fixture,
        image: &TheorySemanticImageV1,
        ty: AuthoredTypeId,
        expected: TheorySortId,
        multiple: bool,
    ) -> Result<(), Error> {
        let mut work = 0;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, 1_000_000, 1_000_000, &mut cancel);
        check_argument_type(
            &fixture.language,
            image,
            &fixture.store,
            ty,
            expected,
            multiple,
            &mut budget,
        )
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(64))]

        #[test]
        fn generated_guard_nominal_checks(salt in any::<u16>(), suffix in "[a-z]{1,16}") {
            let mut fixture = Fixture::new(salt);
            let expected = fixture.sort(TheorySortKindV1::Opaque { abi: "mettail:guard-value/1".into() });
            fixture.language.theory.sorts[expected.0 as usize].name = "mettail:sort:guard/1".into();
            let image = fixture.image();
            let mut work = 0;
            let mut cancel = || false;
            let mut budget = ReflectedCodecBudget::new(&mut work, 1_000_000, 0, &mut cancel);
            prop_assert_eq!(check_guard_type(&fixture.language, &image, expected, &mut budget), Ok(()));
            let used = budget.work_used();
            for limit in [used, used - 1] {
                let mut work = 0;
                let mut cancel = || false;
                let mut budget = ReflectedCodecBudget::new(&mut work, limit, 0, &mut cancel);
                let result = check_guard_type(&fixture.language, &image, expected, &mut budget);
                prop_assert_eq!(result, if limit == used { Ok(()) } else { Err(Error::Resource(DynamicReflectionError::WorkLimit)) });
            }
            for mutation in 0..4 {
                let mut language = fixture.language.clone();
                let mut image = image.clone();
                let selected = if mutation == 3 { TheorySortId(0) } else { expected };
                match mutation {
                    0 => language.theory.sorts[expected.0 as usize].name.push_str(&suffix),
                    1 => language.theory.sorts[expected.0 as usize].kind = TheorySortKindV1::Opaque { abi: suffix.clone() },
                    2 => image.sorts[expected.0 as usize].kind = TheorySortKindImageV1::Opaque { abi: suffix.clone() },
                    _ => {},
                }
                let mut work = 0;
                let mut cancel = || false;
                let mut budget = ReflectedCodecBudget::new(&mut work, 1_000_000, 0, &mut cancel);
                prop_assert!(check_guard_type(&language, &image, selected, &mut budget).is_err());
            }
            let mut work = 0;
            let mut cancel = || true;
            let mut budget = ReflectedCodecBudget::new(&mut work, used, 0, &mut cancel);
            prop_assert_eq!(check_guard_type(&fixture.language, &image, expected, &mut budget), Err(Error::Resource(DynamicReflectionError::Cancelled)));
        }

        #[test]
        fn generated_multi_source_domains_are_distinct(salt in any::<u16>(), depth in 0usize..8, multiple in any::<bool>()) {
            let mut fixture = Fixture::new(salt);
            let inner = fixture.refined(fixture.types[0], depth);
            let multi = fixture.ty(AuthoredType::Multi { inner });
            let marker = fixture.ty(AuthoredType::MultiBinder { inner });
            let list = fixture.sort(TheorySortKindV1::Collection { kind: CollectionKind::List, key: None, element: fixture.name(TheorySortId(0)) });
            let canonical_function = fixture.sort(TheorySortKindV1::Function { domain: fixture.name(list), codomain: fixture.name(TheorySortId(1)), multiple });
            let macro_function = fixture.sort(TheorySortKindV1::Function { domain: fixture.name(TheorySortId(0)), codomain: fixture.name(TheorySortId(1)), multiple: true });
            let canonical_domain = fixture.refined(multi, depth);
            let macro_domain = fixture.refined(marker, depth);
            let canonical_arrow = fixture.ty(AuthoredType::Arrow { domain: canonical_domain, codomain: fixture.types[1] });
            let macro_arrow = fixture.ty(AuthoredType::Arrow { domain: macro_domain, codomain: fixture.types[1] });
            let image = fixture.image();
            let before = fixture.store.clone();
            prop_assert_eq!(check(&fixture, &image, multi, list, false), Ok(()));
            prop_assert!(check(&fixture, &image, marker, list, false).is_err());
            prop_assert_eq!(check(&fixture, &image, canonical_arrow, canonical_function, multiple), Ok(()));
            prop_assert_eq!(check(&fixture, &image, macro_arrow, macro_function, true), Ok(()));
            prop_assert!(check(&fixture, &image, canonical_arrow, macro_function, true).is_err());
            prop_assert!(check(&fixture, &image, macro_arrow, canonical_function, multiple).is_err());
            prop_assert!(check(&fixture, &image, macro_arrow, macro_function, false).is_err());
            prop_assert_eq!(&fixture.store, &before);
        }

        #[test]
        fn generated_argument_nominal_function_checks(
            salt in any::<u16>(),
            domain in 0usize..2,
            codomain in 0usize..2,
            multiple in any::<bool>(),
            depth in 0usize..12,
        ) {
            let mut fixture = Fixture::new(salt);
            let domain_ty = fixture.refined(fixture.types[domain], depth);
            let codomain_ty = fixture.refined(fixture.types[codomain], depth / 2);
            let arrow = fixture.ty(AuthoredType::Arrow { domain: domain_ty, codomain: codomain_ty });
            let arrow = fixture.refined(arrow, depth);
            let expected = fixture.sort(TheorySortKindV1::Function {
                domain: fixture.name(TheorySortId(domain as u32)),
                codomain: fixture.name(TheorySortId(codomain as u32)),
                multiple,
            });
            let changed_domain = fixture.sort(TheorySortKindV1::Function {
                domain: fixture.name(TheorySortId((1 - domain) as u32)),
                codomain: fixture.name(TheorySortId(codomain as u32)),
                multiple,
            });
            let changed_codomain = fixture.sort(TheorySortKindV1::Function {
                domain: fixture.name(TheorySortId(domain as u32)),
                codomain: fixture.name(TheorySortId((1 - codomain) as u32)),
                multiple,
            });
            let image = fixture.image();
            let before = fixture.store.clone();
            prop_assert_eq!(check(&fixture, &image, arrow, expected, multiple), Ok(()));
            prop_assert!(check(&fixture, &image, arrow, changed_domain, multiple).is_err());
            prop_assert!(check(&fixture, &image, arrow, changed_codomain, multiple).is_err());
            prop_assert!(check(&fixture, &image, arrow, expected, !multiple).is_err());
            prop_assert_eq!(check(&fixture, &image, fixture.types[domain], TheorySortId(domain as u32), false), Ok(()));
            prop_assert!(check(&fixture, &image, fixture.types[domain], TheorySortId((1 - domain) as u32), false).is_err());
            prop_assert_eq!(&fixture.store, &before);
        }

        #[test]
        fn generated_argument_collection_checks(
            salt in any::<u16>(),
            selected_kind in 0usize..5,
            key in 0usize..2,
            value in 0usize..2,
            depth in 0usize..8,
        ) {
            let mut fixture = Fixture::new(salt);
            let kind = [CollectionKind::List, CollectionKind::Bag, CollectionKind::Set, CollectionKind::Map, CollectionKind::PathMap][selected_kind];
            let key_ty = fixture.refined(fixture.types[key], depth);
            let value_ty = fixture.refined(fixture.types[value], depth / 2);
            let keyed = matches!(kind, CollectionKind::Map | CollectionKind::PathMap);
            let element = if keyed {
                fixture.sort(TheorySortKindV1::Product {
                    factors: vec![fixture.name(TheorySortId(key as u32)), fixture.name(TheorySortId(value as u32))],
                })
            } else { TheorySortId(value as u32) };
            let expected = fixture.sort(TheorySortKindV1::Collection {
                kind,
                key: keyed.then(|| fixture.name(TheorySortId(key as u32))),
                element: fixture.name(element),
            });
            let ty = fixture.ty(match kind {
                CollectionKind::Map => AuthoredType::Map { key: key_ty, value: value_ty },
                CollectionKind::PathMap => AuthoredType::KeyedPathMap { key: key_ty, value: value_ty },
                _ => AuthoredType::Collection { kind, element: value_ty },
            });
            let ty = fixture.refined(ty, depth);
            let image = fixture.image();
            prop_assert_eq!(check(&fixture, &image, ty, expected, false), Ok(()));
            let mut wrong = image.clone();
            let TheorySortKindImageV1::Collection { kind, .. } = &mut wrong.sorts[expected.0 as usize].kind else { unreachable!() };
            *kind = if *kind == CollectionKind::Map { CollectionKind::PathMap } else { CollectionKind::Map };
            prop_assert!(check(&fixture, &wrong, ty, expected, false).is_err());
            wrong = image.clone();
            if keyed {
                let TheorySortKindImageV1::Product { factors } = &mut wrong.sorts[element.0 as usize].kind else { unreachable!() };
                factors[1] = TheorySortId((1 - value) as u32);
                prop_assert!(check(&fixture, &wrong, ty, expected, false).is_err());
                wrong = image.clone();
                let TheorySortKindImageV1::Product { factors } = &mut wrong.sorts[element.0 as usize].kind else { unreachable!() };
                factors[0] = TheorySortId((1 - key) as u32);
                prop_assert!(check(&fixture, &wrong, ty, expected, false).is_err());
                let TheorySortKindImageV1::Product { factors } = &mut wrong.sorts[element.0 as usize].kind else { unreachable!() };
                factors.clear();
            } else {
                let TheorySortKindImageV1::Collection { element, .. } = &mut wrong.sorts[expected.0 as usize].kind else { unreachable!() };
                *element = TheorySortId((1 - value) as u32);
            }
            prop_assert!(check(&fixture, &wrong, ty, expected, false).is_err());
        }

        #[test]
        fn generated_argument_type_first_refusal(salt in any::<u16>(), depth in 1usize..32) {
            let mut fixture = Fixture::new(salt);
            let mut ty = fixture.types[0];
            let mut expected = TheorySortId(0);
            for _ in 0..depth {
                ty = fixture.ty(AuthoredType::Collection { kind: CollectionKind::List, element: ty });
                expected = fixture.sort(TheorySortKindV1::Collection { kind: CollectionKind::List, key: None, element: fixture.name(expected) });
            }
            let image = fixture.image();
            let mut work = 0;
            let polls = std::cell::Cell::new(0usize);
            let mut cancel = || { polls.set(polls.get() + 1); false };
            let mut budget = ReflectedCodecBudget::new(&mut work, 1_000_000, 1_000_000, &mut cancel);
            prop_assert_eq!(check_argument_type(&fixture.language, &image, &fixture.store, ty, expected, false, &mut budget), Ok(()));
            let used_work = budget.work_used();
            let used_bytes = 1_000_000 - budget.remaining_bytes();
            let used_polls = polls.get();
            for (work_limit, byte_limit, error) in [
                (used_work, used_bytes, None),
                (used_work - 1, used_bytes, Some(DynamicReflectionError::WorkLimit)),
                (used_work, used_bytes - 1, Some(DynamicReflectionError::PayloadByteLimit)),
            ] {
                let mut work = 0;
                let mut cancel = || false;
                let mut budget = ReflectedCodecBudget::new(&mut work, work_limit, byte_limit, &mut cancel);
                let result = check_argument_type(&fixture.language, &image, &fixture.store, ty, expected, false, &mut budget);
                prop_assert_eq!(result, error.map_or(Ok(()), |error| Err(Error::Resource(error))));
            }
            let before = fixture.store.clone();
            let mut work = 0;
            let mut calls = 0;
            let mut cancel = || { calls += 1; calls >= used_polls };
            let mut budget = ReflectedCodecBudget::new(&mut work, used_work, used_bytes, &mut cancel);
            prop_assert_eq!(check_argument_type(&fixture.language, &image, &fixture.store, ty, expected, false, &mut budget), Err(Error::Resource(DynamicReflectionError::Cancelled)));
            prop_assert_eq!(&fixture.store, &before);
        }
    }

    #[test]
    fn argument_types_refuse_invalid_handles_and_sort_ids() {
        let fixture = Fixture::new(0);
        let image = fixture.image();
        assert!(check(
            &fixture,
            &image,
            AuthoredTypeId(fixture.names[0].0),
            TheorySortId(0),
            false
        )
        .is_err());
        assert!(check(&fixture, &image, AuthoredTypeId(u32::MAX), TheorySortId(0), false).is_err());
        assert!(check(&fixture, &image, fixture.types[0], TheorySortId(u32::MAX), false).is_err());
        let mut wrong = image.clone();
        wrong.sorts[0].id = TheorySortId(1);
        assert!(check(&fixture, &wrong, fixture.types[0], TheorySortId(0), false).is_err());
        assert!(check(&fixture, &image, fixture.types[0], TheorySortId(0), true).is_err());
    }
}
