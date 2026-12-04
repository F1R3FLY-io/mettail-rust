use super::*;
use prost::Message;

proptest::proptest! {
    #![proptest_config(proptest::test_runner::Config::with_cases(64))]
    #[test]
    fn generated_complete_stored_heads_preserve_layout_and_presence(
        layout in proptest::prelude::any::<u32>(),
        code in 0u8..27,
        rows in 0usize..7,
        present in proptest::prelude::any::<bool>(),
        text in "[a-z]{0,12}",
    ) {
        let widths = [10, 4, 2, 2, 2, 5, 2, 3, rows, 0, 1, 3, 4, 3, 2, 2, 1, 2, 0, 0, 0, 1, 1, 1, 1, 1, 1];
        let tag = StoredPayloadTag::from_code(code).unwrap();
        let mut work = 0;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, u64::MAX, usize::MAX, &mut cancel);
        let context = ReflectedPositionalContext::new("complete-owner", &mut budget).unwrap();
        let other = ReflectedPositionalContext::new("other-owner", &mut budget).unwrap();
        for (field, width) in [
            (ReflectedStoredField::Outer { layout }, rows),
            (ReflectedStoredField::Optional { present }, usize::from(present)),
            (ReflectedStoredField::Payload(tag), widths[usize::from(code)]),
        ] {
            let label = field.encode(&mut budget).unwrap();
            proptest::prop_assert_eq!(ReflectedStoredField::decode(&label), Some(field));
            let mut children = Vec::new();
            for index in 0..width {
                let text = format!("{text}{index}");
                let label = encode_dynamic_native_label(DynamicNativeRef::Text(&text), &mut budget).unwrap();
                children.push(context.assemble(&label, Vec::new(), &mut budget).unwrap());
            }
            let (value, marker) = context.assemble(&label, children, &mut budget).unwrap();
            let copied = Par::decode(value.encode_to_vec().as_slice()).unwrap();
            proptest::prop_assert_eq!(&copied, &value);
            let observed = context.head(&copied, &mut budget).unwrap().unwrap();
            proptest::prop_assert_eq!(observed.children().len(), width);
            proptest::prop_assert_eq!(observed.stored_field(&vec![true; width]), Some(field));
            proptest::prop_assert_eq!(marker, field != ReflectedStoredField::Payload(StoredPayloadTag::SelectorBound));
            proptest::prop_assert!(observed.stored_field(&vec![true; width + 1]).is_none());
            if width != 0 {
                proptest::prop_assert!(observed.stored_field(&vec![true; width - 1]).is_none());
            }
            proptest::prop_assert!(other.head(&copied, &mut budget).unwrap().is_none());
            proptest::prop_assert!(ReflectedStoredField::decode(&format!("{label}/0")).is_none(), "trailing label bytes must refuse");
        }
        proptest::prop_assert_ne!(ReflectedStoredField::Outer { layout }.encode(&mut budget).unwrap(),
            ReflectedStoredField::Outer { layout: layout.wrapping_add(1) }.encode(&mut budget).unwrap(), "different layout handles retain different bytes");
        let absent = ReflectedStoredField::Optional { present: false }.encode(&mut budget).unwrap();
        let included = ReflectedStoredField::Optional { present: true }.encode(&mut budget).unwrap();
        proptest::prop_assert_ne!(absent, included);
        proptest::prop_assert_eq!(
            StoredPayloadTag::Quantified.child_role(
                    mettail_grammar_core::StoredPayloadRole::Value(mettail_grammar_core::StoredPayloadAtom::Predicate), 2),
                Some(mettail_grammar_core::StoredPayloadRole::Optional(mettail_grammar_core::StoredPayloadAtom::Domain)));
        for malformed in ["^stored/1/00", "^optional/1/2", "^optional/1/01", "^payload/1/27", "^payload/1/00"] {
            proptest::prop_assert!(ReflectedStoredField::decode(malformed).is_none());
        }
    }
}
