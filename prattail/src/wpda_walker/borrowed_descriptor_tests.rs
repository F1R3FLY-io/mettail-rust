use super::*;
use crate::automata::lex_weight::LexicographicWeight;
use crate::wpda_rule_analysis::collection::assembly::GeneratedCollectionSpec;
use crate::wpda_runtime::FrameCtx;

struct OwnedDescriptors {
    collection: GeneratedCollectionSpec,
    wrappers: Vec<u16>,
    keyword: String,
}

impl WpdaEngine<LexicographicWeight> for OwnedDescriptors {
    fn step(
        &self,
        _: &WpdaState,
        _: &WpdaGss<LexicographicWeight>,
        _: Option<&WpdaGssNode>,
        _: usize,
        _: &dyn WpdaTokenSource,
        _: FrameCtx<'_>,
    ) -> WpdaStepAction<LexicographicWeight> {
        WpdaStepAction::Idle
    }

    fn collection_spec(&self, _: u16, _: u16, _: u8) -> Option<CollectionSpec<'_>> {
        Some(self.collection.as_borrowed())
    }

    fn collection_element_src_idx(&self, _: u16, _: u16, _: u8) -> Option<u16> {
        self.collection.element_src_idx
    }

    fn kv_separator_for_collection(&self, _: u16, _: u16, _: u8) -> Option<&str> {
        self.collection.kv_sep.as_deref()
    }

    fn trigger_unary_wrappers_into(&self, _: u16, _: u16) -> &[u16] {
        &self.wrappers
    }

    fn prefix_cast_keyword(&self, _: u16, _: u16) -> Option<&str> {
        Some(&self.keyword)
    }
}

fn owned_descriptors() -> OwnedDescriptors {
    OwnedDescriptors {
        collection: GeneratedCollectionSpec {
            open: "[owned".into(),
            has_synth_paren: true,
            close: "owned]".into(),
            sep: ";".into(),
            min_elements: 1,
            kv_sep: Some("=>".into()),
            kv_value_optional: true,
            element_src_idx: Some(7),
            value_src_idx: None,
            close_resumes_via_unwinding: true,
        },
        wrappers: vec![9, 3, 9],
        keyword: "owned_keyword".into(),
    }
}

#[test]
fn owned_descriptor_views_borrow_all_original_fields() {
    let engine = owned_descriptors();
    let spec = engine.collection_spec(2, 3, 4).expect("owned slot");
    assert_eq!(
        spec,
        CollectionSpec {
            open: "[owned",
            has_synth_paren: true,
            close: "owned]",
            sep: ";",
            min_elements: 1,
            kv_sep: Some("=>"),
            kv_value_optional: true,
            element_src_idx: Some(7),
            value_src_idx: None,
            close_resumes_via_unwinding: true,
        }
    );
    assert_eq!(spec.open.as_ptr(), engine.collection.open.as_ptr());
    assert_eq!(spec.close.as_ptr(), engine.collection.close.as_ptr());
    assert_eq!(spec.sep.as_ptr(), engine.collection.sep.as_ptr());
    assert_eq!(
        spec.kv_sep.expect("kv separator").as_ptr(),
        engine
            .collection
            .kv_sep
            .as_ref()
            .expect("owned kv separator")
            .as_ptr()
    );
    assert_eq!(engine.kv_separator_for_collection(2, 3, 4), Some("=>"));
    assert_eq!(engine.trigger_unary_wrappers_into(7, 2), &[9, 3, 9]);
    assert_eq!(engine.trigger_unary_wrappers_into(7, 2).as_ptr(), engine.wrappers.as_ptr());
    assert_eq!(
        engine.prefix_cast_keyword(2, 9).expect("keyword").as_ptr(),
        engine.keyword.as_ptr()
    );
}

#[test]
fn walker_projects_frame_context_from_owned_storage() {
    let walker = WpdaWalker::<LexicographicWeight, _>::new(owned_descriptors(), 0);
    let frame = walker
        .cgll_pure_project_frame_ctx(CgllPureFrameKey {
            category_src_idx: 2,
            rule_index_in_category: 3,
            slot_idx: 4,
        })
        .expect("owned collection frame");
    assert_eq!(frame.close.as_ptr(), walker.engine.collection.close.as_ptr());
    assert!(frame.matches_delim("owned]"));
    assert!(frame.matches_delim(";"));
    assert!(frame.matches_delim("=>"));
    assert!(!frame.matches_delim("[owned"));
    assert!(!FrameCtx::EMPTY.matches_delim(""));
}

proptest::proptest! {
    #![proptest_config(proptest::test_runner::Config::with_cases(64))]

    #[test]
    fn generated_declared_map_category_positions(
        key in 0u16..32,
        offset in 1u16..32,
        pairs in 1usize..8,
        outer in proptest::prelude::any::<u8>(),
    ) {
        use proptest::prelude::*;
        use crate::wpda_runtime::{FlatDisposition, SliceTokenSource};
        for value in [key + offset, key] {
            let mut engine = owned_descriptors();
            engine.collection.element_src_idx = Some(key);
            engine.collection.value_src_idx = Some(value);
            engine.collection.sep = ",".into();
            engine.collection.kv_value_optional = false;
            let action = crate::wpda_transitions::collection_loop::collection_loop_step(
                &engine, &2, &3, &key, &outer, &0, &0, &2, 7,
                &SliceTokenSource::new(&[]), crate::wpda_runtime::lex_w, |_, _| false,
            );
            let WpdaStepAction::Push { symbol, weight, new_state } = action else { panic!("value entry requires Push") };
            prop_assert_eq!(symbol, StackSymbolV2::category_entry_goal(value));
            prop_assert_eq!(weight, crate::wpda_runtime::lex_w(0.0, 2, 3));
            prop_assert_eq!(new_state, WpdaState::PrefixDispatch { pos: 7, cur_bp: 0 });
            let mut walker = WpdaWalker::<LexicographicWeight, _>::new(engine, 0);
            let items: Vec<_> = (0..pairs * 2).map(|position| {
                let category = if position % 2 == 0 { key } else { value };
                walker.sppf.intern_symbol(u32::from(category) | CGLL_BIN_TAG, position as u32, position as u32 + 1)
            }).collect();
            prop_assert_eq!(walker.classify_collection_flat(2, 3, 0, true, &items, pairs - 1), FlatDisposition::Accepted);
            for index in 0..items.len() {
                let expected = if index % 2 == 0 { key } else { value };
                let mut malformed = items.clone();
                malformed[index] = walker.sppf.intern_symbol(u32::from(expected + 64) | CGLL_BIN_TAG, index as u32, index as u32 + 1);
                prop_assert_eq!(walker.classify_collection_flat(2, 3, 0, true, &malformed, pairs - 1),
                    FlatDisposition::CrossCategory { index, expected_src_idx: expected, found_tag: u32::from(expected + 64) });
            }
            let odd = &items[..items.len() - 1];
            prop_assert_eq!(walker.classify_collection_flat(2, 3, 0, true, odd, pairs - 1),
                FlatDisposition::ArityUncovered { items: odd.len(), seps: pairs - 1, kv: true });
            let unset = walker.sppf.intern_trigger_terminal(
                crate::automata::TokenKind::Eof, crate::sppf::PosOrSynth::Synthesized(1),
                None, u16::MAX, WpdaWalker::<LexicographicWeight, OwnedDescriptors>::CGLL_UNSET_MARKER_RULE,
            );
            prop_assert_eq!(walker.classify_collection_flat(2, 3, 0, true, &[items[0], unset], 0),
                FlatDisposition::UnsetValueForbidden { index: 1 });
            walker.engine.collection.kv_value_optional = true;
            prop_assert_eq!(walker.classify_collection_flat(2, 3, 0, true, &[items[0], unset], 0), FlatDisposition::Accepted);
            prop_assert_eq!(walker.classify_collection_flat(2, 3, 0, true, &[unset, items[1]], 0),
                FlatDisposition::UnsetInKeySlot { index: 0 });
            walker.engine.collection.kv_sep = None;
            walker.engine.collection.value_src_idx = None;
            let plain: Vec<_> = items.iter().step_by(2).copied().collect();
            prop_assert_eq!(walker.classify_collection_flat(2, 3, 0, false, &plain, pairs - 1), FlatDisposition::Accepted);
        }
    }
}
