//! Original prefix transition bodies available to generated and owned engines.
//! Static pattern dispatch, factoring gates, and branch order remain at callers.
//!
//! Source correspondence: `macros/src/gen/runtime/wpda_codegen/prefix.rs` at
//! `fb0fbed5`, under the original emission gates:
//! - `emit_paren_dispatch_arms`: singleton grouping, grouping/binder branch
//!   construction, and the ordered fork wrapper become the four `paren_*` bodies.
//! - `emit_unified_arm`: the eight non-atomic singleton bodies and nine descriptor
//!   branch bodies become `singleton_*` and `push_*`; its fork wrapper becomes
//!   `unified_fork`. `GroupFirst`/`GroupRest` and ordinal collection stay in codegen.
//! - `emit_atomic_arm_singleton`: the atomic body becomes `singleton_atomic`.
//!
//! Descriptor constants retain their original bindings. Weight callbacks run at
//! the original weight fields, before token advancement or action construction.
//! Parenthesis symbol/weight/action callbacks retain that field order; guest
//! opener allocation precedes the nested-opener callback and closer allocation.
//! The cross-category keep callback retains its original short-circuit predicate
//! before any branch construction. Fork builders append in the original order.
//! These are the source obligations of `TransitionBodyRelocation.v`; that theorem
//! does not establish equality of different token readers, callbacks, or weights.

// Keep the original emitted return statements for source-body correspondence.
#![allow(clippy::needless_return)]

use crate::automata::semiring::SemiringRef;
use crate::wpda_runtime::{StackSymbolV2, SymbolKind, WpdaState, WpdaTokenSource};
use crate::wpda_walker::{ForkActionKind, ForkBranch, WpdaStepAction};

#[cfg(test)]
mod explicit_floor_tests {
    use super::*;
    use crate::wpda_runtime::{lex_w, SymbolKind};
    use proptest::prelude::*;

    #[test]
    fn leading_zero_floor_is_exact_legacy_action_and_weight() {
        let legacy = singleton_leading_category(7, &11, 2, 3, 2, lex_w);
        let observed = singleton_leading_category_with_floor(7, &11, 2, 3, 2, 0, None, lex_w);
        assert_eq!(format!("{legacy:?}"), format!("{observed:?}"));
        let missing_top = singleton_leading_category_with_floor(7, &11, 2, 3, 2, 0, None, lex_w);
        assert_eq!(format!("{legacy:?}"), format!("{missing_top:?}"));
        let mut old = Vec::new();
        let mut new = Vec::new();
        push_leading_category(&mut old, 7, &11, 2, 3, 2, lex_w);
        push_leading_category_with_floor(&mut new, 7, &11, 2, 3, 2, 0, None, lex_w);
        assert_eq!(format!("{old:?}"), format!("{new:?}"));
    }

    #[test]
    fn leading_explicit_floor_preserves_position_rule_and_caller() {
        let action = singleton_leading_category_with_floor(1, &11, 2, 3, 2, 2, None, lex_w);
        let WpdaStepAction::ReplaceAndPush {
            replace_symbol,
            push_symbol,
            weight,
            new_state,
        } = action
        else {
            panic!("original leading-category action kind");
        };
        assert_eq!(replace_symbol, StackSymbolV2::rule_at(2, 3, 1, Some(1)));
        assert_eq!(push_symbol, StackSymbolV2::category_entry_goal(2));
        assert_eq!(weight, lex_w(0.0, 2, 3));
        assert!(matches!(new_state, WpdaState::PrefixDispatch { pos: 11, cur_bp: 2 }));
        assert!(matches!(replace_symbol.kind, SymbolKind::RuleAt(1)));
        let mut branches = Vec::new();
        push_leading_category_with_floor(&mut branches, 1, &11, 2, 3, 2, 2, None, lex_w);
        assert_eq!(branches.len(), 1);
        assert!(matches!(
            branches[0].new_state,
            WpdaState::PrefixDispatch { pos: 11, cur_bp: 2 }
        ));
        assert!(
            matches!(&branches[0].action_kind, ForkActionKind::ReplaceAndPush { replace_symbol: symbol } if *symbol == replace_symbol)
        );
    }

    #[test]
    fn nested_leading_rule_pushes_the_real_continuation_before_its_child() {
        let action = singleton_leading_category_with_floor(
            7,
            &11,
            2,
            3,
            4,
            5,
            Some(SymbolKind::Return),
            lex_w,
        );
        let WpdaStepAction::Fork { branches, consume_trigger: false } = action else {
            panic!("nested rule must use a weighted push without consuming input");
        };
        let [branch] = branches.as_slice() else {
            panic!("one authored rule branch")
        };
        assert_eq!(branch.symbol, StackSymbolV2::rule_at(2, 3, 1, Some(7)));
        assert_eq!(branch.weight, lex_w(0.0, 2, 3));
        assert!(matches!(branch.action_kind, ForkActionKind::Push));
        assert_eq!(
            branch.new_state,
            WpdaState::EnterLeadingChild { source_src_idx: 4, inner_bp: 5 }
        );
        let child = enter_leading_child(4, 5, 11, crate::wpda_runtime::lex_one);
        let WpdaStepAction::Push { symbol, weight, new_state } = child else {
            panic!("second epsilon transition must enter the operand")
        };
        assert_eq!(symbol, StackSymbolV2::category_entry_goal(4));
        assert_eq!(weight, crate::wpda_runtime::lex_one());
        assert_eq!(new_state, WpdaState::PrefixDispatch { pos: 11, cur_bp: 5 });
    }

    fn leading_extension_is_admitted(
        symbol: StackSymbolV2,
        result: u16,
        reachable: bool,
        tier: u8,
    ) -> bool {
        let node = crate::gss::WpdaGssNode { pos: 0, symbol };
        let kinds = [crate::automata::TokenKind::Fixed("~".into())];
        let tokens = crate::wpda_runtime::SliceTokenSource::with_texts(&kinds, &["~"]);
        let infix = [(1, 2, result, 7)];
        let suffix = [(1, result, 7)];
        let action = crate::wpda_transitions::infix::infix_loop::<_, false>(
            symbol.category_src_idx,
            &0,
            Some(&node),
            0,
            &tokens,
            |_, _, _| None,
            |from, to| {
                assert_eq!(from, result);
                assert_eq!(Some(to), symbol.goal_src_idx);
                reachable
            },
            |_| None,
            |_, _| if tier == 0 { &infix } else { &[] },
            |_, _| if tier == 1 { &suffix } else { &[] },
            |_, _| if tier == 2 { &suffix } else { &[] },
            |_, _, _| None,
            |_, _| None,
            |_, _, _| None,
            lex_w,
            |_, _, candidates, fallback, goal, method, branches| {
                crate::wpda_transitions::mixfix::member_fan(
                    candidates, &0, fallback, goal, method, lex_w, branches,
                );
                false
            },
        );
        match action {
            WpdaStepAction::ConsumeAndPush { symbol, .. } => {
                assert_eq!(symbol.category_src_idx, result);
                assert_eq!(symbol.rule_index_in_category, 7);
                true
            },
            WpdaStepAction::Advance(WpdaState::Unwinding) => false,
            other => panic!("unexpected single-candidate transition: {other:?}"),
        }
    }

    proptest! {
        #[test]
        fn leading_operand_goal_preserves_exact_reachable_extensions(
            source in any::<u16>(), result in any::<u16>(), reachable in any::<bool>(),
        ) {
            let WpdaStepAction::Push { symbol, .. } = enter_leading_child(
                source, 0, 0, crate::wpda_runtime::lex_one,
            ) else {
                prop_assert!(false, "leading operand must use a child entry");
                return Ok(());
            };
            for tier in 0..3 {
                prop_assert_eq!(leading_extension_is_admitted(symbol, result, reachable, tier), reachable);
                prop_assert!(leading_extension_is_admitted(
                    StackSymbolV2::category_entry(source), result, reachable, tier,
                ));
                let distinct = source.wrapping_add(1);
                prop_assert!(!leading_extension_is_admitted(symbol, distinct, false, tier));
                prop_assert!(leading_extension_is_admitted(symbol, distinct, true, tier));
            }
        }

        #[test]
        fn leading_route_is_frame_structural_and_preserves_authored_weight(
            outer_bp in any::<u8>(), inner_bp in any::<u8>(), pos in 0usize..1000,
            category in 0u16..100, rule in 0u16..100, source in 0u16..100,
            caller in 0u8..9, caller_slot in any::<u8>(),
        ) {
            let kind = match caller {
                0 => SymbolKind::Return,
                1 => SymbolKind::RuleAt(caller_slot),
                2 => SymbolKind::GroupingMarker,
                3 => SymbolKind::CollectionMarker,
                4 => SymbolKind::MixfixMarker,
                5 => SymbolKind::InfixContinuation,
                6 => SymbolKind::CategoryEntry,
                7 => SymbolKind::OptionalGroupAt,
                _ => SymbolKind::BinderListLoopAt,
            };
            let singleton = singleton_leading_category_with_floor(
                outer_bp, &pos, category, rule, source, inner_bp, Some(kind), lex_w,
            );
            let mut fork = Vec::new();
            push_leading_category_with_floor(
                &mut fork, outer_bp, &pos, category, rule, source, inner_bp,
                Some(kind), lex_w,
            );
            prop_assert_eq!(fork.len(), 1);
            let WpdaStepAction::Fork { branches, consume_trigger: false } = singleton else {
                prop_assert!(false, "live caller must not be replaced");
                return Ok(());
            };
            prop_assert_eq!(format!("{branches:?}"), format!("{fork:?}"));
            prop_assert_eq!(branches[0].symbol, StackSymbolV2::rule_at(category, rule, 1, Some(outer_bp)));
            prop_assert_eq!(&branches[0].weight, &lex_w(0.0, category, rule));
            prop_assert_eq!(&branches[0].new_state, &WpdaState::EnterLeadingChild { source_src_idx: source, inner_bp });
            prop_assert!(matches!(branches[0].action_kind, ForkActionKind::Push));
            let child = enter_leading_child(source, inner_bp, pos, crate::wpda_runtime::lex_one);
            let WpdaStepAction::Push { symbol: child_symbol, weight: child_weight, .. } = &child else {
                prop_assert!(false, "leading operand must use a child entry");
                return Ok(());
            };
            prop_assert_eq!(child_symbol.goal_src_idx, Some(source));
            let mut unrestricted_child = *child_symbol;
            unrestricted_child.goal_src_idx = None;
            prop_assert_eq!(unrestricted_child, StackSymbolV2::category_entry(source));
            prop_assert_eq!(child_weight, &crate::wpda_runtime::lex_one());
            let child_preserves_position_and_floor = matches!(
                child,
                WpdaStepAction::Push {
                    new_state: WpdaState::PrefixDispatch { pos: p, cur_bp: b },
                    ..
                } if p == pos && b == inner_bp
            );
            prop_assert!(child_preserves_position_and_floor);

            let direct = singleton_leading_category_with_floor(
                outer_bp, &pos, category, rule, source, inner_bp,
                None, lex_w,
            );
            let WpdaStepAction::ReplaceAndPush { replace_symbol, push_symbol, weight, new_state } = direct else {
                prop_assert!(false, "the empty-root fallback retains its direct action");
                return Ok(());
            };
            prop_assert_eq!(replace_symbol, StackSymbolV2::rule_at(category, rule, 1, Some(outer_bp)));
            prop_assert_eq!(push_symbol, StackSymbolV2::category_entry_goal(source));
            prop_assert_eq!(weight, lex_w(0.0, category, rule));
            prop_assert_eq!(&new_state, &WpdaState::PrefixDispatch { pos, cur_bp: inner_bp });
            let direct_fork = leading_category_branch_with_weight(
                outer_bp, category, rule, source, inner_bp, None,
                lex_w(0.0, category, rule), pos,
            );
            prop_assert_eq!(direct_fork.symbol, push_symbol);
            prop_assert_eq!(direct_fork.weight, weight);
            prop_assert_eq!(direct_fork.new_state, new_state);
            prop_assert!(matches!(direct_fork.action_kind,
                ForkActionKind::ReplaceAndPush { replace_symbol: continuation }
                if continuation == replace_symbol), "direct fork must preserve its continuation");
        }
    }
}

pub fn paren_singleton<W: SemiringRef>(
    grouping_src_idx: u16,
    cur_bp: &u8,
    pos: &usize,
    tokens: &dyn WpdaTokenSource,
    mut lex_one: impl FnMut() -> W,
) -> WpdaStepAction<W> {
    return WpdaStepAction::ConsumeAndPush {
        symbol: StackSymbolV2::grouping_marker(grouping_src_idx, *cur_bp),
        weight: lex_one(),
        new_state: WpdaState::PrefixDispatch {
            pos: tokens.next_pos(*pos, 0).unwrap_or(*pos + 1),
            cur_bp: 0,
        },
        // Phase F.8: `(` grouping discards the trigger token.
        trigger_mode: crate::wpda_walker::TriggerMode::Discard,
    };
}

#[allow(clippy::too_many_arguments)]
pub fn paren_grouping_branch<W: SemiringRef>(
    grouping_src_idx: u16,
    cur_bp: &u8,
    pos: &usize,
    tokens: &dyn WpdaTokenSource,
    mut grouping_weight: impl FnMut() -> W,
    action_kind: impl FnOnce() -> ForkActionKind,
) -> ForkBranch<W> {
    crate::wpda_walker::ForkBranch {
        symbol: StackSymbolV2::grouping_marker(grouping_src_idx, *cur_bp),
        weight: grouping_weight(),
        new_state: WpdaState::PrefixDispatch {
            pos: tokens.next_pos(*pos, 0).unwrap_or(*pos + 1),
            cur_bp: 0,
        },
        action_kind: action_kind(),
    }
}

#[allow(clippy::too_many_arguments)]
pub fn paren_binder_branch<W: SemiringRef>(
    owner_src_idx_lit: u16,
    rule_idx_lit: u16,
    body_src_idx: u16,
    _outer_bp: u8,
    branch_symbol: impl FnOnce() -> StackSymbolV2,
    mut branch_weight: impl FnMut() -> W,
    action_kind: impl FnOnce() -> ForkActionKind,
) -> ForkBranch<W> {
    crate::wpda_walker::ForkBranch {
        symbol: branch_symbol(),
        weight: branch_weight(),
        new_state: WpdaState::BinderRule {
            result_src_idx: owner_src_idx_lit,
            rule_idx: rule_idx_lit,
            body_src_idx,
            outer_bp: _outer_bp,
        },
        action_kind: action_kind(),
    }
}

pub fn paren_fork<W: SemiringRef>(
    branch_count: usize,
    build: impl FnOnce(&mut Vec<ForkBranch<W>>),
) -> WpdaStepAction<W> {
    let mut __paren_branches = ::std::vec::Vec::with_capacity(branch_count);
    build(&mut __paren_branches);
    return WpdaStepAction::Fork {
        branches: __paren_branches,
        // Each branch owns its consume semantics.  Grouping and
        // same-category rules consume immediately; a
        // cross-category concrete rule first pushes its source
        // CategoryEntry, then consumes through BinderRule's
        // trigger prelude.  A fork-global consume would erase
        // that required intermediate continuation frame.
        consume_trigger: false,
    };
}

#[allow(clippy::too_many_arguments)]
pub fn singleton_crosscat_lhs<W: SemiringRef>(
    pos: &usize,
    source_src_idx: u16,
    mut lex_one: impl FnMut() -> W,
) -> WpdaStepAction<W> {
    {
        // Cross-category LHS delegation parses a source-category
        // atom that may later produce the target category via a
        // category-changing infix. The target Pratt floor is
        // captured by the runtime edge; the source parse starts
        // at its own root floor so target-context precedence
        // does not reject source-internal operators.
        return WpdaStepAction::PushWithEdgeKind {
            symbol: StackSymbolV2::category_entry(source_src_idx),
            weight: lex_one(),
            new_state: WpdaState::PrefixDispatch { pos: *pos, cur_bp: 0 },
            edge_kind: crate::gss::EdgeKind::CrossCatLhs { source_src_idx },
        };
    }
}

#[allow(clippy::too_many_arguments)]
pub fn singleton_binder_prefix<W: SemiringRef>(
    _outer_bp: u8,
    category_src_idx: u16,
    rule_idx: u16,
    body_src_idx: u16,
    mut lex_w: impl FnMut(f64, u16, u16) -> W,
) -> WpdaStepAction<W> {
    {
        return WpdaStepAction::ConsumeAndPush {
            symbol: StackSymbolV2::rule_at(category_src_idx, rule_idx, 1u8, Some(_outer_bp)),
            weight: lex_w(0.0, category_src_idx, rule_idx),
            new_state: WpdaState::BinderRule {
                result_src_idx: category_src_idx,
                rule_idx,
                body_src_idx,
                outer_bp: _outer_bp,
            },
            trigger_mode: crate::wpda_walker::TriggerMode::ConsumeAsTriggerOnly,
        };
    }
}

#[allow(clippy::too_many_arguments)]
pub fn singleton_leading_category<W: SemiringRef>(
    _outer_bp: u8,
    pos: &usize,
    category_src_idx: u16,
    rule_idx: u16,
    source_src_idx: u16,
    lex_w: impl FnMut(f64, u16, u16) -> W,
) -> WpdaStepAction<W> {
    singleton_leading_category_with_floor(
        _outer_bp,
        pos,
        category_src_idx,
        rule_idx,
        source_src_idx,
        0,
        None,
        lex_w,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn singleton_leading_category_with_floor<W: SemiringRef>(
    _outer_bp: u8,
    pos: &usize,
    category_src_idx: u16,
    rule_idx: u16,
    source_src_idx: u16,
    inner_bp: u8,
    top_kind: Option<SymbolKind>,
    mut lex_w: impl FnMut(f64, u16, u16) -> W,
) -> WpdaStepAction<W> {
    // A missing top is the original root/recovery fallback. A CategoryEntry
    // is a live Pratt caller: replacing it loses lower-precedence operators
    // after this leading rule, as in ranked `aa|a`.
    if top_kind.is_none() {
        return WpdaStepAction::ReplaceAndPush {
            replace_symbol: StackSymbolV2::rule_at(
                category_src_idx,
                rule_idx,
                1u8,
                Some(_outer_bp),
            ),
            push_symbol: StackSymbolV2::category_entry_goal(source_src_idx),
            weight: lex_w(0.0, category_src_idx, rule_idx),
            new_state: WpdaState::PrefixDispatch { pos: *pos, cur_bp: inner_bp },
        };
    }
    WpdaStepAction::Fork {
        branches: vec![leading_category_branch_with_weight(
            _outer_bp,
            category_src_idx,
            rule_idx,
            source_src_idx,
            inner_bp,
            top_kind,
            lex_w(0.0, category_src_idx, rule_idx),
            *pos,
        )],
        consume_trigger: false,
    }
}

/// One authored category-leading branch. Only the historical empty root
/// fallback may be replaced; every present frame is a live continuation.
#[allow(clippy::too_many_arguments)]
pub fn leading_category_branch_with_weight<W: SemiringRef>(
    outer_bp: u8,
    category_src_idx: u16,
    rule_idx: u16,
    source_src_idx: u16,
    inner_bp: u8,
    top_kind: Option<SymbolKind>,
    weight: W,
    pos: usize,
) -> ForkBranch<W> {
    let continuation = StackSymbolV2::rule_at(category_src_idx, rule_idx, 1, Some(outer_bp));
    if top_kind.is_none() {
        ForkBranch {
            symbol: StackSymbolV2::category_entry_goal(source_src_idx),
            weight,
            new_state: WpdaState::PrefixDispatch { pos, cur_bp: inner_bp },
            action_kind: ForkActionKind::ReplaceAndPush { replace_symbol: continuation },
        }
    } else {
        ForkBranch {
            symbol: continuation,
            weight,
            new_state: WpdaState::EnterLeadingChild { source_src_idx, inner_bp },
            action_kind: ForkActionKind::Push,
        }
    }
}

/// The second, unit-weight epsilon push of a category-leading child.
pub fn enter_leading_child<W: SemiringRef>(
    source_src_idx: u16,
    inner_bp: u8,
    pos: usize,
    mut one: impl FnMut() -> W,
) -> WpdaStepAction<W> {
    WpdaStepAction::Push {
        symbol: StackSymbolV2::category_entry_goal(source_src_idx),
        weight: one(),
        new_state: WpdaState::PrefixDispatch { pos, cur_bp: inner_bp },
    }
}

#[allow(clippy::too_many_arguments)]
pub fn singleton_token_capture<W: SemiringRef>(
    _outer_bp: u8,
    category_src_idx: u16,
    rule_idx: u16,
    body_src_idx: u16,
    kind_name: &str,
    mut lex_w: impl FnMut(f64, u16, u16) -> W,
) -> WpdaStepAction<W> {
    {
        return WpdaStepAction::Fork {
            branches: vec![crate::wpda_walker::ForkBranch {
                symbol: StackSymbolV2::rule_at(category_src_idx, rule_idx, 1u8, Some(_outer_bp)),
                weight: lex_w(0.0, category_src_idx, rule_idx),
                new_state: WpdaState::BinderRule {
                    result_src_idx: category_src_idx,
                    rule_idx,
                    body_src_idx,
                    outer_bp: _outer_bp,
                },
                action_kind: crate::wpda_walker::ForkActionKind::GuardedConsumeTokenKindAndPush {
                    kind_name: kind_name.to_string(),
                },
            }],
            consume_trigger: false,
        };
    }
}

#[allow(clippy::too_many_arguments)]
pub fn singleton_guest_body<W: SemiringRef>(
    _outer_bp: u8,
    category_src_idx: u16,
    rule_idx: u16,
    body_src_idx: u16,
    open_kind: &str,
    nested_open_kinds: impl FnOnce() -> Vec<String>,
    close_kind: &str,
    mut lex_w: impl FnMut(f64, u16, u16) -> W,
) -> WpdaStepAction<W> {
    {
        return WpdaStepAction::Fork {
            branches: vec![crate::wpda_walker::ForkBranch {
                symbol: StackSymbolV2::rule_at(category_src_idx, rule_idx, 1u8, Some(_outer_bp)),
                weight: lex_w(0.0, category_src_idx, rule_idx),
                new_state: WpdaState::BinderRule {
                    result_src_idx: category_src_idx,
                    rule_idx,
                    body_src_idx,
                    outer_bp: _outer_bp,
                },
                action_kind: crate::wpda_walker::ForkActionKind::ConsumeGuestBodyAndPush {
                    open_kind: open_kind.to_string(),
                    nested_open_kinds: nested_open_kinds(),
                    close_kind: close_kind.to_string(),
                },
            }],
            consume_trigger: false,
        };
    }
}

#[allow(clippy::too_many_arguments)]
pub fn singleton_crosscat_unary<W: SemiringRef>(
    _outer_bp: u8,
    category_src_idx: u16,
    rule_idx: u16,
    source_src_idx: u16,
    operand_bp: u8,
    mut lex_w: impl FnMut(f64, u16, u16) -> W,
) -> WpdaStepAction<W> {
    {
        return WpdaStepAction::ConsumeAndPush {
            symbol: StackSymbolV2::rule_at(category_src_idx, rule_idx, 0, Some(_outer_bp))
                .with_kind_return(),
            weight: lex_w(0.0, category_src_idx, rule_idx),
            new_state: WpdaState::CrossCatDelegate { source_src_idx, inner_cur_bp: operand_bp },
            trigger_mode: crate::wpda_walker::TriggerMode::ConsumeAsTriggerOnly,
        };
    }
}

#[allow(clippy::too_many_arguments)]
pub fn singleton_crosscat_projection<W: SemiringRef>(
    _outer_bp: u8,
    cur_bp: &u8,
    category_src_idx: u16,
    rule_idx: u16,
    source_src_idx: u16,
    mut lex_w: impl FnMut(f64, u16, u16) -> W,
) -> WpdaStepAction<W> {
    {
        // B10 / Option κ Fix B (2026-05-07): cross-cat
        // projection singleton — Push the rule's Return
        // marker and route to CrossCatDelegate so the
        // source-cat sub-parse fires; on return, the
        // projection's action wraps the source term.
        // Transparent projection delegates into a source
        // category while remaining inside the caller's Pratt
        // operand slot. Carry the active floor through so
        // the source parse respects the caller's binding
        // context.
        return WpdaStepAction::Push {
            symbol: StackSymbolV2::rule_at(category_src_idx, rule_idx, 0, Some(_outer_bp))
                .with_kind_return(),
            weight: lex_w(0.0, category_src_idx, rule_idx),
            new_state: WpdaState::CrossCatDelegate { source_src_idx, inner_cur_bp: *cur_bp },
        };
    }
}

#[allow(clippy::too_many_arguments)]
pub fn singleton_nullary_literal_run<W: SemiringRef>(
    cur_bp: &u8,
    category_src_idx: u16,
    rule_idx: u16,
    mut lex_w: impl FnMut(f64, u16, u16) -> W,
) -> WpdaStepAction<W> {
    {
        // GAP-3: 0-operand multi-literal keyword prefix. Consume
        // the trigger (ConsumeAsTriggerOnly mirrors it to the
        // SPPF as a TriggerTerminal — the SOLE child under the
        // marker, anchoring its span lo; Discard would leave 0
        // children → span realization fail), push the mixfix
        // marker, and enter the REUSED MixfixLiteralRun(kind=2,
        // parts_len==0) arm, which consumes the trailing literals
        // then pops the marker to fire the arity-0 action.
        return WpdaStepAction::ConsumeAndPush {
            symbol: StackSymbolV2::mixfix_marker(category_src_idx, rule_idx, 0u8, *cur_bp),
            weight: lex_w(0.0, category_src_idx, rule_idx),
            new_state: WpdaState::MixfixLiteralRun {
                result_src_idx: category_src_idx,
                rule_idx,
                completed_idx: 0u8,
                kind: 2u8,
                sub_pos: 0u8,
            },
            trigger_mode: crate::wpda_walker::TriggerMode::ConsumeAsTriggerOnly,
        };
    }
}

#[allow(clippy::too_many_arguments)]
pub fn push_crosscat_lhs<W: SemiringRef>(
    __pd_branches: &mut Vec<ForkBranch<W>>,
    pos: &usize,
    category_src_idx: u16,
    src_idx: u16,
    __keep_guard: impl FnOnce() -> bool,
    mut lex_w: impl FnMut(f64, u16, u16) -> W,
) {
    // The runtime edge stores the caller's target floor;
    // the delegated source parse starts at source root.
    if __keep_guard() {
        __pd_branches.push(crate::wpda_walker::ForkBranch {
            symbol: StackSymbolV2::category_entry(src_idx),
            weight: lex_w(
                crate::automata::lex_weight::BP_TIER_CROSSCAT_LHS,
                category_src_idx,
                src_idx,
            ),
            new_state: WpdaState::PrefixDispatch { pos: *pos, cur_bp: 0 },
            action_kind: crate::wpda_walker::ForkActionKind::PushCrossCatLhs,
        });
    }
}

#[allow(clippy::too_many_arguments)]
pub fn push_atomic<W: SemiringRef>(
    __pd_branches: &mut Vec<ForkBranch<W>>,
    _outer_bp: u8,
    csi: u16,
    rule_idx: u16,
    mut lex_w: impl FnMut(f64, u16, u16) -> W,
) {
    __pd_branches.push(crate::wpda_walker::ForkBranch {
        symbol: StackSymbolV2::rule_at(csi, rule_idx, 0, Some(_outer_bp)).with_kind_return(),
        weight: lex_w(0.0, csi, rule_idx),
        new_state: WpdaState::Unwinding,
        action_kind: crate::wpda_walker::ForkActionKind::ConsumeAndCaptureAndPush,
    });
}

#[allow(clippy::too_many_arguments)]
pub fn push_binder_prefix<W: SemiringRef>(
    __pd_branches: &mut Vec<ForkBranch<W>>,
    _outer_bp: u8,
    category_src_idx: u16,
    rule_idx: u16,
    body_src_idx: u16,
    mut lex_w: impl FnMut(f64, u16, u16) -> W,
) {
    __pd_branches.push(crate::wpda_walker::ForkBranch {
        symbol: StackSymbolV2::rule_at(category_src_idx, rule_idx, 1u8, Some(_outer_bp)),
        weight: lex_w(0.0, category_src_idx, rule_idx),
        new_state: WpdaState::BinderRule {
            result_src_idx: category_src_idx,
            rule_idx,
            body_src_idx,
            outer_bp: _outer_bp,
        },
        action_kind: crate::wpda_walker::ForkActionKind::ConsumeAndPush {
            trigger_mode: crate::wpda_walker::TriggerMode::ConsumeAsTriggerOnly,
        },
    });
}

#[allow(clippy::too_many_arguments)]
pub fn push_leading_category<W: SemiringRef>(
    __pd_branches: &mut Vec<ForkBranch<W>>,
    _outer_bp: u8,
    pos: &usize,
    category_src_idx: u16,
    rule_idx: u16,
    source_src_idx: u16,
    lex_w: impl FnMut(f64, u16, u16) -> W,
) {
    push_leading_category_with_floor(
        __pd_branches,
        _outer_bp,
        pos,
        category_src_idx,
        rule_idx,
        source_src_idx,
        0,
        None,
        lex_w,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn push_leading_category_with_floor<W: SemiringRef>(
    __pd_branches: &mut Vec<ForkBranch<W>>,
    _outer_bp: u8,
    pos: &usize,
    category_src_idx: u16,
    rule_idx: u16,
    source_src_idx: u16,
    inner_bp: u8,
    top_kind: Option<SymbolKind>,
    mut lex_w: impl FnMut(f64, u16, u16) -> W,
) {
    __pd_branches.push(leading_category_branch_with_weight(
        _outer_bp,
        category_src_idx,
        rule_idx,
        source_src_idx,
        inner_bp,
        top_kind,
        lex_w(0.0, category_src_idx, rule_idx),
        *pos,
    ));
}

#[allow(clippy::too_many_arguments)]
pub fn push_token_capture<W: SemiringRef>(
    __pd_branches: &mut Vec<ForkBranch<W>>,
    _outer_bp: u8,
    category_src_idx: u16,
    rule_idx: u16,
    body_src_idx: u16,
    kind_name: &str,
    mut lex_w: impl FnMut(f64, u16, u16) -> W,
) {
    __pd_branches.push(crate::wpda_walker::ForkBranch {
        symbol: StackSymbolV2::rule_at(category_src_idx, rule_idx, 1u8, Some(_outer_bp)),
        weight: lex_w(0.0, category_src_idx, rule_idx),
        new_state: WpdaState::BinderRule {
            result_src_idx: category_src_idx,
            rule_idx,
            body_src_idx,
            outer_bp: _outer_bp,
        },
        action_kind: crate::wpda_walker::ForkActionKind::GuardedConsumeTokenKindAndPush {
            kind_name: kind_name.to_string(),
        },
    });
}

#[allow(clippy::too_many_arguments)]
pub fn push_guest_body<W: SemiringRef>(
    __pd_branches: &mut Vec<ForkBranch<W>>,
    _outer_bp: u8,
    category_src_idx: u16,
    rule_idx: u16,
    body_src_idx: u16,
    open_kind: &str,
    nested_open_kinds: impl FnOnce() -> Vec<String>,
    close_kind: &str,
    mut lex_w: impl FnMut(f64, u16, u16) -> W,
) {
    __pd_branches.push(crate::wpda_walker::ForkBranch {
        symbol: StackSymbolV2::rule_at(category_src_idx, rule_idx, 1u8, Some(_outer_bp)),
        weight: lex_w(0.0, category_src_idx, rule_idx),
        new_state: WpdaState::BinderRule {
            result_src_idx: category_src_idx,
            rule_idx,
            body_src_idx,
            outer_bp: _outer_bp,
        },
        action_kind: crate::wpda_walker::ForkActionKind::ConsumeGuestBodyAndPush {
            open_kind: open_kind.to_string(),
            nested_open_kinds: nested_open_kinds(),
            close_kind: close_kind.to_string(),
        },
    });
}

#[allow(clippy::too_many_arguments)]
pub fn push_crosscat_unary<W: SemiringRef>(
    __pd_branches: &mut Vec<ForkBranch<W>>,
    _outer_bp: u8,
    category_src_idx: u16,
    rule_idx: u16,
    source_src_idx: u16,
    operand_bp: u8,
    mut lex_w: impl FnMut(f64, u16, u16) -> W,
) {
    __pd_branches.push(crate::wpda_walker::ForkBranch {
        symbol: StackSymbolV2::rule_at(category_src_idx, rule_idx, 0, Some(_outer_bp))
            .with_kind_return(),
        weight: lex_w(0.0, category_src_idx, rule_idx),
        new_state: WpdaState::CrossCatDelegate { source_src_idx, inner_cur_bp: operand_bp },
        action_kind: crate::wpda_walker::ForkActionKind::ConsumeAndPush {
            trigger_mode: crate::wpda_walker::TriggerMode::ConsumeAsTriggerOnly,
        },
    });
}

#[allow(clippy::too_many_arguments)]
pub fn push_crosscat_projection<W: SemiringRef>(
    __pd_branches: &mut Vec<ForkBranch<W>>,
    _outer_bp: u8,
    cur_bp: &u8,
    category_src_idx: u16,
    rule_idx: u16,
    src_idx: u16,
    mut lex_w: impl FnMut(f64, u16, u16) -> W,
) {
    __pd_branches.push(crate::wpda_walker::ForkBranch {
        symbol: StackSymbolV2::rule_at(category_src_idx, rule_idx, 0, Some(_outer_bp))
            .with_kind_return(),
        weight: lex_w(
            crate::automata::lex_weight::BP_TIER_CROSSCAT_PROJECTION,
            category_src_idx,
            rule_idx,
        ),
        new_state: WpdaState::CrossCatDelegate {
            source_src_idx: src_idx,
            inner_cur_bp: *cur_bp,
        },
        action_kind: crate::wpda_walker::ForkActionKind::Push,
    });
}

#[allow(clippy::too_many_arguments)]
pub fn push_nullary_literal_run<W: SemiringRef>(
    __pd_branches: &mut Vec<ForkBranch<W>>,
    cur_bp: &u8,
    category_src_idx: u16,
    rule_idx: u16,
    mut lex_w: impl FnMut(f64, u16, u16) -> W,
) {
    // GAP-3: nullary multi-literal keyword prefix Fork branch
    // (e.g. `@ Nil` co-bucketed with `@ ( p )` / `@ p`).
    // Consume the trigger as a TriggerTerminal, push the
    // mixfix marker, enter MixfixLiteralRun(kind=2). Tier 0.0
    // (atomic-home) so lex-min picks the lowest-rule_idx branch
    // (declaration order) on a parse-success tie — NQuoteNil
    // (declared before NQuoteShort) wins for `@Nil`.
    __pd_branches.push(crate::wpda_walker::ForkBranch {
        symbol: StackSymbolV2::mixfix_marker(category_src_idx, rule_idx, 0u8, *cur_bp),
        weight: lex_w(0.0, category_src_idx, rule_idx),
        new_state: WpdaState::MixfixLiteralRun {
            result_src_idx: category_src_idx,
            rule_idx,
            completed_idx: 0u8,
            kind: 2u8,
            sub_pos: 0u8,
        },
        action_kind: crate::wpda_walker::ForkActionKind::ConsumeAndPush {
            trigger_mode: crate::wpda_walker::TriggerMode::ConsumeAsTriggerOnly,
        },
    });
}

pub fn unified_fork<W: SemiringRef>(
    n_descs: usize,
    build: impl FnOnce(&mut Vec<ForkBranch<W>>),
) -> WpdaStepAction<W> {
    {
        let mut __pd_branches: Vec<crate::wpda_walker::ForkBranch<_>> = Vec::with_capacity(n_descs);
        build(&mut __pd_branches);
        return WpdaStepAction::Fork {
            branches: __pd_branches,
            consume_trigger: false,
        };
    }
}

#[allow(clippy::too_many_arguments)]
pub fn singleton_atomic<W: SemiringRef>(
    _outer_bp: u8,
    category_src_idx: u16,
    rule_idx: u16,
    mut lex_w: impl FnMut(f64, u16, u16) -> W,
) -> WpdaStepAction<W> {
    {
        return WpdaStepAction::ConsumeAndPush {
            symbol: StackSymbolV2::rule_at(category_src_idx, rule_idx, 0, Some(_outer_bp))
                .with_kind_return(),
            weight: lex_w(0.0, category_src_idx, rule_idx),
            new_state: WpdaState::Unwinding,
            // Phase F.8: atomic literal arm — the consumed token IS
            // the action arg (CaptureForBuilder). Not a unary-prefix
            // trigger (no operand sub-parse).
            trigger_mode: crate::wpda_walker::TriggerMode::CaptureForBuilder,
        };
    }
}
