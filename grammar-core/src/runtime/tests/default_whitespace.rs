use super::*;
use proptest::prelude::*;

fn modal_integer_grammar(raw: bool) -> (GrammarCoreV1, ParserImageV1) {
    let (mut grammar, mut image) = integer_grammar();
    let mut open = grammar.tokens[0].clone();
    open.id = TokenId(1);
    open.name = "open".into();
    open.pattern = TokenPattern::Literal("(".into());
    open.decoder = TokenDecoder::Text;
    open.transition.push = Some(ModeId(1));
    let mut close = open.clone();
    close.id = TokenId(2);
    close.name = "close".into();
    close.pattern = TokenPattern::Literal(")".into());
    close.mode = ModeId(1);
    close.transition = ModeTransition { push: None, pop: true };
    let mut inner = grammar.tokens[0].clone();
    inner.id = TokenId(3);
    inner.name = "inner_integer".into();
    inner.mode = ModeId(1);
    grammar.tokens.extend([open, close, inner]);
    grammar.modes[0].token_ids.push(TokenId(1));
    grammar.modes.push(LexerMode {
        id: ModeId(1),
        name: "inner".into(),
        token_ids: vec![TokenId(2), TokenId(3)],
        raw,
    });
    image.lexer = LexerImage {
        mode_starts: vec![0, 3],
        states: vec![
            LexerState {
                transition_start: 0,
                transition_len: 2,
                accept: vec![],
            },
            LexerState {
                transition_start: 2,
                transition_len: 0,
                accept: vec![TokenId(1)],
            },
            LexerState {
                transition_start: 2,
                transition_len: 1,
                accept: vec![TokenId(0)],
            },
            LexerState {
                transition_start: 3,
                transition_len: 2,
                accept: vec![],
            },
            LexerState {
                transition_start: 5,
                transition_len: 0,
                accept: vec![TokenId(2)],
            },
            LexerState {
                transition_start: 5,
                transition_len: 1,
                accept: vec![TokenId(3)],
            },
        ],
        transitions: vec![
            LexerTransition { start: b'(', end: b'(', target: 1 },
            LexerTransition { start: b'0', end: b'9', target: 2 },
            LexerTransition { start: b'0', end: b'9', target: 2 },
            LexerTransition { start: b')', end: b')', target: 4 },
            LexerTransition { start: b'0', end: b'9', target: 5 },
            LexerTransition { start: b'0', end: b'9', target: 5 },
        ],
    };
    image.core_fingerprint = grammar.fingerprint().expect("modal grammar");
    image.engine = crate::normalize_runtime_engine(&grammar).expect("modal engine");
    (grammar, image)
}

fn set_limit(parser: &mut RuntimeParser<'_>, axis: usize, value: u64) {
    match axis {
        0 => parser.limits.lexer_work = value,
        1 => parser.limits.lexer_edges = value as usize,
        _ => parser.limits.lexer_states = value as usize,
    }
}

proptest! {
    #![proptest_config(proptest::test_runner::Config::with_cases(64))]

    #[test]
    fn generated_image_default_prefix_preserves_positions_and_limits(
        parts in proptest::collection::vec(
            proptest::sample::select(vec![" ", "\t", "\n", "\r", "\u{85}", "\u{a0}", "\u{2003}", "\u{3000}"]),
            0..24,
        ),
        number in 1u32..1_000_000,
    ) {
        let prefix = format!(" \u{2003}\t{}", parts.concat());
        let suffix = format!("{}\u{a0} \n", parts.iter().rev().copied().collect::<String>());
        let digits = number.to_string();
        let text = format!("{prefix}{digits}{suffix}");
        let (grammar, image) = integer_grammar();
        let parser = RuntimeParser::new(&grammar, &image, "test", "test", &DefaultRuntimeHost).expect("parser");
        let session = parser.lexical_session(&text).expect("complete default prefix");
        let token_position = LexPosition::START.at(prefix.len());
        prop_assert_eq!(session.canonical_position(LexPosition::START), token_position);
        prop_assert_eq!(session.input_slice(0, prefix.len()), Some(prefix.as_str()));
        let node = session.node(token_position).expect("integer node");
        let [LexicalEdge::Accepted { token, target, alternative }] = node.edges.as_slice() else {
            prop_assert!(false, "the original integer edge must remain unique");
            return Ok(());
        };
        prop_assert_eq!((*token, target.offset, *alternative), (TokenId(0), prefix.len() + digits.len(), 0));
        prop_assert_eq!(session.canonical_position(*target), LexPosition::START.at(text.len()));
        prop_assert!(session.is_logical_eoi(session.canonical_position(*target)));
        prop_assert_eq!(session.decode_token(*token, &digits), Ok(DynamicValue::Integer(number as i128)));
        prop_assert!(parser.lexical_session(&prefix).expect("layout EOF").is_logical_eoi(LexPosition::START.at(prefix.len())));

        let tail = format!("{suffix}{digits}{prefix}");
        let pieces = [RuntimeTemplatePiece::Text(prefix.clone()), RuntimeTemplatePiece::Hole(0), RuntimeTemplatePiece::Text(tail)];
        let holes = [RuntimeTemplateHole { id: 0, category: Some(CategoryId(0)) }];
        let template = parser.lexical_template_session(&pieces, &holes).expect("fragment layout and hole");
        let hole_position = LexPosition::START.at(prefix.len());
        prop_assert_eq!(template.canonical_position(LexPosition::START), hole_position);
        let raw_hole = template.hole_at(hole_position.offset).expect("raw typed hole");
        prop_assert_eq!((raw_hole.id, raw_hole.category, raw_hole.end), (0, Some(CategoryId(0)), prefix.len() + 1));
        let hole = template.structural_hole_edge(0, hole_position).expect("original typed hole");
        prop_assert_eq!((hole.id, hole.category, hole.start, hole.end), (0, CategoryId(0), hole_position, hole_position.at(raw_hole.end + suffix.len())));
        prop_assert_eq!(template.canonical_position(hole_position.at(raw_hole.end)), hole.end);
        prop_assert!(template.node(hole_position).expect("hole node").trivia.is_none());
        prop_assert_eq!(template.input_slice(prefix.len(), prefix.len() + 1), None);
        prop_assert_eq!(template.canonical_position(hole.end), LexPosition::START.at(prefix.len() + 1 + suffix.len()));

        for control in ['\u{b}', '\u{c}', '\0'] {
            let rejected = format!("{prefix}{control}{digits}");
            prop_assert!(matches!(parser.lexical_session(&rejected), Err(RuntimeError::Lex { byte }) if byte == prefix.len()), "the original ASCII class must remain exact");
        }
        for axis in 0..3 {
            let mut bounded = RuntimeParser::new(&grammar, &image, "test", "test", &DefaultRuntimeHost).expect("bounded parser");
            let mut low = 0u64;
            let mut high = text.len() as u64 * 8 + 64;
            set_limit(&mut bounded, axis, high);
            prop_assert!(bounded.lexical_session(&text).is_ok());
            while low < high {
                let middle = low + (high - low) / 2;
                set_limit(&mut bounded, axis, middle);
                if bounded.lexical_session(&text).is_ok() {
                    high = middle;
                } else {
                    low = middle + 1;
                }
            }
            prop_assert!(low > 0);
            set_limit(&mut bounded, axis, low);
            prop_assert!(bounded.lexical_session(&text).is_ok());
            set_limit(&mut bounded, axis, low - 1);
            let error = match bounded.lexical_session(&text) {
                Err(error) => error,
                Ok(_) => { prop_assert!(false, "one-under resource limit must refuse the complete session"); return Ok(()); },
            };
            let expected = match axis { 0 => RuntimeError::LexerWorkLimit, 1 => RuntimeError::LexerEdgeLimit, _ => RuntimeError::LexerStateLimit };
            prop_assert_eq!(error, expected);
        }

        for raw in [false, true] {
            let (modal_grammar, modal_image) = modal_integer_grammar(raw);
            let modal = RuntimeParser::new(&modal_grammar, &modal_image, "test", "test", &DefaultRuntimeHost).expect("modal parser");
            let source = format!("({prefix}{digits}{suffix})");
            if raw {
                prop_assert!(matches!(modal.lexical_session(&source), Err(RuntimeError::Lex { byte: 1 })), "raw layout remains token content");
                prop_assert!(modal.lexical_session(&format!("({digits})")).is_ok(), "raw ordinary tokens remain accepted");
            } else {
                let view = modal.lexical_session(&source).expect("non-raw nested context");
                let [LexicalEdge::Accepted { target: entry, .. }] = view.node(LexPosition::START).expect("open").edges.as_slice() else {
                    prop_assert!(false, "the opener must have one original edge"); return Ok(());
                };
                prop_assert!(!entry.is_balanced());
                let inner = view.canonical_position(*entry);
                prop_assert_eq!(inner, entry.at(1 + prefix.len()));
                let [LexicalEdge::Accepted { target: end, .. }] = view.node(inner).expect("inner integer").edges.as_slice() else {
                    prop_assert!(false, "the inner integer must have one original edge"); return Ok(());
                };
                let close_position = view.canonical_position(*end);
                prop_assert_eq!(close_position, entry.at(1 + prefix.len() + digits.len() + suffix.len()));
                let [LexicalEdge::Accepted { target: finish, .. }] = view.node(close_position).expect("close").edges.as_slice() else {
                    prop_assert!(false, "the closer must have one original edge"); return Ok(());
                };
                prop_assert!(finish.is_balanced());
                prop_assert_eq!(finish.offset, source.len());
            }
        }
    }
}
