use super::*;
use crate::semantic_wire::encode_u64_literal;
use proptest::prelude::*;

fn compare_sequence<const N: usize>(words: &[u64], fail: usize) {
    let failure = (fail < N).then_some(fail);
    let mut work = 7;
    let bytes = 1_000_000;
    let mut cancel = || false;
    let mut budget = ReflectedCodecBudget::new(&mut work, 1_000_000, bytes, &mut cancel);
    let mut calls = Vec::new();
    let result = Encoder { budget: &mut budget }.tuple::<N>(|e, fields| {
        let pointer = fields.values.as_ptr();
        let capacity = fields.values.capacity();
        for (index, value) in words.iter().take(N).enumerate() {
            calls.push(index);
            if failure == Some(index) {
                e.budget.charge(1, 0)?;
                return Err(SemanticWireError::Shape("child failure"));
            }
            fields.push(e.uint(*value)?)?;
            assert_eq!(fields.values.as_ptr(), pointer);
            assert_eq!(fields.values.capacity(), capacity);
            assert!(fields.values.len() <= N);
        }
        Ok(())
    });
    let produced = failure.unwrap_or(N);
    let visited = failure.map_or(N, |index| index + 1);
    assert_eq!(calls, (0..visited).collect::<Vec<_>>());
    let expected_work: u64 = 7
        + 1
        + words[..produced]
            .iter()
            .map(|word| if *word > i64::MAX as u64 { 10u64 } else { 1 })
            .sum::<u64>()
        + u64::from(failure.is_some());
    let expected_bytes = 16
        + 8 * N
        + words[..produced]
            .iter()
            .map(|word| if *word > i64::MAX as u64 { 25 } else { 16 })
            .sum::<usize>();
    assert_eq!(budget.work_used(), expected_work);
    assert_eq!(budget.remaining_bytes(), bytes - expected_bytes);
    if failure.is_some() {
        assert_eq!(result, Err(SemanticWireError::Shape("child failure")));
    } else {
        let expected = wire_list(
            words[..N]
                .iter()
                .map(|value| encode_u64_literal(*value))
                .collect(),
        );
        assert_eq!(result, Ok(expected));
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn generated_tuple_emission_preserves_sequence_state_charge_and_failure(
        words in any::<[u64; 32]>(), fail in 0usize..34,
    ) {
        compare_sequence::<0>(&words, fail);
        compare_sequence::<1>(&words, fail);
        compare_sequence::<2>(&words, fail);
        compare_sequence::<13>(&words, fail);
        compare_sequence::<16>(&words, fail);
        compare_sequence::<32>(&words, fail);
    }
}

#[test]
fn bounded_tuple_sink_refuses_wrong_arity_without_growing() {
    let mut fields = TupleFields::<4> { values: Vec::with_capacity(4) };
    let pointer = fields.values.as_ptr();
    let capacity = fields.values.capacity();
    for value in 0..4 {
        fields.push(encode_u64_literal(value)).unwrap();
    }
    assert_eq!(
        fields.push(encode_u64_literal(5)),
        Err(SemanticWireError::Shape("tuple field overflow"))
    );
    assert_eq!(fields.values.as_ptr(), pointer);
    assert_eq!(fields.values.capacity(), capacity);
    assert_eq!(fields.values.len(), 4);
    assert_eq!(exact_list(&fields.finish().unwrap()).unwrap().len(), 4);
    for count in 0..4 {
        let fields = TupleFields::<4> {
            values: (0..count).map(encode_u64_literal).collect(),
        };
        assert_eq!(fields.finish(), Err(SemanticWireError::Shape("tuple field count")));
    }
}
