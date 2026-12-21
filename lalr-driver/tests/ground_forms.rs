//! The literal tokens of rholang, and the values the node makes of them.

use mettail_lalr_driver::ground::{kind, matches};
use mettail_lalr_driver::GroundForm;

fn longest(text: &str) -> String {
    match matches(text).into_iter().max_by_key(|(_, length)| *length) {
        Some((form, length)) => format!("{form:?} {}", &text[..length]),
        None => "none".to_string(),
    }
}

fn kind_of(form: GroundForm, written: &str) -> String {
    match kind(form, written) {
        Ok(kind) => kind.sort_name().to_string(),
        Err(message) => format!("refused: {message}"),
    }
}

#[test]
fn each_token_of_the_grammar_is_matched_at_its_length() {
    for (text, expected) in [
        ("true", "Bool true"),
        ("false", "Bool false"),
        ("truex", "Bool true"),
        ("7", "Long 7"),
        ("-7", "Long -7"),
        ("7i32", "SignedInt 7i32"),
        ("-7i64", "SignedInt -7i64"),
        ("7i0", "Long 7"),
        ("7i", "Long 7"),
        ("7u8", "UnsignedInt 7u8"),
        ("-7u8", "Long -7"),
        ("7u0", "Long 7"),
        ("7n", "BigInt 7n"),
        ("-7n", "BigInt -7n"),
        ("7r", "BigRat 7r"),
        ("-7r", "BigRat -7r"),
        ("1.5f64", "Float 1.5f64"),
        ("-.5f32", "Float -.5f32"),
        ("1.f64", "Float 1.f64"),
        ("1e5f64", "Float 1e5f64"),
        ("1E+5f128", "Float 1E+5f128"),
        ("1e-5f256", "Float 1e-5f256"),
        ("1.5", "Long 1"),
        ("1ef64", "Long 1"),
        ("1f6", "Long 1"),
        ("1.5p2", "FixedPoint 1.5p2"),
        ("1p0", "FixedPoint 1p0"),
        (".5p3", "FixedPoint .5p3"),
        ("1.p2", "FixedPoint 1.p2"),
        ("-1.5p10", "FixedPoint -1.5p10"),
        ("1p", "Long 1"),
        (".p1", "none"),
        (".f64", "none"),
        ("\"a\"", "String \"a\""),
        ("\"\"", "String \"\""),
        ("\"a\\\"b\"", "String \"a\\\"b\""),
        ("\"a\\qb\"", "none"),
        ("\"abc", "none"),
        ("\"\\12x\"", "String \"\\12x\""),
        ("\"\\0\\n\\r\\t\\\\\"", "String \"\\0\\n\\r\\t\\\\\""),
        ("\"a\nb\"", "String \"a\nb\""),
        ("`rho:io:stdout`", "Uri `rho:io:stdout`"),
        ("``", "none"),
        ("`a", "none"),
        ("`a`b`", "Uri `a`"),
        ("-", "none"),
        ("x", "none"),
        ("", "none"),
    ] {
        assert_eq!(longest(text), expected, "{text}");
    }
}

#[test]
fn the_form_of_a_token_says_its_kind() {
    use GroundForm as F;
    for (form, written, expected) in [
        (F::Bool, "true", "Bool"),
        (F::Long, "-7", "Int"),
        (F::Long, "9223372036854775808", "Int"),
        (F::SignedInt, "7i64", "Int"),
        (F::SignedInt, "-7i32", "Int32"),
        (F::UnsignedInt, "7u8", "UInt8"),
        (F::UnsignedInt, "256u8", "UInt8"),
        (F::UnsignedInt, "7u16", "UInt16"),
        (F::UnsignedInt, "7u32", "UInt32"),
        (F::UnsignedInt, "7u64", "UInt64"),
        (F::BigInt, "-7n", "BigInt"),
        (F::BigRat, "7r", "BigRat"),
        (F::FixedPoint, "1.5p2", "FixedPoint"),
        (F::Float, "1.5f64", "Float64"),
        (F::Float, "1e99f32", "Float32"),
        (F::String, "\"a\"", "String"),
        (F::Uri, "`a`", "Uri"),
        (
            F::SignedInt,
            "7i8",
            "refused: Integer width i8 is not supported by this interpreter: only i32, i64, u8, \
             u16, u32 and u64 integers are supported, found 7i8",
        ),
        (
            F::UnsignedInt,
            "7u128",
            "refused: Integer width u128 is not supported by this interpreter: only i32, i64, \
             u8, u16, u32 and u64 integers are supported, found 7u128",
        ),
        (
            F::Float,
            "1f128",
            "refused: Float width f128 is not supported: only f32 and f64 floats are supported, \
             found 1f128",
        ),
    ] {
        assert_eq!(kind_of(form, written), expected, "{written}");
    }
}
