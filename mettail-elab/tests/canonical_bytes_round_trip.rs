//! `RhoValue::from_canonical_bytes` is the exact inverse of `canonical_bytes`.
//!
//!     cargo test -p mettail-elab --test canonical_bytes_round_trip

use std::collections::BTreeMap;

use mettail_elab::canonical::{CanonicalBytesError, RhoValue};

const MONOID: &str = r#"
Theory Monoid() {
  Types { Elem; }
  Exports { Elem; }
  Terms {
    One  . |- "1" : Elem;
    Mult . x:Elem, y:Elem |- "(" x "*" y ")" : Elem;
  }
  Equations {
    (Mult (Mult x y) z) == (Mult x (Mult y z));
    (Mult x (One)) == x;
    (Mult (One) x) == x;
  }
}
"#;

fn every_kind() -> RhoValue {
    RhoValue::Map(BTreeMap::from([
        ("a".to_string(), RhoValue::List(vec![RhoValue::Nil, RhoValue::Boolean(true)])),
        ("b".to_string(), RhoValue::Boolean(false)),
        ("big".to_string(), RhoValue::BigInt(vec![0x01, 0x00])),
        ("bytes".to_string(), RhoValue::Bytes(vec![0, 255, 7])),
        ("empty-list".to_string(), RhoValue::List(Vec::new())),
        ("empty-map".to_string(), RhoValue::Map(BTreeMap::new())),
        ("fixed".to_string(), RhoValue::FixedPoint { unscaled: vec![0x7f], scale: 3 }),
        ("float".to_string(), RhoValue::FloatBits(1.5_f64.to_bits())),
        ("int".to_string(), RhoValue::Integer(-42)),
        ("rat".to_string(), RhoValue::BigRat { numerator: vec![0x03], denominator: vec![0x04] }),
        ("text".to_string(), RhoValue::String("λ and ascii".to_string())),
    ]))
}

#[test]
fn every_kind_of_value_round_trips() {
    let value = every_kind();
    let bytes = value.canonical_bytes();
    let decoded = RhoValue::from_canonical_bytes(&bytes).expect("decodes");
    assert_eq!(decoded, value);
    assert_eq!(decoded.canonical_bytes(), bytes);
    assert_eq!(decoded.fingerprint(), value.fingerprint());
}

#[test]
fn an_elaborated_theory_round_trips_and_rebuilds_the_same_grammar() {
    let language = mettail_elab::elaborate_theory_language(MONOID).expect("elaborates");
    let bytes = language.canonical_value.canonical_bytes();
    let decoded = RhoValue::from_canonical_bytes(&bytes).expect("decodes");
    assert_eq!(decoded, language.canonical_value);
    assert_eq!(decoded.fingerprint(), *blake3::hash(&bytes).as_bytes());

    let rebuilt = mettail_elab::canonical::value_to_core(&decoded).expect("rebuilds a grammar");
    assert_eq!(
        rebuilt.fingerprint().expect("encodes"),
        language.grammar_core.fingerprint().expect("encodes"),
        "the grammar rebuilt from the stored value is the elaborated grammar"
    );
}

#[test]
fn every_proper_prefix_is_refused() {
    let bytes = every_kind().canonical_bytes();
    for end in 0..bytes.len() {
        assert!(
            RhoValue::from_canonical_bytes(&bytes[..end]).is_err(),
            "a prefix of {end} bytes must not decode"
        );
    }
}

#[test]
fn trailing_bytes_are_refused() {
    let mut bytes = RhoValue::Nil.canonical_bytes();
    bytes.push(b'n');
    assert_eq!(RhoValue::from_canonical_bytes(&bytes), Err(CanonicalBytesError::TrailingBytes));
}

#[test]
fn map_keys_out_of_order_or_repeated_are_refused() {
    let entry = |key: &str| {
        let mut out = Vec::new();
        out.extend_from_slice(&(key.len() as u64).to_be_bytes());
        out.extend_from_slice(key.as_bytes());
        out.push(b'n');
        out
    };
    let map_of = |keys: [&str; 2]| {
        let mut out = vec![b'm'];
        out.extend_from_slice(&2_u64.to_be_bytes());
        for key in keys {
            out.extend(entry(key));
        }
        out
    };
    assert!(RhoValue::from_canonical_bytes(&map_of(["a", "b"])).is_ok());
    assert_eq!(
        RhoValue::from_canonical_bytes(&map_of(["b", "a"])),
        Err(CanonicalBytesError::UnorderedMapKeys)
    );
    assert_eq!(
        RhoValue::from_canonical_bytes(&map_of(["a", "a"])),
        Err(CanonicalBytesError::UnorderedMapKeys)
    );
}

#[test]
fn an_unknown_tag_a_bad_length_and_bad_utf8_are_refused() {
    assert_eq!(RhoValue::from_canonical_bytes(b"z"), Err(CanonicalBytesError::UnknownTag(b'z')));

    let mut huge = vec![b'l'];
    huge.extend_from_slice(&u64::MAX.to_be_bytes());
    assert_eq!(RhoValue::from_canonical_bytes(&huge), Err(CanonicalBytesError::LengthOutOfRange));

    let mut text = vec![b's'];
    text.extend_from_slice(&1_u64.to_be_bytes());
    text.push(0xff);
    assert_eq!(RhoValue::from_canonical_bytes(&text), Err(CanonicalBytesError::InvalidUtf8));
}

#[test]
fn deep_nesting_does_not_overflow_the_stack() {
    let depth = 200_000;
    let mut bytes = Vec::with_capacity(depth * 9 + 1);
    for _ in 0..depth {
        bytes.push(b'l');
        bytes.extend_from_slice(&1_u64.to_be_bytes());
    }
    bytes.push(b'n');
    let decoded = RhoValue::from_canonical_bytes(&bytes).expect("decodes without recursion");
    assert_eq!(decoded.canonical_bytes(), bytes);
}
