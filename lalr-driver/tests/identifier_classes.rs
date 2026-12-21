//! The identifier classes are a consensus constant: they decide which words
//! a template may use as names. They come from `regex-syntax`, pinned in
//! `Cargo.toml`. This test fails if a change of that crate, or of the grammar
//! core's identifier pattern, changes either table.

use mettail_lalr_driver::identifier_ranges;

fn fingerprint(ranges: &[(char, char)]) -> u64 {
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    for (start, end) in ranges {
        for value in [*start as u32, *end as u32] {
            for byte in value.to_le_bytes() {
                hash ^= u64::from(byte);
                hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
            }
        }
    }
    hash
}

#[test]
fn the_two_class_tables_are_the_pinned_ones() {
    let (start, rest) = identifier_ranges().expect("the pattern is two classes");
    assert_eq!((start.len(), rest.len()), (685, 800));
    assert_eq!(
        (fingerprint(start), fingerprint(rest)),
        (777996090865918020, 10407641160154456258)
    );
    assert!(start.contains(&('_', '_')));
}
