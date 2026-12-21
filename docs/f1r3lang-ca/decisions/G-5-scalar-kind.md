# G-5-scalar-kind decisions

Base: `f1r3lang-ca/trunk` at `caba9e1`. Session D, 21 December 2026, at
Session B's request relayed by the manager.

1. **One field on the category**: `Category::scalar:
   Option<ScalarKind>` in `mettail-grammar-core` (`core.rs`).
   `ScalarKind` has rholang's fifteen ground scalars. `None` is a
   theory's own sort.
   Import path: `mettail_grammar_core::ScalarKind`, and the field is
   `mettail_grammar_core::Category::scalar`.
2. **How it is set.** By the carrier a theory writes, in the elaborator
   (`mettail-elab`, `schema.rs`, `lower`) and in prattail's bridge:
   `ScalarKind::of_carrier(spelling)`. `bool`, `i64`, `String` or `str`,
   `Bytes`, `i32`, `u8`, `u16`, `u32`, `u64`, `BigInt`, `BigRat`,
   `Fixed`, `f64`, `f32` give a kind. So a sort of another name with a
   rholang carrier (`Scalar = String`) has the kind of its carrier, by
   the alias ruling.
3. **`Small = i8` has no kind.** `i8`, `i16`, `i128`, `isize`, `u128`
   and `usize` are not rholang types.
4. **`Uri` is in the enumeration and nothing sets it yet.** There is no
   carrier spelling for it. It is set when the ground sorts are
   predeclared by name.
5. **The table's literal rule follows the field** (`mettail-lalr`,
   `build.rs`): a sort has a literal rule when it has a kind with a
   written form (`ScalarKind::has_written_form`, every kind but
   `ByteArray`). Before, every sort with a builtin carrier had one. So a
   sort declared with `i8` or `Bytes` loses its literal rule; none of the
   six admitted theories has such a sort, and their tables are unchanged.
6. **Serialization.** The field has `#[serde(default)]`. The core is
   built at install and not stored, by Session D's reading; the node's
   tests are the check, on the node branch that moves the pin.
7. **Fifty-one places construct a `Category`** and each gained
   `scalar: None`, by a script, in 37 files.
8. **Checked**: `cargo check --all-targets` on `mettail-grammar-core`,
   `mettail-elab`, `prattail`, `mettail-lalr`, `mettail-oslf-image` and
   `rholang-codegen`. Clean except two errors in `rholang-codegen`'s
   test build, which are matches over the node's `models` types and do
   not involve this field. The rest of the workspace (`macros`,
   `testkit`, `runtime`, `rholang-runtime`, `dovetail` and others) was
   changed by the same script where it constructs a `Category` and was
   **not compiled**.
9. **Run**: `mettail-lalr`, 20 tests, with a new one for the kind and
   the literal rule.
