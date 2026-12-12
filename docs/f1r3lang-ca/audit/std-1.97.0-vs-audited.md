# Standard-library comparison for the checked profile: audited compiler vs stable 1.97.0

For review by Dylon. Prepared by an agent session (P0-2); nothing here is an audit result.

- Audited compiler: `2e2b193f8ada105f27608b7be81c293e0d7292cb` (nightly-2026-09-03), the commit `runtime/build.rs` accepts.
- Target compiler: `2d8144b7880597b6e6d3dfd63a9a9efae3f533d3` (stable 1.97.0, `rustc 1.97.0 (2d8144b78 2026-07-07)`).
- Source: `library/` from `rust-lang/rust` at each commit. The seven whole-file SHA-256 values
  recorded in the audit were checked against the audited checkout and all match.
- Scope: the ten audited files that differ substantially between the two compilers, and within
  them the items the audit cites. Nine further files differ only in attributes or syntax and six
  are byte-identical; they are listed at the end.

How to read a verdict:

- **identical**: the item's text is byte-for-byte the same.
- **same code**: it differs only in comments, attributes, whitespace, or where the `const`
  keyword sits in an `impl` header. This is a mechanical normalisation, not a judgement.
- **CODE DIFFERS**: something else changed. The diff is shown; this needs your eyes.

In every diff, `-` lines are stable 1.97.0 and `+` lines are the audited compiler.

## Summary of cited items

| File | Item | Verdict | Audited lines | 1.97.0 lines |
|---|---|---|---|---|
| `core/src/cmp.rs` | primitive `PartialEq` (macro `partial_eq_impl`) | same code | 2183-2189 | 1876-1881 |
| `core/src/cmp.rs` | integer `Ord::cmp` (macro `ord_impl`) | CODE DIFFERS | 2345-2372 | 2008-2033 |
| `core/src/cmp.rs` | `Ord for bool` | same code | 2387-2417 | 2048-2078 |
| `core/src/intrinsics/mod.rs` | `compare_bytes` contract (doc comment and declaration) | identical | 2381-2398 | 2320-2337 |
| `alloc/src/vec/mod.rs` | `Ord for Vec<T, A>` | identical | 4391-4396 | 4271-4276 |
| `alloc/src/vec/mod.rs` | `Vec::extend_trusted` | CODE DIFFERS | 4168-4198 | 4049-4078 |
| `alloc/src/string.rs` | `String` definition and its derives | identical | 350-355 | 350-355 |
| `alloc/src/string.rs` | `Hash for String` | identical | 2792-2797 | 2738-2743 |
| `alloc/src/alloc.rs` | `Global::alloc_impl_runtime` | CODE DIFFERS | 303-313 | 205-215 |
| `std/src/collections/hash/map.rs` | `HashMap::entry` | identical | 1012-1014 | 1013-1015 |
| `core/src/slice/cmp.rs` | `PartialEq<[U]> for [T]` | same code | 14-29 | 14-29 |
| `core/src/slice/cmp.rs` | `equal_same_length`, the impl cited at line 151 | identical | 151-159 | 151-159 |
| `core/src/slice/cmp.rs` | `chaining_impl` | identical | 214-235 | 214-235 |
| `core/src/slice/cmp.rs` | generic `SliceOrd::compare` | same code | 285-297 | 285-297 |
| `core/src/slice/cmp.rs` | bytewise `SliceOrd::compare` | same code | 323-345 | 323-345 |
| `alloc/src/slice.rs` | `ConvertVec::to_vec` for `TrivialClone` (flat copy) | same code | 444-460 | 444-460 |
| `core/src/slice/iter/macros.rs` | slice iterator `fold` | identical | 254-284 | 259-289 |
| `std/Cargo.toml` | `hashbrown` dependency selected by std | identical | 23-27 | 23-27 |

## `core/src/cmp.rs`

- SHA-256 audited: `aa1d810f0c36798492e3b17b10a85ac91c047c0020b9be5db86f1111b34e94be`
- SHA-256 1.97.0: `b8ae0403b4787172b39eef6a69cb3676846a956fa8b7d16defefb4a9d86ab195`
- Changed lines across the whole file, by kind: comment or doc 145, attribute 56, `const impl` spelling only 52, other code 143.

### primitive `PartialEq` (macro `partial_eq_impl`)

Cited by: AdmittedNativeLeafComparison.v: core/cmp.rs 2183

- Audited: lines 2183-2189. 1.97.0: lines 1876-1881.
- Verdict: **same code**

```diff
--- 1.97.0
+++ audited
@@ -1,5 +1,6 @@
-            impl const PartialEq for $t {
+            const impl PartialEq for $t {
                 #[inline]
                 fn eq(&self, other: &Self) -> bool { *self == *other }
+                // Override the default to use the primitive implementation for `!=`.
                 #[inline]
                 fn ne(&self, other: &Self) -> bool { *self != *other }
```

### integer `Ord::cmp` (macro `ord_impl`)

Cited by: AdmittedNativeLeafComparison.v: core/cmp.rs 2347

- Audited: lines 2345-2372. 1.97.0: lines 2008-2033.
- Verdict: **CODE DIFFERS**
- Agent's reading, unverified: the body of `cmp` is the same text. The audited macro also expands `min_max_impl!($t)` inside the impl (overrides of `min`, `max` and related methods), which 1.97.0 does not have.

```diff
--- 1.97.0
+++ audited
@@ -1,3 +1,3 @@
-            impl const Ord for $t {
+            const impl Ord for $t {
                 #[inline]
                 fn cmp(&self, other: &Self) -> Ordering {
@@ -24,3 +24,5 @@
                     }
                 }
+
+                min_max_impl!($t);
             }
```

### `Ord for bool`

Cited by: AdmittedNativeLeafComparison.v: core/cmp.rs 2389

- Audited: lines 2387-2417. 1.97.0: lines 2048-2078.
- Verdict: **same code**

```diff
--- 1.97.0
+++ audited
@@ -1,3 +1,3 @@
-    impl const Ord for bool {
+    const impl Ord for bool {
         #[inline]
         fn cmp(&self, other: &bool) -> Ordering {
```

## `core/src/intrinsics/mod.rs`

- SHA-256 audited: `64a11cbfa10ca427e3fe38782d0ab2e39a8615efdc1e7607cc52a621f4ff9c16`
- SHA-256 1.97.0: `5597770b61406e6caf49298f480494c2a0d1505c7d52e23a6b34443611925ea7`
- Changed lines across the whole file, by kind: comment or doc 255, attribute 158, `const impl` spelling only 0, other code 345.

### `compare_bytes` contract (doc comment and declaration)

Cited by: AdmittedNativeLeafComparison.v: core/intrinsics/mod.rs 2381-2398

- Audited: lines 2381-2398. 1.97.0: lines 2320-2337.
- Verdict: **identical**

## `alloc/src/vec/mod.rs`

- SHA-256 audited: `8ba76c41646ace56a193f46d9b1212a7dd5d654ae1816c9f1ba0a4f7b282080b`
- SHA-256 1.97.0: `93e3f8bad8de514ccd23c84d9c036405f32cf0b24c40e11f69f012b5264ad08e`
- Changed lines across the whole file, by kind: comment or doc 149, attribute 25, `const impl` spelling only 6, other code 132.

### `Ord for Vec<T, A>`

Cited by: AdmittedNativeLeafComparison.v: vec/mod.rs 4391

- Audited: lines 4391-4396. 1.97.0: lines 4271-4276.
- Verdict: **identical**

### `Vec::extend_trusted`

Cited by: NativeMapTrustedCollect.v: alloc/src/vec/mod.rs extend_trusted

- Audited: lines 4168-4198. 1.97.0: lines 4049-4078.
- Verdict: **CODE DIFFERS**
- Agent's reading, unverified: the same statements in the same order. In 1.97.0 `as_mut_ptr()` and `SetLenOnDrop::new` sit inside the `unsafe` block; in the audited source they sit just before it.

```diff
--- 1.97.0
+++ audited
@@ -9,7 +9,8 @@
             );
             self.reserve(additional);
+            let ptr = self.as_mut_ptr();
+            let mut local_len = SetLenOnDrop::new(&mut self.len);
+            // ignore-tidy-undocumented-unsafe
             unsafe {
-                let ptr = self.as_mut_ptr();
-                let mut local_len = SetLenOnDrop::new(&mut self.len);
                 iterator.for_each(move |element| {
                     ptr::write(ptr.add(local_len.current_len()), element);
```

## `alloc/src/string.rs`

- SHA-256 audited: `54406f6079961f804e948a69fe2030db8ae4b75cc18af15a548885dcafe75acd`
- SHA-256 1.97.0: `68d7464cc83b0064bac9b600b72b4feb7c90eb5efc92def549b7eb586c6537ed`
- Changed lines across the whole file, by kind: comment or doc 87, attribute 16, `const impl` spelling only 2, other code 99.

### `String` definition and its derives

Cited by: AdmittedNativeLeafComparison.v: alloc/string.rs 350

- Audited: lines 350-355. 1.97.0: lines 350-355.
- Verdict: **identical**

### `Hash for String`

Cited by: AdmittedKeyHashExecution.v: alloc/src/string.rs delegates

- Audited: lines 2792-2797. 1.97.0: lines 2738-2743.
- Verdict: **identical**

## `alloc/src/alloc.rs`

- SHA-256 audited: `41c7f678fb68d3a52d20399e96903716567b318dd9bbfc0da4e66a1b06f9b4d4`
- SHA-256 1.97.0: `afc8eece58d63942328cab563fad1b180b50afdadc9141d40e5d98a6df90cd70`
- Changed lines across the whole file, by kind: comment or doc 93, attribute 5, `const impl` spelling only 0, other code 18.

### `Global::alloc_impl_runtime`

Cited by: hashbag-native-admission.md: alloc.rs lines 303-314

- Audited: lines 303-313. 1.97.0: lines 205-215.
- Verdict: **CODE DIFFERS**
- Agent's reading, unverified: both returns build the same `NonNull<[u8]>` from the same pointer and the same length; 1.97.0 spells it `NonNull::slice_from_raw_parts(ptr, size)`, the audited source `ptr.cast_slice(size)`. The returned slice length is the requested size in both.

```diff
--- 1.97.0
+++ audited
@@ -1,10 +1,10 @@
     fn alloc_impl_runtime(layout: Layout, zeroed: bool) -> Result<NonNull<[u8]>, AllocError> {
         match layout.size() {
-            0 => Ok(NonNull::slice_from_raw_parts(layout.dangling_ptr(), 0)),
+            0 => Ok(layout.dangling_ptr().cast_slice(0)),
             // SAFETY: `layout` is non-zero in size,
             size => unsafe {
                 let raw_ptr = if zeroed { alloc_zeroed(layout) } else { alloc(layout) };
                 let ptr = NonNull::new(raw_ptr).ok_or(AllocError)?;
-                Ok(NonNull::slice_from_raw_parts(ptr, size))
+                Ok(ptr.cast_slice(size))
             },
         }
```

## `std/src/collections/hash/map.rs`

- SHA-256 audited: `8db811482220b0d8586619bd4f11bfea00939fa056ed0a1e7b383911efb73d03`
- SHA-256 1.97.0: `cbf632aaf647398c7e945c97b378d1a0e1dc82b05e2d56d16ab237f995536a37`
- Changed lines across the whole file, by kind: comment or doc 49, attribute 4, `const impl` spelling only 2, other code 30.

### `HashMap::entry`

Cited by: hashbag-native-admission.md: std map.rs around line 1012

- Audited: lines 1012-1014. 1.97.0: lines 1013-1015.
- Verdict: **identical**

## `core/src/slice/cmp.rs`

- SHA-256 audited: `5acefa12cd2853ab973a6fadbe219a71aa127c46939ec6ea7ea7761ba56680ee`
- SHA-256 1.97.0: `d5ca96805e94161924419f4adc57983076b997cfd565d22a504b2d2f9127c6af`
- Changed lines across the whole file, by kind: comment or doc 7, attribute 3, `const impl` spelling only 24, other code 34.

### `PartialEq<[U]> for [T]`

Cited by: AdmittedNativeLeafComparison.v: core/slice/cmp.rs 19

- Audited: lines 14-29. 1.97.0: lines 14-29.
- Verdict: **same code**

```diff
--- 1.97.0
+++ audited
@@ -1,3 +1,3 @@
-impl<T, U> const PartialEq<[U]> for [T]
+const impl<T, U> PartialEq<[U]> for [T]
 where
     T: [const] PartialEq<U>,
```

### `equal_same_length`, the impl cited at line 151

Cited by: AdmittedNativeLeafComparison.v: core/slice/cmp.rs 151

- Audited: lines 151-159. 1.97.0: lines 151-159.
- Verdict: **identical**

### `chaining_impl`

Cited by: AdmittedFltComparison.v: core/slice/cmp.rs 214

- Audited: lines 214-235. 1.97.0: lines 214-235.
- Verdict: **identical**

### generic `SliceOrd::compare`

Cited by: AdmittedFltComparison.v: core/slice/cmp.rs 285

- Audited: lines 285-297. 1.97.0: lines 285-297.
- Verdict: **same code**

```diff
--- 1.97.0
+++ audited
@@ -1,3 +1,3 @@
-impl<A: [const] Ord> const SliceOrd for A {
+const impl<A: [const] Ord> SliceOrd for A {
     default fn compare(left: &[Self], right: &[Self]) -> Ordering {
         let elem_chain = const |a, b| match Ord::cmp(a, b) {
```

### bytewise `SliceOrd::compare`

Cited by: AdmittedNativeLeafComparison.v: core/slice/cmp.rs 323

- Audited: lines 323-345. 1.97.0: lines 323-345.
- Verdict: **same code**

```diff
--- 1.97.0
+++ audited
@@ -1,3 +1,3 @@
-impl<A: [const] Ord + [const] UnsignedBytewiseOrd> const SliceOrd for A {
+const impl<A: [const] Ord + [const] UnsignedBytewiseOrd> SliceOrd for A {
     #[inline]
     fn compare(left: &[Self], right: &[Self]) -> Ordering {
```

## `alloc/src/slice.rs`

- SHA-256 audited: `51da0649b5fe1631e339a2ba1c7881ca29db08efadc3a2101383a4f35eee8d78`
- SHA-256 1.97.0: `b1f0a5f6e3d104d6176699cf05efdfe1725095cd984fdf4422ddc3093726361c`
- Changed lines across the whole file, by kind: comment or doc 9, attribute 1, `const impl` spelling only 0, other code 18.

### `ConvertVec::to_vec` for `TrivialClone` (flat copy)

Cited by: AdmittedCollectionComparisonOwnership.v: alloc/slice.rs 444-460

- Audited: lines 444-460. 1.97.0: lines 444-460.
- Verdict: **same code**

```diff
--- 1.97.0
+++ audited
@@ -4,8 +4,8 @@
                 let len = s.len();
                 let mut v = Vec::with_capacity_in(len, alloc);
-                // SAFETY:
-                // allocated above with the capacity of `s`, and initialize to `s.len()` in
-                // ptr::copy_to_non_overlapping below.
                 if len > 0 {
+                    // SAFETY:
+                    // allocated above with the capacity of `s`, and initialize to `s.len()` in
+                    // ptr::copy_to_non_overlapping below.
                     unsafe {
                         s.as_ptr().copy_to_nonoverlapping(v.as_mut_ptr(), len);
```

## `core/src/slice/iter/macros.rs`

- SHA-256 audited: `8db181ab6087b436dcc4c350efc7283ecc4912e34ca20d8bf7460fca5084c26c`
- SHA-256 1.97.0: `0ac47d295999ba8847d0df93557292fbad65d256db0c6521c396798d2e37677d`
- Changed lines across the whole file, by kind: comment or doc 7, attribute 0, `const impl` spelling only 0, other code 18.

### slice iterator `fold`

Cited by: NativeMapTrustedCollect.v: core/src/slice/iter/macros.rs 254-283

- Audited: lines 254-284. 1.97.0: lines 259-289.
- Verdict: **identical**

## `std/Cargo.toml`

- SHA-256 audited: `caa5a4748d5372fb9bcb32277830488fcbcb1dfa35db5ac6f6d1d8408e849f75`
- SHA-256 1.97.0: `ff5272b18cb16a9e67256a1045dc35d9d08ae38916a218f684a2ae2f4360f078`
- Changed lines across the whole file, by kind: comment or doc 0, attribute 0, `const impl` spelling only 0, other code 19.

### `hashbrown` dependency selected by std

Cited by: hashbag-native-admission.md: std/Cargo.toml (hashbrown 0.17.1)

- Audited: lines 23-27. 1.97.0: lines 23-27.
- Verdict: **identical**

## The other audited files

Byte-identical between the two compilers:
`core/src/slice/sort/stable/mod.rs`, `stable/drift.rs`, `stable/quicksort.rs`, `stable/merge.rs`,
`alloc/src/vec/set_len_on_drop.rs`, `core/src/iter/adapters/map.rs`.

Differ, and on a sampled look only in attributes, comments or `const impl` spelling (not reviewed
item by item):
`core/src/slice/sort/shared/smallsort.rs` and `shared/mod.rs` (one attribute rename each),
`core/src/hash/sip.rs`, `core/src/hash/mod.rs`, `std/src/hash/random.rs`,
`alloc/src/vec/spec_from_iter_nested.rs`, `spec_extend.rs`, `spec_from_iter.rs`,
`alloc/src/vec/partial_eq.rs` (the audited source adds `Cow` comparisons).

## What this comparison does not cover

- hashbrown 0.17.1 itself. Both compilers' `library/Cargo.lock` select 0.17.1, but the crate's
  `raw.rs`, `map.rs` and `rustc_entry.rs` were not hashed against the three recorded checksums.
- Items the audit relies on but cites only loosely or not at all. Only the eighteen items above
  were paired. The full diff of the ten files is in `std-1.97.0-vs-audited.diff` beside this file.
- Whether the audit's work counts are right. This compares source text; it does not re-derive a
  single count.
- Build properties of the stable release artefact (prebuilt std, no `optimize_for_size`).

## Reproducing

`stdcmp.py` beside this file regenerates both outputs from two checkouts of `library/`:

    python3 stdcmp.py AUDITED/library STABLE/library std-1.97.0-vs-audited.md std-1.97.0-vs-audited.diff

The trailing sections of this file ("The other audited files" onward) are appended by hand.
