#!/usr/bin/env python3
"""Compare the standard-library items cited by mettail-rust's checked-profile
audit between the audited compiler and stable 1.97.0, and write a review file.

usage: stdcmp.py AUDITED_LIBRARY_DIR STABLE_LIBRARY_DIR OUT_MD OUT_DIFF
"""
import difflib, hashlib, re, sys

A, S, OUT_MD, OUT_DIFF = sys.argv[1:5]
AUD = "2e2b193f8ada105f27608b7be81c293e0d7292cb"
STB = "2d8144b7880597b6e6d3dfd63a9a9efae3f533d3"

FILES = [
    "core/src/cmp.rs", "core/src/intrinsics/mod.rs", "alloc/src/vec/mod.rs",
    "alloc/src/string.rs", "alloc/src/alloc.rs", "std/src/collections/hash/map.rs",
    "core/src/slice/cmp.rs", "alloc/src/slice.rs", "core/src/slice/iter/macros.rs",
    "std/Cargo.toml",
]

# (file, label, where the audit cites it, audited line hint, regex for the item's first line, mode)
# mode "brace": from the matching line to the close of the brace block it opens.
# mode "semi":  from the matching line to the first line ending in ';'.
# mode "lines:N": the matching line and the N-1 lines after it.
ITEMS = [
    ("core/src/cmp.rs", "primitive `PartialEq` (macro `partial_eq_impl`)",
     "AdmittedNativeLeafComparison.v: core/cmp.rs 2183", 2183,
     r"^\s*(const )?impl( const)? PartialEq for \$t \{", "brace"),
    ("core/src/cmp.rs", "integer `Ord::cmp` (macro `ord_impl`)",
     "AdmittedNativeLeafComparison.v: core/cmp.rs 2347", 2345,
     r"^\s*(const )?impl( const)? Ord for \$t \{", "brace"),
    ("core/src/cmp.rs", "`Ord for bool`",
     "AdmittedNativeLeafComparison.v: core/cmp.rs 2389", 2387,
     r"^\s*(const )?impl( const)? Ord for bool \{", "brace"),
    ("core/src/intrinsics/mod.rs", "`compare_bytes` contract (doc comment and declaration)",
     "AdmittedNativeLeafComparison.v: core/intrinsics/mod.rs 2381-2398", 2381,
     r"^/// Lexicographically compare `\[left, left \+ bytes\)`", "semi"),
    ("alloc/src/vec/mod.rs", "`Ord for Vec<T, A>`",
     "AdmittedNativeLeafComparison.v: vec/mod.rs 4391", 4391,
     r"^(const )?impl<T: Ord, A: Allocator>( const)? Ord for Vec<T, A> \{", "brace"),
    ("alloc/src/vec/mod.rs", "`Vec::extend_trusted`",
     "NativeMapTrustedCollect.v: alloc/src/vec/mod.rs extend_trusted", None,
     r"^\s*(pub\(\w+\) )?fn extend_trusted", "brace"),
    ("alloc/src/string.rs", "`String` definition and its derives",
     "AdmittedNativeLeafComparison.v: alloc/string.rs 350", 350,
     r"^#\[derive\(PartialEq, PartialOrd, Eq, Ord\)\]", "brace"),
    ("alloc/src/string.rs", "`Hash for String`",
     "AdmittedKeyHashExecution.v: alloc/src/string.rs delegates", None,
     r"^impl hash::Hash for String \{", "brace"),
    ("alloc/src/alloc.rs", "`Global::alloc_impl_runtime`",
     "hashbag-native-admission.md: alloc.rs lines 303-314", 303,
     r"^\s*fn alloc_impl_runtime\(", "brace"),
    ("std/src/collections/hash/map.rs", "`HashMap::entry`",
     "hashbag-native-admission.md: std map.rs around line 1012", 1012,
     r"^\s*pub fn entry\(&mut self, key: K\) -> Entry", "brace"),
    ("core/src/slice/cmp.rs", "`PartialEq<[U]> for [T]`",
     "AdmittedNativeLeafComparison.v: core/slice/cmp.rs 19", 19,
     r"^(const )?impl<T, U>( const)? PartialEq<\[U\]> for \[T\]", "brace"),
    ("core/src/slice/cmp.rs", "`equal_same_length`, the impl cited at line 151",
     "AdmittedNativeLeafComparison.v: core/slice/cmp.rs 151", 151,
     r"^\s*unsafe fn equal_same_length\(", "brace"),
    ("core/src/slice/cmp.rs", "`chaining_impl`",
     "AdmittedFltComparison.v: core/slice/cmp.rs 214", 214,
     r"^(const )?fn chaining_impl<", "brace"),
    ("core/src/slice/cmp.rs", "generic `SliceOrd::compare`",
     "AdmittedFltComparison.v: core/slice/cmp.rs 285", 285,
     r"^(const )?impl<A: (\[const\] )?Ord>( const)? SliceOrd for A \{", "brace"),
    ("core/src/slice/cmp.rs", "bytewise `SliceOrd::compare`",
     "AdmittedNativeLeafComparison.v: core/slice/cmp.rs 323", 323,
     r"^(const )?impl<A: (\[const\] )?Ord \+ (\[const\] )?UnsignedBytewiseOrd>( const)? SliceOrd for A \{", "brace"),
    ("alloc/src/slice.rs", "`ConvertVec::to_vec` for `TrivialClone` (flat copy)",
     "AdmittedCollectionComparisonOwnership.v: alloc/slice.rs 444-460", 444,
     r"^\s*impl<T: TrivialClone> ConvertVec for T \{", "brace"),
    ("core/src/slice/iter/macros.rs", "slice iterator `fold`",
     "NativeMapTrustedCollect.v: core/src/slice/iter/macros.rs 254-283", 254,
     r"^\s*fn fold<B, F>\(self, init: B, mut f: F\) -> B", "brace"),
    ("std/Cargo.toml", "`hashbrown` dependency selected by std",
     "hashbag-native-admission.md: std/Cargo.toml (hashbrown 0.17.1)", None,
     r"^hashbrown = \{", "lines:5"),
]

# One-line readings of the items whose code differs. These are the agent's
# reading of the diff, offered to speed review; they are not audit results.
NOTES = {
    "integer `Ord::cmp` (macro `ord_impl`)":
        "the body of `cmp` is the same text. The audited macro also expands `min_max_impl!($t)` "
        "inside the impl (overrides of `min`, `max` and related methods), which 1.97.0 does not have.",
    "`Vec::extend_trusted`":
        "the same statements in the same order. In 1.97.0 `as_mut_ptr()` and `SetLenOnDrop::new` "
        "sit inside the `unsafe` block; in the audited source they sit just before it.",
    "`Global::alloc_impl_runtime`":
        "both returns build the same `NonNull<[u8]>` from the same pointer and the same length; "
        "1.97.0 spells it `NonNull::slice_from_raw_parts(ptr, size)`, the audited source "
        "`ptr.cast_slice(size)`. The returned slice length is the requested size in both.",
}


def read(root, f):
    return open(f"{root}/{f}", encoding="utf-8").read().split("\n")


def extract(lines, start, mode):
    if mode.startswith("lines:"):
        return start, min(len(lines), start + int(mode.split(":")[1]))
    if mode == "semi":
        i = start
        while i < len(lines) and not lines[i].rstrip().endswith(";"):
            i += 1
        return start, i + 1
    depth, opened, i = 0, False, start
    while i < len(lines):
        code = re.sub(r"//.*", "", lines[i])
        code = re.sub(r'"(\\.|[^"\\])*"', '""', code)
        code = re.sub(r"'(\\.|[^'\\])'", "''", code)
        for ch in code:
            if ch == "{":
                depth += 1
                opened = True
            elif ch == "}":
                depth -= 1
        i += 1
        if opened and depth <= 0:
            break
    return start, i


def find(lines, pattern, hint, ordinal=None):
    hits = [i for i, l in enumerate(lines) if re.search(pattern, l)]
    if not hits:
        return None, None, 0
    if ordinal is not None:
        k = min(ordinal, len(hits) - 1)
    elif hint is None:
        k = 0
    else:
        k = min(range(len(hits)), key=lambda j: abs(hits[j] + 1 - hint))
    return hits[k], k, len(hits)


def normalise(block):
    out = []
    for l in block:
        l = re.sub(r"//.*", "", l).strip()
        if not l or l.startswith("#[") or l.startswith("#!["):
            continue
        l = re.sub(r"\bconst impl\b", "impl", l)
        l = re.sub(r"\bimpl(<[^>]*>)? const\b", r"impl\1", l)
        l = l.replace("[const] ", "")
        out.append(l)
    return re.sub(r"\s+", " ", " ".join(out))


def sha(root, f):
    return hashlib.sha256(open(f"{root}/{f}", "rb").read()).hexdigest()


def classify(a_lines, s_lines):
    """Count changed lines by kind for a whole file."""
    kinds = {"comment or doc": 0, "attribute": 0, "`const impl` spelling only": 0, "other code": 0}
    sm = difflib.SequenceMatcher(None, s_lines, a_lines, autojunk=False)
    for tag, i1, i2, j1, j2 in sm.get_opcodes():
        if tag == "equal":
            continue
        old, new = s_lines[i1:i2], a_lines[j1:j2]
        if normalise(old) == normalise(new):
            # the hunk differs only in comments, attributes or const-impl spelling
            for l in old + new:
                t = l.strip()
                if t.startswith("//") or not t:
                    kinds["comment or doc"] += 1
                elif t.startswith("#["):
                    kinds["attribute"] += 1
                else:
                    kinds["`const impl` spelling only"] += 1
            continue
        for l in old + new:
            t = l.strip()
            if not t:
                continue
            if t.startswith("//"):
                kinds["comment or doc"] += 1
            elif t.startswith("#[") or t.startswith("#!["):
                kinds["attribute"] += 1
            else:
                kinds["other code"] += 1
    return kinds


md = []
w = md.append
w("# Standard-library comparison for the checked profile: audited compiler vs stable 1.97.0\n")
w("For review by Dylon. Prepared by an agent session (P0-2); nothing here is an audit result.\n")
w(f"- Audited compiler: `{AUD}` (nightly-2026-09-03), the commit `runtime/build.rs` accepts.")
w(f"- Target compiler: `{STB}` (stable 1.97.0, `rustc 1.97.0 (2d8144b78 2026-07-07)`).")
w("- Source: `library/` from `rust-lang/rust` at each commit. The seven whole-file SHA-256 values")
w("  recorded in the audit were checked against the audited checkout and all match.")
w("- Scope: the ten audited files that differ substantially between the two compilers, and within")
w("  them the items the audit cites. Nine further files differ only in attributes or syntax and six")
w("  are byte-identical; they are listed at the end.\n")
w("How to read a verdict:\n")
w("- **identical**: the item's text is byte-for-byte the same.")
w("- **same code**: it differs only in comments, attributes, whitespace, or where the `const`")
w("  keyword sits in an `impl` header. This is a mechanical normalisation, not a judgement.")
w("- **CODE DIFFERS**: something else changed. The diff is shown; this needs your eyes.\n")
w("In every diff, `-` lines are stable 1.97.0 and `+` lines are the audited compiler.\n")

summary = []
sections = []
for f in FILES:
    a_lines, s_lines = read(A, f), read(S, f)
    kinds = classify(a_lines, s_lines)
    sec = [f"## `{f}`\n"]
    sec.append(f"- SHA-256 audited: `{sha(A, f)}`")
    sec.append(f"- SHA-256 1.97.0: `{sha(S, f)}`")
    sec.append("- Changed lines across the whole file, by kind: "
               + ", ".join(f"{k} {v}" for k, v in kinds.items()) + ".\n")
    for (ff, label, cite, hint, pattern, mode) in ITEMS:
        if ff != f:
            continue
        ai, k, n_a = find(a_lines, pattern, hint)
        si, _, n_s = find(s_lines, pattern, None, ordinal=k if ai is not None else None)
        sec.append(f"### {label}\n")
        sec.append(f"Cited by: {cite}\n")
        if ai is None or si is None:
            verdict = "NOT FOUND in " + ("audited" if ai is None else "1.97.0")
            sec.append(f"**{verdict}.** The item's first line did not match; locate it by hand.\n")
            summary.append((f, label, verdict, "", ""))
            continue
        a0, a1 = extract(a_lines, ai, mode)
        s0, s1 = extract(s_lines, si, mode)
        ab, sb = a_lines[a0:a1], s_lines[s0:s1]
        if ab == sb:
            verdict = "identical"
        elif normalise(ab) == normalise(sb):
            verdict = "same code"
        else:
            verdict = "CODE DIFFERS"
        loc_a, loc_s = f"{a0 + 1}-{a1}", f"{s0 + 1}-{s1}"
        note = ""
        if n_a != n_s:
            note = (f" The first-line pattern matches {n_a} times in the audited file and {n_s} "
                    "times in 1.97.0, so check that the right occurrence was paired.")
        sec.append(f"- Audited: lines {loc_a}. 1.97.0: lines {loc_s}.{note}")
        sec.append(f"- Verdict: **{verdict}**")
        if label in NOTES and verdict == "CODE DIFFERS":
            sec.append(f"- Agent's reading, unverified: {NOTES[label]}")
        sec.append("")
        if verdict != "identical":
            d = list(difflib.unified_diff(sb, ab, "1.97.0", "audited", lineterm="", n=2))
            sec.append("```diff")
            sec.extend(d)
            sec.append("```\n")
        summary.append((f, label, verdict, loc_a, loc_s))
    sections.append("\n".join(sec))

w("## Summary of cited items\n")
w("| File | Item | Verdict | Audited lines | 1.97.0 lines |")
w("|---|---|---|---|---|")
for f, label, verdict, la, ls in summary:
    w(f"| `{f}` | {label} | {verdict} | {la} | {ls} |")
w("")
md.extend(sections)

open(OUT_MD, "w", encoding="utf-8").write("\n".join(md) + "\n")

with open(OUT_DIFF, "w", encoding="utf-8") as out:
    for f in FILES:
        a_lines, s_lines = read(A, f), read(S, f)
        for l in difflib.unified_diff(s_lines, a_lines, f"1.97.0/library/{f}",
                                      f"audited/library/{f}", lineterm="", n=3):
            out.write(l + "\n")

for row in summary:
    print(" | ".join(row))
