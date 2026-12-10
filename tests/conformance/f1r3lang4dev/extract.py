#!/usr/bin/env python3
"""Extract every lstlisting of f1r3lang4dev part1.tex and part2.tex, byte for byte.

usage: extract.py <f1r3lang4dev dir> <output dir> <publications commit>
"""
import hashlib, json, re, sys
import blake3  # pip install blake3
src, out, commit = sys.argv[1], sys.argv[2], sys.argv[3]

# Classification and notes, decided by reading (see docs/f1r3lang-ca/decisions/P2-1.md).
META = {
 ("part1", 1): ("pseudocode", "SQL, shown as an analogy; not f1r3lang.", None),
 ("part1", 2): ("fragment", "A receive with a where clause.",
   "Bindings for the free names `prey` and `Break`, and a definition of the predicate `Chi`."),
 ("part1", 3): ("fragment", "A send.", "Bindings for the free names `prey` and `spec`."),
 ("part1", 4): ("pseudocode", "Schema of a joined, grouped receive with metavariables and ellipses.", None),
 ("part1", 5): ("fragment", "The body of a rewrite rule (the COMM rule), without a label.",
   "A rule label, an enclosing `Rewrites` block and a `Theory` declaring PPar, PInput, POutput and NQuote, "
   "inside a `Module` (it is the rule RComm of part2-01)."),
 ("part1", 6): ("whole-program", "The shipped where-guard example; a closed process.", None),
 ("part1", 7): ("fragment", "The forager; closed under `new` for bel, prey and wall.",
   "Bindings for the free names `Break` and `Graze`, and definitions of `Chi`, `revise` and the condition `g`."),
 ("part2", 1): ("whole-program", "A complete `Theory` declaration (RhoCalc). Self-contained. The document says theories are declared inside a Module (part2.tex ll. 285-287) and this listing has none; whether the frontend accepts it without one is what the test records.", None),
 ("part2", 2): ("fragment", "An `Equations` block.",
   "An enclosing `Theory` declaring NQuote and PDrop, inside a `Module`."),
 ("part2", 3): ("fragment", "A `Rewrites` block for the lambda calculus.",
   "An enclosing `Theory` declaring App and Lam, inside a `Module`."),
 ("part2", 4): ("whole-program", "Three complete `Theory` declarations (EmptySet, Monoid, CommutativeMonoid). Self-contained. The document says theories are declared inside a Module (part2.tex ll. 285-287) and this listing has none; whether the frontend accepts it without one is what the test records.", None),
 ("part2", 5): ("fragment", "A complete `Theory` declaration (ParMonoid) with a qualified parameter.",
   "An enclosing `Module`, the import `\"UnivAlg.module\" as u`, and that module."),
 ("part2", 6): ("fragment", "A module skeleton; four theory bodies are elided as `{ ... }`.",
   "The four elided bodies and the imported UnivAlg.module. Otherwise a whole entry module."),
 ("part2", 7): ("fragment", "A complete `Theory` declaration (PricedPFLam) extending a parameter.",
   "An enclosing `Module` and a theory `PFLam` declaring the categories Term and HoleId."),
}
EXT = {"SQL": "sql", "mettail": "module", "rholang": "rho"}

entries = []
for part in ("part1", "part2"):
    raw = open(f"{src}/{part}.tex", "rb").read()
    lines = raw.split(b"\n")
    n, i = 0, 0
    while i < len(lines):
        m = re.match(rb"\\begin\{lstlisting\}(?:\[(.*)\])?\s*$", lines[i])
        if not m:
            i += 1; continue
        j = i + 1
        while lines[j].rstrip() != b"\\end{lstlisting}":
            j += 1
        n += 1
        opts = (m.group(1) or b"").decode()
        lm = re.search(r"language=(\w+)", opts)
        lang = lm.group(1) if lm else "rholang"   # \lstset{style=code,language=rholang}
        body = b"\n".join(lines[i + 1:j]) + b"\n"
        name = f"{part}-{n:02d}.{EXT[lang]}"
        open(f"{out}/{name}", "wb").write(body)
        kind, what, needs = META[(part, n)]
        entries.append({
            "id": f"{part}-{n:02d}", "file": name,
            "source_file": f"MeTTaIL4WorkingDev/f1r3lang4dev/{part}.tex",
            "environment_lines": [i + 1, j + 1],
            "content_lines": [i + 2, j],
            "listing_language": lang, "listing_options": opts,
            "kind": kind, "description": what, "needs": needs,
            "sha256": hashlib.sha256(body).hexdigest(),
            "blake3": blake3.blake3(body).hexdigest(),
        })
        i = j + 1

manifest = {
    "source_repository": "F1R3FLY-io/publications",
    "source_commit": commit,
    "note": "Each file is the text between \\begin{lstlisting} and \\end{lstlisting}, byte for byte, "
            "with a final newline. Line numbers are 1-based and inclusive. environment_lines includes "
            "the \\begin and \\end lines; content_lines does not.",
    "listings": entries,
}
json.dump(manifest, open(f"{out}/manifest.json", "w"), indent=2, ensure_ascii=False)
open(f"{out}/manifest.json", "a").write("\n")
print(len(entries), "listings")
