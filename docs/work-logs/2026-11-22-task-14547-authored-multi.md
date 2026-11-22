# Task 14547: preserve authored Multi source meaning

The canonical and macro producers used the same `MultiBinder` payload for different source meanings.
The canonical `TypeExpr::Multi` means a List type.
The macro payload marks the domain of an explicit multiple scope.
The installed checker cannot recover this distinction from a shared payload.

The repair appends `AuthoredType::Multi` for the canonical producer.
The macro producer keeps `MultiBinder`.
The existing enum tags remain unchanged.
Grammar application binary interface (ABI) version 8 rejects old grammar artifacts through the existing admission check.

| Source payload | Raw reader result | Installed nominal meaning |
| --- | --- | --- |
| Canonical `Multi(inner)` | `Other(original)` | List of the exact inner type |
| Macro `MultiBinder(inner)` in an explicit multiple Arrow domain | `Other(original)` | Exact inner domain with the multiple flag |
| Macro `MultiBinder(inner)` elsewhere | `Other(original)` | Refusal |

The type checker preserves the original type handles.
It reads Refined types transparently and checks exact Base names, Function domains, results, and multiple flags.
It also checks collection kinds and ordered Map or PathMap key-value structure.
The expected sort comes from the installed signature domain at the selected semantic ordinal.

GuardBody has no authored type handle.
Its checker requires the exact name `mettail:sort:guard/1` and the source and image Opaque ABI `mettail:guard-value/1`.
The checker charges work before reads and string comparisons.
Neither checker publishes partial output after a refusal.

The [local model](../../formal/rocq/prattail_wpda_runtime/theories/AuthoredMultiTypeProjection.v) passed before the payload changes.
The [receipt](../../formal/rocq/prattail_wpda_runtime/evidence/20261121-authored-multi-r1/proof-before-rust.json) records compilation, 12 closed assumptions, and the kernel check.
The check took 15.162 seconds with a 2 GiB memory limit.
The model covers the exact Type edge, remap, refusal, raw identity, constructor distinction, and local semantic observations.
It does not prove the complete capture loop or the complete Rust type checker.

The [property map](../../formal/rocq/prattail_wpda_runtime/property-maps/AuthoredMultiTypeProjection.json) records each local law, reused nominal laws, exact source hashes, and test names.
The new generated properties use 64 cases each.
They cover payload edges, capture order, remap refusal, raw handles, canonical capture, nominal type checks, and resource refusal.
The existing wire-tag, stale-ABI, and macro capture controls remain in scope.

The focused batch has 71 distinct passing tests across core, Prattail, macros, elaboration, macro capture, and the installed runtime.
The runtime rerun passed all new argument-plan and nominal-type properties.
Its remaining reservation test initially omitted the added argument-plan debit.
The corrected test preserves the independent base reservation formula and includes the separately measured planner debit.
Exact work and byte limits, one-under refusal, and cancellation checks passed in the focused rerun.
The [validation index](../design/audits/task-14547-installed-argument-plan/index.json) records the exact receipts and proof logs.
Formatting and the scoped whitespace check passed.
