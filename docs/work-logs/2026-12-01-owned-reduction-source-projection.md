# Owned reduction source projection

Task 14700 preserves raw reduction results and selected source fields in one shared source graph.

The raw projection uses the original reduction fields. It retains actual captures, reordered inputs, repeated inputs, omitted inputs, and constants.

The selected projection keeps the original constructor layout. A selected Scope has one field. Its raw binder and body remain separate slots.

Public non-native values use raw source projections. Native results keep their actual DynamicValue variants. The retained source supplies selected observations to semantic consumers.

The native boundary needs concrete input variants. RuntimeHost handlers can inspect nested Term fields. Built-in operators also inspect scalar and collection variants.

One private mode extends the existing iterative clone worker. It restores old raw source shapes only for the native call. Ordinary Clone keeps source handles shared.

The temporary values do not enter retained storage. New synthetic heads keep their source representation. They receive no invented Core constructor ID.

The local model passed eleven laws and the kernel check. The checker used 512 MiB with no swap. The Rust results appear below.

ExactOldInput assumes exact reconstruction of each old input. The callback theorem preserves result, error, state, and invocation count under that premise.

The raw-field theorem proves local coordinate composition. Actual nested-value properties must establish the Rust reconstruction premise. Source-aware equality alone is not an adequate oracle.

TaggedReconstructionMachine concerns a different typed derivation machine. This task does not claim that model proves DynamicValue reconstruction.

The property map records exact files, laws, consumers, and results. Task 14699 reached its stable checkpoint at commit `26d19adf`.

The applied source contains three generated properties with 64 cases each. Two properties use the admitted authored provider and the original reduction worker as the raw-result oracle.

The native property records actual callback variants and nested fields. It checks shared synthetic children, restoration refusal, callback errors, and capability revocation.

The provider fixture reuses task 14702's admitted Bind source. It adds actual capture and Optional declarations without a new parser fixture.

The direct ordinary route supplies no captures. It refuses Text before source construction. The retained route stores the actual capture paths.

R7 exposed an incorrect selected-field expectation in both provider properties. The complete raw equality checks passed before that assertion failed.

The original layout places a selected top-level Scope after the capture. An Optional top-level parameter keeps its body occurrence before the capture. Each selected field has a separate Optional wrapper.

The correction compares exact field paths and the complete selected event sequence. It checks capture text, Scope identity, Bound coordinates, Optional presence, and all closing events.

Both 64-case properties retain the raw, native, and refusal assertions. Production code and checked models remain unchanged. Formatting and scoped diff checks passed. R8 passed both corrected properties in 100.73 seconds. The receipt records unchanged source.

The native-input property passed in R7. The 17 passing R7 action tests remain valid because their source files did not change. R8 adds the two corrected projection passes.

R7 also passed all 13 runtime-source tests and seven DynamicValue tests. The runtime-source group includes the extended existing heap control.

The heap control independently counts reduction-path capacities, field capacity, and the raw binder vector. A raw child shares its source allocation with other retained edges. Existing mixed lifecycle laws cover the complete child list and local capacity charges.

Receipts `rust-r7-check-1.json`, `rust-r7-check-2.json`, `rust-r7-check-3.json`, and `rust-r8-check-3.json` retain these results. They remain under `formal/rocq/prattail_wpda_runtime/evidence/20261128-owned-synthesized-actions-r1`.

The map records the corrected test hash and each receipt's source manifest. All prior failure receipts remain unchanged. No complete M1 acceptance is claimed.
