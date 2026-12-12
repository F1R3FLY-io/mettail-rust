# Inert withheld subterms

Status: implemented in grammar-core, prattail and dovetail-runtime. No
generated language declares a withheld field yet (§11).

This document describes how a semantic signature marks a field as inert, how a
term image carries that field, and how a machine image projects it as one leaf
that holds the canonical bytes of each withheld subterm. It covers records
12066 ("Represent inert typed withheld subterms in the semantic machine") and
the shared-codec part of record 12067 ("Encode and reconstruct withheld fields
with the shared codec") of milestone 7397. The
[complete host profile](complete-host-profile.md) uses these forms to describe
a host grammar.

| Component | Code | Tests |
|---|---|---|
| Signature and term image | [`semantic_term.rs`](../src/semantic_term.rs) | [`semantic_term/withheld_tests.rs`](../src/semantic_term/withheld_tests.rs) |
| Machine image | [`semantic_machine.rs`](../src/semantic_machine.rs) | [`semantic_machine_withheld_tests.rs`](../src/semantic_machine_withheld_tests.rs) |
| Dovetail loader | [`semantic_machine_projection.rs`](../../dovetail-runtime/src/semantic_machine_projection.rs) | the module tests |
| Kernel views | [`semantic_transition_kernel.rs`](../../dovetail-runtime/src/semantic_transition_kernel.rs) | the module tests |
| Grammar bridge | [`grammar_core_bridge.rs`](../../prattail/src/grammar_core_bridge.rs) | the module tests |
| Formal model | [`HostProfileInertLeaf.v`](../../formal/rocq/runtime_grammar/theories/HostProfileInertLeaf.v), [`InertFieldProjection.v`](../../formal/rocq/runtime_grammar/theories/InertFieldProjection.v) | `make -C formal check-capped FORMAL_CAPPED_TARGET=rocq-runtime-grammar` |

## 1. Terms used in this document

| Term | Meaning |
|---|---|
| Category | A sort of the grammar (`CategoryId`). |
| Operator | A semantic operator of a category (`SemanticOperatorDeclV1`): a constructor, a stable discriminant, a label, an origin, an optional payload atom and an ordered list of field schemas. |
| Semantic signature | The operators and atom schemas of a language, with an ABI number (`SemanticSignatureV1`). |
| Field schema | The type of one field (`SemanticFieldSchemaV1`), for example `Child { category }`, `Sequence { element }` or `Scope { domain, body, … }`. |
| Term image | A term as a flat arena (`SemanticTermImageV1`). The nodes are in post-order: each node is an operator with its field values, and a reference names an earlier node. The image lists its roots. |
| Subterm of a node | The node and every node that it reaches through its fields. |
| E-graph, e-node, e-class | The equality graph of Dovetail. An e-node is an operator applied to child e-classes. An e-class is a set of equal e-nodes. A union-find function $`\mathrm{find}`$ names the representative of each e-class ([egg](#12-references)). |
| Machine image | The templates (`SemanticMachineImageV1`) that project each operator and field of a term image to machine nodes. The Dovetail loader adds machine nodes to an e-graph as e-nodes. |
| Template | A machine operator with a stable discriminant (`MachineOperatorTemplateV1`). |
| Inert edge | A field position where no rewrite step applies and no e-class merge propagates. |
| Inert operator | An operator whose origin is `InertGrammarProduction`. |
| Inert category | A category whose operators are all inert. It holds closed data. |
| Withheld field | A field whose schema is `Withheld { category, shape }`. It is an inert edge. |
| Shape | The value form of a withheld field: `Single`, `Optional`, `Sequence` or `OptionalSequence` (`SemanticWithheldShapeV2`). |
| Canonical subterm bytes | The bytes $`\mathrm{bytes}(t)`$ of §5, a function of the subterm $`t`$ only. |
| Frame | `u32 LE length ‖ bytes`: one length-prefixed byte string. |
| Context-reachable node | A node that a root reaches through fields that are not withheld. |
| ABI | The version number of an encoded form. A decoder admits only the ABIs that it knows. |
| postcard | The serde binary format of signatures and images. It encodes an enum variant as its index ([postcard](#12-references)). |

## 2. Why a withheld field is a leaf

The key of an e-node is its operator and the representatives of its child
e-classes. For an operator $`f`$ with the child e-classes
$`c_1, \ldots, c_n`$, the key is

```math
\mathrm{key}_{\mathrm{find}}(f, c_1, \ldots, c_n) = \bigl(f, \mathrm{find}(c_1), \ldots, \mathrm{find}(c_n)\bigr)
```

Suppose that position $`i`$ of $`f`$ holds a child e-class, and that the
e-graph merges two e-classes $`a`$ and $`b`$, so $`\mathrm{find}(a) = \mathrm{find}(b)`$.
Then $`f(\ldots, a, \ldots)`$ and $`f(\ldots, b, \ldots)`$ have the same key,
so they are the same e-node. Congruence closure works this way
([Nelson and Oppen](#12-references)): equal children make equal parents. A
merge below position $`i`$ always reaches the parent.

**Theorem W1.** For an e-graph to withhold propagation at a position, that
position must not hold a child e-class. The theorem is
`withholding_requires_severance` in
[`CongruenceWithholding.v`](../../dovetail/formal/rocq/theories/Lowering/CongruenceWithholding.v),
restated for the term model in section 6 of
[`HostProfileInertLeaf.v`](../../formal/rocq/runtime_grammar/theories/HostProfileInertLeaf.v).
The same files prove that the severed form works: a position that holds the
canonical bytes of its subterm has equal keys only for equal subterms
(`severed_payload_key_injective`), and its key does not depend on
$`\mathrm{find}`$ (`inert_key_ignores_union_find`).

**Relation to declared withholding.** The typed lowering of the `language!`
macro already realizes W1 for a declared withholding premise
(`| S ~/> T |- …`): it lowers the position to a `FieldWithheld<Category>`
leaf, and its generated inverse reconstructs the value.
[Dovetail congruence closure and explicit withholding](../../macros/docs/codegen/congruence-closure.md#2-representation-theorem)
describes that lowering, its classification of withheld positions and its
proofs. The semantic signature and the machine image had no form for such a
position; this document adds the neutral form, the `Withheld` field.

So the machine image projects a withheld field as one leaf whose payload holds
canonical subterm bytes. It never projects the field as a child edge. Two
requirements follow:

- No rewrite and no merge reaches below the field.
- The bytes are context-free and injective (§5). Two occurrences of one
  subterm in different terms must give the same leaf, and different subterms
  must give different leaves.

**Example.** The tests use the language `Withheld`. It has the object category
`Term` and the inert category `Data`. The operator `Term::Call` has the shape
of a method call: a withheld receiver and an ordered argument sequence.

```text
Withheld::Term::Call(receiver: Withheld { Term, Single }, arguments: Sequence { Term })
```

In the term `Call(Branch(Leaf 1), [Leaf 2])`, the receiver `Branch(Leaf 1)` is
inert. No rule rewrites `Leaf 1` inside the receiver, and a merge of `Leaf 1`
with another term does not change the `Call` e-node. The argument `Leaf 2` is
an evaluation context, as before. Figure 1 shows the three representations.

![One withheld field in the term image, the machine image and the e-graph](inert-withheld-subterms.svg)

The editable [PlantUML source](inert-withheld-subterms.puml) is beside the
figure.

## 3. The signature: ABI 2 and the inert rules

### 3.1 Appended forms

The first three rows are variants appended to existing enums, so every
earlier variant keeps its index. The shape enum of the last row is new.

| Form | Type | Meaning |
|---|---|---|
| `InertGrammarProduction(ProductionId)` | `SemanticOperatorOriginV1` | An inert operator. It is checked against the grammar like `GrammarProduction`. |
| `Rational`, `FixedPoint` | `SemanticBuiltinAtomV1` | Exact rational and fixed-point atoms (§3.4). |
| `Withheld { category, shape }` | `SemanticFieldSchemaV1` | A withheld field (§4). |
| `Single`, `Optional`, `Sequence`, `OptionalSequence` | `SemanticWithheldShapeV2` (new) | The shape of a withheld field. |

### 3.2 One valid ABI for each signature

`SEMANTIC_SIGNATURE_ABI_V2` is 2. `SemanticSignatureV1::required_abi` gives the
one ABI that admits a signature $`\Sigma`$:

```math
\mathrm{required\_abi}(\Sigma) =
\begin{cases}
2 & \text{if } \Sigma \text{ uses a form of section 3.1,}\\
1 & \text{otherwise.}
\end{cases}
```

`SemanticSignatureV1::validate` compares the stored `abi` with it:

| Stored `abi` | Uses a form of §3.1 | Result |
|---|---|---|
| 1 | no | admitted |
| 2 | yes | admitted |
| 1 | yes | `RequiresAbiV2` |
| 2 | no | `UnnecessaryAbiV2` |
| any other value | either | `UnsupportedAbi(abi)` |

**Rationale.** postcard writes an enum variant as its index. An appended
variant gets a new index, and every earlier variant keeps its index, so a
value that uses only earlier variants keeps its bytes. The formal model proves
this for signature rows (`v1_signature_bytes_preserved`,
`abi_1_signature_keeps_its_v1_bytes`). Because each signature has exactly one
valid ABI, the bytes and the fingerprint of every V1 signature stay unchanged,
and code that admits only ABI 1 refuses a V2 signature at its ABI number.

### 3.3 The inert rules

`validate` checks three rules after the existing checks
(`validate_inert_edges`):

1. **Agreement.** Either every operator of a category is inert, or none is.
   Otherwise the result is `MixedInertCategory(category)`.
2. **Withheld access.** A non-inert operator reaches an inert category only
   through a `Withheld` field. A field schema that names an inert category in
   another way gives `InertCategoryNotWithheld { operator, field }`. The
   checked schemas are `Child`, `Optional`, `Variable`, `Sequence`,
   `OptionalSequence`, `Collection` (key and value), `PathMap` (key and
   value), `Scope` and `OptionalScope` (domain and body).
3. **Free inside.** The fields of an inert operator are not restricted. The
   inert operator is itself withheld at its parent, so its fields are inside a
   leaf.

**Rationale.** The formal model defines one step as a root rule closed under
evaluation contexts whose hole is never at a withheld position. Rule 2 is the
well-formedness rule `inert_positions_withheld` of the model: under an
operator whose result is not inert, a field of inert sort is withheld. The
model checker of the rule is proven equal to it
(`inert_positions_withheldb_spec`). With the rule, no step lies below an
inert edge (`no_step_below_inert_edge`), and closed data below an object is
never rewritten (`closed_data_below_an_object_is_never_rewritten`).

### 3.4 Rational and FixedPoint atoms

The atom bytes are the bytes of the theory literals `BigRat` and `FixedPoint`
without their tag byte. The literal forms are those of the
[exact native literal contract](../../docs/architecture/exact-native-ddl-literal-contract.md).

| Atom | Bytes | Canonical form |
|---|---|---|
| `Rational` | `u64 LE length ‖ numerator ‖ u64 LE length ‖ denominator` | Both integers are minimal signed big-endian (two's complement). The denominator is positive. The fraction is in lowest terms. |
| `FixedPoint` | `u64 LE length ‖ unscaled ‖ u32 LE scale` | The unscaled integer is minimal signed big-endian. The scale is kept as written. |

For a rational with numerator $`n`$ and denominator $`d`$, the canonical form
requires

```math
d > 0 \quad\text{and}\quad \gcd\bigl(\lvert n\rvert, d\bigr) = 1 .
```

The checks reuse `is_canonical_big_rational` and
`is_canonical_signed_big_endian` of the theory image. A non-canonical atom is
refused.

## 4. The term image

The term image ABI stays 1. A withheld field takes the V1 field value that its
shape names:

| Shape | Field value | Number of referenced nodes |
|---|---|---|
| `Single` | `Child(node)` | 1 |
| `Optional` | `Optional(Some(node))` or `Optional(None)` | 1 or 0 |
| `Sequence` | `Sequence(nodes)` | any |
| `OptionalSequence` | `OptionalSequence(Some(nodes))` or `OptionalSequence(None)` | any, or none |

Admission refuses two cases:

- Another value form gives `WithheldShapeMismatch`.
- A referenced node of another category gives `WithheldCategoryMismatch`.

The existing reachability and scope checks work on field values, not on
schemas. So a withheld subterm is checked inside the enclosing term, like any
other subterm.

## 5. Canonical subterm bytes

### 5.1 Definition

Let $`t`$ be the subterm at a node of a verified term image, and let
$`v_1, \ldots, v_k`$ be the canonical post-order arena of $`t`$ taken alone.
The root of $`t`$ is the only node of maximal height, so it is $`v_k`$. The
canonical subterm bytes are

```math
\mathrm{bytes}(t) = \mathrm{u32}_{\mathrm{LE}}(k) \;\Vert\; \mathrm{node}(v_1) \;\Vert\; \cdots \;\Vert\; \mathrm{node}(v_k)
```

where $`\mathrm{node}`$ is the node encoding of the term image:
`u32 LE operator ‖ payload flag (0, or 1 ‖ atom) ‖ u32 LE field count ‖ field*`.
A node takes at least 9 bytes. The subterm bytes have no magic, no ABI, no
fingerprint and no root list: the root is the last node.

`SemanticTermImageV1::subterm_canonical_bytes(root, memo, budget)` computes
them.

### 5.2 Algorithm

The procedure has five parts. Each part is described where it is used.

```text
⟨subterm canonical bytes⟩ ≡
    procedure SUBTERM-BYTES(image, root, memo, budget)
        ⟨return a memo hit⟩
        ⟨collect the members of the subterm⟩
        ⟨number the members densely⟩
        ⟨canonicalize the subterm alone⟩
        ⟨encode, charge, memoize⟩
```

A second request for the same root gives the same bytes, so the procedure
returns a memo hit first and charges nothing for it.

```text
⟨return a memo hit⟩ ≡
        if root ∈ keys(memo) then return memo[root]
```

The walk is iterative, so a deep subterm cannot exhaust the stack. A reference
always names an earlier node, so ascending index order is a post-order.

```text
⟨collect the members of the subterm⟩ ≡
        members ← ∅ ; pending ← [root]
        while pending ≠ [] do
            v ← pop(pending)
            if v ∉ members then
                members ← members ∪ {v}
                push every node that a field of v references onto pending
        members ← members in ascending order
        charge |members| nodes to budget
```

The members are numbered again from 0. A reference to member $`r`$ becomes the
rank of $`r`$ in `members`, found by binary search.

```text
⟨number the members densely⟩ ≡
        for each v in members do
            append v to nodes, with each reference r replaced by rank(r, members)
```

The canonical order of an enclosing arena depends on the enclosing term,
because exact node descriptors carry child indices. So the subterm is
canonicalized alone, with the unchanged `canonicalize_well_formed`.

```text
⟨canonicalize the subterm alone⟩ ≡
        arena ← canonicalize_well_formed(image with nodes, root = last node)
```

The length is known before the output is written, so the output is allocated
once.

```text
⟨encode, charge, memoize⟩ ≡
        length ← 4 + Σ_{n ∈ arena} encoded_node_len(n)
        charge length bytes to budget
        out ← u32_le(|arena|) ‖ node(arena[0]) ‖ … ‖ node(arena[k − 1])
        memo[root] ← out
        return out
```

For $`m`$ members with $`e`$ references in total, the collection and the
numbering take $`O((m + e) \log m)`$ time and $`O(m + e)`$ space, plus the
cost of the existing canonicalizer on $`m`$ nodes. The output takes
$`O(\mathrm{length})`$ space.

### 5.3 Laws

The formal model proves three laws of the inert payload. The Rust tests check
them on the implementation (§9).

- **Context-free.** For every context $`C`$ whose hole is a withheld position
  of category $`c`$, the machine image of $`C[t]`$ holds at the hole the leaf of
  category $`c`$ with payload $`\mathrm{bytes}(t)`$
  (`inert_payload_context_free`). The bytes do not depend on the enclosing
  term (`inert_payload_ignores_the_enclosing_term`).
- **Injective.** Decoding the bytes of $`t`$ gives $`t`$
  (`inert_payload_injective`). So equal bytes mean equal subterms
  (`equal_inert_payloads_are_equal_terms`).
- **Canonical.** If bytes $`b`$ decode to $`t`$, then $`b = \mathrm{bytes}(t)`$
  (`decode_payload_is_canonical`). No second encoding of a subterm is admitted.

```math
\mathrm{decode}(\mathrm{bytes}(t)) = t
\qquad\text{and}\qquad
\mathrm{decode}(b) = t \;\Rightarrow\; b = \mathrm{bytes}(t)
```

### 5.4 Memo and budget

- `SemanticSubtermMemoV2` maps a root node index to its bytes
  (`Arc<[u8]>`). The keys are node indices, so one memo is valid for one term
  image. The caller keeps that contract.
- `SemanticSubtermBudgetV2 { remaining_nodes, remaining_bytes }` bounds the
  work. A charge that exceeds it gives `LimitExceeded("subterm nodes")` or
  `LimitExceeded("subterm bytes")`. A memo hit charges nothing.

A machine projection makes one memo and one budget. Its budget is
`max_projected_nodes` nodes and `max_projected_payload_bytes` bytes of the
projection limits, so a large withheld subterm cannot cost more than the
projection limits allow.

### 5.5 Type-directed decoding

`decode_subterm(bytes, category, signature, grammar, bindings, limits)` returns
a `SemanticSubtermV2 { nodes, root }`. The caller names the category that the
enclosing `Withheld` field declares, so the decoding is type-directed. The
checks run in this order:

1. The signature is valid.
2. The input is at most `max_encoded_bytes` long.
3. The count is at most the input length divided by 9 (`Truncated`), and it
   is at least 1 (`EmptySubterm`).
4. Each node decodes, and no byte follows the last node (`TrailingBytes`).
5. The nodes pass the admission checks of a whole term image (`admit_nodes`).
6. The last node has the expected category (`SubtermCategory { expected, actual }`).
7. Every node is reachable from the last node (`UnreachableNode`).
8. The arena is a fixed point of canonicalization (`NonCanonicalArena`).

The decoder does not check scope uses. Variable coordinates are relative
([de Bruijn](#12-references)), so a withheld subterm can use a binder of the
enclosing term, and its bytes stay context-free. The caller checks scope uses
after it puts the subterm into a term. The test
`a_withheld_subterm_keeps_the_binders_of_the_enclosing_term` shows both sides:
the open subterm decodes, and the same nodes as a whole image give
`UnboundVariable`.

## 6. The machine image: ABI 2 and the withheld leaf

### 6.1 Projection form and codec

`MachineFieldProjectionV1::Withheld { leaf, none }` projects a `Withheld`
field. `SEMANTIC_MACHINE_IMAGE_ABI_V2` is 2, and the machine image has the ABI
rule of §3.2: ABI 2 exactly when a field projection is `Withheld`
(`RequiresAbiV2`, `UnnecessaryAbiV2`, `UnsupportedAbi`).

The codec writes the form with tag 18:

```text
18 ‖ leaf template ‖ u8 flag ‖ [none template, when the flag is 1]
```

The decoder admits tag 18 only under ABI 2. A decoder of ABI 1 refuses it with
`InvalidTag(18)`.

### 6.2 Validation

`SemanticMachineImageV1::validate` adds these checks:

- A `Withheld` projection pairs only with a `Withheld` schema.
- `none` is present exactly for the shapes `Optional` and `OptionalSequence`.
- The `none` template and the `leaf` template have different stable
  discriminants (`IncompatibleTemplateReuse`). So an absent value never has
  the key of a present one.
- The leaf template has the role `Withheld(category, shape)`, and the none
  template the role `WithheldNone(category, shape)`. One template has one
  role, so one leaf template names one category and one shape.

The checks of the none template are the premise `inert_projection_valid` of
the losslessness theorems of the model
([`InertFieldProjection.v`](../../formal/rocq/runtime_grammar/theories/InertFieldProjection.v)).

### 6.3 Projection

Under ABI 2, `project` gives a machine node only to the context-reachable
nodes: the roots and every node that a field other than a `Withheld` field
reaches (`context_reachable_nodes`). A node that occurs only inside withheld
subterms has no machine node. Its `source_roots` entry is
`SEMANTIC_MACHINE_UNPROJECTED_SOURCE` (`u32::MAX`), and a machine reference to
it is refused (`ProjectedReference`). A node that is both withheld and
context-reachable keeps its machine node. The builder never gives a machine
node the index `u32::MAX`. Under ABI 1 every node is projected, as before.

For a withheld field with referenced nodes $`t_1, \ldots, t_m`$ in field order,
the projection pushes the leaf template with one payload segment and no
children:

```math
\mathrm{payload} = \mathrm{u32}_{\mathrm{LE}}(m) \;\Vert\; \bigl\Vert_{j=1}^{m} \bigl(\mathrm{u32}_{\mathrm{LE}}(\lvert b_j\rvert) \;\Vert\; b_j\bigr),
\qquad b_j = \mathrm{bytes}(t_j)
```

The parent lists the leaf among its children. An absent `Optional` or
`OptionalSequence` value pushes the none template, with no payload and no
children. The payload bytes count towards `max_projected_payload_bytes`.

### 6.4 Recovery

`withheld_payload_frames(payload, shape)` splits a leaf payload into its
frames. It refuses a count that the shape cannot produce
(`InvalidWithheldPayload`): `Single` and `Optional` need exactly one frame,
because an absent optional value is the none template. It also refuses a
count above the payload length divided by 4 (`LimitExceeded`), a short frame
(`Codec(Truncated)`) and trailing bytes (`TrailingBytes`). Each frame then
decodes with `decode_subterm` and the category of the field (§5.5).

The projection is lossless up to the content of the withheld subterms:
category and shape (the role of the template), presence (the none template),
and the canonical bytes of each subterm in field order. The arena index of a
withheld root is not recoverable, and theorem W1 requires that: the leaf holds
no reference. The model proves losslessness in this form
(`inert_field_projection_is_lossless`, `withheld_leaf_recovers_the_subterms`,
`decode_frames_is_canonical`), and that the leaf has no child edge
(`withheld_projection_has_no_child_edge`, `withheld_roots_are_not_child_edges`).

![Projection and recovery of a withheld field](inert-withheld-projection.svg)

The editable [PlantUML source](inert-withheld-projection.puml) is beside the
figure.

## 7. Consumers

### 7.1 Dovetail loader

`load_semantic_machine_term` admits the sentinel in `source_roots`; any other
entry must still name a machine node (`Root`). `SemanticEGraphProjection::source_class`
returns `None` for the sentinel, as for an index outside the table. The
[source coordinate contract](rewrite-families.md#source-coordinates-during-installed-value-adoption)
describes the table.

### 7.2 Kernel views

The positional native view of the semantic transition kernel
(`theory_positional_native_view`) decodes more forms. Its work charge covers
the new children and payload bytes.

| Form | View | Work charged |
|---|---|---|
| Bytes literal | `RuntimeLiteralRef::Bytes(&[u8])` | one unit for each byte |
| Float literal | `RuntimeLiteralRef::FloatBits(u64)`, the binary64 bits, so every NaN payload stays distinct | none beyond the node |
| Unit literal | `RuntimeLiteralRef::Unit` | none beyond the node |
| List, Bag, Set or Map node | `TheoryPositionalNativeView::Collection { sort, element, kind, children }`; a Map entry is a pair child | one unit for each child |
| Product node | `TheoryPositionalNativeView::Product { sort, children }` | one unit for each child |
| PathMap node | no view: `Ok(None)`, because its first child is a mode marker | none beyond the node |

The heads of collection and product nodes are read by the stored-field decoder
of the kernel, `StoredFieldHead::decode`. The view adds only its checks against
the expected sort: the collection kind and element sort, the key sorts of a
Map, and the factor count of a Product. A malformed head or a mismatch gives
`InvalidImageEvidence`. The positional native encoding also covers Bytes,
FloatBits and Unit literals, with the bytes of the existing writer.
[Installed FLT judgments](../../docs/architecture/installed-flt-judgments.md#borrowed-positional-and-native-kernel-view)
describes the view contract.

### 7.3 Grammar bridge

`lower_carrier` lowers a `Vec<u8>` carrier (also `std::vec::Vec<u8>` and
`Vec < u8 >`) to the exact `Bytes` carrier. Before, the collection-prefix rule
lowered it to a List of `u8`. Other vectors, such as `Vec<u16>`, stay Lists.
Rholang is the only generated language with a `Vec<u8>` carrier (its `Bytes`
category), so its grammar and semantic fingerprints change with this lowering.

### 7.4 Paths that keep their refusals

- The S-expression display and the reflected native value of
  [`installed_flt.rs`](../../rholang-runtime/src/installed_flt.rs) have no
  form for the new views. They refuse them with the error texts that they gave
  before the views existed.
- The V2 compound profile generator refuses a selected host route with a
  withheld field, and an inverse route with an inert origin
  ([`semantic_adapter.rs`](../../macros/src/gen/runtime/dovetail_report/semantic_adapter.rs),
  [`reconstruct.rs`](../../macros/src/gen/runtime/dovetail_report/reconstruct.rs)).

## 8. Compatibility of V1 bytes

- Every new form of the signature and of the machine image is appended, and an
  image that uses none of them keeps ABI 1 (§3.2, §6.1). So every V1 signature
  and every V1 machine image keeps its bytes and its fingerprint.
- [`semantic_v1_golden.rs`](../../languages/tests/semantic_v1_golden.rs) pins,
  for every generated language except Rholang, the semantic key ABI, the
  grammar length and fingerprint, and the length and BLAKE3 digest of the
  exact signature and machine-image bytes. `METTAIL_BLESS=1` writes the golden
  file `languages/tests/golden/semantic_v1.txt`.

## 9. Proof and property map

The Rocq laws state language semantics. They do not model the Rust code; the
tests check the Rust code against each law.

| Law (Rocq) | Rust check | Tests |
|---|---|---|
| W1: `withholding_requires_severance`, `severed_payload_key_injective`, `inert_key_ignores_union_find`, `inert_key_separates_withheld_subterms` | the leaf has a payload and no child (§6.3) | `a_withheld_leaf_has_no_child_edge_and_withheld_only_nodes_have_no_machine_node` |
| `inert_positions_withheld`, `inert_positions_withheldb_spec`, `no_step_below_inert_edge`, `withheld_field_survives_every_context_step`, `closed_data_below_an_object_is_never_rewritten` | `validate_inert_edges` (§3.3) | `inert_categories_are_closed_and_reached_only_through_withheld_fields` |
| `v1_signature_bytes_preserved`, `abi_1_signature_keeps_its_v1_bytes` | the ABI rule of signatures and machine images (§3.2, §6.1) | `signature_abi_is_two_exactly_when_a_v2_form_occurs`, `machine_abi_is_two_exactly_when_a_field_is_withheld`, `v1_semantic_artifacts_stay_byte_identical` (languages) |
| `a_value_of_another_shape_is_refused`, `a_reference_of_another_category_is_refused` | `WithheldShapeMismatch`, `WithheldCategoryMismatch` (§4) | `withheld_fields_take_the_value_form_of_their_shape` |
| `inert_payload_context_free`, `inert_payload_ignores_the_enclosing_term` | the subterm is canonicalized alone (§5.2) | `subterm_bytes_depend_only_on_the_subterm_and_keep_order`, `subterm_bytes_are_injective_and_context_free` (property, 64 cases) |
| `inert_payload_injective`, `equal_inert_payloads_are_equal_terms`, `decode_payload_is_canonical` | `decode_subterm` and its canonical fixed point (§5.5) | `subterm_bytes_are_injective_and_context_free`, `decode_subterm_refuses_malformed_bytes`, `subterm_bytes_of_a_deep_receiver_chain_are_stack_safe_and_within_budget` |
| `inert_projection_valid` (premise) | none template rules (§6.2) | `withheld_projections_need_withheld_schemas_and_a_distinct_none_template` |
| `withheld_projection_has_no_child_edge`, `withheld_roots_are_not_child_edges` | leaf without children; withheld-only nodes unprojected (§6.3) | `a_withheld_leaf_has_no_child_edge_and_withheld_only_nodes_have_no_machine_node`, `a_withheld_subterm_in_a_context_position_keeps_its_machine_node` |
| `inert_field_projection_is_lossless`, `withheld_leaf_recovers_the_subterms`, `decode_frames_is_canonical` | `withheld_payload_frames` and `decode_subterm` (§6.4) | `optional_shapes_project_absence_as_the_none_template`, `withheld_payload_frames_refuse_counts_that_the_shape_cannot_produce` |

Tests without a Rocq counterpart check resource and encoding properties:
`subterm_memo_returns_the_same_bytes_without_charge` (memo and budget),
`only_nodes_outside_withheld_fields_are_context_reachable`,
`rational_and_fixed_point_atoms_have_one_canonical_form`,
`byte_vectors_lower_to_the_bytes_carrier_and_other_vectors_to_lists`
(prattail), `withheld_only_source_nodes_load_without_a_class` (loader),
`positional_native_view_decodes_bytes_float_and_unit_literals` and
`positional_native_view_decodes_collections_and_products` (kernel).

## 10. Results

- **Proofs.** `make -C formal check-capped FORMAL_CAPPED_TARGET=rocq-runtime-grammar`
  passes. It compiles `HostProfileInertLeaf.v` and `InertFieldProjection.v`
  and runs `rocqchk` over the security module list, which contains both.
  `make -C formal check-capped FORMAL_CAPPED_TARGET=rocq-critical-zero-admission`
  passes: no proof is admitted. The `Print Assumptions` commands at the end of
  the two files cover every theorem of §9 and report no assumption.
- **Tests.** All tests of §9 that the B1 gate runs pass: `20` passed, 0 failed
  (`cargo nextest run` of the gate packages and of `dovetail-runtime`, gate
  `b1`, 2026-12-12T01:36:43Z). The languages test
  `v1_semantic_artifacts_stay_byte_identical` of §8 wrote its golden file on
  the base of batch B1, before the `Vec<u8>` carrier became the Bytes carrier;
  it is not part of this gate.

## 11. Current limits

- **No generated withheld field.** The `language!` generator emits no
  `Withheld` schema and no inert origin in a semantic signature; declared
  withholding exists only in the typed lowering (§2). The tests use the
  hand-built signature of §2. In the semantic signature of Rholang, the method
  call keeps its V1 field schemas.
- **Substitution under an inert edge.** A withheld subterm that contains a
  variable bound outside it carries relative coordinates (§5.5). A rewrite
  that substitutes that variable cannot see into the leaf.
- **Display.** The S-expression display of `installed_flt.rs` refuses Bytes,
  FloatBits and Unit literals and the Collection and Product views (§7.4).
- **PathMap view.** A PathMap node has no positional view (§7.2).

## 12. References

- **egg.** M. Willsey, C. Nandi, Y. R. Wang, O. Flatt, Z. Tatlock and
  P. Panchekha, "egg: Fast and Extensible Equality Saturation", *Proceedings
  of the ACM on Programming Languages* 5 (POPL), 2021.
  [doi:10.1145/3434304](https://doi.org/10.1145/3434304)
- **Nelson and Oppen.** G. Nelson and D. C. Oppen, "Fast Decision Procedures
  Based on Congruence Closure", *Journal of the ACM* 27(2):356–364, 1980.
  [doi:10.1145/322186.322198](https://doi.org/10.1145/322186.322198)
- **de Bruijn.** N. G. de Bruijn, "Lambda calculus notation with nameless
  dummies, a tool for automatic formula manipulation, with application to the
  Church-Rosser theorem", *Indagationes Mathematicae* 75(5):381–392, 1972.
  [doi:10.1016/1385-7258(72)90034-0](https://doi.org/10.1016/1385-7258(72)90034-0)
- **postcard.** J. Munns, *The postcard wire format specification*.
  <https://postcard.jamesmunns.com/wire-format> (no DOI).
