# The complete host profile (ABI 3)

Status: implemented in grammar-core: the payload, its commitments, the
installed binding with sealed handles, and the binding of host routes during
projection compilation. No codec provider implements ABI 3 yet (§10).

A host profile describes the grammar of a host language to the projection
compiler, so that a guest theory can name host categories in a projection.
The [host-profile plan](../../docs/design/plans/rholang-host-profile-projection-plan.md)
defines the vocabulary and the trust model. ABI 1 (scalar) describes Boolean
and String literal fragments. ABI 2
([compound](../../docs/architecture/cost-g-funding-projection-v2.md)) describes
the routes of one selected cost carrier. ABI 3, the complete profile, describes
every category, operator and field of a host grammar, withheld fields included
([inert withheld subterms](inert-withheld-subterms.md)).

This document covers records 12062 ("Define the versioned canonical
host-profile payload"), 12063 ("Validate domain-separated host-profile
commitments"), 12068 ("Validate executable host-profile bindings") and the
grammar-core part of record 12069 ("Publish sealed host handles with separate
revocation rights") of milestone 7397.

| Component | Code | Tests |
|---|---|---|
| Payload, host signature and commitments | [`host_complete_profile.rs`](../src/host_complete_profile.rs) | the module tests |
| Shared commitment function | [`projection_core.rs`](../src/projection_core.rs) (`host_commitment`) | through the module tests above |
| Installed binding | [`installed/host_profile/complete.rs`](../src/installed/host_profile/complete.rs), [`installed/host_profile.rs`](../src/installed/host_profile.rs), [`installed.rs`](../src/installed.rs) | the tests of `complete.rs` |
| Projection binding | [`installed.rs`](../src/installed.rs) (`bind_complete_host_routes_v3`), [`installed/complete_projection.rs`](../src/installed/complete_projection.rs), and the selection steps shared with the scalar selector in [`installed/scalar_projection.rs`](../src/installed/scalar_projection.rs) | the tests of `complete_projection.rs`; the unchanged tests of the scalar selector |
| Formal model | [`HostProfileInertLeaf.v`](../../formal/rocq/runtime_grammar/theories/HostProfileInertLeaf.v) section 7, [`HostProfileLifecycle.v`](../../formal/rocq/runtime_grammar/theories/HostProfileLifecycle.v) | `make -C formal check-capped FORMAL_CAPPED_TARGET=rocq-runtime-grammar` |

## 1. Terms used in this document

| Term | Meaning |
|---|---|
| Guest, host | A guest is an installed language whose projections target another language, the host. |
| Host profile | A versioned, canonical description of a host grammar and its codec. Its digest identifies content. It is not a capability. |
| Codec provider | Compiled node code that transports values into and out of the host term representation. For ABI 3 it implements `ProjectionHostCompleteCodecProviderV3`. |
| Binding | An installed association of one profile, one provider and the rights to use them. |
| `{L}` | The name of the host language. In a sort name, a category stands for its grammar name. |
| Route | The part of a profile that describes one category (`HostCategoryRouteV3`) or one operator (`HostOperatorRouteV3`). |
| Role | How a category appears in the host signature: `Object`, `ClosedData` or `Literal { atom }` (§3.2). |
| Host signature | The theory sorts and constructors of the host (`ProjectionHostSignatureV1`), with two embedded fingerprints. |
| $`\delta`$ | The map from routes and field schemas to host sorts and constructors (`derive_theory_signature_v3`, §3.3). |
| Auxiliary sort | A host sort that $`\delta`$ adds for a field form, for example `{L}::Option::{C}` (`HostAuxiliarySortV3`). |
| Fingerprint | A 32-byte BLAKE3 commitment ([BLAKE3](#11-references)). |
| Domain tag | A constant prefix that keeps the commitments of different kinds apart ([domain separation](#11-references)). |
| Rights | Values of `LanguageRight`, such as `Bridge`, `ReflectAst`, `Match` and `Construct`. Each names one kind of use. The ceiling of a binding is the set of rights that its handles may carry. |
| Handle | `InstalledHostProfileHandle`: a process-local capability for one binding. It names the registry, the entry, the binding epoch, the fingerprint, its rights and a seal. |
| Seal | A process-local object (`Arc<HandleSeal>`). Its identity, not its content, authenticates a handle ([sealing](#11-references)). |
| Revocation authority | `HostProfileRevocationAuthority`: the separate capability that revokes one binding. |
| Binding epoch | A counter of one fingerprint in one table. A new install of a revoked fingerprint gets the next epoch, so the old handles stay invalid. |
| Provider epoch | The epoch of the provider code that the record was compiled for (`HostCompleteCodecIdentityV3::provider_epoch`). |
| Endpoint | The host side of a selected projection relation (`HostEndpointV3`). |

## 2. The three profile ABIs

| ABI | Record | Describes | Install | Table of `InstalledState` |
|---|---|---|---|---|
| 1 | `ProjectionHostProfileRecordV1` | exact Boolean and String literal fragments | `install_host_profile` | `host_profiles` |
| 2 | `ProjectionHostCompoundProfileRecordV2` | the routes of one selected cost carrier | `install_compound_host_profile_v2` | `compound_host_profiles` |
| 3 | `ProjectionHostCompleteProfileRecordV3` | every category, operator and field | `install_complete_host_profile_v3` | `complete_host_profiles` |

All three ABIs share the handle type, the revocation authority,
`revoke_host_profile` and the publication guard `valid_any_host_profile`.
They also share one implementation of the install machinery in
`installed/host_profile.rs`: one manifest-binding helper
(`bind_structural_codec_manifest`, §5.2 step 10) and one entry core
(`HostProfileEntryCore`) with the handle checks, the grant, the revocation
and the publication of a new entry. Each entry keeps its own record and
provider, and its own provider check.
Each ABI has its own install and authorize functions. The V1 and V2 authorize
functions do not know a complete handle (`UnknownHandle`), and
`authorize_complete_host_profile_v3` refuses a V1 or V2 fingerprint with
`WrongProfileVersion`.

## 3. The payload

### 3.1 Fields

`ProjectionHostCompleteProfilePayloadV3` is data. It is never a trust root.
Vector order is significant: category and operator routes are positional.

| Field | Content |
|---|---|
| `abi` | `PROJECTION_HOST_COMPLETE_PROFILE_ABI_V3` = 3 |
| `language`, `version` | the language name and its explicit grammar version |
| `grammar_fingerprint`, `parser_abi` | the checked grammar and the parser image ABI (`PARSER_IMAGE_ABI_V1`) |
| `semantic_signature_abi`, `semantic_signature_fingerprint` | the semantic signature: ABI 1 or 2 |
| `machine_abi`, `machine_fingerprint` | the machine image: ABI 1 or 2 |
| `atom_schemas` | the atom schemas of the semantic signature |
| `categories` | one `HostCategoryRouteV3 { category, name, role }` for each grammar category, in order |
| `operators` | one `HostOperatorRouteV3 { declaration, flt_template_fields, theory_constructor }` for each semantic operator, in order |
| `auxiliaries` | the auxiliary sorts that $`\delta`$ derives |
| `signature` | the host signature that $`\delta`$ derives, with its signature and codec fingerprints |
| `codec` | `HostCompleteCodecIdentityV3 { provider_abi, provider_epoch, semantic_key_abi, inert_par_codec_abi, executable_commitment }` |

An operator route embeds the complete `SemanticOperatorDeclV1` of the
signature. Installation requires it to equal the provider declaration, so
"each operator schema equals the provider signature" is an exact comparison.
`flt_template_fields` lists, in ascending order, the `Bytes` fields that carry
an exact FLT template. `theory_constructor` is the operator label, of the form
`{L}::{category}::{name}`, for an operator of an object or closed-data
category, and it is absent for the operator of a literal category.

### 3.2 Roles

A role is not a choice. Validation derives the role of each category from its
operators and requires that the stored role equals it:

| Operators of the category | Role |
|---|---|
| all inert (at least one) | `ClosedData` |
| exactly one, not inert, with a payload atom and only `Unit` fields | `Literal { atom }` |
| none inert, otherwise | `Object` |
| inert and non-inert ones | no role: `InvalidRole` |

### 3.3 The host signature

The map $`\delta`$ gives every category a sort with its own name, and it gives every other
field form an auxiliary sort. A withheld field maps like its plain form,
because the host keeps a withheld subterm as an ordinary host term of its
category.

| Field schema | Host sort |
|---|---|
| `Child { c }`, `Withheld { c, Single }` | `c` |
| `Optional { c }`, `Withheld { c, Optional }` | `{L}::Option::{c}`, with the constructors `None` and `Some(c)` |
| `Sequence { e }`, `Withheld { e, Sequence }` | `{L}::Sequence::{e}`, a List collection of `e` |
| `OptionalSequence { e }`, `Withheld { e, OptionalSequence }` | `{L}::OptionalSequence::{e}`, with `None` and `Some({L}::Sequence::{e})` |
| `Collection { k, None, v }` (Bag, Set, List) | `{L}::{k}::{v}` |
| `Collection { k, Some(c), v }` (Map, PathMap), `PathMap { c, v }` | `{L}::{k}::{c}::{v}`, whose element is `{L}::Pair::{c}::{v}` = `Product[c, v]` |
| `Scope { d, b }` | `{L}::Scope::{d}::{b}` = `Product[{L}::Arity, b]` |
| `OptionalScope { d, b }` | `{L}::OptionalScope::{d}::{b}`, with `None` and `Some({L}::Scope::{d}::{b})` |
| `Variable` | `{L}::Index`, a Bytes literal that holds the machine payload of the variable |
| `Atom { s }`, and an operator payload of schema `s` | `{L}::Literal::{s}` |
| `TokenText` | `{L}::Token`, a String literal |
| `OptionalTokenText` | `{L}::OptionalToken`, with `None` and `Some({L}::Token)` |
| `Unit` | `{L}::Unit` |
| `Bytes` | `{L}::Bytes`, or `{L}::FltTemplate` for a template field |
| `Opaque`, an external atom schema | refused: `UnsupportedField`, `UnsupportedAtom` |

The map $`\delta`$ also adds `{L}::Inert::{C}`, a Bytes literal, for each object category
$`C`$: it carries an inert value of $`C`$ in the inert codec of the record.
`{L}::Arity` is an Integer literal. A literal category is a literal sort with
the carrier of its atom: signed and unsigned integers give Integer, Float
gives Float, Utf8 gives String, and Boolean, Bytes, Unit, Rational and
FixedPoint keep their names.

**Canonical order.** The sorts are the categories in order, then the auxiliary
sorts in the order of the type `HostAuxiliarySortV3`. The constructors are the
operators of the non-literal categories in order, then the `None` and `Some`
constructors of each optional auxiliary sort, in auxiliary order. So the host
signature is a function of the routes.

**Example.** For the test language `Withheld` of the
[inert subterm document](inert-withheld-subterms.md#2-why-a-withheld-field-is-a-leaf),
the map $`\delta`$ gives these sorts, in order:

```text
Term, Data,
Withheld::Sequence::Term, Withheld::Option::Term, Withheld::OptionalSequence::Term,
Withheld::Scope::Term::Term, Withheld::Index, Withheld::Arity,
Withheld::Literal::0, Withheld::Unit, Withheld::Inert::Term
```

and, among others, these constructors:

| Constructor | Domain | Codomain |
|---|---|---|
| `Withheld::Term::Leaf` | `Withheld::Literal::0`, `Withheld::Unit` | `Term` |
| `Withheld::Term::Variable` | `Withheld::Index` | `Term` |
| `Withheld::Term::Lambda` | `Withheld::Scope::Term::Term` | `Term` |
| `Withheld::Term::Call` | `Term`, `Withheld::Sequence::Term` | `Term` |
| `Withheld::Data::Record` | `Withheld::Option::Term` | `Data` |
| `Withheld::Option::Term::Some` | `Term` | `Withheld::Option::Term` |

The withheld receiver of `Call` has the sort `Term`, as the table says. The
seven operators and the two optional auxiliary sorts give
$`7 + 2 \cdot 2 = 11`$ constructors.

### 3.4 Validation

`ProjectionHostCompleteProfilePayloadV3::validate` runs these checks in order.
The first failure is the result.

1. The ABI is 3 (`UnsupportedProfileAbi`).
2. The header (`InvalidHeader`): the language and the version are not empty,
   the parser ABI is `PARSER_IMAGE_ABI_V1`, the signature and machine ABIs are
   1 or 2, and the codec identity is complete (non-empty provider and inert
   codec ABIs, a non-zero semantic key ABI and executable commitment).
3. The categories are dense, and their names are non-empty, unique and
   unqualified (`InvalidCategory`).
4. The operators are dense and name known categories (`InvalidOperator`); the
   template fields are ascending `Bytes` fields (`InvalidTemplateField`); the
   constructor names follow §3.1 (`InvalidConstructorName`).
5. The roles are the derived roles (`InvalidRole`).
6. The map $`\delta`$ succeeds and its result equals the stored auxiliary sorts and host
   signature (`DerivedSignatureMismatch`).
7. The host signature passes the shared roster check of the V1 and V2
   profiles, `validate_host_signature_roster` (`InvalidSignature`).
8. The embedded signature and codec fingerprints are the computed ones
   (`SignatureFingerprintMismatch`).

The formal model states the roster laws of a complete profile: every
operator of the roster has a route (`complete_profile_is_total`), different
operators have different routes (`complete_profile_injective`), every route
names a roster operator (`complete_profile_routes_only_roster_operators`), and
an omitted route is refused (`an_omitted_route_is_refused`).

## 4. Commitments

### 4.1 Definitions

All commitments use one construction, `host_commitment` of
`projection_core.rs`, which the V1 profile uses too:

```math
\mathrm{commit}(D, x) = \mathrm{BLAKE3}\bigl(D \;\Vert\; \mathrm{u64}_{\mathrm{BE}}(\lvert x\rvert) \;\Vert\; x\bigr)
```

Every host-profile tag, of ABI 1, 2 and 3, ends in its only zero byte, so no
tag is a prefix of another. With the length prefix, the input of BLAKE3
therefore determines both the tag and the bytes: the map
$`(D, x) \mapsto D \Vert \mathrm{u64}_{\mathrm{BE}}(\lvert x\rvert) \Vert x`$
is injective on these tags. The complete profile has three tags:

| Tag | Value |
|---|---|
| $`D_{\mathrm{profile}}`$ | `mettail-projection-host-complete-profile/3\0` |
| $`D_{\mathrm{signature}}`$ | `mettail-projection-host-complete-profile/signature/3\0` |
| $`D_{\mathrm{codec}}`$ | `mettail-projection-host-complete-profile/codec/3\0` |

With $`P`$ the postcard encoding ([postcard](#11-references)), $`h`$ the identity header (`abi`,
`language`, `version`, `grammar_fingerprint`, `parser_abi`,
`semantic_signature_abi`, `semantic_signature_fingerprint`, `machine_abi`,
`machine_fingerprint`), $`S`$ and $`K`$ the sorts and constructors of the host
signature, and $`c`$ the codec identity, the three fingerprints are:

```math
\begin{aligned}
F_{\mathrm{signature}} &= \mathrm{commit}\bigl(D_{\mathrm{signature}},\; P(h, S, K)\bigr)\\
F_{\mathrm{codec}} &= \mathrm{commit}\bigl(D_{\mathrm{codec}},\; P(\mathit{abi}, F_{\mathrm{signature}}, c)\bigr)\\
F_{\mathrm{profile}} &= \mathrm{commit}\bigl(D_{\mathrm{profile}},\; \text{canonical payload bytes}\bigr)
\end{aligned}
```

The payload embeds $`F_{\mathrm{signature}}`$ and $`F_{\mathrm{codec}}`$ in its
host signature, so $`F_{\mathrm{profile}}`$ binds every field of the payload,
and through the fingerprints of the header it binds the grammar, the semantic
signature and the machine image.

![Commitments of the complete host profile](complete-host-profile-commitments.svg)

The editable [PlantUML source](complete-host-profile-commitments.puml) is
beside the figure.

### 4.2 The record and its admission

`ProjectionHostCompleteProfileRecordV3 { payload, claimed_digests }` is the
portable record. Its claimed digests are claims only:

- `ProjectionHostCompleteProfileRecordV3::new` computes the digests of a
  payload.
- `validate` validates the payload, computes the three fingerprints again
  from the canonical bytes, and compares them with the claimed ones
  (`ClaimedDigestMismatch`).
- `decode_canonical` decodes postcard bytes and requires that the canonical
  bytes of the result equal the input (`NoncanonicalEncoding`). So one record
  has one encoding.

A record that changes any identity field has another profile fingerprint, and
a record that keeps the old claimed digests is refused. A recomputed digest
does not help either: installation compares each identity field with the
provider (§5).

**Rationale.** The domain tags keep the three commitments, and the
commitments of the V1 and V2 profiles, apart: equal bytes under two tags give
unrelated digests ([domain separation](#11-references)). One function
computes every host-profile commitment, so the constructions cannot drift
apart.

## 5. Installation

### 5.1 The provider

A codec provider is trusted node code for one language version. It is never a
Theory or Module value. `ProjectionHostCompleteCodecProviderV3` supplies the
compiled record bytes and every artifact that the record names:
`compiled_record`, `language_version`, `grammar`, `parser_abi`,
`semantic_signature`, `machine_image`, `codec_identity` and
`capability_manifest`.

### 5.2 `install_complete_host_profile_v3(provider, granted_rights, provider_epoch)`

Before the write lock, the install checks, in this order:

1. The granted rights are exactly `Bridge` and `ReflectAst` (`InvalidRights`).
2. The provider record decodes canonically and validates
   (`InvalidCompleteRecord`).
3. The version equals the provider version (`WrongVersion`).
4. The grammar fingerprint, the language name and the category roster equal
   those of the provider grammar (`WrongGrammar`).
5. The parser ABI equals the provider parser ABI and `PARSER_IMAGE_ABI_V1`
   (`WrongParserAbi`).
6. The provider epoch of the record equals the requested one
   (`WrongProviderEpoch`).
7. The codec identity equals the provider codec identity (`WrongCodec`).
8. The provider signature validates, and its ABI, fingerprint, atom schemas
   and operator declarations equal those of the record
   (`WrongSemanticSignature`).
9. The machine image ABI and fingerprint equal those of the record
   (`WrongMachineImage`).
10. The provider binds the structural-codec capability of the grammar
    (`Capability`), and its manifest has the ABI and the code commitment of
    the codec identity (`ManifestMismatch`).

Under the write lock, the install checks again:

11. The fingerprint is not a V1 or V2 fingerprint (`ConflictingVersion`).
12. The provider still returns the same record bytes, codec identity and
    manifest (`ProviderChanged`). So a provider that changed during the
    checks cannot publish a stale binding.
13. No other live profile of the language exists, of any ABI
    (`ConflictingVersion`).

Then it publishes:

- If a live binding has the same fingerprint, the install compares its
  record, manifest, ceiling and provider with the new ones. When all four are
  the same, it returns the grant of that live binding again; otherwise the
  result is `ConflictingVersion`.
- Otherwise it inserts a new entry with a new seal and the next binding epoch
  of the fingerprint (1 for a new fingerprint), and returns an
  `InstalledHostProfileGrant { handle, revocation }`.

No state changes before the last step, so a refused install changes nothing.

![Installation, authorization and revocation of a complete binding](complete-host-profile-install.svg)

The editable [PlantUML source](complete-host-profile-install.puml) is beside
the figure.

### 5.3 Authorization, publication and revocation

- `authorize_complete_host_profile_v3(handle, required)` returns an
  `InstalledCompleteHostProfileSnapshotV3` (the record and the manifest) only
  for a handle of this table, entry, epoch and seal (`UnknownHandle`), a live
  binding (`Revoked`), rights within the ceiling that contain every required
  right (`InsufficientRights`), and a provider that still compiles the same
  record, codec and manifest (`ProviderChanged`).
- `valid_any_host_profile`, the guard that runs before a result is published,
  accepts a complete binding by the same rules. A caller authorizes again
  immediately before it publishes, because a revocation can follow a
  snapshot.
- `revoke_host_profile(authority)` revokes the binding that the revocation
  authority names. The authority is separate from the handle: the right to use
  a binding does not include the right to revoke it. A second revocation gives
  `Revoked`.
- `install_static` returns a language grant and never a host handle. A
  structural-only install is not a semantic host.

## 6. Projection binding

### 6.1 Host routes

`InstalledHostRoutesV3` holds dense arrays from route index to installed
coordinates:

| Array | Index | Value |
|---|---|---|
| `category_sorts` | category | the installed sort |
| `auxiliary_sorts` | auxiliary sort, in record order | the installed sort |
| `operator_constructors` | operator | the installed constructor, or `None` for the operator of a literal category |
| `optional_constructors` | auxiliary sort | the installed `None` and `Some` constructors, or `None` for an auxiliary sort that is not optional |

`bind_complete_host_routes_v3(base, projected, record)` builds them. The
projected image must end with exactly the host signature: with $`n_s`$ sorts
and $`n_k`$ constructors in the base image, host sort $`i`$ is at coordinate
$`n_s + i`$ and host constructor $`j`$ at $`n_k + j`$, and each host
constructor has the declared domain and codomain and no grammar binding.
Otherwise the result is `InvalidProjection` with one of these reasons:

- "complete host signature does not exactly fill the projected suffix"
- "complete host sort coordinate mismatch"
- "complete host constructor names an unknown sort"
- "complete host constructor signature mismatch"
- "complete host constructor roster is short", or "… is long"
- a sort or constructor coordinate overflow

The routes are stored in the installed projection bundle
(`InstalledProjectionBundle::host_routes`) and read with
`InstalledLanguage::projected_host_routes`.

### 6.2 Compilation path

`compile_bound_projection` takes the complete path when there is no funding
selector and the handle names a complete binding
(`holds_complete_host_profile`). It authorizes the handle with `Bridge`, gives
the raw host signature of the record to the trusted projection compiler, binds
the routes once after the image checks, and authorizes the handle again after
compilation, as the V1 and V2 paths do. A funding selector keeps the V2 path,
and a V1 handle keeps the V1 path.

### 6.3 Selection of a relation

`CheckedHostProjectionV3::select` selects the compiled relation of one named
projection in one direction. The owner design states that the checked factory
"shares selection and profile comparison"
([projection rules](../../docs/design/plans/gslt-projection-rules.md)), so the
scalar (V1) selector `CheckedScalarProjectionV1::select` and this selector
call the same three functions of `installed/scalar_projection.rs`, with the
same error type:

| Shared function | Steps |
|---|---|
| `require_compiled_profile` | charge the comparison, then require that the selected host snapshot equals the snapshot that the trusted codec was compiled for |
| `select_projection_relation` | the projection name, the declared direction, the one compiled relation, the guest and host sorts by name, and the endpoint binding to the image, the installed host handle and the host profile digests (`ProjectionHostProfileDigestsV1`) |
| `projection_rights` | the rights of a carrier body or of a rules body |

The two selectors pass their own host sorts and digests. The steps are:

1. The selected host snapshot and the snapshot that the trusted codec was
   compiled for are equal.
2. The projection name occurs exactly once.
3. The host endpoint is the declared host sort, at coordinate guest sort
   count plus host index. Its kind follows the host sort:

   | Host sort | Endpoint |
   |---|---|
   | a literal category | `Scalar { carrier }` |
   | an object or closed-data category | `Structural { sort }` |
   | `{L}::Inert::{C}` | `Inert { category }` |
   | any other auxiliary sort | none: the relation is refused |

4. The installed host sort has the kind of the endpoint: a literal of the
   carrier, a syntax sort without a literal, or a Bytes literal.
5. The rights: a carrier body needs `Match` and `Construct`, a literal
   endpoint (a scalar, or the Bytes literal of an inert sort), and a guest
   sort, a guest image sort and a host sort that are literals of the endpoint
   carrier; a carrier body with a structural endpoint is refused. A rules body
   needs the rights of its dispatch action.

The result keeps the verified image, the relation index, the endpoint and the
semantic key ABI of the codec, and returns the required rights. Each step is
charged before it runs.

## 7. Proof and property map

The Rocq laws state the semantics of profiles and bindings. They do not model
the Rust code. `HostProfileLifecycle.v` keeps three Rust checks as explicit
premises (`generated_check_sound`, `authenticate_sound` and
`codec_check_sound`). The admission theorems depend on them, and the tests
check those Rust checks.

| Law (Rocq) | Rust check | Tests |
|---|---|---|
| `complete_profile_is_total`, `complete_profile_injective`, `complete_profile_routes_only_roster_operators`, `an_omitted_route_is_refused` | dense routes, constructor names, derived signature, roster check (§3.4) | `validation_refuses_inconsistent_routes`, `delta_maps_every_field_to_its_host_sort_in_canonical_order`, `a_literal_category_is_a_literal_sort_without_a_constructor` |
| `admission_pins_every_identity_dimension`, `changed_payload_is_refused_even_with_a_recomputed_digest` | fingerprints of §4, `decode_canonical`, the identity comparisons of §5.2 | `the_record_is_deterministic_and_binds_every_identity_field`, `install_compares_every_identity_field_with_the_provider` |
| `successful_install_is_atomic_and_unique`, `duplicate_installation_is_refused` | the checks under the write lock; one live profile for each language | `a_complete_install_refuses_a_live_binding_of_its_language`, `a_complete_binding_installs_authorizes_and_revokes` |
| `successful_use_requires_independent_granted_rights`, `content_identity_cannot_replace_a_seal` | exact install rights; rights within the ceiling; seal identity (§5.3) | `install_requires_exactly_the_bridge_and_reflection_rights`, `authorization_checks_rights_and_the_provider_again` |
| `revocation_changes_epoch_and_removes_authority`, `reinstalling_identical_content_does_not_revive_old_handles`, `revoked_profile_cannot_be_selected` | revocation authority; next binding epoch (§5.2, §5.3) | `a_complete_binding_installs_authorizes_and_revokes` |
| `changed_codec_or_epoch_prevents_publication`, `publication_requires_a_fresh_authorized_snapshot`, `revocation_during_execution_prevents_publication` | `ProviderChanged` under the lock and at authorization; `valid_any_host_profile`; authorization again after compilation | `authorization_checks_rights_and_the_provider_again`, `a_complete_binding_installs_authorizes_and_revokes` |
| `stale_profile_version_cannot_be_selected` | `WrongVersion` | `install_compares_every_identity_field_with_the_provider` |
| `installation_cannot_use_admission_as_authority`, `host_profile_opt_in_never_amplifies_guest_grants` | `install_static` gives no host handle | `a_static_language_install_creates_no_host_binding` |
| `admitted_projected_image_pins_both_endpoints`, `projection_publication_revalidates_both_endpoints` | `bind_complete_host_routes_v3`; equal snapshots in `select` (§6) | `host_routes_are_dense_arrays_of_installed_coordinates`, `host_routes_refuse_a_suffix_that_is_not_the_host_signature`, `host_endpoints_are_categories_and_inert_sorts`, `endpoint_image_kinds_match_their_endpoints` |

## 8. Results

- **Proofs.** `make -C formal check-capped FORMAL_CAPPED_TARGET=rocq-runtime-grammar`
  passes. It compiles `HostProfileInertLeaf.v` and `HostProfileLifecycle.v`
  and runs `rocqchk` over the security module list, which contains both.
  `make -C formal check-capped FORMAL_CAPPED_TARGET=rocq-critical-zero-admission`
  passes: no proof is admitted. The `Print Assumptions` commands of
  `HostProfileInertLeaf.v` cover its theorems of §7 and report no assumption.
  The three Rust-behavior premises of §7 are section hypotheses, not axioms.
- **Tests.** All tests of §7 pass: `14` passed, 0 failed (`cargo nextest run`
  of the gate packages, gate `b1`, 2026-12-12T01:36:43Z).

## 9. Security properties

- A record is data. A payload that names the right digests conveys no
  authority; only a handle of a live binding does, and only with its rights.
- Every identity field of the record is compared with the provider before the
  write lock, and the record, codec and manifest of the provider are compared
  again under the lock.
- The handle and the revocation authority are separate capabilities. Both
  carry the seal, and a copy of the content cannot replace the seal.
- A revoked binding stays revoked. A new install of the same record gets a new
  seal and the next epoch, so no old handle works again.

## 10. Current limits

- **No ABI 3 provider.** No language implements
  `ProjectionHostCompleteCodecProviderV3` yet. So `CheckedHostProjectionV3::select`
  and the complete compilation path have unit tests for the route binder and
  the endpoint rules only, and the host codec laws of the model
  (`host_codec_round_trip`, `host_codec_no_false_inverse`) have no Rust
  counterpart yet.
- **Language ownership is checked in one direction.** A complete install
  refuses a live binding of its language of any ABI. A scalar or compound
  install after a live complete install is not refused, so that order can
  leave two live bindings of one language.
- **Single-segment host names.** The DDL parser accepts exactly one identifier
  after `host::`. A name such as `host::Rholang::Proc` is not accepted.

## 11. References

- **BLAKE3.** J. O'Connor, J.-P. Aumasson, S. Neves and Z. Wilcox-O'Hearn,
  *BLAKE3: one function, fast everywhere*, specification, 2020.
  <https://github.com/BLAKE3-team/BLAKE3-specs/blob/master/blake3.pdf> (no DOI).
- **Domain separation.** M. Bellare and P. Rogaway, "Random Oracles are
  Practical: A Paradigm for Designing Efficient Protocols", *Proceedings of the
  1st ACM Conference on Computer and Communications Security*, 62–73, 1993.
  [doi:10.1145/168588.168596](https://doi.org/10.1145/168588.168596)
- **Sealing.** J. H. Morris, Jr., "Protection in Programming Languages",
  *Communications of the ACM* 16(1):15–21, 1973.
  [doi:10.1145/361932.361937](https://doi.org/10.1145/361932.361937)
- **postcard.** J. Munns, *The postcard wire format specification*.
  <https://postcard.jamesmunns.com/wire-format> (no DOI).
