from pathlib import Path
import collections
import difflib
import hashlib
import json
import textwrap

OUT = Path(__file__).parent
MTL = Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
PRIOR = OUT / 'prior'
RUST = OUT / 'rust'
DOCS = OUT / 'docs'
EVIDENCE = 'formal/rocq/prattail_wpda_runtime/evidence/20261203-shared-passive-payload-r1'
sha = lambda value: hashlib.sha256(value).hexdigest()
gate = json.loads((OUT / 'prior-equivalence-gate.json').read_text())
checks = []

def check(name, condition, **details):
    assert condition, name
    checks.append(dict(check=name, status='passed', **details))

for section in gate['sections'][:4]:
    previous = (PRIOR / (section['name'] + '.txt')).read_text().strip()
    current = (RUST / section['proposed']).read_text()
    check(section['name'], previous in current,
          original_section_sha256=section['original_section_sha256'],
          comparison='Exact section bytes, excluding the external blank-line boundary.')

old_pred = (PRIOR / 'prattail/src/behavioral_pred.rs').read_text()
new_pred = (RUST / 'prattail/src/behavioral_pred.rs').read_text()
old_lower = (PRIOR / 'decider_lowering_worker.txt').read_text().strip()
new_lower = (RUST / 'prattail/src/behavioral_pred/lifecycle.rs').read_text()
new_lower = new_lower[new_lower.index('enum LowerTask'):].strip()
expected_lower = old_lower.replace('PredArg::to_arg', 'super::to_arg').replace('QuantifiedDomain::to_qdomain', 'super::to_qdomain')
check('decider_lowering_worker', new_lower == expected_lower,
      comparison='Exact bytes after the two declared private helper path substitutions.')

def function(text, marker):
    start = text.index(marker)
    opening = text.index('{', start)
    level = 1
    end = opening + 1
    while level:
        if text[end] == '{': level += 1
        if text[end] == '}': level -= 1
        end += 1
    return text[start:end]

def normalize(text):
    return '\n'.join(line.strip() for line in text.splitlines())

for name in ['to_behavioral_formula', 'behavioral_tier']:
    previous = function(old_pred, 'pub fn ' + name)
    current = function(new_pred[new_pred.index('impl BehavioralPredDecider'):], 'fn ' + name)
    check(name, normalize(previous.replace('pub fn', 'fn', 1)) == normalize(current),
          comparison='Method body and signature unchanged, except required trait-method visibility.')

for name in ['to_arg', 'to_qdomain', 'to_qdomain_value']:
    previous = function(old_pred, 'fn ' + name + '(')
    current = function(new_pred, 'fn ' + name + '(')
    expected = previous.replace('(&self)', '(arg: &PredArg)').replace('match self {', 'match arg {')
    expected = expected.replace('Option<&Self>', 'Option<&QuantifiedDomain>').replace('PredArg::to_qdomain_value', 'to_qdomain_value')
    check(name, normalize(expected) == normalize(current),
          comparison='Exact function tokens after the declared explicit-argument and helper path substitutions.')

rust_paths = sorted(str(path.relative_to(RUST)) for path in RUST.rglob('*.rs'))
old_comments = collections.Counter()
new_comments = collections.Counter()
for path in rust_paths:
    original = (PRIOR / path).read_text() if (PRIOR / path).exists() else ''
    current = (RUST / path).read_text()
    old_comments.update(line.strip() for line in original.splitlines() if line.strip().startswith('//'))
    new_comments.update(line.strip() for line in current.splitlines() if line.strip().startswith('//'))
check('existing_comment_preservation', old_comments == new_comments,
      comparison='All existing comment lines remain, with no added comment lines. Indentation does not enter this comparison.')

for path, digest in gate['source_sha256'].items():
    check('original_source_unchanged:' + path, sha((MTL / path).read_bytes()) == digest)

manifest = dict(task_id=14787, draft_only=True, base_commit=gate['base_commit'],
    files=[dict(path=path, original_sha256=gate['source_sha256'].get(path),
                draft_sha256=sha((RUST / path).read_bytes())) for path in rust_paths])
receipt = dict(task_id=14787, status='source_correspondence_passed_tests_pending',
    prior_gate_sha256=sha((OUT / 'prior-equivalence-gate.json').read_bytes()),
    checker_source=dict(path=EVIDENCE + '/package.py', sha256=sha(Path(__file__).read_bytes())),
    preparation_inputs=EVIDENCE + '/preparation-inputs.json',
    checks=checks, rust_tests='not run', proof_execution='none',
    limits='This checks mechanical source correspondence. It does not prove the recursive worker or establish Rust compilation.',
    commands=['python3 target/scratch/14787/package.py'])

def durable(path, content):
    target = DOCS / path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(content)

def data(path, value):
    durable(path, json.dumps(value, indent=2) + '\n')

data(EVIDENCE + '/prior-equivalence-gate.json', gate)
data(EVIDENCE + '/source-correspondence.json', receipt)
data(EVIDENCE + '/source-manifest.json', manifest)
durable(EVIDENCE + '/package.py', Path(__file__).read_text())
durable(EVIDENCE + '/prepare_prior.py', (OUT / 'prepare_prior.py').read_text())
data(EVIDENCE + '/preparation-inputs.json', dict(
    base_commit=gate['base_commit'],
    executed_command='python3 target/scratch/14787/package.py',
    working_directory='/home/dylon/Workspace/f1r3fly.io/f1r3node-rust-f1r3lang',
    preparation_script=dict(path=EVIDENCE + '/prepare_prior.py', sha256=sha((OUT / 'prepare_prior.py').read_bytes())),
    input_layout=dict(prior='prior/<original path> and prior/<section name>.txt',
                      proposed='rust/<proposed path>', gate='prior-equivalence-gate.json'),
    original_sources=gate['source_sha256'], original_sections=gate['sections'],
    proposed_sources=manifest['files'],
    limit='The archived script checks the original MTL paths against their pinned hashes. It is an execution artifact, not a new portable checker. Reproduction requires the recorded original and proposed input layout.',
))

corpus = 'prattail/tests/behavioral_predicate_lifecycle.rs::'
lowering = 'prattail/tests/behavioral_lowering_snapshot.rs::'
operation_map = [
    dict(operations=['record variants', 'field order', 'old public type identity'],
         evidence=['predicate_records_and_independent_methods', 'guest_records'],
         tests=[corpus + 'shared_passive_payload_old_paths_preserve_type_identity'],
         limits='Guest derives remain byte-identical. This component adds no guest parser or payload transport test.'),
    dict(operations=['Clone', 'PartialEq', 'Eq', 'Ord', 'PartialOrd', 'Hash', 'Debug', 'Display', 'substitute_var', 'free_vars'],
         evidence=['independent_lifecycle_worker', 'predicate_bound_term_domain_and_display'],
         tests=[corpus + 'iterative_behavioral_operations_match_the_recursive_oracle',
                corpus + 'behavioral_lifecycle_handles_depth_20k_on_a_256k_stack',
                'prattail/src/behavioral_pred.rs::tests::']),
    dict(operations=['try_clone_with', 'first refusal', 'source preservation', 'partial-result Drop', 'iterative Drop'],
         evidence=['independent_lifecycle_worker'],
         tests=[corpus + 'checked_clone_exact_admission_and_every_callback_refusal',
                corpus + 'checked_quantified_copy_refuses_after_body_pop_and_covers_flat_domains',
                corpus + 'behavioral_lifecycle_handles_depth_20k_on_a_256k_stack']),
    dict(operations=['PredArg::substitute_var', 'QuantifiedDomain::substitute_var', 'flat formatting'],
         evidence=['predicate_records_and_independent_methods', 'predicate_bound_term_domain_and_display'],
         tests=[corpus + 'iterative_behavioral_operations_match_the_recursive_oracle',
                corpus + 'checked_quantified_copy_refuses_after_body_pop_and_covers_flat_domains']),
    dict(operations=['BoundTerm::term_eq', 'BoundTerm::close_term', 'BoundTerm::open_term', 'BoundTerm::visit_vars', 'BoundTerm::visit_mut_vars'],
         evidence=['predicate_bound_term_domain_and_display'],
         tests=[corpus + 'shared_passive_payload_old_paths_preserve_type_identity'],
         limits='The no-op bodies move literally. The type-identity control is not a behavioral BoundTerm test. No dedicated historical BoundTerm test or receipt is claimed.'),
    dict(operations=['to_behavioral_formula', 'behavioral_tier', 'to_arg', 'to_qdomain', 'to_qdomain_value'],
         evidence=['decider_lowering_worker', 'to_behavioral_formula', 'behavioral_tier', 'to_arg', 'to_qdomain', 'to_qdomain_value'],
         tests=[corpus + 'iterative_behavioral_operations_match_the_recursive_oracle',
                lowering + 'tier_equivalence_over_corpus', lowering + 'h1_negated_relation_wraps_in_not',
                lowering + 'h5_top_lowers_to_formula_top', lowering + 'h6_ac_match_lowers_to_none',
                lowering + 'eval_agreement_relational_subset', lowering + 'eval_agreement_literal_enumerated_quantifiers']),
]
commands = [
    'cargo test --locked -p prattail --test behavioral_predicate_lifecycle -- --test-threads=1',
    'cargo test --locked -p prattail --test behavioral_lowering_snapshot -- --test-threads=1',
    'cargo test --locked -p prattail --lib behavioral_pred::tests:: -- --test-threads=1',
]
mapping = dict(task_id=14787, task_public_id=gate['task'], status='review_draft_tests_pending',
    model=gate['applicable_model'], prior_gate=EVIDENCE + '/prior-equivalence-gate.json',
    correspondence=EVIDENCE + '/source-correspondence.json', manifest=EVIDENCE + '/source-manifest.json',
    invariants=operation_map, compatibility_limit=gate['compatibility_limit'],
    tests=dict(status='not run', expected_test_count=14, distribution={'lifecycle':5, 'lowering_snapshot':6, 'unit':3}, commands=commands),
    unchanged_oracle=dict(path='prattail/tests/support/behavioral_pred_recursive_oracle.rs', sha256=gate['source_sha256']['prattail/tests/support/behavioral_pred_recursive_oracle.rs']),
    reuse_limits=['No proof rerun.', 'No full recursive lifecycle receipt was located.', 'BehavioralFlatCopy covers flat recipes and conditional cleanup arithmetic only.', 'No source-capture, selector, evaluator, or stored-codec claim.'])
mapping['flat_law_test_mapping'] = [
    dict(laws=['paid_argument_success_is_exact'],
         tests=[corpus + 'checked_clone_exact_admission_and_every_callback_refusal', corpus + 'checked_quantified_copy_refuses_after_body_pop_and_covers_flat_domains']),
    dict(laws=['cloning_argument_is_identity', 'cloning_domain_is_identity', 'matching_variable_uses_replacement', 'string_literal_never_substitutes', 'named_domain_never_substitutes', 'enumerated_domain_preserves_argument_order'],
         tests=[corpus + 'iterative_behavioral_operations_match_the_recursive_oracle', corpus + 'checked_quantified_copy_refuses_after_body_pop_and_covers_flat_domains']),
    dict(laws=['existing_drop_event_counts_have_compositional_credit', 'credits_add_over_private_result_forests'],
         tests=[corpus + 'checked_clone_exact_admission_and_every_callback_refusal', corpus + 'behavioral_lifecycle_handles_depth_20k_on_a_256k_stack'],
         premise='The original Rust event schedule remains unchanged. The arithmetic theorem does not establish that schedule or prove allocator behavior.'),
]
data('formal/rocq/prattail_wpda_runtime/property-maps/SharedPassivePayloadRecords.json', mapping)

doc = '''# Shared passive payload records

Task 14787 moves existing passive records into grammar-core. The review draft preserves their fields and independent operation bodies.
The draft remains in NODE scratch. Root has not applied or tested it.

## Record and operation correspondence

| Original path | Proposed path | Preserved content |
| --- | --- | --- |
| `prattail/src/wpda_runtime.rs` | `grammar-core/src/guest_body.rs` | GuestBodyData, GuestBodyHole, GuestBodyPiece, and GuestBodySourceRange |
| `prattail/src/behavioral_pred.rs` | `grammar-core/src/behavioral_pred.rs` | BehavioralPred, PredArg, QuantifiedDomain, Quantifier, independent methods, and BoundTerm |
| `prattail/src/behavioral_pred/lifecycle.rs` | `grammar-core/src/behavioral_pred/lifecycle.rs` | RebuildTask through collect_arg, including admission and cleanup |
| `prattail/src/behavioral_pred/lifecycle.rs` | Same path | LowerTask and the original behavioral-formula conversion |

The first four moved sections match the original bytes. Existing comments remain, and the patch adds no Rust comments.
Only two private helper paths change in the lowering worker.
The three private conversion helpers use equivalent explicit arguments because their types now belong to grammar-core.
The record reexports preserve nominal type identity at the old PraTTaIL and runtime paths.

The two decider methods now belong to `mettail_prattail::behavioral_pred::BehavioralPredDecider`.
External callers must import this trait to use `to_behavioral_formula` or `behavioral_tier` with method syntax.
The runtime module and root also reexport the trait. This change does not preserve all external source compatibility.
The draft updates the two known external consumers. The independent recursive oracle remains unchanged.

## Prior verification and limits

Progress 31770 records the prior source gate before Rust drafting. The gate pins ten source hashes and five original sections.
`BehavioralFlatCopy.v` supplies applicable flat argument and domain recipes, plus conditional cleanup-credit arithmetic.
The bounded search found no matching historical proof receipt. It also found no receipt for the full recursive predicate worker.
This component does not claim either receipt exists. It does not treat the flat model as a proof of recursive reconstruction.
The relocation uses exact source correspondence and the existing independent operation tests. It introduces no new algorithm or formal model.

The source comparison preserves constructor order, callback order, admission amounts, refusal, and destructor bodies.
The unchanged BoundTerm implementation treats predicates as leaves. Its variable visitors and close/open methods remain no-ops.
The type-identity control does not independently test BoundTerm behavior. The source comparison establishes only that these bodies did not change.

## Required validation

The pending batch contains 14 tests: five lifecycle controls, six lowering controls, and three existing predicate unit controls.
The lifecycle file retains the recursive oracle, every-callback refusal checks, and the 20,000-depth control on a 256 KiB stack.
One added compile-time control connects all eight record types through their old public paths.
The lowering controls retain the original relational evaluation and tier expectations.
No Cargo command or proof checker ran during draft preparation.

The operation map is `formal/rocq/prattail_wpda_runtime/property-maps/SharedPassivePayloadRecords.json`.
The prior gate, source comparison, and file manifest reside under `formal/rocq/prattail_wpda_runtime/evidence/20261203-shared-passive-payload-r1`.
The manifest pins original and proposed hashes. The comparison receipt does not establish Rust compilation.
The evidence also retains the exact executed comparison script, `package.py`, and its source hash.
The existing `prepare_prior.py` script and `preparation-inputs.json` identify the input paths, section hashes, and original base commit.
The archived comparison requires that recorded input layout. It does not run against an already relocated source tree without those original inputs.
The planned commands use Cargo package `prattail` with `--locked`. The library name remains `mettail_prattail`.

## Component boundary

FltNode, selector validation, evaluator behavior, parser dispatch, source capture, and stored transport remain outside this relocation.
Task 14788 owns source capture. Task 14783 owns complete stored payload transport.
Guest selectors retain their existing source contract. This component does not reconstruct FreeVar identity or assign a nominal selector sort.
The new shared record modules require no new Cargo dependency.
'''
durable('docs/work-logs/2026-12-03-shared-passive-payload-records.md', doc)

def patch_tree(tree, destination, original_root):
    chunks = []
    for path in sorted(p for p in tree.rglob('*') if p.is_file()):
        relative = str(path.relative_to(tree))
        previous = original_root / relative
        before = previous.read_text() if previous.exists() else ''
        after = path.read_text()
        if before == after: continue
        chunks.append('diff --git a/' + relative + ' b/' + relative + '\n')
        if not previous.exists(): chunks.append('new file mode 100644\n')
        chunks.extend(difflib.unified_diff(before.splitlines(True), after.splitlines(True),
                      fromfile='a/' + relative if previous.exists() else '/dev/null', tofile='b/' + relative))
    destination.write_text(''.join(chunks))

patch_tree(RUST, OUT / 'rust.patch', MTL)
patch_tree(DOCS, OUT / 'docs.patch', MTL)
(OUT / 'source-correspondence.json').write_text(json.dumps(receipt, indent=2) + '\n')
(OUT / 'source-manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
(OUT / 'focused-commands.txt').write_text('\n'.join(commands) + '\n')
print(json.dumps(dict(status='draft_ready', rust_files=len(rust_paths), comparisons=len(checks),
    rust_patch_sha256=sha((OUT / 'rust.patch').read_bytes()), docs_patch_sha256=sha((OUT / 'docs.patch').read_bytes()))))
