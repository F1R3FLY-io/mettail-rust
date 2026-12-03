from pathlib import Path
import hashlib
import json
import subprocess

MTL = Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
OUT = Path(__file__).parent
sha = lambda data: hashlib.sha256(data).hexdigest()
source_paths = [
    'grammar-core/src/lib.rs',
    'prattail/src/behavioral_pred.rs',
    'prattail/src/behavioral_pred/lifecycle.rs',
    'prattail/src/wpda_runtime.rs',
    'runtime/src/behavioral_pred.rs',
    'runtime/src/lib.rs',
    'prattail/tests/behavioral_predicate_lifecycle.rs',
    'prattail/tests/behavioral_lowering_snapshot.rs',
    'prattail/tests/support/behavioral_pred_recursive_oracle.rs',
    'formal/rocq/rho_bridge/theories/BehavioralFlatCopy.v',
]
sources = {}
for name in source_paths:
    content = (MTL / name).read_bytes()
    target = OUT / 'prior' / name
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(content)
    sources[name] = sha(content)

pred = (MTL / source_paths[1]).read_text()
life = (MTL / source_paths[2]).read_text()
guest = (MTL / source_paths[3]).read_text()
sections = [
    ('predicate_records_and_independent_methods', source_paths[1],
     pred[pred.index('use moniker::'):pred.index('// ═')],
     'grammar-core/src/behavioral_pred.rs', 'Exact bytes, including declarations, method bodies, and existing comments.'),
    ('predicate_bound_term_domain_and_display', source_paths[1],
     pred[pred.index('// ═', pred.index('fn to_qdomain_value')):pred.index('#[cfg(test)]')],
     'grammar-core/src/behavioral_pred.rs', 'Exact bytes. BoundTerm remains a no-op for host variables.'),
    ('independent_lifecycle_worker', source_paths[2],
     life[life.index('enum RebuildTask'):life.index('enum LowerTask')],
     'grammar-core/src/behavioral_pred/lifecycle.rs', 'Exact bytes from RebuildTask through collect_arg. No scheduling, allocation, refusal, or cleanup changes.'),
    ('guest_records', source_paths[3],
     guest[guest.index('#[derive(Debug, Clone, PartialEq, Eq)]\npub struct GuestBodyData'):guest.index('impl fmt::Debug for ActionArg')],
     'grammar-core/src/guest_body.rs', 'Exact bytes. The preceding ActionArg documentation remains at the old public reexport.'),
    ('decider_lowering_worker', source_paths[2],
     life[life.index('enum LowerTask'):],
     source_paths[2], 'Only PredArg::to_arg -> super::to_arg and QuantifiedDomain::to_qdomain -> super::to_qdomain.'),
]
section_records = []
for label, old_path, text, new_path, change in sections:
    (OUT / 'prior' / (label + '.txt')).write_text(text)
    section_records.append(dict(name=label, original=old_path, proposed=new_path,
                                original_section_sha256=sha(text.encode()), allowed_change=change))

law_names = [
    'paid_argument_success_is_exact', 'cloning_argument_is_identity',
    'cloning_domain_is_identity', 'matching_variable_uses_replacement',
    'string_literal_never_substitutes', 'named_domain_never_substitutes',
    'enumerated_domain_preserves_argument_order',
    'existing_drop_event_counts_have_compositional_credit',
    'credits_add_over_private_result_forests',
]
gate = dict(
    task='mettail-m1-shared-passive-payload-records', task_id=14787,
    phase='prior_source_correspondence_before_rust_draft',
    base_commit=subprocess.check_output(['git', '-c', 'core.fsmonitor=false', 'rev-parse', 'HEAD'], cwd=MTL, text=True).strip(),
    source_sha256=sources, sections=section_records,
    applicable_model=dict(path=source_paths[-1], sha256=sources[source_paths[-1]], laws=law_names,
        scope='Flat argument/domain recipes and conditional cleanup-credit arithmetic only.',
        receipt=None,
        receipt_limit='No matching historical receipt was located in the bounded formal evidence search. No full recursive lifecycle proof is claimed. No proof was run.'),
    mechanical_gate='Preserve the original worker literally. Compare the draft sections against these pinned sections before review. Existing oracle and refusal tests remain required after application.',
    other_allowed_changes=[
        'Type definitions move to grammar-core. Old paths reexport those same nominal types.',
        'Decider methods become BehavioralPredDecider trait methods in PraTTaIL. Their bodies remain unchanged.',
        'Three private decider conversion helpers become local functions with equivalent explicit arguments.',
        'Update the two known external decider-method consumers to import BehavioralPredDecider. The independent recursive oracle is unchanged.',
        'Reexport BehavioralPredDecider through the existing runtime module and root.',
        'Add one compile-time old-path type identity test for all eight records.',
    ],
    compatibility_limit='External method-syntax callers must import BehavioralPredDecider for to_behavioral_formula and behavioral_tier. This is not complete source compatibility. The record reexports preserve type identity.',
    excluded=['FltNode', 'selector validation', 'evaluator', 'parser dispatch', 'source retention', 'stored-field codecs'],
    validation=dict(source_correspondence='pending draft comparison', rust_tests='not run', proof_runs='none'),
)
(OUT / 'prior-equivalence-gate.json').write_text(json.dumps(gate, indent=2) + '\n')
print(json.dumps({'gate': str(OUT / 'prior-equivalence-gate.json'), 'sha256': sha((OUT / 'prior-equivalence-gate.json').read_bytes()), 'sections': len(sections)}))
