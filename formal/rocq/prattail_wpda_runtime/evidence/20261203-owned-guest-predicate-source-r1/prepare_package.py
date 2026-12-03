from pathlib import Path
import hashlib
import json
import subprocess

MTL = Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
OUT = Path(__file__).resolve().parent

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def record(relative):
    path = MTL / relative
    return {'path': relative, 'sha256': sha(path)}

bindings = [
    ('FltSelectorBinding', 'rho_bridge',
     'formal/rocq/rewrite_extension/evidence/20261104-g01-r1/checked-sources.json', 'checked'),
    ('OwnedActionSourceRetention', 'prattail_wpda_runtime',
     'formal/rocq/prattail_wpda_runtime/evidence/20261123-owned-action-retention-r1/proof-before-rust.json', 'checked'),
    ('AccountedRuntimeSourceView', 'prattail_wpda_runtime',
     'formal/rocq/prattail_wpda_runtime/evidence/20261202-accounted-source-view-r1/proof-before-rust.json', 'checked'),
    ('GuestModeDescriptorProjection', 'prattail_wpda_runtime',
     'formal/rocq/prattail_wpda_runtime/evidence/20261105-inline-capture-r1/input-hashes.json', 'input_hash_only'),
    ('RholangFltTransport', 'rho_bridge', None, 'receipt_unbound'),
]
reuse = []
for name, project, receipt, status in bindings:
    source = record(f'formal/rocq/{project}/theories/{name}.v')
    entry = {'name': name, 'source': source, 'status': status}
    if receipt:
        entry['receipt'] = record(receipt)
        entry['receipt_contains_source_hash'] = source['sha256'] in (MTL / receipt).read_text()
        assert entry['receipt_contains_source_hash'], name
    reuse.append(entry)

paths = [
    'grammar-core/src/guest_body.rs',
    'grammar-core/src/behavioral_pred.rs',
    'grammar-core/src/behavioral_pred/lifecycle.rs',
    'grammar-core/src/runtime_source.rs',
    'grammar-core/src/runtime_source/view.rs',
    'grammar-core/src/runtime_source/view/tests.rs',
    'prattail/src/wpda_runtime.rs',
    'prattail/src/wpda_transitions/binder.rs',
    'prattail/src/wpda_transitions/prefix.rs',
    'prattail/src/wpda_owned/engine.rs',
    'prattail/src/wpda_owned/engine/binder.rs',
    'prattail/src/wpda_owned/actions/provider/retained.rs',
    'macros/src/gen/runtime/wpda_codegen/binder.rs',
    'runtime/src/flt_node.rs',
]
data = {
    'task': 14788,
    'public_id': 'mettail-m1-owned-guest-predicate-source',
    'status': 'revised_review_only_no_rust_or_proof_run',
    'source_base_commit': subprocess.check_output(['git', '-C', str(MTL), 'rev-parse', 'HEAD'], text=True).strip(),
    'prerequisite_commit': '6314fe64ae34581ff6f6998f1ee7d0952c7290e1',
    'reuse': reuse,
    'inputs': [record(path) for path in paths],
    'local_model': {'path': 'OwnedGuestPredicateSource.v', 'sha256': sha(OUT / 'OwnedGuestPredicateSource.v'), 'theorems': 1, 'status': 'unrun'},
    'limits': [
        'GuestModeDescriptorProjection input hashes do not establish a proof pass.',
        'RholangFltTransport has no bound pass receipt in the bounded inspection.',
        'The local composition assumes the existing original constructor result. Exact extraction of intern/bounds/validation remains a source correspondence obligation.',
        'AccountedRuntimeSourceView has no Guest or Predicate event constructors. Its worklist and first-refusal laws apply through the unchanged control worker and its exact new event cases.',
        'No complete payload lifecycle theorem is claimed from BehavioralFlatCopy.',
    ],
}
(OUT / 'prior-reuse.json').write_text(json.dumps(data, indent=2) + '\n')
print(json.dumps({'inputs': len(paths), 'reuse': [{ 'name': x['name'], 'status': x['status']} for x in reuse], 'model_sha256': data['local_model']['sha256'], 'manifest_sha256': sha(OUT / 'prior-reuse.json')}))
