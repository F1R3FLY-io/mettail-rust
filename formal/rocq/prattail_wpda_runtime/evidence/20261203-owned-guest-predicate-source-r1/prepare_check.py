from pathlib import Path
import hashlib
import json
import re
import shutil
import subprocess

MTL = Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
OUT = Path(__file__).resolve().parent
EVIDENCE = 'formal/rocq/prattail_wpda_runtime/evidence/20261203-owned-guest-predicate-source-r1'

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

sources = [
    ('RhoBridge', 'rho_bridge', 'MonikerLeafOperations', []),
    ('RhoBridge', 'rho_bridge', 'FltSelectorBinding', ['RhoBridge.MonikerLeafOperations']),
    ('IndexedScope', 'rewrite_extension', 'RewriteScopeActionAssociation', []),
    ('PrattailWpdaRuntime', 'prattail_wpda_runtime', 'OwnedActionAdapter', []),
    ('PrattailWpdaRuntime', 'prattail_wpda_runtime', 'OwnedActionSourceRetention',
     ['IndexedScope.RewriteScopeActionAssociation', 'PrattailWpdaRuntime.OwnedActionAdapter']),
    ('PrattailWpdaRuntime', 'prattail_wpda_runtime', 'GuestModeDescriptorProjection', []),
    ('RhoBridge', 'rho_bridge', 'RholangFrontendAdmission', []),
    ('RhoBridge', 'rho_bridge', 'RholangFltTransport', ['RhoBridge.RholangFrontendAdmission']),
]
compile_sources = []
durable_inputs = []
dependencies = []
for namespace, directory, name, parents in sources:
    path = f'formal/rocq/{directory}/theories/{name}.v'
    source = MTL / path
    imports = re.findall(r'^From\s+(\w+)\s+Require\s+(?:(?:Import|Export)\s+)?([\w\s.]+?)\.(?=\s|$)', source.read_text(), re.M)
    observed = []
    for imported_namespace, modules in imports:
        if imported_namespace != 'Stdlib':
            observed.extend(f'{imported_namespace}.{module}' for module in modules.split())
    assert observed == parents, (name, observed, parents)
    item = {'path': path, 'sha256': sha(source), 'namespace': namespace, 'filename': name + '.v',
            'module': namespace + '.' + name, 'role': 'unchanged-dependency', 'project_imports': parents,
            'stdlib_imports': [modules.split() for imported_namespace, modules in imports if imported_namespace == 'Stdlib']}
    compile_sources.append(item)
    dependencies.append(item)
    durable_inputs.append({'path': path, 'sha256': item['sha256']})
for name, role, directory in [
    ('OwnedGuestPredicateSource', 'local-model', 'formal/rocq/prattail_wpda_runtime/theories'),
    ('OwnedGuestPredicateSourceAssumptions', 'local-assumptions', EVIDENCE),
]:
    local = OUT / (name + '.v')
    item = {'path': directory + '/' + local.name, 'sha256': sha(local), 'namespace': 'PrattailWpdaRuntime',
            'filename': local.name, 'module': 'PrattailWpdaRuntime.' + name, 'role': role}
    compile_sources.append(item)
    durable_inputs.append({'path': item['path'], 'sha256': item['sha256']})
for name in ['check.py', 'prior-reuse.json', 'source-correspondence.json', 'law-audit.md',
             'prepare_correspondence.py', 'prepare_check.py']:
    durable_inputs.append({'path': EVIDENCE + '/' + name, 'sha256': sha(OUT / name)})
reuse = json.loads((OUT / 'prior-reuse.json').read_text())
for item in reuse['inputs']:
    durable_inputs.append(item)
for item in reuse['reuse']:
    if 'receipt' in item:
        durable_inputs.append(item['receipt'])
new_declarations = ['PrattailWpdaRuntime.OwnedGuestPredicateSource.OwnedGuestPredicateSource.retained_capture_event_uses_original_selector_close']
original = [
    'GuestModeDescriptorProjection.original_guest_descriptor_relocation',
    'GuestModeDescriptorProjection.first_matching_token_without_push_stops_lookup',
    'GuestModeDescriptorProjection.first_matching_mode_controls_output',
    'GuestModeDescriptorProjection.matching_duplicate_occurrences_are_retained',
    'GuestModeDescriptorProjection.unmatched_push_emits_no_name',
    'RholangFltTransport.stage_retains_capture_and_host_polarity',
    'RholangFltTransport.runtime_projection_retains_exact_payloads',
    'RholangFltTransport.runtime_projection_does_not_merge_pieces',
    'RholangFltTransport.runtime_projection_retains_telescope_order',
    'RholangFltTransport.runtime_projection_retains_each_occurrence',
    'RholangFltTransport.optional_category_is_not_inferred_by_transport',
]
binaries = []
for tool in ['coqc', 'coqchk']:
    path = Path(shutil.which(tool)).resolve()
    binaries.append({'path': str(path), 'sha256': sha(path)})
manifest = {
    'task_id': 14788,
    'status': 'prepared_not_run',
    'local_model': compile_sources[-2],
    'runner_sha256': sha(OUT / 'check.py'),
    'namespaces': ['RhoBridge', 'IndexedScope', 'PrattailWpdaRuntime'],
    'compile_sources': compile_sources,
    'project_dependencies': dependencies,
    'durable_inputs': list({item['path']: item for item in durable_inputs}.values()),
    'toolchain': {'version': subprocess.check_output(['coqc', '--version'], text=True).strip(), 'binaries': binaries},
    'new_declarations': new_declarations,
    'bound_original_declarations': original,
    'expected_closed_assumptions': 12,
    'kernel_modules': ['PrattailWpdaRuntime.OwnedGuestPredicateSource',
                       'PrattailWpdaRuntime.GuestModeDescriptorProjection', 'RhoBridge.RholangFltTransport'],
    'dependency_mode': 'Recompile the exact eight unchanged project sources into the isolated work directory. The complete prior object closure is unavailable.',
}
(OUT / 'input-manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
command = ('systemd-run --user --scope -p MemoryMax=536870912 -p MemorySwapMax=0 -p TasksMax=32 '
           'python3 ' + str(MTL / EVIDENCE / 'check.py') + ' --mtl ' + str(MTL) + ' --scratch ' + str(OUT / 'check-output'))
(OUT / 'proof-command.txt').write_text(command + '\n')
print(json.dumps({'project_dependencies': len(dependencies), 'new_theorems': 1, 'selected_original_statements': len(original),
                  'manifest_sha256': sha(OUT / 'input-manifest.json'), 'runner_sha256': manifest['runner_sha256']}))
