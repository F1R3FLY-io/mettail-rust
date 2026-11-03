from pathlib import Path
import hashlib
import json
import os
import re
import resource
import subprocess
import time

root = Path('/home/dylon/Workspace/f1r3fly.io/f1r3node-rust-f1r3lang/target/scratch/campaign-253006b4')
package = root / 'm1-p04-package'
output = root / 'p04-closure-20261103-r9'
repo = Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
digest = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()

def write(name, data):
    (output / name).write_text(json.dumps(data, indent=2) + '\n')

original_operations = json.loads((output / 'operations.json').read_text())
passed = {row['operation']: row for row in original_operations if row['exit_code'] == 0}
protected = [package / 'sources.json', package / 'verify.py', output / 'operations.json',
    *sorted((package / 'contracts').glob('*.json')), *[Path(row['log']) for row in original_operations]]
protected_hashes = {str(path): digest(path) for path in protected}
contracts = [json.loads(path.read_text()) for path in sorted((package / 'contracts').glob('*.json'))]
sources = json.loads((package / 'sources.json').read_text()) + [row['proof_source'] for row in contracts]
assert len(sources) == len({row['module'] for row in sources}) == 102
checked_sources = []
for row in sources:
    source = (package if row['storage'] == 'package' else repo) / row['path']
    compiled = output / row['stage_path']
    assert digest(source) == digest(compiled) == row['sha256'], row['module']
    assert row['module'] + '.compile' in passed
    if 'original_path' in row:
        assert digest(repo / row['original_path']) == row['original_sha256']
    checked_sources.append({**row, 'input_path': str(source), 'compiled_source': str(compiled),
        'vo_sha256': digest(compiled.with_suffix('.vo'))})
for contract in contracts:
    source = package / contract['source']
    assert digest(source) == contract['source_sha256']
    declarations = re.findall(r'^(?:Lemma|Theorem|Corollary|Example)\s+(\w+)\s*:', source.read_text(), re.M)
    assert len(declarations) == len(set(declarations)) == contract['declaration_count']
    assert set(declarations) == {row['name'] for row in contract['invariants']}
    assert not re.search(r'^\s*(Admitted|Axioms?|Parameters?|Abort)\b', source.read_text(), re.M)
    for row in contract['source_observations']:
        assert digest(repo / row['path']) == row['sha256']
    count = len(declarations) + len(contract.get('changed_dependency_invariants', []))
    label = contract['module'] + '.assumptions'
    assert label in passed
    assert Path(passed[label]['log']).read_text().splitlines().count('Closed under the global context') == count

missing = [row['module'] for row in contracts if row['module'] + '.kernel' not in passed]
assert missing == ['IntegratedRewrite.RewriteUnkeyedFieldCorrespondence', 'IntegratedRewrite.RewriteVariantFieldLayout']
write('failure.json', {'status': 'interrupted', 'systemd_result': 'oom-kill', 'memory_limit_bytes': 1073741824,
    'memory_swap_max_bytes': 0, 'uncompleted_kernel_targets': missing,
    'original_operations': 'operations.json', 'source_changes_for_recovery': False})
write('recovery-inputs.json', {'sources': checked_sources, 'missing_kernel_targets': missing,
    'ocamlrunparam': 'o=50,v=0x400', 'dependency_skip_options': [],
    'vo_hash_boundary': 'Pre-recovery checkpoint of the already compiled objects.',
    'preserved_manifest_contract_and_log_hashes': protected_hashes,
    'original_operations_sha256': digest(output / 'operations.json')})
flags = ['-R', str(output / 'proof'), 'IntegratedRewrite']
for namespace in ['Dovetail', 'RuntimeGrammar', 'RhoBridge', 'PrattailWpdaRuntime']:
    flags += ['-Q', str(output / 'deps' / namespace), namespace]
env = os.environ.copy()
env['OCAMLRUNPARAM'] = 'o=50,v=0x400'
env['TMPDIR'] = str(root / 'tmp')
recovery = []
for module in missing:
    command = ['coqchk', '-silent', *flags, module]
    log = output / (module + '.kernel-recovery.log')
    started = time.monotonic()
    with log.open('x') as stream:
        result = subprocess.run(command, env=env, stdout=stream, stderr=subprocess.STDOUT, timeout=600)
    receipt = {'operation': module + '.kernel', 'command': command, 'exit_code': result.returncode,
        'elapsed_seconds': round(time.monotonic() - started, 3), 'log': str(log),
        'peak_child_rss_kib_so_far': resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}
    recovery.append(receipt)
    write('recovery-operations.json', recovery)
    print(json.dumps(receipt), flush=True)
    if result.returncode:
        print(log.read_text()[-3000:], flush=True)
        raise SystemExit(result.returncode)
    passed[receipt['operation']] = receipt
for row in checked_sources:
    assert digest(Path(row['input_path'])) == digest(Path(row['compiled_source'])) == row['sha256']
    assert digest(Path(row['compiled_source']).with_suffix('.vo')) == row['vo_sha256']
for path, expected in protected_hashes.items():
    assert digest(Path(path)) == expected, path
write('checked-sources.json', checked_sources)
for contract in contracts:
    module = contract['module']
    result = {**contract, 'compile': 'passed', 'exported_assumptions': 'closed', 'kernel_check': 'passed',
        'assumptions_log': passed[module + '.assumptions']['log'], 'kernel_log': passed[module + '.kernel']['log'],
        'dependency_closure': 'checked-sources.json', 'kernel_check_mode': 'separate_process_full_dependency_closure',
        'closed_dependency_declarations': len(contract.get('changed_dependency_invariants', [])),
        'contracts_sha256': digest(package / 'contracts' / (module.rsplit('.', 1)[1] + '.json')),
        'evidence_composition': 'Original successful operations plus two targeted kernel recovery operations.'}
    for row in result['invariants'] + result.get('changed_dependency_invariants', []):
        row.update(compile='passed', exported_assumptions='closed', kernel_check='passed')
    write(contract['alias'] + '-result.json', result)
summary = {'status': 'passed', 'compiler_version': subprocess.check_output(['coqc', '--version'], text=True).strip(),
    'source_modules': len(checked_sources), 'kernel_check_mode': 'separate_process_full_dependency_closure',
    'components': [{key: row[key] for key in ['alias', 'task_id', 'module', 'declaration_count', 'source_sha256']} for row in contracts],
    'closed_declarations': sum(row['declaration_count'] for row in contracts),
    'closed_dependency_declarations': sum(len(row.get('changed_dependency_invariants', [])) for row in contracts),
    'integrated_gate_passed': False, 'extension_rust_changed': False, 'implementation_properties_run': False,
    'task_completion_audits_run': False, 'manifest_sha256': digest(package / 'sources.json'),
    'verifier_sha256': digest(package / 'verify.py'), 'recovery_script_sha256': digest(Path(__file__)),
    'peak_child_rss_kib': max([row['peak_child_rss_kib_so_far'] for row in original_operations + recovery]),
    'recovery_peak_child_rss_kib': resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
    'original_failure': 'failure.json', 'recovery_operations': 'recovery-operations.json',
    'evidence_composition': 'Original successful operations plus two targeted kernel recovery operations.'}
write('result.json', summary)
write('recovery.json', {'status': 'passed', 'ocamlrunparam': env['OCAMLRUNPARAM'],
    'source_changes': False, 'proof_changes': False, 'rechecked_kernel_targets': missing,
    'memory_limit_bytes': 1073741824, 'memory_swap_max_bytes': 0,
    'peak_child_rss_kib': summary['recovery_peak_child_rss_kib'],
    'preserved_failure': 'failure.json', 'input_identity': 'recovery-inputs.json',
    'original_operations': 'operations.json', 'recovery_operations': 'recovery-operations.json'})
print(json.dumps(summary), flush=True)
