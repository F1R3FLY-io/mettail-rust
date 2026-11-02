import ast
import hashlib
import json
from pathlib import Path
import re
import resource
import subprocess
import time

repo = Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
package = repo / 'formal/rocq/rewrite_extension'
run = Path('/home/dylon/Workspace/f1r3fly.io/f1r3node-rust-f1r3lang/target/verification/resume-253006b4/rewrite-components-20261102-r7')
checkpoint = run / 'completed-compilation-checkpoint'
output = run.with_name(run.name + '-kernel-recovery')

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def write_json(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n')

def load(path):
    return json.loads(path.read_text())

output.mkdir(exist_ok=False)
assert not (run / 'result.json').exists()
assert digest(package / 'sources.json') == digest(checkpoint / 'original-sources.json')
assert {p.name for p in (package / 'contracts').glob('*.json')} == {p.name for p in (checkpoint / 'contracts').glob('*.json')}
contracts = []
for path in sorted((checkpoint / 'contracts').glob('*.json')):
    assert digest(path) == digest(package / 'contracts' / path.name)
    contracts.append(load(path))
sources = load(checkpoint / 'checked-sources.json')
assert len(sources) == 98
assert len({row['module'] for row in sources}) == len(sources)

def check_sources():
    for row in sources:
        staged = Path(row['compiled_source'])
        assert digest(Path(row['input_path'])) == row['sha256'] == digest(staged)
        assert digest(staged.with_suffix('.vo')) == row['vo_sha256']
        if 'original_path' in row:
            assert digest(repo / row['original_path']) == row['original_sha256']
    for contract in contracts:
        assert digest(package / contract['source']) == contract['source_sha256']
        for row in contract['source_observations']:
            assert digest(repo / row['path']) == row['sha256']

check_sources()
operations = load(checkpoint / 'operations.json')
assert operations == load(run / 'operations.json')
assert all(row['exit_code'] == 0 for row in operations)
order = load(run / 'source-order.json')
assert len(order) == len(sources) and {row['module'] for row in order} == {row['module'] for row in sources}
expected = ['source-order'] + [row['module'] + '.compile' for row in order] + [row['module'] + '.assumptions' for row in contracts]
assert [row['operation'] for row in operations] == expected
hashes = load(checkpoint / 'log-hashes.json')
for name, value in hashes.items():
    assert digest(run / name) == value
for row in operations:
    log = Path(row['log'])
    assert log.parent == run and hashes[log.name] == digest(log)
    if 'stdout_path' in row:
        assert Path(row['stdout_path']) == run / 'source-order.paths'
paths = [(run / path).resolve() for path in (run / 'source-order.paths').read_text().split()]
assert paths == [(run / row['stage_path']).resolve() for row in order]
source_by_path = {row['path']: row for row in sources if row['storage'] == 'package'}
helpers_by_module = {}
for contract in contracts:
    module = contract['module']
    short = module.rsplit('.', 1)[1]
    names = re.findall(r'^(?:Lemma|Theorem|Corollary|Example)\s+(\w+)\s*:', (package / contract['source']).read_text(), re.M)
    assert len(names) == len(set(names)) == contract['declaration_count']
    assert set(names) == {row['name'] for row in contract['invariants']}
    queries = [module + '.' + short + '.' + name for name in names]
    helpers = []
    for helper in contract.get('changed_dependency_invariants', []):
        dependency = source_by_path[helper['source']]
        assert digest(package / helper['source']) == contract['changed_dependency_source_sha256']
        dependency_module = dependency['module']
        helpers.append(dependency_module + '.' + dependency_module.rsplit('.', 1)[1] + '.' + helper['name'])
    helpers_by_module[module] = len(helpers)
    queries += helpers
    expected_source = 'From IntegratedRewrite Require Import ' + short + '.\n' + ''.join('Print Assumptions ' + query + '.\n' for query in queries)
    assert (run / 'proof' / (short + 'Assumptions.v')).read_text() == expected_source
    log = run / (module + '.assumptions.log')
    assert log.read_text().splitlines().count('Closed under the global context') == len(queries)
ast.parse((package / 'verify.py').read_text())
flags = ['-R', str(run / 'proof'), 'IntegratedRewrite']
for namespace in ['Dovetail', 'RuntimeGrammar', 'RhoBridge', 'PrattailWpdaRuntime']:
    flags += ['-Q', str(run / 'deps' / namespace), namespace]
receipt = {'status': 'kernel_checks_running', 'original_run_status': 'aggregate_kernel_oom',
    'original_run': str(run), 'checkpoint': str(checkpoint), 'reused_passed_operations': len(operations),
    'checkpoint_hashes': {str(p.relative_to(checkpoint)): digest(p) for p in checkpoint.rglob('*') if p.is_file()},
    'current_verifier_sha256': digest(package / 'verify.py'),
    'kernel_check_mode': 'separate_process_full_dependency_closure',
    'compiler_version': subprocess.check_output(['coqc', '--version'], text=True).strip(),
    'checker_version': subprocess.check_output(['coqchk', '--version'], text=True, stderr=subprocess.STDOUT).strip()}
write_json(output / 'recovery.json', receipt)
kernel_operations = []
for contract in sorted(contracts, key=lambda row: (row['alias'] != 'P02S', row['alias'])):
    module = contract['module']
    command = ['coqchk', '-silent', *flags, module]
    log = output / (module + '.kernel.log')
    started = time.monotonic()
    with log.open('x') as stream:
        result = subprocess.run(command, stdout=stream, stderr=subprocess.STDOUT, timeout=600)
    operation = {'operation': module + '.kernel', 'module': module, 'command': command,
        'exit_code': result.returncode, 'elapsed_seconds': round(time.monotonic() - started, 3),
        'log': str(log), 'log_sha256': digest(log),
        'peak_child_rss_kib_so_far': resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}
    kernel_operations.append(operation)
    write_json(output / 'operations.json', kernel_operations)
    print(json.dumps(operation), flush=True)
    if result.returncode:
        raise SystemExit(result.returncode)
check_sources()
kernel_by_module = {row['module']: row for row in kernel_operations}
assert len(kernel_by_module) == len(contracts)
for contract in contracts:
    module = contract['module']
    contract.update(compile='passed', exported_assumptions='closed', kernel_check='passed',
        assumptions_log=str(run / (module + '.assumptions.log')),
        contracts_sha256=digest(package / 'contracts' / Path(contract['source']).with_suffix('.json').name),
        closed_dependency_declarations=helpers_by_module[module],
        kernel_log=kernel_by_module[module]['log'], kernel_check_mode='separate_process_full_dependency_closure',
        dependency_closure='checked-sources.json', compilation_recovery='recovery.json')
    for row in contract['invariants'] + contract.get('changed_dependency_invariants', []):
        row.update(compile='passed', exported_assumptions='closed', kernel_check='passed')
    write_json(output / (contract['alias'] + '-result.json'), contract)
write_json(output / 'checked-sources.json', sources)
summary = {'status': 'passed', 'compiler_version': receipt['compiler_version'],
    'checker_version': receipt['checker_version'], 'source_modules': len(sources),
    'components': [{key: row[key] for key in ['alias', 'task_id', 'module', 'declaration_count', 'source_sha256']} for row in contracts],
    'closed_declarations': sum(row['declaration_count'] for row in contracts),
    'closed_dependency_declarations': sum(helpers_by_module.values()),
    'kernel_check_mode': 'separate_process_full_dependency_closure',
    'integrated_gate_passed': False, 'extension_rust_changed': False,
    'implementation_properties_run': False, 'task_completion_audits_run': False,
    'peak_child_rss_kib': max(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss, max(row['peak_child_rss_kib_so_far'] for row in operations)),
    'manifest_sha256': digest(package / 'sources.json'), 'verifier_sha256': digest(package / 'verify.py'),
    'recovery_script_sha256': digest(Path(__file__)), 'compilation_recovery': 'recovery.json',
    'original_aggregate_check_passed': False}
receipt['status'] = 'recovered_checks_passed'
write_json(output / 'recovery.json', receipt)
write_json(output / 'result.json', summary)
print(json.dumps(summary), flush=True)
