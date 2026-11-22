import hashlib
import json
import os
import pathlib
import shutil
import subprocess
import time
from datetime import datetime, timezone

repo = pathlib.Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
cache = pathlib.Path('/home/dylon/Workspace/f1r3fly.io/f1r3node-rust-f1r3lang/target/scratch/campaign-253006b4/owned-field-layout-proof')
evidence = repo / 'formal/rocq/rewrite_extension/evidence/20261122-installed-argument-inverse-r1'
source = repo / 'formal/rocq/rewrite_extension/theories/InstalledArgumentInverse.v'
receipt = repo / 'formal/rocq/rewrite_extension/evidence/20261120-installed-argument-join-r1/proof-before-rust.json'

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

previous = json.loads(receipt.read_text())
assert previous['status'] == 'passed'
validated = []
for row in previous['unchanged_dependencies']:
    namespace, name = row['module'].rsplit('.', 1)
    path = cache / namespace / (name + '.v')
    assert digest(path) == row['source_sha256'], row['module']
    assert digest(path.with_suffix('.vo')) == row['object_sha256'], row['module']
    validated.append(row)
reused = [
    ('RuntimeGrammar.InstalledFltHeadCodec', 'formal/rocq/runtime_grammar/theories/InstalledFltHeadCodec.v'),
    ('IntegratedRewrite.RewriteConstructorArguments', 'formal/rocq/rewrite_extension/theories/RewriteConstructorArguments.v'),
]
for module, path in reused:
    row = next(item for item in validated if item['module'] == module)
    assert digest(repo / path) == row['source_sha256'], module
flags = []
for namespace in sorted(path.name for path in cache.iterdir() if path.is_dir()):
    flags += ['-R' if namespace == 'IntegratedRewrite' else '-Q', str(cache / namespace), namespace]
cgroup_line = next(line for line in pathlib.Path('/proc/self/cgroup').read_text().splitlines() if line.startswith('0::'))
cgroup = pathlib.Path('/sys/fs/cgroup') / cgroup_line[3:].lstrip('/')
assert (cgroup / 'memory.max').read_text().strip() == str(2 * 1024**3)
assert (cgroup / 'memory.swap.max').read_text().strip() == '0'
attempt = len(list(evidence.glob('attempt-*.json'))) + 1
logpath = evidence / f'attempt-{attempt}.log'
commands = []
started = time.monotonic()
result = {
    'task_id': 14547,
    'status': 'running',
    'checked_before_rust': True,
    'source': str(source.relative_to(repo)),
    'source_sha256': digest(source),
    'checked_at': datetime.now(timezone.utc).isoformat(),
    'reuse_receipt': str(receipt.relative_to(repo)),
    'reuse_receipt_sha256': digest(receipt),
    'unchanged_dependencies': validated,
    'memory_cap_bytes': 2 * 1024**3,
    'swap_cap_bytes': 0,
    'temporary_directory': os.environ['TMPDIR'],
    'commands': commands,
    'log': logpath.name,
    'declarations': ['checked_gather_restores_exact_physical_order'],
}
with logpath.open('w') as log:
    def run(command):
        log.write('\n' + ' '.join(command) + '\n')
        log.flush()
        before = time.monotonic()
        completed = subprocess.run(command, stdout=log, stderr=subprocess.STDOUT)
        commands.append({'command': command, 'exit_code': completed.returncode, 'seconds': round(time.monotonic() - before, 3)})
        if completed.returncode:
            raise RuntimeError(f'command exited {completed.returncode}')
    try:
        target = cache / 'IntegratedRewrite' / source.name
        shutil.copyfile(source, target)
        run(['coqc', *flags, str(target)])
        assumptions = cache / 'IntegratedRewrite' / 'InstalledArgumentInverseAssumptions.v'
        assumptions.write_text('From IntegratedRewrite Require Import InstalledArgumentInverse.\nPrint Assumptions InstalledArgumentInverse.InstalledArgumentInverse.checked_gather_restores_exact_physical_order.\n')
        offset = log.tell()
        run(['coqc', *flags, str(assumptions)])
        log.flush()
        with logpath.open('rb') as captured:
            captured.seek(offset)
            assumptions_text = captured.read().decode()
        assert assumptions_text.splitlines().count('Closed under the global context') == 1
        run(['coqchk', '-silent', *flags, 'IntegratedRewrite.InstalledArgumentInverse'])
        result.update(status='passed', object_sha256=digest(target.with_suffix('.vo')), closed_assumptions=1)
    except Exception as error:
        result.update(status='failed', error=str(error))
result['elapsed_seconds'] = round(time.monotonic() - started, 3)
result['log_sha256'] = digest(logpath)
(evidence / f'attempt-{attempt}.json').write_text(json.dumps(result, indent=2) + '\n')
if result['status'] == 'passed':
    (evidence / 'proof-before-rust.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({key: result[key] for key in ('status', 'source_sha256', 'elapsed_seconds', 'log')}))
if result['status'] != 'passed':
    print(logpath.read_text()[-2500:])
    raise SystemExit(1)
