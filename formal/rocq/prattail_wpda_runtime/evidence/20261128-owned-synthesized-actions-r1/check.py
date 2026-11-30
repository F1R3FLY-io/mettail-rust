import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import time
from datetime import datetime, timezone

repo = pathlib.Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
node = pathlib.Path('/home/dylon/Workspace/f1r3fly.io/f1r3node-rust-f1r3lang')
cache = node / 'target/scratch/campaign-253006b4/owned-field-layout-proof'
build = node / 'target/scratch/campaign-253006b4/owned-synthesized-actions-proof'
evidence = pathlib.Path(__file__).parent
source = repo / 'formal/rocq/prattail_wpda_runtime/theories/OwnedSynthesizedActions.v'
receipt = repo / 'formal/rocq/rewrite_extension/evidence/20261123-installed-stored-field-r1/proof-before-rust.json'

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

previous = json.loads(receipt.read_text())
assert previous['status'] == 'passed'
dependency = next(row for row in previous['unchanged_dependencies']
                  if row['module'] == 'IntegratedRewrite.MonikerLeafOperations')
cached = cache / 'IntegratedRewrite/MonikerLeafOperations.v'
original = repo / 'formal/rocq/rho_bridge/theories/MonikerLeafOperations.v'
assert digest(cached) == dependency['source_sha256'] == digest(original)
assert digest(cached.with_suffix('.vo')) == dependency['object_sha256']
for namespace in ['IntegratedRewrite', 'PrattailWpdaRuntime', 'tmp']:
    (build / namespace).mkdir(parents=True, exist_ok=True)
for extension in ['.v', '.vo']:
    link = build / 'IntegratedRewrite' / ('MonikerLeafOperations' + extension)
    if not link.exists():
        link.symlink_to(cached.with_suffix(extension))
flags = ['-Q', str(build / 'IntegratedRewrite'), 'IntegratedRewrite',
         '-Q', str(build / 'PrattailWpdaRuntime'), 'PrattailWpdaRuntime']
os.environ['TMPDIR'] = str(build / 'tmp')
cgroup_line = next(line for line in pathlib.Path('/proc/self/cgroup').read_text().splitlines()
                   if line.startswith('0::'))
cgroup = pathlib.Path('/sys/fs/cgroup') / cgroup_line[3:].lstrip('/')
assert (cgroup / 'memory.max').read_text().strip() == str(512 * 1024**2)
assert (cgroup / 'memory.swap.max').read_text().strip() == '0'
attempt = len(list(evidence.glob('attempt-*.log'))) + 1
logpath = evidence / f'attempt-{attempt}.log'
declarations = re.findall(r'^Theorem ([a-zA-Z0-9_]+)', source.read_text(), re.MULTILINE)
commands = []
started = time.monotonic()
result = {'task_id': 14682, 'status': 'running', 'checked_before_rust': True,
          'source': str(source.relative_to(repo)), 'source_sha256': digest(source),
          'checked_at': datetime.now(timezone.utc).isoformat(),
          'reuse_receipt': str(receipt.relative_to(repo)),
          'reuse_receipt_sha256': digest(receipt), 'unchanged_dependencies': [dependency],
          'memory_cap_bytes': 512 * 1024**2, 'swap_cap_bytes': 0,
          'temporary_directory': str(build / 'tmp'), 'commands': commands,
          'log': logpath.name, 'declarations': declarations}
with logpath.open('w') as log:
    def run(command):
        log.write('\n' + ' '.join(command) + '\n')
        log.flush()
        before = time.monotonic()
        completed = subprocess.run(command, stdout=log, stderr=subprocess.STDOUT)
        commands.append({'command': command, 'exit_code': completed.returncode,
                         'seconds': round(time.monotonic() - before, 3)})
        if completed.returncode:
            raise RuntimeError(f'command exited {completed.returncode}')
    try:
        target = build / 'PrattailWpdaRuntime' / source.name
        assert not target.is_symlink()
        shutil.copyfile(source, target)
        run(['coqc', *flags, str(target)])
        assumptions = build / 'PrattailWpdaRuntime/OwnedSynthesizedActionsAssumptions.v'
        assumptions.write_text('From PrattailWpdaRuntime Require Import OwnedSynthesizedActions.\n' +
            ''.join(f'Print Assumptions OwnedSynthesizedActions.OwnedSynthesizedActions.{name}.\n'
                    for name in declarations))
        offset = log.tell()
        run(['coqc', *flags, str(assumptions)])
        log.flush()
        with logpath.open('rb') as captured:
            captured.seek(offset)
            assumptions_text = captured.read().decode()
        assert assumptions_text.splitlines().count('Closed under the global context') == len(declarations)
        run(['coqchk', '-silent', *flags, 'PrattailWpdaRuntime.OwnedSynthesizedActions'])
        result.update(status='passed', object_sha256=digest(target.with_suffix('.vo')),
                      closed_assumptions=len(declarations))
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
