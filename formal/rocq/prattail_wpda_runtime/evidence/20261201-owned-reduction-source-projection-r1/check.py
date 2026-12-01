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
cache = node / 'target/scratch/campaign-253006b4'
build = cache / 'owned-reduction-source-projection-proof'
evidence = pathlib.Path(__file__).parent
source = repo / 'formal/rocq/prattail_wpda_runtime/theories/OwnedReductionSourceProjection.v'
prior_path = repo / 'formal/rocq/prattail_wpda_runtime/evidence/20261128-owned-synthesized-actions-r1/proof-before-rust.json'

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

prior = json.loads(prior_path.read_text())
assert prior['status'] == 'passed'
dependencies = [
    {'module': 'PrattailWpdaRuntime.OwnedSynthesizedActions',
     'path': cache / 'owned-synthesized-actions-proof/PrattailWpdaRuntime/OwnedSynthesizedActions',
     'source': repo / prior['source'],
     'source_sha256': prior['source_sha256'], 'object_sha256': prior['object_sha256']},
    {'module': 'IntegratedRewrite.MonikerLeafOperations',
     'path': cache / 'owned-field-layout-proof/IntegratedRewrite/MonikerLeafOperations',
     'source': repo / 'formal/rocq/rho_bridge/theories/MonikerLeafOperations.v',
     **{key: prior['unchanged_dependencies'][0][key]
        for key in ['source_sha256', 'object_sha256']}},
]
for namespace in ['IntegratedRewrite', 'PrattailWpdaRuntime', 'tmp']:
    (build / namespace).mkdir(parents=True, exist_ok=True)
for dependency in dependencies:
    path = dependency['path']
    assert digest(path.with_suffix('.v')) == dependency['source_sha256'] == digest(dependency['source'])
    assert digest(path.with_suffix('.vo')) == dependency['object_sha256']
    namespace, name = dependency['module'].split('.')
    for extension in ['.v', '.vo']:
        link = build / namespace / (name + extension)
        if not link.exists():
            link.symlink_to(path.with_suffix(extension))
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
result = {'task_id': 14700, 'status': 'running', 'checked_before_rust': True,
          'source': str(source.relative_to(repo)), 'source_sha256': digest(source),
          'checked_at': datetime.now(timezone.utc).isoformat(),
          'reuse_receipt': str(prior_path.relative_to(repo)),
          'reuse_receipt_sha256': digest(prior_path),
          'unchanged_dependencies': [
              {key: row[key] for key in ['module', 'source_sha256', 'object_sha256']}
              for row in dependencies],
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
        assumptions = build / 'PrattailWpdaRuntime/OwnedReductionSourceProjectionAssumptions.v'
        assumptions.write_text('From PrattailWpdaRuntime Require Import OwnedReductionSourceProjection.\n' +
            ''.join(f'Print Assumptions OwnedReductionSourceProjection.OwnedReductionSourceProjection.{name}.\n'
                    for name in declarations))
        offset = log.tell()
        run(['coqc', *flags, str(assumptions)])
        log.flush()
        with logpath.open('rb') as captured:
            captured.seek(offset)
            assumptions_text = captured.read().decode()
        assert assumptions_text.splitlines().count('Closed under the global context') == len(declarations)
        run(['coqchk', '-silent', *flags, 'PrattailWpdaRuntime.OwnedReductionSourceProjection'])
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
