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
build = node / 'target/scratch/14733-map-dispatch-proof'
evidence = pathlib.Path(__file__).parent
source = repo / 'formal/rocq/rewrite_extension/theories/SoleMapPairDispatch.v'
build.mkdir(parents=True, exist_ok=True)
(build / 'tmp').mkdir(exist_ok=True)
os.environ['TMPDIR'] = str(build / 'tmp')

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

line = next(line for line in pathlib.Path('/proc/self/cgroup').read_text().splitlines()
            if line.startswith('0::'))
cgroup = pathlib.Path('/sys/fs/cgroup') / line[3:].lstrip('/')
assert (cgroup / 'memory.max').read_text().strip() == str(512 * 1024**2)
assert (cgroup / 'memory.swap.max').read_text().strip() == '0'
flags = ['-Q', str(build), 'MapDispatch']
declarations = re.findall(r'^Theorem ([a-zA-Z0-9_]+)', source.read_text(), re.MULTILINE)
attempt = len(list(evidence.glob('attempt-*.log'))) + 1
logpath = evidence / f'attempt-{attempt}.log'
started = time.monotonic()
result = {'task_id': 14733, 'status': 'running', 'checked_before_rust': True,
          'checked_at': datetime.now(timezone.utc).isoformat(),
          'source': str(source.relative_to(repo)), 'source_sha256': digest(source),
          'memory_cap_bytes': 512 * 1024**2, 'swap_cap_bytes': 0,
          'declarations': declarations, 'commands': [], 'log': logpath.name,
          'scope': 'Local dispatch and flatten eligibility only. Existing pair algorithms and metadata producer proofs are reused without recompilation.'}
with logpath.open('w') as log:
    def run(command):
        log.write('\n' + ' '.join(command) + '\n')
        log.flush()
        before = time.monotonic()
        completed = subprocess.run(command, stdout=log, stderr=subprocess.STDOUT)
        result['commands'].append({'command': command, 'exit_code': completed.returncode,
                                   'seconds': round(time.monotonic() - before, 3)})
        if completed.returncode:
            raise RuntimeError(f'command exited {completed.returncode}')
    try:
        target = build / source.name
        shutil.copyfile(source, target)
        run(['coqc', *flags, str(target)])
        assumptions = build / 'SoleMapPairDispatchAssumptions.v'
        assumptions.write_text('From MapDispatch Require Import SoleMapPairDispatch.\n' +
            ''.join(f'Print Assumptions SoleMapPairDispatch.SoleMapPairDispatch.{name}.\n'
                    for name in declarations))
        offset = log.tell()
        run(['coqc', *flags, str(assumptions)])
        log.flush()
        with logpath.open('rb') as captured:
            captured.seek(offset)
            text = captured.read().decode()
        assert text.splitlines().count('Closed under the global context') == len(declarations)
        run(['coqchk', '-silent', *flags, 'MapDispatch.SoleMapPairDispatch'])
        result.update(status='passed', closed_assumptions=len(declarations),
                      object_sha256=digest(target.with_suffix('.vo')))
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
