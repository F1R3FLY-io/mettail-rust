from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import time

root = Path(__file__).resolve().parents[5]
evidence = Path(__file__).resolve().parent
build = root / 'target/authored-action-occurrence-proof'
build.mkdir(parents=True, exist_ok=True)
(build / 'tmp').mkdir(exist_ok=True)
source = root / 'formal/rocq/prattail_wpda_runtime/theories/AuthoredActionOccurrenceRetention.v'
model = 'AuthoredActionOccurrenceRetention'
flags = ['-Q', str(build), 'ActionRetention']
env = dict(os.environ, TMPDIR=str(build / 'tmp'))
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
attempt = 1
while (evidence / f'compile-{attempt}.json').exists():
    attempt += 1
steps = []

def run(name, command):
    log = evidence / f'{name}-{attempt}.log'
    started = time.monotonic()
    with log.open('w') as stream:
        result = subprocess.run(command, cwd=root, env=env, stdout=stream, stderr=subprocess.STDOUT)
    record = dict(command=command, exit_code=result.returncode,
                  seconds=round(time.monotonic() - started, 3), log=log.name,
                  log_sha256=sha(log), source_sha256=sha(source))
    (evidence / f'{name}-{attempt}.json').write_text(json.dumps(record, indent=2) + '\n')
    steps.append(record)
    print(json.dumps(record), flush=True)
    if result.returncode:
        print(log.read_text()[-5000:], flush=True)
        raise SystemExit(result.returncode)

run('compile', ['coqc', *flags, '-o', str(build / f'{model}.vo'), str(source)])
run('kernel', ['coqchk', *flags, '-silent', f'ActionRetention.{model}'])
names = re.findall(r'^Theorem (\w+)', source.read_text(), re.M)
assumptions = build / 'Assumptions.v'
assumptions.write_text(f'From ActionRetention Require Import {model}.\n' + ''.join(
    f'Print Assumptions {model}.{model}.{name}.\n' for name in names))
run('assumptions', ['coqc', *flags, str(assumptions)])
assert (evidence / f'assumptions-{attempt}.log').read_text().count('Closed under the global context') == len(names)
record = dict(status='passed', checked_at=time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()),
              source=str(source.relative_to(root)), source_sha256=sha(source),
              object_sha256=sha(build / f'{model}.vo'), declarations=names, steps=steps,
              scope='Selected-branch metadata retention only. Existing classifiers, occurrence selection, and reduction workers are reused.')
(evidence / 'proof-before-rust.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({'status': 'passed', 'closed_declarations': len(names)}), flush=True)
