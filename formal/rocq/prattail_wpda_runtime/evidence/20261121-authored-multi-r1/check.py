import hashlib
import json
import pathlib
import re
import shutil
import subprocess
import time
from datetime import datetime, timezone

repo = pathlib.Path(__file__).resolve().parents[5]
evidence = pathlib.Path(__file__).resolve().parent
cache = pathlib.Path('/home/dylon/Workspace/f1r3fly.io/f1r3node-rust-f1r3lang/target/scratch/campaign-253006b4/owned-field-layout-proof')
source = repo / 'formal/rocq/prattail_wpda_runtime/theories/AuthoredMultiTypeProjection.v'
namespace = 'PrattailWpdaRuntime'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


flags = []
for name in sorted(path.name for path in cache.iterdir() if path.is_dir()):
    flags += ['-R' if name == 'IntegratedRewrite' else '-Q', str(cache / name), name]
attempt = len(list(evidence.glob('attempt-*.json'))) + 1
logpath = evidence / f'attempt-{attempt}.log'
result = {
    'task_id': 14547,
    'status': 'running',
    'source': str(source.relative_to(repo)),
    'source_sha256': digest(source),
    'checked_at': datetime.now(timezone.utc).isoformat(),
    'scope': 'Local payload delta only. Existing capture scheduling and controller laws are unchanged.',
    'dependencies': [],
    'commands': [],
    'log': logpath.name,
}
started = time.monotonic()
with logpath.open('w') as log:
    def run(command):
        log.write('\n' + ' '.join(command) + '\n')
        log.flush()
        start = time.monotonic()
        process = subprocess.run(command, stdout=log, stderr=subprocess.STDOUT)
        result['commands'].append({'command': command, 'exit_code': process.returncode, 'seconds': round(time.monotonic() - start, 3)})
        if process.returncode:
            raise RuntimeError(f'command exited {process.returncode}')

    try:
        for name in ['AuthoredRuleStoreProjection', 'AuthoredRuleCaptureProjection']:
            original = repo / 'formal/rocq/prattail_wpda_runtime/theories' / f'{name}.v'
            target = cache / namespace / f'{name}.v'
            if not target.exists() or digest(target) != digest(original) or not target.with_suffix('.vo').exists():
                shutil.copyfile(original, target)
                run(['coqc', *flags, str(target)])
            result['dependencies'].append({'source': str(original.relative_to(repo)), 'source_sha256': digest(original), 'object_sha256': digest(target.with_suffix('.vo'))})
        target = cache / namespace / source.name
        shutil.copyfile(source, target)
        run(['coqc', *flags, str(target)])
        declarations = re.findall(r'^(?:Lemma|Theorem|Example)\s+(\w+)\s*:', source.read_text(), re.M)
        assumptions = cache / namespace / 'AuthoredMultiTypeProjectionAssumptions.v'
        assumptions.write_text('From PrattailWpdaRuntime Require Import AuthoredMultiTypeProjection.\n' + ''.join(f'Print Assumptions AuthoredMultiTypeProjection.AuthoredMultiTypeProjection.{name}.\n' for name in declarations))
        offset = log.tell()
        run(['coqc', *flags, str(assumptions)])
        log.flush()
        with logpath.open('rb') as handle:
            handle.seek(offset)
            text = handle.read().decode()
        assert text.splitlines().count('Closed under the global context') == len(declarations), text
        run(['coqchk', '-silent', *flags, f'{namespace}.AuthoredMultiTypeProjection'])
        result.update(status='passed', object_sha256=digest(target.with_suffix('.vo')), declarations=declarations, closed_assumptions=len(declarations))
    except Exception as error:
        result.update(status='failed', error=str(error))
result['elapsed_seconds'] = round(time.monotonic() - started, 3)
result['log_sha256'] = digest(logpath)
(evidence / f'attempt-{attempt}.json').write_text(json.dumps(result, indent=2) + '\n')
if result['status'] == 'passed':
    (evidence / 'proof-before-rust.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({key: result[key] for key in ['status', 'source_sha256', 'elapsed_seconds', 'log']}))
if result['status'] != 'passed':
    print(logpath.read_text()[-3000:])
    raise SystemExit(1)
