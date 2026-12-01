import hashlib
import json
import pathlib
import re
import shutil
import subprocess
import time
from datetime import datetime, timezone

repo = pathlib.Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
node = pathlib.Path('/home/dylon/Workspace/f1r3fly.io/f1r3node-rust-f1r3lang')
build = node / 'target/scratch/campaign-253006b4/independent-grammar-publication-proof'
evidence = pathlib.Path(__file__).parent
source = repo / 'formal/rocq/prattail_wpda_runtime/theories/IndependentGrammarPublication.v'
transport = repo / 'formal/rocq/prattail_wpda_runtime/theories/AuthoredRuleTransportProjection.v'
manifest = repo / 'formal/rocq/prattail_wpda_runtime/evidence/20261105-inline-capture-r1/input-hashes.json'

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

assert digest(transport) == '5f5e82df16ac711049dd6ca287a852c2120fc8e2080dd4eea02e5c53d936a6b8'
assert digest(transport.with_suffix('.vo')) == 'da7eaef7699896d41dcc88aaf192d9950f9ffc76e7567a51251eb723856e99d5'
assert digest(manifest) == '68b5be3f48251e9ef0a8dcbb62cc16afa56a8068da5a1ec29875f6a65b0ad5f3'
build.mkdir(parents=True, exist_ok=True)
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
result = {
    'task_id': 14701, 'status': 'running', 'checked_before_rust': True,
    'source': str(source.relative_to(repo)), 'source_sha256': digest(source),
    'checked_at': datetime.now(timezone.utc).isoformat(),
    'memory_cap_bytes': 512 * 1024**2, 'swap_cap_bytes': 0,
    'reuse': {
        'model': str(transport.relative_to(repo)), 'source_sha256': digest(transport),
        'object_sha256': digest(transport.with_suffix('.vo')),
        'verification_record_commit': '69e1c20107b0ac83df6e62696f8ff457c3afae51',
        'dependency_manifest': str(manifest.relative_to(repo)),
        'dependency_manifest_sha256': digest(manifest),
        'scope': 'Unchanged authored transport. This run checks only the independent result projection.',
    },
    'commands': commands, 'log': logpath.name, 'declarations': declarations,
}
flags = ['-Q', str(build), 'PrattailWpdaRuntime']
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
        target = build / source.name
        shutil.copyfile(source, target)
        run(['coqc', *flags, str(target)])
        assumptions = build / 'IndependentGrammarPublicationAssumptions.v'
        assumptions.write_text(
            'From PrattailWpdaRuntime Require Import IndependentGrammarPublication.\n' +
            ''.join(f'Print Assumptions IndependentGrammarPublication.IndependentGrammarPublication.{name}.\n'
                    for name in declarations))
        offset = log.tell()
        run(['coqc', *flags, str(assumptions)])
        log.flush()
        with logpath.open('rb') as captured:
            captured.seek(offset)
            assumptions_text = captured.read().decode()
        assert assumptions_text.splitlines().count('Closed under the global context') == len(declarations)
        run(['coqchk', '-silent', *flags, 'PrattailWpdaRuntime.IndependentGrammarPublication'])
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
