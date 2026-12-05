import datetime
import hashlib
import json
import pathlib
import shutil
import subprocess
import sys
import time

here = pathlib.Path(__file__).resolve().parent
root = here.parents[4]
scratch = pathlib.Path(sys.argv[1]).resolve()
scratch.mkdir(parents=True, exist_ok=True)
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
manifest = json.loads((here / 'input-manifest.json').read_text())
cgroup = pathlib.Path('/sys/fs/cgroup') / pathlib.Path(pathlib.Path('/proc/self/cgroup').read_text().split('::', 1)[1].strip()).relative_to('/')
limits = {name: (cgroup / name).read_text().strip() for name in ['memory.max', 'memory.swap.max']}
assert limits == {'memory.max': '536870912', 'memory.swap.max': '0'}, limits
filesystem = subprocess.check_output(['stat', '-f', '-c', '%T', str(scratch)], text=True).strip()
assert filesystem not in ['tmpfs', 'ramfs'], filesystem
for row in manifest['files']:
    assert sha(root / row['path']) == row['sha256'], row['path']
for row in manifest['toolchain']:
    assert sha(pathlib.Path(row['path'])) == row['sha256'], row['path']
number = 1
while (here / ('attempt-' + str(number) + '.json')).exists():
    number += 1
stem = 'attempt-' + str(number)
work = scratch / stem / 'PrattailWpdaRuntime'
work.mkdir(parents=True)
source = root / manifest['source']
shutil.copyfile(source, work / source.name)
for row in manifest['dependencies']:
    path = root / row['path']
    assert sha(path) == row['sha256'], row['path']
    shutil.copyfile(path, work / path.name)
assumptions = work / 'DdlTerminalObservationAssumptions.v'
assumptions.write_text('From PrattailWpdaRuntime Require Import DdlTerminalObservation.\nPrint Assumptions PrattailWpdaRuntime.DdlTerminalObservation.DdlTerminalObservation.admitted_worklist_preserves_original_terminal_erasure.\n')
commands = [
    ('local-model', ['coqc', '-Q', str(work), 'PrattailWpdaRuntime', str(work / source.name)]),
    ('local-assumptions', ['coqc', '-Q', str(work), 'PrattailWpdaRuntime', str(assumptions)]),
    ('kernel-local', ['coqchk', '-silent', '-Q', str(work), 'PrattailWpdaRuntime', '-norec', 'PrattailWpdaRuntime.DdlTerminalObservation']),
]
started = time.monotonic()
results = []
failed = None
for index, (role, command) in enumerate(commands, 1):
    start = time.monotonic()
    result = subprocess.run(command, capture_output=True, text=True, timeout=120)
    log = here / (stem + '-command-' + str(index) + '.log')
    log.write_text(result.stdout + result.stderr)
    results.append({'role': role, 'command': command, 'exit_code': result.returncode,
                    'seconds': round(time.monotonic() - start, 3), 'log': log.name, 'log_sha256': sha(log)})
    if result.returncode:
        failed = role
        break
    if role == 'local-assumptions':
        assert result.stdout.count('Closed under the global context') == 1, result.stdout
for row in manifest['files']:
    assert sha(root / row['path']) == row['sha256'], row['path']
receipt = {
    'task_id': 14799, 'public_id': 'mettail-m1-ddl-terminal-observations',
    'status': 'passed' if failed is None else 'failed',
    'checked_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'checked_before_rust': True, 'source': manifest['source'], 'source_sha256': sha(source),
    'input_manifest_sha256': sha(here / 'input-manifest.json'), 'runner_sha256': sha(pathlib.Path(__file__)),
    'memory_cap_bytes': 536870912, 'swap_cap_bytes': 0,
    'verified_environment': {'cgroup': str(cgroup), **limits, 'scratch_filesystem': filesystem},
    'reused_dependencies': manifest['dependencies'],
    'kernel_scope': 'Local module only. The imported module uses its exact previously checked source/object pins.',
    'declarations': ['DdlTerminalObservation.admitted_worklist_preserves_original_terminal_erasure'],
    'closed_assumptions': 1 if failed is None else None,
    'commands': results, 'error': failed, 'elapsed_seconds': round(time.monotonic() - started, 3),
}
(here / (stem + '.json')).write_text(json.dumps(receipt, indent=2) + '\n')
if failed is None:
    receipt['object_sha256'] = sha(work / 'DdlTerminalObservation.vo')
    (here / 'proof-before-rust.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt, indent=2))
raise SystemExit(0 if failed is None else 1)
