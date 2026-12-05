import datetime
import hashlib
import json
import pathlib
import shutil
import subprocess
import time

root = pathlib.Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
here = pathlib.Path(__file__).resolve().parent
source = here / 'formal/DdlTerminalObservation.v'
evidence = here / 'check-output'
evidence.mkdir(exist_ok=True)
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
cgroup = pathlib.Path('/sys/fs/cgroup') / pathlib.Path(pathlib.Path('/proc/self/cgroup').read_text().split('::', 1)[1].strip()).relative_to('/')
limits = {name: (cgroup / name).read_text().strip() for name in ['memory.max', 'memory.swap.max']}
assert limits == {'memory.max': '536870912', 'memory.swap.max': '0'}, limits
filesystem = subprocess.check_output(['stat', '-f', '-c', '%T', str(here)], text=True).strip()
assert filesystem not in ['tmpfs', 'ramfs'], filesystem
number = 1
while (evidence / ('attempt-' + str(number) + '.json')).exists():
    number += 1
stem = 'attempt-' + str(number)
work = evidence / stem / 'PrattailWpdaRuntime'
work.mkdir(parents=True)
snapshot = work / source.name
shutil.copyfile(source, snapshot)
dependencies = []
for suffix, expected in [('.v', '2c18343f4711eca4c9804ab9ed097aaa182075b3f05d522f253f9aa07aa11c02'),
                         ('.vo', 'eed078f5d4a71d4991239e0f1707fff667d8795cc49b976b924135fb9fc20ed4')]:
    path = root / ('formal/rocq/prattail_wpda_runtime/theories/SeparatedTerminalObservation' + suffix)
    assert sha(path) == expected, path
    shutil.copyfile(path, work / path.name)
    dependencies.append({'path': str(path), 'sha256': expected})
command = ['coqc', '-Q', str(work), 'PrattailWpdaRuntime', str(snapshot)]
start = time.monotonic()
result = subprocess.run(command, capture_output=True, text=True, timeout=60)
log = evidence / (stem + '.log')
log.write_text(result.stdout + result.stderr)
receipt = {'task': 14799, 'kind': 'local-elaboration-only', 'checked_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
           'source': str(source), 'snapshot': str(snapshot), 'source_sha256': sha(snapshot), 'runner_sha256': sha(pathlib.Path(__file__)),
           'command': command, 'exit_code': result.returncode, 'seconds': round(time.monotonic() - start, 3),
           'limits': limits, 'filesystem': filesystem, 'dependencies': dependencies,
           'log': str(log), 'log_sha256': sha(log)}
(evidence / (stem + '.json')).write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt, indent=2))
print(result.stdout + result.stderr)
raise SystemExit(result.returncode)
