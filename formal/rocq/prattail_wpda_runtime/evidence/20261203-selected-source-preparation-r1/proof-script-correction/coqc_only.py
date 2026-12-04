import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
MODEL = ROOT / 'formal/rocq/prattail_wpda_runtime/theories/AccountedSelectedComparison.v'
spec = importlib.util.spec_from_file_location('reviewed_checker', ROOT / 'check.py')
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)
mounts = checker.mount_entries()
limits = checker.memory_limits(mounts)
filesystem = checker.scratch_filesystem(HERE, mounts)
attempt = 1
while (HERE / f'local-{attempt}').exists():
    attempt += 1
work = HERE / f'local-{attempt}'
work.mkdir()
source = work / MODEL.name
shutil.copyfile(MODEL, source)
tool = Path('/home/dylon/.opam/default/bin/coqc')
command = [str(tool), '-Q', str(work), 'PrattailWpdaRuntime', str(source)]
manifest = {'source': source.name, 'sha256': checker.digest(source), 'tool': str(tool), 'tool_sha256': checker.digest(tool), 'runner_sha256': checker.digest(Path(__file__)), 'cgroup': limits, 'filesystem': filesystem, 'command': command, 'kind': 'coqc-only-diagnostic'}
(work / 'inputs.json').write_text(json.dumps(manifest, indent=2) + '\n')
start = time.monotonic()
with (work / 'coqc.log').open('x') as log:
    try:
        result = subprocess.run(command, cwd=work, stdout=log, stderr=subprocess.STDOUT, timeout=180)
        code = result.returncode
    except subprocess.TimeoutExpired:
        code = 124
receipt = {'exit_code': code, 'seconds': round(time.monotonic()-start, 3), 'inputs_sha256': checker.digest(work/'inputs.json'), 'log_sha256': checker.digest(work/'coqc.log'), 'source_sha256': checker.digest(source)}
(work / 'result.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps({'directory': str(work), **receipt}))
if code:
    print((work/'coqc.log').read_text())
raise SystemExit(code)
