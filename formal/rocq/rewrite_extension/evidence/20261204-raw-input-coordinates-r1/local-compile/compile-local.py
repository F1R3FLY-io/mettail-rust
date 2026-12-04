import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import time


root = Path(__file__).resolve().parent
source = root / 'stable' / 'InstalledRawInputCoordinates.v'
number = 1
while (root / 'local-compile' / f'attempt-{number}').exists():
    number += 1
attempt = root / 'local-compile' / f'attempt-{number}'
attempt.mkdir(parents=True)
target = attempt / source.name
shutil.copyfile(source, target)
command = ['coqc', '-Q', str(attempt), 'IntegratedRewrite', str(target)]
started = time.monotonic()
with (attempt / 'compile.log').open('x') as output:
    result = subprocess.run(command, stdout=output, stderr=subprocess.STDOUT, timeout=180)
receipt = {
    'status': 'passed' if result.returncode == 0 else 'failed',
    'scope': 'local-model-compilation-only',
    'source_sha256': hashlib.sha256(target.read_bytes()).hexdigest(),
    'command': command,
    'exit_code': result.returncode,
    'seconds': round(time.monotonic() - started, 3),
    'memory_cap_bytes': 536870912,
    'swap_cap_bytes': 0,
    'log_sha256': hashlib.sha256((attempt / 'compile.log').read_bytes()).hexdigest(),
    'assumptions_checked': False,
    'kernel_gate_run': False,
}
(attempt / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps({'attempt': str(attempt), **receipt}))
print((attempt / 'compile.log').read_text())
raise SystemExit(result.returncode)
