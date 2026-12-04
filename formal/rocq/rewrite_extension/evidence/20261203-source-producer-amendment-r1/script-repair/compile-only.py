import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import time

root = Path(__file__).resolve().parent
runner = Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust/formal/rocq/rewrite_extension/evidence/20261203-source-producer-amendment-r1/check.py')
spec = importlib.util.spec_from_file_location('prior_runner', runner)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
environment = module.checked_environment(root)
work = root / 'compile'
source = work / 'IntegratedRewrite/InstalledSourceProducerAmendment.v'
command = ['coqc', '-Q', str(work / 'IntegratedRewrite'), 'IntegratedRewrite', str(source)]
log = root / 'compile-only.log'
receipt = root / 'compile-only.json'
if receipt.exists() or log.exists():
    raise RuntimeError('Preserve the existing compile result.')
started = time.monotonic()
with log.open('x') as output:
    result = subprocess.run(command, cwd=work, stdout=output, stderr=subprocess.STDOUT, timeout=180)
data = {
    'scope': 'Proof-script repair compilation only. No assumptions check or coqchk.',
    'command': command,
    'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
    'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    'environment': environment,
    'exit_code': result.returncode,
    'seconds': round(time.monotonic() - started, 3),
    'log_sha256': hashlib.sha256(log.read_bytes()).hexdigest(),
}
with receipt.open('x') as output:
    json.dump(data, output, indent=2)
    output.write('\n')
print(json.dumps(data), flush=True)
raise SystemExit(result.returncode)
