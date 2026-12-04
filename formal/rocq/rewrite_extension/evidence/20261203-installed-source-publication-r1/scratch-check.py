import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import time

base = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("gate_runner", base.parent / "check.py")
runner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runner)
environment = runner.checked_environment(base)
attempt = 1
while (base / f"local-attempt-{attempt}.json").exists():
    attempt += 1
source = base / "proof-work/IntegratedRewrite/InstalledSourcePublication.v"
command = ["coqc", "-Q", str(source.parent), "IntegratedRewrite", str(source)]
log = base / f"local-attempt-{attempt}.log"
started = time.monotonic()
with log.open("x") as output:
    result = subprocess.run(command, cwd=source.parent.parent, stdout=output,
                            stderr=subprocess.STDOUT, timeout=180)
receipt = {
    "role": "scratch-model-compile-only",
    "command": command,
    "verified_environment": environment,
    "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
    "command_exit_code": result.returncode,
    "seconds": round(time.monotonic() - started, 3),
    "log": log.name,
    "log_sha256": hashlib.sha256(log.read_bytes()).hexdigest(),
    "independent_kernel_check": "root-pending",
}
with (base / f"local-attempt-{attempt}.json").open("x") as output:
    json.dump(receipt, output, indent=2)
    output.write("\n")
print(json.dumps(receipt))
raise SystemExit(result.returncode)
