import hashlib
import json
import pathlib
import re
import subprocess
import time
from datetime import datetime, timezone

repo = pathlib.Path(__file__).resolve().parents[5]
evidence = pathlib.Path(__file__).resolve().parent
cache = pathlib.Path("/home/dylon/Workspace/f1r3fly.io/f1r3node-rust-f1r3lang/target/scratch/owned-action-retention-14584/identifier-repeat")
cache.mkdir(parents=True, exist_ok=True)
name = "OwnedIdentifierRepeatConnection"
models = ["OwnedBinderPatternErasure", name]
attempt = 1
while (evidence / f"identifier-repeat-attempt-{attempt}.json").exists():
    attempt += 1
log = evidence / f"identifier-repeat-attempt-{attempt}.log"
started = time.monotonic()
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
receipt = {
    "task": 14584,
    "result": "running",
    "checked_at": datetime.now(timezone.utc).isoformat(),
    "memory_limit_bytes": 536870912,
    "swap_limit_bytes": 0,
    "scope": "Existing built-in selection plus exact retained identifier rows. The original Repeat text-list raw value remains separate from ordered generated binder identities. No lexer, parser, source-selector, scope-closing, or category-inference proof.",
    "rust_status": "pending",
    "models": [],
    "commands": [],
}
def run(command):
    receipt["commands"].append(command)
    with log.open("a") as output:
        output.write("$ " + " ".join(command) + "\n")
        output.flush()
        completed = subprocess.run(command, cwd=cache, stdout=output, stderr=subprocess.STDOUT)
    if completed.returncode:
        raise RuntimeError(f"command exited {completed.returncode}: {command[0]}")
try:
    flags = ["-Q", str(cache), "PrattailWpdaRuntime"]
    for model in models:
        original = repo / "formal/rocq/prattail_wpda_runtime/theories" / f"{model}.v"
        source = cache / f"{model}.v"
        source.write_bytes(original.read_bytes())
        receipt["models"].append({"path": str(original.relative_to(repo)), "sha256": digest(original)})
        run(["coqc", *flags, str(source)])
    laws = re.findall(r"^Theorem ([a-zA-Z0-9_]+)", source.read_text(), re.MULTILINE)
    assert len(laws) == 14
    assumptions = cache / "Assumptions.v"
    assumptions.write_text(f"From PrattailWpdaRuntime Require Import {name}.\n" + "".join(f"Print Assumptions {name}.{name}.{law}.\n" for law in laws))
    run(["coqc", *flags, str(assumptions)])
    closed = log.read_text().count("Closed under the global context")
    assert closed == len(laws), (closed, len(laws))
    run(["coqchk", "-silent", *flags, f"PrattailWpdaRuntime.{name}"])
    receipt.update(result="pass", declarations=laws, closed_assumption_count=closed, object_sha256=digest(cache / f"{name}.vo"))
except Exception as error:
    receipt.update(result="fail", error=str(error))
finally:
    receipt["elapsed_seconds"] = round(time.monotonic() - started, 3)
    receipt["log"] = str(log.relative_to(repo))
    receipt["log_sha256"] = digest(log)
    (evidence / f"identifier-repeat-attempt-{attempt}.json").write_text(json.dumps(receipt, indent=2) + "\n")
if receipt["result"] != "pass":
    print(log.read_text()[-5000:])
    raise SystemExit(1)
(evidence / "identifier-repeat-before-rust.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps({"result": receipt["result"], "closed_assumptions": closed, "elapsed_seconds": receipt["elapsed_seconds"]}))

