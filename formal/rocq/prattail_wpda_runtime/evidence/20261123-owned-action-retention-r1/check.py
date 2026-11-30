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
cache = pathlib.Path("/home/dylon/Workspace/f1r3fly.io/f1r3node-rust-f1r3lang/target/scratch/owned-action-retention-14584")
model = "formal/rocq/prattail_wpda_runtime/theories/OwnedActionSourceRetention.v"
scope = "formal/rocq/rewrite_extension/theories/RewriteScopeActionAssociation.v"
adapter = "formal/rocq/prattail_wpda_runtime/theories/OwnedActionAdapter.v"
scope_receipt = "formal/rocq/rewrite_extension/evidence/20261111-scope-action-association-r1/proof-before-rust.json"
adapter_manifest = "formal/rocq/prattail_wpda_runtime/evidence/20261105-inline-capture-r1/input-hashes.json"
attempt = 1
while (evidence / f"attempt-{attempt}.json").exists():
    attempt += 1
log_path = evidence / f"attempt-{attempt}.log"
receipt_path = evidence / f"attempt-{attempt}.json"
started = time.monotonic()
receipt = {
    "task": 14584,
    "result": "running",
    "checked_at": datetime.now(timezone.utc).isoformat(),
    "model": model,
    "memory_limit_bytes": 536870912,
    "swap_limit_bytes": 0,
    "scope": "Exact selected payload retention and original constructor result, ordered complete assembly, and atomic source transport. Scope closing, canonical export, runtime lifecycle, and budget bounds remain outside this model.",
    "rust_status": "pending",
    "commands": [],
}
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def save():
    receipt["elapsed_seconds"] = round(time.monotonic() - started, 3)
    receipt["log_sha256"] = digest(log_path) if log_path.exists() else None
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n")
def run(command):
    receipt["commands"].append(command)
    save()
    with log_path.open("a") as output:
        output.write("$ " + " ".join(command) + "\n")
        output.flush()
        result = subprocess.run(command, cwd=cache, stdout=output, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(f"command exited {result.returncode}: {command[0]}")
try:
    for namespace in ["IndexedScope", "PrattailWpdaRuntime"]:
        (cache / namespace).mkdir(parents=True, exist_ok=True)
    flags = ["-Q", str(cache / "IndexedScope"), "IndexedScope", "-Q", str(cache / "PrattailWpdaRuntime"), "PrattailWpdaRuntime"]
    receipt["source_sha256"] = digest(repo / model)
    prior_scope = json.loads((repo / scope_receipt).read_text())
    assert prior_scope["result"] == "pass"
    assert prior_scope["source_sha256"] == digest(repo / scope)
    manifest = {row["path"]: row["sha256"] for row in json.loads((repo / adapter_manifest).read_text())}
    for path in [adapter, adapter[:-1] + "vo"]:
        assert manifest[path] == digest(repo / path), path
        shutil.copy2(repo / path, cache / "PrattailWpdaRuntime" / pathlib.Path(path).name)
    receipt["reused"] = [
        {"source": scope, "source_sha256": digest(repo / scope), "receipt": scope_receipt, "receipt_sha256": digest(repo / scope_receipt), "mode": "unchanged source import"},
        {"source": adapter, "source_sha256": digest(repo / adapter), "object_sha256": digest(repo / (adapter[:-1] + "vo")), "manifest": adapter_manifest, "manifest_sha256": digest(repo / adapter_manifest), "mode": "checked source/object pair"},
    ]
    shutil.copy2(repo / scope, cache / "IndexedScope" / pathlib.Path(scope).name)
    run(["coqc", *flags, str(cache / "IndexedScope" / pathlib.Path(scope).name)])
    shutil.copy2(repo / model, cache / "PrattailWpdaRuntime" / pathlib.Path(model).name)
    run(["coqc", *flags, str(cache / "PrattailWpdaRuntime" / pathlib.Path(model).name)])
    declarations = re.findall(r"^Theorem ([a-zA-Z0-9_]+)", (repo / model).read_text(), re.MULTILINE)
    assert len(declarations) == 15, declarations
    assumptions = cache / "Assumptions.v"
    assumptions.write_text("From PrattailWpdaRuntime Require Import OwnedActionSourceRetention.\n" + "".join(f"Print Assumptions OwnedActionSourceRetention.OwnedActionSourceRetention.{name}.\n" for name in declarations))
    run(["coqc", *flags, str(assumptions)])
    closed = log_path.read_text().count("Closed under the global context")
    assert closed == len(declarations), (closed, len(declarations))
    run(["coqchk", "-silent", *flags, "PrattailWpdaRuntime.OwnedActionSourceRetention"])
    receipt.update(result="pass", declarations=declarations, closed_assumption_count=closed, object_sha256=digest(cache / "PrattailWpdaRuntime" / "OwnedActionSourceRetention.vo"))
    save()
    (evidence / "proof-before-rust.json").write_text(json.dumps(receipt, indent=2) + "\n")
except Exception as error:
    receipt.update(result="fail", error=str(error))
    save()
    print(log_path.read_text()[-5000:] if log_path.exists() else "")
    print(json.dumps(receipt, indent=2))
    raise SystemExit(1)
print(json.dumps({"result": receipt["result"], "receipt": str(receipt_path), "closed_assumptions": receipt["closed_assumption_count"], "elapsed_seconds": receipt["elapsed_seconds"]}))
