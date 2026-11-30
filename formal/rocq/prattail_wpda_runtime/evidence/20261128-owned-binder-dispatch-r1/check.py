import hashlib
import json
import pathlib
import re
import subprocess
import time
from datetime import datetime, timezone

repo = pathlib.Path(__file__).resolve().parents[5]
evidence = pathlib.Path(__file__).resolve().parent
cache = pathlib.Path("/home/dylon/Workspace/f1r3fly.io/f1r3node-rust-f1r3lang/target/scratch/owned-binder-dispatch-14681")
cache.mkdir(parents=True, exist_ok=True)
names = ["BinderTraversalFrames", "TransitionBodyRelocation", "OwnedBinderDispatchConnection"]
model = "formal/rocq/prattail_wpda_runtime/theories/OwnedBinderDispatchConnection.v"
attempt = 1
while (evidence / f"attempt-{attempt}.json").exists():
    attempt += 1
log = evidence / f"attempt-{attempt}.log"
started = time.monotonic()
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
receipt = {
    "task": 14681,
    "result": "running",
    "checked_at": datetime.now(timezone.utc).isoformat(),
    "model": model,
    "source_sha256": digest(repo / model),
    "input_hashes": {},
    "memory_limit_bytes": 536870912,
    "swap_limit_bytes": 0,
    "scope": "Exact cached dispatch input, frame-specific collection slot, full authored type observation, and original scope-worker input correspondence. Existing marker and transition laws are reused. Rust and parser execution remain pending.",
    "rust_status": "not-implemented",
    "commands": [],
}
def run(command):
    receipt["commands"].append(command)
    completed = subprocess.run(command, cwd=cache, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    with log.open("a") as output:
        output.write("$ " + " ".join(command) + "\n")
        output.write(completed.stdout)
        output.write(f"exit_code={completed.returncode}\n")
    if completed.returncode:
        raise RuntimeError(f"command exited {completed.returncode}: {command[0]}")
    return completed.stdout
try:
    flags = ["-Q", str(cache), "OwnedBinderDispatch"]
    for name in names:
        original = repo / "formal/rocq/prattail_wpda_runtime/theories" / f"{name}.v"
        receipt["input_hashes"][str(original.relative_to(repo))] = digest(original)
        source = cache / f"{name}.v"
        source.write_bytes(original.read_bytes())
        run(["coqc", *flags, str(source)])
    source = cache / "OwnedBinderDispatchConnection.v"
    laws = re.findall(r"^Theorem ([a-zA-Z0-9_]+)", source.read_text(), re.MULTILINE)
    assert len(laws) == 13, laws
    assumptions = cache / "Assumptions.v"
    assumptions.write_text(
        "From OwnedBinderDispatch Require Import OwnedBinderDispatchConnection.\n"
        + "".join(f"Print Assumptions OwnedBinderDispatchConnection.OwnedBinderDispatchConnection.{law}.\n" for law in laws)
    )
    output = run(["coqc", *flags, str(assumptions)])
    closed = output.count("Closed under the global context")
    assert closed == len(laws), (closed, len(laws))
    run(["coqchk", "-silent", *flags, "OwnedBinderDispatch.OwnedBinderDispatchConnection"])
    for relative, expected in receipt["input_hashes"].items():
        assert digest(repo / relative) == expected, relative
    receipt.update(
        result="pass", declarations=laws, closed_assumption_count=closed,
        object_sha256=digest(cache / "OwnedBinderDispatchConnection.vo"),
        checker_sha256=digest(pathlib.Path(__file__)),
    )
except Exception as error:
    receipt.update(result="fail", error=str(error))
finally:
    receipt["elapsed_seconds"] = round(time.monotonic() - started, 3)
    receipt["log"] = str(log.relative_to(repo))
    receipt["log_sha256"] = digest(log)
    (evidence / f"attempt-{attempt}.json").write_text(json.dumps(receipt, indent=2) + "\n")
if receipt["result"] != "pass":
    print(log.read_text()[-5000:])
    raise SystemExit(1)
(evidence / "proof-before-rust.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps({"result": receipt["result"], "closed_assumptions": closed, "elapsed_seconds": receipt["elapsed_seconds"]}))
