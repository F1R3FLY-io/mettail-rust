import argparse
import datetime
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import time


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--restore-missing-dependency-object", action="store_true")
    options = parser.parse_args()
    root = Path(__file__).resolve().parent
    manifest = json.loads((root / "dependency-manifest.json").read_text())
    for entry in manifest["files"]:
        path = Path(entry["path"])
        if digest(path) != entry["sha256"]:
            raise RuntimeError(f"Frozen source or dependency changed: {path}")
    for entry in manifest["drafts"]:
        path = root / entry["path"]
        if digest(path) != entry["sha256"]:
            raise RuntimeError(f"Reviewed draft changed: {path}")
    if (root / "proof-before-rust.json").exists():
        raise RuntimeError("A passing receipt already exists. Keep it immutable.")
    work = root / "work"
    integrated = work / "IntegratedRewrite"
    prattail = work / "PrattailWpdaRuntime"
    integrated.mkdir(parents=True, exist_ok=True)
    prattail.mkdir(parents=True, exist_ok=True)
    for entry in manifest["files"]:
        target = entry.get("target")
        if target:
            shutil.copyfile(entry["path"], work / target)
    for name in ["AccountedRuntimeSourceView.v", "AccountedRuntimeSourceViewAssumptions.v"]:
        shutil.copyfile(root / name, prattail / name)
    attempt = 1
    while (root / f"attempt-{attempt}.log").exists() or (root / f"attempt-{attempt}.json").exists():
        attempt += 1
    log_path = root / f"attempt-{attempt}.log"
    receipt_path = root / f"attempt-{attempt}.json"
    flags = ["-Q", str(integrated), "IntegratedRewrite", "-Q", str(prattail), "PrattailWpdaRuntime"]
    commands = []
    moniker_object = integrated / "MonikerLeafOperations.vo"
    if not moniker_object.exists():
        if not options.restore_missing_dependency_object:
            raise RuntimeError("The checked Moniker dependency object is absent. Review the explicit restoration flag.")
        commands.append(["coqc", *flags, str(integrated / "MonikerLeafOperations.v")])
    commands.extend([
        ["coqc", *flags, str(prattail / "AccountedRuntimeSourceView.v")],
        ["coqc", *flags, str(prattail / "AccountedRuntimeSourceViewAssumptions.v")],
        ["coqchk", "-silent", *flags, "PrattailWpdaRuntime.AccountedRuntimeSourceView"],
    ])
    receipt = {
        "task_id": 14784,
        "status": "running",
        "checked_before_rust": True,
        "checked_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "source": "formal/rocq/prattail_wpda_runtime/theories/AccountedRuntimeSourceView.v",
        "source_sha256": digest(root / "AccountedRuntimeSourceView.v"),
        "assumptions_sha256": digest(root / "AccountedRuntimeSourceViewAssumptions.v"),
        "dependency_manifest_sha256": digest(root / "dependency-manifest.json"),
        "memory_cap_bytes": 536870912,
        "swap_cap_bytes": 0,
        "required_outer_command": "systemd-run --user --scope -p MemoryMax=536870912 -p MemorySwapMax=0 -p TasksMax=32",
        "restored_unchanged_dependency": not moniker_object.exists(),
        "declarations": manifest["declarations"],
        "commands": [],
        "log": log_path.name,
    }
    started = time.monotonic()
    failure = None
    with log_path.open("x") as log:
        for command in commands:
            print(json.dumps({"command": command}), file=log, flush=True)
            command_started = time.monotonic()
            try:
                result = subprocess.run(command, cwd=work, stdout=log, stderr=subprocess.STDOUT, timeout=180)
                exit_code = result.returncode
            except subprocess.TimeoutExpired:
                exit_code = 124
            receipt["commands"].append({
                "command": command,
                "exit_code": exit_code,
                "seconds": round(time.monotonic() - command_started, 3),
            })
            print(json.dumps(receipt["commands"][-1]), file=log, flush=True)
            if exit_code != 0:
                failure = f"Command refused with exit code {exit_code}"
                break
    log_text = log_path.read_text()
    receipt["closed_assumptions"] = log_text.count("Closed under the global context")
    if failure is None and receipt["closed_assumptions"] != len(manifest["declarations"]):
        failure = "The assumptions report does not contain exactly the declared closed claims."
    receipt["status"] = "failed" if failure else "passed"
    receipt["error"] = failure
    receipt["elapsed_seconds"] = round(time.monotonic() - started, 3)
    receipt["log_sha256"] = digest(log_path)
    receipt["dependency_objects"] = [
        {"module": module, "sha256": digest(path)}
        for module, path in [
            ("IntegratedRewrite.MonikerLeafOperations", moniker_object),
            ("PrattailWpdaRuntime.OwnedSynthesizedActions", prattail / "OwnedSynthesizedActions.vo"),
            ("PrattailWpdaRuntime.OwnedReductionSourceProjection", prattail / "OwnedReductionSourceProjection.vo"),
        ] if path.exists()
    ]
    local_object = prattail / "AccountedRuntimeSourceView.vo"
    if local_object.exists():
        receipt["object_sha256"] = digest(local_object)
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n")
    if not failure:
        with (root / "proof-before-rust.json").open("x") as output:
            json.dump(receipt, output, indent=2)
            output.write("\n")
    print(json.dumps({"status": receipt["status"], "receipt": str(receipt_path), "error": failure}))
    return 1 if failure else 0


if __name__ == "__main__":
    raise SystemExit(main())
