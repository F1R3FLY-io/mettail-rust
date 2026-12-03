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
    parser.add_argument("--mtl", type=Path, required=True)
    parser.add_argument("--scratch", type=Path, required=True)
    args = parser.parse_args()
    evidence = args.mtl / "formal/rocq/rewrite_extension/evidence/20261203-stored-payload-records-r1"
    manifest = json.loads((evidence / "input-manifest.json").read_text())
    if (evidence / "proof-before-rust.json").exists():
        raise RuntimeError("Keep the passing receipt immutable.")
    if digest(Path(__file__)) != manifest["runner_sha256"]:
        raise RuntimeError("The reviewed proof runner changed.")
    for entry in manifest["durable_inputs"]:
        if digest(args.mtl / entry["path"]) != entry["sha256"]:
            raise RuntimeError(f"The reviewed input changed: {entry['path']}")
    work = args.scratch / "proof-work"
    runtime = work / "IntegratedRewrite"
    runtime.mkdir(parents=True, exist_ok=True)
    for entry in manifest["local_sources"]:
        shutil.copyfile(args.mtl / entry["path"], runtime / entry["filename"])
    attempt = 1
    while (evidence / f"attempt-{attempt}.json").exists() or (evidence / f"attempt-{attempt}.log").exists():
        attempt += 1
    flags = ["-Q", str(runtime), "IntegratedRewrite"]
    commands = [
        ("local-model", ["coqc", *flags, str(runtime / "CompleteStoredPayloadRecords.v")]),
        ("local-assumptions", ["coqc", *flags, str(runtime / "CompleteStoredPayloadRecordsAssumptions.v")]),
        ("kernel", ["coqchk", "-silent", *flags, "IntegratedRewrite.CompleteStoredPayloadRecords"]),
    ]
    receipt = {
        "task_id": 14783,
        "public_id": "mettail-m1-complete-stored-head-admission",
        "agent_id": "codex-m1-stored-head-plan",
        "status": "running",
        "checked_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "checked_before_rust": True,
        "source": manifest["local_sources"][0]["path"],
        "source_sha256": manifest["local_sources"][0]["sha256"],
        "input_manifest_sha256": digest(evidence / "input-manifest.json"),
        "runner_sha256": digest(Path(__file__)),
        "memory_cap_bytes": 536870912,
        "swap_cap_bytes": 0,
        "required_outer_command": "systemd-run --user --scope -p MemoryMax=536870912 -p MemorySwapMax=0 -p TasksMax=32",
        "project_dependencies": [],
        "declarations": manifest["declarations"],
        "closed_assumptions": 0,
        "closed_assumptions_scope": "local-assumptions command only",
        "commands": [],
        "log": f"attempt-{attempt}.log",
    }
    started = time.monotonic()
    failure = None
    log_path = evidence / receipt["log"]
    with log_path.open("x") as log:
        for index, (role, command) in enumerate(commands, 1):
            command_log = evidence / f"attempt-{attempt}-command-{index}.log"
            print(json.dumps({"role": role, "command": command}), file=log, flush=True)
            command_start = time.monotonic()
            with command_log.open("x") as output:
                try:
                    result = subprocess.run(command, cwd=work, stdout=output, stderr=subprocess.STDOUT, timeout=180)
                    exit_code = result.returncode
                except subprocess.TimeoutExpired:
                    exit_code = 124
            output = command_log.read_text()
            log.write(output)
            if role == "local-assumptions":
                receipt["closed_assumptions"] = output.count("Closed under the global context")
            receipt["commands"].append({
                "role": role,
                "command": command,
                "exit_code": exit_code,
                "seconds": round(time.monotonic() - command_start, 3),
                "log": command_log.name,
                "log_sha256": digest(command_log),
            })
            if exit_code != 0:
                failure = f"The {role} command failed with exit code {exit_code}."
                break
    if failure is None and receipt["closed_assumptions"] != 4:
        failure = "The local assumptions output must contain exactly four closed declarations."
    receipt["status"] = "failed" if failure else "passed"
    receipt["error"] = failure
    receipt["elapsed_seconds"] = round(time.monotonic() - started, 3)
    receipt["log_sha256"] = digest(log_path)
    local_object = runtime / "CompleteStoredPayloadRecords.vo"
    if local_object.exists():
        receipt["object_sha256"] = digest(local_object)
    with (evidence / f"attempt-{attempt}.json").open("x") as output:
        json.dump(receipt, output, indent=2)
        output.write("\n")
    if failure is None:
        with (evidence / "proof-before-rust.json").open("x") as output:
            json.dump(receipt, output, indent=2)
            output.write("\n")
    print(json.dumps({"status": receipt["status"], "receipt": str(evidence / f"attempt-{attempt}.json"), "error": failure}))
    return 1 if failure else 0


if __name__ == "__main__":
    raise SystemExit(main())
