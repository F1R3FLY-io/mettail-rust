import argparse
import hashlib
import json
import pathlib
import re
import shutil
import subprocess
import time
from datetime import datetime, timezone

parser = argparse.ArgumentParser()
parser.add_argument("--output", required=True, type=pathlib.Path)
args = parser.parse_args()
evidence = pathlib.Path(__file__).resolve().parent
repo = evidence.parents[4]
output = args.output.resolve()
output.mkdir(parents=True, exist_ok=True)
package = repo / "formal/rocq/rewrite_extension"
receipt = package / "evidence/20261104-g01-r1/checked-sources.json"
source = package / "theories/RewriteFieldLayoutSyntax.v"
rows = json.loads(receipt.read_text())
by_module = {row["module"]: row for row in rows}
manifest = package / "sources.json"
for row in json.loads(manifest.read_text()):
    if row["module"] not in by_module:
        root = repo if row["storage"] == "repository" else package
        by_module[row["module"]] = {**row, "source": str(root / row["path"])}

for module, directory in [
    ("RewriteOwnedFieldLayout", "20261118-owned-field-layout-r1"),
    ("RewriteFieldLayoutCompletion", "20261120-field-layout-completion-r1"),
]:
    checked = json.loads((package / "evidence" / directory / "proof-result.json").read_text())
    by_module["IntegratedRewrite." + module] = {
        "module": "IntegratedRewrite." + module,
        "source": str(repo / checked["source"]),
        "sha256": checked["source_sha256"],
    }
binder_receipt = repo / "formal/rocq/prattail_wpda_runtime/evidence/20261105-inline-capture-r1/input-hashes.json"
binder_rows = {row["path"]: row for row in json.loads(binder_receipt.read_text())}
for module in ["BinderOptionalProjection", "BinderRuleProjection"]:
    path = "formal/rocq/prattail_wpda_runtime/theories/" + module + ".v"
    by_module["PrattailWpdaRuntime." + module] = {
        "module": "PrattailWpdaRuntime." + module,
        "source": str(repo / path),
        "sha256": binder_rows[path]["sha256"],
    }
fold_receipt = package / "evidence/20261118-field-layout-fold-r1/proof-result.json"
fold = json.loads(fold_receipt.read_text())
by_module["IntegratedRewrite.RewriteFieldLayoutFold"] = {
    "module": "IntegratedRewrite.RewriteFieldLayoutFold",
    "source": str(repo / fold["source"]),
    "sha256": fold["source_sha256"],
}
callbacks = package / "theories/RewriteFieldLayoutCallbacks.v"
by_module["IntegratedRewrite.RewriteFieldLayoutCallbacks"] = {
    "module": "IntegratedRewrite.RewriteFieldLayoutCallbacks",
    "source": str(callbacks),
    "sha256": hashlib.sha256(callbacks.read_bytes()).hexdigest(),
}
ordered = []
seen = set()

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def visit(module):
    if module in seen:
        return
    seen.add(module)
    row = by_module[module]
    path = pathlib.Path(row["source"])
    assert digest(path) == row["sha256"], path
    text = path.read_text()
    for namespace, modules in re.findall(r"From\s+([\w.]+)\s+Require\s+(?:Import|Export)\s+([^.]*)\.", text):
        if namespace in ("Stdlib", "Coq"):
            continue
        for name in modules.split():
            visit(namespace + "." + name)
    namespace = module.rsplit(".", 1)[0]
    for modules in re.findall(r"(?m)^\s*Require\s+(?:Import|Export)\s+([\w.\s]+?)\.(?=\s|$)", text):
        for name in modules.split():
            qualified = name if name in by_module else namespace + "." + name
            assert qualified in by_module, (module, qualified)
            visit(qualified)
    ordered.append(row)

visit("IntegratedRewrite.RewriteVariantFieldLayout")
visit("IntegratedRewrite.RewriteOwnedFieldLayout")
visit("IntegratedRewrite.RewriteFieldLayoutCompletion")
visit("PrattailWpdaRuntime.BinderRuleProjection")
visit("IntegratedRewrite.RewriteFieldLayoutCallbacks")

namespaces = sorted({row["module"].rsplit(".", 1)[0] for row in ordered})
flags = []
for namespace in namespaces:
    directory = output / namespace
    directory.mkdir(exist_ok=True)
    flags += ["-R" if namespace == "IntegratedRewrite" else "-Q", str(directory), namespace]
proof_target = output / "IntegratedRewrite" / source.name
compiled_file = output / "compiled.json"
compiled = json.loads(compiled_file.read_text()) if compiled_file.exists() else {}
log_path = evidence / ("proof-" + datetime.now(timezone.utc).strftime("%Y%m%d-%H%M%S") + ".log")
operations = []
started = time.monotonic()

with log_path.open("x") as log:
    def run(command):
        log.write("\n" + " ".join(command) + "\n")
        log.flush()
        completed = subprocess.run(command, stdout=log, stderr=subprocess.STDOUT)
        operations.append({"command": command, "exit_code": completed.returncode})
        if completed.returncode:
            print(log_path.read_text()[-5000:], flush=True)
            raise SystemExit(completed.returncode)
    for row in ordered:
        original = pathlib.Path(row["source"])
        namespace, name = row["module"].rsplit(".", 1)
        destination = output / namespace / (name + ".v")
        cached = compiled.get(row["module"]) == row["sha256"] and destination.with_suffix(".vo").exists()
        if not cached:
            shutil.copyfile(original, destination)
            run(["coqc", *flags, str(destination)])
            compiled[row["module"]] = row["sha256"]
            compiled_file.write_text(json.dumps(compiled, indent=2) + "\n")
    shutil.copyfile(source, proof_target)
    run(["coqc", *flags, str(proof_target)])
    declarations = re.findall(r"^(?:Lemma|Theorem|Example)\s+(\w+)\s*:", source.read_text(), re.M)
    assert declarations
    assumptions = output / "IntegratedRewrite" / "FieldLayoutSyntaxAssumptions.v"
    assumptions.write_text("From IntegratedRewrite Require Import RewriteFieldLayoutSyntax.\n" +
        "".join("Print Assumptions RewriteFieldLayoutSyntax.RewriteFieldLayoutSyntax." + name + ".\n"
            for name in declarations))
    callback_declarations = re.findall(r"^(?:Lemma|Theorem|Example)\s+(\w+)\s*:", callbacks.read_text(), re.M)
    with assumptions.open("a") as out:
        out.write("".join("Print Assumptions RewriteFieldLayoutCallbacks.RewriteFieldLayoutCallbacks." + name + ".\n"
            for name in callback_declarations))
    assumption_start = log.tell()
    run(["coqc", *flags, str(assumptions)])
    log.flush()
    with log_path.open("rb") as assumption_log:
        assumption_log.seek(assumption_start)
        assumption_text = assumption_log.read().decode()
    assert assumption_text.splitlines().count("Closed under the global context") == len(declarations) + len(callback_declarations)
    run(["coqchk", "-silent", *flags, "IntegratedRewrite.RewriteFieldLayoutSyntax"])
result = {
    "task_id": 14523,
    "status": "passed",
    "checked_before_rust": True,
    "checked_at": datetime.now(timezone.utc).isoformat(),
    "source": str(source.relative_to(repo)),
    "source_sha256": digest(source),
    "object_sha256": digest(proof_target.with_suffix(".vo")),
    "declarations": declarations,
    "reused_callback_declarations": callback_declarations,
    "callback_source_sha256": digest(callbacks),
    "unchanged_dependency_count": len(ordered),
    "dependency_receipt": str(receipt.relative_to(repo)),
    "dependency_receipt_sha256": digest(receipt),
    "dependency_manifest": str(manifest.relative_to(repo)),
    "dependency_manifest_sha256": digest(manifest),
    "dependency_sources": [{"module": row["module"], "sha256": row["sha256"]} for row in ordered],
    "elapsed_seconds": round(time.monotonic() - started, 3),
    "log": log_path.name,
    "commands": operations,
}
(evidence / "proof-result.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps({key: result[key] for key in ["status", "source_sha256", "declarations", "elapsed_seconds", "log"]}), flush=True)
