import difflib
import hashlib
import json
import pathlib
import re

HERE = pathlib.Path(__file__).resolve().parent
CONFIG = json.loads((HERE / "preparation.json").read_text())
ROOT = pathlib.Path(CONFIG["root"])


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def read(path):
    require((ROOT / path).is_file(), f"Required sealed evidence is absent: {path}")
    return json.loads((ROOT / path).read_text())


def outcomes(log, selector):
    return re.findall(r"^test " + re.escape(selector) + r" \.\.\. (\S+)\s*$", log, re.MULTILINE)


def sealed(run):
    batch = CONFIG["batch"]
    receipt_path = f"{batch}/rust-{run}-check-1.json"
    receipt = read(receipt_path)
    summary_path = f"{batch}/rust-{run}-summary.json"
    require(receipt in read(summary_path), f"The {run} summary lacks the exact terminal receipt.")
    require(receipt["status"] in ("passed", "failed"), f"The {run} check is not terminal.")
    require(receipt["source_unchanged"] is True, f"The {run} source pins changed.")
    require(receipt["inputs"] == f"rust-{run}-inputs.json", f"Unexpected {run} input manifest.")
    require(receipt["log"] == f"rust-{run}-check-1.log", f"Unexpected {run} log.")
    inputs_path = f"{batch}/{receipt['inputs']}"
    log_path = f"{batch}/{receipt['log']}"
    require(digest(ROOT / inputs_path) == receipt["inputs_sha256"], f"The {run} input hash differs.")
    require(digest(ROOT / log_path) == receipt["log_sha256"], f"The {run} terminal log hash differs.")
    checks = read(f"{batch}/checks-{run}.json")
    matching = [item for item in checks if item["command"] == receipt["command"]]
    require(len(matching) == 1, f"The {run} command has no unique configured check.")
    require(matching[0]["expected_tests"] == receipt["expected_tests"], f"The {run} count differs.")
    inputs = read(inputs_path)
    paths = read(f"{batch}/source-paths-{run}.json")
    require(set(paths) == set(inputs["sources"]), f"The {run} source roster differs from its inputs.")
    return receipt_path, receipt, inputs, (ROOT / log_path).read_text()


require(CONFIG["ready_to_execute"] is True, "The next-run source preparation is not sealed.")
for path, expected in CONFIG["preserved_hashes"].items():
    require((ROOT / path).is_file(), f"Prepared evidence is absent: {path}")
    require(digest(ROOT / path) == expected, f"Prepared evidence changed: {path}")
require(digest(ROOT / CONFIG["runner"]) == CONFIG["runner_sha256"], "The shared runner changed.")
runs = {run: sealed(run) for run in CONFIG["runs"]}
for run, data in runs.items():
    receipt_path, receipt, inputs, log = data
    require(receipt["expected_tests"] == CONFIG["expected_counts"][run], f"The {run} count changed.")
    require(inputs["sources"] == CONFIG["sources_by_run"][run], f"The {run} source pins differ.")
    require(inputs["checks"] == read(f"{CONFIG['batch']}/checks-{run}.json"), f"The {run} commands differ.")
    for selector in CONFIG["retained_by_run"].get(run, []):
        require(selector in receipt["command"], f"The {run} command lacks {selector}")
        require(outcomes(log, selector) == ["ok"], f"The {run} required result differs: {selector}")
    for selector in CONFIG["expected_failures_by_run"].get(run, []):
        require(outcomes(log, selector) == ["FAILED"], f"The retained {run} failure differs: {selector}")
latest_path, latest, latest_inputs, latest_log = runs[CONFIG["latest_run"]]
require(latest["passed"] + latest["failed"] == CONFIG["expected_counts"][CONFIG["latest_run"]], "The latest run did not execute every configured test.")
require(latest_inputs["resource_policy"] == {"memory.max": str(14 * 1024**3), "memory.swap.max": "0"}, "The latest resource policy differs.")
require(latest_inputs["runner_sha256"] == CONFIG["runner_sha256"], "The latest runner differs.")
require(len(latest_inputs["sources"]) == CONFIG["latest_source_count"], "The latest source count differs.")
for path, expected in latest_inputs["sources"].items():
    require(digest(ROOT / path) == expected, f"The current source differs from the latest input: {path}")
for path in CONFIG.get("retained_unchanged_paths", []):
    values = [runs[run][2]["sources"][path] for run in CONFIG["continuity_runs"]]
    require(len(set(values + [digest(ROOT / path)])) == 1, f"The retained control source differs: {path}")
for run, historical in CONFIG["retained_aggregate"].items():
    receipt = runs[run][1]
    require({key: receipt[key] for key in historical} == historical, f"The retained {run} aggregate differs.")
comparison = read(CONFIG["capture_source_comparison"])
require(comparison["status"] == "pass" and all(row["unchanged"] for row in comparison["checks"]), "The original lexical body comparison differs.")
prefix = read(CONFIG["prefix_correction"])
require(digest(ROOT / prefix["source"]) == prefix["output_sha256"], "The prefix callback correction differs.")
require(CONFIG["sources_by_run"]["r8"][prefix["test_source"]] == prefix["unchanged_test_sha256"], "The R8 unary fixture differs from its original correction record.")
lattice = read(CONFIG["lattice_correction"])
require(lattice["preserved"]["all_assertion_and_panic_lines"] is True, "The lattice assertion correspondence differs.")
require(lattice["test_source"]["before_sha256"] == prefix["unchanged_test_sha256"], "The lattice correction input differs.")
require(digest(ROOT / lattice["test_source"]["path"]) == lattice["test_source"]["after_sha256"], "The corrected lattice fixture differs.")
capture = read(CONFIG["capture_correction"])
require(all(capture["source_correspondence"].values()), "The capture assertion correspondence differs.")
require(digest(ROOT / capture["test_source"]["path"]) == capture["test_source"]["after_sha256"], "The capture test correction differs.")
for path, expected in CONFIG["completion_hashes"].items():
    require(digest(ROOT / path) == expected, f"The completion file changed: {path}")
selected = [selector for values in CONFIG["retained_by_run"].values() for selector in values]
require(len(selected) == CONFIG["distinct_checks"] and len(set(selected)) == len(selected), "The component selector census differs.")
evidence = CONFIG["evidence"]
result_path = evidence + "/result.json"
require(not (ROOT / result_path).exists(), "The component already has a result record.")
aggregate = {}
for run, (_, receipt, _, log) in runs.items():
    failures = re.findall(r"^test (\S+) \.\.\. FAILED\s*$", log, re.MULTILINE)
    aggregate[run] = {key: receipt[key] for key in ("status", "passed", "failed", "exit_code", "source_unchanged")}
    aggregate[run]["failed_selectors"] = failures
result = {
    "task": CONFIG["task"], "public_id": CONFIG["public_id"], "status": "passed",
    "component_distinct_tests": CONFIG["component_tests"], "component_passed": CONFIG["component_tests"],
    "shared_host_controls": 1, "shared_host_passed": 1, "distinct_checks": CONFIG["distinct_checks"],
    "generated_properties": 2, "cases_per_property": 64,
    "selectors_by_run": CONFIG["retained_by_run"], "source_unchanged_within_each_run": True,
    "prior_gate": CONFIG["prior_gate"], "correction_gate": CONFIG["correction_gate"],
    "references": {path: digest(ROOT / path) for path in CONFIG["shared_paths"]},
    "aggregate": aggregate, "retention_basis": CONFIG["retention_basis"],
    "latest_receipt_scope": CONFIG["latest_receipt_scope"],
    "latest_shared_batch_reports": read(CONFIG["batch"] + "/rust-" + CONFIG["latest_run"] + "-summary.json"),
    "tested_sources": CONFIG["sources_by_run"],
    "completion_dependencies": CONFIG["completion_dependencies"],
    "proof_limit": "Reuse only the recorded source correspondence and existing checked laws. No new proof or complete-parser theorem is claimed.",
}
test_map = read(CONFIG["test_map"])
test_map["status"] = "scoped-tests-passed"
test_map["result"] = result_path
test_map["validation"] = {"component_distinct_tests": CONFIG["component_tests"], "including_shared_control": CONFIG["distinct_checks"], "selectors_by_run": CONFIG["retained_by_run"], "source_unchanged_within_each_run": True}
receipt_by_selector = {selector: runs[run][0] for run, selectors in CONFIG["retained_by_run"].items() for selector in selectors}
for item in test_map["properties"]:
    selector = item.get("selector") or item.get("name")
    require(selector in receipt_by_selector, f"A property has no exact passing receipt: {selector}")
    item["status"] = "passed"
    item["receipt"] = receipt_by_selector[selector]
    item["result"] = result_path
doc = (ROOT / CONFIG["doc"]).read_text()
require(doc.count(CONFIG["old_status"]) == 1, "The work-log status changed.")
doc = doc.replace(CONFIG["old_status"], CONFIG["new_status"])
doc += CONFIG["result_prose"] + f"\nThe scoped result is `{result_path}`.\nThe prior proof inputs and failed receipts remain unchanged.\n"
doc = doc.replace("## Draft correspondence", "## Applied correspondence")
doc = doc.replace("The engine draft connects all six reviewed sites.", "The applied engine connects all six reviewed sites.")
doc = doc.replace("No test result is claimed by this draft.", "The scoped results below retain the original and corrected test receipts.")
doc = doc.replace("The two existing parity properties remain unchanged and await a rerun.", "The R8 route property and the later corrected lexical property passed.")
doc = doc.replace("The correction awaits the shared R9 run.", "The corrected lexical property passed in the later shared run.")
outputs = {
    CONFIG["doc"]: doc,
    CONFIG["test_map"]: json.dumps(test_map, indent=2) + "\n",
    result_path: json.dumps(result, indent=2) + "\n",
    evidence + "/preparation.json": (HERE / "preparation.json").read_text(),
    evidence + "/finalize-results.py": pathlib.Path(__file__).read_text(),
}

boundary_path = HERE / "completion-source-boundary.json"
require(digest(boundary_path) == CONFIG["completion_boundary_sha256"], "The completion boundary changed.")
boundary = json.loads(boundary_path.read_text())
for path, pins in boundary["source_files"].items():
    require(digest(ROOT / path) == pins["current_sha256"], f"The owned source boundary changed: {path}")
result["completion_source_boundary"] = evidence + "/completion-source-boundary.json"
result["capture_commit"] = boundary["capture_commit"]
result["staging_limit"] = boundary["shared_test_limit"]
outputs[result_path] = json.dumps(result, indent=2) + "\n"
outputs[evidence + "/completion-source-boundary.json"] = boundary_path.read_text()

patch = []
manifest = {}
for path, content in outputs.items():
    exists = (ROOT / path).exists()
    before = (ROOT / path).read_text() if exists else ""
    target = HERE / "output" / path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(content)
    patch.append(f"diff --git a/{path} b/{path}\n")
    if not exists:
        patch.append("new file mode 100644\n")
    patch.extend(difflib.unified_diff(before.splitlines(True), content.splitlines(True), fromfile=f"a/{path}" if exists else "/dev/null", tofile=f"b/{path}"))
    manifest[path] = digest(target)
(HERE / "result.patch").write_text("".join(patch))
(HERE / "output-manifest.json").write_text(json.dumps({"task": CONFIG["task"], "outputs": manifest, "patch_sha256": digest(HERE / "result.patch")}, indent=2) + "\n")
print(json.dumps({"task": CONFIG["task"], "passed": CONFIG["distinct_checks"], "patch": str(HERE / "result.patch"), "patch_sha256": digest(HERE / "result.patch")}))
