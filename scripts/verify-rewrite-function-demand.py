from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import time

root = Path(__file__).resolve().parents[1]
out = root / 'formal/rocq/rewrite_extension/evidence/20261106-function-demand-r1'
build = root / 'target/rewrite-function-demand'
stage = Path('/home/dylon/Workspace/f1r3fly.io/f1r3node-rust-f1r3lang/target/scratch/campaign-253006b4/p09-source-work')
source = root / 'formal/rocq/rewrite_extension/theories/RewriteFunctionDemandScan.v'
parser = argparse.ArgumentParser()
parser.add_argument('--stage', choices=['proof', 'assumptions', 'test', 'regressions', 'integration', 'current-consumers', 'finish'], required=True)
args = parser.parse_args()
out.mkdir(parents=True, exist_ok=True)
build.mkdir(parents=True, exist_ok=True)
env = os.environ.copy()
env['CARGO_BUILD_JOBS'] = '1'
env['TMPDIR'] = str(root / 'target/tmp')
env['OCAMLRUNPARAM'] = 'o=50'
Path(env['TMPDIR']).mkdir(parents=True, exist_ok=True)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def record(name, value):
    (out / name).write_text(json.dumps(value, indent=2) + '\n')


def run(name, command):
    started = time.monotonic()
    path = out / (name + '.log')
    with path.open('w') as log:
        result = subprocess.run(command, cwd=root, env=env, stdout=log, stderr=subprocess.STDOUT)
    content = path.read_text()
    normalized = '\n'.join(line.rstrip() for line in content.splitlines()).rstrip()
    path.write_text(normalized + '\n' if normalized else '')
    row = dict(command=command, exit_code=result.returncode, seconds=round(time.monotonic() - started, 3),
               log=path.name, log_sha256=digest(path), summaries=re.findall(r'^test result: .*$', content, re.M))
    record(name + '.json', row)
    print(json.dumps(row), flush=True)
    if result.returncode:
        print(content[-3000:], flush=True)
        raise SystemExit(result.returncode)


if args.stage == 'proof':
    receipt = root / 'formal/rocq/rewrite_extension/evidence/20261105-graph-storage-r1/reused-closure.json'
    manifest = root / 'formal/rocq/rewrite_extension/evidence/20261105-canonical-graph-membership-r1/proof-source-manifest.json'
    current = {row['module']: row for row in json.loads(manifest.read_text())}
    pairs = json.loads(receipt.read_text())['pairs']
    for pair in pairs:
        original = root / current[pair['module']]['source']
        assert digest(original) == pair['sha256'], original
        compiled = Path(pair['compiled_source'])
        assert digest(compiled) == pair['sha256'], compiled
        assert digest(compiled.with_suffix('.vo')) == pair['vo_sha256'], compiled
    flags = ['-R', str(stage / 'proof'), 'IntegratedRewrite']
    for namespace in ['Dovetail', 'RuntimeGrammar', 'RhoBridge', 'PrattailWpdaRuntime']:
        flags += ['-Q', str(stage / 'deps' / namespace), namespace]
    run('proof', ['coqc', *flags, '-Q', str(build), 'FunctionDemand', '-o', str(build / 'RewriteFunctionDemandScan.vo'), str(source)])
    run('kernel', ['coqchk', *flags, '-Q', str(build), 'FunctionDemand', '-silent', '-o', '-norec', 'FunctionDemand.RewriteFunctionDemandScan'])
    receipt_name = 'proof-recheck.json' if (out / 'proof-before-rust.json').exists() else 'proof-before-rust.json'
    record(receipt_name, dict(
        source=str(source.relative_to(root)), source_sha256=digest(source),
        object_sha256=digest(build / 'RewriteFunctionDemandScan.vo'),
        reused_source_object_pairs=len(pairs), reused_receipt=str(receipt.relative_to(root)),
        reused_receipt_sha256=digest(receipt),
        kernel_mode='new module checked; unchanged dependencies reused from checked G01 receipt',
        checked_at=time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()),
        baseline=subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=root, text=True).strip(),
        result='pass'))
elif args.stage == 'assumptions':
    names = re.findall(r'^Theorem ([A-Za-z_][A-Za-z_0-9]*)', source.read_text(), re.M)
    assertions = out / 'FunctionDemandAssumptions.v'
    assertions.write_text('From FunctionDemand Require Import RewriteFunctionDemandScan.\n' + ''.join(
        f'Print Assumptions RewriteFunctionDemandScan.RewriteFunctionDemandScan.{name}.\n' for name in names))
    flags = ['-R', str(stage / 'proof'), 'IntegratedRewrite']
    for namespace in ['Dovetail', 'RuntimeGrammar', 'RhoBridge', 'PrattailWpdaRuntime']:
        flags += ['-Q', str(stage / 'deps' / namespace), namespace]
    run('assumptions', ['coqc', *flags, '-Q', str(build), 'FunctionDemand', '-o', str(build / 'FunctionDemandAssumptions.vo'), str(assertions)])
    content = (out / 'assumptions.log').read_text()
    assert content.count('Closed under the global context') == len(names), content
    record('closed-laws.json', dict(source_sha256=digest(source), declarations=names, count=len(names)))
else:
    proof = json.loads((out / 'proof-before-rust.json').read_text())
    assert digest(source) == proof['source_sha256']
    if args.stage in ['test', 'finish']:
        run('tests', ['cargo', 'test', '--locked', '-p', 'macros', '--lib', 'logic::common', '--', '--test-threads=1'])
    if args.stage == 'current-consumers':
        run('languages-current', ['cargo', 'test', '--locked', '-p', 'languages', '--no-default-features', '--features', 'calculator,lambda', '--test', 'hol_family_demand_driven', '--', '--exact', 'current_parser_only_consumers_emit_exact_ordered_hol_rosters', '--test-threads=1'])
        content = (out / 'languages-current.log').read_text()
        assert re.search(r'^test result: ok\. 1 passed; 0 failed;', content, re.M), content
    elif args.stage != 'test':
        if args.stage == 'regressions':
            run('synthetic', ['cargo', 'test', '--locked', '-p', 'macros', '--lib', 'gen::runtime::wpda_codegen::synthetic', '--', '--test-threads=1'])
        run('languages', ['cargo', 'test', '--locked', '-p', 'languages', '--no-default-features', '--features', 'calculator,lambda', '--test', 'hol_family_demand_driven', '--', '--test-threads=1'])
