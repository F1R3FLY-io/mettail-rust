import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import time


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n')


def main():
    package = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser()
    parser.add_argument('--repo', type=Path)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    repo = (args.repo or package / '../../..').resolve()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    sources = json.loads((package / 'sources.json').read_text())
    components = json.loads((package / 'components.json').read_text())
    assert len({row['module'] for row in sources}) == len(sources)
    assert len({row['stage_path'] for row in sources}) == len(sources)
    roots = {'package': package, 'repository': repo}
    checked_sources = []
    for row in sources:
        source = roots[row['storage']] / row['path']
        assert digest(source) == row['sha256'], source
        if 'original_path' in row:
            assert digest(repo / row['original_path']) == row['original_sha256']
        destination = output / row['stage_path']
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, destination)
        checked_sources.append({**row, 'input_path': str(source), 'compiled_source': str(destination)})
    flags = ['-R', str(output / 'proof'), 'IntegratedRewrite']
    for namespace in ['Dovetail', 'RuntimeGrammar', 'RhoBridge', 'PrattailWpdaRuntime']:
        flags += ['-Q', str(output / 'deps' / namespace), namespace]
    coqc = os.environ.get('COQC', 'coqc')
    coqchk = os.environ.get('COQCHK', 'coqchk')
    version = subprocess.check_output([coqc, '--version'], text=True).strip()
    operations = []

    def run(label, command, timeout=300):
        started = time.monotonic()
        log = output / (label + '.log')
        with log.open('x') as stream:
            result = subprocess.run(command, stdout=stream, stderr=subprocess.STDOUT, timeout=timeout)
        receipt = {'operation': label, 'exit_code': result.returncode,
            'elapsed_seconds': round(time.monotonic() - started, 3), 'log': str(log),
            'peak_child_rss_kib_so_far': resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}
        operations.append(receipt)
        write_json(output / 'operations.json', operations)
        print(json.dumps(receipt), flush=True)
        if result.returncode:
            print(log.read_text()[-3000:], flush=True)
            raise SystemExit(result.returncode)
        return log

    for row in checked_sources:
        run(row['module'] + '.compile', [coqc, *flags, row['compiled_source']])
    results = []
    for component in components:
        contract_path = package / component['contracts']
        contract = json.loads(contract_path.read_text())
        source = package / contract['source']
        text = source.read_text()
        assert digest(source) == contract['source_sha256']
        assert not re.search(r'^\s*(Admitted|Axioms?|Parameters?|Abort)\b', text, re.M)
        declarations = re.findall(r'^(?:Lemma|Theorem|Corollary|Example)\s+(\w+)\s*:', text, re.M)
        assert len(set(declarations)) == len(declarations) == component['declarations']
        assert set(declarations) == {row['name'] for row in contract['invariants']}
        for row in contract['source_observations']:
            assert digest(repo / row['path']) == row['sha256'], row['path']
        module = component['module']
        name = module.rsplit('.', 1)[1]
        assumptions = output / 'proof' / (name + 'Assumptions.v')
        assumptions.write_text('From IntegratedRewrite Require Import ' + name + '.\n' +
            ''.join('Print Assumptions ' + module + '.' + name + '.' + declaration + '.\n' for declaration in declarations))
        log = run(module + '.assumptions', [coqc, *flags, str(assumptions)])
        assert log.read_text().splitlines().count('Closed under the global context') == len(declarations)
        results.append({**contract, 'compile': 'passed', 'exported_assumptions': 'closed',
            'assumptions_log': str(log), 'contracts_sha256': digest(contract_path)})
    kernel = run('shared-kernel', [coqchk, '-silent', *flags, *[row['module'] for row in components]], timeout=600)
    for row in checked_sources:
        assert digest(Path(row['input_path'])) == row['sha256']
        assert digest(Path(row['compiled_source'])) == row['sha256']
        row['vo_sha256'] = digest(Path(row['compiled_source']).with_suffix('.vo'))
    write_json(output / 'checked-sources.json', checked_sources)
    for result in results:
        result.update(kernel_check='passed', kernel_log=str(kernel), dependency_closure='checked-sources.json')
        for row in result['invariants']:
            row.update(compile='passed', exported_assumptions='closed', kernel_check='passed')
        write_json(output / (result['alias'] + '-result.json'), result)
    summary = {'status': 'passed', 'compiler_version': version, 'source_modules': len(checked_sources),
        'components': [{key: result[key] for key in ['alias', 'task_id', 'module', 'declaration_count', 'source_sha256']} for result in results],
        'closed_declarations': sum(row['declaration_count'] for row in results),
        'integrated_gate_passed': False, 'extension_rust_changed': False,
        'implementation_properties_run': False, 'task_completion_audits_run': False,
        'peak_child_rss_kib': resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
        'manifest_sha256': digest(package / 'sources.json'), 'verifier_sha256': digest(Path(__file__))}
    write_json(output / 'result.json', summary)
    print(json.dumps(summary), flush=True)


if __name__ == '__main__':
    main()
