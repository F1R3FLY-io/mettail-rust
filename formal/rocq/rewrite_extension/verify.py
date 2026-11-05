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


def assumption_queries(contract):
    module = contract['module']
    fallback = module + '.' + module.rsplit('.', 1)[1] + '.'
    queries = []
    for row in contract['invariants']:
        query = row.get('qualified_name', fallback + row['name'])
        assert re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)+", query)
        assert query.startswith(module + '.')
        assert query.rsplit('.', 1)[1] == row['name']
        queries.append(query)
    assert len(queries) == len(set(queries)) == contract['declaration_count']
    return queries


def main():
    package = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser()
    parser.add_argument('--repo', type=Path)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--check-inputs-only', action='store_true')
    args = parser.parse_args()
    repo = (args.repo or package / '../../..').resolve()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    sources = json.loads((package / 'sources.json').read_text())
    components = []
    for path in sorted((package / 'contracts').glob('*.json')):
        contract = json.loads(path.read_text())
        sources.append(contract['proof_source'])
        components.append({'alias': contract['alias'], 'task_id': contract['task_id'],
            'module': contract['module'], 'declarations': contract['declaration_count'],
            'contracts': str(path.relative_to(package))})
    assert components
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
    for namespace in ['Dovetail', 'RuntimeGrammar', 'RhoBridge', 'PrattailWpdaRuntime', 'Trampoline']:
        flags += ['-Q', str(output / 'deps' / namespace), namespace]
    for component in components:
        contract = json.loads((package / component['contracts']).read_text())
        assert digest(package / contract['source']) == contract['source_sha256']
        names = re.findall(r'^(?:Lemma|Theorem|Corollary|Example)\s+(\w+)\s*:',
            (package / contract['source']).read_text(), re.M)
        assert len(names) == len(set(names)) == component['declarations']
        assert set(names) == {row['name'] for row in contract['invariants']}
        component['assumption_queries'] = assumption_queries(contract)
        for row in contract['source_observations']:
            assert digest(repo / row['path']) == row['sha256'], row['path']
        helpers = contract.get('changed_dependency_invariants', [])
        helper_names = []
        for helper in helpers:
            matches = [row for row in checked_sources
                if row['storage'] == 'package' and row['path'] == helper['source']]
            assert len(matches) == 1, helper['source']
            dependency = matches[0]
            helper_source = package / helper['source']
            assert digest(helper_source) == contract['changed_dependency_source_sha256']
            declarations = re.findall(r'^(?:Lemma|Theorem|Corollary|Example)\s+(\w+)\s*:',
                helper_source.read_text(), re.M)
            assert declarations.count(helper['name']) == 1, helper['name']
            module = dependency['module']
            helper_names.append(module + '.' + module.rsplit('.', 1)[1] + '.' + helper['name'])
        assert len(helper_names) == len(set(helper_names))
        component['dependency_assumption_queries'] = helper_names
    if args.check_inputs_only:
        summary = {'status': 'inputs_checked', 'source_modules': len(checked_sources), 'components': components,
            'proofs_checked': False, 'source_modules_and_hashes': {row['module']: row['sha256'] for row in sources}}
        write_json(output / 'inputs.json', summary)
        print(json.dumps({'status': summary['status'], 'source_modules': len(sources), 'components': len(components)}))
        return
    coqc = os.environ.get('COQC', 'coqc')
    coqchk = os.environ.get('COQCHK', 'coqchk')
    version = subprocess.check_output([coqc, '--version'], text=True).strip()
    operations = []

    def run(label, command, timeout=300, cwd=None, stdout_path=None):
        started = time.monotonic()
        log = output / (label + '.log')
        with log.open('x') as stream:
            if stdout_path is None:
                result = subprocess.run(command, stdout=stream, stderr=subprocess.STDOUT, timeout=timeout, cwd=cwd)
            else:
                with stdout_path.open('x') as ordered:
                    result = subprocess.run(command, stdout=ordered, stderr=stream, timeout=timeout, cwd=cwd)
        receipt = {'operation': label, 'exit_code': result.returncode,
            'elapsed_seconds': round(time.monotonic() - started, 3), 'log': str(log),
            'peak_child_rss_kib_so_far': resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}
        if stdout_path is not None:
            receipt['stdout_path'] = str(stdout_path)
        operations.append(receipt)
        write_json(output / 'operations.json', operations)
        print(json.dumps(receipt), flush=True)
        if result.returncode:
            print(log.read_text()[-3000:], flush=True)
            raise SystemExit(result.returncode)
        return log

    order_path = output / 'source-order.paths'
    run('source-order', [os.environ.get('COQDEP', 'coqdep'), '-sort', *flags,
        *[row['stage_path'] for row in checked_sources]], cwd=output, stdout_path=order_path)
    ordered_paths = [(output / path).resolve() for path in order_path.read_text().split()]
    source_by_path = {Path(row['compiled_source']).resolve(): row for row in checked_sources}
    assert len(source_by_path) == len(checked_sources)
    assert len(ordered_paths) == len(set(ordered_paths)) == len(checked_sources)
    assert set(ordered_paths) == set(source_by_path)
    ordered_sources = [source_by_path[path] for path in ordered_paths]
    write_json(output / 'source-order.json', [dict(module=row['module'], stage_path=row['stage_path']) for row in ordered_sources])
    for row in ordered_sources:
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
        queries = assumption_queries(contract)
        assert queries == component['assumption_queries']
        queries += component['dependency_assumption_queries']
        assumptions.write_text('From IntegratedRewrite Require Import ' + name + '.\n' +
            ''.join('Print Assumptions ' + query + '.\n' for query in queries))
        log = run(module + '.assumptions', [coqc, *flags, str(assumptions)])
        assert log.read_text().splitlines().count('Closed under the global context') == len(queries)
        results.append({**contract, 'compile': 'passed', 'exported_assumptions': 'closed',
            'assumptions_log': str(log), 'contracts_sha256': digest(contract_path),
            'closed_dependency_declarations': len(component['dependency_assumption_queries'])})
    kernel_logs = {}
    for component in components:
        module = component['module']
        kernel_logs[module] = run(module + '.kernel', [coqchk, '-silent', *flags, module], timeout=600)
    for row in checked_sources:
        assert digest(Path(row['input_path'])) == row['sha256']
        assert digest(Path(row['compiled_source'])) == row['sha256']
        row['vo_sha256'] = digest(Path(row['compiled_source']).with_suffix('.vo'))
    write_json(output / 'checked-sources.json', checked_sources)
    for result in results:
        result.update(kernel_check='passed', kernel_log=str(kernel_logs[result['module']]),
            dependency_closure='checked-sources.json', kernel_check_mode='separate_process_full_dependency_closure')
        for row in result['invariants']:
            row.update(compile='passed', exported_assumptions='closed', kernel_check='passed')
        for row in result.get('changed_dependency_invariants', []):
            row.update(compile='passed', exported_assumptions='closed', kernel_check='passed')
        write_json(output / (result['alias'] + '-result.json'), result)
    summary = {'status': 'passed', 'compiler_version': version, 'source_modules': len(checked_sources),
        'kernel_check_mode': 'separate_process_full_dependency_closure',
        'components': [{key: result[key] for key in ['alias', 'task_id', 'module', 'declaration_count', 'source_sha256']} for result in results],
        'closed_declarations': sum(row['declaration_count'] for row in results),
        'closed_dependency_declarations': sum(row['closed_dependency_declarations'] for row in results),
        'integrated_gate_passed': False, 'extension_rust_changed': False,
        'implementation_properties_run': False, 'task_completion_audits_run': False,
        'peak_child_rss_kib': resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
        'manifest_sha256': digest(package / 'sources.json'), 'verifier_sha256': digest(Path(__file__))}
    write_json(output / 'result.json', summary)
    print(json.dumps(summary), flush=True)


if __name__ == '__main__':
    main()
