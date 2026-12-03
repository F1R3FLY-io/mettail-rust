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
    parser.add_argument('--mtl', type=Path, required=True)
    parser.add_argument('--scratch', type=Path, required=True)
    args = parser.parse_args()
    evidence = args.mtl / 'formal/rocq/prattail_wpda_runtime/evidence/20261203-owned-guest-predicate-source-r1'
    manifest_path = evidence / 'input-manifest.json'
    manifest = json.loads(manifest_path.read_text())
    if (evidence / 'proof-before-rust.json').exists():
        raise RuntimeError('Keep the passing receipt immutable.')
    if digest(Path(__file__)) != manifest['runner_sha256']:
        raise RuntimeError('The reviewed runner changed.')
    for item in manifest['durable_inputs']:
        if digest(args.mtl / item['path']) != item['sha256']:
            raise RuntimeError(f"The reviewed source changed: {item['path']}")
    for item in manifest['toolchain']['binaries']:
        if digest(Path(item['path'])) != item['sha256']:
            raise RuntimeError(f"The pinned tool changed: {item['path']}")
    attempt = 1
    while (evidence / f'attempt-{attempt}.json').exists() or (evidence / f'attempt-{attempt}.log').exists():
        attempt += 1
    work = args.scratch / f'proof-work-{attempt}'
    work.mkdir(parents=True, exist_ok=False)
    flags = []
    for namespace in manifest['namespaces']:
        directory = work / namespace
        directory.mkdir()
        flags.extend(['-Q', str(directory), namespace])
    for item in manifest['compile_sources']:
        shutil.copyfile(args.mtl / item['path'], work / item['namespace'] / item['filename'])
    commands = [
        (item['role'], ['coqc', *flags, str(work / item['namespace'] / item['filename'])])
        for item in manifest['compile_sources']
    ]
    commands.append(('kernel', ['coqchk', '-silent', *flags, *manifest['kernel_modules']]))
    receipt = {
        'task_id': 14788,
        'public_id': 'mettail-m1-owned-guest-predicate-source',
        'status': 'running',
        'checked_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'checked_before_rust': True,
        'source': manifest['local_model']['path'],
        'source_sha256': manifest['local_model']['sha256'],
        'input_manifest_sha256': digest(manifest_path),
        'runner_sha256': digest(Path(__file__)),
        'memory_cap_bytes': 536870912,
        'swap_cap_bytes': 0,
        'required_outer_command': 'systemd-run --user --scope -p MemoryMax=536870912 -p MemorySwapMax=0 -p TasksMax=32',
        'project_dependencies': manifest['project_dependencies'],
        'new_declarations': manifest['new_declarations'],
        'bound_original_declarations': manifest['bound_original_declarations'],
        'closed_assumptions': 0,
        'closed_assumptions_scope': 'local-assumptions command only',
        'commands': [],
        'log': f'attempt-{attempt}.log',
    }
    started = time.monotonic()
    failure = None
    log_path = evidence / receipt['log']
    with log_path.open('x') as log:
        for index, (role, command) in enumerate(commands, 1):
            command_log = evidence / f'attempt-{attempt}-command-{index}.log'
            print(json.dumps({'role': role, 'command': command}), file=log, flush=True)
            command_start = time.monotonic()
            with command_log.open('x') as output:
                try:
                    result = subprocess.run(command, cwd=work, stdout=output, stderr=subprocess.STDOUT, timeout=180)
                    exit_code = result.returncode
                except subprocess.TimeoutExpired:
                    exit_code = 124
            output = command_log.read_text()
            log.write(output)
            log.flush()
            if role == 'local-assumptions':
                receipt['closed_assumptions'] = output.count('Closed under the global context')
            receipt['commands'].append({
                'role': role, 'command': command, 'exit_code': exit_code,
                'seconds': round(time.monotonic() - command_start, 3),
                'log': command_log.name, 'log_sha256': digest(command_log),
            })
            if exit_code != 0:
                failure = f'The {role} command failed with exit code {exit_code}.'
                break
    if failure is None and receipt['closed_assumptions'] != manifest['expected_closed_assumptions']:
        failure = 'The assumption count differs from the reviewed manifest.'
    receipt['status'] = 'failed' if failure else 'passed'
    receipt['error'] = failure
    receipt['elapsed_seconds'] = round(time.monotonic() - started, 3)
    receipt['log_sha256'] = digest(log_path)
    receipt['objects'] = []
    for item in manifest['compile_sources']:
        obj = (work / item['namespace'] / item['filename']).with_suffix('.vo')
        if obj.exists():
            receipt['objects'].append({'module': item['module'], 'source_sha256': item['sha256'], 'object_sha256': digest(obj)})
    with (evidence / f'attempt-{attempt}.json').open('x') as output:
        json.dump(receipt, output, indent=2)
        output.write('\n')
    if failure is None:
        with (evidence / 'proof-before-rust.json').open('x') as output:
            json.dump(receipt, output, indent=2)
            output.write('\n')
    print(json.dumps({'status': receipt['status'], 'receipt': str(evidence / f'attempt-{attempt}.json'), 'error': failure}))
    return 1 if failure else 0


if __name__ == '__main__':
    raise SystemExit(main())
