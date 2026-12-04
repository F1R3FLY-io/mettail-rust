import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import time


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def mount_entries():
    def decode(value):
        for encoded, decoded in [('\\040', ' '), ('\\011', '\t'), ('\\012', '\n'), ('\\134', '\\')]:
            value = value.replace(encoded, decoded)
        return value
    entries = []
    for line in Path('/proc/self/mountinfo').read_text().splitlines():
        before, after = line.split(' - ', 1)
        fields = before.split()
        entries.append({'root': decode(fields[3]), 'mount': decode(fields[4]), 'filesystem': after.split()[0]})
    return entries


def memory_limits(entries):
    rows = [line.split(':', 2)[2] for line in Path('/proc/self/cgroup').read_text().splitlines() if line.startswith('0::')]
    if len(rows) != 1:
        raise RuntimeError('The checker requires one unified cgroup.')
    relative = Path(rows[0])
    mounts = [entry for entry in entries if entry['filesystem'] == 'cgroup2' and relative.is_relative_to(Path(entry['root']))]
    if not mounts:
        raise RuntimeError('The current cgroup filesystem is unavailable.')
    mount = max(mounts, key=lambda entry: len(Path(entry['root']).parts))
    current = Path(mount['mount']) / relative.relative_to(Path(mount['root']))
    memory = (current / 'memory.max').read_text().strip()
    swap = (current / 'memory.swap.max').read_text().strip()
    if memory != '536870912' or swap != '0':
        raise RuntimeError(f'The actual cgroup limits differ: memory.max={memory}, memory.swap.max={swap}')
    return {'cgroup': str(current), 'memory_max': int(memory), 'memory_swap_max': int(swap)}


def scratch_filesystem(scratch, entries):
    resolved = scratch.resolve()
    matches = [entry for entry in entries if resolved.is_relative_to(Path(entry['mount']))]
    if not matches:
        raise RuntimeError('The scratch filesystem is unavailable.')
    mount = max(matches, key=lambda entry: len(Path(entry['mount']).parts))
    if mount['filesystem'] in {'tmpfs', 'ramfs'}:
        raise RuntimeError('The proof scratch directory must not use tmpfs or ramfs.')
    return {'path': str(resolved), **mount}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--source-root', type=Path, required=True)
    parser.add_argument('--scratch', type=Path, required=True)
    parser.add_argument('--evidence', type=Path, required=True)
    args = parser.parse_args()
    manifest_path = args.source_root / 'formal/rocq/prattail_wpda_runtime/evidence/20261203-selected-source-preparation-r1/input-manifest.json'
    manifest = json.loads(manifest_path.read_text())
    if digest(Path(__file__)) != manifest['runner_sha256']:
        raise RuntimeError('The reviewed checker changed.')
    if manifest['memory_cap_bytes'] != 536870912 or manifest['swap_cap_bytes'] != 0:
        raise RuntimeError('The reviewed resource contract changed.')
    entries = mount_entries()
    resource_check = memory_limits(entries)
    filesystem_check = scratch_filesystem(args.scratch, entries)
    verified_sources = []
    for source in manifest['compile_sources'] + manifest['review_sources'] + manifest['source_pins']:
        actual = digest(args.source_root / source['path'])
        if actual != source['sha256']:
            raise RuntimeError('The reviewed source changed: ' + source['path'])
        verified_sources.append({'path': source['path'], 'sha256': actual})
    for tool in manifest['toolchain']:
        if digest(Path(tool['path'])) != tool['sha256']:
            raise RuntimeError('The pinned checker changed: ' + tool['name'])
    tools = {tool['name']: tool['path'] for tool in manifest['toolchain']}
    args.evidence.mkdir(parents=True, exist_ok=True)
    if (args.evidence / 'proof-before-rust.json').exists():
        raise RuntimeError('Retain the successful receipt unchanged.')
    attempt = 1
    while (args.evidence / f'attempt-{attempt}.json').exists():
        attempt += 1
    work = args.scratch / f'attempt-{attempt}'
    work.mkdir(parents=True, exist_ok=False)
    for source in manifest['compile_sources']:
        shutil.copyfile(args.source_root / source['path'], work / source['filename'])
    flags = ['-Q', str(work), 'PrattailWpdaRuntime']
    commands = [(s['role'], [tools['coqc'], *flags, str(work / s['filename'])]) for s in manifest['compile_sources']]
    commands.append(('kernel', [tools['coqchk'], '-silent', *flags, 'PrattailWpdaRuntime.AccountedSelectedComparison']))
    receipt = {'task': 14791, 'public_id': manifest['public_id'], 'status': 'running', 'checked_before_rust': True, 'model': manifest['model'], 'model_sha256': manifest['compile_sources'][0]['sha256'], 'manifest_sha256': digest(manifest_path), 'runner_sha256': digest(Path(__file__)), 'memory_cap_bytes': resource_check['memory_max'], 'swap_cap_bytes': resource_check['memory_swap_max'], 'preflight': {'cgroup': resource_check, 'scratch_filesystem': filesystem_check, 'verified_sources': verified_sources, 'verified_toolchain': manifest['toolchain']}, 'project_dependencies': [], 'local_claims': manifest['local_claims'], 'commands': [], 'closed_assumptions': 0}
    started = time.monotonic()
    error = None
    for index, (role, command) in enumerate(commands, 1):
        log = args.evidence / f'attempt-{attempt}-command-{index}.log'
        begin = time.monotonic()
        with log.open('x') as output:
            try:
                result = subprocess.run(command, stdout=output, stderr=subprocess.STDOUT, cwd=work, timeout=180)
                code = result.returncode
            except subprocess.TimeoutExpired:
                code = 124
        if role == 'local-assumptions':
            receipt['closed_assumptions'] = log.read_text().count('Closed under the global context')
        receipt['commands'].append({'role': role, 'command': command, 'exit_code': code, 'seconds': round(time.monotonic() - begin, 3), 'log': log.name, 'log_sha256': digest(log)})
        if code:
            error = f'{role} failed with exit code {code}'
            break
    if error is None and receipt['closed_assumptions'] != manifest['expected_closed_assumptions']:
        error = 'The closed assumption count differs from the manifest.'
    receipt.update(status='failed' if error else 'passed', error=error, seconds=round(time.monotonic() - started, 3))
    receipt['objects'] = []
    for source in manifest['compile_sources']:
        obj = (work / source['filename']).with_suffix('.vo')
        if obj.exists():
            receipt['objects'].append({'module': source['module'], 'source_sha256': source['sha256'], 'object_sha256': digest(obj)})
    rendered = json.dumps(receipt, indent=2) + '\n'
    (args.evidence / f'attempt-{attempt}.json').write_text(rendered)
    if error is None:
        (args.evidence / 'proof-before-rust.json').write_text(rendered)
    print(json.dumps({'status': receipt['status'], 'error': error, 'receipt': str(args.evidence / f'attempt-{attempt}.json')}))
    return int(error is not None)


if __name__ == '__main__':
    raise SystemExit(main())
