from pathlib import Path
import json
import shutil

root = Path(__file__).resolve().parent
repo = Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
package = root / 'm1-ddl-lowering-package'
assert not package.exists()
shutil.copytree(repo / 'formal/rocq/rewrite_extension', package,
    ignore=shutil.ignore_patterns('evidence', '__pycache__', '*.vo', '*.vos', '*.vok', '*.glob', '.*.aux'))
for source, destination in [('RewriteDdlLoweringTransport.v', 'theories/RewriteDdlLoweringTransport.v'),
    ('RewriteDdlLoweringTransport.json', 'contracts/RewriteDdlLoweringTransport.json'), ('DdlLowering.md', 'docs/DdlLowering.md')]:
    shutil.copyfile(root / source, package / destination)
sources = json.loads((package / 'sources.json').read_text())
known = {r['module'] for r in sources}
known.update(json.loads(p.read_text())['module'] for p in (package / 'contracts').glob('*.json'))
for row in json.loads((root / 'ddl-lowering-draft-r11/checked-sources.json').read_text()):
    if row['module'] in known:
        continue
    namespace, module = row['module'].split('.')
    path = Path(row['source'])
    stage_path = ('proof/' if namespace == 'IntegratedRewrite' else 'deps/' + namespace + '/') + module + '.v'
    sources.append(dict(module=row['module'], stage_path=stage_path,
        sha256=row['sha256'], storage='repository', path=str(path.relative_to(repo)), role='existing_exact_source'))
(package / 'sources.json').write_text(json.dumps(sources, indent=2) + '\n')
verifier = package / 'verify.py'
verifier.write_text(verifier.read_text().replace("'RhoBridge', 'PrattailWpdaRuntime']", "'RhoBridge', 'PrattailWpdaRuntime', 'Trampoline']"))
readme = package / 'README.md'
readme.write_text(readme.read_text() + '\n## Structural DDL lowering\n\n'
    '[DDL lowering](docs/DdlLowering.md) connects complete fields, named graphs, and typed equations to the existing structural plan and decoder.\n'
    'The component reuses existing carrier, slot, reservation, depth, and canonical admission proofs.\n'
    'Task #12347 retains the implementation properties and source correspondence checks.\n')
print(json.dumps({'package': str(package), 'source_entries': len(sources)}))
