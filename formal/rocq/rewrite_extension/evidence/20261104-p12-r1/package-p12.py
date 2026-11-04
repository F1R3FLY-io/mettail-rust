from pathlib import Path
import json
import shutil

root = Path(__file__).resolve().parent
repo = Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
package = root / 'm1-p12-package'
assert not package.exists()
shutil.copytree(repo / 'formal/rocq/rewrite_extension', package,
    ignore=shutil.ignore_patterns('evidence', '__pycache__', '*.vo', '*.vos', '*.vok', '*.glob', '.*.aux'))
for source, destination in [('RewriteScopedFamilyEvidence.v', 'theories/RewriteScopedFamilyEvidence.v'),
    ('RewriteScopedFamilyEvidence.json', 'contracts/RewriteScopedFamilyEvidence.json'), ('P12.md', 'docs/P12.md')]:
    shutil.copyfile(root / source, package / destination)
sources = json.loads((package / 'sources.json').read_text())
known = {r['module'] for r in sources}
known.update(json.loads(p.read_text())['module'] for p in (package / 'contracts').glob('*.json'))
for row in json.loads((root / 'p12-draft-r17/checked-sources.json').read_text()):
    if row['module'] in known:
        continue
    namespace, module = row['module'].split('.')
    path = Path(row['source'])
    stage_path = ('proof/' if namespace == 'IntegratedRewrite' else 'deps/' + namespace + '/') + module + '.v'
    sources.append(dict(module=row['module'], stage_path=stage_path,
        sha256=row['sha256'], storage='repository', path=str(path.relative_to(repo)), role='existing_exact_source'))
(package / 'sources.json').write_text(json.dumps(sources, indent=2) + '\n')
readme = package / 'README.md'
readme.write_text(readme.read_text() + '\n## Scoped family evidence preservation\n\n'
    '[P12](docs/P12.md) connects a named context family to its exact selected child evidence.\n'
    'It reuses existing normalization, focus, lexical checks, and complete-support admission.\n'
    'Finite application and binder controls preserve actual endpoint types and sibling terms.\n'
    'The caller retains the original source readback and complete child-support proofs.\n'
    'Implementation properties remain assigned to tasks 12349, 12354, 12355, 12356, 12357, and 12359.\n')
print(json.dumps({'package': str(package), 'source_entries': len(sources)}))
