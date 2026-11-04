from pathlib import Path
import json
import shutil

root = Path(__file__).resolve().parent
repo = Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
package = root / 'm1-p11e3-package'
assert not package.exists()
shutil.copytree(repo / 'formal/rocq/rewrite_extension', package,
    ignore=shutil.ignore_patterns('evidence', '__pycache__', '*.vo', '*.vos', '*.vok', '*.glob', '.*.aux'))
for source, destination in [('RewriteEvidenceEquationUse.v', 'theories/RewriteEvidenceEquationUse.v'),
    ('RewriteEvidenceEquationUse.json', 'contracts/RewriteEvidenceEquationUse.json'), ('P11E3.md', 'docs/P11E3.md')]:
    shutil.copyfile(root / source, package / destination)
sources = json.loads((package / 'sources.json').read_text())
known = {r['module'] for r in sources}
known.update(json.loads(p.read_text())['module'] for p in (package / 'contracts').glob('*.json'))
for row in json.loads((root / 'p11e3-draft-r6/checked-sources.json').read_text()):
    if row['module'] in known:
        continue
    namespace, module = row['module'].split('.')
    path = Path(row['source'])
    sources.append(dict(module=row['module'], stage_path='deps/' + namespace + '/' + module + '.v',
        sha256=row['sha256'], storage='repository', path=str(path.relative_to(repo)), role='existing_exact_source'))
(package / 'sources.json').write_text(json.dumps(sources, indent=2) + '\n')
readme = package / 'README.md'
readme.write_text(readme.read_text() + '\n## Declared evidence equation use\n\n'
    '[P11E3](docs/P11E3.md) connects an actual declared equation call to both selected evidence operands.\n'
    'It reuses completed source execution and exact endpoint admission.\n'
    'Both endpoint comparisons retain the actual theory, sort, values, and accepted result.\n'
    'Each operand retains its existing complete support admission.\n'
    'Runtime call extraction and implementation properties remain assigned to task 12353.\n')
print(json.dumps({'package': str(package), 'source_entries': len(sources)}))
