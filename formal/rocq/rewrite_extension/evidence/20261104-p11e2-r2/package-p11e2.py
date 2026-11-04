from pathlib import Path
import json
import shutil

root = Path(__file__).resolve().parent
repo = Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
package = root / 'm1-p11e2-package'
assert not package.exists()
shutil.copytree(repo / 'formal/rocq/rewrite_extension', package,
                ignore=shutil.ignore_patterns('evidence', '__pycache__', '*.vo', '*.vos', '*.vok', '*.glob', '.*.aux'))
for source, destination in [('RewriteEvidenceSupport.v', 'theories/RewriteEvidenceSupport.v'),
                            ('RewriteEvidenceSupport.json', 'contracts/RewriteEvidenceSupport.json'),
                            ('P11E2.md', 'docs/P11E2.md')]:
    shutil.copyfile(root / source, package / destination)
readme = package / 'README.md'
readme.write_text(readme.read_text() + '\n## Evidence occurrence support\n\n'
    '[P11E2](docs/P11E2.md) connects every retained value and guard to its exact source occurrence.\n'
    'It reuses existing source typing, adoption, witness readback, and dependency collection.\n'
    'Finite no-guard and one-guard controls derive complete support from one admitted object observation.\n'
    'Actual Rust source extraction remains an explicit implementation obligation.\n'
    'Declared evidence equations remain component P11E3.\n')
print(json.dumps({'package': str(package), 'new_declarations':
    json.loads((package / 'contracts/RewriteEvidenceSupport.json').read_text())['declaration_count']}))
