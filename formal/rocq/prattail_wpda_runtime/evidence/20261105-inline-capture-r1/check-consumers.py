from pathlib import Path
import hashlib,json,os,subprocess,time

out = Path(__file__).parent.resolve()
flags = ['-Q', str(out / 'theories'), 'PrattailWpdaRuntime']
env = os.environ.copy()
env['OCAMLRUNPARAM'] = 'o=50'
env['TMPDIR'] = str(out)
laws = {
    'SyntheticRuleProjection': ['token_recipe_keeps_exact_kind_and_binding'],
    'AuthoredNormalizationMaterialization': ['token_syntax_keeps_exact_handles_without_operation_node', 'generated_enrollment_preserves_profile_reads_width_and_exact_spelling', 'failed_commit_returns_no_session_or_handle'],
    'AuthoredSyntheticMaterialization': ['unbound_token_resolves_only_kind', 'bound_token_resolves_kind_before_binding', 'failed_name_does_not_call_continuation'],
}
query = out / 'ConsumerAssumptions.v'
names = [module + '.' + module + '.' + name for module, items in laws.items() for name in items]
query.write_text('From PrattailWpdaRuntime Require Import ' + ' '.join(laws) + '.\n' + ''.join('Print Assumptions ' + name + '.\n' for name in names))
commands = [
    ('compile', ['make', '-f', 'CoqMakefile', '-j1', 'theories/AuthoredSyntheticMaterialization.vo', 'theories/AuthoredInfixProjection.vo']),
    ('assumptions', ['coqc', *flags, str(query)]),
    ('kernel', ['coqchk', '-silent', *flags, 'PrattailWpdaRuntime.AuthoredSyntheticMaterialization', 'PrattailWpdaRuntime.AuthoredInfixProjection']),
]
steps = []
for label, command in commands:
    start = time.monotonic()
    with (out / ('consumer-' + label + '-r2.log')).open('w') as log:
        result = subprocess.run(command, cwd=out, env=env, stdout=log, stderr=subprocess.STDOUT)
    steps.append({'check': label, 'command': command, 'exit_code': result.returncode, 'seconds': round(time.monotonic()-start, 3)})
    print(json.dumps(steps[-1]), flush=True)
    if result.returncode:
        print((out / ('consumer-' + label + '-r2.log')).read_text()[-4000:], flush=True)
        raise SystemExit(result.returncode)
assert (out / 'consumer-assumptions-r2.log').read_text().splitlines().count('Closed under the global context') == len(names)
hashes = {module: hashlib.sha256((out / 'theories' / (module + '.v')).read_bytes()).hexdigest() for module in laws}
(out / 'consumer-result.json').write_text(json.dumps({'status':'passed','source_hashes':hashes,'closed_declarations':names,'steps':steps,'rust_consumer_corrections_implemented':False}, indent=2)+'\n')
print('Synthetic capture transport proofs passed.', flush=True)
