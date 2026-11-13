from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import time

root = Path(__file__).resolve().parents[1]
out = root / 'formal/rocq/prattail_wpda_runtime/evidence/20261113-leading-routes-r1'
parser = argparse.ArgumentParser()
parser.add_argument('--stage', choices=['build', 'tests'], required=True)
parser.add_argument('--case')
parser.add_argument('--gate', action='store_true')
parser.add_argument('--memory-gib', type=int, choices=[6, 8, 12], default=6)
parser.add_argument('--shard', choices=['focused', 'languages', 'rholang', 'dovetail', 'ddl'], default='focused')
args = parser.parse_args()
if args.gate:
    out = root / 'formal/rocq/prattail_wpda_runtime/evidence/20261113-leading-gate-r1' / args.shard
out.mkdir(parents=True, exist_ok=True)
(root / 'target/tmp').mkdir(parents=True, exist_ok=True)
cgroup = next(line.split(':', 2)[2] for line in Path('/proc/self/cgroup').read_text().splitlines() if line.startswith('0::'))
cgroup_path = Path('/sys/fs/cgroup') / cgroup.lstrip('/')
policy = {name: (cgroup_path / name).read_text().strip() for name in ('memory.max', 'memory.swap.max')}
assert policy == {'memory.max': str(args.memory_gib * 1024**3), 'memory.swap.max': '0'}, policy
assert subprocess.check_output(['stat', '-f', '-c', '%T', str(root/'target/tmp')], text=True).strip() != 'tmpfs'
policy.update(cgroup=cgroup, requested_memory_gib=args.memory_gib, jobs=1, tmpdir=str(root/'target/tmp'))
(out/'resource-policy.json').write_text(json.dumps(policy, indent=2)+'\n')

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

reuse = json.loads(((out.parent if args.gate else out)/'proof-reuse-before-tests.json').read_text())
assert reuse['result'] == 'pass'
assert digest(root/reuse['source']) == reuse['source_sha256']
assert digest(root/reuse['receipt' if args.gate else 'reused_receipt']) == reuse['receipt_sha256']
env = dict(os.environ, CARGO_BUILD_JOBS='1', TMPDIR=str(root/'target/tmp'), CARGO_TARGET_DIR=str(root/'target'))
base = ['cargo', 'test', '--locked', '-p', 'macros', '-p', 'prattail']
sources = ['prattail/src/wpda_transitions/lexical_fork.rs', 'macros/src/gen/runtime/wpda_codegen/prefix.rs', 'macros/tests/support/owned_engine_parity.rs', 'prattail/src/wpda_owned/engine.rs', 'prattail/src/wpda_transitions/prefix.rs', 'prattail/src/wpda_transitions/prefix_dispatch.rs', 'macros/src/gen/runtime/wpda_codegen/forks.rs', 'macros/src/gen/runtime/wpda_codegen/engine_impl.rs']


if args.gate:
    gate = json.loads((root/'formal/rocq/prattail_wpda_runtime/property-maps/LeadingCallRegressionGate.json').read_text())
    macro_targets = ['owned_engine_parity', 'prefix_opener_union', 'prefix_postfix_operand', 'cross_category_prefix_frame', 'cross_category_prefix_display']
    language_targets = [row['target'] for row in gate['generated_hosts'] if not row['target'].startswith('gen_rholang_')]
    language_targets += ['ranked_prefix_facade', 'recovery_accumulation']
    language_targets += [row['target'] for row in gate['additional_hosts'] if row['shard'] == 'languages']
    additional_targets = {row['target'] for row in gate['additional_hosts']}
    shards = {
        'focused': (['-p', 'macros', '-p', 'prattail', '--lib'], macro_targets),
        'languages': (['-p', 'languages', '--no-default-features', '--features', 'ambient,composition'], language_targets),
        'rholang': (['-p', 'languages', '--no-default-features', '--features', 'rholang'], ['gen_rholang_unit', 'gen_rholang_prop']),
        'dovetail': (['-p', 'languages', '--no-default-features', '--features', 'dovetail-codegen'], [row['target'] for row in gate['additional_hosts'] if row['shard'] == 'dovetail']),
        'ddl': (['-p', 'rholang-runtime', '-p', 'languages', '--no-default-features', '--features', 'rholang-runtime/rholang-runtime,rholang-runtime/source-oracle', '--lib'], ['rholang_tests', 'gen_rholang_unit', 'gen_rholang_prop']),
    }
    flags, targets = shards[args.shard]
    base = ['cargo', 'test', '--locked', *flags, *[arg for target in targets for arg in ['--test', target]]]
    changed = subprocess.check_output(['git', '-c', 'core.fsmonitor=false', 'ls-files', '-m', '-o', '--exclude-standard'], cwd=root, text=True).splitlines()
    sources = sorted(set(sources + [path for path in changed if (root/path).is_file() and '/evidence/' not in path]))

def executables(report):
    assert report['exit_code'] == 0
    for path, expected in report['sources'].items():
        assert digest(root/path) == expected, path
    log = out/report['log']
    assert digest(log) == report['log_sha256']
    paths = re.findall(r'^  Executable .+ \((.+)\)$', log.read_text(), re.M)
    assert len(paths) == (len(targets) + (2 if args.shard in ['focused', 'ddl'] else 0) if args.gate else 3), paths
    rows = {}
    for path in paths:
        executable = root/path
        name = executable.name
        if args.gate:
            key = name.rsplit('-', 1)[0]
            package = 'prattail' if key == 'mettail_prattail' else 'rholang-runtime' if key == 'mettail_rholang_runtime' else 'languages' if args.shard in ['languages', 'rholang', 'dovetail'] or key in ['mettail_languages', 'rholang_tests', 'gen_rholang_unit', 'gen_rholang_prop'] else 'macros'
            rows[key] = dict(path=path, sha256=digest(executable), cwd=str(root/package), shard=args.shard, cargo=base)
        else:
            key = 'owned-engine-parity' if name.startswith('owned_engine_parity-') else 'generated-route-property' if name.startswith('mettail_macros-') else 'lexical-route-property'
            rows[key] = dict(path=path, sha256=digest(executable), cwd=str(root/('prattail' if key == 'lexical-route-property' else 'macros')))
    assert len(rows) == len(paths)
    return rows

if args.stage == 'build':
    commands = [('shared-build', [*base, *([] if args.gate else ['--lib', '--test', 'owned_engine_parity']), '--no-run'], str(root), None)]
else:
    builds = [json.loads(path.read_text()) for path in sorted(out.glob('shared-build-attempt*.json'))]
    build = next(report for report in reversed(builds) if report['exit_code'] == 0)
    selected = executables(build)
    manifest = out/'executables.json'
    assert manifest.exists()
    assert json.loads(manifest.read_text()) == selected
    commands = []
    for name, row in selected.items():
        if not args.gate:
            filters = [''] if name == 'owned-engine-parity' else ['leading_routes_']
        elif name == 'mettail_macros':
            filters = ['ident_summary_baselines::', 'ident_recursive_oracle::', 'fallible_workers_preserve_outputs_and_stop_at_every_reached_callback', 'complete_owned_descriptor_artifact_', 'complete_descriptor_admission_and_cast_refusals_never_publish_artifacts', 'leading_routes_', 'cross_category_paren_dispatch_preserves_source_rules', 'paren_dispatch_includes_the_unified_nullary_bucket', 'paren_dispatch_retains_binder_and_nullary_routes_in_one_bucket', 'every_declared_collection_opener_shares_one_bucket_with_an_ordinary_rule', 'two_collections_with_one_opener_are_both_emitted', 'arbitrary_fixed_opener_spelling_cannot_shadow_a_second_collection', 'split_keyword_and_open_paren_retains_its_second_token_state', 'collection_open_collision_emits_fork_else_bare_consume_and_push']
        elif name == 'mettail_prattail':
            filters = ['leading_call_', 'leading_child_epsilon_', 'explicit_floor_tests::', 'test_canonical_gll_', 'kbest_invalid_leaf_handle_cannot_publish_provisional_results', 'kbest_protocol_fault_dominates_a_callback_without_result', 'complete_realization_keeps_weights_and_rejects_overflow_without_a_prefix', 'kbest_u4_on_stack_rule_cyclic_forest_terminates', 'kbest_shared_nullable_occurrences_keep_the_complete_cartesian_square', 'kbest_carrier_weight_byte_parity', 'kbest_ambiguous_intermediate_spine_fragment_entries', 'item4_', 'realization_failure_boundary_keeps_first_cause_without_publishing_a_prefix']
        elif args.shard == 'ddl' and name == 'mettail_languages':
            continue
        elif name == 'mettail_rholang_runtime':
            filters = ['practical_regex_ddl_drives_original_wpda_with_complete_owned_metadata', 'practical_regex_search_alt_concat_template_parses', 'restore_diagnostics_preserve_existing_codes_and_graph_membership', 'generated_versioned_completion_preserves_shell_usage_and_cancellation']
        elif name == 'rholang_tests':
            filters = ['bitnot_grouped_send_payload_preserves_declared_combinations', 'bitnot_nested_grouped_send_preserves_each_name_form', 'grouped_send_constructor_combinations_match_the_grammar']
        elif name in additional_targets:
            controls = {
                'class2_binder_with_collection_smoke': ['pred1', 'pred2', 'pred3', 'pred5', 'pred6'],
                'class2_multi_collection_smoke': ['pred1', 'pred2', 'pred3', 'pred4'],
                'class2_opt_collection_smoke': ['choosemaybe_parse_none_via_wpda', 'choosemaybe_parse_some_via_wpda'],
                'class2hashmapsmoke': ['pred1', 'pred2', 'pred3'],
                'class3_multi_collection_smoke': ['pred1', 'pred2', 'pred3', 'pred4'],
                'class3_opt_smoke': ['pred1', 'pred2', 'pred3', 'pred4'],
                'guardopt_smoke': ['guardopt_present_parses_predicate_in_group', 'guardopt_absent_parses_without_guard'],
                'guarded_rho_tests': ['guarded_input_', 'poutput_standalone_parses_at_prefix', 'quoted_parallel_output_name_parses_to_eoi', 'language_parse_term_'],
                'led_delegation_tests': ['test_p1_', 'test_p2_', 'test_e', 'test_num_level_'],
            }
            filters = ['unit_', 'roundtrip', 'parse_determinism', *controls.get(name, [])]
        elif name.endswith('_unit'):
            filters = ['unit_']
        elif name.endswith('_prop') and name != 'gen_fortran_model_prop':
            filters = ['roundtrip', 'parse_determinism']
        else:
            filters = ['']
        for selector in filters:
            case = name + ('-' + selector.replace('::', '_') if selector else '')
            commands.append((case, [str(root/row['path']), *([selector] if selector else []), '--test-threads=1'], row['cwd'], row))

if args.case:
    commands = [row for row in commands if row[0] == args.case]
    assert commands, args.case
failed = 0
for name, command, cwd, executable in commands:
    attempt = 1
    while (out/f'{name}-attempt{attempt}.log').exists() or (out/f'{name}-discovery-attempt{attempt}.log').exists():
        attempt += 1
    log = out/f'{name}-attempt{attempt}.log'
    source_hashes = {path:digest(root/path) for path in sources}
    revision = subprocess.check_output(['git', '-c', 'core.fsmonitor=false', 'rev-parse', 'HEAD'], cwd=root, text=True).strip()
    child_env = dict(env)
    runtime_environment = None
    discovered = []
    if executable:
        assert digest(root/executable['path']) == executable['sha256']
        libdir = subprocess.check_output(['rustc', '--print', 'target-libdir'], cwd=root, env=env, text=True).strip()
        toolchain = subprocess.check_output(['rustc', '-vV'], cwd=root, env=env, text=True)
        additions = [libdir, str((root/executable['path']).parent), str(root/'target/debug/deps')]
        child_env['LD_LIBRARY_PATH'] = os.pathsep.join(additions + ([env['LD_LIBRARY_PATH']] if env.get('LD_LIBRARY_PATH') else []))
        runtime_environment = dict(rustc=toolchain, library_path_additions=additions, library_path=child_env['LD_LIBRARY_PATH'])
        listing_command = [*command[:-1], '--list']
        listing = subprocess.run(listing_command, cwd=cwd, env=child_env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        listing_log = out/f'{name}-discovery-attempt{attempt}.log'
        listing_log.write_text(listing.stdout)
        discovered = re.findall(r'^(.+): test$', listing.stdout, re.M)
        listing_report = dict(command=listing_command, cwd=cwd, executable=executable, runtime_environment=runtime_environment, resource_policy=policy, exit_code=listing.returncode, tests=discovered, log=listing_log.name, log_sha256=digest(listing_log))
        listing_log.with_suffix('.json').write_text(json.dumps(listing_report, indent=2)+'\n')
        if listing.returncode or not discovered:
            print(json.dumps(listing_report), flush=True)
            failed = listing.returncode or 1
            continue
    started = time.monotonic()
    with log.open('w') as stream:
        result = subprocess.run(command, cwd=cwd, env=child_env, stdout=stream, stderr=subprocess.STDOUT)
    content = '\n'.join(line.rstrip() for line in log.read_text().splitlines()).rstrip()+'\n'
    log.write_text(content)
    tests = re.findall(r'^test (.+) \.\.\. ok$', content, re.M)
    source_unchanged = all(digest(root/path) == expected for path,expected in source_hashes.items())
    report = dict(revision=revision, source_unchanged=source_unchanged, resource_policy=policy, command=command, cwd=cwd, executable=executable, runtime_environment=runtime_environment, discovered=discovered, exit_code=result.returncode, seconds=round(time.monotonic()-started,3), tests=tests, summaries=re.findall(r'^test result: .*$', content, re.M), log=log.name, log_sha256=digest(log), sources=source_hashes)
    log.with_suffix('.json').write_text(json.dumps(report, indent=2)+'\n')
    if args.stage == 'build' and result.returncode == 0 and source_unchanged:
        (out/'executables.json').write_text(json.dumps(executables(report), indent=2)+'\n')
    print(json.dumps({key:value for key,value in report.items() if key not in ['sources', 'runtime_environment']}), flush=True)
    if result.returncode or not source_unchanged or (args.stage == 'tests' and set(tests) != set(discovered)):
        print(content[-6000:], flush=True)
        failed = result.returncode or 1
if failed:
    raise SystemExit(failed)
