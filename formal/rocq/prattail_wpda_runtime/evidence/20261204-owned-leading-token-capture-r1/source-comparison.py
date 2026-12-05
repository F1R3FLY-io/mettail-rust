from pathlib import Path
import difflib
import hashlib
import json

OUT = Path(__file__).parent
FILES = [
    'prattail/src/wpda_owned/engine.rs',
    'prattail/src/wpda_runtime.rs',
    'prattail/src/wpda_transitions/lexical_fork.rs',
]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def section(text, start, end):
    at = text.index(start)
    return text[at:text.index(end, at)]


def patch(before, after, path):
    diff = ''.join(difflib.unified_diff(
        before.splitlines(True), after.splitlines(True),
        fromfile='a/' + path, tofile='b/' + path,
    ))
    return 'diff --git a/' + path + ' b/' + path + '\n' + diff if diff else ''


comparisons = []
files = []
for kind, folder, patch_name in [
    ('base', 'base-rust', 'capture-only.patch'),
    ('integration', 'rust', 'integration.patch'),
]:
    patches = []
    for path in FILES:
        before = (OUT / 'inputs' / kind / path).read_text()
        after = (OUT / folder / path).read_text()
        diff = patch(before, after, path)
        assert not any(line.startswith('+') and '//' in line for line in diff.splitlines())
        patches.append(diff)
        files.append({'path': path, 'view': kind, 'input_sha256': sha(before.encode()),
                      'output_sha256': sha(after.encode())})
        if path.endswith('engine.rs'):
            a = section(before, '    fn primary_dispatch(', '    fn prefix_route(')
            b = section(after, '    fn primary_dispatch(', '    fn prefix_route(')
            assert a == b
            comparisons.append({'view': kind, 'scope': 'primary dispatch and intervening methods',
                                'unchanged': True, 'sha256': sha(a.encode())})
        if path.endswith('lexical_fork.rs'):
            old = '''                    crate::wpda_runtime::LexAltRuleKind::LeadingTokenKindCapture {
                        body_src_idx,
                        kind_name,
                    } => {
'''
            new = '''                    capture @ (crate::wpda_runtime::LexAltRuleKind::LeadingTokenKindCapture {
                        ..
                    }
                    | crate::wpda_runtime::LexAltRuleKind::OwnedLeadingTokenKindCapture { .. }) => {
                        let (body_src_idx, kind_name) = match &capture {
                            crate::wpda_runtime::LexAltRuleKind::LeadingTokenKindCapture {
                                body_src_idx,
                                kind_name,
                            } => (*body_src_idx, *kind_name),
                            crate::wpda_runtime::LexAltRuleKind::OwnedLeadingTokenKindCapture {
                                body_src_idx,
                                kind_name,
                            } => (*body_src_idx, kind_name.as_str()),
                            _ => unreachable!(),
                        };
'''
            assert after.count(new) == 2
            assert after.replace(new, old) == before
            for name, start, end in [
                ('primary', '                        let sym =\n                            StackSymbolV2::rule_at(primary_src, info.rule_idx, 1u8, Some(*cur_bp));', '                    // Other variants are InfixLoop-site only;'),
                ('secondary', '                        let alt_next_pos = tokens.next_pos(*pos, sec_idx + 1).unwrap_or(*pos + 1);\n                        let sym =\n                            StackSymbolV2::rule_at(primary_src, info.rule_idx, 1u8, Some(*cur_bp));', '                    _ => {},'),
            ]:
                old_at = before.index(old) if name == 'primary' else before.rindex(old)
                new_at = after.index(new) if name == 'primary' else after.rindex(new)
                a = section(before[old_at:], start, end)
                b = section(after[new_at:], start, end)
                assert a == b
                comparisons.append({'view': kind, 'scope': name + ' capture body',
                                    'unchanged': True, 'sha256': sha(a.encode())})
            comparisons.append({'view': kind, 'scope': 'complete lexical file after removal of the two metadata projections',
                                'unchanged': True, 'sha256': sha(before.encode())})
    (OUT / patch_name).write_text(''.join(patches))

for path in FILES[1:]:
    assert (OUT / 'base-rust' / path).read_bytes() == (OUT / 'rust' / path).read_bytes()

(OUT / 'source-comparison.json').write_text(json.dumps({
    'task': 14802, 'prior_gate': 32116, 'status': 'pass',
    'checks': comparisons, 'inputs_and_outputs': files,
    'scope': 'Literal source correspondence only. This is not a Rust build or a new formal proof.',
    'checker_sha256': sha(Path(__file__).read_bytes()),
}, indent=2) + '\n')
(OUT / 'production-manifest.json').write_text(json.dumps({
    'task': 14802, 'status': 'draft-ready-validation-pending',
    'base_commit': '43069b5099ae94696c29ae46dc252f6cab838112',
    'files': files,
    'patches': [{'path': name, 'sha256': sha((OUT / name).read_bytes())}
                for name in ['capture-only.patch', 'integration.patch']],
    'source_comparison_sha256': sha((OUT / 'source-comparison.json').read_bytes()),
    'rust_tests': 'not-run', 'new_proof': 'none',
}, indent=2) + '\n')
for name in ['capture-only.patch', 'integration.patch', 'source-comparison.json', 'production-manifest.json']:
    print(name, sha((OUT / name).read_bytes()))
