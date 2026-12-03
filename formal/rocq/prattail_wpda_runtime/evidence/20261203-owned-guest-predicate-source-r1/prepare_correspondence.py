from pathlib import Path
import hashlib
import json

MTL = Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
OUT = Path(__file__).resolve().parent

def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()

def section(path, start, end):
    source = (MTL / path).read_text()
    first = source.index(start)
    last = source.index(end, first)
    text = source[first:last]
    return {'path': path, 'source_sha256': digest(source),
            'first_line': source[:first].count('\n') + 1,
            'section_sha256': digest(text), 'text': text}

runtime = 'runtime/src/flt_node.rs'
constructor = section(runtime, '    pub fn from_structural_parts(', '    /// Validate telescope identity')
validator = section(runtime, '    pub fn validate(&self)', '    pub fn hole(&self')
bounds = section(runtime, 'fn structural_bounds(', 'fn valid_identifier(')
identifier = section(runtime, 'fn valid_identifier(', 'impl BoundTerm<String> for FltNode')
projection = section('macros/src/gen/runtime/wpda_codegen/binder.rs',
                     'fn flt_node_from_guest_body(', '/// Stage 3.27d')
calls = ['get_or_create_var(&selector_name)',
         'structural_bounds(&open_src, &body_src, &holes, &pieces, &close_src)?',
         'let node = Self {', 'node.validate()?', 'Ok(node)']
positions = [constructor['text'].index(call) for call in calls]
assert positions == sorted(positions)
assert constructor['text'].count('get_or_create_var(') == 1
assert constructor['text'].count('structural_bounds(') == 1
assert constructor['text'].count('node.validate()') == 1
assert validator['text'].count('structural_bounds(') == 1
assert projection['text'].count('FltNode::from_structural_parts(') == 1
outer_fields = ['#gb.selector_name.clone()', '#gb.category.clone()', '#gb.open_src.clone()',
                '#gb.body_src.clone()', '#gb.holes.iter()', '#gb.pieces.iter()',
                '#gb.close_src.clone()', '#gb.position']
outer_positions = [projection['text'].index(field) for field in outer_fields]
assert outer_positions == sorted(outer_positions)
field_projection = [
    ['selector_name', '#gb.selector_name.clone()'],
    ['category', '#gb.category.clone()'],
    ['open_src', '#gb.open_src.clone()'],
    ['body_src', '#gb.body_src.clone()'],
    ['hole.id', 'id: mettail_runtime::FltHoleId(hole.id)'],
    ['hole.name', 'name: hole.name.clone()'],
    ['hole.category', 'category: hole.category.clone()'],
    ['hole.first_occurrence.start', 'start: hole.first_occurrence.start'],
    ['hole.first_occurrence.end', 'end: hole.first_occurrence.end'],
    ['piece.Text.text', 'text: text.clone()'],
    ['piece.Text.range.start', 'start: range.start'],
    ['piece.Text.range.end', 'end: range.end'],
    ['piece.Hole.id', 'id: mettail_runtime::FltHoleId(*id)'],
    ['piece.Hole.range.start', 'start: range.start'],
    ['piece.Hole.range.end', 'end: range.end'],
    ['close_src', '#gb.close_src.clone()'],
    ['position', '#gb.position'],
]
assert all(text in projection['text'] for _, text in field_projection)
result = {
    'status': 'original_source_checked_proposed_extraction_not_implemented',
    'constructor_calls_in_source_order': calls,
    'constructor_call_positions': positions,
    'interner_call_count': 1,
    'outer_bounds_call_count': 1,
    'validation_recomputes_bounds': True,
    'source_semantics': [
        'The interner call precedes the first fallible bounds call.',
        'The question-mark operators preserve the first error and stop later operations.',
        'Validation repeats the original bounds computation after its hole/piece checks.',
        'A failed constructor retains any original interner state change.',
        'The generated action performs one exact ordered capture projection before this constructor.',
    ],
    'checked_original_field_projection': field_projection,
    'outer_argument_order': outer_fields,
    'outer_argument_positions': outer_positions,
    'sections': [constructor, validator, bounds, identifier, projection],
    'required_draft_comparison': [
        'Move the same validation loops, checks, errors, and ordering to one worker.',
        'Keep both original bounds calls, including validation recomputation.',
        'Check FltNode borrowed projection against each old field access.',
        'Check GuestBodyData borrowed projection against each generated scalar conversion above.',
        'Compare complete actual FltNode results/errors and interner effects in the guest property.',
    ],
    'claim_limit': 'These source checks establish the original order only. No authored trace or abstract constructor premise proves future Rust call order.',
}
(OUT / 'source-correspondence.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({'source_order_checked': True, 'field_projections': len(field_projection),
                  'source_correspondence_sha256': digest((OUT / 'source-correspondence.json').read_text())}))
