from pathlib import Path
import hashlib
import json
import re

root = Path(__file__).resolve().parent
repo = Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
source = root / 'RewriteScopedFamilyEvidence.v'
text = source.read_text()
matches = list(re.finditer(r'^\s*(Lemma|Theorem|Corollary|Example)\s+(\w+)\s*:\s*(.*?)\.\s*Proof\.', text, re.M | re.S))
assert len(matches) == len(re.findall(r'^\s*(?:Lemma|Theorem|Corollary|Example)\s+', text, re.M))

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

groups = {
    'coordinates': (12354, [12355, 12356], 'Generate named family requests with distinct declaration ordinals, original context indices, normalized names, compiler slots, top-level premise positions, and flat Transition IDs. Preserve every exact lookup and named graph independently of its endpoint sort. Vary pre-existing premise counts and reject mismatched source observations.'),
    'occurrence': (12357, [12354, 12355, 12356], 'Select the actual child transition witness and its two endpoint rows at the same parent-relative path, fields 3 and 6, entry zero. Retain exact graph registration, source execution, scope, sort, and observed values. Reject unrelated child witnesses and equal values from different occurrences.'),
    'normalization': (12357, [12355, 12356], 'For the same admitted child rows, execute the existing family normalization at the actual extracted occurrence. Generate application, lambda, name-scope, and nested-binder shapes. Preserve sibling terms, fresh endpoint names, and existing parent types. Keep failed normalization outside admitted execution. The source caller must supply original complete E2 row and child admission.'),
    'support': (12359, [12354, 12357], 'Generate complete child value and guard rosters under one fixed admitted source and atom observer. Retain original EvidenceSupportAt. Join parent-relative and child-relative endpoint rows by retained handle, physical witness root, quote root, and observed value without equating their paths. Require all child dependencies within the ambient and actual argument allowance. Reject unknown support, omitted actual guards, and escaped dependencies. Atom typing alone does not establish closed support.'),
    'typing': (12357, [12354, 12355, 12356], 'Generate checked contexts and exact observed open endpoints with Proc and Name binders. Preserve the existing TypedValue and TypedContext premises and parent result type. Include nontrivial bound-name and two-binder endpoints. Do not replace these premises with RegisteredTyped or infer a general value conversion.'),
    'roles': (12349, [12354], 'Preserve the existing separation between ordinary values and context families. Classify the actual binding role before family checking. Do not admit a family through an ordinary value path or execute a failed family normalization as a fallback.')
}

classification = {
    'selected_endpoint_rows_keep_one_child_occurrence': 'occurrence',
    'a_different_occurrence_cannot_replace_a_selected_endpoint': 'occurrence',
    'selected_endpoint_rows_retain_the_exact_request_scope_and_sort': 'occurrence',
    'an_actual_selected_transition_retains_the_valid_child': 'occurrence',
    'an_actual_selected_transition_retains_the_exact_child_path': 'occurrence',
    'selected_child_observations_use_the_existing_family_normalization': 'normalization',
    'selected_child_observations_preserve_the_existing_parent_types': 'typing',
    'joined_endpoint_dependencies_obey_the_same_complete_child_allowance': 'support',
    'an_unknown_child_value_cannot_supply_the_support_projection': 'support',
    'an_unknown_child_guard_cannot_supply_the_support_projection': 'support',
    'controls_select_the_actual_authored_occurrence': 'normalization',
    'controls_have_the_declared_parent_type': 'typing',
    'control_endpoints_have_their_actual_lexical_types': 'typing',
    'a_missing_introduced_argument_is_refused': 'support',
    'an_escaped_argument_is_refused': 'support',
    'open_control_support_uses_the_actual_binder_identities': 'support',
    'source_coordinates_retain_their_exact_lookup_joins': 'coordinates',
    'checked_source_request_cannot_escape_its_lexical_arguments': 'support',
    'compiled_family_rows_keep_the_exact_named_child': 'occurrence',
    'another_child_cannot_replace_the_selected_family_occurrence': 'occurrence',
    'selected_family_support_preserves_the_actual_argument_allowance': 'support',
    'an_escaped_child_dependency_refuses_selected_family_support': 'support',
    'selected_compiled_family_executes_in_the_exact_authored_focus': 'normalization',
    'selected_family_controls_execute_with_unchanged_siblings': 'normalization',
    'actual_open_control_rows_execute_and_preserve_parent_types': 'typing',
    'failed_family_normalization_cannot_supply_an_admitted_result': 'normalization'
}
assert set(classification) == {m[2] for m in matches}

def mapped(row, group):
    owner, related, behavior = groups[group]
    locations = ['grammar-core/src/rewrite_family.rs', 'languages/tests']
    if group in {'coordinates', 'normalization', 'typing'}:
        locations += ['ast/src/rewrite_family.rs', 'mettail-elab/src/theory_compile/rewrite_family.rs']
    if group in {'occurrence', 'support'}:
        locations += ['dovetail-runtime/src/semantic_transition_kernel.rs']
    return {**row, 'property_group': group, 'owner_task_id': owner,
        'related_owner_task_ids': related, 'origin_task_id': 12331,
        'behavior_contract': behavior, 'planned_property_locations': locations,
        'implementation_property_status': 'planned', 'test_functions': []}

rows = [mapped(dict(kind=m[1], name=m[2], statement=m[3], line=text[:m.start()].count('\n') + 1),
    classification[m[2]]) for m in matches]
reuse = [
    ('RewriteFamilyNormalization', 'explicit_family_step_iff_existing_premise', 'normalization'),
    ('RewriteFamilyNormalization', 'checked_family_execution_preserves_parent_types', 'typing'),
    ('RewriteFamilyNormalization', 'checked_family_matching_and_reconstruction_are_equivalent', 'normalization'),
    ('RewriteFamilyNormalization', 'accepted_family_has_no_escaped_argument', 'support'),
    ('RewriteFamilyBoundary', 'normalization_preserves_existing_rule_data', 'coordinates'),
    ('RewriteFamilyBoundary', 'failed_normalization_keeps_the_entire_rule_store', 'normalization'),
    ('RewriteFamilyNames', 'resolved_slot_contains_the_requested_name', 'coordinates'),
    ('RewriteFamilyFocus', 'each_collected_occurrence_has_its_recorded_path_and_scope', 'occurrence'),
    ('RewriteFamilyFocus', 'focused_family_uses_the_existing_single_hole_context', 'normalization'),
    ('RewriteFamilyFocus', 'updating_a_unique_family_is_single_hole_plugging', 'normalization'),
    ('RewriteFamilyContext', 'family_shapes_are_disjoint_from_ordinary_types', 'roles'),
    ('RewriteEvidenceSupport', 'one_witness_path_determines_one_context_and_view', 'occurrence'),
    ('RewriteEvidenceSupport', 'complete_support_covers_every_value_and_guard_observation', 'support'),
    ('RewriteEvidenceSupport', 'a_reached_guard_cannot_be_omitted_from_complete_support', 'support'),
    ('TypedRewriteContext', 'support_membership_matches_independent_free_dependency', 'support'),
    ('TypedRewriteContext', 'dependency_allowance_check_is_exact', 'support'),
    ('RewriteSourceBoundTyping', 'the_actual_variable_producer_types_a_body_under_its_two_exact_frames', 'typing'),
    ('RewriteSourceBoundTyping', 'the_actual_unary_scope_and_variable_body_compose_at_the_declared_function_sort', 'typing'),
    ('RewriteFunctionFieldControls', 'source_identity_uses_its_declared_semantic_domain', 'typing'),
    ('RewriteFunctionFieldControls', 'ordinary_and_nested_identities_have_complete_source_witnesses', 'typing')
]
reused = []
for module, name, group in reuse:
    package_path = repo / 'formal/rocq/rewrite_extension/theories' / (module + '.v')
    package = package_path.exists()
    path = package_path if package else repo / 'formal/rocq/rewrite_family/theories' / (module + '.v')
    assert re.search(r'^(?:Lemma|Theorem|Example)\s+' + re.escape(name) + r'\s*:', path.read_text(), re.M), name
    reused.append(mapped(dict(module='IntegratedRewrite.' + module, name=name,
        source_storage='package' if package else 'repository',
        source='theories/' + module + '.v' if package else str(path.relative_to(repo)),
        source_sha256=digest(path)), group))
observations = [
    ('grammar-core/src/rewrite_family.rs', 'The existing family planner emits normalized families in declaration order and retains original context indices. Task12354 must retain the exact named graph and checked argument evidence.'),
    ('ast/src/rewrite_family.rs', 'Macro normalization reads the original context declaration, appends the generated source parameter, and appends congruence. Task12355 must preserve the same checked family observation.'),
    ('mettail-elab/src/theory_compile/rewrite_family.rs', 'Canonical lowering retains the original family context and appends the normalized parameter and premise. Task12356 must preserve the exact authored selection.'),
    ('mettail-elab/src/theory_compile.rs', 'Existing Transition compilation resolves source names through variable_ids, creates a fresh target slot, and emits a flat instruction referenced by premise_roots. These coordinates are distinct.'),
    ('dovetail-runtime/src/semantic_transition_kernel.rs', 'The existing transition and evidence paths remain the execution mechanism. Tasks12357 and12359 must preserve exact child evidence, scope, endpoint observations, and complete dependency allowance.')
]
contract = dict(alias='P12', task_id=12331, module='IntegratedRewrite.RewriteScopedFamilyEvidence',
    source='theories/RewriteScopedFamilyEvidence.v', source_sha256=digest(source),
    declaration_count=len(rows), invariants=rows, reused_invariants=reused,
    source_observations=[dict(path=path, sha256=digest(repo / path), observation=observation)
        for path, observation in observations],
    source_refinement_limits=[
        'SourceRequestAt is a join over fixed existing source observations, not another compiler or plan representation.',
        'The caller retains original ValueReadbackAt for the SAME parent-relative endpoint rows and EvidenceSupportAt for the SAME child, complete rosters, dependency names, physical arena/root, source, and observer.',
        'ChildSupportFacts is a projection of E2 conclusions. It does not independently establish guard roster completeness.',
        'Parent-relative and child-relative endpoint rows have different paths. Their retained handle, physical root, quote root, and observed value joins are explicit. Handle equality alone does not imply observed-value equality.',
        'The existing TypedValue and TypedContext premises remain distinct from registered evidence typing. No general conversion is asserted.',
        'Finite controls construct actual open lexical endpoint forms and specialize existing family execution conditionally on complete source admission. They do not construct an independent compiler/loader/E2 fixture.',
        'The finite UseName constructor belongs only to the example signature. Explicit atom support calculations require the observer premise, not merely atom typing.',
        'Implementation properties remain assigned to12349,12354,12355,12356,12357,12359. The integrated gate and four frontend correspondences precede extension Rust.'
    ],
    implementation_property_status='planned', integrated_gate_passed=False, extension_rust_changed=False,
    proof_source=dict(module='IntegratedRewrite.RewriteScopedFamilyEvidence', stage_path='proof/RewriteScopedFamilyEvidence.v',
        sha256=digest(source), role='component', storage='package', path='theories/RewriteScopedFamilyEvidence.v'))
(root / 'RewriteScopedFamilyEvidence.json').write_text(json.dumps(contract, indent=2) + '\n')
print(json.dumps({'declarations': len(rows), 'reused_invariants': len(reused), 'source_sha256': digest(source)}))
