from pathlib import Path
import hashlib
import json
import re

root = Path(__file__).resolve().parent
repo = Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
name = 'RewriteStoredFunctionSafety'
source = root / (name + '.v')
text = source.read_text()
matches = list(re.finditer(r'^\s*(Lemma|Theorem|Corollary|Example)\s+(\w+)\s*:\s*(.*?)\.\s*Proof\.', text, re.M | re.S))
assert len(matches) == len(re.findall(r'^\s*(?:Lemma|Theorem|Corollary|Example)\s+', text, re.M))

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

groups = {
    'storage': (12363, [12365, 12366], 'Generate ordinary and evidence-valued function fields with exact parameter ordinals, physical positions, registered function sorts, retained handles, and captured frames. Repeated extraction must retain the same source observation. Reject wrong field sorts. A wrapper does not select its field automatically.'),
    'application': (12365, [12363, 12366], 'Exercise actual Lam/Apply and MLam/MApply selection, including empty and multiple binder rosters, argument order, captured outer values, exact domain/codomain descriptors, and matching modes. Reuse scope instantiation and shift operations. Preserve None in typed reports and unreduced Apply/MApply in normalization on failure. Vary source positions and binder identities. Keep the unary typing theorem separate from general call observations.'),
    'evidence': (12366, [12351, 12357, 12359, 12365], 'Execute identity, Fst, and Scope using the same actual stored function, call, returned handle, and complete evidence. Identity retains its admitted operand. Fst and Scope retain the exact compiled family, child, parent endpoint rows, and assembled parent witness. Revalidate the returned complete evidence through the existing registration, source, layout, endpoint, and support checks. Reject a different returned witness or omitted dependency.'),
    'guards': (12366, [12351, 12359], 'Generate exact located guard receipts with their actual activation and environment. Reuse unchanged truth only in that context. Revalidate changed environments. Include changed environments that pass and those that fail. A false located guard refuses the complete returned witness. Equal payload bytes do not identify the guard context.')
}
classification = {
    'a_returned_witness_retains_each_guards_actual_environment': 'guards',
    'a_false_located_guard_refuses_the_complete_returned_witness': 'guards',
    'the_constructed_parent_validates_its_actual_selected_transition': 'evidence',
    'fst_and_scope_results_retain_the_actual_child_and_both_endpoints': 'evidence',
    'changed_private_environments_can_both_pass_their_actual_guard_checks': 'guards',
    'unchanged_guard_context_keeps_its_receipt_but_a_false_changed_context_refuses': 'guards',
    'the_extracted_scope_is_the_actual_stored_semantic_argument': 'storage',
    'a_stored_call_retains_the_complete_argument_order_and_result_occurrence': 'application',
    'a_wrapper_value_does_not_select_its_stored_function_automatically': 'storage',
    'a_refused_scope_call_has_no_successful_stored_return': 'application',
    'a_different_parameter_sort_cannot_supply_the_selected_function': 'storage',
    'mismatched_scope_and_application_modes_cannot_supply_a_stored_call': 'application',
    'the_actual_stored_result_is_the_existing_roster_replacement': 'application',
    'the_actual_unary_return_preserves_the_function_codomain_and_captured_scope': 'application',
    'the_identity_call_returns_the_same_admitted_argument_evidence': 'evidence',
    'returned_context_evidence_is_the_same_assembled_parent': 'evidence',
    'the_actual_returned_handle_retains_its_named_evidence_and_valid_witness': 'evidence',
    'false_result_guards_cannot_pass_the_returned_evidence_facts': 'guards'
}
assert set(classification) == {m[2] for m in matches}

def mapped(row, group):
    owner, related, behavior = groups[group]
    paths = ['rholang-runtime/src/language_install/tests', 'dovetail-runtime/tests', 'macros/tests']
    return {**row, 'property_group': group, 'owner_task_id': owner, 'related_owner_task_ids': related,
        'origin_task_id': 12333, 'behavior_contract': behavior, 'planned_property_locations': paths,
        'implementation_property_status': 'planned', 'test_functions': []}

rows = [mapped(dict(kind=m[1], name=m[2], statement=m[3], line=text[:m.start()].count('\n') + 1), classification[m[2]]) for m in matches]
reuse = [
    ('RewriteConstructorArguments', 'every_associated_storage_occurrence_has_the_declared_argument_value', 'storage'),
    ('RewriteConstructorArguments', 'repeated_storage_occurrences_cannot_disagree', 'storage'),
    ('RewriteFunctionFieldControls', 'source_identity_uses_its_declared_semantic_domain', 'storage'),
    ('RewriteFunctionFieldControls', 'stored_unary_application_retains_both_complete_fields', 'application'),
    ('RewriteFunctionFieldControls', 'stored_multiple_application_retains_the_complete_argument_vector', 'application'),
    ('RewriteRosterInstantiation', 'every_admitted_result_equals_the_existing_fold', 'application'),
    ('RewriteRosterInstantiation', 'roster_instantiation_has_a_unique_result', 'application'),
    ('RewriteRosterInstantiation', 'admitted_application_checks_the_complete_roster', 'application'),
    ('RewriteRosterInstantiation', 'any_failed_leaf_prevents_a_partial_result', 'application'),
    ('TypedRewriteContext', 'registered_nominal_beta_preserves_the_declared_codomain', 'application'),
    ('TypedRewriteContext', 'checked_substitution_preserves_type_and_dependency_allowance', 'application'),
    ('RewriteEvidenceSupport', 'a_located_path_derives_validity_from_the_same_root', 'guards'),
    ('RewriteEvidenceSupport', 'complete_support_covers_every_value_and_guard_observation', 'evidence'),
    ('RewriteEvidenceSupport', 'equal_guard_bytes_do_not_allow_the_first_private_context_at_the_second_path', 'guards'),
    ('RewriteEvidence', 'a_guard_receipt_requires_truth_in_its_exact_environment', 'guards'),
    ('RewriteScopedFamilyEvidence', 'actual_open_control_rows_execute_and_preserve_parent_types', 'evidence'),
    ('RewriteScopedFamilyEvidence', 'selected_endpoint_rows_keep_one_child_occurrence', 'evidence'),
    ('RewriteScopedFamilyEvidence', 'joined_endpoint_dependencies_obey_the_same_complete_child_allowance', 'evidence')
]
reused = []
for module, theorem, group in reuse:
    path = repo / 'formal/rocq/rewrite_extension/theories' / (module + '.v')
    assert re.search(r'^(?:Lemma|Theorem|Example)\s+' + re.escape(theorem) + r'\s*:', path.read_text(), re.M), theorem
    reused.append(mapped(dict(module='IntegratedRewrite.' + module, name=theorem,
        source_storage='package', source='theories/' + module + '.v', source_sha256=digest(path)), group))
observations = [
    ('macros/src/gen/types/enums.rs', 'The generator already provides Lam, MLam, Apply, and MApply variants. The ordinary simple Arrow field still falls back to Any. Task12363 owns its exact typed-storage repair.'),
    ('macros/src/gen/runtime/dovetail_report/reconstruct.rs', 'Existing typed reconstruction and category take operations retain value carriers. Task12363 must preserve the exact function field and sort through this path.'),
    ('macros/src/gen/runtime/dovetail_report/semantic_adapter.rs', 'Existing field metadata and projection machinery remain authoritative. Function sort identity must not be inferred solely from a carrier category.'),
    ('macros/src/gen/runtime/dovetail_report/typed_report.rs', 'The existing scope call checks multiple arity and calls instantiate_scope with the complete ordered argument vector. Substitution failure returns None.'),
    ('macros/src/gen/term_ops/subst.rs', 'The existing generated scope instantiation and binder operations supply substitution. P07 already relates their roster behavior to replacement.'),
    ('macros/src/gen/term_ops/normalize.rs', 'The existing beta assembly selects matching Lam/MLam branches. Multiple application checks exact arity. Failure retains Apply or MApply.'),
    ('dovetail-runtime/src/semantic_transition_kernel.rs', 'Task12365 connects installed selection to the existing scope execution. Substitution signature validation alone is not application execution.'),
    ('rholang-runtime/src/installed_flt.rs', 'The installed path must retain actual source and returned-handle observations. P14 does not claim that this integration is implemented.')
]
contract = dict(alias='P14', task_id=12333, module='IntegratedRewrite.' + name,
    source='theories/' + name + '.v', source_sha256=digest(source), declaration_count=len(rows),
    invariants=rows, reused_invariants=reused,
    source_observations=[dict(path=p, sha256=digest(repo / p), observation=o) for p, o in observations],
    source_refinement_limits=[
        'StoredCallAt joins actual source and call observations. It is not an additional runtime admission algorithm.',
        'The caller retains the original typed field/readback facts and exact source sort context. General multiple scopes use the full typed field codec. The common RegisteredTyped fragment is unary and is not a new multi-binder filter.',
        'The original E2 ValueReadbackAt and EvidenceSupportAt proofs remain required for the SAME values, complete guard roster, observer, arena, root, source, and dependency names. ChildSupportFacts alone does not establish complete guard coverage.',
        'The returned complete witness root and a quotation root inside a containing witness are distinct coordinates. No equality between those roots is asserted.',
        'Identity constructs slot-zero instantiation and reuses one admitted operand. Actual same-handle return is an explicit call observation, not a consequence of observed-value equality.',
        'Fst and Scope specialize the same CompiledFamilyRowsAt, parent endpoint coordinates, and child rows. Parent validity is constructed from the actual transition before returned operand admission. Full E2 producer facts remain conditional caller evidence.',
        'Returned evidence must name that SAME assembled parent. The ordinary result row observes an evidence value, while parent endpoint rows observe process values.',
        'Task12365 still owns installed call selection and result readback. Tasks12363 and12366 own storage and transformer composition. The integrated gate and four frontend correspondences precede extension Rust.'
    ], implementation_property_status='planned', integrated_gate_passed=False, extension_rust_changed=False,
    proof_source=dict(module='IntegratedRewrite.' + name, stage_path='proof/' + name + '.v', sha256=digest(source),
        role='component', storage='package', path='theories/' + name + '.v'))
(root / (name + '.json')).write_text(json.dumps(contract, indent=2) + '\n')
print(json.dumps({'declarations': len(rows), 'reused_invariants': len(reused), 'source_sha256': digest(source)}))
