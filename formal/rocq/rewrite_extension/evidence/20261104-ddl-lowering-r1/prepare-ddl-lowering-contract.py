from pathlib import Path
import hashlib
import json
import re

root = Path(__file__).resolve().parent
repo = Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
name = 'RewriteDdlLoweringTransport'
source = root / (name + '.v')
source_text = source.read_text()
matches = list(re.finditer(r'^(Lemma|Theorem|Corollary|Example)\s+(\w+)\s*:\s*(.*?)\.\s*Proof\.', source_text, re.M | re.S))
assert len(matches) == len(re.findall(r'^(?:Lemma|Theorem|Corollary|Example)\s+', source_text, re.M))

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

groups = {
    'types': 'Generate all nine recursive type forms through the existing generated grammar and structural emitter. Read each finished raw value through the matching wire branch with one fixed identifier observer. Preserve exact tags, arities, proper list termination, complete nested children, and binary child order. Compare the actual readback with shared common admission. Reject malformed arities, substituted tags, swapped children, and nested legacy tags. Preserve the four old shallow encodings.',
    'bindings': 'Generate ordinary fields and binder fields with complete recursive types. Preserve original AST occurrence and actual operation position. Keep the exact four-field legacy category-arrow binder. Use the planned binder-typed branch for other complete types. Check both emitter and decoder, then retain existing semantic binder admission. Do not infer valid binder semantics from grammar transport.',
    'graphs': 'Generate named and unnamed graph builders at their original source positions. Preserve the exact base, name, endpoint, full rule roster, order, and repeated occurrences. Check the matching existing builder decoder. Preserve the old unnamed branch and outer build wrapper. Do not resolve aliases, select Proc, create registrations, or assign implicit graph membership during structural lowering.',
    'equations': 'Generate typed and untyped equations, named empty contexts, full recursive context entries, freshness clauses, and both endpoints. Retain the original AST occurrence and actual finishing position. Preserve the complete source-ordered rosters through the matching decoder. Distinguish absent context from a named empty context. Reuse F04G valid source readings and existing semantic admission.',
    'carriers': 'Run identical valid structural plans through Par and ConstructedValue. Compare erased successful values, exact text payloads, ordered children, proper closed lists, and closed metadata. Retain actual constructor receipts using existing laws. Exercise prefix-preserving suffix assembly and insufficient suffix refusal. Resource traces and annotations need not be equal.',
    'slots': 'Generate exact process_jobs rosters and process operations from one observed plan. Retain each original source occurrence, operation position, and single-use process index. Preserve order and multiplicity, including equal-valued occurrences. Refuse missing, repeated, and unused process slots. Reuse existing bounded inventory and cleanup accounting.',
    'publication': 'Connect the final call to the last operation of the same plan, its exact after-stack, and remaining slots. Publish exactly the node produced by that operation only with complete slot consumption and one root value. Generate malformed root counts and unused slots. Retain exact mettail-ddl-ast/2, module/theory, build, sequence, old equation, and old rewrite framing.',
    'resources': 'Inject refusal and cancellation at actual reservation cuts in the existing lowering, child preparation, and finishing calls. Include successful earlier children followed by later failure. Publish no partial result, preserve paid charges, and retain existing cleanup coverage. Exercise checked size overflow and overdraw. Do not require rollback, refunded charges, or equal carrier resource traces.',
    'depth': 'Observe the existing wire decoder traversal for the same finished raw type. Generate nested valid types at the limit and one beyond it. Keep separate DDL and canonical-data budgets. Retain exact limit256 acceptance and257 refusal where those limits are configured. Framing charges must not reduce semantic depth. Do not add a depth restriction to DdlLowerPlan.'
}

def classify(declaration):
    if any(word in declaration for word in ['depth', 'readback_composes']):
        return 'depth'
    if any(word in declaration for word in ['cancel', 'paid_operation', 'child_failure', 'later_failure']):
        return 'resources'
    if any(word in declaration for word in ['publication', 'terminal', 'finished_node']):
        return 'publication'
    if any(word in declaration for word in ['slot', 'process', 'source_child_positions']):
        return 'slots'
    if any(word in declaration for word in ['carrier', 'native_node', 'ordered_children']):
        return 'carriers'
    if any(word in declaration for word in ['graph', 'rule_roster']):
        return 'graphs'
    if any(word in declaration for word in ['equation', 'context_occurrences', 'context_decoder']):
        return 'equations'
    if any(word in declaration for word in ['binding', 'binder']):
        return 'bindings'
    return 'types'

locations = ['rholang-runtime/src/ddl_ast/context_tests.rs',
    'rholang-runtime/src/ddl_ast/admission_tests.rs',
    'rholang-runtime/src/ddl_ast/carrier_tests.rs',
    'rholang-runtime/src/ddl_ast/receipt_tests.rs', 'mettail-elab/src/wire.rs']
for path in locations:
    assert (repo / path).is_file()

def mapped(row, group):
    return {**row, 'property_group': group, 'owner_task_id': 12347,
        'related_owner_task_ids': [12344, 12346, 12356], 'origin_task_id': 12339,
        'behavior_contract': groups[group], 'planned_property_locations': locations,
        'implementation_property_status': 'planned', 'test_functions': []}

rows = [mapped(dict(kind=m[1], name=m[2], statement=m[3],
    line=source_text[:m.start()].count('\n') + 1), classify(m[2])) for m in matches]
reuse = {
    'IntegratedRewrite.RewriteContextWireProjection': {
        'types': ['canonical_type_wire_preserves_complete_values', 'legacy_context_wire_encodings_are_unchanged',
            'selected_context_wire_decodes_to_the_original_type', 'extended_context_children_are_canonical_and_ordered',
            'legacy_tags_cannot_be_nested_as_canonical_types', 'context_wire_preserves_admission_and_refusal']},
    'IntegratedRewrite.RewriteDdlGrammarExtension': {
        'types': ['type_readings_preserve_exact_keyword_and_ordered_children'],
        'bindings': ['full_recursive_types_remain_available_in_both_binding_forms'],
        'graphs': ['graph_reading_retains_every_mandatory_field', 'graph_rule_occurrences_retain_order_and_duplicates'],
        'equations': ['equation_readings_preserve_context_freshness_and_both_endpoints',
            'empty_explicit_freshness_cannot_replace_the_direct_branch']},
    'IntegratedRewrite.RewriteCanonicalExtensionTransport': {
        'types': ['complete_canonical_type_transport_uses_the_same_common_expansion'],
        'publication': ['completed_canonical_transport_retains_the_source_derived_registration_table_and_complete_rosters']},
    'RhoBridge.DdlFinishErasure': {
        'carriers': ['push_erases_exactly', 'assemble_suffix_erases_exactly', 'text_constructor_erases_exactly'],
        'slots': ['take_slot_erases_exactly']},
    'RhoBridge.RequiredVecBindingReservation': {
        'slots': ['result_push_preserves_ordered_inventory', 'completed_result_prefix_is_exact',
            'result_inventory_preserves_occurrence_counts', 'prepared_slots_return_exact_supplied_sequence',
            'reverse_push_then_lifo_preserves_sequence'],
        'resources': ['ordered_prefix_bounds_partial_cleanup', 'partial_vec_flat_cleanup_is_covered']},
    'RhoBridge.RholangDeepConstructionSize': {
        'carriers': ['native_constructor_erasure_keeps_ordered_children', 'native_constructor_receipt_is_exact']},
    'RhoBridge.RholangTargetConstruction': {'carriers': ['ddl_policy_retains_children_not_union']},
    'RhoBridge.RholangPreparationReservation': {
        'resources': ['preparation_success_is_the_same_paid_operation', 'preparation_cancel_has_no_result',
            'preparation_word_overflow_has_no_result', 'preparation_overdraw_has_no_result',
            'preparation_callback_failure_keeps_the_charge', 'later_overdraw_retains_prior_charges',
            'paid_suffix_preserves_existing_suffix_law']},
    'RuntimeGrammar.WireAdmission': {'depth': ['iterative_depth_admission_is_sound',
        'exact_section_depth_limits_are_not_reduced_by_framing']}
}
source_roots = {'RhoBridge': 'formal/rocq/rho_bridge/theories',
    'RuntimeGrammar': 'formal/rocq/runtime_grammar/theories'}
reused = []
for module, classified in reuse.items():
    namespace, leaf = module.split('.')
    path = repo / 'formal/rocq/rewrite_extension/theories' / (leaf + '.v')
    package_source = namespace == 'IntegratedRewrite' and path.exists()
    if not package_source:
        path = repo / source_roots.get(namespace, 'formal/rocq/rewrite_family/theories') / (leaf + '.v')
    for group, declarations in classified.items():
        for declaration in declarations:
            assert re.search(r'^(?:Lemma|Theorem|Example)\s+' + re.escape(declaration) + r'\s*:', path.read_text(), re.M)
            reused.append(mapped(dict(module=module, name=declaration,
                source_storage='package' if package_source else 'repository',
                source='theories/' + leaf + '.v' if package_source else str(path.relative_to(repo)),
                source_sha256=digest(path)), group))

observations = [
    ('rholang-runtime/src/ddl_ast.rs', 'try_build retains the iterative Task/FinishNode plan, reverse child scheduling, exact process_jobs roster, and existing outer framing. try_finish_with retains text, single-use slots, suffix assembly, closed lists, and final consumption. The three extension branch families and matching wire arms remain to implement.'),
    ('rholang-runtime/src/ddl_ast/admission.rs', 'Existing reservation calls precharge branch expansion, borrowed rosters, task/operation storage, constructors, and normal cleanup. Changed branches must update the existing local shape census. No second resource controller is introduced.'),
    ('rholang-runtime/src/rholang_ast.rs', 'enter_ddl passes the same process_jobs roster into the existing worker. Kont::Ddl consumes its completed children. Error propagation must not publish a partial DDL root.'),
    ('rholang-runtime/src/rholang_ast/constructed_value.rs', 'The decorated text/list constructors use the same native text/list helpers. List child.par values retain order. Existing receipt and resource behavior remains distinct from the erased value equation.'),
    ('rholang-runtime/src/rholang_ast/target.rs', 'The plain target uses the existing text and closed DDL list constructors. Ordinary child-union list metadata is not the DDL policy.'),
    ('mettail-elab/src/wire.rs', 'decode_builder, decode_binding, and decode_equation require matching extension branches. Existing recursive context decoding supplies complete types. The actual decoder worklist supplies depth observations. Legacy envelope and framing, independent depth sections, and semantic admission remain.')
]
limits = [
    'This component verifies a source-observation contract before extension Rust. It does not execute Rust or prove extraction from Rust.',
    'TypeValueAt is a finite structural relation over existing canonical and wire values, not a new parser or executable codec. One fixed name observer is used throughout an observed plan.',
    'PlanObservation getters must observe one actual source plan, original AST occurrences, exact operation positions, state snapshots, process roster, decoder call, and final call. Arbitrary getters do not establish source correspondence.',
    'The terminal-call join binds final publication to the same last operation, after-stack, and remaining slots. Its invariant is required of the observed source execution.',
    'Child results remain conditional on the exact original handles and existing child lowering. Equal-valued occurrences are not collapsed. No new interpreter or traversal model is introduced.',
    'F04G supplies valid source readings. Branch observations retain the complete AST fields but do not admit malformed grammar readings or establish semantic binder validity.',
    'NativeValueImage erasure instantiates existing source constructor equations. It does not mechanize Par protobuf extraction or prove arbitrary DdlWireValue implementations correct.',
    'Resource observations retain actual reservation results and charges. They do not establish physical allocator recovery, private stack rollback, foreign callback termination, or identical carrier resource traces.',
    'Depth work observations must come from the same actual wire decoder traversal. The proof does not infer their completeness from an arbitrary list. DdlLowerPlan itself has no new depth gate.',
    'Graph and equation controls isolate structural transport. Their child handles do not claim a fully admitted language or theory.',
    'Shared canonical admission, graph resolution, registration, and family compilation retain their existing owners. The P16 source candidate contract still applies after this structural boundary.',
    'All invariant-derived implementation properties remain planned until task12347 runs them. The integrated gate and other frontend correspondences still precede extension Rust.'
]
contract = dict(alias='DDL-Lowering', task_id=12339, module='IntegratedRewrite.' + name,
    source='theories/' + name + '.v', source_sha256=digest(source), declaration_count=len(rows),
    invariants=rows, reused_invariants=reused,
    source_observations=[dict(path=p, sha256=digest(repo / p), observation=o) for p, o in observations],
    source_refinement_limits=limits, implementation_property_status='planned',
    integrated_gate_passed=False, extension_rust_changed=False,
    proof_source=dict(module='IntegratedRewrite.' + name, stage_path='proof/' + name + '.v',
        sha256=digest(source), role='component', storage='package', path='theories/' + name + '.v'))
(root / (name + '.json')).write_text(json.dumps(contract, indent=2) + '\n')
print(json.dumps({'declarations': len(rows), 'reused_invariants': len(reused), 'source_sha256': digest(source)}))
