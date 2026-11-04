from pathlib import Path
import hashlib
import json
import re

root = Path(__file__).resolve().parent
repo = Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
name = 'RewriteCanonicalExtensionTransport'
source = root / (name + '.v')
text = source.read_text()
matches = list(re.finditer(r'^\s*(Lemma|Theorem|Corollary|Example)\s+(\w+)\s*:\s*(.*?)\.\s*Proof\.', text, re.M | re.S))
assert len(matches) == len(re.findall(r'^\s*(?:Lemma|Theorem|Corollary|Example)\s+', text, re.M))

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

groups = {
    'types': (12344, [12341], 'Generate complete recursive ordinary types and declared graph aliases. Preserve each actual field occurrence, arrow domain/codomain, collection kind, map key/value order, nested payload, and explicit alias operand. Reuse common normalization with the same complete registry. Refuse invalid registries, ambiguous aliases, unsupported tags, and malformed arities. Preserve exact old wire encodings. Do not infer runtime tags from local proof observation tags.'),
    'graphs': (12344, [12341], 'Generate closed graph records with required identifier strings, exact field names, source order, and multiplicity. Reject missing fields, unknown members, empty identifiers, wrong value kinds, invalid parent names, duplicate names, and cycles. Absent and empty graph lists decode to the same empty roster. An absent rule graph remains unnamed. A graph label alone does not admit evidence.'),
    'metadata': (12344, [12341, 12350], 'Enumerate the actual raw rule list. Compile each selected raw rule through the existing compiler. Retain its original position, actual program index, actual allocated constructor, source owner, graph identity, and complete ordered variable telescope. Preserve repeated parameter occurrences. Derive headers and registrations from these same rows. Check endpoint sorts, constructor separation, and unique program/constructor indices. Reject changed program, owner, graph, or parameters.'),
    'contexts': (12358, [12344, 12349, 12356], 'Generate complete original context rosters and actual compiled rows. Preserve the same declaration across distinct original and compiled positions. Retain actual raw type, binding origin, complete uses, shared role call, and lexical snapshot. Refusal publishes no row. Keep the typed equation/rewrite reference, source owner, namespace, exact context order, and full compiled telescope. Ordinary registered graph values remain valid in equation contexts. Family roles remain restricted to directed rules.'),
    'families': (12356, [12344, 12349, 12358], 'Reuse the existing family normalization and request projection for the same original context entry. Preserve the decoded family descriptor from the same actual shared call and raw type. Preserve its selected graph, original ordinal, generated names, compiled source/target slots, premise ordinal, and complete lexical arguments. Retain the unchanged legacy family decoder and normalization path. Do not pass family descriptors through ordinary registered-value normalization or retry a refused family as an ordinary value.'),
    'publication': (12344, [12341, 12349, 12350, 12356, 12358], 'Generate complete canonical inputs and compare the resulting candidate against independently observed source rosters. Preserve exact type-field and context identities, order, and multiplicity. Publish the entire same candidate only after existing admission and validation succeed. Reject extension metadata in language/2. Retain language/3 or existing language/4 selection. With the extension absent, preserve the exact legacy payload, version choice, and empty context/premise omission rules. Failures publish no partial candidate.')
}
classified = {
    'types': '''complete_canonical_type_transport_uses_the_same_common_expansion
one_canonical_type_observation_determines_one_complete_common_type
invalid_graph_admission_cannot_publish_a_transported_type
nested_arrow_map_aliases_keep_their_ordered_children
same_endpoint_graphs_do_not_make_an_alias_unambiguous
unknown_canonical_unary_tags_cannot_supply_a_type_observation''',
    'graphs': '''a_graph_record_retains_one_exact_name_and_endpoint
graph_roster_positions_keep_their_actual_source_record
an_absent_graph_member_does_not_assign_a_rule_to_a_declared_graph
a_raw_rule_has_one_graph_selection
canonical_graph_records_have_an_inhabited_exact_observation
absent_and_empty_graph_members_have_the_same_empty_roster
malformed_graph_records_cannot_supply_a_declaration
unnamed_and_named_rule_observations_are_distinct''',
    'metadata': '''derived_metadata_retains_the_actual_rule_program_owner_and_complete_telescope
named_metadata_occurs_at_its_actual_canonical_rule_position
every_named_raw_rule_contributes_its_registration
source_derived_rows_satisfy_the_existing_registration_table
a_changed_owner_or_parameter_roster_cannot_be_derived_from_the_named_rule
an_unnamed_rule_does_not_shift_the_named_source_position_to_its_program_index
actual_program_parameters_keep_their_order_and_duplicate_occurrences''',
    'contexts': '''canonical_context_transport_retains_the_same_role_call_and_declaration_snapshot
a_refused_shared_role_call_cannot_publish_a_context_row
canonical_context_transport_preserves_both_equation_directions
complete_context_transport_keeps_every_original_entry_and_compiled_row
equation_contexts_cannot_use_the_family_transport_path
retained_ordinary_contexts_can_have_different_original_and_compiled_positions
substituting_the_compiled_position_for_the_original_position_is_refused''',
    'families': 'a_refused_shared_role_call_cannot_publish_a_family_row',
    'publication': '''completed_canonical_transport_retains_the_source_derived_registration_table_and_complete_rosters
shape_or_late_validation_failure_exposes_no_completed_candidate
an_extension_cannot_be_admitted_as_language_two
absent_extension_retains_the_actual_old_payload_and_context_decoder'''
}
classification = {item: group for group, items in classified.items() for item in items.split()}
assert set(classification) == {m[2] for m in matches}

def mapped(row, group):
    owner, related, behavior = groups[group]
    return {**row, 'property_group': group, 'owner_task_id': owner, 'related_owner_task_ids': related,
        'origin_task_id': 12335, 'behavior_contract': behavior,
        'planned_property_locations': ['mettail-elab/tests/canonical_admission_original.rs',
            'mettail-elab/tests/rewrite_context.rs', 'grammar-core/tests/context_items_admission.rs',
            'grammar-core/tests/rewrite_family.rs'],
        'implementation_property_status': 'planned', 'test_functions': []}

rows = [mapped(dict(kind=m[1], name=m[2], statement=m[3], line=text[:m.start()].count('\n') + 1), classification[m[2]]) for m in matches]
reuse = [
    ('RewriteContextWireProjection', 'canonical_type_wire_preserves_complete_values', 'types'),
    ('RewriteContextWireProjection', 'legacy_context_wire_encodings_are_unchanged', 'publication'),
    ('RewriteContextWireProjection', 'selected_context_wire_decodes_to_the_original_type', 'types'),
    ('RewriteContextWireProjection', 'extended_context_children_are_canonical_and_ordered', 'types'),
    ('RewriteContextWireProjection', 'legacy_tags_cannot_be_nested_as_canonical_types', 'types'),
    ('RewriteContextWireProjection', 'context_wire_preserves_admission_and_refusal', 'publication'),
    ('RewriteDdlGrammarExtension', 'complete_type_observations_are_injective', 'types'),
    ('NamedRewriteGraphs', 'registry_admission_is_exact', 'graphs'),
    ('NamedRewriteGraphs', 'alias_requires_exactly_one_occurrence', 'types'),
    ('NamedRewriteGraphs', 'recursive_type_normalization_is_exact', 'types'),
    ('NamedRewriteGraphs', 'registered_value_normalization_requires_the_complete_registry', 'types'),
    ('NamedRewriteGraphs', 'invalid_composed_registry_publishes_no_normalized_type', 'types'),
    ('NamedRewriteGraphs', 'structural_metadata_is_preserved_exactly', 'types'),
    ('NamedRewriteGraphs', 'admitted_graph_has_the_common_positive_rank', 'graphs'),
    ('NamedRewriteGraphs', 'closed_cycle_refuses_registry_admission', 'graphs'),
    ('NamedRewriteGraphs', 'graph_order_does_not_change_registry_admission', 'graphs'),
    ('RewriteRuleContextBoundary', 'source_rows_retain_the_declaration_and_the_exact_compiled_slot', 'contexts'),
    ('RewriteRuleContextBoundary', 'equation_orientation_preserves_the_source_context_contract', 'contexts'),
    ('RewriteScopedFamilyEvidence', 'source_coordinates_retain_their_exact_lookup_joins', 'families'),
    ('RewriteScopedFamilyEvidence', 'checked_source_request_cannot_escape_its_lexical_arguments', 'families'),
    ('RewriteFamilyBoundary', 'normalization_preserves_existing_rule_data', 'families'),
    ('RewriteFamilyContext', 'family_context_admission_is_exact', 'families'),
    ('RewriteEvidence', 'registered_rule_retains_the_exact_source_program', 'metadata'),
    ('RewriteEvidence', 'registered_rule_retains_the_complete_parameter_telescope', 'metadata'),
    ('RewriteEvidence', 'registered_graph_preserves_both_declared_endpoint_sorts', 'metadata')
]
reused = []
for module, theorem, group in reuse:
    path = repo / 'formal/rocq/rewrite_extension/theories' / (module + '.v')
    package = path.exists()
    if not package:
        path = repo / 'formal/rocq/rewrite_family/theories' / (module + '.v')
    assert re.search(r'^(?:Lemma|Theorem|Example)\s+' + re.escape(theorem) + r'\s*:', path.read_text(), re.M), theorem
    reused.append(mapped(dict(module='IntegratedRewrite.' + module, name=theorem,
        source_storage='package' if package else 'repository',
        source='theories/' + module + '.v' if package else str(path.relative_to(repo)),
        source_sha256=digest(path)), group))

observations = [
    ('mettail-elab/src/schema.rs', 'The current closed schema lacks rewrite_graphs and rule.graph. Existing complete ordinary type and semantic-rule validation remain authoritative. Task12344 adds only the planned extension fields and joins them to shared metadata.'),
    ('mettail-elab/src/schema/rule_context.rs', 'The current decoder preserves ordinary-first legacy behavior and scans explicit family arrows. Task12349 supplies the shared source role decision before extension lowering. P16 preserves that actual call and does not prove classifier policy.'),
    ('mettail-elab/src/canonical.rs', 'Existing flat rule emission and ordered composition remain. Empty contexts and premises retain their omission rules. Existing version selection remains exact when the extension is absent.'),
    ('mettail-elab/src/theory_compile/rewrite_family.rs', 'Normalization removes original family entries, retains ordinary entries, and appends generated source variables. Original context positions and compiled slots can differ. Task12356 retains the same family graph and generated coordinates.'),
    ('grammar-core/src/language_core.rs', 'The current shared theory lacks named graph registrations. The complete candidate must carry shared graph/header/registration metadata and all existing type and context data. Task12341 owns common resolution and task12350 owns registration.'),
    ('mettail-elab/src/core_value.rs', 'Existing core envelope validation and exact re-encoding remain. The outer envelope proof does not establish new inner metadata or serialization behavior.')
]
contract = dict(alias='P16', task_id=12335, module='IntegratedRewrite.' + name,
    source='theories/' + name + '.v', source_sha256=digest(source), declaration_count=len(rows),
    invariants=rows, reused_invariants=reused,
    source_observations=[dict(path=p, sha256=digest(repo / p), observation=o) for p, o in observations],
    source_refinement_limits=[
        'These are source-call refinement contracts for the planned canonical extension. Current Rust does not yet implement the new graph metadata. The proof does not execute Rust.',
        'GraphRecordAt observes closed BTreeMap records in key order. intern_name observes existing identifier validation and resolution. RuleGraphAt checks graph metadata and closed keys only. Existing semantic-rule validation and actual compilation remain required.',
        'The raw rule controls isolate metadata selection. Their empty or graph-only records do not claim to be complete accepted semantic rules.',
        'The source1/program0 control is an abstract coordinate observation. Current compilation retains unnamed rules too. The duplicate variable control proves exact list retention, not full image admission.',
        'TypeField and source_contexts getters must observe the complete actual source rosters. Forall2 preserves their exact identities, order, and multiplicity. It does not prove an arbitrary extractor complete.',
        'common_type tags0..6 distinguish local structural observations. They are not wire tags, runtime operator IDs, or serialization discriminants.',
        'Role calls retain original input types, origins, and complete use rosters. Their policy correctness remains with task12349. A callback result is not an independent proof of that policy.',
        'Contexts retain original and compiled positions separately. Named families reuse P12.SourceRequestAt. The legacy family decoder and normalization observations remain explicit premises.',
        'SourceCandidateAt requires the actual source-candidate result, parent source, typed rule reference, common namespace, original program, and complete context rows. The final registration table follows from source-derived rows and existing admission/allocation checks.',
        'The version selector and exact legacy emitter branch are source observations. The old opaque outer-core proof does not establish new inner metadata. The implementation must retain existing language/4 selection and exact old omission behavior.',
        'The publication theorem is conditional on complete source extraction and existing final validation. It does not infer successful metadata validation from an arbitrary boolean.',
        'The integrated extension check and four frontend correspondences still precede extension Rust. All implementation properties remain planned until their owner tasks execute them.'
    ], implementation_property_status='planned', integrated_gate_passed=False, extension_rust_changed=False,
    proof_source=dict(module='IntegratedRewrite.' + name, stage_path='proof/' + name + '.v',
        sha256=digest(source), role='component', storage='package', path='theories/' + name + '.v'))
(root / (name + '.json')).write_text(json.dumps(contract, indent=2) + '\n')
print(json.dumps({'declarations': len(rows), 'reused_invariants': len(reused), 'source_sha256': digest(source)}))
