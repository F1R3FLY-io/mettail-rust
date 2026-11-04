from pathlib import Path
import json, hashlib, re, shutil
root=Path('target/scratch/campaign-253006b4').resolve()
repo=Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
original=repo/'formal/rocq/rewrite_extension'
package=root/'m1-p10-package'
shutil.copytree(original,package,dirs_exist_ok=True,ignore=shutil.ignore_patterns('evidence','__pycache__','*.vo','*.vos','*.vok','*.glob','.*.aux'))
def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def write(p,v): p.write_text(json.dumps(v,indent=2)+'\n')
def declarations(p):
 text=p.read_text()
 matches=list(re.finditer(r'^(Lemma|Theorem|Corollary|Example)\s+(\w+)\s*:\s*(.*?)\.\s*Proof\.',text,re.M|re.S))
 assert len(matches)==len(re.findall(r'^(?:Lemma|Theorem|Corollary|Example)\s+',text,re.M))
 return [dict(kind=m[1],name=m[2],statement=m[3],line=text[:m.start()].count('\n')+1) for m in matches]
for name in ['RewriteRuleContextBoundary','RewriteRecursiveSourceTyping']:
 shutil.copyfile(root/(name+'.v'),package/'theories'/(name+'.v'))
shutil.copyfile(root/'P10.md',package/'docs/P10.md')
source_paths=[
 ('mettail-elab/src/theory_compile.rs','Shared typed context decoding and RHS abstraction compilation require the retained dependency metadata and introduced-binder case.'),
 ('grammar-core/src/theory_rule.rs','Existing variable records retain IDs, names, sorts, and roles. Dependency metadata is the required extension.'),
 ('grammar-core/src/theory_image.rs','Source rule orientation retains its arena. Image validation must retain the same dependency rows.'),
 ('dovetail-runtime/src/theory_image_compiler.rs','Existing compile_variables projects the exact slot, sort, and role. The dependency rows must follow that path.'),
 ('dovetail-runtime/src/semantic_transition_kernel.rs','SemanticRuleMatch, action_lookup, construction_lookup, and instantiate_rule_term are the existing assignment and reconstruction boundaries.'),
 ('ast/src/analysis/binder_float.rs','Existing explicit freshness conditions remain until the checked context connection supplies them.')]
observations=[dict(path=p,sha256=digest(repo/p),lines='See docs/P10.md.',observation=t) for p,t in source_paths]
groups={
 'source':(12358,'C01','Generate ordered declarations with different lexical frame snapshots, semantic sorts, physical categories, and value/family roles. Independently derive permitted object identities from the declaration scope. Preserve exact source/image slot metadata and both equation directions. Later binders cannot enlarge an earlier allowance.'),
 'assignment':(12359,'C02','Generate exact slot lookups and readback invocations. Preserve owner, rule, graph, selected canonical occurrence, source type, and image allowance. Include two distinct syntax occurrences in one class. Check the actual selected occurrence, and reject changed owners, rows, sorts, or selections.'),
 'reconstruction':(12359,'C02','Generate multiple matched values with nested captures and private children. Compare complete free dependencies against an independent source-scope oracle. Reserve active identities and retained dependencies before allocation. Reject unknown support, forbidden dependencies, and exhausted allocation. Extend only the body scope in the existing lexical order.')}
def mapped(row,group):
 task,alias,behavior=groups[group]
 return {**row,'property_group':group,'owner_alias':alias,'owner_task_id':task,'origin_task_id':12329,
  'behavior_contract':behavior,'planned_property_locations':[source_paths[0][0],source_paths[4][0],'languages/tests'],
  'implementation_property_status':'planned','test_functions':[]}
def classify(name):
 if any(x in name for x in ['reconstruct','allocation','captured','support','ambient_value','private_value']): return 'reconstruction'
 if any(x in name for x in ['assignment','owner','slots_are']): return 'assignment'
 return 'source'
name='RewriteRuleContextBoundary'
source=package/'theories'/(name+'.v')
rows=declarations(source)
contract=dict(alias='P10',task_id=12329,module='IntegratedRewrite.'+name,source='theories/'+name+'.v',
 source_sha256=digest(source),declaration_count=len(rows),invariants=[mapped(r,classify(r['name'])) for r in rows],
 source_observations=observations,source_refinement_limits=[
 'These are required local source observations before implementation, not a claim that current Rust retains dependency rows.',
 'Source getters must expose actual declarations, exact declaration frames, and resolved ambient physical carriers.',
 'MatchReadbackInvocation records one actual call. Its graph and selected canonical occurrence cannot be replaced by class equality.',
 'SourceValueAt remains a proof observation fragment and must not filter the runtime domain.',
 'Each retained derivation occurrence requires its own exact readback and lexical environment. Unknown opaque or guard support refuses admission.',
 'The private-child control checks retained support. It does not construct a complete registered derivation witness.',
 'G01 and all four frontend correspondences remain required before extension Rust.'],
 implementation_property_status='planned',integrated_gate_passed=False,extension_rust_changed=False,
 proof_source=dict(module='IntegratedRewrite.'+name,stage_path='proof/'+name+'.v',sha256=digest(source),
 role='component',storage='package',path='theories/'+name+'.v'))
reuse=[
 ('TypedRewriteContext','dependency_allowance_check_is_exact','source'),
 ('TypedRewriteContext','context_lookup_refines_existing_lexical_resolution','source'),
 ('TypedRewriteContext','registered_typing_preserves_weakening_with_fresh_local_binders','reconstruction'),
 ('TypedRewriteContext','allocated_rhs_binding_has_requested_sort_freshness_and_bound','reconstruction'),
 ('TypedRewriteContext','checked_substitution_preserves_type_and_dependency_allowance','reconstruction'),
 ('RewriteEvidence','complete_value_projection_is_exact','reconstruction'),
 ('RewriteEvidence','a_private_branch_value_cannot_disappear_from_dependency_observation','reconstruction')]
contract['reused_invariants']=[]
for module,law,group in reuse:
 path=package/'theories'/(module+'.v')
 assert re.search(r'^(?:Lemma|Theorem)\s+'+re.escape(law)+r'\s*:',path.read_text(),re.M)
 row=mapped(dict(module='IntegratedRewrite.'+module,name=law,source='theories/'+module+'.v',source_sha256=digest(path)),group)
 if module=='RewriteEvidence':
  row['behavior_contract']='Generate complete evidence with nonempty private branch environments, grades, ordered premises, captures, and opaque guards. Check every retained occurrence in its actual local environment. An endpoint-only observation must fail when a private value contains a forbidden dependency. Unknown guard support must not become empty support.'
 contract['reused_invariants'].append(row)
write(package/'contracts'/(name+'.json'),contract)
new_law='an_exact_matched_occurrence_derives_its_source_type_and_dependency_contract'
for path in (package/'contracts').glob('*.json'):
 if path.stem not in {'RewriteRuleContextBoundary','RewriteRecursiveSourceTyping'}:
  continue
 c=json.loads(path.read_text())
 file=package/c['source']
 existing={x['name']:x for x in c['invariants']}
 current=declarations(file)
 updated=[]
 for row in current:
  if row['name'] in existing: updated.append({**existing[row['name']],**row})
  else:
   assert row['name']==new_law
   updated.append(mapped(row,'assignment'))
 c['invariants']=updated
 c['declaration_count']=len(updated)
 c['source_sha256']=digest(file)
 c['proof_source']['sha256']=digest(file)
 for observation in c['source_observations']:
  rel=Path(observation['path'])
  prefix=Path('formal/rocq/rewrite_extension')
  if rel.is_relative_to(prefix): observation['sha256']=digest(package/rel.relative_to(prefix))
 write(path,c)
sources=json.loads((package/'sources.json').read_text())
for row in sources:
 if row['storage']=='package': row['sha256']=digest(package/row['path'])
write(package/'sources.json',sources)
p=package/'README.md'
text=p.read_text()
text+='\n## Rule dependency boundaries\n\n[P10](docs/P10.md) connects source declarations, image rows, exact assignment readback, and fresh-binder reconstruction.\nThe component reuses existing dependency, allocation, evidence, and substitution laws.\n'
p.write_text(text)
print(json.dumps({'package':str(package),'p10_declarations':len(rows),'new_assignment_laws':1,'contracts':len(list((package/'contracts').glob('*.json')))}))
