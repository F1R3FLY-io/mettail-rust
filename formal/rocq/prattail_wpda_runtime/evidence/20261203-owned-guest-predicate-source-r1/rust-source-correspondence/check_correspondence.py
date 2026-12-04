from pathlib import Path
import hashlib
import json
import re

D = Path(__file__).parent
old = (D/'base/runtime/src/flt_node.rs').read_text()
new = (D/'rust/runtime/src/flt_node.rs').read_text()
shared = (D/'rust/grammar-core/src/flt_validation.rs').read_text()
provider = (D/'rust/prattail/src/wpda_owned/actions/provider/retained.rs').read_text()

def take(s,a,b):
    return s[s.index(a):s.index(b,s.index(a))]

def compact(s):
    return re.sub(r'\s+','',s)

def sha(s):
    return hashlib.sha256(s.encode()).hexdigest()

checks=[]
def check(name, left, right):
    assert left == right, name
    checks.append({'name':name,'pass':True,'left_sha256':sha(left),'right_sha256':sha(right)})

check('original_constructor_unchanged',compact(take(old,'    pub fn from_structural_parts(','    pub fn validate(')),compact(take(new,'    pub fn from_structural_parts(','    pub fn validate(')))
check('identifier_worker_unchanged',compact(take(old,'fn valid_identifier(','impl BoundTerm<String> for FltNode')),compact(take(shared,'fn valid_identifier(','impl FltStructuralInput for crate::GuestBodyData')))
check('selector_close_open_worker_unchanged',compact(take(old,'impl BoundTerm<String> for FltNode','#[cfg(test)]')),compact(take(new,'impl BoundTerm<String> for FltNode','#[cfg(test)]')))
check('error_variants_and_diagnostics_unchanged',compact(take(old,'#[derive(Clone, Debug, PartialEq, Eq)]\npub enum FltTemplateError','/// Native capture')),compact(take(shared,'#[derive(Clone, Debug, PartialEq, Eq)]\npub enum FltTemplateError','#[derive(Clone, Copy, Hash)]')))

old_validate=take(old,'    pub fn validate(','    pub fn hole(')
new_validate=take(shared,'pub fn validate_flt_structural(','fn valid_identifier(')
old_errors=re.findall(r'FltTemplateError::[A-Za-z]+',old_validate)
new_errors=re.findall(r'FltTemplateError::[A-Za-z]+',new_validate)
check('first_error_sequence',json.dumps(old_errors),json.dumps(new_errors))
check('hole_and_piece_loop_order',','.join(re.findall(r'for \([^\n]+|for piece[^\n]+',old_validate)).replace('self.holes.iter()','input.holes()').replace('&self.pieces','input.pieces()'),','.join(re.findall(r'for \([^\n]+|for piece[^\n]+',new_validate)))
check('bounds_after_hole_checks',str(old_validate.index('UnusedHole')<old_validate.index('let expected = structural_bounds')),str(new_validate.index('UnusedHole')<new_validate.index('let expected = structural_flt_bounds')))

runtime_projection=take(new,'impl FltStructuralInput for FltNode','impl BoundTerm<String> for FltNode')
guest_projection=shared[shared.index('impl FltStructuralInput for crate::GuestBodyData'):]
for projection,label,ids in [(runtime_projection,'runtime',('hole.id','*id')),(guest_projection,'capture',('FltHoleId(hole.id)','FltHoleId(*id)'))]:
    for field in ['selector_name','category','open_src','body_src','close_src']:
        check(label+'_'+field,compact(take(projection,'    fn '+field+'(', '\n    }'))[-len('&self.'+field):],'&self.'+field)
    for expected in ['id:'+ids[0],'name:&hole.name','category:hole.category.as_deref()','start:hole.first_occurrence.start','end:hole.first_occurrence.end','id:'+ids[1],'start:range.start','end:range.end']:
        assert expected in compact(projection),(label,expected)
    checks.append({'name':label+'_ordered_scalar_projection','pass':True,'source_sha256':sha(projection),'fields':['id','name','category','first_occurrence.start','first_occurrence.end','piece.kind','piece.text_or_id','piece.range.start','piece.range.end']})

guest_branch=take(provider,'                (SourceKind::GuestBody,','                (SourceKind::Predicate,')
order=['get_or_create_var','structural_flt_bounds','validate_flt_structural','RuntimeSource::new','values[index]','RuntimeSourcePayload::Term']
positions=[guest_branch.index(x) for x in order]
assert positions==sorted(positions)
assert guest_branch.count('get_or_create_var')==1
checks.append({'name':'owned_original_call_and_publication_order','pass':True,'order':order,'source_sha256':sha(guest_branch)})

old_fields=re.findall(r'pub ([a-z_]+):',take(old,'pub struct FltNode {','impl FltNode {'))
assert old_fields==['selector','selector_name','category','open_src','body_src','holes','pieces','close_src','bounds','position']
hash_worker=take(shared,'pub fn hash_flt_structural','pub fn structural_flt_bounds')
hash_steps=['selector.hash','input.selector_name().hash','input.category().hash','input.open_src().hash','input.body_src().hash','holes.len().hash','hole.hash','pieces.len().hash','piece.hash','input.close_src().hash','bounds.hash','position.hash']
positions=[hash_worker.index(step) for step in hash_steps]
assert positions==sorted(positions)
checks.append({'name':'original_derived_hash_field_and_list_order','pass':True,'original_fields':old_fields,'worker_steps':hash_steps,'source_sha256':sha(hash_worker)})
for record in ['FltHoleRef','FltPieceRef']:
    start=shared.index('pub '+('struct ' if record=='FltHoleRef' else 'enum ')+record)
    assert '#[derive(Clone, Copy, Hash)]' in shared[start-40:start]
checks.append({'name':'borrowed_hole_and_piece_use_original_derive_hash_order','pass':True,'premise':'FltHoleId wraps the same u32. Both range fields and the Text/Hole discriminant order are unchanged.'})

dynamic=(D/'rust/grammar-core/src/dynamic.rs').read_text()
old_dynamic=(D/'base/grammar-core/src/dynamic.rs').read_text()
def semantic_variants(s):
    row=take(s,'enum SemanticFlatNodeV1 {','impl SemanticFlatValueV1')
    return re.findall(r'^    ([A-Z][A-Za-z0-9]+)(?:\s*\{|\(|,)',row,re.M)
check('existing_semantic_node_tags_unchanged',json.dumps(semantic_variants(old_dynamic)),json.dumps(semantic_variants(dynamic)[:-2]))
check('payload_nodes_append_only',json.dumps(semantic_variants(dynamic)[-2:]),json.dumps(['GuestBody','Predicate']))

result={'status':'pass','checks':checks,'limits':['This is source correspondence, not a new theorem or an executed Rust behavior test.','The generated properties must check constructor results, first errors, selector identity and interner effects.'],'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
(D/'rust-correspondence.json').write_text(json.dumps(result,indent=2)+'\n')
print(len(checks),'source correspondences passed')
