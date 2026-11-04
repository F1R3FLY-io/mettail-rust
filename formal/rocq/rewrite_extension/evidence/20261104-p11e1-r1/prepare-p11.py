from pathlib import Path

root = Path(__file__).resolve().parent
repo = Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
path = repo / 'formal/rocq/runtime_grammar/theories/SourceEquationCarrierDomain.v'
text = path.read_text()
start = text.index('Inductive HasSignature (signature : Signature)')
end = text.index('  Lemma typed_entry_shape', start)
old = text[start:end]
signatures = old[:old.index('Section TypedDomain.')]
signatures = signatures.replace('HasSignature (signature : Signature)', 'HasShapeSignature (shapes : nat -> option Shape)')
signatures = signatures.replace('operator_shape signature operator', 'shapes operator')
signatures = signatures.replace('HasSignature signature', 'HasShapeSignature shapes')
replacement = signatures + '''Definition HasSignature signature := HasShapeSignature (operator_shape signature).

Section ShapeTyping.
  Variable shapes : nat -> option Shape.
  Variable variables : K.ScopedVariable -> Core.SortId.

  Inductive ShapeTyped : ChildType -> Term -> Prop :=
  | typed_variable : forall variable,
      ShapeTyped (ValueType (variables variable)) (LogicVariable variable)
  | typed_application : forall operator children sorts result,
      HasShapeSignature shapes operator sorts result ->
      Forall2 ShapeTyped sorts children -> ShapeTyped result (LogicApplication operator children).
End ShapeTyping.

Definition Typed signature variables := ShapeTyped (operator_shape signature) variables.

Section TypedDomain.
  Variable signature : Signature.
  Variable variables : K.ScopedVariable -> Core.SortId.
  Local Notation Typed := (ShapeTyped (operator_shape signature) variables).

'''
text = text[:start] + replacement + text[end:]
text = text.replace('S : HasSignature _', 'S : HasShapeSignature _')
text = text.replace('M : Typed _ _', 'M : ShapeTyped _ _')
(root / 'SourceEquationCarrierDomain.v').write_text(text)
print('Prepared the existing typing rules with a general shape-table parameter.')
