/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.CounterDispatch.Frame
import all QuantumAlg.Core.Execution.Context.Embedding.Selection.Values
import all QuantumAlg.Core.Execution.Reference.Unitary

/-!
# Exact quantum coordinates of the three classical dispatch cells

The actual frame has no quantum wire. Its finite classical Store is retained
elsewhere in the execution, while its quantum basis has one value. The real
placement therefore leaves every original quantum wire and arbitrary external
reference coordinate unchanged.
-/

namespace QuantumAlg.ClassicalRoutines.CounterDispatch.Frame

noncomputable section

variable {ctx : RuntimeCtx .quantum}

private lemma placement_position (width : Nat) (index : Fin ctx.systemCount) :
    (placement ctx width).position index = index := by
  have same := (placement ctx width).contextEmbedding_position_wire index
  change ctx.quantumLayout.wire ((placement ctx width).position index) =
    ctx.quantumLayout.wire index at same
  exact ctx.quantumLayout.identityInjective (congrArg QuantumWire.identity same)

private lemma placement_basis_first (width : Nat) (value : ctx.register.Index) :
    ((placement ctx width).basis value).1 = value := by
  funext index
  apply Fin.ext
  have actual := (placement ctx width).contextEmbedding_join_local_value
    ((placement ctx width).basis value).1 ((placement ctx width).basis value).2 index
  have joined : (placement ctx width).basis.symm
      (((placement ctx width).basis value).1, ((placement ctx width).basis value).2) = value :=
    (placement ctx width).basis.symm_apply_apply value
  have atPosition := congrArg
    (fun current : ctx.register.Index => (current ((placement ctx width).position index)).val)
    joined
  have positionValue := congrArg
    (fun position : Fin ctx.systemCount => (value position).val) (placement_position width index)
  exact actual.symm.trans (atPosition.trans positionValue)

private lemma reference_reindex_identity {R Frame : Register}
    (basis : R.Index ≃ R.Index × Frame.Index)
    (first : ∀ value, (basis value).1 = value)
    (single : ∀ left right : Frame.Index, left = right)
    (Reference : Register) (operator : UnitaryOperator R) :
    UnitaryOperator.reindex (R := Register.prod R (Register.prod Frame Reference))
      (S := Register.prod R Reference)
      ((basis.prodCongr (Equiv.refl Reference.Index)).trans
        (Equiv.prodAssoc R.Index Frame.Index Reference.Index)).symm
      (UnitaryOperator.prodTensor operator
        (1 : UnitaryOperator (Register.prod Frame Reference))) =
      UnitaryOperator.prodTensor operator (1 : UnitaryOperator Reference) := by
  apply Subtype.ext
  funext row column
  change (operator : HilbertOperator R) (basis row.1).1 (basis column.1).1 *
      (1 : HilbertOperator (Register.prod Frame Reference))
        ((basis row.1).2, row.2) ((basis column.1).2, column.2) =
    (operator : HilbertOperator R) row.1 column.1 *
      (1 : HilbertOperator Reference) row.2 column.2
  rw [first, first, Matrix.one_apply, Matrix.one_apply]
  have same := single (basis row.1).2 (basis column.1).2
  simp only [Prod.mk.injEq, same, true_and]

/-- The actual classical-only frame leaves the full original unitary and reference action intact. -/
lemma reference_unitary (width : Nat) (Reference : Register)
    (operator : UnitaryOperator ctx.register) :
    UnitaryOperator.reindex
      (R := Register.prod ctx.register
        (Register.prod (placement ctx width).frame.register Reference))
      (S := Register.prod ctx.register Reference)
      ((placement ctx width).referenceBasis Reference).symm
      (UnitaryOperator.prodTensor operator
        (1 : UnitaryOperator (Register.prod (placement ctx width).frame.register Reference))) =
      UnitaryOperator.prodTensor operator (1 : UnitaryOperator Reference) := by
  have uniqueFrame : ∀ left right : (placement ctx width).frame.register.Index,
      left = right := by
    intro left right
    funext index
    exact Fin.elim0 index
  exact reference_reindex_identity (R := ctx.register)
    (Frame := (placement ctx width).frame.register) (placement ctx width).basis
    (placement_basis_first width) uniqueFrame Reference operator


end

end QuantumAlg.ClassicalRoutines.CounterDispatch.Frame
