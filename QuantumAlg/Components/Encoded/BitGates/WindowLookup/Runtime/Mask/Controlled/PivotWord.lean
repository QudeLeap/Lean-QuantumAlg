/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Controlled.Record
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.StoredFlags
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Propagation.Edge.Schedule

/-! # The physically chosen center is the first active bit of the actual stored mask -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskControlled

open Execution Execution.ClassicalWorkspace MaskParallel

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  (cells : Cells ctx (Gate.ClassicalMask.copyShapes width))
  (target : EncodedBit.Word encoding width) (store : Store ctx)

private lemma first_mapped {A B : Type} (items : List A)
    (test : A → Bool) (project : A → B) :
    (items.find? test).map project =
      List.head? (List.filterMap id
        (items.map fun entry => if test entry then some (project entry) else none)) := by
  induction items with
  | nil => rfl
  | cons first rest ih =>
      cases live : test first <;> simp [live, ih]

/-- The true chosen center and the independently reconstructed forest choose the same bit. -/
lemma representatives_eq_first (distinct : Function.Injective (fun index =>
  (target.bit index).wire))
    (height : Nat) (covered : width ≤ 2 ^ height) :
    (MaskTree.wordForest target (savedWord cells store) distinct height covered).representatives =
      ((MaskPair.firstPosition (flags cells) store).map target.bit).toList := by
  have read (index : Fin width) :
      (store.read (flags cells index)).toBool =
        (savedWord cells store).val.testBit index.val :=
    (savedWord_testBit cells store index).symm
  have tests := funext read
  unfold MaskTree.wordForest MaskTree.selectedForest MaskTree.Forest.representatives
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [MaskTree.ofPositions_representative _ _
    ((MaskTree.markWord_length target (savedWord cells store)).trans_le covered)]
  unfold MaskTree.markWord MaskPair.firstPosition MaskPair.leftPositions
  rw [tests, first_mapped]
  rfl

private lemma center_keeps_store
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (selector : EncodedBit encoding) (outside : ∀ index, selector.wire ≠ (target.bit index).wire)
    (phase : Bool) :
    (centerRecord (oracles := oracles) (services := services)
      physical sameWires cells selector target.bit outside phase store).1 = store := by
  unfold centerRecord MaskPivot.record
  exact MaskSelection.record_store _ _ _ _ _ (fun _ _ => rfl) (fun _ => rfl) _ store

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskControlled
