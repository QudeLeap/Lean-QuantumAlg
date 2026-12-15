/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.UnitaryCircuit.Placement.Entries
import all QuantumAlg.Core.Execution.Context.Embedding.Union
import all QuantumAlg.Core.Execution.Context.Embedding.Unitary

/-! # Identify the actual context lift with physical native placement -/

namespace QuantumAlg.ContextEmbedding

noncomputable section

variable {kind : ProblemKind} {child caller : RuntimeCtx kind}
    (placement : ContextEmbedding child caller)

private lemma frameOutside (index : Fin placement.frame.systemCount) :
    placement.positions (.inr index) ∉ Finset.univ.map placement.position := by
  intro present
  obtain ⟨original, _, placed⟩ := Finset.mem_map.mp present
  change placement.positions (.inl original) = placement.positions (.inr index) at placed
  cases (placement.positions.injective placed)

private lemma outside_is_frame
    (index : Fin caller.systemCount) (outside : index ∉ Finset.univ.map placement.position) :
    ∃ frame : Fin placement.frame.systemCount, placement.positions (.inr frame) = index := by
  obtain ⟨source, same⟩ := placement.positions.surjective index
  cases source with
  | inr frame => exact ⟨frame, same⟩
  | inl childIndex =>
    exact (outside (Finset.mem_map.mpr ⟨childIndex, Finset.mem_univ _, same⟩)).elim

local notation "dimensions" => fun index => Eq.symm
  (ContextEmbedding.contextEmbedding_position_dimension placement index)

/-- Every lifted matrix entry uses exactly the selected wires and the real spectator frame. -/
lemma liftUnitary_eq_operatorAt (operator : UnitaryOperator child.register) :
    placement.liftUnitary operator =
      UnitaryCircuit.operatorAt child.quantumLayout caller.quantumLayout placement.position
        dimensions operator := by
  classical
  have selected (basis : caller.register.Index) : (placement.basis basis).1 =
      UnitaryCircuit.selectedInput child.quantumLayout caller.quantumLayout placement.position
        dimensions basis := by
    funext index
    apply Fin.ext
    exact placement.split_local_value basis index
  have complement (row column : caller.register.Index) :
      (placement.basis row).2 = (placement.basis column).2 ↔
        caller.quantumLayout.restrictComplementBasis (Finset.univ.map placement.position) row =
          caller.quantumLayout.restrictComplementBasis (Finset.univ.map placement.position)
            column := by
    constructor
    · intro same
      funext index
      have outside := Finset.mem_compl.mp index.property
      obtain ⟨frame, atIndex⟩ := placement.outside_is_frame index.val outside
      apply Fin.ext
      change (row index.val).val = (column index.val).val
      rw [← atIndex]
      exact (placement.split_frame_value row frame).symm.trans
        ((congrArg (fun basis => (basis frame).val) same).trans
          (placement.split_frame_value column frame))
    · intro same
      funext frame
      let outside : {wire : Fin caller.systemCount //
          wire ∈ (Finset.univ.map placement.position)ᶜ} :=
        ⟨placement.positions (.inr frame), Finset.mem_compl.mpr (placement.frameOutside frame)⟩
      have coordinate := congrFun same outside
      apply Fin.ext
      exact (placement.split_frame_value row frame).trans
        ((congrArg Fin.val coordinate).trans (placement.split_frame_value column frame).symm)
  apply Subtype.ext
  funext row column
  rw [UnitaryCircuit.operatorAt_entry]
  change UnitaryOperator.prodTensor operator (1 : UnitaryOperator placement.frame.register)
    (placement.basis row) (placement.basis column) = _
  rw [UnitaryOperator.prodTensor_apply]
  change operator (placement.basis row).1 (placement.basis column).1 *
      (1 : HilbertOperator placement.frame.register) (placement.basis row).2
        (placement.basis column).2 = _
  rw [Matrix.one_apply, selected row, selected column]
  simp only [complement]

end

end QuantumAlg.ContextEmbedding
