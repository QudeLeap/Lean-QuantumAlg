/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.Gate.Effect.BasisSlice
import all QuantumAlg.Core.Base.Gate.Effect.FixedInput
import all QuantumAlg.Core.Base.Tensor.Certified

/-! # Conditioning on the actual paid local ket preserves both good matrix entries -/

namespace QuantumAlg.Execution

noncomputable section

private lemma paired_physical_ket_input_support {Physical Source : Register}
    (physical : Physical.Index) (source : NormalizedVector Source) (left right : Source.Index)
    (support : ∀ index, index ≠ left ∧ index ≠ right → source index = 0)
    (index : (Physical.prod Source).Index)
    (outside : index ≠ (physical, left) ∧ index ≠ (physical, right)) :
    NormalizedVector.prodTensor (NormalizedVector.ket physical) source index = 0 := by
  rcases index with ⟨localIndex, sourceIndex⟩
  rw [NormalizedVector.prodTensor_apply, NormalizedVector.ket_apply]
  by_cases same : localIndex = physical
  · subst localIndex
    have noLeft : sourceIndex ≠ left := fun equal =>
      outside.1 (congrArg (Prod.mk physical) equal)
    have noRight : sourceIndex ≠ right := fun equal =>
      outside.2 (congrArg (Prod.mk physical) equal)
    rw [support sourceIndex ⟨noLeft, noRight⟩, mul_zero]
  · rw [ite_eq_right same, zero_mul]

private lemma basis_slice_pair_entry {Physical Source : Register}
    (effect : Effect (Physical.prod Source)) (physical : Physical.Index)
    (left right : Source.Index) :
    (effect.basisSliceEffect physical).matrix left right =
      effect.matrix (physical, left) (physical, right) := rfl

end

end QuantumAlg.Execution
