/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Recorded.Base
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.Frequencies

/-! # Reindex full outcome fibers by the actual stored frequency, preserving the arithmetic mask -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution
open scoped BigOperators

noncomputable section

private lemma observed_frequency_surjective {Tag Frequency : Type} [Finite Tag]
    (sameCount : Tag ≃ Frequency) (observed : Tag → Frequency)
    (injective : Function.Injective observed) :
    Function.Surjective observed := by
  let induced : Tag → Tag := sameCount.symm ∘ observed
  have oneToOne : Function.Injective induced := sameCount.symm.injective.comp injective
  intro frequency
  obtain ⟨tag, same⟩ := Finite.surjective_of_injective oneToOne (sameCount.symm frequency)
  exact ⟨tag, sameCount.symm.injective same⟩

private def stored_frequency_mask_equiv {Tag Frequency Mask : Type} [Finite Tag]
    (sameCount : Tag ≃ Frequency) (observed : Mask → Tag → Frequency)
    (injective : ∀ mask, Function.Injective (observed mask)) :
    Tag × Mask ≃ Frequency × Mask :=
  let actual (mask : Mask) := Equiv.ofBijective (observed mask)
    ⟨injective mask, observed_frequency_surjective sameCount (observed mask) (injective mask)⟩
  { toFun := fun pair => (observed pair.2 pair.1, pair.2)
    invFun := fun pair => ((actual pair.2).symm pair.1, pair.2)
    left_inv := fun pair => Prod.ext ((actual pair.2).symm_apply_apply pair.1) rfl
    right_inv := fun pair => Prod.ext ((actual pair.2).apply_symm_apply pair.1) rfl }

private lemma reindex_actual_retained_outcomes {R : Register}
    {C D Before After : Type} [Fintype C] [Fintype D] [Fintype Before] [Fintype After]
    {input : ExecutionState C R} (actual : MeasuredColumnBlocks C D Before input)
    (reindex : Before ≃ After) (returned : D) :
    (actual.output.block returned).matrix = ∑ entry, ∑ outcome,
      @ite (HilbertOperator R) (actual.record entry (reindex.symm outcome) = returned)
        (actual.decide _ _)
        (actual.operator entry (reindex.symm outcome) * (input.block entry).matrix *
          (actual.operator entry (reindex.symm outcome)).conjTranspose) 0 := by
  refine (actual.actual returned).trans (Finset.sum_congr rfl fun entry _ => ?_)
  refine Fintype.sum_equiv reindex _ _ fun outcome => ?_
  rw [reindex.symm_apply_apply]

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
