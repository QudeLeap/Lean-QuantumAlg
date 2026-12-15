/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.StoredFrequency

/-! # The same complete measured matrices can be indexed by their own returned frequencies -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical.Window

noncomputable section

private def rename_recorded_outcomes {R : Register}
    {C D Before After : Type} [Fintype C] [Fintype D] [Fintype Before] [Fintype After]
    {input : ExecutionState C R} (actual : MeasuredColumnBlocks C D Before input)
    (reindex : Before ≃ After) : MeasuredColumnBlocks C D After input where
  output := actual.output
  decide := actual.decide
  record entry outcome := actual.record entry (reindex.symm outcome)
  operator entry outcome := actual.operator entry (reindex.symm outcome)
  actual := reindex_actual_retained_outcomes actual reindex

private lemma stored_frequency_mask_equiv_emitted {Frequency Tag Mask : Type} [Finite Tag]
    (size : Tag ≃ Frequency) (observed : Mask → Tag → Frequency)
    (injection : ∀ mask, Function.Injective (observed mask))
    (index : Frequency × Mask) :
    observed ((stored_frequency_mask_equiv size observed injection).symm index).2
      ((stored_frequency_mask_equiv size observed injection).symm index).1 = index.1 := by
  exact congrArg Prod.fst ((stored_frequency_mask_equiv size observed injection).apply_symm_apply
    index)

private lemma stored_frequency_mask_equiv_keeps_mask {Frequency Tag Mask : Type} [Finite Tag]
    (size : Tag ≃ Frequency) (observed : Mask → Tag → Frequency)
    (injection : ∀ mask, Function.Injective (observed mask))
    (index : Frequency × Mask) :
    ((stored_frequency_mask_equiv size observed injection).symm index).2 = index.2 := rfl

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
