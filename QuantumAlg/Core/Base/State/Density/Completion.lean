/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.State.Density.BasisSupport

/-! # Conjugation on the complete selected/native support union. -/

noncomputable section

namespace QuantumAlg.DensityOperator

lemma conjugation_completion_on_domain {R : Register} (density : DensityOperator R)
    (native completed : HilbertOperator R) (selected domain : R.Index → Prop)
    (supported : ∀ basis, selected basis → ¬domain basis → density.matrix basis basis = 0)
    (columns : ∀ basis, (¬selected basis ∨ domain basis) →
      ∀ row, native row basis = completed row basis) :
    native * density.matrix * native.conjTranspose =
      completed * density.matrix * completed.conjTranspose := by
  classical
  apply conjugation_eq_on_basis_support density (fun basis => ¬selected basis ∨ domain basis)
  · intro basis outside
    have marked : selected basis := by
      by_contra absent
      exact outside (Or.inl absent)
    exact supported basis marked (fun rejected => outside (Or.inr rejected))
  · exact columns

end QuantumAlg.DensityOperator

end
