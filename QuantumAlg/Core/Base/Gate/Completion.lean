/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.Gate.Basic

/-! # Selected-column completion from the unchanged native action. -/

noncomputable section

namespace QuantumAlg.HilbertOperator

lemma column_completion_of_vector {R : Register}
    (native : HilbertOperator R) (prediction : HilbertVector R) (basis row : R.Index)
    (selected domain : Prop) (allowed : ¬selected ∨ domain)
    (vector : domain → applyVec native (NormalizedVector.ket basis) = prediction) :
    native row basis = @ite ℂ selected (Classical.propDecidable selected)
      (prediction row) (native row basis) := by
  classical
  symm
  apply ite_eq_right_iff.mpr
  intro marked
  symm
  exact (applyVec_ket native basis row).symm.trans
    (congrArg (fun value : HilbertVector R => value row)
      (vector (allowed.resolve_left (not_not_intro marked))))

end QuantumAlg.HilbertOperator

end
