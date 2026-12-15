/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Fourier
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.CrossSum

/-! # The complete same-record cross term at the two-stream Fourier observation -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open QuantumAlg.EllipticCurve.FullRange
open QuantumAlg.EllipticCurve.FullRange.FreeWidth
open scoped BigOperators

noncomputable section

attribute [local instance] Classical.decEq
attribute [local irreducible] branchEffect readoutCoefficient

private lemma same_mask_fourier_cross {width : Nat} {Output Reference : Register}
    (evaluate : Branch width → Output.Index) (event : Branch width → Bool)
    {Mask Label : Type} [Fintype Mask]
    (weight : Branch width → Mask → ℂ)
    (label : Branch width → Mask → BranchIndex width Reference → Label)
    (left right : BranchIndex width Reference)
    (normal : ∀ frequency, ∑ mask, ‖weight frequency mask‖ ^ 2 = 1)
    (sameLabels : ∀ frequency mask, event frequency = true →
      (label frequency mask left = label frequency mask right ↔
        evaluate left.1 = evaluate right.1 ∧ left.2 = right.2)) :
    (∑ frequency : Branch width, ∑ mask : Mask,
      if event frequency = true ∧ label frequency mask left = label frequency mask right then
        star (weight frequency mask * readoutCoefficient width frequency left.1) *
          (weight frequency mask * readoutCoefficient width frequency right.1)
      else 0) =
      (branchEffect width Output evaluate event Reference).matrix left right := by
  let ideal := branch_effect_frequency_cross width Output evaluate event Reference left right
  refine Eq.trans ?_ ideal.symm
  dsimp only [idealFrequencyCross]
  apply complete_same_mask_outcomes
  · exact normal
  · exact sameLabels

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
