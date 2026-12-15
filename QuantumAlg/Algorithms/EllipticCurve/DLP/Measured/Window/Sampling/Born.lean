/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module

import all QuantumAlg.Algorithms.EllipticCurve.DLP.Recovery.FullRange.FreeWidth.Floor
import all QuantumAlg.Core.Base.Gate.Effect.Bounds
import all QuantumAlg.Primitives.EllipticCurve.FullRange.Group
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Calibration

/-! # The original seeded group experiment bounds the complete good-density event -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling

noncomputable section

open ClassicalRoutines.EllipticCurve FullRange FullRange.FreeWidth
open FiniteCyclicDLP.Canonical.Probability (SecretInput)

/-- On the original paired source, good-matrix agreement gives exactly the calibrated payoff. -/
lemma recoverablePayoff_le_weight_of_good_matrix {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (input : SecretInput (ECDLP.Canonical.problem witness.instanceData))
    (seed : witness.curve.curve.GroupPoint)
    {Reference : Register} (reference : NormalizedVector Reference)
    (measured : Effect ((Geometry.branchRegister (scalarWidth + 4)).prod Reference)) :
    let problem := ECDLP.Canonical.problem witness.instanceData
    let width := scalarWidth + 4
    let steps := windowCount width + windowCount width
    let selected := Source.originalWindowSelected width
    let addend := fun branch step => Source.originalWindowAddend witness branch step
    letI : NeZero problem.order := ⟨problem.order_ne_zero⟩
    let ideal := branchEffect width (groupRegister width problem seed)
      (groupLabel width problem seed) (recoverableEvent width input.secret) Reference
    (∀ left right : ((Geometry.branchRegister width).prod Reference).Index,
      left.1 ∈ admissibleBranches width steps selected addend seed →
      right.1 ∈ admissibleBranches width steps selected addend seed →
      measured.matrix left right = ideal.matrix left right) →
    recoverablePayoff witness seed ≤
      measured.weight (DensityOperator.ofPure (Geometry.sourceState width reference)) := by
  intro problem width steps selected addend ideal agreement
  let : NeZero problem.order := ⟨problem.order_ne_zero⟩
  have extra : 16 * problem.order ≤ 2 ^ width :=
    oversampling_of_capacity scalarWidth problem.order witness.order_le_capacity
  have fits : problem.order ≤ 2 ^ width := by omega
  have pointwise := effect_lower_of_good_matrix width (groupRegister width problem seed)
    (groupLabel width problem seed) input.secret (cyclicGroupLabel width problem seed fits)
    (cyclicGroupLabel_injective width problem seed fits)
    (groupLabel_fiber width problem seed fits input) extra steps selected addend seed
    reference measured agreement
  exact max_le (Effect.weight_nonneg _ _) pointwise

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling
