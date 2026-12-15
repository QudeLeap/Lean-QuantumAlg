/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.State.Normalized
import all QuantumAlg.Primitives.EllipticCurve.FullRange.Group

/-! # Pair-span support and the finite output register at a generator power -/

namespace QuantumAlg.EllipticCurve

open FullRange.FreeWidth (groupLabel groupRegister)

noncomputable section

private def TestSupportedOnPair {R : Register} (test : NormalizedVector R)
    (left right : R.Index) : Prop :=
  ∀ row : R.Index, row ≠ left ∧ row ≠ right → test row = 0

private def group_labels_at_generator_power {G : Type} [Group G]
    (width : Nat) (problem : FiniteCyclicDLP.KnownOrderProblem G) (power : Nat) :=
  groupLabel width problem (problem.generator ^ power)

private def pair_output_register {G : Type} [group : Group G]
    (width : Nat) (problem : @QuantumAlg.FiniteCyclicDLP.KnownOrderProblem G group)
    (power : Nat) : Register :=
  @groupRegister G group width problem (problem.generator ^ power)

end

end QuantumAlg.EllipticCurve
