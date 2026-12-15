/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Schedule.Order
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Prefix.Order

/-! # Original idle slots and exact low Hadamards for powers of two -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

private lemma powerPositive (exponent : Nat) : 0 < 2 ^ exponent :=
  Nat.pow_pos (by decide)

private lemma power_has_no_gaps (exponent : Nat) :
    (OrderExpansion.canonical (2 ^ exponent) (powerPositive exponent)).gaps = 0 := by
  change (2 ^ exponent).bitIndices.length - 1 = 0
  simp

private lemma power_first (exponent : Nat) :
    (OrderExpansion.canonical (2 ^ exponent) (powerPositive exponent)).first = exponent := by
  by_contra different
  have present := canonicalFirst_present (powerPositive exponent)
  rw [Nat.testBit_two_pow_of_ne (Ne.symm different)] at present
  contradiction

/-- Every ordinary gap slot is idle for a power of two, including order one. -/
lemma slotPairs_filter_power {width exponent : Nat} (fits : 2 ^ exponent < 2 ^ (width + 1)) :
    (slotPairs width).filter (activePredicate (2 ^ exponent)) = [] := by
  rw [slotPairs_filter_eq_original (powerPositive exponent) fits]
  exact List.eq_nil_iff_length_eq_zero.mpr (by
    rw [List.length_ofFn, power_has_no_gaps])

/-- A power of two has no initial X and exactly the lower Hadamards. -/
lemma power_prefix_flags (exponent index : Nat) :
    ((2 ^ exponent).testBit index && !(decide ((2 ^ exponent) % 2 ^ index = 0))) = false ∧
      ((!(2 ^ exponent).testBit index) && decide ((2 ^ exponent) % 2 ^ index = 0)) =
        decide (index < exponent) := by
  constructor
  · apply Bool.eq_false_iff.mpr
    intro selected
    obtain ⟨gap, _⟩ := (initialXFlag_iff_original (powerPositive exponent)).mp selected
    exact (Nat.not_lt_zero gap.val) (gap.isLt.trans_eq (power_has_no_gaps exponent))
  · apply Bool.eq_iff_iff.mpr
    rw [lowHadamardFlag_iff_original (powerPositive exponent), decide_eq_true_eq, power_first]

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
