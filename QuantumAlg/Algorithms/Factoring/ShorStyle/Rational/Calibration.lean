/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Probability
import all QuantumAlg.Util.Real.CapacityCalibration

/-! # The original positive retry count with a rational failure target -/

namespace QuantumAlg.Factoring.ShorStyle.Rational

open Canonical

noncomputable section

/-- The original rational endpoint runs at least one attempt, including at target one. -/
def effectiveTarget (width : Nat) (target : Real) : Real :=
  min target (1 - 1 / (48 * (width : Real)))

lemma effectiveTarget_le (width : Nat) (target : Real) :
    effectiveTarget width target ≤ target := min_le_left _ _

lemma effectiveTarget_pos {width : Nat} (positive : 0 < width) {target : Real}
    (targetPositive : 0 < target) : 0 < effectiveTarget width target :=
  lt_min targetPositive (CapacityCalibration.shor_failure_between_zero_one positive).1

/-- Capping the target at one-attempt failure preserves the original positive floor on rounds. -/
lemma effectiveTarget_count {width : Nat} (positive : 0 < width) {target : Real}
    (targetPositive : 0 < target) :
    CapacityCalibration.shorCount width (effectiveTarget width target) =
      max 1 (CapacityCalibration.shorCount width target) := by
  let failure : Real := 1 - 1 / (48 * (width : Real))
  obtain ⟨failurePositive, failureSmall⟩ :=
    CapacityCalibration.shor_failure_between_zero_one positive
  change 0 < failure at failurePositive
  change failure < 1 at failureSmall
  change CapacityCalibration.shorCount width (min target failure) = _
  by_cases small : target ≤ failure
  · rw [min_eq_left small, max_eq_right]
    apply Nat.ceil_pos.mpr
    exact div_pos_of_neg_of_neg (Real.log_neg targetPositive (small.trans_lt failureSmall))
      (Real.log_neg failurePositive failureSmall)
  · have large : failure ≤ target := le_of_not_ge small
    have logNegative := Real.log_neg failurePositive failureSmall
    have atMostOne : CapacityCalibration.shorCount width target ≤ 1 := by
      apply Nat.ceil_le.mpr
      norm_num only [Nat.cast_one]
      apply (div_le_iff_of_neg logNegative).2
      simpa only [one_mul] using (Real.log_le_log failurePositive large)
    rw [min_eq_right large, max_eq_left atMostOne]
    change ⌈Real.log failure / Real.log failure⌉₊ = 1
    rw [div_self logNegative.ne]
    norm_num

/-- The effective capacity target uses exactly the original rational schedule. -/
lemma effectiveTarget_original_count {N : Nat} (source : Input N)
    (budget : FailureBudget) (admitted : budget.WellFormed) :
    CapacityCalibration.shorCount (modulusBits N) (effectiveTarget (modulusBits N) budget.value) =
      retryCount N budget := by
  have failure : (sourceFailureBudget N).value =
      (1 - 1 / (48 * (modulusBits N : Real)) : Real) := by
    rw [Probability.sourceFailureBudget_value source]
    simp only [sourceSuccessDenominator, Nat.cast_mul, Nat.cast_ofNat]
  have reciprocal (rate : FailureBudget) :
      (rate.failureDenominator : Real) / (rate.failureNumerator : Real) = rate.value⁻¹ := by
    simp [FailureBudget.value]
  rw [effectiveTarget_count source.modulusBits_pos (budget.value_pos admitted)]
  simp only [retryCount, FailureBudget.retryCountFor, FailureBudget.retryExponentFor,
    CapacityCalibration.shorCount, reciprocal, Real.log_inv, neg_div_neg_eq, failure]


/-- The original rational unit failure target retains one actual paid attempt. -/
lemma original_unit_calibration (N : Nat) : retryCount N ⟨1, 1⟩ = 1 := by
  simp [retryCount, FailureBudget.retryCountFor, FailureBudget.retryExponentFor]

end

end QuantumAlg.Factoring.ShorStyle.Rational
