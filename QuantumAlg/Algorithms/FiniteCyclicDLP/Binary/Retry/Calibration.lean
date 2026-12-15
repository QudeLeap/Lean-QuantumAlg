/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Amplification.Model
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Amplification
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Probability
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Integer
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.TotientCalibration
import all QuantumAlg.Algorithms.Factoring.Common
import all QuantumAlg.Util.NumberTheory.EulerTotientBounds

/-!
# Bounded integer calibration of the binary Fourier sample

The two natural accumulators from the small-prime scan determine a rational
lower bound for the original selected event. The least passing integer retry
index fits a width-only capacity and is bounded by the previously certified
exact-totient count. The phase-margin estimate pays for the capped prime scan.
-/

namespace QuantumAlg.FiniteCyclicDLP.Binary

open Factoring

noncomputable section

universe u

variable {G : Type u} [Group G]

/-- Numerator of the rational floor certified by the small-prime scan. -/
def cappedRetryNumerator (order width : Nat) : Nat :=
  order ^ 2 * cappedTotientNumerator order width

/-- Denominator of the rational floor certified by the small-prime scan. -/
def cappedRetryDenominator (order width phaseWidth : Nat) : Nat :=
  4 * (2 ^ phaseWidth) ^ 2 * cappedTotientDenominator order width

/-- The runtime integer count is specified solely by the represented order
and the independent register sizes. -/
def cappedRetryCount (order width phaseWidth : Nat) : Nat :=
  integerRetryCount (cappedRetryNumerator order width)
    (cappedRetryDenominator order width phaseWidth) (retryCapacity width)

private lemma cappedRetryDenominator_pos (order width phaseWidth : Nat) :
    0 < cappedRetryDenominator order width phaseWidth := by
  have positive := cappedTotientDenominator_pos order width
  unfold cappedRetryDenominator
  positivity

private lemma cappedRetryNumerator_le_denominator (P : KnownOrderProblem G) :
    cappedRetryNumerator P.order (groupWidth P) ≤
      cappedRetryDenominator P.order (groupWidth P) (OrderPreparation.width P) := by
  have orderFits : P.order ≤ 2 ^ OrderPreparation.width P := order_le_fourierModulus P
  have scaled := Nat.mul_le_mul (Nat.pow_le_pow_left orderFits 2)
    (cappedTotientNumerator_le_denominator P.order (groupWidth P))
  unfold cappedRetryNumerator cappedRetryDenominator
  exact scaled.trans (by
    rw [Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by decide))

private lemma attemptFloor_eq_order_product (P : KnownOrderProblem G) :
    attemptFloor P = (P.order : ℝ) * P.order.totient / (4 * (fourierModulus P : ℝ) ^ 2) := by
  simp only [attemptFloor, fourierModulus, OrderPreparation.width,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

private lemma capped_floor_eq_product (P : KnownOrderProblem G) :
    (cappedRetryNumerator P.order (groupWidth P) : ℝ) /
        cappedRetryDenominator P.order (groupWidth P) (OrderPreparation.width P) =
      (P.order : ℝ) ^ 2 * (cappedTotientRatio P.order (groupWidth P) : ℝ) /
        (4 * (fourierModulus P : ℝ) ^ 2) := by
  have fraction :
      (cappedTotientRatio P.order (groupWidth P) : ℝ) =
        (cappedTotientNumerator P.order (groupWidth P) : ℝ) /
          cappedTotientDenominator P.order (groupWidth P) := by
    simpa only [Rat.cast_div, Rat.cast_natCast] using
      congrArg (Rat.cast : ℚ → ℝ) (cappedTotientRatio_eq_fraction P.order (groupWidth P))
  rw [fraction]
  unfold cappedRetryNumerator cappedRetryDenominator fourierModulus
  simp only [OrderPreparation.width, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

private lemma capped_floor_bounds (P : KnownOrderProblem G) (nontrivial : P.order ≠ 1) :
    let pStar := (cappedRetryNumerator P.order (groupWidth P) : ℝ) /
      cappedRetryDenominator P.order (groupWidth P) (OrderPreparation.width P)
    attemptFloor P ≤ pStar ∧ pStar ≤ 2 * attemptFloor P := by
  have widthPositive : 0 < groupWidth P := by
    exact Nat.clog_pos Nat.one_lt_two (by have := P.order_pos; omega)
  have fits : P.order ≤ 2 ^ groupWidth P := Nat.le_pow_clog Nat.one_lt_two _
  obtain ⟨lower, upper⟩ := cappedTotientRatio_bounds P.order_pos widthPositive fits
  have lowerReal :
      (P.order.totient : ℝ) / P.order ≤ (cappedTotientRatio P.order (groupWidth P) : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).2 lower
  have upperReal :
      (cappedTotientRatio P.order (groupWidth P) : ℝ) ≤
        2 * ((P.order.totient : ℝ) / P.order) := by
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_ofNat]
      using (Rat.cast_le (K := ℝ)).2 upper
  have orderPositive : (0 : ℝ) < P.order := by exact_mod_cast P.order_pos
  have lowerScaled := mul_le_mul_of_nonneg_left lowerReal (sq_nonneg (P.order : ℝ))
  have upperScaled := mul_le_mul_of_nonneg_left upperReal (sq_nonneg (P.order : ℝ))
  have cancel : (P.order : ℝ) ^ 2 * ((P.order.totient : ℝ) / P.order) =
      (P.order : ℝ) * P.order.totient := by
    have nonzero := orderPositive.ne'
    field_simp
  rw [cancel] at lowerScaled
  rw [mul_left_comm ((P.order : ℝ) ^ 2) 2, cancel] at upperScaled
  have positive : (0 : ℝ) < 4 * (fourierModulus P : ℝ) ^ 2 := by
    unfold fourierModulus
    positivity
  dsimp only
  rw [capped_floor_eq_product, attemptFloor_eq_order_product]
  refine ⟨(div_le_div_iff_of_pos_right positive).mpr lowerScaled, ?_⟩
  rw [← mul_div_assoc]
  exact (div_le_div_iff_of_pos_right positive).mpr upperScaled

private lemma attemptFloor_ge_inverse_width (P : KnownOrderProblem G) :
    1 / (2304 * (groupWidth P + 1 : ℝ)) ≤ attemptFloor P := by
  have fitted : P.order ≤ 2 ^ groupWidth P := Nat.le_pow_clog Nat.one_lt_two _
  have size := (Nat.size_le_size fitted).trans_eq Nat.size_pow
  have totient : P.order ≤ P.order.totient * (groupWidth P + 1) :=
    (NumberTheory.self_le_totient_mul_size P.order P.order_pos).trans
      (Nat.mul_le_mul_left _ size)
  have totientReal : (P.order : ℝ) ≤ (P.order.totient : ℝ) * (groupWidth P + 1) := by
    exact_mod_cast totient
  have fft : fourierModulus P ≤ 24 * P.order := by
    simpa [oversampledOrder, fourierOversamplingFactor, ← Nat.mul_assoc] using
      (fourierModulus_lt_twice_oversampledOrder P).le
  have fftReal : (fourierModulus P : ℝ) ≤ 24 * (P.order : ℝ) := by exact_mod_cast fft
  have fftPositive : (0 : ℝ) < fourierModulus P := by unfold fourierModulus; positivity
  have orderPositive : (0 : ℝ) < P.order := by exact_mod_cast P.order_pos
  rw [attemptFloor_eq_order_product]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  rw [one_mul]
  calc
    4 * (fourierModulus P : ℝ) ^ 2 ≤ 4 * (24 * (P.order : ℝ)) ^ 2 := by
      gcongr
    _ = 2304 * (P.order : ℝ) * (P.order : ℝ) := by ring
    _ ≤ 2304 * (P.order : ℝ) * ((P.order.totient : ℝ) * (groupWidth P + 1)) :=
      mul_le_mul_of_nonneg_left totientReal (by positivity)
    _ = (P.order : ℝ) * P.order.totient * (2304 * (groupWidth P + 1 : ℝ)) := by ring

private lemma cappedRetryCapacity_passes (P : KnownOrderProblem G) (nontrivial : P.order ≠ 1) :
    retryPasses (cappedRetryNumerator P.order (groupWidth P))
      (cappedRetryDenominator P.order (groupWidth P) (OrderPreparation.width P))
      (retryCapacity (groupWidth P)) := by
  apply retryCapacity_passes _ _ _ (cappedRetryDenominator_pos _ _ _)
    (cappedRetryNumerator_le_denominator P)
  exact (attemptFloor_ge_inverse_width P).trans (capped_floor_bounds P nontrivial).1

lemma cappedRetryCount_le_capacity (P : KnownOrderProblem G) (nontrivial : P.order ≠ 1) :
    cappedRetryCount P.order (groupWidth P) (OrderPreparation.width P) ≤
      retryCapacity (groupWidth P) :=
  (integerRetryCount_spec _ _ _ (cappedRetryCapacity_passes P nontrivial)).1

/-- The selected integer count already certifies the final two-thirds target
under the calibrated per-round floor. -/
lemma cappedRetryCount_failure_le_third (P : KnownOrderProblem G) (nontrivial : P.order ≠ 1) :
    (1 - (cappedRetryNumerator P.order (groupWidth P) : ℝ) /
      cappedRetryDenominator P.order (groupWidth P) (OrderPreparation.width P)) ^
        cappedRetryCount P.order (groupWidth P) (OrderPreparation.width P) ≤ 1 / 3 :=
  (retryPasses_iff_failure _ _ _ (cappedRetryDenominator_pos _ _ _)
    (cappedRetryNumerator_le_denominator P)).1
    (integerRetryCount_spec _ _ _ (cappedRetryCapacity_passes P nontrivial)).2.1

/-- The integer comparison terminates at or before the old exact-totient count. -/
lemma cappedRetryCount_le_sampleCount (P : KnownOrderProblem G) (nontrivial : P.order ≠ 1) :
    cappedRetryCount P.order (groupWidth P) (OrderPreparation.width P) ≤ sampleCount P := by
  by_contra late
  have earlier : sampleCount P <
      cappedRetryCount P.order (groupWidth P) (OrderPreparation.width P) :=
    lt_of_not_ge late
  have old : (1 - attemptFloor P) ^ sampleCount P ≤ (1 : ℝ) / 3 := by
    have castFloor : Canonical.attemptFloor P = attemptFloor P := rfl
    have packed := FailureBudget.retryFailurePowerForReal_le
      (Canonical.sourceFailureBudget P) FailureBudget.oneThird
      (Canonical.sourceFailureBudget_strictlyWellFormed P) FailureBudget.oneThird_wellFormed
    change (Canonical.sourceFailureBudget P).value ^
      Canonical.retryCountForBudget P FailureBudget.oneThird ≤
        FailureBudget.oneThird.value at packed
    rw [← sampleCount_eq_canonical, Canonical.sourceFailureBudget_value, castFloor,
      FailureBudget.oneThird_value] at packed
    exact packed
  have denominator : 0 < (cappedRetryDenominator P.order (groupWidth P)
      (OrderPreparation.width P) : ℝ) := by
    exact_mod_cast (cappedRetryDenominator_pos
      P.order (groupWidth P) (OrderPreparation.width P))
  have bounded : (cappedRetryNumerator P.order (groupWidth P) : ℝ) ≤
      cappedRetryDenominator P.order (groupWidth P) (OrderPreparation.width P) := by
    exact_mod_cast (cappedRetryNumerator_le_denominator P)
  have pass := (retryPasses_iff_failure _ _ (sampleCount P)
    (cappedRetryDenominator_pos _ _ _) (cappedRetryNumerator_le_denominator P)).2 (by
      refine (pow_le_pow_left₀ ?_ (sub_le_sub_left (capped_floor_bounds P nontrivial).1 1)
        _).trans old
      exact sub_nonneg.mpr ((div_le_one denominator).2 bounded))
  have spec := integerRetryCount_spec _ _ _ (cappedRetryCapacity_passes P nontrivial)
  exact spec.2.2 _ earlier pass

variable [Fintype G]

omit [Fintype G] in
/-- The small-prime calibration lies below the selected-event mass of the
actual binary Born law. -/
lemma cappedRetryFloor_le_actual (P : KnownOrderProblem G) (nontrivial : P.order ≠ 1)
    (expansion : OrderExpansion P.order) (secret : Input P) :
    ENNReal.ofReal ((cappedRetryNumerator P.order (groupWidth P) : ℝ) /
      cappedRetryDenominator P.order (groupWidth P) (OrderPreparation.width P)) ≤
      (outcomePMF P expansion).toOuterMeasure {outcome | Probability.SelectedOutcome P
        secret outcome} := by
  have positive : 0 ≤ attemptFloor P := by unfold attemptFloor; positivity
  apply le_trans _ (binary_selected_probability_threefold P expansion secret)
  rw [← ENNReal.ofReal_nsmul]
  apply ENNReal.ofReal_le_ofReal
  rw [nsmul_eq_mul]
  refine (capped_floor_bounds P nontrivial).2.trans ?_
  norm_num
  linarith

end

end QuantumAlg.FiniteCyclicDLP.Binary
