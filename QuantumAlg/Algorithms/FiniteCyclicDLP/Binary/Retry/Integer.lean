/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Integer calibration for the two-thirds recovery target

The recurrence starts both powers at one. Each active update multiplies each
power by its fixed base. The scan stops at the first comparison that certifies
failure at most one third. The arithmetic envelopes cover every active update.
-/

namespace QuantumAlg.FiniteCyclicDLP.Binary

/-- Width-only maximum number of active comparisons after the initial test. -/
def retryCapacity (width : Nat) : Nat :=
  4608 * (width + 1)

/-- Integer test for the one-third failure budget at a given index. -/
def retryPasses (numerator denominator index : Nat) : Prop :=
  3 * (denominator - numerator) ^ index ≤ denominator ^ index

private def retryScanFrom (miss denominator missPower denominatorPower : Nat) :
    Nat → Nat
  | 0 => 0
  | remaining + 1 =>
      if 3 * missPower ≤ denominatorPower then 0
      else 1 + retryScanFrom miss denominator
        (missPower * miss) (denominatorPower * denominator) remaining

/-- First passing retry index if the last admissible index passes. -/
def integerRetryCount (numerator denominator capacity : Nat) : Nat :=
  retryScanFrom (denominator - numerator) denominator 1 1 capacity

private lemma retryScanFrom_spec (miss denominator start capacity : Nat)
    (last : 3 * miss ^ (start + capacity) ≤ denominator ^ (start + capacity)) :
    let extra := retryScanFrom miss denominator (miss ^ start) (denominator ^ start) capacity
    extra ≤ capacity ∧
      3 * miss ^ (start + extra) ≤ denominator ^ (start + extra) ∧
      ∀ earlier < extra, ¬ 3 * miss ^ (start + earlier) ≤ denominator ^ (start + earlier) := by
  induction capacity generalizing start with
  | zero => exact ⟨by simp [retryScanFrom], last, by simp [retryScanFrom]⟩
  | succ capacity ih =>
      by_cases pass : 3 * miss ^ start ≤ denominator ^ start
      · simp [retryScanFrom, pass]
      · have indices : start + 1 + capacity = start + (capacity + 1) := by omega
        have later := ih (start + 1) (by simpa only [indices] using last)
        dsimp only at later ⊢
        rw [retryScanFrom, ite_eq_right pass, ← pow_succ, ← pow_succ]
        obtain ⟨fits, success, least⟩ := later
        refine ⟨by omega, ?_, ?_⟩
        · simpa only [Nat.add_assoc] using success
        · intro earlier less
          cases earlier with
          | zero => simpa only [Nat.add_zero] using pass
          | succ earlier =>
              have earlierFits : earlier <
                  retryScanFrom miss denominator (miss ^ (start + 1))
                    (denominator ^ (start + 1)) capacity := by omega
              simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
                using least earlier earlierFits

lemma integerRetryCount_spec (numerator denominator capacity : Nat)
    (last : retryPasses numerator denominator capacity) :
    let count := integerRetryCount numerator denominator capacity
    count ≤ capacity ∧ retryPasses numerator denominator count ∧
      ∀ earlier < count, ¬ retryPasses numerator denominator earlier := by
  simpa only [integerRetryCount, retryPasses, Nat.zero_add, pow_zero] using
    retryScanFrom_spec (denominator - numerator) denominator 0 capacity
      (by simpa only [retryPasses, Nat.zero_add] using last)

lemma retryPasses_iff_failure (numerator denominator index : Nat)
    (positive : 0 < denominator) (ordered : numerator ≤ denominator) :
    retryPasses numerator denominator index ↔
      (1 - (numerator : ℝ) / denominator) ^ index ≤ 1 / 3 := by
  have denominatorPositive : (0 : ℝ) < denominator := by exact_mod_cast positive
  have miss :
      1 - (numerator : ℝ) / denominator =
        ((denominator - numerator : Nat) : ℝ) / denominator := by
    rw [Nat.cast_sub ordered, sub_div, div_self denominatorPositive.ne']
  rw [miss, div_pow, div_le_iff₀ (pow_pos denominatorPositive _)]
  have scaled :
      (((denominator - numerator : Nat) : ℝ) ^ index ≤
          1 / 3 * (denominator : ℝ) ^ index) ↔
        3 * (((denominator - numerator : Nat) : ℝ) ^ index) ≤
          (denominator : ℝ) ^ index := by
    constructor <;> intro inequality <;> linarith only [inequality]
  rw [scaled, retryPasses]
  exact_mod_cast Iff.rfl

/-- The bounded scan includes a passing index at the promised floor. -/
lemma retryCapacity_passes (width numerator denominator : Nat)
    (positive : 0 < denominator) (ordered : numerator ≤ denominator)
    (floor : 1 / (2304 * (width + 1 : ℝ)) ≤ (numerator : ℝ) / denominator) :
    retryPasses numerator denominator (retryCapacity width) := by
  apply (retryPasses_iff_failure numerator denominator (retryCapacity width) positive ordered).2
  let p := (numerator : ℝ) / denominator
  have pLeOne : p ≤ 1 := by
    exact (div_le_one (by exact_mod_cast positive)).2 (by exact_mod_cast ordered)
  have product : 2 ≤ (retryCapacity width : ℝ) * p := by
    have factor : (0 : ℝ) < 2304 * (width + 1 : ℝ) := by positivity
    have sufficient : 1 ≤ p * (2304 * (width + 1 : ℝ)) :=
      (div_le_iff₀ factor).1 floor
    calc
      (2 : ℝ) = 2 * 1 := (mul_one _).symm
      _ ≤ 2 * (p * (2304 * (width + 1 : ℝ))) :=
        mul_le_mul_of_nonneg_left sufficient (by norm_num)
      _ = (retryCapacity width : ℝ) * p := by
        simp only [retryCapacity, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
        ring
  have expAtTwo : Real.exp (-2) ≤ (1 : ℝ) / 3 := by
    rw [Real.exp_neg, ← one_div]
    have exponent := Real.add_one_le_exp (2 : ℝ)
    norm_num at exponent
    exact one_div_le_one_div_of_le (by norm_num) exponent
  calc
    (1 - p) ^ retryCapacity width ≤ Real.exp (-p) ^ retryCapacity width :=
      pow_le_pow_left₀ (sub_nonneg.mpr pLeOne)
        (by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-p)) _
    _ = Real.exp (-((retryCapacity width : ℝ) * p)) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (neg_le_neg product)
    _ ≤ 1 / 3 := expAtTwo

/-- All power accumulators and the scaled left comparator operand fit in
baseBits times capacity plus two bits. -/
lemma retryPower_fits {denominator baseBits index capacity : Nat}
    (denominatorFits : denominator < 2 ^ baseBits) (within : index ≤ capacity) :
    3 * denominator ^ index < 2 ^ (baseBits * capacity + 2) := by
  have bound : denominator ^ index ≤ 2 ^ (baseBits * capacity) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left denominatorFits.le _).trans
      (Nat.pow_le_pow_right (by positivity) within)
  have positive : 0 < 2 ^ (baseBits * capacity) := by positivity
  rw [pow_add]
  omega

end QuantumAlg.FiniteCyclicDLP.Binary
