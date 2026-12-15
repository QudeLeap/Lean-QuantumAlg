/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Calibration
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Controller
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.TotientCalibration
import Mathlib.Data.Nat.Size

/-!
# Arithmetic widths of the native retry controller

Both prefix accumulators are bounded by the completed denominator because
their prime factors are at least one and the represented order fits the
phase register. This also bounds both power bases.
-/

namespace QuantumAlg.FiniteCyclicDLP.Binary.RetryController

open scoped BigOperators

lemma baseBits_le_powerBits (width phaseWidth : Nat) :
    baseBits width phaseWidth ≤ powerBits width phaseWidth := by
  unfold powerBits
  have capacity : 0 < retryCapacity width := by unfold retryCapacity; positivity
  exact (Nat.le_mul_of_pos_right _ capacity).trans (by omega)

lemma smallPrimes_nodup (width : Nat) : (smallPrimes width).Nodup :=
  List.Nodup.filter _ List.nodup_range

lemma mem_smallPrimes {width prime : Nat} :
    prime ∈ smallPrimes width ↔ prime ≤ 2 * width ∧ Nat.Prime prime := by
  simp only [smallPrimes, List.mem_filter, List.mem_range, decide_eq_true_eq, Nat.lt_succ_iff]

lemma selectedPrimes_eq_factors {order width : Nat} (positive : 0 < order) :
    ((smallPrimes width).filter (fun p => decide (p ∣ order))).toFinset =
      smallOrderPrimeFactors order width := by
  ext prime
  simp only [List.mem_toFinset, List.mem_filter, mem_smallPrimes, decide_eq_true_eq,
    mem_smallOrderPrimeFactors positive]
  tauto

lemma count_fits {width index : Nat} (within : index ≤ retryCapacity width) :
    index < 2 ^ countBits width :=
  within.trans_lt (Nat.size_le.mp le_rfl)

lemma prime_fits {width phaseWidth prime : Nat} (member : prime ∈ smallPrimes width) :
    prime < 2 ^ powerBits width phaseWidth := by
  have enough : width + 1 ≤ powerBits width phaseWidth := by
    have bound := baseBits_le_powerBits width phaseWidth
    unfold baseBits at bound
    omega
  calc
    prime ≤ 2 * width := (mem_smallPrimes.mp member).1
    _ < 2 * 2 ^ width := Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by decide)
    _ = 2 ^ (width + 1) := by rw [pow_succ, Nat.mul_comm]
    _ ≤ 2 ^ powerBits width phaseWidth := Nat.pow_le_pow_right Nat.zero_lt_two enough

lemma denominator_fits {order width phaseWidth : Nat} (positive : 0 < order)
    (orderFits : order ≤ 2 ^ width) :
    cappedRetryDenominator order width phaseWidth < 2 ^ baseBits width phaseWidth := by
  unfold cappedRetryDenominator baseBits
  have factors := (cappedTotientDenominator_le_order (width := width) positive).trans orderFits
  calc
    4 * (2 ^ phaseWidth) ^ 2 * cappedTotientDenominator order width ≤
        4 * (2 ^ phaseWidth) ^ 2 * 2 ^ width := Nat.mul_le_mul_left _ factors
    _ = 2 ^ (2 * phaseWidth + width + 2) := by
      rw [← pow_mul, pow_add _ _ 2, pow_add, Nat.mul_comm phaseWidth 2]
      ring
    _ < 2 ^ (2 * phaseWidth + width + 3) :=
      (Nat.pow_lt_pow_iff_right Nat.one_lt_two).2 (by omega)

lemma prefix_words_fit {order width phaseWidth : Nat} (positive : 0 < order)
    (orderFits : order ≤ 2 ^ width) (phaseFits : order ≤ 2 ^ phaseWidth)
    (factors : Finset Nat) (included : factors ⊆ smallOrderPrimeFactors order width) :
    order ^ 2 * (∏ prime ∈ factors, (prime - 1)) < 2 ^ powerBits width phaseWidth ∧
      4 * (2 ^ phaseWidth) ^ 2 * (∏ prime ∈ factors, prime) < 2 ^ powerBits width phaseWidth := by
  have productBound : (∏ prime ∈ factors, prime) ≤ cappedTotientDenominator order width := by
    apply Nat.le_of_dvd (cappedTotientDenominator_pos order width)
    exact Finset.prod_dvd_prod_of_subset _ _ id included
  have numeratorBound : (∏ prime ∈ factors, (prime - 1)) ≤ ∏ prime ∈ factors, prime :=
    Finset.prod_le_prod (fun p _ => Nat.sub_le p 1)
  have denominatorBound :
      4 * (2 ^ phaseWidth) ^ 2 * (∏ prime ∈ factors, prime) ≤
        cappedRetryDenominator order width phaseWidth :=
    Nat.mul_le_mul_left _ productBound
  have fits : cappedRetryDenominator order width phaseWidth < 2 ^ powerBits width phaseWidth :=
    (denominator_fits positive orderFits).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (baseBits_le_powerBits width phaseWidth))
  refine ⟨?_, denominatorBound.trans_lt fits⟩
  calc
    order ^ 2 * (∏ prime ∈ factors, (prime - 1)) ≤
        (2 ^ phaseWidth) ^ 2 * (∏ prime ∈ factors, prime) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left phaseFits _) numeratorBound
    _ ≤ 4 * (2 ^ phaseWidth) ^ 2 * (∏ prime ∈ factors, prime) := by
      rw [Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by decide)
    _ < 2 ^ powerBits width phaseWidth := denominatorBound.trans_lt fits

lemma scaled_power_fits {order width phaseWidth index : Nat} (positive : 0 < order)
    (orderFits : order ≤ 2 ^ width) (within : index ≤ retryCapacity width)
    {base : Nat} (baseLe : base ≤ cappedRetryDenominator order width phaseWidth) :
    3 * base ^ index < 2 ^ powerBits width phaseWidth :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left baseLe _)).trans_lt
    (retryPower_fits (denominator_fits positive orderFits) within)

end QuantumAlg.FiniteCyclicDLP.Binary.RetryController
