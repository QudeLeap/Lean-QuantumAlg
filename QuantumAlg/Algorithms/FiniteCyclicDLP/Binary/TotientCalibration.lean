/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Util.NumberTheory.EulerTotientBounds
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A finite small-prime calibration for the source Fourier event

The factors omitted by a width-bounded prime scan contribute a product
between one half and one. The runtime controller can use the numerator and
denominator of this finite scan without computing the full totient.
-/

namespace QuantumAlg.FiniteCyclicDLP.Binary

open scoped BigOperators

private def primePenalty (prime : Nat) : ℚ := (prime : ℚ)⁻¹

/-- The prime list needed for the calibration has a capacity-only bound. -/
def smallOrderPrimeFactors (order width : Nat) : Finset Nat :=
  order.primeFactors.filter (· ≤ 2 * width)

/-- The exact rational success calibration contributed by the small prime factors. -/
def cappedTotientRatio (order width : Nat) : ℚ :=
  ∏ prime ∈ smallOrderPrimeFactors order width, (1 - primePenalty prime)

/-- Numerator of the capped fraction before reduction. -/
def cappedTotientNumerator (order width : Nat) : Nat :=
  ∏ prime ∈ smallOrderPrimeFactors order width, (prime - 1)

/-- Denominator of the capped fraction before reduction. -/
def cappedTotientDenominator (order width : Nat) : Nat :=
  ∏ prime ∈ smallOrderPrimeFactors order width, prime

lemma mem_smallOrderPrimeFactors {order width prime : Nat} (positive : 0 < order) :
    prime ∈ smallOrderPrimeFactors order width ↔
      Nat.Prime prime ∧ prime ∣ order ∧ prime ≤ 2 * width := by
  simp [smallOrderPrimeFactors, Nat.mem_primeFactors, positive.ne', and_assoc]

lemma cappedTotientRatio_eq_fraction (order width : Nat) :
    cappedTotientRatio order width =
      (cappedTotientNumerator order width : ℚ) / cappedTotientDenominator order width := by
  unfold cappedTotientRatio cappedTotientNumerator cappedTotientDenominator
  rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro prime member
  have factor : prime ∈ order.primeFactors := (Finset.mem_filter.mp member).1
  have primeFact := Nat.prime_of_mem_primeFactors factor
  have nonzero : (prime : ℚ) ≠ 0 := by exact_mod_cast primeFact.ne_zero
  rw [Nat.cast_sub primeFact.one_le, Nat.cast_one, sub_div, div_self nonzero]
  simp only [primePenalty, one_div]

lemma cappedTotientDenominator_pos (order width : Nat) :
    0 < cappedTotientDenominator order width := by
  exact Finset.prod_pos (fun _ member =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp member).1).pos)

lemma cappedTotientDenominator_le_order {order width : Nat} (positive : 0 < order) :
    cappedTotientDenominator order width ≤ order := by
  have divides : cappedTotientDenominator order width ∣
      ∏ prime ∈ order.primeFactors, prime :=
    Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)
  exact Nat.le_of_dvd positive (divides.trans (Nat.prod_primeFactors_dvd order))

lemma cappedTotientNumerator_le_denominator (order width : Nat) :
    cappedTotientNumerator order width ≤ cappedTotientDenominator order width := by
  exact Finset.prod_le_prod (fun prime _ => Nat.sub_le prime 1)

private lemma one_sub_sum_le_product {ι : Type} (indices : Finset ι) (penalty : ι → ℚ)
    (nonneg : ∀ i ∈ indices, 0 ≤ penalty i) (atMostOne : ∀ i ∈ indices, penalty i ≤ 1) :
    1 - (∑ i ∈ indices, penalty i) ≤ ∏ i ∈ indices, (1 - penalty i) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp
  | insert head tail absent induction =>
      simp only [Finset.sum_insert absent, Finset.prod_insert absent]
      have nonnegTail : ∀ i ∈ tail, 0 ≤ penalty i :=
        fun i member => nonneg i (Finset.mem_insert_of_mem member)
      have positiveHead := nonneg head (Finset.mem_insert_self head tail)
      have boundedHead := atMostOne head (Finset.mem_insert_self head tail)
      have scaled := mul_le_mul_of_nonneg_left
        (induction nonnegTail (fun i member => atMostOne i (Finset.mem_insert_of_mem member)))
        (sub_nonneg.mpr boundedHead)
      have cross : 0 ≤ penalty head * ∑ i ∈ tail, penalty i :=
        mul_nonneg positiveHead (Finset.sum_nonneg nonnegTail)
      exact (by nlinarith only [cross] :
        1 - (penalty head + ∑ i ∈ tail, penalty i) ≤
          (1 - penalty head) * (1 - ∑ i ∈ tail, penalty i)).trans scaled

private lemma distinct_primes_le_capacity {order width : Nat}
    (positive : 0 < order) (fits : order ≤ 2 ^ width) :
    order.primeFactors.card ≤ width := by
  have powers :
      2 ^ order.primeFactors.card ≤ ∏ prime ∈ order.primeFactors, prime :=
    Finset.pow_card_le_prod order.primeFactors id 2
      (fun _ member => (Nat.prime_of_mem_primeFactors member).two_le)
  have product : (∏ prime ∈ order.primeFactors, prime) ≤ order :=
    Nat.le_of_dvd positive (Nat.prod_primeFactors_dvd order)
  by_contra exceeds
  have greater : width < order.primeFactors.card := by omega
  exact (not_lt_of_ge (powers.trans (product.trans fits)))
    ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mpr greater)

/-- Scanning primes up to twice the capacity approximates the totient fraction
from above by at most a factor of two. -/
lemma cappedTotientRatio_bounds {order width : Nat}
    (positive : 0 < order) (widthPositive : 0 < width) (fits : order ≤ 2 ^ width) :
    (order.totient : ℚ) / order ≤ cappedTotientRatio order width ∧
      cappedTotientRatio order width ≤ 2 * ((order.totient : ℚ) / order) := by
  let large := order.primeFactors.filter (fun prime => ¬ prime ≤ 2 * width)
  have card : large.card ≤ width :=
    (Finset.card_filter_le _ _).trans (distinct_primes_le_capacity positive fits)
  have budget (prime : Nat) (member : prime ∈ large) :
      primePenalty prime ≤ ((2 * width : Nat) : ℚ)⁻¹ := by
    have exceeds := Nat.lt_of_not_ge (Finset.mem_filter.mp member).2
    unfold primePenalty
    simpa only [one_div] using
      (one_div_le_one_div_of_le
        (by exact_mod_cast Nat.mul_pos (by decide : 0 < 2) widthPositive)
        (by exact_mod_cast exceeds.le) :
        1 / (prime : ℚ) ≤ 1 / ((2 * width : Nat) : ℚ))
  have nonnegative (prime : Nat) (_ : prime ∈ order.primeFactors) :
      0 ≤ primePenalty prime := by
    unfold primePenalty
    positivity
  have bounded (prime : Nat) (member : prime ∈ order.primeFactors) :
      primePenalty prime ≤ 1 := by
    unfold primePenalty
    simpa only [one_div, inv_one] using
      (one_div_le_one_div_of_le (by norm_num)
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors member).one_le) :
        1 / (prime : ℚ) ≤ 1 / 1)
  have sumBound : (∑ prime ∈ large, primePenalty prime) ≤ (1 : ℚ) / 2 := by
    calc
      (∑ prime ∈ large, primePenalty prime) ≤
          ∑ _prime ∈ large, ((2 * width : Nat) : ℚ)⁻¹ :=
        Finset.sum_le_sum budget
      _ = (large.card : ℚ) * ((2 * width : Nat) : ℚ)⁻¹ := by simp
      _ ≤ (width : ℚ) * ((2 * width : Nat) : ℚ)⁻¹ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)
      _ = 1 / 2 := by
        push_cast
        have nonzero : (width : ℚ) ≠ 0 := by exact_mod_cast widthPositive.ne'
        field_simp
  let omitted := ∏ prime ∈ large, (1 - primePenalty prime)
  have omittedLower : (1 / 2 : ℚ) ≤ omitted := by
    apply le_trans (b := 1 - ∑ prime ∈ large, primePenalty prime)
    · linarith
    · exact one_sub_sum_le_product large primePenalty
        (fun p h => nonnegative p (Finset.mem_filter.mp h).1)
        (fun p h => bounded p (Finset.mem_filter.mp h).1)
  have omittedUpper : omitted ≤ 1 :=
    Finset.prod_le_one₀ (fun p h => sub_nonneg.mpr (bounded p (Finset.mem_filter.mp h).1))
      (fun p h => sub_le_self _ (nonnegative p (Finset.mem_filter.mp h).1))
  have capNonnegative : 0 ≤ cappedTotientRatio order width :=
    Finset.prod_nonneg fun p h => sub_nonneg.mpr (bounded p (Finset.mem_filter.mp h).1)
  have fraction :
      (order.totient : ℚ) / order = cappedTotientRatio order width * omitted := by
    have nonzero : (order : ℚ) ≠ 0 := by exact_mod_cast positive.ne'
    change _ = (∏ p ∈ order.primeFactors.filter (· ≤ 2 * width), (1 - primePenalty p)) *
      ∏ p ∈ large, (1 - primePenalty p)
    rw [show (∏ p ∈ order.primeFactors.filter (· ≤ 2 * width), (1 - primePenalty p)) *
        ∏ p ∈ large, (1 - primePenalty p) = ∏ p ∈ order.primeFactors, (1 - primePenalty p) from
      Finset.prod_filter_mul_prod_filter_not _ _ _]
    rw [div_eq_iff nonzero, mul_comm]
    exact Nat.totient_eq_mul_prod_factors order
  rw [fraction]
  constructor
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left omittedUpper capNonnegative
  · have scaled := mul_le_mul_of_nonneg_left omittedLower capNonnegative
    linarith

end QuantumAlg.FiniteCyclicDLP.Binary
