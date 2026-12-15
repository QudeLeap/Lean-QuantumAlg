/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise

/-! # Integer operands of the existing range preparation
A native right-shift scan obtains the exact normalized denominator at the
current set bit. The old real source angle uses the same ratio.
-/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open scoped BigOperators

private lemma range_powers_sum (bound : Nat) :
    (∑ j ∈ Finset.range bound, (2 : Nat) ^ j) + 1 = 2 ^ bound := by
  induction bound with
  | zero => simp
  | succ bound ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega

private lemma bit_prefix_split {count : Nat} (ell : Fin count → Nat)
    (increasing : StrictMono ell) (index : Fin count) :
    let total := ∑ j : Fin count, (2 : Nat) ^ ell j
    let lowMass := ∑ j : Fin count, if j < index then (2 : Nat) ^ ell j else 0
    lowMass < 2 ^ ell index ∧
      2 ^ ell index ∣ (total - lowMass) ∧
      2 ^ ell index ≤ total - lowMass := by
  let lower := (Finset.univ : Finset (Fin count)).filter (· < index)
  let upper := (Finset.univ : Finset (Fin count)).filter (fun j => ¬ j < index)
  have partition := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Fin count))) (p := (· < index))
    (f := fun j => (2 : Nat) ^ ell j)
  change
    (∑ j ∈ lower, (2 : Nat) ^ ell j) + (∑ j ∈ upper, (2 : Nat) ^ ell j) = _ at partition
  have prefixEq :
      (∑ j : Fin count, if j < index then (2 : Nat) ^ ell j else 0) =
        ∑ j ∈ lower, (2 : Nat) ^ ell j :=
    by simp only [lower, Finset.sum_filter]
  have residualEq :
      (∑ j : Fin count, (2 : Nat) ^ ell j) -
        (∑ j ∈ lower, (2 : Nat) ^ ell j) = ∑ j ∈ upper, (2 : Nat) ^ ell j := by
    rw [← partition]
    omega
  dsimp only
  rw [prefixEq, residualEq]
  refine ⟨?_, ?_, ?_⟩
  · have inRange : lower.image ell ⊆ Finset.range (ell index) := by
      intro bit member
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp member
      exact Finset.mem_range.mpr (increasing (Finset.mem_filter.mp hj).2)
    calc
      (∑ j ∈ lower, (2 : Nat) ^ ell j)
          = ∑ bit ∈ lower.image ell, (2 : Nat) ^ bit :=
            (Finset.sum_image (fun _ _ _ _ same => increasing.injective same)).symm
      _ ≤ ∑ bit ∈ Finset.range (ell index), (2 : Nat) ^ bit :=
        Finset.sum_le_sum_of_subset inRange
      _ < 2 ^ ell index := by
        have sum := range_powers_sum (ell index)
        omega
  · exact Finset.dvd_sum (fun j hj =>
      Nat.pow_dvd_pow 2 (increasing.monotone (not_lt.mp (Finset.mem_filter.mp hj).2)))
  · exact Finset.single_le_sum (f := fun j => (2 : Nat) ^ ell j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_irrefl _⟩)

private lemma shift_eq_aligned_residual {total lowMass bit : Nat}
    (below : lowMass < 2 ^ bit) (divides : 2 ^ bit ∣ total - lowMass) (prefixLe : lowMass ≤ total) :
    total >>> bit = (total - lowMass) / 2 ^ bit := by
  rw [Nat.shiftRight_eq_div_pow]
  obtain ⟨quotient, residual⟩ := divides
  have reconstruction : total = lowMass + 2 ^ bit * quotient := by omega
  have positive : 0 < (2 : Nat) ^ bit := Nat.two_pow_pos _
  rw [residual, Nat.mul_comm, Nat.mul_div_left _ positive]
  rw [reconstruction, Nat.add_mul_div_left _ _ positive, Nat.div_eq_of_lt below, zero_add]

/-- The word read by the paid scan on the left set bit of this gap. -/
public def denominator {order : Nat} (expansion : OrderExpansion order)
    (gap : Fin expansion.gaps) : Nat :=
  order >>> expansion.ell (leftIndex expansion gap)

private lemma split_at_gap {order : Nat} (expansion : OrderExpansion order)
    (gap : Fin expansion.gaps) :
    let weight := 2 ^ expansion.ell (leftIndex expansion gap)
    prefixMass expansion gap < weight ∧
      weight ∣ (order - prefixMass expansion gap) ∧
      weight ≤ order - prefixMass expansion gap := by
  have split := bit_prefix_split expansion.ell expansion.ell_strict (leftIndex expansion gap)
  simpa only [← expansion.sum_powers, prefixMass, Fin.lt_def, leftIndex] using split

/-- Actual repeated right shifts give exactly the integer residual over the current bit. -/
public lemma denominator_eq_residual {order : Nat} (expansion : OrderExpansion order)
    (gap : Fin expansion.gaps) :
    denominator expansion gap =
      (order - prefixMass expansion gap) / 2 ^ expansion.ell (leftIndex expansion gap) := by
  obtain ⟨below, divides, residual⟩ := split_at_gap expansion gap
  unfold denominator
  exact shift_eq_aligned_residual below divides (by omega)

/-- Every actually emitted rotation reads a positive denominator. -/
public lemma denominator_pos {order : Nat} (expansion : OrderExpansion order)
    (gap : Fin expansion.gaps) : 0 < denominator expansion gap := by
  rw [denominator_eq_residual]
  apply Nat.div_pos (split_at_gap expansion gap).2.2
  exact Nat.two_pow_pos _

/-- The source's exact squared cosine is one divided by the actual integer operand. -/
public lemma source_ratio_eq_inverse_denominator {order : Nat}
    (expansion : OrderExpansion order) (gap : Fin expansion.gaps) :
    ((2 ^ expansion.ell (leftIndex expansion gap) : Nat) : Real) /
        ((order - prefixMass expansion gap : Nat) : Real) =
      1 / (denominator expansion gap : Real) := by
  let weight := 2 ^ expansion.ell (leftIndex expansion gap)
  have weightPositive : 0 < weight := Nat.two_pow_pos _
  have residual : weight * denominator expansion gap = order - prefixMass expansion gap := by
    rw [denominator_eq_residual, Nat.mul_div_cancel' (split_at_gap expansion gap).2.1]
  change (weight : Real) / ((order - prefixMass expansion gap : Nat) : Real) = _
  rw [← residual, Nat.cast_mul]
  field_simp [show (weight : Real) ≠ 0 from by exact_mod_cast weightPositive.ne']

/-- The full literal rotation angle is the one from the original source. -/
public lemma sourceAngle_eq_integer_angle {order : Nat} (expansion : OrderExpansion order)
    (gap : Fin expansion.gaps) :
    sourceAngle expansion gap = -2 * Real.arccos
      (Real.sqrt (1 / (denominator expansion gap : Real))) := by
  rw [sourceAngle, source_ratio_eq_inverse_denominator]

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
