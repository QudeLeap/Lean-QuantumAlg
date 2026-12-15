/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Range

/-!
# Ceiling logarithms from a fixed sequence of strict power thresholds

The mathematical count records one increment for each tested power strictly
below the input. A fixed-capacity runtime program can implement those tests
without treating the input as a compilation parameter. This module provides
only numerical facts; it supplies neither execution nor resource claims.
-/

namespace QuantumAlg.RuntimeWidth

/-- Number of successful strict power-of-two tests among the first fixed positions. -/
public def thresholdCount (number : Nat) : Nat → Nat
  | 0 => 0
  | count + 1 => thresholdCount number count + if 2 ^ count < number then 1 else 0

/-- The strict comparison, including input zero, is the exact ceiling-log cutoff. -/
public lemma runtimeWidth_threshold_iff (number position : Nat) :
    2 ^ position < number ↔ position < Nat.clog 2 number :=
  (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).symm

/-- Every finite prefix counts precisely the available positions below the ceiling logarithm. -/
public lemma runtimeWidth_count_eq_min (number count : Nat) :
    thresholdCount number count = min count (Nat.clog 2 number) := by
  induction count with
  | zero => simp [thresholdCount]
  | succ count ih =>
      rw [thresholdCount, ih]
      by_cases inside : count < Nat.clog 2 number
      · have threshold : 2 ^ count < number :=
          (runtimeWidth_threshold_iff number count).mpr inside
        have before : min count (Nat.clog 2 number) = count :=
          Nat.min_eq_left (Nat.le_of_lt inside)
        have after : min (count + 1) (Nat.clog 2 number) = count + 1 :=
          Nat.min_eq_left (Nat.succ_le_of_lt inside)
        simp only [ite_eq_left threshold, before, after]
      · have threshold : ¬2 ^ count < number := by
          intro matched
          exact inside ((runtimeWidth_threshold_iff number count).mp matched)
        have before : min count (Nat.clog 2 number) = Nat.clog 2 number :=
          Nat.min_eq_right (Nat.le_of_not_gt inside)
        have after : min (count + 1) (Nat.clog 2 number) = Nat.clog 2 number :=
          Nat.min_eq_right ((Nat.le_of_not_gt inside).trans (Nat.le_succ count))
        simp only [ite_eq_right threshold, before, after, Nat.add_zero]

/-- A list fold over fixed increasing positions has the same exact increment count. -/
public lemma runtimeWidth_count_foldl (number count seed : Nat) :
    (List.range count).foldl
      (fun current position => current + if 2 ^ position < number then 1 else 0) seed =
      seed + thresholdCount number count := by
  induction count with
  | zero => simp [thresholdCount]
  | succ count ih =>
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, ih, thresholdCount, Nat.add_assoc]

/-- A fixed count of threshold positions is always a genuine upper bound. -/
public lemma runtimeWidth_count_le_positions (number count : Nat) :
    thresholdCount number count ≤ count := by
  rw [runtimeWidth_count_eq_min]
  exact Nat.min_le_left _ _

/-- Truncating the threshold list cannot exceed the actual ceiling logarithm. -/
public lemma runtimeWidth_count_le_clog (number count : Nat) :
    thresholdCount number count ≤ Nat.clog 2 number := by
  rw [runtimeWidth_count_eq_min]
  exact Nat.min_le_right _ _

/-- All thresholds needed by an input bounded by the fixed capacity are present. -/
public lemma runtimeWidth_count_eq_clog_of_le_pow {number capacity : Nat}
    (fits : number ≤ 2 ^ capacity) :
    thresholdCount number capacity = Nat.clog 2 number := by
  rw [runtimeWidth_count_eq_min]
  exact Nat.min_eq_right (Nat.clog_le_of_le_pow fits)

/-- Every value of a complete fixed-width word has its exact ceiling logarithm counted. -/
public lemma runtimeWidth_count_eq_clog_of_lt_pow {number width : Nat}
    (fits : number < 2 ^ width) :
    thresholdCount number width = Nat.clog 2 number :=
  runtimeWidth_count_eq_clog_of_le_pow fits.le

/-- An extra storage bit preserves the original public modulus-capacity bound. -/
public lemma runtimeWidth_count_extraBit_eq_clog {number capacity : Nat}
    (fits : number ≤ 2 ^ capacity) :
    thresholdCount number (capacity + 1) = Nat.clog 2 number := by
  rw [runtimeWidth_count_eq_min]
  exact Nat.min_eq_right ((Nat.clog_le_of_le_pow fits).trans (Nat.le_succ capacity))

/-- Inputs at the public modulus boundary still return a count within that capacity. -/
public lemma runtimeWidth_count_extraBit_le_capacity {number capacity : Nat}
    (fits : number ≤ 2 ^ capacity) :
    thresholdCount number (capacity + 1) ≤ capacity :=
  (runtimeWidth_count_le_clog number (capacity + 1)).trans (Nat.clog_le_of_le_pow fits)

/-- The untruncated count fits in an equal-width result word, even for an empty width. -/
public lemma runtimeWidth_count_lt_word_modulus (number width : Nat) :
    thresholdCount number width < 2 ^ width :=
  (runtimeWidth_count_le_positions number width).trans_lt width.lt_two_pow_self

/-- Input zero performs no successful strict threshold test at any capacity. -/
public lemma runtimeWidth_count_zero (capacity : Nat) :
    thresholdCount 0 capacity = 0 := by
  simp only [runtimeWidth_count_eq_min, Nat.clog_zero_right, Nat.min_zero]

/-- Input one has ceiling logarithm zero at every capacity. -/
public lemma runtimeWidth_count_one (capacity : Nat) :
    thresholdCount 1 capacity = 0 := by
  simp only [runtimeWidth_count_eq_min, Nat.clog_one_right, Nat.min_zero]

/-- Exact powers return their exponent rather than the width of their successor. -/
public lemma runtimeWidth_count_power (exponent count : Nat) :
    thresholdCount (2 ^ exponent) count = min count exponent := by
  rw [runtimeWidth_count_eq_min, Nat.clog_pow 2 exponent (by decide : 1 < 2)]

/-- The largest valid modulus uses the public capacity, despite its extra storage bit. -/
public lemma runtimeWidth_count_power_boundary (capacity : Nat) :
    thresholdCount (2 ^ capacity) (capacity + 1) = capacity := by
  rw [runtimeWidth_count_power]
  exact Nat.min_eq_right (Nat.le_succ capacity)

end QuantumAlg.RuntimeWidth
