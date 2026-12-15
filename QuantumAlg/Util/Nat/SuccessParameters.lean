/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import Mathlib.Data.Nat.Basic

/-!
# Scalar cutoff and rounded-count implications

These facts concern natural-number parameters only. Relating an actual
program's call count, exceptional rows or probabilities to these parameters
is a separate obligation. No circuit, execution or probability claim occurs.
-/

namespace QuantumAlg.SuccessParameters

/-- A fixed four-bit scalar margin. -/
public def shiftedWidth (s : Nat) : Nat := s + 4

/-- The fixed subgroup cutoff expressed in the declared scalar capacity. -/
public def subgroupCutoff (s : Nat) : Nat := 1 + 4096 * shiftedWidth s

/-- The finite small-order scan allowance at that capacity. -/
public def smallScanBound (s : Nat) : Nat := min (subgroupCutoff s) (2 ^ s)

public lemma cutoff_lower (s : Nat) : 16385 ≤ subgroupCutoff s := by
  unfold subgroupCutoff shiftedWidth
  omega

/-- A large-branch comparison forces the untruncated cutoff below the order. -/
public lemma cutoff_lt_of_large (s r : Nat) (fits : r ≤ 2 ^ s)
    (large : smallScanBound s < r) : subgroupCutoff s < r := by
  unfold smallScanBound at large
  omega

public lemma four_le_of_large (s r : Nat) (fits : r ≤ 2 ^ s)
    (large : smallScanBound s < r) : 4 ≤ s := by
  have cutoff := cutoff_lt_of_large s r fits large
  have lower := cutoff_lower s
  by_contra small
  have short : s ≤ 3 := by omega
  have power : 2 ^ s ≤ 8 := by
    calc
      2 ^ s ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) short
      _ = 8 := by decide
  omega

public lemma eight_le_shifted_of_large (s r : Nat) (fits : r ≤ 2 ^ s)
    (large : smallScanBound s < r) : 8 ≤ shiftedWidth s := by
  have lower := four_le_of_large s r fits large
  unfold shiftedWidth
  omega

public lemma order_gt_32768_of_large (s r : Nat) (fits : r ≤ 2 ^ s)
    (large : smallScanBound s < r) : 32768 < r := by
  have width := eight_le_shifted_of_large s r fits large
  have cutoff := cutoff_lt_of_large s r fits large
  unfold subgroupCutoff at cutoff
  omega

/-- The first stronger capacity bound uses only the smallest possible cutoff. -/
public lemma fourteen_le_of_large (s r : Nat) (fits : r ≤ 2 ^ s)
    (large : smallScanBound s < r) : 14 ≤ s := by
  have cutoff := cutoff_lt_of_large s r fits large
  have lower := cutoff_lower s
  by_contra small
  have short : s ≤ 13 := by omega
  have power : 2 ^ s ≤ 8192 := by
    calc
      2 ^ s ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) short
      _ = 8192 := by decide
  omega

/-- Capacities through sixteen cannot exceed their own small-branch allowance. -/
public lemma seventeen_le_of_large (s r : Nat) (fits : r ≤ 2 ^ s)
    (large : smallScanBound s < r) : 17 ≤ s := by
  have previous := fourteen_le_of_large s r fits large
  have cutoff := cutoff_lt_of_large s r fits large
  by_contra small
  have short : s ≤ 16 := by omega
  have power : 2 ^ s ≤ 65536 := by
    calc
      2 ^ s ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) short
      _ = 65536 := by decide
  unfold subgroupCutoff shiftedWidth at cutoff
  omega

public lemma twentyone_le_shifted_of_large (s r : Nat) (fits : r ≤ 2 ^ s)
    (large : smallScanBound s < r) : 21 ≤ shiftedWidth s := by
  have lower := seventeen_le_of_large s r fits large
  unfold shiftedWidth
  omega

public lemma cutoff_ge_86017_of_large (s r : Nat) (fits : r ≤ 2 ^ s)
    (large : smallScanBound s < r) : 86017 ≤ subgroupCutoff s := by
  have width := twentyone_le_shifted_of_large s r fits large
  unfold subgroupCutoff
  omega

public lemma order_gt_86017_of_large (s r : Nat) (fits : r ≤ 2 ^ s)
    (large : smallScanBound s < r) : 86017 < r := by
  have lower := cutoff_ge_86017_of_large s r fits large
  have cutoff := cutoff_lt_of_large s r fits large
  omega

public lemma order_gt_65536_of_large (s r : Nat) (fits : r ≤ 2 ^ s)
    (large : smallScanBound s < r) : 65536 < r := by
  have lower := order_gt_86017_of_large s r fits large
  omega

/-- A scalar ceiling bound, valid from the stated eight-unit margin onward. -/
public lemma rounded_sixteenth_bound (t : Nat) (margin : 8 ≤ t) :
    8 * ((t + 15) / 16) ≤ t := by
  omega

/-- A conditional arithmetic implication, with no claim about an actual call count. -/
public lemma conditional_count_bound (t L : Nat) (margin : 8 ≤ t)
    (count : L ≤ 4 * ((t + 15) / 16)) : 8 * L ≤ 4 * t := by
  have rounded := rounded_sixteenth_bound t margin
  omega

end QuantumAlg.SuccessParameters
