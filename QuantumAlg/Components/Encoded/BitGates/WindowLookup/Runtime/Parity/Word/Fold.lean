/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity

/-! # Adjacent-block parity reductions for complete and partially filled words -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeParity.Word

/-- Combine adjacent parity blocks, keeping the result at the lower endpoint. -/
def combine (x distance : Nat) : Nat := x ^^^ (x >>> distance)

lemma combine_lt {w x : Nat} (within : x < 2 ^ w) (distance : Nat) :
    combine x distance < 2 ^ w := by
  apply Nat.xor_lt_two_pow within
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) within

/-- Logical right shift never contributes to the top bit of the accumulator. -/
lemma combine_top {w x : Nat} (within : x < 2 ^ w) {distance : Nat}
    (positive : 0 < distance) :
    (combine x distance).testBit (w - 1) = x.testBit (w - 1) := by
  have high : x < 2 ^ (distance + (w - 1)) :=
    Nat.lt_of_lt_of_le within (Nat.pow_le_pow_right (by decide) (by omega))
  rw [combine, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_lt_two_pow high,
    Bool.xor_false]

/-- The last two parity positions are zero and the highest power strictly below the width. -/
def rounds (w : Nat) : Nat := (w - 1).log2

lemma rounds_pos {w : Nat} (wide : 3 ≤ w) : 0 < rounds w := by
  have ne : w - 1 ≠ 0 := by omega
  change 1 ≤ (w - 1).log2
  rw [Nat.le_log2 ne, Nat.pow_one]
  omega

lemma midpoint_lt {w : Nat} (wide : 2 ≤ w) : 2 ^ rounds w < w := by
  have ne : w - 1 ≠ 0 := by omega
  exact Nat.lt_of_le_of_lt (Nat.log2_self_le ne) (by omega)

lemma padded_width (w : Nat) : w ≤ 2 ^ rounds w + 2 ^ rounds w := by
  have cover : w - 1 < 2 ^ (rounds w + 1) := Nat.lt_log2_self
  rw [Nat.pow_succ] at cover
  omega

def foldWord (x : Nat) : Nat → Nat
  | 0 => x
  | k + 1 => combine (foldWord x k) (2 ^ k)

lemma foldWord_lt {w x : Nat} (within : x < 2 ^ w) (k : Nat) :
    foldWord x k < 2 ^ w := by
  induction k with
  | zero => exact within
  | succ k ih => exact combine_lt ih _

lemma foldWord_top {w x : Nat} (within : x < 2 ^ w) (k : Nat) :
    (foldWord x k).testBit (w - 1) = x.testBit (w - 1) := by
  induction k with
  | zero => rfl
  | succ k ih => exact (combine_top (foldWord_lt within k) (Nat.two_pow_pos k)).trans ih

private def block (x offset n : Nat) : Bool :=
  (List.range n).foldr (fun i acc => x.testBit (offset + i) ^^ acc) false

private lemma block_double (x offset n : Nat) :
    block x offset (n + n) = (block x offset n ^^ block x (offset + n) n) := by
  have xorAcc (l : List Nat) (acc : Bool) :
      l.foldr (fun i t => x.testBit (offset + i) ^^ t) acc =
        (l.foldr (fun i t => x.testBit (offset + i) ^^ t) false ^^ acc) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.foldr_cons, ih]
      exact (Bool.xor_assoc _ _ _).symm
  unfold block
  rw [List.range_add, List.foldr_append, xorAcc, List.foldr_map]
  simp only [Nat.add_assoc]

private lemma combine_block {x y n : Nat} (h : ∀ j, y.testBit j = block x j n) :
    ∀ j, (combine y n).testBit j = block x j (n + n) := by
  intro j
  rw [combine, Nat.testBit_xor, Nat.testBit_shiftRight, h, h, block_double, Nat.add_comm n j]

private lemma foldWord_block (x k : Nat) :
    ∀ j, (foldWord x k).testBit j = block x j (2 ^ k) := by
  induction k with
  | zero =>
    intro j
    change x.testBit j = (x.testBit (j + 0) ^^ false)
    simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_two]
    exact combine_block ih

lemma foldWord_parity (x k : Nat) :
    ((foldWord x k).testBit 0 ^^ (foldWord x k).testBit (2 ^ k)) =
      (List.range (2 ^ k + 2 ^ k)).foldr (fun i acc => x.testBit i ^^ acc) false := by
  rw [foldWord_block, foldWord_block]
  have doubled := block_double x 0 (2 ^ k)
  rw [Nat.zero_add] at doubled
  rw [← doubled]
  simp only [block, Nat.zero_add]

private lemma padding {x w : Nat} (fits : x < 2 ^ w) {n : Nat} (le : w ≤ n) :
    (List.range n).foldr (fun i acc => x.testBit i ^^ acc) false =
      (List.range w).foldr (fun i acc => x.testBit i ^^ acc) false := by
  induction n, le using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    have high := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le fits
      (Nat.pow_le_pow_right Nat.zero_lt_two h))
    simpa only [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, high,
      Bool.false_xor] using ih

/-- Logical right shift pads the incomplete last block with zeros. The midpoint may itself
be the highest stored bit, and the temporary destination still receives this original bit. -/
lemma padded_parity {x w : Nat} (fits : x < 2 ^ w) :
    ((foldWord x (rounds w)).testBit 0 ^^ (foldWord x (rounds w)).testBit (2 ^ rounds w)) =
      (List.range w).foldr (fun i acc => x.testBit i ^^ acc) false :=
  (foldWord_parity x (rounds w)).trans (padding fits (padded_width w))

/-- After the initial shift by one, each remaining pass divides by a stored power of two. -/
def passes (extra : Nat) : Nat := rounds (extra + 3) - 1

lemma passes_succ (extra : Nat) : passes extra + 1 = rounds (extra + 3) :=
  Nat.sub_add_cancel (rounds_pos (by omega))

def midpoint (extra : Nat) : Fin (extra + 3) := ⟨2 ^ rounds (extra + 3), midpoint_lt (by omega)⟩

end QuantumAlg.EncodedBit.WindowLookup.RuntimeParity.Word
