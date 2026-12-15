/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Pairwise
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Lean.Elab.Tactic.Omega

/-!
# Descending binary expansions for a fixed word

A positive digit adds its power of two and a negative digit subtracts it.
The signed expansion chooses between the two powers bracketing the remaining
value. The threshold leaves room for a blank position below the leading digit.
Both modes recurse on the width, skipping runs of zero digits.
-/

namespace QuantumAlg.Nat.FixedWidth.SignedPowers

abbrev Term := Bool × Nat

def weight (positive : Bool) (terms : List Term) : Nat :=
  (terms.map fun t => if t.1 = positive then 2 ^ t.2 else 0).sum

private def opposite (t : Term) : Term := (!t.1, t.2)

/-- The unsigned mode always subtracts the largest available power. The signed mode
may overshoot and represent the excess with reversed signs. -/
def expansion (signed : Bool) : Nat → Nat → List Term
  | 0, _ => []
  | w + 1, n =>
    if n = 0 then [] else
    let k := n.log2
    if signed = true ∧ 4 * 2 ^ k < 3 * n then
      (true, k + 1) :: (expansion signed w (2 ^ (k + 1) - n)).map opposite
    else
      (true, k) :: expansion signed w (n - 2 ^ k)

private lemma weight_opposite (positive : Bool) (terms : List Term) :
    weight positive (terms.map opposite) = weight (!positive) terms := by
  unfold weight
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨sign, exponent⟩ _
  cases sign <;> cases positive <;> rfl

/-- In signed mode every pair of nonzero positions has at least one intervening zero.
The upper exponent may equal the capacity width, e.g. when writing 15 as 16 minus 1. -/
structure Positions (signed : Bool) (w n : Nat) (es : List Nat) : Prop where
  fits : ∀ e ∈ es, e ≤ w
  low : n % 2 = 0 → ∀ e ∈ es, 0 < e
  bound : ∀ e ∈ es, 2 * 2 ^ e < 3 * n
  plain : signed = false → ∀ e ∈ es, 2 ^ e ≤ n
  spaced : es.Pairwise (fun e d => d + signed.toNat < e)

private lemma prepend {signed : Bool} {w n r e : Nat} {es : List Nat}
    (tail : Positions signed w r es)
    (relation : n + r = 2 ^ e ∨ n = 2 ^ e + r)
    (decrease : r < n) (fits : e ≤ w + 1) (low : n % 2 = 0 → 0 < e)
    (bound : 2 * 2 ^ e < 3 * n) (smaller : signed = true → 3 * r ≤ 2 ^ e)
    (plainBound : signed = false → 2 ^ e ≤ n ∧ r < 2 ^ e) :
    Positions signed (w + 1) n (e :: es) where
  fits := by
    intro i present
    rcases List.mem_cons.mp present with rfl | mem
    · exact fits
    · exact (tail.fits i mem).trans (Nat.le_succ _)
  low := by
    intro even i present
    rcases List.mem_cons.mp present with rfl | mem
    · exact low even
    · have parity := Nat.two_pow_mod_two_eq_zero.mpr (low even)
      exact tail.low (by omega) i mem
  bound := by
    intro i present
    rcases List.mem_cons.mp present with rfl | mem
    · exact bound
    · have := tail.bound i mem
      omega
  plain := by
    intro unsigned i present
    rcases List.mem_cons.mp present with rfl | mem
    · exact (plainBound unsigned).1
    · exact (tail.plain unsigned i mem).trans decrease.le
  spaced := by
    refine List.pairwise_cons.mpr ⟨?_, tail.spaced⟩
    intro i present
    apply (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
    cases hs : signed
    · exact Nat.lt_of_le_of_lt (tail.plain hs i present) (plainBound hs).2
    · rw [Bool.toNat_true, Nat.pow_succ]
      have h := tail.bound i present
      have small := smaller hs
      omega

/-- A nonnegative equality of two sums certifies the signed value without subtraction. -/
structure Correct (signed : Bool) (w n : Nat) (terms : List Term) : Prop where
  balance : weight true terms = n + weight false terms
  positions : Positions signed w n (terms.map Prod.snd)
  unsigned : signed = false → ∀ t ∈ terms, t.1 = true

private lemma empty (signed : Bool) (w : Nat) : Correct signed w 0 [] := by
  refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp

private lemma balance_cons (n e : Nat) (ts : List Term) :
    weight true ((true, e) :: ts) = n + weight false ((true, e) :: ts) ↔
      2 ^ e + weight true ts = n + weight false ts := by
  simp [weight]

/-- Each recursive call represents a strictly smaller magnitude at the next lower width. -/
lemma correct (signed : Bool) (w n : Nat) (fits : n < 2 ^ w) :
    Correct signed w n (expansion signed w n) := by
  induction w generalizing n with
  | zero =>
    have zero : n = 0 := by rw [Nat.pow_zero] at fits; omega
    subst n
    exact empty signed 0
  | succ w ih =>
    rw [expansion]
    split
    · subst n
      exact empty signed (w + 1)
    rename_i ne
    obtain ⟨lower, upper⟩ := (Nat.log2_eq_iff ne).mp rfl
    have exponent : n.log2 ≤ w := Nat.le_of_lt_succ ((Nat.log2_lt ne).mpr fits)
    have room := Nat.pow_le_pow_right (by decide : 0 < 2) exponent
    have power := Nat.two_pow_pos n.log2
    rw [Nat.pow_succ] at upper
    dsimp only
    split
    · rename_i high
      have large := high.2
      have tail := ih (2 ^ (n.log2 + 1) - n) (by rw [Nat.pow_succ]; omega)
      refine ⟨?_, ?_, ?_⟩
      · rw [balance_cons]
        rw [weight_opposite, weight_opposite, Bool.not_true, Bool.not_false, tail.balance]
        rw [Nat.pow_succ]
        omega
      · rw [List.map_cons, List.map_map]
        change Positions signed _ _ (_ :: (expansion signed w _).map Prod.snd)
        apply prepend tail.positions
        · left; rw [Nat.pow_succ]; omega
        · rw [Nat.pow_succ]; omega
        · omega
        · exact fun _ => Nat.succ_pos _
        · rw [Nat.pow_succ]; omega
        · intro _; rw [Nat.pow_succ]; omega
        · intro h; simp [h] at high
      · intro unsigned
        exact absurd high.1 (by simp [unsigned])
    · rename_i low
      have tail := ih (n - 2 ^ n.log2) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · rw [balance_cons, tail.balance]
        omega
      · rw [List.map_cons]
        apply prepend (e := n.log2) tail.positions
        · right; omega
        · omega
        · omega
        · intro even
          by_contra zero
          rw [show n.log2 = 0 by omega, Nat.pow_zero] at upper
          omega
        · omega
        · intro h
          have small := Nat.le_of_not_gt (fun gt => low ⟨h, gt⟩)
          omega
        · intro _; omega
      · intro unsigned t present
        rcases List.mem_cons.mp present with rfl | mem
        · rfl
        · exact tail.unsigned unsigned t mem

lemma exponent_le {w n : Nat} (fits : n < 2 ^ w) {t : Term}
    (mem : t ∈ expansion true w n) : t.2 ≤ w :=
  (correct true w n fits).positions.fits t.2 (List.mem_map_of_mem mem)

lemma exponent_pos {w n : Nat} (fits : n < 2 ^ w) (even : n % 2 = 0) {t : Term}
    (mem : t ∈ expansion true w n) : 0 < t.2 :=
  (correct true w n fits).positions.low even t.2 (List.mem_map_of_mem mem)

/-- A reversed suffix subtracts a power of two in a word of capacity `2 ^ w`. -/
def residue (w : Nat) (t : Term) : Nat :=
  if t.1 then 2 ^ t.2 else 2 ^ w - 2 ^ t.2

private lemma sum_residue {w : Nat} (ts : List Term) (fits : ∀ t ∈ ts, t.2 ≤ w) :
    ∃ k, (ts.map (residue w)).sum + weight false ts = weight true ts + k * 2 ^ w := by
  induction ts with
  | nil => exact ⟨0, by simp [weight]⟩
  | cons t ts ih =>
    obtain ⟨k, eq⟩ := ih (fun a ha => fits a (List.mem_cons_of_mem _ ha))
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (fits t List.mem_cons_self)
    unfold weight at eq ⊢
    cases flag : t.1
    · refine ⟨k + 1, ?_⟩
      simp only [List.map_cons, List.sum_cons, residue, flag, Bool.false_eq_true,
        ↓reduceIte, Nat.succ_mul]
      omega
    · refine ⟨k, ?_⟩
      simp only [List.map_cons, List.sum_cons, residue, flag, Bool.true_eq_false,
        ↓reduceIte]
      omega

/-- The total translation differs from the requested amount only by complete word wraps. -/
lemma expansion_residue {signed : Bool} {w n : Nat} (fits : n < 2 ^ w) :
    ∃ k, ((expansion signed w n).map (residue w)).sum = n + k * 2 ^ w := by
  have spec := correct signed w n fits
  obtain ⟨k, eq⟩ := sum_residue (expansion signed w n)
    (fun t h => spec.positions.fits t.2 (List.mem_map_of_mem h))
  rw [spec.balance] at eq
  exact ⟨k, by omega⟩

end QuantumAlg.Nat.FixedWidth.SignedPowers
