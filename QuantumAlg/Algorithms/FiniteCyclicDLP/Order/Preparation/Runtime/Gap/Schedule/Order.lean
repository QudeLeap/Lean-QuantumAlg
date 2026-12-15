/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Order
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Schedule
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort

/-! # Enabled fixed slots follow the original source schedule exactly -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

private lemma setBit_below_capacity {N width bit : Nat} (fits : N < 2 ^ (width + 1))
    (present : N.testBit bit = true) : bit < width + 1 := by
  by_contra! outside
  have below : N < 2 ^ bit :=
    fits.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) outside)
  rw [Nat.testBit_eq_false_of_lt below] at present
  contradiction

private lemma canonicalEll_below_capacity {N width : Nat} (positive : 0 < N)
    (fits : N < 2 ^ (width + 1)) (index : Fin (OrderExpansion.canonical N positive).count) :
    (OrderExpansion.canonical N positive).ell index < width + 1 := by
  apply setBit_below_capacity fits
  exact Nat.mem_bitIndices.mp (List.get_mem N.bitIndices index)

private def originalGapPair {N width : Nat} (positive : 0 < N)
    (fits : N < 2 ^ (width + 1)) (gap : Fin (OrderExpansion.canonical N positive).gaps) :
    SlotPair width :=
  let expansion := OrderExpansion.canonical N positive
  ⟨⟨expansion.ell (leftIndex expansion gap),
      canonicalEll_below_capacity positive fits (leftIndex expansion gap)⟩,
    ⟨⟨expansion.ell (rightIndex expansion gap),
        canonicalEll_below_capacity positive fits (rightIndex expansion gap)⟩,
      ell_left_lt_right expansion gap⟩⟩

private def activePredicate (N : Nat) {width : Nat} (pair : SlotPair width) : Bool :=
  decide ((N >>> pair.1.val) % 2 ^ (pair.2.val.val - pair.1.val) = 1) &&
    N.testBit pair.2.val.val

private lemma eq_of_slot_positions {width : Nat} {left right : SlotPair width}
    (sameLow : left.1.val = right.1.val) (sameHigh : left.2.val.val = right.2.val.val) :
    left = right := by
  rcases left with ⟨low, high, ordered⟩
  rcases right with ⟨otherLow, otherHigh, otherOrdered⟩
  have lowEq : low = otherLow := Fin.ext sameLow
  have highEq : high = otherHigh := Fin.ext sameHigh
  subst otherLow
  subst otherHigh
  rfl

/-- Filtering by the paid selector visits exactly the original adjacent set bits in order. -/
lemma slotPairs_filter_eq_original {N width : Nat} (positive : 0 < N)
    (fits : N < 2 ^ (width + 1)) :
    (slotPairs width).filter (activePredicate N) = List.ofFn (originalGapPair positive fits) := by
  let earlier : SlotPair width → SlotPair width → Prop :=
    fun left right => left.1 < right.1 ∨ left.1 = right.1 ∧ left.2.val < right.2.val
  let _ : Std.Irrefl earlier := ⟨by intro slot; simp [earlier]⟩
  let _ : Std.Antisymm earlier := ⟨by
    intro left right forward backward
    rcases forward with low | ⟨sameLow, high⟩
    · rcases backward with reverseLow | ⟨reverseSame, _⟩
      · exact False.elim ((not_lt_of_ge (le_of_lt reverseLow)) low)
      · exact False.elim (lt_irrefl _ (reverseSame ▸ low))
    · rcases backward with reverseLow | ⟨_, reverseHigh⟩
      · exact False.elim (lt_irrefl _ (sameLow ▸ reverseLow))
      · exact False.elim ((not_lt_of_ge (le_of_lt reverseHigh)) high)⟩
  have chosenOrdered : ((slotPairs width).filter (activePredicate N)).Pairwise earlier :=
    (slotPairs_ordered width).filter _
  have sourceOrdered : (List.ofFn (originalGapPair positive fits)).Pairwise earlier := by
    refine List.pairwise_ofFn.mpr ?_
    intro first second before
    refine Or.inl ((OrderExpansion.canonical N positive).ell_strict ?_)
    exact before
  apply chosenOrdered.eq_of_mem_iff sourceOrdered
  intro pair
  rw [List.mem_filter, List.mem_ofFn', Set.mem_range]
  constructor
  · rintro ⟨_, active⟩
    have flags : ((N >>> pair.1.val) % 2 ^ (pair.2.val.val - pair.1.val) = 1) ∧
        N.testBit pair.2.val.val = true := by
      simpa [activePredicate, Bool.and_eq_true] using active
    obtain ⟨gap, low, high⟩ :=
      (activeSlot_iff_originalGap positive pair.2.property).mp flags
    exact ⟨gap, eq_of_slot_positions low high⟩
  · rintro ⟨gap, rfl⟩
    refine ⟨mem_slotPairs _, ?_⟩
    have flags := (activeSlot_iff_originalGap positive
      (originalGapPair positive fits gap).2.property).mpr ⟨gap, rfl, rfl⟩
    simpa [activePredicate, Bool.and_eq_true] using flags

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
