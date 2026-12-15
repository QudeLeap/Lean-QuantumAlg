/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Expansion
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Denominator
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Control

/-! # The active fixed slots are exactly the original ordered gaps -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

/-- The paid lower-suffix and upper-bit test selects exactly the source gap at this pair. -/
lemma activeSlot_iff_originalGap {N lower upper : Nat} (positive : 0 < N)
    (ordered : lower < upper) :
    ((N >>> lower) % 2 ^ (upper - lower) = 1 ∧ N.testBit upper = true) ↔
      ∃ gap : Fin (OrderExpansion.canonical N positive).gaps,
        (OrderExpansion.canonical N positive).ell
            (leftIndex (OrderExpansion.canonical N positive) gap) = lower ∧
          (OrderExpansion.canonical N positive).ell
            (rightIndex (OrderExpansion.canonical N positive) gap) = upper := by
  let expansion := OrderExpansion.canonical N positive
  constructor
  · rintro ⟨remainder, upperSet⟩
    have lowerSet := ((remainder_one_iff_gap N lower upper ordered).mp remainder).1
    obtain ⟨left, leftEq⟩ := List.mem_iff_get.mp (Nat.mem_bitIndices.mpr lowerSet)
    obtain ⟨right, rightEq⟩ := List.mem_iff_get.mp (Nat.mem_bitIndices.mpr upperSet)
    have increasing : StrictMono N.bitIndices.get := Nat.bitIndices_sorted.strictMono_get
    have before : left < right := increasing.lt_iff_lt.mp (by rwa [leftEq, rightEq])
    have adjacent : right.val = left.val + 1 :=
      (consecutive_remainder N left right before).mp (by rwa [leftEq, rightEq])
    let gap : Fin expansion.gaps := ⟨left.val, by
      change left.val < N.bitIndices.length - 1
      have bound := right.isLt
      omega⟩
    have leftIndexEq : leftIndex expansion gap = left := Fin.ext rfl
    have rightIndexEq : rightIndex expansion gap = right := Fin.ext adjacent.symm
    change ∃ gap : Fin expansion.gaps,
      expansion.ell (leftIndex expansion gap) = lower ∧
        expansion.ell (rightIndex expansion gap) = upper
    refine ⟨gap, ?_, ?_⟩
    · rw [leftIndexEq]
      change N.bitIndices.get left = lower
      exact leftEq
    · rw [rightIndexEq]
      change N.bitIndices.get right = upper
      exact rightEq
  · rintro ⟨gap, leftEq, rightEq⟩
    let left := leftIndex expansion gap
    let right := rightIndex expansion gap
    change N.bitIndices.get left = lower at leftEq
    change N.bitIndices.get right = upper at rightEq
    have before : left < right := by
      change gap.val < gap.val + 1
      omega
    have matching := (consecutive_remainder N left right before).mpr rfl
    have upperSet : N.testBit (N.bitIndices.get right) = true :=
      Nat.mem_bitIndices.mp (List.get_mem N.bitIndices right)
    exact ⟨by rwa [leftEq, rightEq] at matching, by rwa [rightEq] at upperSet⟩

/-- No set bit precedes an active lower endpoint exactly when its source gap is first. -/
lemma originalGap_first_iff {N : Nat} (positive : 0 < N)
    (gap : Fin (OrderExpansion.canonical N positive).gaps) :
    let expansion := OrderExpansion.canonical N positive
    N % 2 ^ expansion.ell (leftIndex expansion gap) = 0 ↔ gap.val = 0 := by
  dsimp only
  let expansion := OrderExpansion.canonical N positive
  let left := leftIndex expansion gap
  let lower := expansion.ell left
  change N % 2 ^ lower = 0 ↔ gap.val = 0
  have increasing : StrictMono expansion.ell := expansion.ell_strict
  constructor
  · intro empty
    by_contra nonzero
    let first : Fin expansion.count := ⟨0, expansion.count_pos⟩
    have before : first < left := by
      change 0 < gap.val
      omega
    have low : expansion.ell first < lower := increasing before
    have set : N.testBit (expansion.ell first) = true :=
      Nat.mem_bitIndices.mp (List.get_mem N.bitIndices first)
    have absent := congrArg (fun value : Nat => value.testBit (expansion.ell first)) empty
    rw [Nat.testBit_mod_two_pow, decide_eq_true low, Bool.true_and, set] at absent
    simp at absent
  · intro first
    apply Nat.eq_of_testBit_eq
    intro bit
    rw [Nat.testBit_mod_two_pow]
    by_cases before : bit < lower
    · have absent : N.testBit bit = false := by
        apply Bool.eq_false_iff.mpr
        intro present
        obtain ⟨index, position⟩ := List.mem_iff_get.mp (Nat.mem_bitIndices.mpr present)
        have earlier : index < left := increasing.lt_iff_lt.mp (by
          change N.bitIndices.get index < lower
          rwa [position])
        change index.val < gap.val at earlier
        omega
      simp [before, absent]
    · simp [before]

/-- Every active pair reads a positive runtime divisor equal to the original residual. -/
lemma originalGap_slotDenominator {N : Nat} (positive : 0 < N)
    (gap : Fin (OrderExpansion.canonical N positive).gaps) {lower : Nat}
    (atLower : (OrderExpansion.canonical N positive).ell
      (leftIndex (OrderExpansion.canonical N positive) gap) = lower) :
    let expansion := OrderExpansion.canonical N positive
    0 < N >>> lower ∧
      N >>> lower = (N - prefixMass expansion gap) / 2 ^ lower := by
  dsimp only
  rw [← atLower]
  exact ⟨denominator_pos _ _, denominator_eq_residual _ _⟩

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
