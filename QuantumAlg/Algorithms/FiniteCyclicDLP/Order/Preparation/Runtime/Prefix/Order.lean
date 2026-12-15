/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Order

/-! # Paid prefix tests for the original X gates and parallel low Hadamards -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

private lemma canonicalFirst_present {N : Nat} (positive : 0 < N) :
    N.testBit (OrderExpansion.canonical N positive).first = true := by
  let expansion := OrderExpansion.canonical N positive
  let index : Fin expansion.count := ⟨0, expansion.count_pos⟩
  exact Nat.mem_bitIndices.mp (List.get_mem N.bitIndices index)

private lemma canonicalFirst_le_of_present {N bit : Nat} (positive : 0 < N)
    (present : N.testBit bit = true) : (OrderExpansion.canonical N positive).first ≤ bit := by
  let expansion := OrderExpansion.canonical N positive
  obtain ⟨index, atBit⟩ := List.mem_iff_get.mp (Nat.mem_bitIndices.mpr present)
  let first : Fin expansion.count := ⟨0, expansion.count_pos⟩
  have below : first ≤ index := Nat.zero_le index.val
  change expansion.ell index = bit at atBit
  exact (expansion.ell_strict.monotone below).trans_eq atBit

/-- The existing unsigned remainder comparison tests whether any earlier bit was set. -/
lemma prefixZero_iff_le_first {N index : Nat} (positive : 0 < N) :
    N % 2 ^ index = 0 ↔ index ≤ (OrderExpansion.canonical N positive).first := by
  let first := (OrderExpansion.canonical N positive).first
  constructor
  · intro empty
    by_contra! earlier
    have firstStored := congrArg (fun word : Nat => word.testBit first) empty
    rw [Nat.testBit_mod_two_pow, decide_eq_true earlier, Bool.true_and,
      canonicalFirst_present positive] at firstStored
    simp at firstStored
  · intro later
    apply Nat.eq_of_testBit_eq
    intro bit
    rw [Nat.testBit_mod_two_pow]
    by_cases inside : bit < index
    · have absent : N.testBit bit = false := by
        apply Bool.eq_false_iff.mpr
        intro present
        exact (not_lt_of_ge (canonicalFirst_le_of_present positive present)) (inside.trans_le later)
      simp [inside, absent]
    · simp [inside]

/-- The paid prefix flag for X selects exactly a source right endpoint. -/
lemma initialXFlag_iff_original {N index : Nat} (positive : 0 < N) :
    (N.testBit index && !(decide (N % 2 ^ index = 0))) = true ↔
      ∃ gap : Fin (OrderExpansion.canonical N positive).gaps,
        (OrderExpansion.canonical N positive).ell
          (rightIndex (OrderExpansion.canonical N positive) gap) = index := by
  let expansion := OrderExpansion.canonical N positive
  have flags :
      (N.testBit index && !(decide (N % 2 ^ index = 0))) = true ↔
        N.testBit index = true ∧ expansion.first < index := by
    rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      prefixZero_iff_le_first positive]
    exact and_congr_right fun _ => not_le
  rw [flags]
  constructor
  · rintro ⟨present, pastFirst⟩
    obtain ⟨atBit, bitEq⟩ := List.mem_iff_get.mp (Nat.mem_bitIndices.mpr present)
    let first : Fin expansion.count := ⟨0, expansion.count_pos⟩
    change expansion.ell atBit = index at bitEq
    have before : first < atBit := expansion.ell_strict.lt_iff_lt.mp (by rwa [bitEq])
    have proper : 0 < atBit.val := before
    let gap : Fin expansion.gaps := ⟨atBit.val - 1, by
      change atBit.val - 1 < expansion.count - 1
      have bound := atBit.isLt
      omega⟩
    have same : rightIndex expansion gap = atBit := Fin.ext (by
      change atBit.val - 1 + 1 = atBit.val
      omega)
    exact ⟨gap, by rwa [same]⟩
  · rintro ⟨gap, bitEq⟩
    let position := rightIndex expansion gap
    let first : Fin expansion.count := ⟨0, expansion.count_pos⟩
    have before : first < position := by
      change 0 < gap.val + 1
      omega
    constructor
    · rw [← bitEq]
      exact Nat.mem_bitIndices.mp (List.get_mem N.bitIndices position)
    · rw [← bitEq]
      exact expansion.ell_strict before

/-- The paid prefix flag for H selects exactly a physical bit below the lowest one. -/
lemma lowHadamardFlag_iff_original {N index : Nat} (positive : 0 < N) :
    (!(N.testBit index) && decide (N % 2 ^ index = 0)) = true ↔
      index < (OrderExpansion.canonical N positive).first := by
  rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, prefixZero_iff_le_first positive]
  constructor
  · rintro ⟨absent, below⟩
    refine lt_of_le_of_ne below ?_
    intro same
    rw [same, canonicalFirst_present positive] at absent
    contradiction
  · intro below
    refine ⟨Bool.eq_false_iff.mpr ?_, below.le⟩
    intro present
    exact (not_lt_of_ge (canonicalFirst_le_of_present positive present)) below

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
