/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.QueryShape
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Widths
import Lean.Elab.Tactic.Omega

/-! # Exact source cuts in the actual paired chronological window schedule -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling

open QuantumAlg.Nat.FixedWidth.Window

private lemma window_start_eq {totalBits : Nat} (index : WindowIndex totalBits) :
    index.start = totalBits - 16 * (index.logical.val + 1) := by
  simp only [WindowIndex.start, WindowIndex.activeWidth, Chronology.activeWidth]
  by_cases complete : 16 ≤ totalBits - 16 * index.logical.val
  · rw [Nat.min_eq_left complete]
    omega
  · rw [Nat.min_eq_right (by omega : totalBits - 16 * index.logical.val ≤ 16)]
    omega

private lemma window_end_eq {totalBits : Nat} (index : WindowIndex totalBits) :
    index.start + index.activeWidth = totalBits - 16 * index.logical.val := by
  exact Nat.sub_add_cancel (Nat.min_le_right 16 (totalBits - 16 * index.logical.val))

private lemma totalBits_le_window_count_mul (totalBits : Nat) :
    totalBits ≤ 16 * windowCount totalBits := by
  have division := Nat.mod_add_div totalBits 16
  have remainder := Nat.mod_lt totalBits (by decide : 0 < 16)
  change totalBits ≤ 16 * Chronology.windowCount totalBits 16
  by_cases exactWidth : totalBits % 16 = 0
  · rw [Chronology.windowCount_of_remainder_zero exactWidth]
    omega
  · rw [Chronology.windowCount_of_remainder_ne_zero exactWidth]
    omega

private lemma reversed_window_start_zero {totalBits : Nat} (stream : Fin 2)
    (position : Fin (windowCount totalBits)) (first : position.val = 0) :
    (WindowIndex.mk stream position.rev).start = 0 := by
  rw [window_start_eq]
  change totalBits - 16 * (position.rev.val + 1) = 0
  have within := position.isLt
  have covered := totalBits_le_window_count_mul totalBits
  rw [Fin.val_rev]
  omega

private lemma reversed_window_end_total {totalBits : Nat} (stream : Fin 2)
    (position : Fin (windowCount totalBits)) (last : position.val + 1 = windowCount totalBits) :
    (WindowIndex.mk stream position.rev).start +
      (WindowIndex.mk stream position.rev).activeWidth = totalBits := by
  rw [window_end_eq]
  change totalBits - 16 * position.rev.val = totalBits
  rw [Fin.val_rev]
  omega

private lemma reversed_window_adjacent {totalBits : Nat} (stream : Fin 2)
    (left right : Fin (windowCount totalBits)) (next : left.val + 1 = right.val) :
    (WindowIndex.mk stream right.rev).start =
      (WindowIndex.mk stream left.rev).start + (WindowIndex.mk stream left.rev).activeWidth := by
  rw [window_start_eq, window_end_eq]
  change totalBits - 16 * (right.rev.val + 1) = totalBits - 16 * left.rev.val
  simp only [Fin.val_rev]
  have within := right.isLt
  omega

/-- The first actual window starts at source bit zero. -/
private lemma chronological_source_first {totalBits : Nat}
    (position : Fin (windowCount totalBits + windowCount totalBits)) (first : position.val = 0) :
    let index := chronologicalIndex totalBits position
    (if index.stream.val = 0 then index.start else totalBits + index.start) = 0 := by
  refine Fin.addCases (m := windowCount totalBits) (n := windowCount totalBits)
    ?_ ?_ position first
  · intro index firstIndex
    rw [chronologicalIndex_first]
    change (WindowIndex.mk 0 index.rev).start = 0
    exact reversed_window_start_zero 0 index firstIndex
  · intro index firstIndex
    simp only [Fin.val_natAdd] at firstIndex
    have within := index.isLt
    omega

/-- Consecutive actual windows consume contiguous bits, including the stream transition. -/
private lemma chronological_source_next {totalBits : Nat} (capacity : Nat)
    (left right : Fin (windowCount totalBits + windowCount totalBits))
    (next : left.val + 1 = right.val) :
    let current := chronologicalIndex totalBits left
    let following := chronologicalIndex totalBits right
    (if following.stream.val = 0 then following.start else totalBits + following.start) =
      (if current.stream.val = 0 then current.start else totalBits + current.start) +
        (current.queryHighRemaining capacity + current.queryLowWidth capacity + 1) := by
  intro current following
  rw [current.queryAddressWidth, windowIndex_activeWidth]
  change (if (chronologicalIndex totalBits right).stream.val = 0 then
      (chronologicalIndex totalBits right).start else
      totalBits + (chronologicalIndex totalBits right).start) =
    (if (chronologicalIndex totalBits left).stream.val = 0 then
      (chronologicalIndex totalBits left).start else
      totalBits + (chronologicalIndex totalBits left).start) +
      (chronologicalIndex totalBits left).activeWidth
  revert next
  refine Fin.addCases (m := windowCount totalBits) (n := windowCount totalBits)
    ?_ ?_ left
  · intro leftIndex
    refine Fin.addCases (m := windowCount totalBits) (n := windowCount totalBits)
      ?_ ?_ right
    · intro rightIndex next
      rw [chronologicalIndex_first, chronologicalIndex_first]
      exact reversed_window_adjacent 0 leftIndex rightIndex next
    · intro rightIndex next
      simp only [Fin.val_castAdd, Fin.val_natAdd] at next
      have within := leftIndex.isLt
      have last : leftIndex.val + 1 = windowCount totalBits := by omega
      have first : rightIndex.val = 0 := by omega
      rw [chronologicalIndex_first, chronologicalIndex_second]
      change totalBits + (WindowIndex.mk 1 rightIndex.rev).start =
        (WindowIndex.mk 0 leftIndex.rev).start + (WindowIndex.mk 0 leftIndex.rev).activeWidth
      rw [reversed_window_start_zero 1 rightIndex first, Nat.add_zero]
      exact (reversed_window_end_total 0 leftIndex last).symm
  · intro leftIndex
    refine Fin.addCases (m := windowCount totalBits) (n := windowCount totalBits)
      ?_ ?_ right
    · intro rightIndex next
      simp only [Fin.val_castAdd, Fin.val_natAdd] at next
      have within := rightIndex.isLt
      omega
    · intro rightIndex next
      simp only [Fin.val_natAdd] at next
      have consecutive : leftIndex.val + 1 = rightIndex.val := by omega
      rw [chronologicalIndex_second, chronologicalIndex_second]
      change totalBits + (WindowIndex.mk 1 rightIndex.rev).start =
        totalBits + (WindowIndex.mk 1 leftIndex.rev).start +
          (WindowIndex.mk 1 leftIndex.rev).activeWidth
      rw [reversed_window_adjacent 1 leftIndex rightIndex consecutive, Nat.add_assoc]

/-- The last actual window ends at the full paired source width. -/
private lemma chronological_source_last {totalBits : Nat}
    (position : Fin (windowCount totalBits + windowCount totalBits))
    (last : position.val + 1 = windowCount totalBits + windowCount totalBits) :
    let index := chronologicalIndex totalBits position
    (if index.stream.val = 0 then index.start else totalBits + index.start) +
      index.activeWidth = totalBits + totalBits := by
  refine Fin.addCases (m := windowCount totalBits) (n := windowCount totalBits)
    ?_ ?_ position last
  · intro index lastIndex
    simp only [Fin.val_castAdd] at lastIndex
    have within := index.isLt
    omega
  · intro index lastIndex
    simp only [Fin.val_natAdd] at lastIndex
    have endOfStream : index.val + 1 = windowCount totalBits := by omega
    rw [chronologicalIndex_second]
    change totalBits + (WindowIndex.mk 1 index.rev).start +
      (WindowIndex.mk 1 index.rev).activeWidth = totalBits + totalBits
    rw [Nat.add_assoc, reversed_window_end_total 1 index endOfStream]

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling
