/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Source.Advance

/-! # Source cuts of the literal original two-stream schedule -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Sampling QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private abbrev completedWindowCount (total : Nat) := windowCount total + windowCount total

private def consumedWindows {total : Nat} (remaining : List (WindowIndex total)) :=
  completedWindowCount total - remaining.length

private def ScheduledSuffix {total : Nat} (remaining : List (WindowIndex total)) : Prop :=
  remaining = (schedule total).drop (consumedWindows remaining)

private lemma initial_scheduled_suffix (total : Nat) : ScheduledSuffix (schedule total) := by
  simp only [ScheduledSuffix, consumedWindows, schedule_length, completedWindowCount,
    Nat.sub_self, List.drop_zero]

private lemma scheduled_suffix_position {total : Nat}
    (index : WindowIndex total) (rest : List (WindowIndex total))
    (valid : ScheduledSuffix (index :: rest)) :
    consumedWindows (index :: rest) < completedWindowCount total := by
  have nonempty : 0 < ((schedule total).drop (consumedWindows (index :: rest))).length := by
    rw [← valid]
    simp only [List.length_cons, Nat.zero_lt_succ]
  rw [List.length_drop, schedule_length] at nonempty
  exact Nat.lt_of_sub_pos nonempty

private lemma chronological_at {total : Nat} (position : Fin (completedWindowCount total)) :
    (schedule total)[position.val]'(by rw [schedule_length]; exact position.isLt) =
      chronologicalIndex total position := by
  simp only [schedule, List.getElem_map, List.getElem_finRange]
  exact congrArg (chronologicalIndex total) (Fin.ext rfl)

private lemma scheduled_suffix_cons {total : Nat}
    (index : WindowIndex total) (rest : List (WindowIndex total))
    (valid : ScheduledSuffix (index :: rest)) :
    let position : Fin (completedWindowCount total) :=
      ⟨consumedWindows (index :: rest), scheduled_suffix_position index rest valid⟩
    index = chronologicalIndex total position ∧
      consumedWindows rest = position.val + 1 ∧ ScheduledSuffix rest := by
  intro position
  have remaining := valid
  change index :: rest = (schedule total).drop position.val at remaining
  have within : position.val < (schedule total).length := by
    rw [schedule_length]
    exact position.isLt
  rw [List.drop_eq_getElem_cons within, chronological_at position] at remaining
  obtain ⟨first, tail⟩ := List.cons.inj remaining
  have count := congrArg List.length tail
  rw [List.length_drop, schedule_length] at count
  have consumed : consumedWindows rest = position.val + 1 := by
    unfold consumedWindows
    change rest.length = completedWindowCount total - (position.val + 1) at count
    omega
  exact ⟨first, consumed, tail.trans (congrArg ((schedule total).drop) consumed.symm)⟩

private abbrev remainingSourceOperator {total : Nat} (remaining : List (WindowIndex total)) :=
  chronologicalPreparation total (consumedWindows remaining)

private lemma remaining_source_terminal (total : Nat) :
    remainingSourceOperator ([] : List (WindowIndex total)) = 1 :=
  chronological_preparation_final total

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
