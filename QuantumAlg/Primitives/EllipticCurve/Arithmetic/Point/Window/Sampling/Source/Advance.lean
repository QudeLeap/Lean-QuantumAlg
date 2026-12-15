/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Source.Chronology
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Source.Preparation.Remaining

/-! # Preparation at the actual cuts of the paired window schedule -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling

open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private abbrev ChronologicalPosition (totalBits : Nat) :=
  Fin (windowCount totalBits + windowCount totalBits)

private def windowSourceStart {totalBits : Nat}
    (position : ChronologicalPosition totalBits) : Nat :=
  let index := chronologicalIndex totalBits position
  if index.stream.val = 0 then index.start else totalBits + index.start

private def windowSourceWidth {totalBits : Nat} (capacity : Nat)
    (position : ChronologicalPosition totalBits) : Nat :=
  let index := chronologicalIndex totalBits position
  index.queryHighRemaining capacity + index.queryLowWidth capacity + 1

/-- Use the original start at an active cut and the whole width at the terminal cut. -/
private def chronologicalSourceOffset (totalBits processed : Nat) : Nat :=
  if valid : processed < windowCount totalBits + windowCount totalBits then
    windowSourceStart ⟨processed, valid⟩
  else totalBits + totalBits

private lemma chronological_source_offset_at {totalBits : Nat}
    (position : ChronologicalPosition totalBits) :
    chronologicalSourceOffset totalBits position.val = windowSourceStart position := by
  unfold chronologicalSourceOffset
  exact dite_eq_left position.isLt

private lemma chronological_source_offset_final (totalBits : Nat) :
    chronologicalSourceOffset totalBits (windowCount totalBits + windowCount totalBits) =
      totalBits + totalBits := by
  unfold chronologicalSourceOffset
  exact dite_eq_right (Nat.lt_irrefl _)

private lemma chronological_source_offset_initial (totalBits : Nat) :
    chronologicalSourceOffset totalBits 0 = 0 := by
  by_cases present : 0 < windowCount totalBits + windowCount totalBits
  · let first : ChronologicalPosition totalBits := ⟨0, present⟩
    rw [chronological_source_offset_at first]
    exact chronological_source_first first rfl
  · have noWindows : windowCount totalBits = 0 := by omega
    have covered := totalBits_le_window_count_mul totalBits
    rw [noWindows] at covered
    unfold chronologicalSourceOffset
    rw [dite_eq_right present]
    omega

private lemma chronological_source_offset_le (totalBits processed : Nat) :
    chronologicalSourceOffset totalBits processed ≤ totalBits + totalBits := by
  unfold chronologicalSourceOffset
  split
  · rename_i valid
    let index := chronologicalIndex totalBits ⟨processed, valid⟩
    have bounded := (Nat.le_add_right index.start (index.lowerWidth + 1)).trans index.within
    change (if index.stream.val = 0 then index.start else totalBits + index.start) ≤
      totalBits + totalBits
    split
    · exact bounded.trans (Nat.le_add_right _ _)
    · exact Nat.add_le_add_left bounded _
  · exact Nat.le_refl _

private lemma window_source_width_eq {totalBits : Nat} (capacity : Nat)
    (position : ChronologicalPosition totalBits) :
    windowSourceWidth capacity position = (chronologicalIndex totalBits position).activeWidth := by
  let index := chronologicalIndex totalBits position
  change index.queryHighRemaining capacity + index.queryLowWidth capacity + 1 =
    index.activeWidth
  exact (congrArg (fun width : Nat => width + 1) (index.queryAddressWidth capacity)).trans
    (windowIndex_activeWidth index)

/-- The next cut consumes exactly the capped high and low groups and their enable bit. -/
private lemma chronological_source_offset_next {totalBits : Nat} (capacity : Nat)
    (position : ChronologicalPosition totalBits) :
    chronologicalSourceOffset totalBits (position.val + 1) =
      windowSourceStart position + windowSourceWidth capacity position := by
  by_cases next : position.val + 1 < windowCount totalBits + windowCount totalBits
  · let following : ChronologicalPosition totalBits := ⟨position.val + 1, next⟩
    rw [chronological_source_offset_at following]
    exact chronological_source_next capacity position following rfl
  · have final : position.val + 1 = windowCount totalBits + windowCount totalBits :=
      Nat.le_antisymm (Nat.succ_le_of_lt position.isLt) (Nat.le_of_not_gt next)
    rw [final, chronological_source_offset_final, window_source_width_eq]
    exact (chronological_source_last position final).symm

private def windowSourceLater {totalBits : Nat}
    (position : ChronologicalPosition totalBits) : Nat :=
  totalBits + totalBits - chronologicalSourceOffset totalBits (position.val + 1)

private lemma window_source_widths {totalBits : Nat} (capacity : Nat)
    (position : ChronologicalPosition totalBits) :
    windowSourceStart position +
        (windowSourceWidth capacity position + windowSourceLater position) =
      totalBits + totalBits := by
  rw [← Nat.add_assoc, ← chronological_source_offset_next capacity position]
  exact Nat.add_sub_of_le (chronological_source_offset_le totalBits (position.val + 1))

/-- Mathematical source preparation on the fixed pair at the actual processed position. -/
private def chronologicalPreparation (totalBits processed : Nat) :
    UnitaryOperator ((Qubits totalBits).prod (Qubits totalBits)) :=
  pairedRemainingPreparation totalBits (chronologicalSourceOffset totalBits processed)
    (totalBits + totalBits - chronologicalSourceOffset totalBits processed)
    (Nat.add_sub_of_le (chronological_source_offset_le totalBits processed))

/-- The actual stage's future action is the preparation at its incoming cut. -/
lemma chronological_preparation_before {totalBits : Nat} (capacity : Nat)
    (position : ChronologicalPosition totalBits) :
    UnitaryOperator.reindex
      (pairedLabelEquiv totalBits _ (window_source_widths capacity position)).symm
      (futurePreparation (windowSourceStart position)
        (windowSourceWidth capacity position + windowSourceLater position)) =
      chronologicalPreparation totalBits position.val := by
  refine (window_sourcePaired_remaining_future _ _ _ _ _).trans ?_
  unfold chronologicalPreparation
  exact window_sourcePaired_remaining_congr _ _ _ _ _ _ _
    (chronological_source_offset_at position).symm

/-- The saved action after the current stage is preparation at the next genuine cut. -/
lemma chronological_preparation_after {totalBits : Nat} (capacity : Nat)
    (position : ChronologicalPosition totalBits) :
    UnitaryOperator.reindex
      (pairedLabelEquiv totalBits _ (window_source_widths capacity position)).symm
      (segmentTailPreparation (windowSourceStart position) (windowSourceWidth capacity position)
        (windowSourceLater position)) =
      chronologicalPreparation totalBits (position.val + 1) := by
  refine (window_sourcePaired_remaining_tail _ _ _ _ _).trans ?_
  unfold chronologicalPreparation
  exact window_sourcePaired_remaining_congr _ _ _ _ _ _ _
    (chronological_source_offset_next capacity position).symm

/-- Before any actual window, the operator prepares the whole original mathematical pair. -/
lemma chronological_preparation_initial (totalBits : Nat) :
    chronologicalPreparation totalBits 0 =
      pairedRemainingPreparation totalBits 0 (totalBits + totalBits) (Nat.zero_add _) := by
  unfold chronologicalPreparation
  exact window_sourcePaired_remaining_congr _ _ _ _ _ _ _
    (chronological_source_offset_initial totalBits)

/-- Every real window has been consumed at the terminal cut, including the empty schedule. -/
lemma chronological_preparation_final (totalBits : Nat) :
    chronologicalPreparation totalBits (windowCount totalBits + windowCount totalBits) = 1 := by
  unfold chronologicalPreparation
  exact window_sourcePaired_remaining_empty _ _ _ _
    (by rw [chronological_source_offset_final, Nat.sub_self])

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling
