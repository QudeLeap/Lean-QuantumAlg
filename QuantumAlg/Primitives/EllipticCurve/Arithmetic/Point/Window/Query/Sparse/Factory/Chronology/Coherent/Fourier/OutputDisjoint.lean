/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Source.Advance
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.ChronologicalLabel

/-! # Later real windows never overwrite an earlier chronological measurement coordinate -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Sampling

noncomputable section

private lemma chronological_source_offset_mono (capacity width : Nat) :
    Monotone (chronologicalSourceOffset width) := by
  apply monotone_nat_of_le_succ
  intro index
  by_cases live : index < completedWindowCount width
  · let atIndex : Fin (completedWindowCount width) := ⟨index, live⟩
    have before := chronological_source_offset_at atIndex
    have after := chronological_source_offset_next capacity atIndex
    exact before.trans_le ((Nat.le_add_right _ _).trans_eq after.symm)
  · unfold chronologicalSourceOffset
    have next : ¬ index + 1 < windowCount width + windowCount width := fun later =>
      live ((Nat.lt_succ_self index).trans later)
    rw [dite_eq_right live, dite_eq_right next]

private lemma separated_chronological_output {width : Nat} (capacity : Nat)
    (first late : Fin (completedWindowCount width)) (earlier : first.val < late.val)
    (left : Fin (windowSourceWidth capacity first))
    (right : Fin (windowSourceWidth capacity late)) :
    windowSourceStart first + left.val ≠ windowSourceStart late + right.val := by
  have numeric := chronological_source_offset_mono capacity width
    (Nat.succ_le_of_lt earlier)
  have endFirst := chronological_source_offset_next capacity first
  have startLate := chronological_source_offset_at late
  rw [endFirst, startLate] at numeric
  have leftBound := left.isLt
  omega

private def absoluteReadoutBit (width : Nat) (label : Fin 2 × Nat) : Nat :=
  if label.1.val = 0 then label.2 else width + label.2

private lemma absolute_output_add (width : Nat) (stream : Fin 2) (start bit : Nat) :
    (if stream.val = 0 then start else width + start) + bit =
      absoluteReadoutBit width (stream, start + bit) := by
  unfold absoluteReadoutBit
  split <;> omega

private lemma chronological_stream_bit_separated {width : Nat} (capacity : Nat)
    (first late : Fin (completedWindowCount width)) (earlier : first.val < late.val)
    (left : Fin (windowSourceWidth capacity first))
    (right : Fin (windowSourceWidth capacity late)) :
    let before := chronologicalIndex width first
    let after := chronologicalIndex width late
    (before.stream, before.start + left.val) ≠ (after.stream, after.start + right.val) := by
  intro before after same
  have equal := congrArg (absoluteReadoutBit width) same
  exact separated_chronological_output capacity first late earlier left right
    ((absolute_output_add width before.stream before.start left.val).trans
      (equal.trans (absolute_output_add width after.stream after.start right.val).symm))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
