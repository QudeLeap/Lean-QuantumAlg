/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Source.Advance
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.ChronologicalLabel

/-! # Both retained prefixes advance at their actual chronological stream positions -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Sampling

noncomputable section

private def writtenStreamPrefix (width offset : Nat) (stream : Fin 2) : Nat :=
  if stream.val = 0 then min width offset else offset - width

private lemma written_stream_le_width (width offset : Nat) (stream : Fin 2)
    (within : offset ≤ width + width) : writtenStreamPrefix width offset stream ≤ width := by
  unfold writtenStreamPrefix
  split <;> omega

private lemma source_prefix_lengths_advance (width before active : Nat)
    (stream other : Fin 2) (otherStream : other ≠ stream)
    (within : before + active ≤ width) :
    let offset := if stream.val = 0 then before else width + before
    writtenStreamPrefix width offset stream = before ∧
      writtenStreamPrefix width (offset + active) stream = before + active ∧
      writtenStreamPrefix width (offset + active) other = writtenStreamPrefix width offset other
    := by
  intro offset
  have distinct : other.val ≠ stream.val := fun same => otherStream (Fin.ext same)
  unfold offset writtenStreamPrefix
  by_cases first : stream.val = 0
  · have passive : other.val ≠ 0 := fun zero => distinct (zero.trans first.symm)
    simp only [first, passive, ite_true, ite_false]
    omega
  · have otherZero : other.val = 0 := by
      have activeBound := stream.isLt
      have passiveBound := other.isLt
      omega
    simp only [first, otherZero, ite_false, ite_true]
    omega

private lemma window_start_bound {width : Nat} (capacity : Nat)
    (position : Fin (completedWindowCount width)) :
    (chronologicalIndex width position).start + windowSourceWidth capacity position ≤ width := by
  let index := chronologicalIndex width position
  have same := window_source_width_eq capacity position
  have widthEq : index.lowerWidth + 1 = index.activeWidth :=
    windowIndex_activeWidth index
  have advanceEq : windowSourceWidth capacity position = index.lowerWidth + 1 :=
    same.trans widthEq.symm
  exact (congrArg (fun next => index.start + next) advanceEq).le.trans index.within

private lemma source_prefix_lengths_at_offsets (width start active before after : Nat)
    (stream other : Fin 2) (distinct : other ≠ stream)
    (within : start + active ≤ width)
    (starts : before = (if stream.val = 0 then start else width + start))
    (moves : after = before + active) :
    writtenStreamPrefix width before stream = start ∧
      writtenStreamPrefix width after stream = start + active ∧
      writtenStreamPrefix width after other = writtenStreamPrefix width before other := by
  subst after
  subst before
  exact source_prefix_lengths_advance width start active stream other distinct within

private lemma actual_window_prefix_lengths {width : Nat} (capacity : Nat)
    (position : Fin (completedWindowCount width))
    (other : Fin 2) (distinct : other ≠ (chronologicalIndex width position).stream) :
    let index := chronologicalIndex width position
    let advance := windowSourceWidth capacity position
    let before := chronologicalSourceOffset width position.val
    let after := chronologicalSourceOffset width (position.val + 1)
    writtenStreamPrefix width before index.stream = index.start ∧
      writtenStreamPrefix width after index.stream = index.start + advance ∧
      writtenStreamPrefix width after other = writtenStreamPrefix width before other := by
  intro index advance before after
  have within := window_start_bound capacity position
  have first := chronological_source_offset_at position
  have last := (chronological_source_offset_next capacity position).trans
    (congrArg (fun offset => offset + advance) first.symm)
  exact source_prefix_lengths_at_offsets width index.start advance before after index.stream
    other distinct within first last

private lemma terminal_stream_prefix_full (width : Nat) (stream : Fin 2) :
    writtenStreamPrefix width
      (chronologicalSourceOffset width (completedWindowCount width)) stream = width := by
  rw [chronological_source_offset_final]
  unfold writtenStreamPrefix
  split <;> omega

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
