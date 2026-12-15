/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.Frequencies
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.OutputDisjoint
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Source.Advance
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Index

/-! # The actual retained result coordinates follow the original paired window count -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Sampling QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma retained_window_actual_width {width : Nat} (capacity : Nat)
    (index : WindowIndex width) :
    windowSourceWidth capacity (positionForWindowIndex index) =
      index.queryHighRemaining capacity + index.queryLowWidth capacity + 1 := by
  unfold windowSourceWidth
  rw [chronologicalIndex_positionForWindowIndex]

private lemma retained_window_count_bound {width : Nat} (capacity : Nat)
    (index : WindowIndex width) :
    index.start + windowSourceWidth capacity (positionForWindowIndex index) ≤ width := by
  have active := window_source_width_eq capacity (positionForWindowIndex index)
  rw [chronologicalIndex_positionForWindowIndex] at active
  have original := active.trans (windowIndex_activeWidth index).symm
  exact (congrArg (Nat.add index.start) original).le.trans index.within

private def scheduledActualResult {width : Nat} (capacity : Nat)
    (index : WindowIndex width) (bit : Fin (windowSourceWidth capacity
      (positionForWindowIndex index))) : BitPosition width :=
  (index.stream, ⟨index.start + bit.val,
    (Nat.add_lt_add_left bit.isLt index.start).trans_le (retained_window_count_bound capacity
      index)⟩)

private lemma schedule_outcome_tags_width (width capacity : Nat) :
    (schedule width).map (fun index => windowSourceWidth capacity (positionForWindowIndex index)) =
      chronologicalOutcomeWidths width capacity :=
  List.map_congr_left (fun index _ => retained_window_actual_width capacity index)

private def scheduledActualFrequencyPairs (width capacity : Nat) :
    WindowOutcomeBits ((schedule width).map (fun index =>
      windowSourceWidth capacity (positionForWindowIndex index))) ≃
        Fin (2 ^ width) × Fin (2 ^ width) :=
  (Equiv.cast (congrArg WindowOutcomeBits (schedule_outcome_tags_width width capacity))).trans
    (chronologicalFrequencyPairs width capacity)

private lemma position_for_chronological_index {width : Nat}
    (position : Fin (windowCount width + windowCount width)) :
    positionForWindowIndex (chronologicalIndex width position) = position := by
  refine Fin.addCases (m := windowCount width) (n := windowCount width)
    (fun index => ?_) (fun index => ?_) position
  · simp only [chronologicalIndex_first, positionForWindowIndex, Fin.val_zero, ite_true,
    Fin.rev_rev]
  · simp only [chronologicalIndex_second, positionForWindowIndex, Fin.val_one, Nat.one_ne_zero,
      ite_false, Fin.rev_rev]

private lemma distinct_actual_readout_positions {width : Nat} (capacity : Nat)
    (left right : WindowIndex width)
    (before : (positionForWindowIndex left).val < (positionForWindowIndex right).val)
    (first : Fin (windowSourceWidth capacity (positionForWindowIndex left)))
    (last : Fin (windowSourceWidth capacity (positionForWindowIndex right))) :
    scheduledActualResult capacity left first ≠ scheduledActualResult capacity right last := by
  have separate := chronological_stream_bit_separated capacity
    (positionForWindowIndex left) (positionForWindowIndex right) before first last
  intro equal
  apply separate
  rw [chronologicalIndex_positionForWindowIndex, chronologicalIndex_positionForWindowIndex]
  exact congrArg (fun coordinate : BitPosition width => (coordinate.1, coordinate.2.val)) equal

private lemma ordered_scheduled_readouts (width capacity : Nat) :
    (schedule width).Pairwise (fun left right => ∀ first last,
      scheduledActualResult capacity left first ≠ scheduledActualResult capacity right last) := by
  rw [List.pairwise_iff_getElem]
  intro i j insideI insideJ ordered first last
  apply distinct_actual_readout_positions
  simpa only [schedule, List.finRange, List.map_ofFn, Function.comp_def,
    List.getElem_ofFn, position_for_chronological_index] using ordered

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
