/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Trace.Frequency
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.CoordinateSchedule

/-! # Complete coverage of the stored two-stream readout -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private def scheduledTraceWidths (total capacity : Nat) : List Nat :=
  (schedule total).map (fun index => windowSourceWidth capacity (positionForWindowIndex index))

private abbrev TraceSlot (widths : List Nat) :=
  (index : Fin widths.length) × Fin (widths.get index)

private lemma traceSlot_card (widths : List Nat) :
    Fintype.card (TraceSlot widths) = widths.sum := by
  unfold TraceSlot
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← List.sum_ofFn, List.ofFn_get]

private def scheduledTraceCell (total capacity : Nat) :
    TraceSlot (scheduledTraceWidths total capacity) → BitPosition total :=
  fun slot => writeTraceCoordinate (fun index => windowSourceWidth capacity
    (positionForWindowIndex index)) (schedule total) (scheduledActualResult capacity) slot.1 slot.2

private lemma scheduledTraceCell_injective (total capacity : Nat) :
    Function.Injective (scheduledTraceCell total capacity) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ same
  have separate := List.pairwise_iff_getElem.mp (ordered_scheduled_readouts total capacity)
  unfold scheduledTraceCell writeTraceCoordinate at same
  dsimp only at same
  rcases lt_trichotomy i.val j.val with earlier | equal | later
  · exact (separate i.val j.val (by simpa [scheduledTraceWidths] using i.isLt)
      (by simpa [scheduledTraceWidths] using j.isLt) earlier _ _ same).elim
  · have eq := Fin.ext equal
    subst j
    have bit := congrArg (fun cell => cell.2.val) same
    exact congrArg (Sigma.mk i) (Fin.ext (Nat.add_left_cancel bit))
  · exact (separate j.val i.val (by simpa [scheduledTraceWidths] using j.isLt)
      (by simpa [scheduledTraceWidths] using i.isLt) later _ _ same.symm).elim

private lemma scheduledTraceSlot_count (total capacity : Nat) :
    Fintype.card (TraceSlot (scheduledTraceWidths total capacity)) = total + total := by
  rw [traceSlot_card]
  unfold scheduledTraceWidths
  rw [schedule_outcome_tags_width, ← window_bit_count_eq_sum, chronological_outcome_width_count]

private lemma scheduledTraceCell_bijective (total capacity : Nat) :
    Function.Bijective (scheduledTraceCell total capacity) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨scheduledTraceCell_injective total capacity, ?_⟩
  rw [scheduledTraceSlot_count, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, two_mul]

private def scheduledTraceValue (total capacity : Nat)
    (bits : WindowOutcomeBits (scheduledTraceWidths total capacity))
    (slot : TraceSlot (scheduledTraceWidths total capacity)) : Fin 2 :=
  tupleCoordinates _ (outcomeBlockAt (scheduledTraceWidths total capacity) slot.1 bits) slot.2

/-- Each retained cell is written by a unique chronological bit and stores its actual value. -/
private lemma scheduledTraceCell_values (total capacity : Nat) {ctx : RuntimeCtx .quantum}
    (results : BitPosition total → CWriteRef ctx (.finite 2)) (store : Store ctx)
    (bits : WindowOutcomeBits (scheduledTraceWidths total capacity))
    (recorded : recordedResultTrace
      (fun index => windowSourceWidth capacity (positionForWindowIndex index))
      (scheduledActualResult capacity) results store (schedule total) bits)
    (cell : BitPosition total) :
    ∃! slot, scheduledTraceCell total capacity slot = cell ∧
      readRetainedBit results store cell = scheduledTraceValue total capacity bits slot := by
  obtain ⟨slot, rfl⟩ := (scheduledTraceCell_bijective total capacity).surjective cell
  have value := trace_at_mapped_width (fun index => windowSourceWidth capacity
    (positionForWindowIndex index)) (schedule total) (scheduledActualResult capacity)
    results store bits recorded slot.1 slot.2
  exact ⟨slot, ⟨rfl, value⟩, fun other same =>
    scheduledTraceCell_injective total capacity same.1⟩

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
