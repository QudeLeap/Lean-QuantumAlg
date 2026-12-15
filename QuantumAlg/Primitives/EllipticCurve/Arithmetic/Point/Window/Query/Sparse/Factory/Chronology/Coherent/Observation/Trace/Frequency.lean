/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Frequency.Witness
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Mask.Rows

/-! # A complete recorded write trace reindexes the actual output by its stored frequency pair -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private def writeTraceCoordinate {Index : Type} {total : Nat}
    (width : Index → Nat) (indices : List Index)
    (position : ∀ index, Fin (width index) → BitPosition total)
    (index : Fin (indices.map width).length)
    (bit : Fin ((indices.map width).get index)) : BitPosition total :=
  let original : Fin indices.length := Fin.cast (List.length_map width) index
  position (indices.get original) (Fin.cast (by simp [original]) bit)

private lemma trace_at_mapped_width {Index : Type} {ctx : RuntimeCtx .quantum}
    {total : Nat} (width : Index → Nat) (indices : List Index)
    (position : ∀ index, Fin (width index) → BitPosition total)
    (results : BitPosition total → CWriteRef ctx (.finite 2)) (store : Store ctx)
    (bits : WindowOutcomeBits (indices.map width))
    (recorded : recordedResultTrace width position results store indices bits)
    (index : Fin (indices.map width).length)
    (bit : Fin ((indices.map width).get index)) :
    readRetainedBit results store (writeTraceCoordinate width indices position index bit) =
      tupleCoordinates _ (outcomeBlockAt (indices.map width) index bits) bit := by
  induction indices with
  | nil => exact Fin.elim0 index
  | cons current rest ih =>
      revert bit
      refine Fin.cases ?_ (fun later => ?_) index
      · exact recorded.1
      · exact ih bits.2 recorded.2 later

private structure RecordedFrequencyIndex {Raw Mask Frequency : Type}
    (stored : Raw → Frequency) (masked : Raw → Mask) where
  index : Raw ≃ Frequency × Mask
  frequency : ∀ raw, stored raw = (index raw).1
  mask : ∀ raw, masked raw = (index raw).2

private def attach_frequency_index {Raw Tag Frequency Mask : Type}
    (tag : Raw ≃ Tag × Mask) (own : Tag × Mask ≃ Frequency × Mask)
    (stored : Raw → Frequency)
    (emits : ∀ pair, (own pair).1 = stored (tag.symm pair))
    (keeps : ∀ pair, (own pair).2 = pair.2) :
    RecordedFrequencyIndex stored (fun raw => (tag raw).2) :=
  @RecordedFrequencyIndex.mk _ _ _ _ _ (tag.trans own)
    (fun raw => ((emits (tag raw)).trans (congrArg stored (tag.symm_apply_apply raw))).symm)
    (fun raw => (keeps (tag raw)).symm)

private lemma write_trace_of_inverse_tag {Raw Tag Mask Output : Type}
    (tag : Raw ≃ Tag × Mask) (record : Raw → Output) (trace : Output → Tag → Prop)
    (verified : ∀ raw, trace (record raw) (tag raw).1) (mask : Mask) (bits : Tag) :
    trace (record (tag.symm (bits, mask))) bits :=
  let moved := congrArg Prod.fst (tag.apply_symm_apply (bits, mask))
  let returned := record (tag.symm (bits, mask))
  (congrArg (trace returned) moved).mp (verified (tag.symm (bits, mask)))

private def recorded_frequency_after_trace {Index : Type}
    {ctx : RuntimeCtx .quantum} {total : Nat}
    (arithmetic : Index → Type) (width : Index → Nat) (indices : List Index)
    (store : ChronologicalMasks (fun index => arithmetic index × Bits (width index)) indices →
      Store ctx)
    (results : BitPosition total → CWriteRef ctx (.finite 2))
    (position : ∀ index, Fin (width index) → BitPosition total)
    (size : WindowOutcomeBits (indices.map width) ≃ (Fin (2 ^ total) × Fin (2 ^ total)))
    (recorded : ∀ raw, recordedResultTrace width position results
      (store raw) indices (chronologicalMaskTags arithmetic width indices raw).1) :
    RecordedFrequencyIndex (storedRoundFrequencies results ∘ store)
      (fun raw => (chronologicalMaskTags arithmetic width indices raw).2) :=
  let tag := chronologicalMaskTags arithmetic width indices
  let coordinates := writeTraceCoordinate width indices position
  let emitted := fun mask bits => store (tag.symm (bits, mask))
  let written (last : Store ctx) (bits : WindowOutcomeBits (indices.map width)) :=
    recordedResultTrace width position results last indices bits
  let read := write_trace_of_inverse_tag tag store written recorded
  let trace mask bits := trace_at_mapped_width width indices position results
    (emitted mask bits) bits (read mask bits)
  let own := actualStoredFrequencyMasks results (indices.map width) emitted coordinates trace size
  let stored := storedRoundFrequencies results ∘ store
  attach_frequency_index tag own stored (fun _ => rfl) (fun _ => rfl)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
