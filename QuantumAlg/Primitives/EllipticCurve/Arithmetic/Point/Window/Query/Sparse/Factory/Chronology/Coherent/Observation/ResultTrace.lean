/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Recorded.Sequence.Laws
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.StoredFrequency

/-! # Ordered physical writes survive the exact complete measured sequence record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private def readRetainedBit {ctx : RuntimeCtx .quantum} {total : Nat}
    (results : BitPosition total → CWriteRef ctx (.finite 2))
    (store : Store ctx) (cell : BitPosition total) : Fin 2 :=
  (store.read (.storage (results cell).toCStorageRef)).toFin

private def recordedResultTrace {Index : Type} {ctx : RuntimeCtx .quantum} {total : Nat}
    (width : Index → Nat) (position : ∀ index, Fin (width index) → BitPosition total)
    (results : BitPosition total → CWriteRef ctx (.finite 2))
    (store : Store ctx) : ∀ (indices : List Index), WindowOutcomeBits (indices.map width) → Prop
  | [], _ => True
  | index :: rest, bits =>
      (∀ bit : Fin (width index),
        readRetainedBit results store (position index bit) =
          tupleCoordinates (width index) bits.1 bit) ∧
      recordedResultTrace width position results store rest bits.2

private def OutsideWrites {Index : Type} {total : Nat}
    {width : Index → Nat} (position : ∀ index, Fin (width index) → BitPosition total)
    (indices : List Index) (cell : BitPosition total) : Prop :=
  ∀ index ∈ indices, ∀ bit, cell ≠ position index bit

private def WindowWriteTrace {Index : Type} {ctx : RuntimeCtx .quantum} {total : Nat}
    {width : Index → Nat} (position : ∀ index, Fin (width index) → BitPosition total)
    (results : BitPosition total → CWriteRef ctx (.finite 2))
    (before after : Store ctx) (indices : List Index)
    (bits : WindowOutcomeBits (indices.map width)) : Prop :=
  recordedResultTrace width position results after indices bits ∧
    ∀ cell, OutsideWrites position indices cell →
      readRetainedBit results after cell = readRetainedBit results before cell

private lemma write_trace_id {Index : Type} {ctx : RuntimeCtx .quantum} {total : Nat}
    {width : Index → Nat} (position : ∀ index, Fin (width index) → BitPosition total)
    (results : BitPosition total → CWriteRef ctx (.finite 2)) (store : Store ctx) :
    WindowWriteTrace position results store store [] () :=
  ⟨True.intro, fun _ _ => rfl⟩

private lemma outside_writes_singleton {Index : Type} {total : Nat} {width : Index → Nat}
    (position : ∀ index, Fin (width index) → BitPosition total)
    (index : Index) (rest : List Index) (cell : BitPosition total)
    (outside : OutsideWrites position (index :: rest) cell) :
    OutsideWrites position [index] cell :=
  fun next member => outside next (List.mem_append_left rest member)

private lemma outside_writes_tail {Index : Type} {total : Nat} {width : Index → Nat}
    (position : ∀ index, Fin (width index) → BitPosition total)
    (index : Index) (rest : List Index) (cell : BitPosition total)
    (outside : OutsideWrites position (index :: rest) cell) :
    OutsideWrites position rest cell :=
  fun next member => outside next (List.mem_cons_of_mem index member)

private lemma options_outside_all_writes {Index : Type} {ctx : RuntimeCtx .quantum} {total : Nat}
    {width : Index → Nat} (position : ∀ index, Fin (width index) → BitPosition total)
    (results : BitPosition total → CWriteRef ctx (.finite 2))
    (before between after : Store ctx) (index : Index) (rest : List Index)
    (first : ∀ cell, OutsideWrites position [index] cell →
      readRetainedBit results between cell = readRetainedBit results before cell)
    (last : ∀ cell, OutsideWrites position rest cell →
      readRetainedBit results after cell = readRetainedBit results between cell)
    (cell : BitPosition total) (outside : OutsideWrites position (index :: rest) cell) :
    readRetainedBit results after cell = readRetainedBit results before cell :=
  (last cell (outside_writes_tail position index rest cell outside)).trans
    (first cell (outside_writes_singleton position index rest cell outside))

private lemma write_traces_compose {Index : Type} {ctx : RuntimeCtx .quantum} {total : Nat}
    {width : Index → Nat} (position : ∀ index, Fin (width index) → BitPosition total)
    (results : BitPosition total → CWriteRef ctx (.finite 2))
    (before between after actual : Store ctx) (index : Index) (rest : List Index)
    (bits : Bits (width index)) (later : WindowOutcomeBits (rest.map width))
    (first : WindowWriteTrace position results before between [index] (bits, ()))
    (last : WindowWriteTrace position results between after rest later)
    (separate : ∀ future ∈ rest, ∀ bit nextBit, position index bit ≠ position future nextBit)
    (records : actual = after) :
    WindowWriteTrace position results before actual (index :: rest) (bits, later) := by
  subst actual
  refine ⟨⟨?_, last.1⟩, ?_⟩
  · intro bit
    let cell := position index bit
    have kept : OutsideWrites position rest cell := fun next included nextBit =>
      separate next included bit nextBit
    exact (last.2 cell kept).trans (first.1.1 bit)
  · exact options_outside_all_writes position results before between after index rest first.2 last.2

private lemma recorded_trace_at_position {Index : Type} {ctx : RuntimeCtx .quantum}
    {total : Nat} (width : Index → Nat)
    (position : ∀ index, Fin (width index) → BitPosition total)
    (results : BitPosition total → CWriteRef ctx (.finite 2)) (store : Store ctx)
    (indices : List Index) (bits : WindowOutcomeBits (indices.map width))
    (recorded : recordedResultTrace width position results store indices bits) :
    ∀ index : Fin indices.length, ∀ bit : Fin (width (indices.get index)),
      readRetainedBit results store (position (indices.get index) bit) =
      tupleCoordinates _ (outcomeBlockAt (indices.map width)
        (Fin.cast (List.length_map width).symm index) bits)
        (Fin.cast (by simp) bit) := by
  induction indices with
  | nil =>
      intro index
      exact Fin.elim0 index
  | cons index rest ih =>
      intro cur
      refine Fin.cases ?_ (fun later => ?_) cur
      · exact recorded.1
      · exact ih bits.2 recorded.2 later

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
