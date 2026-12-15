/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.ResultTuple
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Frequency.Reindex
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Mask.Rows
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Decode

/-! # The actual decoded pair identifies every retained chronological outcome bit -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Decode

noncomputable section

private def storedRoundFrequencies {ctx : RuntimeCtx .quantum} {total : Nat}
    (results : BitPosition total → CWriteRef ctx (.finite 2)) (store : Store ctx) :
    Fin (2 ^ total) × Fin (2 ^ total) :=
  (storedFrequency results 0 store, storedFrequency results 1 store)

private lemma read_eq_of_stored_frequency {ctx : RuntimeCtx .quantum} {total : Nat}
    (results : BitPosition total → CWriteRef ctx (.finite 2))
    (before after : Store ctx) (stream : Fin 2)
    (same : storedFrequency results stream before =
      storedFrequency results stream after) (bit : Fin total) :
    (before.read (.storage (results (stream, bit)).toCStorageRef)).toFin =
      (after.read (.storage (results (stream, bit)).toCStorageRef)).toFin := by
  change qftReverseBits total (binaryEquiv total (storedStream results stream before)) =
    qftReverseBits total (binaryEquiv total (storedStream results stream after)) at same
  have reverse : Function.Involutive (qftReverseBits total) :=
    qftReverseBits_involutive total
  have raw := reverse.injective same
  have bits := (binaryEquiv total).injective raw
  exact (windowDecode_storedStream_coordinate results stream before bit).symm.trans
    ((congrArg (fun row => tupleCoordinates total row bit) bits).trans
      (windowDecode_storedStream_coordinate results stream after bit))

private lemma read_eq_of_stored_round_frequencies {ctx : RuntimeCtx .quantum} {total : Nat}
    (results : BitPosition total → CWriteRef ctx (.finite 2))
    (before after : Store ctx)
    (same : storedRoundFrequencies results before = storedRoundFrequencies results after)
    (coordinate : BitPosition total) :
    (before.read (.storage (results coordinate).toCStorageRef)).toFin =
      (after.read (.storage (results coordinate).toCStorageRef)).toFin := by
  rcases coordinate with ⟨stream, bit⟩
  have first : storedFrequency results 0 before = storedFrequency results 0 after :=
    congrArg Prod.fst same
  have second : storedFrequency results 1 before =
      storedFrequency results 1 after := congrArg Prod.snd same
  fin_cases stream
  · exact read_eq_of_stored_frequency results before after 0 first bit
  · exact read_eq_of_stored_frequency results before after 1 second bit

private lemma stored_outcomes_injective {ctx : RuntimeCtx .quantum} {total : Nat}
    (results : BitPosition total → CWriteRef ctx (.finite 2)) (widths : List Nat)
    (position : ∀ index : Fin widths.length, Fin (widths.get index) → BitPosition total)
    (emitted : WindowOutcomeBits widths → Store ctx)
    (recorded : ∀ tag (index : Fin widths.length) (bit : Fin (widths.get index)),
      ((emitted tag).read (.storage (results (position index bit)).toCStorageRef)).toFin =
        tupleCoordinates (widths.get index) (outcomeBlockAt widths index tag) bit) :
    Function.Injective (storedRoundFrequencies results ∘ emitted) := by
  intro before after same
  apply window_outcome_tuple_ext
  intro index bit
  exact (recorded before index bit).symm.trans
    ((read_eq_of_stored_round_frequencies results _ _ same (position index bit)).trans
      (recorded after index bit))

private def actualStoredFrequencyMasks {ctx : RuntimeCtx .quantum} {total : Nat}
    (results : BitPosition total → CWriteRef ctx (.finite 2)) (widths : List Nat)
    {Mask : Type} (emitted : Mask → WindowOutcomeBits widths → Store ctx)
    (position : ∀ index : Fin widths.length, Fin (widths.get index) → BitPosition total)
    (recorded : ∀ mask tag (index : Fin widths.length) (bit : Fin (widths.get index)),
      ((emitted mask tag).read (.storage (results (position index bit)).toCStorageRef)).toFin =
        tupleCoordinates (widths.get index) (outcomeBlockAt widths index tag) bit)
    (size : WindowOutcomeBits widths ≃ (Fin (2 ^ total) × Fin (2 ^ total))) :
    WindowOutcomeBits widths × Mask ≃ (Fin (2 ^ total) × Fin (2 ^ total)) × Mask :=
  letI := chronologicalFrequencyFintype widths
  stored_frequency_mask_equiv size (fun mask => storedRoundFrequencies results ∘ emitted mask)
    (fun mask => stored_outcomes_injective results widths position (emitted mask) (recorded mask))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
