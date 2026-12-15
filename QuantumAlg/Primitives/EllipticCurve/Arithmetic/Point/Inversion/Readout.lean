/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Frame.Validity
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.WidthPlacement.Coordinates.Words

/-!
# Actual point-frame readouts of the intrinsic EEA subsystem

These equations read the supplied real point label at its physical word,
numerator, tail and C/N/W positions. Every unused capacity bit remains in
the existing complement. The saved A is the original intrinsic physical
reverseWord (largeWord source), not an ordinary widened numerical A.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Readout

noncomputable section

open BinaryLabelEncoding
open MAU.Inversion
open MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned
open ControlledResidentWidthPlacement

/-- The actual selected subsystem is obtained from the same physical injection as the body. -/
def source {small capacity : Nat} (within : small ≤ capacity) (state : Frame.Raw capacity) :
    ControlledResidentFrame.Data small := ControlledResidentWidthPlacement.source within state

/-- This is precisely the saved physical-word parameter of the original reused EEA. -/
def savedA {small capacity : Nat} (within : small ≤ capacity) (state : Frame.Raw capacity) :
    Fin (2 ^ small) := ControlledResidentReuse.WidthPlacement.savedPhysicalWord within state

lemma savedA_original {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity) :
    savedA within state = WorkspaceReuse.reverseWord (WorkspaceReuse.largeWord
      (source within state).1) := rfl

lemma firstWord_source_get {small capacity : Nat} (within : small ≤ capacity)
    (index : Fin (small + 3)) (state : Frame.Raw capacity) :
    (source within state).1.1.1.firstWord.getMsbD index.val =
      (Frame.work1ExtendedBit capacity (extendedWord within index)).get state := by
  have actual := source_read within
    (ControlledResidentReuse.WidthPlacement.registerBit small (SharedEEA.firstWordBit small index))
    state
  rw [firstWord_lens] at actual
  exact (SharedEEA.firstWordBit_get small index _).symm.trans actual

lemma secondWord_source_get {small capacity : Nat} (within : small ≤ capacity)
    (index : Fin (small + 3)) (state : Frame.Raw capacity) :
    (source within state).1.1.1.secondWord.getMsbD index.val =
      (Frame.work2ExtendedBit capacity (extendedWord within index)).get state := by
  have actual := source_read within
    (ControlledResidentReuse.WidthPlacement.registerBit small (SharedEEA.secondWordBit small index))
    state
  rw [secondWord_lens] at actual
  exact (SharedEEA.secondWordBit_get small index _).symm.trans actual

/-- Actual A payload positions are independent of every unused high capacity position. -/
lemma A_lens {small capacity : Nat} (within : small ≤ capacity) (index : Fin small) :
    carrierBit within
        (ControlledResidentReuse.WidthPlacement.registerBit small
          (SharedEEA.firstWordBit small ⟨index.val, by omega⟩)) =
      Frame.work1Bit capacity ⟨index.val, by have bound := index.isLt; omega⟩ := by
  have actual := firstWord_lens within ⟨index.val, by omega⟩
  have same : extendedWord within ⟨index.val, by omega⟩ =
      (⟨index.val, by have bound := index.isLt; omega⟩ : Fin (capacity + 3)) :=
    Fin.ext (extendedWord_payload within index)
  rw [same] at actual
  exact actual

/-- Each saved big-endian bit is the caller's same original A physical position. -/
lemma savedA_physical_read {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity) (index : Fin small) :
    (finIdentityBit small index).get (savedA within state) =
      (Frame.work1Bit capacity ⟨index.val, by have bound := index.isLt; omega⟩).get state := by
  have actual := ControlledResidentReuse.WidthPlacement.savedPhysicalWord_read within state index
  rw [A_lens] at actual
  exact actual

lemma numerator_source_get {small capacity : Nat} (within : small ≤ capacity)
    (index : Fin small) (state : Frame.Raw capacity) :
    (source within state).1.2.val.testBit index.val =
      (Frame.numeratorBit capacity ⟨index.val, by have bound := index.isLt; omega⟩).get state := by
  have actual := source_read within
    (ControlledResidentReuse.WidthPlacement.numeratorBit small
      (finIdentityBit small (WireAddress.littleEndianWire index))) state
  rw [numerator_littleEndian_lens] at actual
  change (source within state).1.2.val.testBit
      (WireAddress.bitIndex (WireAddress.littleEndianWire index)).val =
    (Frame.numeratorBit capacity ⟨index.val, by have bound := index.isLt; omega⟩).get state
      at actual
  simpa only [WireAddress.bitIndex_littleEndianWire] using actual

lemma firstPad_source_get {small capacity : Nat} (within : small ≤ capacity)
    (index : Fin 3) (state : Frame.Raw capacity) :
    (source within state).1.1.1.firstWord.getMsbD (small + index.val) =
      (Frame.padBit capacity ⟨0, by decide⟩ index).get state := by
  have actual := firstWord_source_get within ⟨small + index.val, by omega⟩ state
  have same : extendedWord within ⟨small + index.val, by omega⟩ =
      (⟨capacity + index.val, by omega⟩ : Fin (capacity + 3)) :=
    Fin.ext (extendedWord_padding within index)
  rw [same] at actual
  simpa only [Frame.padBit, ite_true] using actual

lemma secondPad_source_get {small capacity : Nat} (within : small ≤ capacity)
    (index : Fin 3) (state : Frame.Raw capacity) :
    (source within state).1.1.1.secondWord.getMsbD (small + index.val) =
      (Frame.padBit capacity ⟨1, by decide⟩ index).get state := by
  have actual := secondWord_source_get within ⟨small + index.val, by omega⟩ state
  have same : extendedWord within ⟨small + index.val, by omega⟩ =
      (⟨capacity + index.val, by omega⟩ : Fin (capacity + 3)) :=
    Fin.ext (extendedWord_padding within index)
  rw [same] at actual
  simpa only [Frame.padBit, one_ne_zero, ite_false] using actual

lemma flags_actual {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity) : (source within state).2 = state.2 :=
  source_flags_actual within state

lemma C_actual {small capacity : Nat} (within : small ≤ capacity) (state : Frame.Raw capacity) :
    (source within state).2.1 = (Frame.pointControlBit capacity).get state :=
  congrArg Prod.fst (flags_actual within state)

lemma N_actual {small capacity : Nat} (within : small ≤ capacity) (state : Frame.Raw capacity) :
    (source within state).2.2.1 = (Frame.normalBit capacity).get state :=
  congrArg (fun flags => flags.2.1) (flags_actual within state)

lemma W_actual {small capacity : Nat} (within : small ≤ capacity) (state : Frame.Raw capacity) :
    (source within state).2.2.2 = (Frame.workBit capacity).get state :=
  congrArg (fun flags => flags.2.2) (flags_actual within state)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Readout
