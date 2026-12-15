/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Readout
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.WidthPlacement.Coordinates.Metadata

/-! # Actual caller metadata and complete pool readouts of the selected EEA source -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Readout

noncomputable section

open QuantumAlg.EncodedBit BinaryLabelEncoding
open MAU.Inversion
open MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned
open ControlledResidentWidthPlacement
open ControlledResidentReuse.WidthPlacement

lemma coefficientLength_source_get {small capacity : Nat} (within : small ≤ capacity)
    (index : Fin small.size) (state : Frame.Raw capacity) :
    (source within state).1.1.1.coefficientLength.getMsbD index.val =
      state.1.1.1.coefficientLength.getMsbD (capacity.size - small.size + index.val) := by
  have actual := source_read within (registerBit small (coefficientLengthBit small index)) state
  rw [carrier_coefficientLengthBit] at actual
  change (coefficientLengthBit small index).get (source within state).1.1.1 =
    (coefficientLengthBit capacity (binaryWord (Nat.size_le_size within) index)).get
      state.1.1.1 at actual
  rw [SharedEEA.coefficientLengthBit_get, SharedEEA.coefficientLengthBit_get] at actual
  simpa only [binaryWord_value] using actual

lemma quotientLength_source_get {small capacity : Nat} (within : small ≤ capacity)
    (index : Fin small.size) (state : Frame.Raw capacity) :
    (source within state).1.1.1.quotientLength.getMsbD index.val =
      state.1.1.1.quotientLength.getMsbD (capacity.size - small.size + index.val) := by
  have actual := source_read within (registerBit small (quotientLengthBit small index)) state
  rw [carrier_quotientLengthBit] at actual
  change (quotientLengthBit small index).get (source within state).1.1.1 =
    (quotientLengthBit capacity (binaryWord (Nat.size_le_size within) index)).get
      state.1.1.1 at actual
  rw [SharedEEA.quotientLengthBit_get, SharedEEA.quotientLengthBit_get] at actual
  simpa only [binaryWord_value] using actual

lemma divisorLength_source_get {small capacity : Nat} (within : small ≤ capacity)
    (index : Fin small.size) (state : Frame.Raw capacity) :
    (source within state).1.1.1.divisorLength.getMsbD index.val =
      state.1.1.1.divisorLength.getMsbD (capacity.size - small.size + index.val) := by
  have actual := source_read within (registerBit small (divisorLengthBit small index)) state
  rw [carrier_divisorLengthBit] at actual
  change (divisorLengthBit small index).get (source within state).1.1.1 =
    (divisorLengthBit capacity (binaryWord (Nat.size_le_size within) index)).get
      state.1.1.1 at actual
  rw [SharedEEA.divisorLengthBit_get, SharedEEA.divisorLengthBit_get] at actual
  simpa only [binaryWord_value] using actual

lemma shift_source_get {small capacity : Nat} (within : small ≤ capacity)
    (index : Fin small.size) (state : Frame.Raw capacity) :
    (source within state).1.1.1.shift.getMsbD index.val =
      state.1.1.1.shift.getMsbD (capacity.size - small.size + index.val) := by
  have actual := source_read within (registerBit small (shiftBit small index)) state
  rw [carrier_shiftBit] at actual
  change (shiftBit small index).get (source within state).1.1.1 =
    (shiftBit capacity (binaryWord (Nat.size_le_size within) index)).get
      state.1.1.1 at actual
  rw [SharedEEA.shiftBit_get, SharedEEA.shiftBit_get] at actual
  simpa only [binaryWord_value] using actual

lemma phase1Bit_source_get {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity) :
    (source within state).1.1.1.flags.first = state.1.1.1.flags.first := by
  have actual := source_read within (registerBit small (phase1Bit small)) state
  rw [carrier_phase1Bit] at actual
  exact actual

lemma phase2Bit_source_get {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity) :
    (source within state).1.1.1.flags.second = state.1.1.1.flags.second := by
  have actual := source_read within (registerBit small (phase2Bit small)) state
  rw [carrier_phase2Bit] at actual
  exact actual

lemma signBit_source_get {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity) :
    (source within state).1.1.1.flags.sign = state.1.1.1.flags.sign := by
  have actual := source_read within (registerBit small (signBit small)) state
  rw [carrier_signBit] at actual
  exact actual

lemma iterationBit_source_get {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity) :
    (source within state).1.1.1.flags.iteration = state.1.1.1.flags.iteration := by
  have actual := source_read within (registerBit small (iterationBit small)) state
  rw [carrier_iterationBit] at actual
  exact actual

lemma controlBit_source_get {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity) :
    (source within state).1.1.1.control = state.1.1.1.control := by
  have actual := source_read within (registerBit small (controlBit small)) state
  rw [carrier_controlBit] at actual
  exact actual

lemma address_source_get {small capacity : Nat} (within : small ≤ capacity)
    (index : Fin (small.size + 1)) (state : Frame.Raw capacity) :
    (source within state).1.1.2.1.getMsbD index.val =
      state.1.1.2.1.getMsbD (capacity.size + 1 - (small.size + 1) + index.val) := by
  have actual := source_read within (poolBit small (addressPoolBit small index)) state
  rw [carrier_addressPoolBit] at actual
  change (SharedEEA.wordBit index).get (source within state).1.1.2.1 =
    (SharedEEA.wordBit
      (binaryWord (Nat.add_le_add_right (Nat.size_le_size within) 1) index)).get
        state.1.1.2.1 at actual
  rw [SharedEEA.wordBit_get, SharedEEA.wordBit_get] at actual
  simpa only [binaryWord_value] using actual

lemma prefix_source_get {small capacity : Nat} (within : small ≤ capacity)
    (index : Fin (small.size + 1)) (state : Frame.Raw capacity) :
    (source within state).1.1.2.2.1.getMsbD index.val =
      state.1.1.2.2.1.getMsbD (capacity.size + 1 - (small.size + 1) + index.val) := by
  have actual := source_read within (poolBit small (prefixPoolBit small index)) state
  rw [carrier_prefixPoolBit] at actual
  change (SharedEEA.wordBit index).get (source within state).1.1.2.2.1 =
    (SharedEEA.wordBit
      (binaryWord (Nat.add_le_add_right (Nat.size_le_size within) 1) index)).get
        state.1.1.2.2.1 at actual
  rw [SharedEEA.wordBit_get, SharedEEA.wordBit_get] at actual
  simpa only [binaryWord_value] using actual

lemma conjunction_source_get {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity) : (source within state).1.1.2.2.2 = state.1.1.2.2.2 := by
  have actual := source_read within (poolBit small (conjunctionPoolBit small)) state
  rw [carrier_conjunctionPoolBit] at actual
  exact actual

/-- The caller's complete actual clean pool establishes all three original intrinsic zero fields. -/
lemma cleanPool_source {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity) (clean : Frame.CleanPool state) :
    (source within state).1.1.2 = (0, (0, false)) := by
  apply Prod.ext
  · apply BitVec.eq_of_getMsbD_eq
    intro index withinWord
    have actual := address_source_get within ⟨index, withinWord⟩ state
    rw [show state.1.1.2.1 = 0 from congrArg Prod.fst clean] at actual
    exact actual.trans ((BitVec.getMsbD_zero (w := capacity.size + 1)
      (i := capacity.size + 1 - (small.size + 1) + index)).trans
        (BitVec.getMsbD_zero (w := small.size + 1) (i := index)).symm)
  · apply Prod.ext
    · apply BitVec.eq_of_getMsbD_eq
      intro index withinWord
      have actual := prefix_source_get within ⟨index, withinWord⟩ state
      rw [show state.1.1.2.2.1 = 0 from congrArg (fun pool => pool.2.1) clean] at actual
      exact actual.trans ((BitVec.getMsbD_zero (w := capacity.size + 1)
        (i := capacity.size + 1 - (small.size + 1) + index)).trans
          (BitVec.getMsbD_zero (w := small.size + 1) (i := index)).symm)
    · exact (conjunction_source_get within state).trans
        (congrArg (fun pool => pool.2.2) clean)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Readout
