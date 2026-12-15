/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Boundary
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Readout.Metadata
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Frame.Field
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Native.InPlace.Reuse.Words
import all
  QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.WidthPlacement

/-!
# Full physical EEA readouts when the complete numerator changes

The actual reset changes the full capacity-wide Y word. Every selected source
register, pad, pool and C/N/W coordinate remains original. Saved A is the exact
intrinsic physical word, with its original reversal, rather than a numerical
field-width approximation. Unselected high Y bits belong to the complement
and may really change when the complete physical word is reset.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Call

noncomputable section

open MAU.Inversion MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned
open ControlledResidentWidthPlacement

/-- A mathematical full-word label update, not an executable overwrite operation. -/
def withNumerator {capacity : Nat} (state : Frame.Raw capacity)
    (value : Fin (2 ^ capacity)) : Frame.Raw capacity :=
  ((state.1.1, value), state.2)

/-- Actual named physical fields read precisely the selected intrinsic source. -/
lemma actual_source_reads {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity) : SourceReads within state (Readout.source within state) where
  firstWord := fun index => (Readout.firstWord_source_get within index state).symm
  secondWord := fun index => (Readout.secondWord_source_get within index state).symm
  coefficientLength := fun index => (Readout.coefficientLength_source_get within index state).symm
  quotientLength := fun index => (Readout.quotientLength_source_get within index state).symm
  divisorLength := fun index => (Readout.divisorLength_source_get within index state).symm
  shift := fun index => (Readout.shift_source_get within index state).symm
  phase1 := (Readout.phase1Bit_source_get within state).symm
  phase2 := (Readout.phase2Bit_source_get within state).symm
  sign := (Readout.signBit_source_get within state).symm
  iteration := (Readout.iterationBit_source_get within state).symm
  control := (Readout.controlBit_source_get within state).symm
  address := fun index => (Readout.address_source_get within index state).symm
  prefixWord := fun index => (Readout.prefix_source_get within index state).symm
  conjunction := (Readout.conjunction_source_get within state).symm
  numerator := fun index => (Readout.numerator_source_get within index state).symm
  flags := (Readout.flags_actual within state).symm

/-- Replacing full physical Y changes only the selected intrinsic Y readout. -/
lemma source_withNumerator {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity) (value : Fin (2 ^ capacity)) :
    Readout.source within (withNumerator state value) =
      (((Readout.source within state).1.1, Frame.Field.lowWord small value),
        (Readout.source within state).2) := by
  have original := actual_source_reads within state
  apply source_eq_of_actual_fields within (withNumerator state value)
  exact {
    firstWord := original.firstWord
    secondWord := original.secondWord
    coefficientLength := original.coefficientLength
    quotientLength := original.quotientLength
    divisorLength := original.divisorLength
    shift := original.shift
    phase1 := original.phase1
    phase2 := original.phase2
    sign := original.sign
    iteration := original.iteration
    control := original.control
    address := original.address
    prefixWord := original.prefixWord
    conjunction := original.conjunction
    numerator := fun index => by
      rw [Frame.numeratorBit_get]
      exact (Frame.Field.lowWord_testBit small value index).symm
    flags := original.flags }

private lemma lowWord_zero (small capacity : Nat) :
    Frame.Field.lowWord small (0 : Fin (2 ^ capacity)) = 0 := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  rw [Frame.Field.lowWord_testBit]
  simp only [Fin.val_zero, Nat.zero_testBit]

lemma source_withNumerator_zero {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity) :
    Readout.source within (withNumerator state 0) =
      (((Readout.source within state).1.1, 0), (Readout.source within state).2) := by
  rw [source_withNumerator, lowWord_zero]

/-- The original complete physical saved A remains unchanged, including its reversal. -/
lemma savedA_withNumerator {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity) (value : Fin (2 ^ capacity)) :
    Readout.savedA within (withNumerator state value) = Readout.savedA within state := by
  rw [Readout.savedA_original, Readout.savedA_original, source_withNumerator]
  rfl

/-- Every selected original register bit, including all six pads and history, is retained. -/
lemma register_withNumerator {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity) (value : Fin (2 ^ capacity))
    (bit : EncodedBit (SharedEEA.encoding small)) :
    (carrierBit within (ControlledResidentReuse.WidthPlacement.registerBit small bit)).get
        (withNumerator state value) =
      (carrierBit within
        (ControlledResidentReuse.WidthPlacement.registerBit small bit)).get state := by
  have before := source_read within
    (ControlledResidentReuse.WidthPlacement.registerBit small bit) state
  have after := source_read within
    (ControlledResidentReuse.WidthPlacement.registerBit small bit) (withNumerator state value)
  change bit.get (Readout.source within state).1.1.1 = _ at before
  change bit.get (Readout.source within (withNumerator state value)).1.1.1 = _ at after
  rw [source_withNumerator] at after
  exact after.symm.trans before

/-- No whole-pool cleanliness is added when passing an actual full-Y update. -/
lemma selectedCleanPool_withNumerator {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity) (value : Fin (2 ^ capacity))
    (clean : SelectedCleanPool within state) :
    SelectedCleanPool within (withNumerator state value) :=
  ⟨clean.address, clean.prefixWord, clean.conjunction⟩

/-- C/N/W are actual retained physical flags, independently of the Y update. -/
lemma flags_withNumerator {capacity : Nat} (state : Frame.Raw capacity)
    (value : Fin (2 ^ capacity)) : (withNumerator state value).2 = state.2 := rfl

/-- Clearing an unselected nonzero high Y really changes the caller's complement. -/
lemma complement_withNumerator_zero_ne {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity) (selectedZero : (Readout.source within state).1.2 = 0)
    (fullNonzero : Frame.numerator state ≠ 0) :
    complement within (withNumerator state 0) ≠ complement within state := by
  intro same
  have selectedSame : Readout.source within (withNumerator state 0) =
      Readout.source within state := by
    rw [source_withNumerator_zero]
    exact Prod.ext (Prod.ext rfl selectedZero.symm) rfl
  have restored : withNumerator state 0 = state :=
    (eq_assemble_of_source within (withNumerator state 0) (Readout.source within state)
      selectedSame).trans (by
        rw [same]
        exact assemble_source_complement within state)
  exact fullNonzero (congrArg Frame.numerator restored).symm

/-- The actual assembled output has its complete supplied selected source, not just word values. -/
lemma source_assemble {small capacity : Nat} (within : small ≤ capacity)
    (value : ControlledResidentFrame.Data small) (saved : Complement within) :
    Readout.source within (assemble within value saved) = value :=
  congrArg Prod.fst ((full within).grouping.apply_symm_apply (value, saved))

/-- Actual complete source-pool zero readouts discharge precisely the selected physical pool. -/
lemma selectedCleanPool_of_source {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity) (clean : (Readout.source within state).1.1.2 = (0, (0, false))) :
    SelectedCleanPool within state := by
  constructor
  · intro index
    exact (Readout.address_source_get within index state).symm.trans
      ((congrArg (fun pool : Pool small => pool.1.getMsbD index.val) clean).trans
        BitVec.getMsbD_zero)
  · intro index
    exact (Readout.prefix_source_get within index state).symm.trans
      ((congrArg (fun pool : Pool small => pool.2.1.getMsbD index.val) clean).trans
        BitVec.getMsbD_zero)
  · exact (Readout.conjunction_source_get within state).symm.trans
      (congrArg (fun pool : Pool small => pool.2.2) clean)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Call
