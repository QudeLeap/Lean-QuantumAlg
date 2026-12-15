/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Readout.Metadata
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Registers.BitExt
import all QuantumAlg.Util.Nat.FixedWidth
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.WidthPlacement.Identity

/-!
# Complete intrinsic source from the caller's named physical frame fields

The premise reads the real carrier words, six tail bits, history, pool,
numerator and C/N/W. It does not assert an assembled caller label or a
numerical equality for saved A. All unselected capacity systems remain
arbitrary. Expected source fields are supplied independently by the caller.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion

noncomputable section

open MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned
open ControlledResidentWidthPlacement

/-- Exact named-field readouts of the caller's entire selected physical source. -/
structure SourceReads {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity) (expected : ControlledResidentFrame.Data small) : Prop where
  /-- Every physical first-word position, including all three distinct tail systems. -/
  firstWord : ∀ index : Fin (small + 3),
    (Frame.work1ExtendedBit capacity (extendedWord within index)).get state =
      expected.1.1.1.firstWord.getMsbD index.val
  /-- Every physical second-word position, including all three distinct tail systems. -/
  secondWord : ∀ index : Fin (small + 3),
    (Frame.work2ExtendedBit capacity (extendedWord within index)).get state =
      expected.1.1.1.secondWord.getMsbD index.val
  /-- The complete actual coefficient length at the same numerical significance. -/
  coefficientLength : ∀ index : Fin small.size,
    state.1.1.1.coefficientLength.getMsbD (capacity.size - small.size + index.val) =
      expected.1.1.1.coefficientLength.getMsbD index.val
  /-- The complete actual quotient length at the same numerical significance. -/
  quotientLength : ∀ index : Fin small.size,
    state.1.1.1.quotientLength.getMsbD (capacity.size - small.size + index.val) =
      expected.1.1.1.quotientLength.getMsbD index.val
  /-- The complete actual divisor length at the same numerical significance. -/
  divisorLength : ∀ index : Fin small.size,
    state.1.1.1.divisorLength.getMsbD (capacity.size - small.size + index.val) =
      expected.1.1.1.divisorLength.getMsbD index.val
  /-- The complete actual shift word at the same numerical significance. -/
  shift : ∀ index : Fin small.size,
    state.1.1.1.shift.getMsbD (capacity.size - small.size + index.val) =
      expected.1.1.1.shift.getMsbD index.val
  /-- The actual first internal phase flag. -/
  phase1 : state.1.1.1.flags.first = expected.1.1.1.flags.first
  /-- The actual second internal phase flag. -/
  phase2 : state.1.1.1.flags.second = expected.1.1.1.flags.second
  /-- The actual sign flag. -/
  sign : state.1.1.1.flags.sign = expected.1.1.1.flags.sign
  /-- The actual iteration flag. -/
  iteration : state.1.1.1.flags.iteration = expected.1.1.1.flags.iteration
  /-- The actual internal EEA control system. -/
  control : state.1.1.1.control = expected.1.1.1.control
  /-- All selected physical address-pool bits. -/
  address : ∀ index : Fin (small.size + 1),
    state.1.1.2.1.getMsbD (capacity.size + 1 - (small.size + 1) + index.val) =
      expected.1.1.2.1.getMsbD index.val
  /-- All selected physical prefix-pool bits. -/
  prefixWord : ∀ index : Fin (small.size + 1),
    state.1.1.2.2.1.getMsbD (capacity.size + 1 - (small.size + 1) + index.val) =
      expected.1.1.2.2.1.getMsbD index.val
  /-- The actual conjunction pool system. -/
  conjunction : state.1.1.2.2.2 = expected.1.1.2.2.2
  /-- Every actual numerical numerator position, including a real extra high bit. -/
  numerator : ∀ index : Fin small,
    (Frame.numeratorBit capacity ⟨index.val, by have bound := index.isLt; omega⟩).get state =
      expected.1.2.val.testBit index.val
  /-- All three actual C/N/W values, including arbitrary retained work. -/
  flags : state.2 = expected.2

/-- Complete physical readouts determine the source beside the caller's own dirty complement. -/
lemma source_eq_of_actual_fields {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity) (expected : ControlledResidentFrame.Data small)
    (reads : SourceReads within state expected) : Readout.source within state = expected := by
  apply Prod.ext
  · apply Prod.ext
    · apply Prod.ext
      · apply Registers.ext_fields
        · apply BitVec.eq_of_getMsbD_eq
          intro index bounded
          exact (Readout.firstWord_source_get within ⟨index, bounded⟩ state).trans
            (reads.firstWord ⟨index, bounded⟩)
        · apply BitVec.eq_of_getMsbD_eq
          intro index bounded
          exact (Readout.secondWord_source_get within ⟨index, bounded⟩ state).trans
            (reads.secondWord ⟨index, bounded⟩)
        · apply BitVec.eq_of_getMsbD_eq
          intro index bounded
          exact (Readout.coefficientLength_source_get within ⟨index, bounded⟩ state).trans
            (reads.coefficientLength ⟨index, bounded⟩)
        · apply BitVec.eq_of_getMsbD_eq
          intro index bounded
          exact (Readout.quotientLength_source_get within ⟨index, bounded⟩ state).trans
            (reads.quotientLength ⟨index, bounded⟩)
        · apply BitVec.eq_of_getMsbD_eq
          intro index bounded
          exact (Readout.divisorLength_source_get within ⟨index, bounded⟩ state).trans
            (reads.divisorLength ⟨index, bounded⟩)
        · apply BitVec.eq_of_getMsbD_eq
          intro index bounded
          exact (Readout.shift_source_get within ⟨index, bounded⟩ state).trans
            (reads.shift ⟨index, bounded⟩)
        · exact (Readout.phase1Bit_source_get within state).trans reads.phase1
        · exact (Readout.phase2Bit_source_get within state).trans reads.phase2
        · exact (Readout.signBit_source_get within state).trans reads.sign
        · exact (Readout.iterationBit_source_get within state).trans reads.iteration
        · exact (Readout.controlBit_source_get within state).trans reads.control
      · apply Prod.ext
        · apply BitVec.eq_of_getMsbD_eq
          intro index bounded
          exact (Readout.address_source_get within ⟨index, bounded⟩ state).trans
            (reads.address ⟨index, bounded⟩)
        · apply Prod.ext
          · apply BitVec.eq_of_getMsbD_eq
            intro index bounded
            exact (Readout.prefix_source_get within ⟨index, bounded⟩ state).trans
              (reads.prefixWord ⟨index, bounded⟩)
          · exact (Readout.conjunction_source_get within state).trans reads.conjunction
    · apply Nat.FixedWidth.word_eq_of_testBit_eq
      intro index
      exact (Readout.numerator_source_get within index state).trans (reads.numerator index)
  · exact (Readout.flags_actual within state).trans reads.flags


/-- Only the selected pool positions are clean; all unselected capacity bits may be dirty. -/
structure SelectedCleanPool {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity) : Prop where
  /-- Every selected address position is physically zero. -/
  address : ∀ index : Fin (small.size + 1),
    state.1.1.2.1.getMsbD (capacity.size + 1 - (small.size + 1) + index.val) = false
  /-- Every selected prefix position is physically zero. -/
  prefixWord : ∀ index : Fin (small.size + 1),
    state.1.1.2.2.1.getMsbD (capacity.size + 1 - (small.size + 1) + index.val) = false
  /-- The same actual conjunction system is zero. -/
  conjunction : state.1.1.2.2.2 = false

lemma selectedCleanPool_source {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity) (clean : SelectedCleanPool within state) :
    (Readout.source within state).1.1.2 = (0, (0, false)) := by
  apply Prod.ext
  · apply BitVec.eq_of_getMsbD_eq
    intro index bounded
    exact ((Readout.address_source_get within ⟨index, bounded⟩ state).trans
      (clean.address ⟨index, bounded⟩)).trans (BitVec.getMsbD_zero (w := small.size + 1)
        (i := index)).symm
  · apply Prod.ext
    · apply BitVec.eq_of_getMsbD_eq
      intro index bounded
      exact ((Readout.prefix_source_get within ⟨index, bounded⟩ state).trans
        (clean.prefixWord ⟨index, bounded⟩)).trans (BitVec.getMsbD_zero (w := small.size + 1)
          (i := index)).symm
    · exact (Readout.conjunction_source_get within state).trans clean.conjunction

namespace Reuse

/-- Actual Y reset determines only the selected intrinsic numerator, leaving its complement free. -/
lemma numerator_reset {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity)
    (reset : ∀ index : Fin small,
      (Frame.numeratorBit capacity ⟨index.val, by have bound := index.isLt; omega⟩).get state =
        false) : (Readout.source within state).1.2 = 0 := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  exact ((Readout.numerator_source_get within index state).trans (reset index)).trans
    (Nat.zero_testBit index.val).symm

end Reuse

/-- Transport a proved width equality before inspecting any complete native instruction word. -/
lemma place_nativeWord_of_equal_width {gates : GateModel} {oracles : OracleModel}
    (small capacity : Nat) (within : small ≤ capacity) (same : small = capacity)
    (body : UnitaryCircuit gates oracles
      (QubitLayout.canonical (ControlledResidentFrame.encoding small).width).toQuantum) :
    (place within body).nativeWord = body.nativeWord := by
  subst capacity
  exact place_nativeWord_refl small body

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion
