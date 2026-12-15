/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Address
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Reused.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Core
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Readout
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.WidthPlacement
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Layout

/-!
# Original native seed conditions for inactive EEA execution

The existing paid seed acts on its real blank input with arbitrary complete
X and Y. Its output supplies the original selected pool, internal control,
full zero A and all capacity arithmetic flags. These are readouts of that
same seed output and require no field-domain condition on X or Y.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Normal

namespace Readout

noncomputable section

open MAU.Inversion MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned
open ControlledResidentWidthPlacement

variable (modulus capacity : Nat) (within : modulus.size ≤ capacity)
  (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)

private lemma seeded_readout_source :
    Point.Inversion.Readout.source within (seeded modulus capacity within input numerator flags) =
      ControlledResident.initial modulus (Frame.Field.lowWord modulus.size input)
        (Frame.Field.lowWord modulus.size numerator) (0, (0, false)) flags :=
  seeded_source modulus capacity within input numerator flags

/-- The actual seed output has the originally allocated zero intrinsic pool. -/
lemma seeded_selectedCleanPool :
    SelectedCleanPool within (seeded modulus capacity within input numerator flags) := by
  apply Point.Inversion.Call.selectedCleanPool_of_source within
  rw [seeded_readout_source]
  rfl

/-- The actual seed preserves the complete C/N/W tuple, including an unselected N. -/
lemma seeded_flags : (seeded modulus capacity within input numerator flags).2 = flags := by
  have actual := Point.Inversion.Readout.flags_actual within
    (seeded modulus capacity within input numerator flags)
  rw [seeded_readout_source] at actual
  exact actual.symm

/-- Original internal EEA control is false at the output of the same native seed. -/
lemma seeded_internalControl :
    (seeded modulus capacity within input numerator flags).1.1.1.control = false := by
  have actual := Point.Inversion.Readout.controlBit_source_get within
    (seeded modulus capacity within input numerator flags)
  rw [seeded_readout_source] at actual
  exact actual.symm

/-- Every actual capacity A bit is zero after the real seed, including its retained high bits. -/
lemma seeded_work1_zero :
    Frame.work1 (seeded modulus capacity within input numerator flags) = 0 := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  by_cases low : index.val < modulus.size
  · have actual := Point.Inversion.Readout.firstWord_source_get within
      ⟨index.val, by omega⟩
      (seeded modulus capacity within input numerator flags)
    have position : extendedWord within ⟨index.val, by omega⟩ =
        (⟨index.val, by have bound := index.isLt; omega⟩ : Fin (capacity + 3)) :=
      Fin.ext (extendedWord_payload within ⟨index.val, low⟩)
    rw [position, seeded_readout_source] at actual
    have fullRead := (SharedEEA.firstWordBit_get modulus.size ⟨index.val, by omega⟩
      (ControlledResident.initial modulus (Frame.Field.lowWord modulus.size input)
        (Frame.Field.lowWord modulus.size numerator) (0, (0, false)) flags).1.1.1).trans actual
    change (Frame.work1Bit modulus.size ⟨index.val, low⟩).get
        (ControlledResident.initial modulus (Frame.Field.lowWord modulus.size input)
          (Frame.Field.lowWord modulus.size numerator) (0, (0, false)) flags) =
      (Frame.work1Bit capacity index).get
        (seeded modulus capacity within input numerator flags) at fullRead
    rw [Frame.work1Bit_get, Frame.work1Bit_get,
      Point.Inversion.Call.initial_work1_zero] at fullRead
    simpa only [Fin.val_zero, Nat.zero_testBit] using fullRead.symm
  · have actual := outside_assemble within (blank capacity input numerator flags)
      (ControlledResident.initial modulus (Frame.Field.lowWord modulus.size input)
        (Frame.Field.lowWord modulus.size numerator) (0, (0, false)) flags)
      (Frame.work1Bit capacity index) (Wires.first_high_outside within index (by omega))
    rw [Frame.work1Bit_get, Frame.work1Bit_get, blank_work1] at actual
    simpa only [seeded, Fin.val_zero, Nat.zero_testBit] using actual

/-- The actual seed preserves every original numerator bit above and below the intrinsic width. -/
lemma seeded_numerator :
    Frame.numerator (seeded modulus capacity within input numerator flags) = numerator := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  by_cases low : index.val < modulus.size
  · have actual := Point.Inversion.Readout.numerator_source_get within ⟨index.val, low⟩
      (seeded modulus capacity within input numerator flags)
    rw [seeded_readout_source, ControlledResident.initial_numerator] at actual
    have selected := actual.symm
    rw [Frame.numeratorBit_get] at selected
    exact selected.trans
      (Frame.Field.lowWord_testBit modulus.size numerator ⟨index.val, low⟩)
  · have actual := outside_assemble within (blank capacity input numerator flags)
      (ControlledResident.initial modulus (Frame.Field.lowWord modulus.size input)
        (Frame.Field.lowWord modulus.size numerator) (0, (0, false)) flags)
      (Frame.numeratorBit capacity index) (Wires.numerator_high_outside within index (by omega))
    rw [Frame.numeratorBit_get, Frame.numeratorBit_get] at actual
    exact actual

/-- All capacity address bits are zero from actual selected zeros and the real blank complement. -/
lemma seeded_address_zero
    (index : Fin (NumberTheory.SharedEEA.ScanMetadata.addressWidth capacity)) :
    (Frame.scanBit capacity (Scanned.addressBit capacity index)).get
      (seeded modulus capacity within input numerator flags) = false := by
  apply Point.Inversion.Call.assemble_address_zero within
    (blank capacity input numerator flags) _ rfl index
  exact (Point.Inversion.Call.address_get capacity
    (blank capacity input numerator flags) index).trans BitVec.getMsbD_zero

/-- The actual seed gives all three capacity arithmetic flags, independently of both payloads. -/
lemma seeded_arithmeticFlags :
    ∀ index : Fin 3, (arithmeticFlag capacity index).get
      (seeded modulus capacity within input numerator flags) = false := by
  let state := seeded modulus capacity within input numerator flags
  have selected := seeded_selectedCleanPool modulus capacity within input numerator flags
  have reduction : (Frame.reductionBit capacity).get state = false :=
    seeded_address_zero modulus capacity within input numerator flags
      ⟨0, Nat.zero_lt_succ capacity.size⟩
  have latch : (Frame.latchBit capacity).get state = false := by
    by_cases same : modulus.size.size = capacity.size
    · have actual := selected.prefixWord ⟨0, Nat.zero_lt_succ modulus.size.size⟩
      have reading := (Frame.scanBit_get capacity
        (Scanned.prefixBit capacity ⟨0, Nat.zero_lt_succ capacity.size⟩) state).trans
          (Scanned.prefixBit_get capacity ⟨0, Nat.zero_lt_succ capacity.size⟩ state.1.1)
      exact reading.trans (by simpa only [same, Nat.sub_self, Nat.zero_add] using actual)
    · have gap : modulus.size.size < capacity.size :=
        by have bound := Nat.size_le_size within; omega
      have actual := outside_assemble within (blank capacity input numerator flags)
        (ControlledResident.initial modulus (Frame.Field.lowWord modulus.size input)
          (Frame.Field.lowWord modulus.size numerator) (0, (0, false)) flags)
        (Frame.latchBit capacity) (Wires.latch_outside within gap)
      have reading := (Frame.scanBit_get capacity
        (Scanned.prefixBit capacity ⟨0, Nat.zero_lt_succ capacity.size⟩)
          (blank capacity input numerator flags)).trans
          (Scanned.prefixBit_get capacity ⟨0, Nat.zero_lt_succ capacity.size⟩
            (blank capacity input numerator flags).1.1)
      exact actual.trans (reading.trans BitVec.getMsbD_zero)
  have lowering : (Frame.loweringBit capacity).get state = false :=
    ((Frame.scanBit_get capacity (Scanned.conjunctionBit capacity) state).trans
      (Scanned.conjunctionBit_get capacity state.1.1)).trans selected.conjunction
  intro index
  fin_cases index
  · exact reduction
  · exact latch
  · exact lowering

end

end Readout

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Normal
