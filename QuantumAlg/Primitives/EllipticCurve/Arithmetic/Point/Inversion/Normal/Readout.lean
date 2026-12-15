/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.Ports

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.DecodedSchedule
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Terminal.Position
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Native.Schedule
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Macro.Frame

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Core
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Frame.Field
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports.Field
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Initial.ResidentSeed.Frame
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.Seed
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.Frame
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Output.Orientation
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Output.Copy

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Wires

/-!
# Complete actual normal-forward producer facts

The real source and native seed come from Core. Complete Work2 canonicality
uses the genuine full incoming field value bound. Capacity arithmetic flags
use either their selected physical reads or actual untouched zero systems;
a selected clean pool alone does not imply these three flags are clean.
This module does not implement the enclosing E/N control envelope or a
uniform runtime-modulus loader.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Normal

namespace Readout

noncomputable section

open EncodedBit
open MAU.Inversion MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned
open ControlledResidentWidthPlacement

/-- The full incoming field bound, rather than a high-zero assumption, recovers its source value. -/
lemma input_lowWord_val {modulus capacity : Nat} (input : Fin (2 ^ capacity))
    (bounded : input.val < modulus) :
    (Frame.Field.lowWord modulus.size input).val = input.val := by
  change ((BitVec.equivFin.symm input).setWidth modulus.size).toNat = input.val
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (bounded.trans (Nat.lt_size_self modulus))

private lemma reverse_zero (width : Nat) : (0#width).reverse = 0#width := by
  apply BitVec.eq_of_getMsbD_eq
  intro index _
  simp only [BitVec.getMsbD_reverse, BitVec.getLsbD_zero, BitVec.getMsbD_zero]

/-- The complete initial physical A word really is zero in the genuine blank boundary. -/
lemma blank_work1 (capacity : Nat) (input numerator : Fin (2 ^ capacity))
    (flags : Frame.Controls) : Frame.work1 (blank capacity input numerator flags) = 0 := by
  change BitVec.equivFin ((0#(capacity + 3)).reverse.setWidth capacity) = 0
  rw [reverse_zero, BitVec.setWidth_zero]
  rfl

/-- Work2's original full reversal and truncation read exactly the actual supplied full word. -/
lemma blank_work2 (capacity : Nat) (input numerator : Fin (2 ^ capacity))
    (flags : Frame.Controls) : Frame.work2 (blank capacity input numerator flags) = input := by
  change BitVec.equivFin
    ((((BitVec.ofFin input).setWidth (capacity + 3)).reverse.reverse).setWidth capacity) = input
  rw [BitVec.reverse_reverse_eq, BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq]
  exact BitVec.equivFin.apply_symm_apply input

private lemma source_first_bit {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity) (index : Fin small) :
    (Frame.work1Bit capacity ⟨index.val, by have bound := index.isLt; omega⟩).get state =
      (Frame.work1Bit small index).get (Point.Inversion.Readout.source within state) := by
  have actual := source_read within
    (ControlledResidentReuse.WidthPlacement.registerBit small
      (SharedEEA.firstWordBit small ⟨index.val, by omega⟩)) state
  rw [Point.Inversion.Readout.A_lens] at actual
  exact actual.symm

private lemma second_bit_lens {small capacity : Nat} (within : small ≤ capacity)
    (index : Fin small) :
    carrierBit within (ControlledResidentReuse.WidthPlacement.registerBit small
        (SharedEEA.secondWordBit small ⟨index.val, by omega⟩)) =
      Frame.work2Bit capacity ⟨index.val, by have bound := index.isLt; omega⟩ := by
  have actual := secondWord_lens within ⟨index.val, by omega⟩
  have same : extendedWord within ⟨index.val, by omega⟩ =
      (⟨index.val, by have bound := index.isLt; omega⟩ : Fin (capacity + 3)) :=
    Fin.ext (extendedWord_payload within index)
  rw [same] at actual
  exact actual

private lemma source_second_bit {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity) (index : Fin small) :
    (Frame.work2Bit capacity ⟨index.val, by have bound := index.isLt; omega⟩).get state =
      (Frame.work2Bit small index).get (Point.Inversion.Readout.source within state) := by
  have actual := source_read within
    (ControlledResidentReuse.WidthPlacement.registerBit small
      (SharedEEA.secondWordBit small ⟨index.val, by omega⟩)) state
  rw [second_bit_lens] at actual
  exact actual.symm

private lemma reduction_get (capacity : Nat) (state : Frame.Raw capacity) :
    (Frame.reductionBit capacity).get state = state.1.1.2.1.getMsbD 0 := by
  let index : Fin (NumberTheory.SharedEEA.ScanMetadata.addressWidth capacity) :=
    ⟨0, by unfold NumberTheory.SharedEEA.ScanMetadata.addressWidth; omega⟩
  exact (Frame.scanBit_get capacity (Scanned.addressBit capacity index) state).trans
    (Scanned.addressBit_get capacity index state.1.1)

private lemma latch_get (capacity : Nat) (state : Frame.Raw capacity) :
    (Frame.latchBit capacity).get state = state.1.1.2.2.1.getMsbD 0 := by
  let index : Fin (NumberTheory.SharedEEA.ScanMetadata.addressWidth capacity) :=
    ⟨0, by unfold NumberTheory.SharedEEA.ScanMetadata.addressWidth; omega⟩
  exact (Frame.scanBit_get capacity (Scanned.prefixBit capacity index) state).trans
    (Scanned.prefixBit_get capacity index state.1.1)

private lemma lowering_get (capacity : Nat) (state : Frame.Raw capacity) :
    (Frame.loweringBit capacity).get state = state.1.1.2.2.2 :=
  (Frame.scanBit_get capacity (Scanned.conjunctionBit capacity) state).trans
    (Scanned.conjunctionBit_get capacity state.1.1)

private lemma decoded_control (modulus input : Nat) (positive : 0 < input)
    (bounded : input < modulus) :
    (SharedEEA.DecodedSchedule.result modulus input positive bounded).control = false := by
  rfl

variable (modulus capacity : Nat) (within : modulus.size ≤ capacity)
  (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
  (positive : 0 < (Frame.Field.lowWord modulus.size input).val)
  (bounded : (Frame.Field.lowWord modulus.size input).val < modulus)

private lemma actual_output_source :
    Point.Inversion.Readout.source within
      (output modulus capacity within input numerator flags positive bounded) =
      ControlledResident.result modulus (Frame.Field.lowWord modulus.size input)
        positive bounded (Frame.Field.lowWord modulus.size numerator) (0, (0, false)) flags :=
  output_source modulus capacity within input numerator flags positive bounded

/-- The selected source pool is actually restored to its initialized zero label. -/
lemma output_selectedCleanPool :
    SelectedCleanPool within
      (output modulus capacity within input numerator flags positive bounded) where
  address := fun index => by
    have actual := Point.Inversion.Readout.address_source_get within index
      (output modulus capacity within input numerator flags positive bounded)
    rw [actual_output_source, ControlledResident.result_pool] at actual
    exact actual.symm.trans BitVec.getMsbD_zero
  prefixWord := fun index => by
    have actual := Point.Inversion.Readout.prefix_source_get within index
      (output modulus capacity within input numerator flags positive bounded)
    rw [actual_output_source, ControlledResident.result_pool] at actual
    exact actual.symm.trans BitVec.getMsbD_zero
  conjunction := by
    have actual := Point.Inversion.Readout.conjunction_source_get within
      (output modulus capacity within input numerator flags positive bounded)
    rw [actual_output_source, ControlledResident.result_pool] at actual
    exact actual.symm

/-- Full capacity A zero follows from selected real output bits and untouched initial high zeros. -/
lemma output_work1_zero
    (coprime : Nat.Coprime (Frame.Field.lowWord modulus.size input).val modulus) :
    Frame.work1 (output modulus capacity within input numerator flags positive bounded) = 0 := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  simp only [Fin.val_zero, Nat.zero_testBit]
  by_cases low : index.val < modulus.size
  · have actual := source_first_bit within
      (output modulus capacity within input numerator flags positive bounded) ⟨index.val, low⟩
    rw [Frame.work1Bit_get, Frame.work1Bit_get, actual_output_source] at actual
    have intrinsicZero : Frame.work1 (ControlledResident.result modulus
        (Frame.Field.lowWord modulus.size input) positive bounded
        (Frame.Field.lowWord modulus.size numerator) (0, (0, false)) flags) = 0 :=
      ControlledResident.result_work1_zero modulus
        (Frame.Field.lowWord modulus.size input) coprime positive bounded
        (Frame.Field.lowWord modulus.size numerator) (0, (0, false)) flags
    rw [intrinsicZero] at actual
    simpa only [Fin.val_zero, Nat.zero_testBit] using actual
  · have actual := output_outside modulus capacity within input numerator flags positive bounded
      (Frame.work1Bit capacity index) (Wires.first_high_outside within index (by omega))
    rw [Frame.work1Bit_get, Frame.work1Bit_get] at actual
    rw [blank_work1] at actual
    simpa only [Fin.val_zero, Nat.zero_testBit] using actual

/-- The original complete reversed saved-A interface is zero on its actual physical systems. -/
lemma output_savedA_zero
    (coprime : Nat.Coprime (Frame.Field.lowWord modulus.size input).val modulus) :
    Point.Inversion.Readout.savedA within
      (output modulus capacity within input numerator flags positive bounded) = 0 := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  simp only [Fin.val_zero, Nat.zero_testBit]
  have actual := Point.Inversion.Readout.savedA_physical_read within
    (output modulus capacity within input numerator flags positive bounded)
    (WireAddress.littleEndianWire index)
  change (Point.Inversion.Readout.savedA within
      (output modulus capacity within input numerator flags positive bounded)).val.testBit
        (WireAddress.bitIndex (WireAddress.littleEndianWire index)).val = _ at actual
  rw [WireAddress.bitIndex_littleEndianWire, Frame.work1Bit_get,
    output_work1_zero modulus capacity within input numerator flags positive bounded coprime]
    at actual
  simpa only [Fin.val_zero, Nat.zero_testBit] using actual

/-- Y is retained as the same whole capacity word, including arbitrary high payload systems. -/
lemma output_numerator :
    Frame.numerator (output modulus capacity within input numerator flags positive bounded) =
      numerator := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  by_cases low : index.val < modulus.size
  · have actual := Point.Inversion.Readout.numerator_source_get within ⟨index.val, low⟩
      (output modulus capacity within input numerator flags positive bounded)
    rw [actual_output_source, ControlledResident.result_numerator] at actual
    have selected := actual.symm
    rw [Frame.numeratorBit_get] at selected
    exact selected.trans
      (Frame.Field.lowWord_testBit modulus.size numerator ⟨index.val, low⟩)
  · have actual := output_outside modulus capacity within input numerator flags positive bounded
      (Frame.numeratorBit capacity index) (Wires.numerator_high_outside within index (by omega))
    rw [Frame.numeratorBit_get, Frame.numeratorBit_get] at actual
    exact actual

/-- All actual C/N/W values remain precisely their original complete tuple. -/
lemma output_flags :
    (output modulus capacity within input numerator flags positive bounded).2 = flags := by
  have actual := Point.Inversion.Readout.flags_actual within
    (output modulus capacity within input numerator flags positive bounded)
  rw [actual_output_source, ControlledResident.result_flags] at actual
  exact actual.symm

/-- The original internal EEA control is restored, without erasing its other history fields. -/
lemma output_internalControl :
    (output modulus capacity within input numerator flags positive bounded).1.1.1.control =
      false := by
  have actual := Point.Inversion.Readout.controlBit_source_get within
    (output modulus capacity within input numerator flags positive bounded)
  rw [actual_output_source] at actual
  have original : (ControlledResident.result modulus
      (Frame.Field.lowWord modulus.size input) positive bounded
      (Frame.Field.lowWord modulus.size numerator) (0, (0, false)) flags).1.1.1.control =
        false := by
    change (SharedEEA.InPlaceForward.result modulus
      (Frame.Field.lowWord modulus.size input).val positive bounded).control = false
    have first := (SharedEEA.InPlaceForward.result_retained modulus
      (Frame.Field.lowWord modulus.size input).val positive bounded).2.2.2.2.2
    have second := (SharedEEA.CorrectedSchedule.result_retained modulus
      (Frame.Field.lowWord modulus.size input).val positive bounded).2.2.2.2.2.2
    exact first.trans (second.trans
      (decoded_control modulus (Frame.Field.lowWord modulus.size input).val positive bounded))
  exact actual.symm.trans original

/-- The exact selected inverse word embedded in the real full Work2 capacity. -/
def extendedInverse : Fin (2 ^ capacity) :=
  ⟨(NumberTheory.SharedEEA.InverseOutput.word modulus
      (Frame.Field.lowWord modulus.size input).val positive bounded).val,
    (NumberTheory.SharedEEA.InverseOutput.word modulus
      (Frame.Field.lowWord modulus.size input).val positive bounded).isLt.trans_le
        (Nat.pow_le_pow_right (by decide) within)⟩

/-- The original full incoming field value bound forces the unused Work2 input bits to zero. -/
lemma output_work2 (fullBounded : input.val < modulus) :
    Frame.work2 (output modulus capacity within input numerator flags positive bounded) =
      extendedInverse modulus capacity within input positive bounded := by
  have original : Frame.work2
      (Point.Inversion.Readout.source within
        (output modulus capacity within input numerator flags positive bounded)) =
      NumberTheory.SharedEEA.InverseOutput.word modulus
        (Frame.Field.lowWord modulus.size input).val positive bounded := by
    rw [actual_output_source]
    exact ControlledResident.result_value modulus (Frame.Field.lowWord modulus.size input)
      positive bounded (Frame.Field.lowWord modulus.size numerator) (0, (0, false)) flags
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  by_cases low : index.val < modulus.size
  · have actual := source_second_bit within
      (output modulus capacity within input numerator flags positive bounded) ⟨index.val, low⟩
    rw [Frame.work2Bit_get, Frame.work2Bit_get, original] at actual
    exact actual
  · have actual := output_outside modulus capacity within input numerator flags positive bounded
      (Frame.work2Bit capacity index) (Wires.second_high_outside within index (by omega))
    rw [Frame.work2Bit_get, Frame.work2Bit_get] at actual
    rw [blank_work2] at actual
    have inputZero := Nat.testBit_eq_false_of_lt
      ((fullBounded.trans (Nat.lt_size_self modulus)).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega : modulus.size ≤ index.val)))
    have inverseZero := Nat.testBit_eq_false_of_lt
      ((NumberTheory.SharedEEA.InverseOutput.word modulus
        (Frame.Field.lowWord modulus.size input).val positive bounded).isLt.trans_le
          (Nat.pow_le_pow_right (by decide) (by omega : modulus.size ≤ index.val)))
    exact (actual.trans inputZero).trans inverseZero.symm

/-- The actual whole inverse is canonical on every original coprime nontrivial modulus domain. -/
lemma output_work2_canonical (nontrivial : 1 < modulus)
    (coprime : Nat.Coprime (Frame.Field.lowWord modulus.size input).val modulus)
    (fullBounded : input.val < modulus) :
    (Frame.work2 (output modulus capacity within input numerator flags positive bounded)).val <
      modulus := by
  rw [output_work2 modulus capacity within input numerator flags positive bounded fullBounded]
  exact NumberTheory.SharedEEA.InverseOutput.word_lt_modulus modulus
    (Frame.Field.lowWord modulus.size input).val nontrivial coprime positive bounded

/-- A real field-width bound gives Fits at this returned-value boundary, including p = 2^w. -/
lemma output_work2_fits (fieldWidth : Nat) (fieldBound : modulus ≤ 2 ^ fieldWidth)
    (nontrivial : 1 < modulus)
    (coprime : Nat.Coprime (Frame.Field.lowWord modulus.size input).val modulus)
    (fullBounded : input.val < modulus) :
    (Frame.work2 (output modulus capacity within input numerator flags positive bounded)).val <
      2 ^ fieldWidth :=
  (output_work2_canonical modulus capacity within input numerator flags positive bounded
    nontrivial coprime fullBounded).trans_le fieldBound

/-- The actual field port reads exactly the same whole inverse value once its real bound Fits. -/
lemma output_fieldValue (fieldWidth : Nat) (fieldBound : modulus ≤ 2 ^ fieldWidth)
    (nontrivial : 1 < modulus)
    (coprime : Nat.Coprime (Frame.Field.lowWord modulus.size input).val modulus)
    (fullBounded : input.val < modulus) :
    (WordPort.work2.fieldValue fieldWidth
      (output modulus capacity within input numerator flags positive bounded)).val =
      (Frame.work2
        (output modulus capacity within input numerator flags positive bounded)).val := by
  change ((BitVec.equivFin.symm (Frame.work2
    (output modulus capacity within input numerator flags positive bounded))).setWidth
      fieldWidth).toNat = _
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (output_work2_fits modulus capacity within input numerator flags
    positive bounded fieldWidth fieldBound nontrivial coprime fullBounded)

/-- The genuine field readout is canonical; its premise comes from the actual full input bound. -/
lemma output_fieldCanonical (fieldWidth : Nat) (fieldBound : modulus ≤ 2 ^ fieldWidth)
    (nontrivial : 1 < modulus)
    (coprime : Nat.Coprime (Frame.Field.lowWord modulus.size input).val modulus)
    (fullBounded : input.val < modulus) :
    (WordPort.work2.fieldValue fieldWidth
      (output modulus capacity within input numerator flags positive bounded)).val < modulus := by
  rw [output_fieldValue modulus capacity within input numerator flags positive bounded
    fieldWidth fieldBound nontrivial coprime fullBounded]
  exact output_work2_canonical modulus capacity within input numerator flags positive bounded
    nontrivial coprime fullBounded

/-- All three actual capacity arithmetic flags are clean after the real initialized forward. -/
lemma output_arithmeticFlags :
    (Frame.reductionBit capacity).get
        (output modulus capacity within input numerator flags positive bounded) = false ∧
      (Frame.latchBit capacity).get
        (output modulus capacity within input numerator flags positive bounded) = false ∧
      (Frame.loweringBit capacity).get
        (output modulus capacity within input numerator flags positive bounded) = false := by
  let actual := output_selectedCleanPool modulus capacity within input numerator flags
    positive bounded
  have lower := (lowering_get capacity _).trans actual.conjunction
  by_cases same : modulus.size.size = capacity.size
  · rw [reduction_get, latch_get]
    refine ⟨?_, ?_, lower⟩
    · simpa only [same, Nat.sub_self, Nat.zero_add] using actual.address ⟨0, by omega⟩
    · simpa only [same, Nat.sub_self, Nat.zero_add] using actual.prefixWord ⟨0, by omega⟩
  · have gap : modulus.size.size < capacity.size :=
      by have bound := Nat.size_le_size within; omega
    have clean := Frame.arithmetic_flags_clean capacity (blank capacity input numerator flags) rfl
    let outside := output_outside modulus capacity within input numerator flags positive bounded
    exact ⟨(outside (Frame.reductionBit capacity) (Wires.reduction_outside within gap)).trans
          clean.1,
      (outside (Frame.latchBit capacity) (Wires.latch_outside within gap)).trans clean.2.1,
      lower⟩

end

end Readout

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Normal
