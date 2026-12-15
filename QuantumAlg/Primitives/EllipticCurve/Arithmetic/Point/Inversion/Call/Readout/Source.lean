/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Readout.Denominator
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Core

/-!
# Complete intrinsic source after the actual denominator and numerator setters

Updating the full physical Work2 changes the intrinsic input payload and
preserves all three separately placed tail systems. Every other source
field, pool position, numerator and control remains original. The complete
source equality therefore applies beside the original arbitrary complement.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Call

noncomputable section

open EncodedBit EncodedBit.WindowLookup
open MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned
open ControlledResidentWidthPlacement

private def withoutWork2 {capacity : Nat} (state : Frame.Raw capacity) : Frame.Raw capacity :=
  ((({ state.1.1.1 with secondWord := 0 }, state.1.1.2), state.1.2), state.2)

private lemma work2_set_retained {capacity : Nat} (value : Fin (2 ^ capacity))
    (state : Frame.Raw capacity) :
    withoutWork2 (resultSetConstant
      (⟨WordPort.work2.bit capacity⟩ : Word (Frame.encoding capacity) capacity) value state) =
      withoutWork2 state := by
  unfold resultSetConstant Word.xorConstantStep
  apply GateSpec.stepList_preserves_of_targetFlipPreserves
  intro gate member
  rw [Word.xorConstantGates] at member
  obtain ⟨index, _, rfl⟩ := List.mem_map.mp member
  intro original
  rfl

private lemma initial_secondWord_bit (modulus : Nat)
    (input numerator : Fin (2 ^ modulus.size)) (pool : Pool modulus.size)
    (flags : Frame.Controls) (index : Fin (modulus.size + 3)) :
    (ControlledResident.initial modulus input numerator pool flags).1.1.1.secondWord.getMsbD
      index.val = input.val.testBit index.val := by
  change ((InitialPortProgram.inputFrame modulus input).secondWord.reverse).getMsbD
    index.val = _
  rw [BitVec.getMsbD_reverse]
  rfl

private lemma source_work2_set_fields {small capacity : Nat} (within : small ≤ capacity)
    (value : Fin (2 ^ capacity)) (state : Frame.Raw capacity) :
    let original := Readout.source within state
    let after := Readout.source within (resultSetConstant
      (⟨WordPort.work2.bit capacity⟩ : Word (Frame.encoding capacity) capacity) value state)
    after = ((({ original.1.1.1 with secondWord := after.1.1.1.secondWord }, original.1.1.2),
      original.1.2), original.2) := by
  intro before after
  have original := actual_source_reads within state
  have retained := work2_set_retained value state
  apply source_eq_of_actual_fields
  constructor
  · intro index
    exact (congrArg (fun item : Frame.Raw capacity =>
      (Frame.work1ExtendedBit capacity (extendedWord within index)).get item) retained).trans
        (original.firstWord index)
  · intro index
    exact (Readout.secondWord_source_get within index _).symm
  · intro index
    exact (congrArg (fun item : Frame.Raw capacity =>
      item.1.1.1.coefficientLength.getMsbD
        (capacity.size - small.size + index.val)) retained).trans
        (original.coefficientLength index)
  · intro index
    exact (congrArg (fun item : Frame.Raw capacity =>
      item.1.1.1.quotientLength.getMsbD
        (capacity.size - small.size + index.val)) retained).trans
        (original.quotientLength index)
  · intro index
    exact (congrArg (fun item : Frame.Raw capacity =>
      item.1.1.1.divisorLength.getMsbD
        (capacity.size - small.size + index.val)) retained).trans
        (original.divisorLength index)
  · intro index
    exact (congrArg (fun item : Frame.Raw capacity =>
      item.1.1.1.shift.getMsbD
        (capacity.size - small.size + index.val)) retained).trans
        (original.shift index)
  · exact (congrArg (fun item : Frame.Raw capacity =>
      item.1.1.1.flags.first) retained).trans
        (original.phase1)
  · exact (congrArg (fun item : Frame.Raw capacity =>
      item.1.1.1.flags.second) retained).trans
        (original.phase2)
  · exact (congrArg (fun item : Frame.Raw capacity =>
      item.1.1.1.flags.sign) retained).trans
        (original.sign)
  · exact (congrArg (fun item : Frame.Raw capacity =>
      item.1.1.1.flags.iteration) retained).trans
        (original.iteration)
  · exact (congrArg (fun item : Frame.Raw capacity =>
      item.1.1.1.control) retained).trans
        (original.control)
  · intro index
    exact (congrArg (fun item : Frame.Raw capacity =>
      item.1.1.2.1.getMsbD
        (capacity.size + 1 - (small.size + 1) + index.val)) retained).trans
        (original.address index)
  · intro index
    exact (congrArg (fun item : Frame.Raw capacity =>
      item.1.1.2.2.1.getMsbD
        (capacity.size + 1 - (small.size + 1) + index.val)) retained).trans
        (original.prefixWord index)
  · exact (congrArg (fun item : Frame.Raw capacity =>
      item.1.1.2.2.2) retained).trans
        (original.conjunction)
  · intro index
    exact (congrArg (fun item : Frame.Raw capacity =>
      (Frame.numeratorBit capacity
        ⟨index.val, by have bound := index.isLt; omega⟩).get item) retained).trans
        (original.numerator index)
  · exact (congrArg (fun item : Frame.Raw capacity =>
      item.2) retained).trans
        (original.flags)


/-- The complete initial EEA source survives a full physical denominator replacement.
No condition is imposed on unused high payload systems or on the retained pool. -/
lemma source_work2_set_initial {capacity : Nat} (modulus : Nat)
    (within : modulus.size ≤ capacity) (state : Frame.Raw capacity)
    (input numerator : Fin (2 ^ modulus.size)) (pool : Pool modulus.size)
    (flags : Frame.Controls)
    (source : Readout.source within state =
      ControlledResident.initial modulus input numerator pool flags)
    (value : Fin (2 ^ capacity)) :
    Readout.source within (resultSetConstant
      (⟨WordPort.work2.bit capacity⟩ : Word (Frame.encoding capacity) capacity) value state) =
      ControlledResident.initial modulus (Frame.Field.lowWord modulus.size value)
        numerator pool flags := by
  have secondWord :
      (Readout.source within (resultSetConstant
        (⟨WordPort.work2.bit capacity⟩ : Word (Frame.encoding capacity) capacity)
        value state)).1.1.1.secondWord =
      (ControlledResident.initial modulus (Frame.Field.lowWord modulus.size value)
        numerator pool flags).1.1.1.secondWord := by
    apply BitVec.eq_of_getMsbD_eq
    intro position bounded
    let index : Fin (modulus.size + 3) := ⟨position, bounded⟩
    change _ = (ControlledResident.initial modulus (Frame.Field.lowWord modulus.size value)
      numerator pool flags).1.1.1.secondWord.getMsbD index.val
    by_cases payload : index.val < modulus.size
    · exact (source_work2_set_payload within value state ⟨index.val, payload⟩).trans
        ((Frame.Field.lowWord_testBit modulus.size value ⟨index.val, payload⟩).symm.trans
          (initial_secondWord_bit modulus _ numerator pool flags index).symm)
    · have position : index.val = modulus.size + (index.val - modulus.size) := by omega
      have tail : index.val - modulus.size < 3 := by have bound := index.isLt; omega
      have unchanged := source_work2_set_padding within value state
        ⟨index.val - modulus.size, tail⟩
      simp only [← position] at unchanged
      rw [unchanged, source, initial_secondWord_bit, initial_secondWord_bit]
      have oldZero := Nat.testBit_eq_false_of_lt
        (input.isLt.trans_le
          (Nat.pow_le_pow_right (by decide) (by omega : modulus.size ≤ index.val)))
      have newZero := Nat.testBit_eq_false_of_lt
        ((Frame.Field.lowWord modulus.size value).isLt.trans_le
          (Nat.pow_le_pow_right (by decide) (by omega : modulus.size ≤ index.val)))
      exact oldZero.trans newZero.symm
  have fields := source_work2_set_fields within value state
  dsimp only at fields
  rw [source, secondWord] at fields
  exact fields

/-- The actual seed supplies the full source before either query overwrites its operand. -/
lemma seeded_work2_set_source (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (input numerator value : Fin (2 ^ capacity)) (flags : Frame.Controls) :
    Readout.source within (resultSetConstant
      (⟨WordPort.work2.bit capacity⟩ : Word (Frame.encoding capacity) capacity) value
      (Normal.Readout.seeded modulus capacity within input numerator flags)) =
      ControlledResident.initial modulus (Frame.Field.lowWord modulus.size value)
        (Frame.Field.lowWord modulus.size numerator) (0, (0, false)) flags :=
  source_work2_set_initial modulus within _ _ _ _ flags
    (Normal.Readout.seeded_source modulus capacity within input numerator flags) value

private lemma xorNumerator_retained {capacity : Nat} (constant : Fin (2 ^ capacity))
    (state : Frame.Raw capacity) :
    ((Word.xorConstantStep
        (⟨Frame.numeratorBit capacity⟩ : Word (Frame.encoding capacity) capacity)
        constant state).1.1,
      (Word.xorConstantStep
        (⟨Frame.numeratorBit capacity⟩ : Word (Frame.encoding capacity) capacity)
        constant state).2) =
        (state.1.1, state.2) := by
  unfold Word.xorConstantStep
  apply GateSpec.stepList_preserves_of_targetFlipPreserves
    (project := fun value : Frame.Raw capacity => (value.1.1, value.2))
  intro gate present
  rw [Word.xorConstantGates] at present
  obtain ⟨index, _member, rfl⟩ := List.mem_map.mp present
  intro value
  rfl

/-- The actual complete physical outcome changes Y alone, in its full original capacity. -/
lemma numeratorOutcome_eq {capacity : Nat} (value : Fin (2 ^ capacity))
    (state : Frame.Raw capacity) :
    resultSetConstant
      (⟨Frame.numeratorBit capacity⟩ : Word (Frame.encoding capacity) capacity) value state =
        withNumerator state value := by
  have retained := xorNumerator_retained
    (⟨Nat.ofBits (fun index => (Frame.numeratorBit capacity index).get state ^^
      value.val.testBit index.val), Nat.ofBits_lt_two_pow _⟩ : Fin (2 ^ capacity)) state
  have numerator : Frame.numerator
      (resultSetConstant
        (⟨Frame.numeratorBit capacity⟩ : Word (Frame.encoding capacity) capacity)
        value state) = value := by
    apply Nat.FixedWidth.word_eq_of_testBit_eq
    intro index
    exact (Frame.numeratorBit_get capacity index _).symm.trans
      (resultSetConstant_get
        (⟨Frame.numeratorBit capacity⟩ : Word (Frame.encoding capacity) capacity)
        (WordPort.bit_index_injective capacity .numerator)
        value state index)
  change ((resultSetConstant
      (⟨Frame.numeratorBit capacity⟩ : Word (Frame.encoding capacity) capacity) value state).1.1,
    (resultSetConstant
      (⟨Frame.numeratorBit capacity⟩ : Word (Frame.encoding capacity) capacity)
      value state).2) = _ at retained
  apply Prod.ext
  · apply Prod.ext
    · exact congrArg
        (fun value : Scanned.Data capacity × ControlledResidentFrame.Flags => value.1) retained
    · exact numerator
  · exact congrArg
      (fun value : Scanned.Data capacity × ControlledResidentFrame.Flags => value.2) retained

/-- Replacing the complete numerator after Work2 gives the complete new intrinsic input. -/
lemma seeded_operands_source (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (input numerator denominator value : Fin (2 ^ capacity)) (flags : Frame.Controls) :
    Readout.source within (resultSetConstant
      (⟨WordPort.numerator.bit capacity⟩ : Word (Frame.encoding capacity) capacity) value
      (resultSetConstant
        (⟨WordPort.work2.bit capacity⟩ : Word (Frame.encoding capacity) capacity) denominator
        (Normal.Readout.seeded modulus capacity within input numerator flags))) =
      ControlledResident.initial modulus (Frame.Field.lowWord modulus.size denominator)
        (Frame.Field.lowWord modulus.size value) (0, (0, false)) flags := by
  rw [show resultSetConstant
      (⟨WordPort.numerator.bit capacity⟩ : Word (Frame.encoding capacity) capacity) value
      (resultSetConstant
        (⟨WordPort.work2.bit capacity⟩ : Word (Frame.encoding capacity) capacity) denominator
        (Normal.Readout.seeded modulus capacity within input numerator flags)) =
      withNumerator (resultSetConstant
        (⟨WordPort.work2.bit capacity⟩ : Word (Frame.encoding capacity) capacity) denominator
        (Normal.Readout.seeded modulus capacity within input numerator flags)) value from
    numeratorOutcome_eq value _]
  rw [source_withNumerator, seeded_work2_set_source]
  rfl

/-- Changing the physical control suffix changes only that same intrinsic suffix. -/
lemma source_withFlags {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity) (flags : Frame.Controls) :
    Readout.source within (state.1, flags) = ((Readout.source within state).1, flags) := by
  have original := actual_source_reads within state
  apply source_eq_of_actual_fields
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
    numerator := original.numerator
    flags := rfl }

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Call
