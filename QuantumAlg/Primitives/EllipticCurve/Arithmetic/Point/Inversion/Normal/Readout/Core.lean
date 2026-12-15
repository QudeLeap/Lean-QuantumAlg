/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports.Field
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.Seed
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.Ports
import all QuantumAlg.Util.NumberTheory.SharedEEA.InverseOutput.Canonical

/-!
# Actual normal-forward producer readouts on the original capacity frame

The same original small-seed program supplies all named intrinsic fields.
Complete input Work2 and Y are arbitrary at this preparation boundary. Only
the later canonical-output corollary uses the genuine full field input bound;
it does not impose a global high-zero condition on the native primitive.
Bank zero preparation and incoming field writes remain actual outer programs.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Normal

namespace Readout

noncomputable section

open EncodedBit
open MAU.Inversion MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned
open ControlledResidentWidthPlacement

/-- Zero original auxiliary work beside the complete supplied quantum X/Y and C/N/W. -/
def blank (capacity : Nat) (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) :
    Frame.Raw capacity :=
  ControlledResidentSeed.blank capacity ((BitVec.ofFin input).setWidth (capacity + 3))
    (0, (0, false)) flags numerator

/-- Exactly the selected original blank source with the same low input and numerator words. -/
def intrinsicBlank (modulus : Nat) {capacity : Nat}
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) :
    ControlledResidentFrame.Data modulus.size :=
  ControlledResidentSeed.blank modulus.size
    (InitialPortProgram.inputFrame modulus (Frame.Field.lowWord modulus.size input)).secondWord
    (0, (0, false)) flags (Frame.Field.lowWord modulus.size numerator)

private lemma blank_input_bits {modulus capacity : Nat} (within : modulus.size ≤ capacity)
    (input : Fin (2 ^ capacity)) (index : Fin (modulus.size + 3)) :
    (((BitVec.ofFin input).setWidth (capacity + 3)).reverse).getMsbD
        (extendedWord within index).val =
      ((InitialPortProgram.inputFrame modulus
        (Frame.Field.lowWord modulus.size input)).secondWord.reverse).getMsbD index.val := by
  rw [BitVec.getMsbD_reverse, BitVec.getMsbD_reverse, BitVec.getLsbD_setWidth]
  simp only [(extendedWord within index).isLt, decide_true, Bool.true_and]
  change input.val.testBit (extendedWord within index).val =
    (Frame.Field.lowWord modulus.size input).val.testBit index.val
  by_cases payload : index.val < modulus.size
  · have position : (extendedWord within index).val = index.val :=
      extendedWord_payload within ⟨index.val, payload⟩
    rw [position]
    exact (Frame.Field.lowWord_testBit modulus.size input ⟨index.val, payload⟩).symm
  · have above : capacity ≤ (extendedWord within index).val := by
      change capacity ≤ ((extendedWord within).toFun index).val
      simp only [extendedWord, dite_eq_right payload]
      omega
    have first := Nat.testBit_eq_false_of_lt
      (input.isLt.trans_le (Nat.pow_le_pow_right (by decide) above))
    have second := Nat.testBit_eq_false_of_lt
      ((Frame.Field.lowWord modulus.size input).isLt.trans_le
        (Nat.pow_le_pow_right (by decide) (by omega : modulus.size ≤ index.val)))
    exact first.trans second.symm

private lemma work1_extended_get (capacity : Nat) (index : Fin (capacity + 3))
    (state : Frame.Raw capacity) :
    (Frame.work1ExtendedBit capacity index).get state =
      state.1.1.1.firstWord.getMsbD index.val :=
  (Frame.scanBit_get capacity
    (Scanned.sourceBit capacity (SharedEEA.firstWordBit capacity index)) state).trans
      ((Scanned.sourceBit_get capacity (SharedEEA.firstWordBit capacity index) state.1.1).trans
        (SharedEEA.firstWordBit_get capacity index state.1.1.1))

private lemma work2_extended_get (capacity : Nat) (index : Fin (capacity + 3))
    (state : Frame.Raw capacity) :
    (Frame.work2ExtendedBit capacity index).get state =
      state.1.1.1.secondWord.getMsbD index.val :=
  (Frame.scanBit_get capacity
    (Scanned.sourceBit capacity (SharedEEA.secondWordBit capacity index)) state).trans
      ((Scanned.sourceBit_get capacity (SharedEEA.secondWordBit capacity index) state.1.1).trans
        (SharedEEA.secondWordBit_get capacity index state.1.1.1))

private lemma zero_word_bits (left right first second : Nat) :
    (0#left).getMsbD first = (0#right).getMsbD second := by
  have initial : (0#left).getMsbD first = false := BitVec.getMsbD_zero
  have final : (0#right).getMsbD second = false := BitVec.getMsbD_zero
  exact initial.trans final.symm

private lemma blank_reads_firstWord (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (index : Fin (modulus.size + 3)) :
    (Frame.work1ExtendedBit capacity (extendedWord within index)).get
        (blank capacity input numerator flags) =
      (intrinsicBlank modulus input numerator flags).1.1.1.firstWord.getMsbD index.val := by
  exact (work1_extended_get capacity (extendedWord within index)
    (blank capacity input numerator flags)).trans
      (zero_word_bits (capacity + 3) (modulus.size + 3)
        (extendedWord within index).val index.val)

private lemma blank_reads_secondWord (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (index : Fin (modulus.size + 3)) :
    (Frame.work2ExtendedBit capacity (extendedWord within index)).get
        (blank capacity input numerator flags) =
      (intrinsicBlank modulus input numerator flags).1.1.1.secondWord.getMsbD index.val := by
  exact (work2_extended_get capacity (extendedWord within index)
    (blank capacity input numerator flags)).trans (blank_input_bits within input index)

/-- The same zero-extension rule serves all four counters and both address registers. -/
private lemma blank_field_bits (large small : Nat) (index : Fin small) :
    (0#large).getMsbD (large - small + index.val) = (0#small).getMsbD index.val :=
  zero_word_bits large small (large - small + index.val) index.val

private lemma blank_reads_numerator (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (index : Fin modulus.size) :
    (Frame.numeratorBit capacity
        ⟨index.val, by have bound := index.isLt; omega⟩).get
        (blank capacity input numerator flags) =
      (intrinsicBlank modulus input numerator flags).1.2.val.testBit index.val := by
  let physical : Fin capacity := ⟨index.val, by have bound := index.isLt; omega⟩
  change numerator.val.testBit
    (WireAddress.bitIndex (WireAddress.littleEndianWire physical)).val =
      (Frame.Field.lowWord modulus.size numerator).val.testBit index.val
  rw [WireAddress.bitIndex_littleEndianWire]
  exact (Frame.Field.lowWord_testBit modulus.size numerator index).symm

/-- Every selected word, length, flag, pool coordinate and complete selected Y is the real blank. -/
lemma blank_source_reads (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) :
    SourceReads within (blank capacity input numerator flags)
      (intrinsicBlank modulus input numerator flags) where
  firstWord := blank_reads_firstWord modulus capacity within input numerator flags
  secondWord := blank_reads_secondWord modulus capacity within input numerator flags
  coefficientLength := blank_field_bits capacity.size modulus.size.size
  quotientLength := blank_field_bits capacity.size modulus.size.size
  divisorLength := blank_field_bits capacity.size modulus.size.size
  shift := blank_field_bits capacity.size modulus.size.size
  phase1 := rfl
  phase2 := rfl
  sign := rfl
  iteration := rfl
  control := rfl
  address := blank_field_bits (capacity.size + 1) (modulus.size.size + 1)
  prefixWord := blank_field_bits (capacity.size + 1) (modulus.size.size + 1)
  conjunction := rfl
  numerator := blank_reads_numerator modulus capacity within input numerator flags
  flags := rfl

/-- This equality follows from actual named fields, without guessing a complement label. -/
lemma blank_source (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) :
    Point.Inversion.Readout.source within (blank capacity input numerator flags) =
      intrinsicBlank modulus input numerator flags :=
  source_eq_of_actual_fields within _ _
    (blank_source_reads modulus capacity within input numerator flags)

/-- Any actual outside wire survives reassembly with this same original complement. -/
lemma outside_assemble {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity) (value : ControlledResidentFrame.Data small)
    (observed : EncodedBit (Frame.encoding capacity))
    (outside : observed.wire ∉ Set.range (subsystem within).wires) :
    observed.get (assemble within value (complement within state)) = observed.get state := by
  change observed.get ((full within).step (fun pair => (value, pair.2)) state) = _
  exact (subsystem within).full_step_other_read (encoding_total small)
    (encoding_total capacity) observed outside (fun _ => value) state

private lemma length_positive (modulus : Nat) (nontrivial : 1 < modulus) :
    0 < modulus.size.size :=
  Nat.size_pos.mpr (Nat.size_pos.mpr (by omega))

/-- The original four-position native X initializer, on its actual selected physical wires. -/
def seedProgram (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (nontrivial : 1 < modulus) :
    UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (Frame.encoding capacity).width).toQuantum :=
  place within (ControlledResidentSeed.program modulus.size (length_positive modulus nontrivial)
    (ControlledResidentSeed.tail modulus))

/-- Full actual output of that seed initializer, retaining the complete original complement. -/
def seeded (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) : Frame.Raw capacity :=
  assemble within (ControlledResident.initial modulus (Frame.Field.lowWord modulus.size input)
    (Frame.Field.lowWord modulus.size numerator) (0, (0, false)) flags)
      (complement within (blank capacity input numerator flags))

/-- Native preparation, rather than a numerical postulate, supplies the exact complete source. -/
lemma seedProgram_blank (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (nontrivial : 1 < modulus) (environment : OracleModel.empty.Interpretation)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) :
    (seedProgram modulus capacity within nontrivial).applyNormalized environment
        (ket capacity (blank capacity input numerator flags)) =
      ket capacity (seeded modulus capacity within input numerator flags) := by
  unfold seedProgram seeded
  apply apply_at_source within
  have same : source within (blank capacity input numerator flags) =
      intrinsicBlank modulus input numerator flags :=
    blank_source modulus capacity within input numerator flags
  rw [same]
  have actual := ControlledResidentSeed.program_blank modulus.size
    (length_positive modulus nontrivial) (ControlledResidentSeed.tail modulus) environment
    (InitialPortProgram.inputFrame modulus (Frame.Field.lowWord modulus.size input)).secondWord
    (0, (0, false)) flags (Frame.Field.lowWord modulus.size numerator)
  rw [ControlledResidentSeed.seeded_initial] at actual
  exact actual

/-- Every selected physical field of the actual seed output is the original normal input. -/
lemma seeded_source (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) :
    source within (seeded modulus capacity within input numerator flags) =
      ControlledResident.initial modulus (Frame.Field.lowWord modulus.size input)
        (Frame.Field.lowWord modulus.size numerator) (0, (0, false)) flags :=
  Point.Inversion.Call.source_assemble within _ _

/-- The actual seed initialization changes none of the unused capacity systems. -/
lemma seeded_complement (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) :
    complement within (seeded modulus capacity within input numerator flags) =
      complement within (blank capacity input numerator flags) := by
  have grouped := (full within).grouping.apply_symm_apply
    (ControlledResident.initial modulus (Frame.Field.lowWord modulus.size input)
      (Frame.Field.lowWord modulus.size numerator) (0, (0, false)) flags,
        complement within (blank capacity input numerator flags))
  have projected := congrArg
    (fun pair : ControlledResidentFrame.Data modulus.size × Complement within => pair.2) grouped
  exact projected

/-- Complete output label forced by the real normal-forward law on this actual seed output. -/
def output (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (positive : 0 < (Frame.Field.lowWord modulus.size input).val)
    (bounded : (Frame.Field.lowWord modulus.size input).val < modulus) : Frame.Raw capacity :=
  assemble within (ControlledResident.result modulus (Frame.Field.lowWord modulus.size input)
    positive bounded (Frame.Field.lowWord modulus.size numerator) (0, (0, false)) flags)
      (complement within (blank capacity input numerator flags))

/-- The actual original normal program consumes every real field supplied by its native seed. -/
lemma program_seeded_active (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (nontrivial : 1 < modulus) (environment : OracleModel.empty.Interpretation)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (coprime : Nat.Coprime (Frame.Field.lowWord modulus.size input).val modulus)
    (positive : 0 < (Frame.Field.lowWord modulus.size input).val)
    (bounded : (Frame.Field.lowWord modulus.size input).val < modulus)
    (selected : flags.2.1 = true) :
    (Normal.program modulus capacity within nontrivial).applyNormalized environment
        (ket capacity (seeded modulus capacity within input numerator flags)) =
      ket capacity (output modulus capacity within input numerator flags positive bounded) := by
  have reads := Point.Inversion.Call.actual_source_reads within
    (seeded modulus capacity within input numerator flags)
  change SourceReads within (seeded modulus capacity within input numerator flags)
    (source within (seeded modulus capacity within input numerator flags)) at reads
  rw [seeded_source] at reads
  have actual := Normal.program_initial_active modulus capacity within nontrivial environment
    (Frame.Field.lowWord modulus.size input) (Frame.Field.lowWord modulus.size numerator)
    coprime positive bounded (0, (0, false)) rfl rfl rfl flags selected
    (seeded modulus capacity within input numerator flags) reads
  simpa only [output, seeded_complement] using actual

/-- Selected result fields come from the actual original EEA result, not an unrelated word. -/
lemma output_source (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (positive : 0 < (Frame.Field.lowWord modulus.size input).val)
    (bounded : (Frame.Field.lowWord modulus.size input).val < modulus) :
    source within (output modulus capacity within input numerator flags positive bounded) =
      ControlledResident.result modulus (Frame.Field.lowWord modulus.size input)
        positive bounded (Frame.Field.lowWord modulus.size numerator) (0, (0, false)) flags :=
  Point.Inversion.Call.source_assemble within _ _

/-- All outside physical observations retain their true original value through seed and forward. -/
lemma output_outside (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (positive : 0 < (Frame.Field.lowWord modulus.size input).val)
    (bounded : (Frame.Field.lowWord modulus.size input).val < modulus)
    (observed : EncodedBit (Frame.encoding capacity))
    (outside : observed.wire ∉ Set.range (subsystem within).wires) :
    observed.get (output modulus capacity within input numerator flags positive bounded) =
      observed.get (blank capacity input numerator flags) :=
  outside_assemble within _ _ observed outside

/-- Width placement retains every literal seed X event. The normal main load stays in Normal. -/
lemma seedProgram_eventTrace (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (nontrivial : 1 < modulus) :
    (seedProgram modulus capacity within nontrivial).eventTrace =
      (ControlledResidentSeed.program modulus.size (length_positive modulus nontrivial)
        (ControlledResidentSeed.tail modulus)).eventTrace :=
  place_eventTrace within _

/-- The actual original parallel seed layer retains its proved one-step upper bound. -/
lemma seedProgram_quantumTime_le (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (nontrivial : 1 < modulus) :
    (seedProgram modulus capacity within nontrivial).evaluatedEventDepth
        Resource.Event.quantumDuration ≤ 1 :=
  (place_quantumTime within _ Resource.Event.quantumDuration).trans_le
    (ControlledResidentSeed.program_quantumTime_le _ _ _)

/-- Full-capacity specialization retains every original seed token and ordered physical address. -/
lemma seedProgram_nativeWord_full (modulus : Nat) (nontrivial : 1 < modulus) :
    (seedProgram modulus modulus.size le_rfl nontrivial).nativeWord =
      (ControlledResidentSeed.program modulus.size (length_positive modulus nontrivial)
        (ControlledResidentSeed.tail modulus)).nativeWord :=
  place_nativeWord_refl _ _

end

end Readout

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Normal
