/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Coefficient
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Coefficient.Semantics

/-!
# Actual stored-modulus coefficient records

The curve-independent program copies the input modulus through a paid native
instruction. A mathematical modulus specification is used only to state the
value theorem when the original stored word represents that modulus. Complete
execution records preserve arbitrary Reference, Hidden state and History.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Field.Native.Shared

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular
open NumberTheory.XGCD NumberTheory.XGCD.Native
open NumberTheory.Checked.SignedReduction

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

/-- The input copy, raw engine and reducer share the actual chronological stores. -/
lemma coefficientBody_actualRecord (spec : ModulusSpec width)
    (denominator : CInputRef ctx (.unsignedWord width))
    (inputModulus : CInputRef ctx (.unsignedWord (width + 1)))
    (scratch : CoefficientScratch ctx width) (separate : scratch.Separation denominator)
    (output : CWriteRef ctx (.unsignedWord width)) :
    ∃ record : Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
        (coefficientBody (model := model) denominator inputModulus scratch output).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (coefficientBody (model := model) denominator inputModulus scratch output).execute
          environment Reference state = state.mapClassical (fun entry =>
            let result := record (entry.1, entry.2.1)
            (result.1.1, (result.1.2, (entry.2.2, result.2))))) ∧
      ∀ before : Store ctx × model.HiddenState,
        (∀ {shape : CShape} (other : CInputRef ctx shape),
          (∀ key ∈ scratch.keys, key ∉ other.storageKeys) →
          output.key ∉ other.storageKeys →
            (record before).1.1.read other = before.1.read other) ∧
        ((before.1.read inputModulus).toNat = spec.modulus →
          ((record before).1.1.read (coefficientRead output)).toNat =
            (coefficientResidue spec (before.1.read denominator)).val) := by
  obtain ⟨distinct, gcdModulus, leftModulus, rightModulus⟩ :=
    coefficient_scratch_separated denominator scratch separate
  let modulus := coefficientRead scratch.modulus
  let raw := coefficientRead scratch.outputs.rightCoefficient
  let xgcd := NumberTheory.Checked.Native.withWidenedXgcd denominator modulus scratch.outputs
  let reduction := Native.withSignedReduction raw modulus output
  obtain ⟨xgcdRecord, xgcdEquation, xgcdCorrect⟩ :=
    NumberTheory.Checked.Native.withWidenedXgcd_actualRecord
      (environment := environment) (model := model) denominator modulus scratch.outputs distinct
  obtain ⟨reductionRecord, reductionEquation, reductionCorrect⟩ :=
    Native.withSignedReduction_actualRecord (environment := environment) (model := model)
      raw modulus output spec
  let tailRecord := Circuit.sequenceRecord xgcd reduction xgcdRecord reductionRecord
  let copyOp := coefficientModulusCopy inputModulus scratch
  let loader := BitWord.instruction (execution := model) copyOp
  let loaderStep := BitWord.instructionStep (execution := model) copyOp
  let loaderRecord := fun before : Store ctx × model.HiddenState =>
    let result := loaderStep before.1
    ((result.1, before.2), result.2)
  let record := Circuit.sequenceRecord loader (.seq xgcd reduction) loaderRecord tailRecord
  have tailEquation := Circuit.execute_sequenceRecord (environment := environment)
    xgcd reduction xgcdRecord reductionRecord xgcdEquation reductionEquation
  refine ⟨record, Circuit.execute_sequenceRecord (environment := environment)
    loader (.seq xgcd reduction) loaderRecord tailRecord
      (by
        intro reference history historyFinite initial
        exact BitWord.bitWord_instruction_execute (execution := model) copyOp environment initial)
      tailEquation, ?_⟩
  intro before
  let loaded := (loaderRecord before).1.1
  let loadedHidden := (loaderRecord before).1.2
  let computed := (xgcdRecord (loaded, loadedHidden)).1.1
  let computedHidden := (xgcdRecord (loaded, loadedHidden)).1.2
  have loadedWord : loaded.read modulus = before.1.read inputModulus := by
    exact Store.read_applyOp_output before.1 copyOp
  have retainedDenominator : loaded.read denominator = before.1.read denominator :=
    Store.read_applyOp_of_not_mem_storageKeys before.1 copyOp denominator separate.modulusInput
  have retainedModulus : computed.read modulus = loaded.read modulus :=
    (xgcdCorrect (loaded, loadedHidden)).1 modulus
      (by simpa [modulus, coefficientRead, CInputRef.storageKeys] using gcdModulus)
      (by simpa [modulus, coefficientRead, CInputRef.storageKeys] using leftModulus)
      (by simpa [modulus, coefficientRead, CInputRef.storageKeys] using rightModulus)
  constructor
  · intro shape other scratchFree outputFree
    exact ((reductionCorrect (computed, computedHidden)).1 other outputFree).trans
      (((xgcdCorrect (loaded, loadedHidden)).1 other
        (scratchFree _ (by simp [CoefficientScratch.keys]))
        (scratchFree _ (by simp [CoefficientScratch.keys]))
        (scratchFree _ (by simp [CoefficientScratch.keys]))).trans
          (Store.read_applyOp_of_not_mem_storageKeys before.1 copyOp other
            (scratchFree scratch.modulus.key (by simp [CoefficientScratch.keys]))))
  · intro represents
    have loadedModulus : (loaded.read modulus).toNat = spec.modulus :=
      (congrArg CShape.Value.toNat loadedWord).trans represents
    have actual := (reductionCorrect (computed, computedHidden)).2
      ((congrArg CShape.Value.toNat retainedModulus).trans loadedModulus)
    have modulusWord : loaded.read modulus = CShape.wordOfNat (width + 1) spec.modulus := by
      apply coefficient_word_eq
      exact loadedModulus.trans
        (Nat.mod_eq_of_lt (modulusSpec_modulus_lt_extended spec)).symm
    have decoded : decodeRawSignedWord (computed.read raw) =
        (PureXGCD.finalState (NumberTheory.Checked.Native.widenedXgcdInput
          (loaded.read modulus) (loaded.read denominator))).secondRightCoefficient :=
      (xgcdCorrect (loaded, loadedHidden)).2.2.2
    have residueValue : reduceRawCoefficient spec (computed.read raw) =
        coefficientResidue spec (before.1.read denominator) := by
      unfold reduceRawCoefficient coefficientResidue
      change residueOfInt spec (decodeRawSignedWord (computed.read raw)) = _
      rw [decoded, modulusWord, retainedDenominator]
    exact actual.trans (congrArg Fin.val residueValue)

/-- Fresh lexical cells discharge all internal separation without restricting caller aliases. -/
lemma coefficientIntoWord_actualRecord (spec : ModulusSpec width)
    (denominator : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) :
    ∃ record : Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
        (coefficientIntoWord (model := model) denominator modulus output).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (coefficientIntoWord (model := model) denominator modulus output).execute environment
          Reference state = state.mapClassical (fun entry =>
            let result := record (entry.1, entry.2.1)
            (result.1.1, (result.1.2, (entry.2.2, result.2))))) ∧
      ∀ before : Store ctx × model.HiddenState,
        (∀ {shape : CShape} (other : CInputRef ctx shape), output.key ∉ other.storageKeys →
          (record before).1.1.read other = before.1.read other) ∧
        ((before.1.read modulus).toNat = spec.modulus →
          ((record before).1.1.read (coefficientRead output)).toNat =
            (coefficientResidue spec (before.1.read denominator)).val) := by
  let Post (before after : Store ctx) : Prop :=
    (∀ {shape : CShape} (other : CInputRef ctx shape), output.key ∉ other.storageKeys →
      after.read other = before.read other) ∧
    ((before.read modulus).toNat = spec.modulus →
      (after.read (coefficientRead output)).toNat =
        (coefficientResidue spec (before.read denominator)).val)
  refine withCells_actualRecord_initialized_restricted_post (environment := environment) ctx
    (coefficientShapes width)
    (fun cells _ transport _ => coefficientBody (model := model)
      (transport.liftInput denominator) (transport.liftInput modulus)
      (coefficientScratch cells) (transport.liftWrite output)) Post ?_
  intro inner cells distinct transport separated
  obtain ⟨record, equation, correct⟩ := coefficientBody_actualRecord
    (environment := environment) (model := model) spec
    (transport.liftInput denominator) (transport.liftInput modulus) (coefficientScratch cells)
    (coefficientScratch_separation denominator cells distinct transport separated)
    (transport.liftWrite output)
  refine ⟨record, equation, ?_⟩
  intro before _initialized
  have entered : transport.ReadsAs (transport.restrict before.1) before.1 :=
    transport.workspaceTransport_restrict_readsAs before.1
  have returned : transport.ReadsAs (transport.restrict (record before).1.1)
      (record before).1.1 :=
    transport.workspaceTransport_restrict_readsAs (record before).1.1
  constructor
  · intro shape other outputFree
    have bodyFrame := (correct before).1 (transport.liftInput other) (fun key member => ?_)
      (by simpa only [transport.liftWrite_key, transport.liftInput_storageKeys] using outputFree)
    · exact (returned other).symm.trans (bodyFrame.trans (entered other))
    · rw [coefficientScratch_keys] at member
      exact Cells.workspaceCells_transportSeparated_avoids_of_mem cells transport separated
        (List.mem_reverse.mp member) other
  · intro represents
    have actual := (correct before).2 ((congrArg CShape.Value.toNat (entered modulus)).trans
      represents)
    have outputRead : (record before).1.1.read
        (coefficientRead (transport.liftWrite output)) =
        (transport.restrict (record before).1.1).read (coefficientRead output) := by
      simpa only [coefficientRead, transport.liftWrite_input] using
        returned (coefficientRead output)
    change ((transport.restrict (record before).1.1).read (coefficientRead output)).toNat = _
    refine (congrArg CShape.Value.toNat outputRead.symm).trans (actual.trans ?_)
    rw [entered denominator]

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Field.Native.Shared
