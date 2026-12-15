/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Shared.Program

/-!
# Complete records of the copy-loaded checked-inverse body

The actual source copy feeds the existing raw engine and stored-gcd branch.
The execution equation holds on arbitrary states. A mathematical modulus
specification interprets the result only when the original source word
represents it; both checked outcomes retain their original meaning.
-/

namespace QuantumAlg.ClassicalRoutines.NumberTheory.Checked.Native.Shared

open Execution ClassicalAlgorithms.Modular SignedReduction XGCD.Native

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width : Nat}

/-- Full execution, read preservation and both checked outcomes use the same actual record. -/
lemma checkedInverseBody_actualRecord (spec : ModulusSpec width)
    (denominator : CInputRef ctx (.unsignedWord width))
    (source : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (outputs : RawOutputs ctx (width + 1))
    (success : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (distinct : outputs.Distinct) (denominatorFree : modulus.key ∉ denominator.storageKeys)
    (gcdModulus : outputs.gcd.key ≠ modulus.key)
    (leftModulus : outputs.leftCoefficient.key ≠ modulus.key)
    (rightModulus : outputs.rightCoefficient.key ≠ modulus.key)
    (successRaw : success.key ≠ outputs.rightCoefficient.key)
    (successModulus : success.key ≠ modulus.key)
    (modulusInverse : modulus.key ≠ inverse.key)
    (gcdInverse : outputs.gcd.key ≠ inverse.key)
    (leftInverse : outputs.leftCoefficient.key ≠ inverse.key)
    (rightInverse : outputs.rightCoefficient.key ≠ inverse.key) :
    ∃ record : Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
        (checkedInverseBody (model := model) denominator source modulus outputs
          success inverse).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (checkedInverseBody (model := model) denominator source modulus outputs
          success inverse).execute
          environment Reference state = state.mapClassical (fun entry =>
            let result := record (entry.1, entry.2.1)
            (result.1.1, (result.1.2, (entry.2.2, result.2))))) ∧
      ∀ before : Store ctx × model.HiddenState,
        (∀ {shape : CShape} (other : CInputRef ctx shape),
          modulus.key ∉ other.storageKeys → outputs.gcd.key ∉ other.storageKeys →
          outputs.leftCoefficient.key ∉ other.storageKeys →
          outputs.rightCoefficient.key ∉ other.storageKeys →
          success.key ∉ other.storageKeys → inverse.key ∉ other.storageKeys →
            (record before).1.1.read other = before.1.read other) ∧
        ∀ semantic : Residue spec, (before.1.read source).toNat = spec.modulus →
          (before.1.read denominator).toNat = semantic.val →
          (record before).1.1.read (decisionRead success) =
            .bit (Engine.unitDecision spec semantic) ∧
          (Engine.unitDecision spec semantic = true →
            ((record before).1.1.read (decisionRead inverse)).toNat =
              (Engine.inverseCoefficient spec semantic).val) ∧
          (Engine.unitDecision spec semantic = false →
            (record before).1.1.read (decisionRead inverse) =
              before.1.read (decisionRead inverse)) := by
  obtain ⟨rawRecord, rawEquation, rawCorrect⟩ :=
    withWidenedXgcd_actualRecord (model := model) denominator
    (decisionRead modulus) outputs distinct
  obtain ⟨selectedRecord, selectedEquation, selectedCorrect⟩ :=
    checkedCoefficientSelection_actualRecord (model := model) (decisionRead outputs.gcd)
      (decisionRead outputs.rightCoefficient) (decisionRead modulus) success inverse spec
      (by simpa only [decisionRead, CInputRef.storageKeys, List.mem_singleton] using successRaw)
      (by simpa only [decisionRead, CInputRef.storageKeys, List.mem_singleton] using successModulus)
  let copyOp := modulusCopy source modulus
  let loader := BitWord.instruction (execution := model) copyOp
  let raw := withWidenedXgcd (model := model) denominator (decisionRead modulus) outputs
  let selected := checkedCoefficientSelection (model := model) (decisionRead outputs.gcd)
    (decisionRead outputs.rightCoefficient) (decisionRead modulus) success inverse
  let loadStep := BitWord.instructionStep (execution := model) copyOp
  let loadRecord := fun before : Store ctx × model.HiddenState =>
    let result := loadStep before.1
    ((result.1, before.2), result.2)
  let suffixRecord := Circuit.sequenceRecord raw selected rawRecord selectedRecord
  refine ⟨Circuit.sequenceRecord loader (Circuit.seq raw selected) loadRecord suffixRecord, ?_, ?_⟩
  · intro reference history historyFinite state
    exact Circuit.execute_sequenceRecord
      (environment := environment) loader (Circuit.seq raw selected) loadRecord suffixRecord
      (by
        intro reference history historyFinite initial
        exact BitWord.bitWord_instruction_execute (execution := model) copyOp
          environment initial) (by
        intro reference history historyFinite state
        exact Circuit.execute_sequenceRecord
          (environment := environment) raw selected rawRecord selectedRecord
          rawEquation selectedEquation reference state) reference state
  · intro before
    let loaded := (loadRecord before).1.1
    let produced := (rawRecord (loaded, before.2)).1.1
    let producedHidden := (rawRecord (loaded, before.2)).1.2
    let final := (selectedRecord (produced, producedHidden)).1.1
    have loadedWord : loaded.read (decisionRead modulus) = before.1.read source :=
      Store.read_applyOp_output before.1 copyOp
    have loadedDenominator : loaded.read denominator = before.1.read denominator :=
      Store.read_applyOp_of_not_mem_storageKeys before.1 copyOp denominator denominatorFree
    have producedModulus : produced.read (decisionRead modulus) =
        loaded.read (decisionRead modulus) :=
      (rawCorrect (loaded, before.2)).1 (decisionRead modulus)
        (by simpa only [decisionRead, CInputRef.storageKeys, List.mem_singleton] using gcdModulus)
        (by simpa only [decisionRead, CInputRef.storageKeys, List.mem_singleton] using leftModulus)
        (by simpa only [decisionRead, CInputRef.storageKeys, List.mem_singleton] using rightModulus)
    change (∀ {shape : CShape} (other : CInputRef ctx shape), _ → _ → _ → _ → _ → _ →
      final.read other = before.1.read other) ∧ _
    constructor
    · intro shape other modulusFree gcdFree leftFree rightFree successFree inverseFree
      exact ((selectedCorrect (produced, producedHidden)).1 other successFree inverseFree).trans
        (((rawCorrect (loaded, before.2)).1 other gcdFree leftFree rightFree).trans
          (Store.read_applyOp_of_not_mem_storageKeys before.1 copyOp other modulusFree))
    · intro semantic represents represented
      have loadedModulus : (loaded.read (decisionRead modulus)).toNat = spec.modulus :=
        (congrArg CShape.Value.toNat loadedWord).trans represents
      have inputEq := widenedXgcdInput_eq_xgcdInput spec
        (loaded.read (decisionRead modulus)) (loaded.read denominator) semantic loadedModulus
        ((congrArg CShape.Value.toNat loadedDenominator).trans represented)
      have actual := (rawCorrect (loaded, before.2)).2
      rw [inputEq] at actual
      have values := xgcdNativeRawOutputs_finalState_values outputs produced
        (Engine.xgcdInput spec semantic) actual.1 actual.2.1 actual.2.2
      have oneIff := Engine.checkedEngine_rawGcdOne_iff_unitDecision spec semantic
        (produced.read (decisionRead outputs.gcd)) values.1
      have decisionEq : decide ((produced.read (decisionRead outputs.gcd)).toNat = 1) =
          Engine.unitDecision spec semantic := by
        apply Bool.eq_iff_iff.mpr
        simpa only [decide_eq_true_eq] using oneIff
      refine ⟨((selectedCorrect (produced, producedHidden)).2.1).trans
        (congrArg CShape.Value.bit decisionEq), ?_, ?_⟩
      · intro successValue
        have coefficientEq := Engine.reduceRawCoefficient_eq_inverseCoefficient spec semantic
          (produced.read (decisionRead outputs.rightCoefficient)) values.2.2
        exact ((selectedCorrect (produced, producedHidden)).2.2.1 (oneIff.mpr successValue)
          ((congrArg CShape.Value.toNat producedModulus).trans loadedModulus)).trans
            (congrArg Fin.val coefficientEq)
      · intro failureValue
        have notOne : (produced.read (decisionRead outputs.gcd)).toNat ≠ 1 := by
          intro one
          have trueValue := oneIff.mp one
          rw [failureValue] at trueValue
          contradiction
        have producedInverse : produced.read (decisionRead inverse) =
            loaded.read (decisionRead inverse) :=
          (rawCorrect (loaded, before.2)).1 (decisionRead inverse)
            (by simpa only [decisionRead, CInputRef.storageKeys, List.mem_singleton]
              using gcdInverse)
            (by simpa only [decisionRead, CInputRef.storageKeys, List.mem_singleton]
              using leftInverse)
            (by simpa only [decisionRead, CInputRef.storageKeys, List.mem_singleton]
              using rightInverse)
        exact ((selectedCorrect (produced, producedHidden)).2.2.2 notOne).trans
          (producedInverse.trans
            (Store.read_applyOp_of_not_mem_storageKeys before.1 copyOp (decisionRead inverse)
              (by
                change modulus.key ∉ (decisionRead inverse).storageKeys
                simpa only [decisionRead, CInputRef.storageKeys, List.mem_singleton]
                  using modulusInverse)))

end

end QuantumAlg.ClassicalRoutines.NumberTheory.Checked.Native.Shared
