/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Shared.Semantics

/-!
# Actual stored-modulus inverse records including modulus one

The unchanged paid modulus copy, widened XGCD, gcd decision and signed reduction
execute on the same complete Store, hidden state, history and reference blocks.
The additive arithmetic bridge uses the real remainder modulo one. No public
modulus specification or existing producer code is weakened or replaced.
-/

namespace QuantumAlg.ClassicalRoutines.NumberTheory.Checked.SignedReduction.Native
open Execution ClassicalWorkspace Modular.Reduce.Native ClassicalAlgorithms.Modular
noncomputable section
attribute [local instance] Classical.decEq
variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width : Nat}

/-- The original four-phase signed body returns zero at actual modulus one. -/
lemma signedReductionBody_one_value {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind}
    (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (work : CWriteRef ctx (.unsignedWord (signedWidth width))) (negative : CWriteRef ctx .bit)
    (remainder output : CWriteRef ctx (.unsignedWord width)) (store : Store ctx)
    (initialZero : (store.read (signedRead work)).toNat = 0)
    (rawWork : work.key ∉ raw.storageKeys) (rawNegative : negative.key ∉ raw.storageKeys)
    (modulusWork : work.key ∉ modulus.storageKeys)
    (modulusNegative : negative.key ∉ modulus.storageKeys)
    (modulusRemainder : remainder.key ∉ modulus.storageKeys)
    (workNegative : work.key ≠ negative.key) (remainderNegative : remainder.key ≠ negative.key)
    (modulusValue : (store.read modulus).toNat = 1) :
    ((signedReductionBodyStep (model := model) raw modulus work negative remainder output
      store).1.read
      (signedRead output)).toNat = 0 := by
  let classified := signClassificationStep (model := model) raw work negative store
  let magnitude := signedMagnitudeStep (model := model) raw work (signedRead negative) classified.1
  let reduced := reduceWordStep (model := model) (signedRead work) modulus remainder magnitude.1
  have signClassified : (classified.1.read (signedRead negative)).toBool =
      rawIsNegative (store.read raw) :=
    (signClassification_values raw work negative store initialZero rawWork workNegative.symm).1
  have rawClassified : classified.1.read raw = store.read raw :=
    signClassification_read_other raw work negative raw rawWork rawNegative store
  have modulusClassified : classified.1.read modulus = store.read modulus :=
    signClassification_read_other raw work negative modulus modulusWork modulusNegative store
  have magnitudeValue : (magnitude.1.read (signedRead work)).toNat =
      rawMagnitude (store.read raw) := by
    have classifiedValue : (classified.1.read (signedRead negative)).toBool =
        rawIsNegative (classified.1.read raw) := by rw [rawClassified, signClassified]
    exact (signedMagnitude_original_value raw work (signedRead negative)
      classified.1 classifiedValue).trans (congrArg rawMagnitude rawClassified)
  have workFree : work.key ∉ (signedRead negative).storageKeys := by
    simpa only [signedRead, CInputRef.storageKeys, List.mem_singleton] using workNegative
  have remainderFree : remainder.key ∉ (signedRead negative).storageKeys := by
    simpa only [signedRead, CInputRef.storageKeys, List.mem_singleton] using remainderNegative
  have signMagnitude : magnitude.1.read (signedRead negative) =
      classified.1.read (signedRead negative) :=
    signedMagnitude_read_other raw work _ (signedRead negative) workFree classified.1
  have modulusMagnitude : magnitude.1.read modulus = store.read modulus :=
    (signedMagnitude_read_other raw work _ modulus modulusWork classified.1).trans modulusClassified
  have reducedValue : (reduced.1.read (signedRead remainder)).toNat = 0 := by
    have loaded : (magnitude.1.read modulus).toNat = 1 := by
      rw [modulusMagnitude, modulusValue]
    have actual := reduceWord_toNat (signedRead work) modulus remainder magnitude.1
      (by omega) (by rw [loaded]; exact Nat.one_le_two_pow)
    simpa only [loaded, Nat.mod_one, reduced, signedRead, reductionRead] using actual
  have modulusReduced : reduced.1.read modulus = store.read modulus :=
    (reduceWord_read_other (signedRead work) modulus remainder modulus modulusRemainder
      magnitude.1).trans modulusMagnitude
  have signReduced : (reduced.1.read (signedRead negative)).toBool =
      rawIsNegative (store.read raw) := by
    have same := reduceWord_read_other (signedRead work) modulus remainder
      (signedRead negative) remainderFree magnitude.1
    exact (congrArg CShape.Value.toBool (same.trans signMagnitude)).trans signClassified
  have loaded : (reduced.1.read modulus).toNat = 1 := by
    rw [modulusReduced, modulusValue]
  change ((finalCorrectionStep (model := model) (signedRead remainder) modulus (signedRead negative)
    output reduced.1).1.read (reductionRead output)).toNat = 0
  rw [finalCorrectionStep_store, finalCorrectionChoice_value]
  split
  · unfold negativeCorrectionValue
    exact (reductionValue_toNat _ _ (by omega) (by
      rw [loaded]; exact Nat.one_le_two_pow)).trans (by rw [loaded, Nat.mod_one])
  · exact reducedValue


/-- Actual lexical signed reduction retains the full record at modulus one. -/
lemma withSignedReduction_one_actualRecord {model : ExecutionModel}
    {environment : model.Environment} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind}
    (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) :
    ∃ record : Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
      (withSignedReduction (model := model) raw modulus output).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (withSignedReduction (model := model) raw modulus output).execute
          environment Reference state =
          state.mapClassical (fun entry =>
            let result := record (entry.1, entry.2.1)
            (result.1.1, (result.1.2, (entry.2.2, result.2))))) ∧
      ∀ before : Store ctx × model.HiddenState,
        (∀ {shape : CShape} (other : CInputRef ctx shape), output.key ∉ other.storageKeys →
          (record before).1.1.read other = before.1.read other) ∧
        ((before.1.read modulus).toNat = 1 →
          ((record before).1.1.read (signedRead output)).toNat =
            0) := by
  let Post (before after : Store ctx) : Prop :=
    (∀ {shape : CShape} (other : CInputRef ctx shape), output.key ∉ other.storageKeys →
      after.read other = before.read other) ∧
    ((before.read modulus).toNat = 1 →
      (after.read (signedRead output)).toNat = 0)
  refine withCells_actualRecord_initialized_restricted_post
    (environment := environment) ctx (signedReductionShapes width)
    (fun cells _ transport _ => signedReductionBody (model := model) (transport.liftInput raw)
      (transport.liftInput modulus) (signedWorkCell cells) (signedNegativeCell cells)
      (signedRemainderCell cells) (transport.liftWrite output)) Post ?_
  intro inner cells distinct transport separated
  let record := signedReductionBodyStep (model := model) (transport.liftInput raw)
    (transport.liftInput modulus)
    (signedWorkCell cells) (signedNegativeCell cells) (signedRemainderCell cells)
    (transport.liftWrite output)
  refine ⟨(fun before =>
    let result := record before.1
    ((result.1, before.2), result.2)), ?_, ?_⟩
  · intro reference history _ initial
    exact (signedReductionBody_execute (model := model) (transport.liftInput raw)
      (transport.liftInput modulus) (signedWorkCell cells) (signedNegativeCell cells)
      (signedRemainderCell cells) (transport.liftWrite output) reference initial).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl)
  rintro ⟨before, hidden⟩ initialized
  change Post (transport.restrict before) (transport.restrict (record before).1)
  have entered : transport.ReadsAs (transport.restrict before) before :=
    transport.workspaceTransport_restrict_readsAs before
  have returned : transport.ReadsAs (transport.restrict (record before).1) (record before).1 :=
    transport.workspaceTransport_restrict_readsAs (record before).1
  have free : ∀ {shape : CShape} (input : CInputRef ctx shape) (index : Fin 3),
      (cellAt cells index).ref.key ∉ (transport.liftInput input).storageKeys :=
    fun input index => Cells.workspaceCells_cellAt_transport_avoids
      cells transport separated input index
  have keyInjective := workspaceCells_cellAt_key_injective cells distinct
  have workNegative : (signedWorkCell cells).key ≠ (signedNegativeCell cells).key := by
    intro same
    have impossible := congrArg Fin.val (keyInjective same)
    change 2 = 1 at impossible
    omega
  have remainderNegative : (signedRemainderCell cells).key ≠ (signedNegativeCell cells).key := by
    intro same
    have impossible := congrArg Fin.val (keyInjective same)
    change 0 = 1 at impossible
    omega
  constructor
  · intro shape other outputFree
    have liftedFree : (transport.liftWrite output).key ∉
        (transport.liftInput other).storageKeys := by
      simpa only [transport.liftWrite_key, transport.liftInput_storageKeys] using outputFree
    have frame := signedReductionBody_read_other (transport.liftInput raw)
      (transport.liftInput modulus) (signedWorkCell cells) (signedNegativeCell cells)
      (signedRemainderCell cells) (transport.liftWrite output) (transport.liftInput other)
      (free other ⟨2, by decide⟩) (free other ⟨1, by decide⟩) (free other ⟨0, by decide⟩)
      liftedFree before
    exact (returned other).symm.trans (frame.trans (entered other))
  · intro modulusValue
    have initialZero : (before.read (signedRead (signedWorkCell cells))).toNat = 0 := by
      have initial := Cells.workspaceCells_cellAt_initialized cells before initialized
        ⟨2, by change 2 < 3; decide⟩
      change before.read (signedRead (signedWorkCell cells)) =
        CShape.initialValue (.unsignedWord (signedWidth width)) at initial
      rw [initial]
      rfl
    have loaded : (before.read (transport.liftInput modulus)).toNat = 1 := by
      rw [entered modulus]
      exact modulusValue
    have actual := signedReductionBody_one_value (transport.liftInput raw)
      (transport.liftInput modulus) (signedWorkCell cells) (signedNegativeCell cells)
      (signedRemainderCell cells) (transport.liftWrite output) before initialZero
      (free raw ⟨2, by decide⟩) (free raw ⟨1, by decide⟩)
      (free modulus ⟨2, by decide⟩) (free modulus ⟨1, by decide⟩)
      (free modulus ⟨0, by decide⟩) workNegative remainderNegative loaded
    have outputRead : (record before).1.read (signedRead (transport.liftWrite output)) =
        (transport.restrict (record before).1).read (signedRead output) := by
      simpa only [signedRead, transport.liftWrite_input] using returned (signedRead output)
    change ((transport.restrict (record before).1).read (signedRead output)).toNat = _
    exact (congrArg CShape.Value.toNat outputRead.symm).trans actual

end
end QuantumAlg.ClassicalRoutines.NumberTheory.Checked.SignedReduction.Native

namespace QuantumAlg.ClassicalRoutines.NumberTheory.Checked.Native
open Execution ClassicalAlgorithms.Modular SignedReduction
noncomputable section
attribute [local instance] Classical.decEq
variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width : Nat}

/-- Both real coefficient branches retain their original full execution records. -/
lemma checkedCoefficientChoice_one_actualRecord {model : ExecutionModel}
    {environment : model.Environment} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind}
    (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (inverse : CWriteRef ctx (.unsignedWord width)) (value : CShape.Value .bit) :
    ∃ record : Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
      (checkedCoefficientChoice (model := model) raw modulus inverse value).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (checkedCoefficientChoice (model := model) raw modulus inverse value).execute
          environment Reference
          state =
          state.mapClassical (fun entry =>
            let result := record (entry.1, entry.2.1)
            (result.1.1, (result.1.2, (entry.2.2, result.2))))) ∧
      ∀ before : Store ctx × model.HiddenState,
        (∀ {shape : CShape} (other : CInputRef ctx shape), inverse.key ∉ other.storageKeys →
          (record before).1.1.read other = before.1.read other) ∧
        (value.toBool = true → (before.1.read modulus).toNat = 1 →
          ((record before).1.1.read (decisionRead inverse)).toNat =
            0) ∧
        (value.toBool = false → (record before).1 = before) := by
  cases value with
  | bit value =>
      cases value
      · refine ⟨fun before => (before, ()), ?_, ?_⟩
        · intro reference history historyFinite state
          refine (Circuit.execute_id_mapClassical
            (environment := environment) reference state).trans ?_
          exact ExecutionState.executionState_mapClassical_congr _ rfl
        · intro before
          exact ⟨fun _ _ => rfl, by simp [CShape.Value.toBool], fun _ => rfl⟩
      · obtain ⟨record, equation, correct⟩ :=
          SignedReduction.Native.withSignedReduction_one_actualRecord (model := model) raw modulus
            inverse
        refine ⟨record, equation, ?_⟩
        intro before
        exact ⟨(correct before).1, fun _ => (correct before).2, by simp [CShape.Value.toBool]⟩


/-- The original gcd decision really selects signed reduction at modulus one. -/
lemma checkedCoefficientSelection_one_actualRecord {model : ExecutionModel}
    {environment : model.Environment} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind}
    (gcd : CInputRef ctx (.unsignedWord (width + 1)))
    (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (success : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
     (rawFree : success.key ∉ raw.storageKeys)
    (modulusFree : success.key ∉ modulus.storageKeys) :
    ∃ record : Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
        (checkedCoefficientSelection (model := model) gcd raw modulus success inverse).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (checkedCoefficientSelection (model := model) gcd raw modulus success inverse).execute
          environment Reference state =
          state.mapClassical (fun entry =>
            let result := record (entry.1, entry.2.1)
            (result.1.1, (result.1.2, (entry.2.2, result.2))))) ∧
      ∀ before : Store ctx × model.HiddenState,
        (∀ {shape : CShape} (other : CInputRef ctx shape),
          success.key ∉ other.storageKeys → inverse.key ∉ other.storageKeys →
            (record before).1.1.read other = before.1.read other) ∧
        (record before).1.1.read (decisionRead success) =
          .bit (decide ((before.1.read gcd).toNat = 1)) ∧
        ((before.1.read gcd).toNat = 1 → (before.1.read modulus).toNat = 1 →
          ((record before).1.1.read (decisionRead inverse)).toNat =
            0) ∧
        ((before.1.read gcd).toNat ≠ 1 →
          (record before).1.1.read (decisionRead inverse) = before.1.read (decisionRead inverse))
            := by
  choose choiceRecord choiceEquation choiceCorrect using
    (fun value => checkedCoefficientChoice_one_actualRecord raw modulus inverse value)
  let branch := Circuit.ifBit (decisionRead success)
    (SignedReduction.Native.withSignedReduction (model := model) raw modulus inverse) (.id ctx)
  let branchRecord : Store ctx × model.HiddenState →
      (Store ctx × model.HiddenState) × branch.Path := fun before =>
    Circuit.conditionalClassicalStep
      (SignedReduction.Native.withSignedReduction (model := model) raw modulus inverse) (.id ctx)
      (choiceRecord (.bit true)) (choiceRecord (.bit false))
      (before.1.read (decisionRead success)).toBool before
  have branchResult (before : Store ctx × model.HiddenState) :
      (branchRecord before).1 = (choiceRecord (before.1.read (decisionRead success)) before).1 := by
    cases value : before.1.read (decisionRead success) with
    | bit flag =>
      cases flag <;>
        simp only [branchRecord, value, CShape.Value.toBool, Circuit.conditionalClassicalStep]
  refine ⟨Circuit.sequenceRecord (withUnitDecision (model := model) gcd success) branch
    (fun before =>
      let result := withUnitDecisionStep (model := model) gcd success before.1
      ((result.1, before.2), result.2)) branchRecord, ?_, ?_⟩
  · intro reference history historyFinite state
    refine (Circuit.execute_sequenceRecord
      (environment := environment) (withUnitDecision (model := model) gcd success) branch
      (fun before =>
        let result := withUnitDecisionStep (model := model) gcd success before.1
        ((result.1, before.2), result.2)) branchRecord ?_ ?_ reference state).trans ?_
    · intro reference history _ initial
      exact (withUnitDecision_execute (model := model) gcd success reference initial).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl)
    · intro reference history _ initial
      exact (Circuit.execute_ifBit_mapClassical (environment := environment) (decisionRead success)
        (SignedReduction.Native.withSignedReduction (model := model) raw modulus inverse) (.id ctx)
        (choiceRecord (.bit true)) (choiceRecord (.bit false))
        (choiceEquation (.bit true)) (choiceEquation (.bit false))
          reference initial).trans (ExecutionState.executionState_mapClassical_congr _ rfl)
    · exact ExecutionState.executionState_mapClassical_congr _ rfl
  · intro before
    let decided := (withUnitDecisionStep (model := model) gcd success before.1).1
    let value := decided.read (decisionRead success)
    let final := (choiceRecord value (decided, before.2)).1.1
    have valueEq : value = .bit (decide ((before.1.read gcd).toNat = 1)) :=
      withUnitDecision_value gcd success before.1
    have inverseStatus := checkedCoefficient_status_inverse_distinct success inverse
    have statusFree : inverse.key ∉ (decisionRead success).storageKeys := by
      simpa only [decisionRead, CInputRef.storageKeys, List.mem_singleton] using inverseStatus
    have inverseFree : success.key ∉ (decisionRead inverse).storageKeys := by
      simpa only [decisionRead, CInputRef.storageKeys, List.mem_singleton] using inverseStatus.symm
    have oldRaw : decided.read raw = before.1.read raw :=
      withUnitDecision_read_other gcd success raw rawFree before.1
    have oldModulus : decided.read modulus = before.1.read modulus :=
      withUnitDecision_read_other gcd success modulus modulusFree before.1
    simp only [Circuit.sequenceRecord, branchResult]
    change (∀ {shape : CShape} (other : CInputRef ctx shape),
      success.key ∉ other.storageKeys → inverse.key ∉ other.storageKeys →
        final.read other = before.1.read other) ∧ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro shape other successFree inverseFree
      exact ((choiceCorrect value (decided, before.2)).1 other inverseFree).trans
        (withUnitDecision_read_other gcd success other successFree before.1)
    · exact ((choiceCorrect value (decided, before.2)).1 (decisionRead success) statusFree).trans
        valueEq
    · intro one loaded
      have trueValue : value.toBool = true := by simp [valueEq, one, CShape.Value.toBool]
      have actual := (choiceCorrect value (decided, before.2)).2.1 trueValue (by rw [oldModulus,
        loaded])
      exact actual.trans rfl
    · intro notOne
      have falseValue : value.toBool = false := by simp [valueEq, notOne, CShape.Value.toBool]
      have unchanged := (choiceCorrect value (decided, before.2)).2.2 falseValue
      exact (congrArg (fun entry => entry.1.read (decisionRead inverse)) unchanged).trans
        (withUnitDecision_read_other gcd success (decisionRead inverse) inverseFree before.1)

end
end QuantumAlg.ClassicalRoutines.NumberTheory.Checked.Native

namespace QuantumAlg.ClassicalRoutines.NumberTheory.Checked.Native.Shared
open Execution ClassicalWorkspace ClassicalAlgorithms.Modular SignedReduction XGCD.Native
noncomputable section
attribute [local instance] Classical.decEq
variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width : Nat}

/-- Paid copying, raw XGCD and selected signed reduction share one actual record. -/
lemma checkedInverseBody_one_actualRecord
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
    :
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
        ∀ _ : (before.1.read source).toNat = 1,
          (record before).1.1.read (decisionRead success) = .bit true ∧
          ((record before).1.1.read (decisionRead inverse)).toNat = 0 := by
  obtain ⟨rawRecord, rawEquation, rawCorrect⟩ :=
    withWidenedXgcd_actualRecord (model := model) denominator
    (decisionRead modulus) outputs distinct
  obtain ⟨selectedRecord, selectedEquation, selectedCorrect⟩ :=
    checkedCoefficientSelection_one_actualRecord (model := model) (decisionRead outputs.gcd)
      (decisionRead outputs.rightCoefficient) (decisionRead modulus) success inverse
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
    · intro represents
      have loadedModulus : (loaded.read (decisionRead modulus)).toNat = 1 :=
        (congrArg CShape.Value.toNat loadedWord).trans represents
      have actual := (rawCorrect (loaded, before.2)).2
      have values := xgcdNativeRawOutputs_finalState_values outputs produced
        (widenedXgcdInput (loaded.read (decisionRead modulus)) (loaded.read denominator))
        actual.1 actual.2.1 actual.2.2
      have gcdOne : (produced.read (decisionRead outputs.gcd)).toNat = 1 := by
        refine values.1.trans ?_
        rw [ClassicalAlgorithms.NumberTheory.XGCD.xgcdEval_gcd_val]
        have leftValue : (widenedXgcdInput (loaded.read (decisionRead modulus))
            (loaded.read denominator)).left.val =
            (loaded.read (decisionRead modulus)).toNat := by
          generalize loaded.read (decisionRead modulus) = word
          cases word
          rfl
        rw [leftValue, loadedModulus, Nat.gcd_one_left]
      exact ⟨((selectedCorrect (produced, producedHidden)).2.1).trans
        (by simp only [gcdOne, decide_true]),
        (selectedCorrect (produced, producedHidden)).2.2.1 gcdOne
          ((congrArg CShape.Value.toNat producedModulus).trans loadedModulus)⟩

/-- The four original lexical cells discharge every internal separation premise. -/
lemma withCheckedInverse_one_actualRecord
    (denominator : CInputRef ctx (.unsignedWord width))
    (source : CInputRef ctx (.unsignedWord (width + 1)))
    (success : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width)) :
    ∃ record : Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
        (withCheckedInverse (model := model) denominator source success inverse).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (withCheckedInverse (model := model) denominator source success inverse).execute
          environment Reference state =
          state.mapClassical (fun entry =>
            let result := record (entry.1, entry.2.1)
            (result.1.1, (result.1.2, (entry.2.2, result.2))))) ∧
      ∀ before : Store ctx × model.HiddenState,
        (∀ {shape : CShape} (other : CInputRef ctx shape),
          success.key ∉ other.storageKeys → inverse.key ∉ other.storageKeys →
            (record before).1.1.read other = before.1.read other) ∧
    ∀ _ : (before.1.read source).toNat = 1,
      (record before).1.1.read (decisionRead success) = .bit true ∧
      ((record before).1.1.read (decisionRead inverse)).toNat = 0 := by
  let Post (before after : Store ctx) : Prop :=
    (∀ {shape : CShape} (other : CInputRef ctx shape),
      success.key ∉ other.storageKeys → inverse.key ∉ other.storageKeys →
        after.read other = before.read other) ∧
    ∀ _ : (before.read source).toNat = 1,
      after.read (decisionRead success) = .bit true ∧
      (after.read (decisionRead inverse)).toNat = 0
  refine withCells_actualRecord_initialized_restricted_post
    (environment := environment) ctx (checkedInverseShapes width)
    (fun cells _ transport _ => checkedInverseBody (model := model)
      (transport.liftInput denominator) (transport.liftInput source)
      (checkedModulusCell cells) (checkedRawOutputs cells)
      (transport.liftWrite success) (transport.liftWrite inverse)) Post ?_
  intro inner cells distinct transport separated
  have free : ∀ {shape : CShape} (input : CInputRef ctx shape) (index : Fin 4),
      (cellAt cells index).ref.key ∉ (transport.liftInput input).storageKeys :=
    fun input index => Cells.workspaceCells_cellAt_transport_avoids
      cells transport separated input index
  have keyInjective := workspaceCells_cellAt_key_injective cells distinct
  have different : ∀ (left right : Fin 4), left ≠ right →
      (cellAt cells left).ref.key ≠ (cellAt cells right).ref.key :=
    fun _ _ notSame same => notSame (keyInjective same)
  have outputFree : ∀ {shape : CShape} (output : CWriteRef ctx shape) (index : Fin 4),
      (cellAt cells index).ref.key ≠ (transport.liftWrite output).key := by
    intro shape output index
    simpa only [decisionRead, transport.liftInput_storageKeys, CInputRef.storageKeys,
      List.mem_singleton, transport.liftWrite_key] using free (decisionRead output) index
  have rawDistinct : (checkedRawOutputs cells).Distinct :=
    ⟨different ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide),
      different ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide),
      different ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)⟩
  obtain ⟨record, equation, correct⟩ := checkedInverseBody_one_actualRecord (model := model)
    (transport.liftInput denominator) (transport.liftInput source)
    (checkedModulusCell cells) (checkedRawOutputs cells)
    (transport.liftWrite success) (transport.liftWrite inverse) rawDistinct
    (free denominator ⟨3, by decide⟩)
    (different ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide))
    (different ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide))
    (different ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide))
    (outputFree success ⟨0, by decide⟩).symm (outputFree success ⟨3, by decide⟩).symm
  refine ⟨record, equation, ?_⟩
  intro before _initialized
  have entered : transport.ReadsAs (transport.restrict before.1) before.1 :=
    transport.workspaceTransport_restrict_readsAs before.1
  have returned : transport.ReadsAs (transport.restrict (record before).1.1) (record before).1.1 :=
    transport.workspaceTransport_restrict_readsAs (record before).1.1
  constructor
  · intro shape other successFree inverseFree
    have frame := (correct before).1 (transport.liftInput other)
      (free other ⟨3, by decide⟩) (free other ⟨2, by decide⟩)
      (free other ⟨1, by decide⟩) (free other ⟨0, by decide⟩)
      (by simpa only [transport.liftWrite_key, transport.liftInput_storageKeys] using successFree)
      (by simpa only [transport.liftWrite_key, transport.liftInput_storageKeys] using inverseFree)
    exact (returned other).symm.trans (frame.trans (entered other))
  · intro represents
    have actual := (correct before).2
      ((congrArg CShape.Value.toNat (entered source)).trans represents)
    have successRead : (record before).1.1.read (decisionRead (transport.liftWrite success)) =
        (transport.restrict (record before).1.1).read (decisionRead success) := by
      simpa only [decisionRead, transport.liftWrite_input] using returned (decisionRead success)
    have inverseRead : (record before).1.1.read (decisionRead (transport.liftWrite inverse)) =
        (transport.restrict (record before).1.1).read (decisionRead inverse) := by
      simpa only [decisionRead, transport.liftWrite_input] using returned (decisionRead inverse)
    exact ⟨successRead.symm.trans actual.1,
      (congrArg CShape.Value.toNat inverseRead.symm).trans actual.2⟩

end
end QuantumAlg.ClassicalRoutines.NumberTheory.Checked.Native.Shared



namespace QuantumAlg.ClassicalRoutines.NumberTheory.Checked.Native.Shared.One
open Execution ClassicalWorkspace
noncomputable section
attribute [local instance] Classical.decEq
variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

/-- One fixed complete record of the unchanged actual producer for every caller Store. -/
def record (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (status : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (environment : model.Environment) :
    Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
      (withCheckedInverse (model := model) coefficient modulus status inverse).Path :=
  Classical.choose (withCheckedInverse_one_actualRecord (model := model)
    (environment := environment) coefficient modulus status inverse)

/-- The complete execution equation retains the actual returned hidden state and path. -/
lemma record_execute (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (status : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (withCheckedInverse (model := model) coefficient modulus status inverse).execute
      environment Reference state = state.mapClassical (fun entry =>
        let next := record coefficient modulus status inverse environment (entry.1, entry.2.1)
        (next.1.1, (next.1.2, (entry.2.2, next.2)))) :=
  (Classical.choose_spec (withCheckedInverse_one_actualRecord (model := model)
    (environment := environment) coefficient modulus status inverse)).1 Reference state

/-- Caller reads outside the two genuine producer destinations remain unchanged. -/
lemma record_frame (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (status : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (environment : model.Environment) (before : Store ctx × model.HiddenState)
    {shape : CShape} (other : CInputRef ctx shape)
    (statusFree : status.key ∉ other.storageKeys)
    (inverseFree : inverse.key ∉ other.storageKeys) :
    (record coefficient modulus status inverse environment before).1.1.read other =
      before.1.read other :=
  ((Classical.choose_spec (withCheckedInverse_one_actualRecord (model := model)
    (environment := environment) coefficient modulus status inverse)).2 before).1
      other statusFree inverseFree

/-- Modulus one really writes success and zero, independently of an old inverse destination. -/
lemma record_one (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (status : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (environment : model.Environment) (before : Store ctx × model.HiddenState)
    (modulusOne : (before.1.read modulus).toNat = 1) :
    (record coefficient modulus status inverse environment before).1.1.read
      (decisionRead status) = .bit true ∧
    ((record coefficient modulus status inverse environment before).1.1.read
      (decisionRead inverse)).toNat = 0 :=
  ((Classical.choose_spec (withCheckedInverse_one_actualRecord (model := model)
    (environment := environment) coefficient modulus status inverse)).2 before).2 modulusOne

end
end QuantumAlg.ClassicalRoutines.NumberTheory.Checked.Native.Shared.One
