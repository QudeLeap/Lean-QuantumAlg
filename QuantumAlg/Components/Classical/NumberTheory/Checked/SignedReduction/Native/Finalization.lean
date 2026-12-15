/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Native.Correction.Semantics
import all QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Native.Correction.Resources
import all QuantumAlg.Core.Execution.Classical.Composition.Control

/-!
# Actual sign-selected final correction

The retained stored sign chooses the original four-operation negative
correction or the single nonnegative copy. The caller result is written only
after the required original operands have been read.
-/

namespace QuantumAlg.ClassicalRoutines.NumberTheory.Checked.SignedReduction.Native

open Execution Modular.Reduce.Native ClassicalAlgorithms.Modular

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width : Nat}

/-- The original nonnegative arm performs one charged native copy. -/
def correctionCopyOp (remainder : CInputRef ctx (.unsignedWord width))
    (output : CWriteRef ctx (.unsignedWord width)) :
    ClassicalOp (.unsignedWord width) (.unsignedWord width) ctx ctx :=
  .wordUnary .copy width ctx remainder output

/-- A proof helper for the two literal correction children. -/
private def finalCorrectionChoice {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (remainder : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) (value : CShape.Value .bit) : Circuit model
      ctx ctx :=
  if value.toBool then withNegativeCorrection (model := model) remainder modulus output
  else BitWord.instruction (execution := model) (correctionCopyOp remainder output)

/-- True branch-local store updates and native paths. -/
private def finalCorrectionChoiceStep {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (remainder : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) (value : CShape.Value .bit) (store : Store ctx) :
    Store ctx × (finalCorrectionChoice (model := model) remainder modulus output value).Path :=
  match value with
  | .bit false =>
      BitWord.instructionStep (execution := model) (correctionCopyOp remainder output) store
  | .bit true => withNegativeCorrectionStep (model := model) remainder modulus output store

/-- The selector reads the actual sign bit left by classification. -/
def finalCorrection {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (remainder : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (negative : CInputRef ctx .bit)
    (output : CWriteRef ctx (.unsignedWord width)) : Circuit model ctx ctx :=
  .ifBit negative (withNegativeCorrection (model := model) remainder modulus output)
    (BitWord.instruction (execution := model) (correctionCopyOp remainder output))

/-- Actual original sign value and selected native path are both recorded. -/
def finalCorrectionStep {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (remainder : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (negative : CInputRef ctx .bit)
    (output : CWriteRef ctx (.unsignedWord width)) (store : Store ctx) :
    Store ctx × (finalCorrection (model := model) remainder modulus negative output).Path :=
  match store.read negative with
  | .bit true =>
      let chosen := finalCorrectionChoiceStep (model := model) remainder modulus output
        (.bit true) store
      (chosen.1, Sum.inl chosen.2)
  | .bit false =>
      let chosen := finalCorrectionChoiceStep (model := model) remainder modulus output
        (.bit false) store
      (chosen.1, Sum.inr chosen.2)

/-- Both real arms preserve the full reference-correlated quantum blocks and old histories. -/
private lemma finalCorrectionChoice_execute {model : ExecutionModel}
    {environment : model.Environment} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (remainder : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) (value : CShape.Value .bit)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (finalCorrectionChoice (model := model) remainder modulus output value).execute
      environment Reference
      state =
      state.mapClassical (fun entry =>
        ((finalCorrectionChoiceStep (model := model) remainder modulus output value entry.1).1,
          (entry.2.1, (entry.2.2, (finalCorrectionChoiceStep (model := model) remainder modulus
            output value entry.1).2)))) := by
  cases value with
  | bit value =>
      cases value
      · exact (BitWord.bitWord_instruction_execute (environment := environment) (execution := model)
          (correctionCopyOp remainder output) state).trans
            (ExecutionState.executionState_mapClassical_congr _ rfl)
      · exact withNegativeCorrection_execute remainder modulus output Reference state

/-- The actual sign branch composes its full-state equation with its genuine stored selector. -/
lemma finalCorrection_execute {model : ExecutionModel}
    {environment : model.Environment} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (remainder : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (negative : CInputRef ctx .bit)
    (output : CWriteRef ctx (.unsignedWord width)) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (finalCorrection (model := model) remainder modulus negative output).execute
      environment Reference state =
      state.mapClassical (fun entry =>
        ((finalCorrectionStep (model := model) remainder modulus negative output entry.1).1,
          (entry.2.1, (entry.2.2, (finalCorrectionStep (model := model) remainder modulus
            negative output entry.1).2)))) := by
  let whenTrue := finalCorrectionChoice (model := model) remainder modulus output (.bit true)
  let whenFalse := finalCorrectionChoice (model := model) remainder modulus output (.bit false)
  let firstStep := fun before : Store ctx × model.HiddenState =>
    let chosen := finalCorrectionChoiceStep (model := model) remainder modulus output
      (.bit true) before.1
    ((chosen.1, before.2), chosen.2)
  let secondStep := fun before : Store ctx × model.HiddenState =>
    let chosen := finalCorrectionChoiceStep (model := model) remainder modulus output
      (.bit false) before.1
    ((chosen.1, before.2), chosen.2)
  refine (Circuit.execute_ifBit_mapClassical (environment := environment) negative
    whenTrue whenFalse firstStep secondStep ?_ ?_ Reference state).trans ?_
  · intro reference history _ initial
    exact (finalCorrectionChoice_execute (model := model) remainder modulus output (.bit true)
      reference initial).trans (ExecutionState.executionState_mapClassical_congr _ rfl)
  · intro reference history _ initial
    exact (finalCorrectionChoice_execute (model := model) remainder modulus output (.bit false)
      reference initial).trans (ExecutionState.executionState_mapClassical_congr _ rfl)
  · apply ExecutionState.executionState_mapClassical_congr
    funext entry
    cases selected : entry.1.read negative with
    | bit choice =>
      cases choice <;>
        simp only [finalCorrectionStep, selected, CShape.Value.toBool,
          Circuit.conditionalClassicalStep, firstStep, secondStep] <;> rfl

/-- The sum-tagged finalization record returns the same selected complete Store. -/
private lemma finalCorrectionStep_store {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (remainder : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (negative : CInputRef ctx .bit)
    (output : CWriteRef ctx (.unsignedWord width)) (store : Store ctx) :
    (finalCorrectionStep (model := model) remainder modulus negative output store).1 =
      (finalCorrectionChoiceStep (model := model) remainder modulus output
        (store.read negative) store).1 := by
  cases selected : store.read negative with
  | bit choice =>
    cases choice <;> simp only [finalCorrectionStep, selected]

/-- Both actual arms yield the precise finite word determined by their incoming stored sign. -/
private lemma finalCorrectionChoice_value {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (remainder : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) (value : CShape.Value .bit) (store : Store ctx) :
    (finalCorrectionChoiceStep (model := model) remainder modulus output value store).1.read
      (reductionRead output) =
      if value.toBool then negativeCorrectionValue (store.read remainder) (store.read modulus)
      else store.read remainder := by
  cases value with
  | bit value =>
      cases value
      · exact Store.read_applyOp_output store (correctionCopyOp remainder output)
      · exact withNegativeCorrection_value remainder modulus output store

/-- Every actual branch preserves structural reads outside the original output cell. -/
private lemma finalCorrectionChoice_read_other {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (remainder : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) (value : CShape.Value .bit)
    {shape : CShape} (other : CInputRef ctx shape) (separate : output.key ∉ other.storageKeys)
    (store : Store ctx) :
    (finalCorrectionChoiceStep (model := model) remainder modulus output value store).1.read other =
      store.read other := by
  cases value with
  | bit value =>
      cases value
      · exact Store.read_applyOp_of_not_mem_storageKeys _
          (correctionCopyOp remainder output) other separate
      · exact withNegativeCorrection_read_other remainder modulus output other separate store

/-- The actual sign-controlled finalization writes only the original result cell. -/
lemma finalCorrection_read_other {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (remainder : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (negative : CInputRef ctx .bit)
    (output : CWriteRef ctx (.unsignedWord width)) {shape : CShape} (other : CInputRef ctx shape)
    (separate : output.key ∉ other.storageKeys) (store : Store ctx) :
    (finalCorrectionStep (model := model) remainder modulus negative output store).1.read other =
      store.read other := by
  rw [finalCorrectionStep_store]
  exact finalCorrectionChoice_read_other remainder modulus output _ other separate store

/-- Original canonical remainders give exactly the sign-dependent integer normalization. -/
lemma finalCorrection_original_value {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (remainder : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (negative : CInputRef ctx .bit)
    (output : CWriteRef ctx (.unsignedWord width)) (spec : ModulusSpec width) (store : Store ctx)
    (modulusValue : (store.read modulus).toNat = spec.modulus)
    (remainderRange : (store.read remainder).toNat < spec.modulus) :
    ((finalCorrectionStep (model := model) remainder modulus negative output store).1.read
      (reductionRead output)).toNat =
      if (store.read negative).toBool then
        if (store.read remainder).toNat = 0 then 0
        else spec.modulus - (store.read remainder).toNat
      else (store.read remainder).toNat := by
  rw [finalCorrectionStep_store, finalCorrectionChoice_value]
  cases value : (store.read negative).toBool
  · rfl
  · simp only [ite_true]
    exact (negativeCorrectionValue_original_toNat _ _ spec modulusValue remainderRange).trans
      (correctionRemainder_eq_normalized spec _ remainderRange)

/-- The actual fixed-branch path identifies which correction child ran. -/
def correctionBranchNegative {left right : Type} : left ⊕ right → Bool
  | .inl _ => true
  | .inr _ => false

/-- Original branch-dependent finalization events, without any replacement arithmetic. -/
def finalCorrectionEvents (model : ExecutionModel) [BitWord.Selected model] (width : Nat)
  (negative : Bool) :
    List (Resource.Event model) :=
  if negative then negativeCorrectionEvents model width
  else [.classicalOperation (BitWord.selectedCoordinate (execution := model) (.wordUnary .copy
    width))]

/-- The actual selected finalization emits exactly the original four-or-one event list. -/
lemma finalCorrection_eventTrace {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (remainder : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (negative : CInputRef ctx .bit)
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (finalCorrection (model := model) remainder modulus negative output).Path) :
    (finalCorrection (model := model) remainder modulus negative output).eventTrace path =
      finalCorrectionEvents model width (correctionBranchNegative path) := by
  cases path with
  | inl path => exact withNegativeCorrection_eventTrace remainder modulus output path
  | inr path =>
    change (BitWord.instruction (execution := model) (correctionCopyOp remainder output)).Path
      at path
    change (BitWord.instruction (execution := model) (correctionCopyOp remainder
      output)).eventTrace path = _
    rw [BitWord.bitWord_instruction_eventTrace]
    rfl

/-- Actual finalization resource multiplicities retain the selected instruction list. -/
lemma finalCorrection_resourcePool {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (remainder : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (negative : CInputRef ctx .bit)
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (finalCorrection (model := model) remainder modulus negative output).Path) :
    (finalCorrection (model := model) remainder modulus negative output).resourcePool path =
      ResourcePool.ofList (finalCorrectionEvents model width (correctionBranchNegative path)) :=
  congrArg ResourcePool.ofList (finalCorrection_eventTrace remainder modulus negative output path)

/-- Each actual branch charges precisely its original serial native durations. -/
lemma finalCorrection_durationDepth {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (remainder : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (negative : CInputRef ctx .bit)
    (output : CWriteRef ctx (.unsignedWord width)) (duration : Resource.Event model → Nat)
    (path : (finalCorrection (model := model) remainder modulus negative output).Path) :
    (finalCorrection (model := model) remainder modulus negative output).depth duration path =
      ((finalCorrectionEvents model width (correctionBranchNegative path)).map duration).sum := by
  cases path with
  | inl path => exact withNegativeCorrection_durationDepth remainder modulus output duration path
  | inr path =>
    change (BitWord.instruction (execution := model) (correctionCopyOp remainder output)).Path
      at path
    change (BitWord.instruction (execution := model) (correctionCopyOp remainder output)).depth
      duration path = _
    rw [BitWord.bitWord_instruction_depth]
    rfl

/-- Exactly the selected real scratch scopes contribute to the resident peak. -/
lemma finalCorrection_resident {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (remainder : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (negative : CInputRef ctx .bit)
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (finalCorrection (model := model) remainder modulus negative output).Path) :
    (finalCorrection (model := model) remainder modulus negative output).peakResidentSpace path =
      (if correctionBranchNegative path then negativeCorrectionScratchSpace width else 0) +
        ctx.residentSpace := by
  cases path with
  | inl path => exact withNegativeCorrection_resident remainder modulus output path
  | inr path =>
    change SpacePool.max ctx.residentSpace 0 = 0 + ctx.residentSpace
    simp only [SpacePool.max_zero, zero_add]

/-- The auxiliary peak counts the same selected actual scratch allocation and release. -/
lemma finalCorrection_auxiliary {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (remainder : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (negative : CInputRef ctx .bit)
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (finalCorrection (model := model) remainder modulus negative output).Path) :
    (finalCorrection (model := model) remainder modulus negative output).peakAuxiliarySpace path =
      (if correctionBranchNegative path then negativeCorrectionScratchSpace width else 0) +
        ctx.auxiliarySpace := by
  cases path with
  | inl path => exact withNegativeCorrection_auxiliary remainder modulus output path
  | inr path =>
    change SpacePool.max ctx.auxiliarySpace 0 = 0 + ctx.auxiliarySpace
    simp only [SpacePool.max_zero, zero_add]

end

end QuantumAlg.ClassicalRoutines.NumberTheory.Checked.SignedReduction.Native
