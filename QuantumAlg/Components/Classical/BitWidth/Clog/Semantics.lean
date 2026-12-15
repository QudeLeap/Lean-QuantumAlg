/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.BitWidth.Clog.Record
import all QuantumAlg.Core.Execution.Classical.Composition.Control

/-!
# Complete joint-state execution of runtime ceiling-logarithm computation

The same actual caller-store records preserve arbitrary incoming service state,
history and every quantum-reference matrix block, including subnormalized inputs.
-/

namespace QuantumAlg.ClassicalRoutines.BitWidth.Clog

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

/-- The real selected increment preserves all incoming joint blocks. -/
lemma runtimeClog_conditional_execute (output : CWriteRef ctx (.unsignedWord width))
    (flag : CWriteRef ctx .bit) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (conditional (model := model) output flag).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := conditionalStep (model := model) output flag entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  refine (Circuit.execute_ifBit_mapClassical environment (bitRead flag)
    (BitWord.instruction (execution := model) (incrementOp output)) (.id ctx)
    (Circuit.preserveHiddenRecord (model := model) (incrementStep (model := model) output))
    (Circuit.preserveHiddenRecord (model := model) (fun store => (store, ())))
    ?_ ?_ Reference state).trans ?_
  · intro reference history _ initial
    exact (BitWord.bitWord_instruction_execute (incrementOp output) environment initial).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)
  · intro reference history _ initial
    exact (Circuit.execute_id_mapClassical (environment := environment)
      (model := model) reference initial).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)
  · apply ExecutionState.executionState_mapClassical_congr
    funext entry
    cases choice : (entry.1.read (bitRead flag)).toBool <;>
      simp only [conditionalStep, Circuit.conditionalClassicalStep,
        Circuit.preserveHiddenRecord, choice] <;> rfl

/-- Comparison and selected increment retain the complete caller state. -/
lemma runtimeClog_compareAndIncrement_execute (input : CInputRef ctx (.unsignedWord width))
    (threshold output : CWriteRef ctx (.unsignedWord width)) (flag : CWriteRef ctx .bit)
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (compareAndIncrement (model := model) input threshold output flag).execute
      environment Reference state =
      state.mapClassical (fun entry =>
        let result := compareAndIncrementStep (model := model) input threshold output flag entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  exact Circuit.execute_sequenceStoreRecord
    (BitWord.instruction (execution := model) (comparisonOp input threshold flag))
    (conditional (model := model) output flag) environment
    (BitWord.instructionStep (execution := model) (comparisonOp input threshold flag))
    (conditionalStep (model := model) output flag)
    (fun _ _ _ initial => BitWord.bitWord_instruction_execute _ environment initial)
    (fun reference _ _ initial => runtimeClog_conditional_execute output flag
      environment reference initial) Reference state

/-- The complete threshold round follows its actual native sequence. -/
lemma runtimeClog_round_execute (input : CInputRef ctx (.unsignedWord width))
    (threshold output : CWriteRef ctx (.unsignedWord width)) (flag : CWriteRef ctx .bit)
    (exponent : Nat) (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (round (model := model) input threshold output flag exponent).execute
      environment Reference state =
      state.mapClassical (fun entry =>
        let result := roundStep (model := model) input threshold output flag exponent entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  exact Circuit.execute_sequenceStoreRecord
    (ConstantWord.circuit (model := model) threshold (2 ^ exponent))
    (compareAndIncrement (model := model) input threshold output flag) environment
    (loadStep (model := model) threshold (2 ^ exponent))
    (compareAndIncrementStep (model := model) input threshold output flag)
    (fun reference _ _ initial => ConstantWord.constantWord_fold_execute threshold
      (List.ofFn (ConstantWord.constantBits width (2 ^ exponent))) reference initial)
    (fun reference _ _ initial => runtimeClog_compareAndIncrement_execute
      input threshold output flag environment reference initial) Reference state

/-- Every real threshold round retains arbitrary reference, hidden state and history. -/
lemma runtimeClog_fold_execute (input : CInputRef ctx (.unsignedWord width))
    (threshold output : CWriteRef ctx (.unsignedWord width)) (flag : CWriteRef ctx .bit)
    (exponents : List Nat) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (fold (model := model) input threshold output flag exponents).execute
      environment Reference state =
      state.mapClassical (fun entry =>
        let result := foldStep (model := model) input threshold output flag exponents entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  induction exponents generalizing Reference History with
  | nil =>
      exact (Circuit.execute_id_mapClassical (environment := environment)
        (model := model) Reference state).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl)
  | cons exponent rest ih =>
      exact Circuit.execute_sequenceStoreRecord
        (round (model := model) input threshold output flag exponent)
        (fold (model := model) input threshold output flag rest) environment
        (roundStep (model := model) input threshold output flag exponent)
        (foldStep (model := model) input threshold output flag rest)
        (fun reference _ _ initial => runtimeClog_round_execute input threshold output flag
          exponent environment reference initial)
        (fun reference _ _ initial => ih reference initial) Reference state

/-- Paid initialization and the whole fixed-capacity circuit preserve complete joint blocks. -/
lemma runtimeClog_circuit_execute (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (capacity + 1)))
    (threshold output : CWriteRef ctx (.unsignedWord (capacity + 1)))
    (flag : CWriteRef ctx .bit) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (circuit (model := model) capacity input threshold output flag).execute
      environment Reference state =
      state.mapClassical (fun entry =>
        let result := circuitStep (model := model) capacity input threshold output flag entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  exact Circuit.execute_sequenceStoreRecord (ConstantWord.circuit (model := model) output 0)
    (fold (model := model) input threshold output flag (List.range (capacity + 1))) environment
    (loadStep (model := model) output 0)
    (foldStep (model := model) input threshold output flag (List.range (capacity + 1)))
    (fun reference _ _ initial => ConstantWord.constantWord_fold_execute output
      (List.ofFn (ConstantWord.constantBits (capacity + 1) 0)) reference initial)
    (fun reference _ _ initial => runtimeClog_fold_execute input threshold output flag
      (List.range (capacity + 1)) environment reference initial) Reference state

end

end QuantumAlg.ClassicalRoutines.BitWidth.Clog
