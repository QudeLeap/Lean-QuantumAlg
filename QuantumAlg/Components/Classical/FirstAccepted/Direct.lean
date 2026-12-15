/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.FirstAccepted.Direct.Layout
import all QuantumAlg.Components.Classical.Model.BitWord.Execution
import all QuantumAlg.Core.Execution.Classical.Composition.Control.Record

/-!
# Actual stored-bit first-success control flow
-/

namespace QuantumAlg.ClassicalRoutines.FirstAccepted.Direct

open Execution

noncomputable section

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width : Nat}

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- Copy the actual eligible candidate into the persistent selected word. -/
def selectedOp (candidate : CInputRef ctx (.unsignedWord width)) (refs : Refs ctx width) :
    ClassicalOp (.unsignedWord width) (.unsignedWord width) ctx ctx :=
  .wordUnary .copy width ctx candidate refs.selected

/-- Copy the actual true eligibility bit into the persistent accepted latch. -/
def acceptedOp (eligible : CInputRef ctx .bit) (refs : Refs ctx width) :
    ClassicalOp .bit .bit ctx ctx := .bit .copy ctx eligible refs.accepted

variable {model : ExecutionModel} {environment : model.Environment}
  [BitWord.Selected model] {ctx : RuntimeCtx model.kind}

/-- Copy the eligible candidate and latch in their original order. -/
def copyBody (eligible : CInputRef ctx .bit)
    (candidate : CInputRef ctx (.unsignedWord width)) (refs : Refs ctx width) :
    Circuit model ctx ctx :=
  .seq (BitWord.instruction (execution := model) (selectedOp candidate refs))
    (BitWord.instruction (execution := model) (acceptedOp eligible refs))

/-- The two original instructions supply the complete chronological store and path. -/
def copyStep (eligible : CInputRef ctx .bit)
    (candidate : CInputRef ctx (.unsignedWord width)) (refs : Refs ctx width)
    (store : Store ctx) : Store ctx × (copyBody (model := model) eligible candidate refs).Path :=
  let first := BitWord.instructionStep (execution := model) (selectedOp candidate refs) store
  let second := BitWord.instructionStep (execution := model) (acceptedOp eligible refs) first.1
  (second.1, (first.2, second.2))

/-- Only the real eligibility cell can select the two writes. -/
def pendingArm (eligible : CInputRef ctx .bit)
    (candidate : CInputRef ctx (.unsignedWord width)) (refs : Refs ctx width) :
    Circuit model ctx ctx :=
  .ifBit eligible (copyBody (model := model) eligible candidate refs) (.id ctx)

/-- The pending arm records the whole selected child without changing other Store fields. -/
def pendingArmStep (eligible : CInputRef ctx .bit)
    (candidate : CInputRef ctx (.unsignedWord width)) (refs : Refs ctx width)
    (store : Store ctx) : Store ctx × (pendingArm (model := model) eligible candidate refs).Path :=
  Circuit.ifBitStoreRecord eligible (copyBody (model := model) eligible candidate refs)
    (.id ctx) (copyStep (model := model) eligible candidate refs) (fun before => (before, ())) store

/-- Read the real accepted latch before deciding whether any candidate write is still allowed. -/
def into (eligible : CInputRef ctx .bit) (candidate : CInputRef ctx (.unsignedWord width))
    (refs : Refs ctx width) : Circuit model ctx ctx :=
  .ifBit (writeInput refs.accepted) (.id ctx) (pendingArm (model := model) eligible candidate refs)

/-- The complete actual store result and both actually selected child paths. -/
def step (eligible : CInputRef ctx .bit) (candidate : CInputRef ctx (.unsignedWord width))
    (refs : Refs ctx width) (store : Store ctx) : Store ctx × (into (model := model) eligible
      candidate refs).Path :=
  Circuit.ifBitStoreRecord (writeInput refs.accepted) (.id ctx)
    (pendingArm (model := model) eligible candidate refs)
    (fun before => (before, ())) (pendingArmStep (model := model) eligible candidate refs) store

private lemma copyBody_execute (eligible : CInputRef ctx .bit)
    (candidate : CInputRef ctx (.unsignedWord width)) (refs : Refs ctx width)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (copyBody (model := model) eligible candidate refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := copyStep (model := model) eligible candidate refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  simp only [copyBody, copyStep, Circuit.execute_seq,
    BitWord.bitWord_instruction_execute, State.mapHistory,
    ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

private lemma pendingArm_execute (eligible : CInputRef ctx .bit)
    (candidate : CInputRef ctx (.unsignedWord width)) (refs : Refs ctx width)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (pendingArm (model := model) eligible candidate refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := pendingArmStep (model := model) eligible candidate refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) :=
  Circuit.execute_ifBitStoreRecord eligible (copyBody (model := model) eligible candidate refs)
    (.id ctx) environment (copyStep (model := model) eligible candidate refs)
    (fun before => (before, ()))
    (fun reference {_} _ current => copyBody_execute eligible candidate refs reference current)
    (fun reference {_} _ current => by
      have idle := Circuit.execute_id_mapClassical (environment := environment)
        (allowAllocation := true) reference current
      exact idle.trans (ExecutionState.executionState_mapClassical_congr _ rfl)) Reference state

/-- Execution retains the full store, service state, reference and history of each real arm. -/
lemma into_execute (eligible : CInputRef ctx .bit)
    (candidate : CInputRef ctx (.unsignedWord width)) (refs : Refs ctx width)
    (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (into (model := model) eligible candidate refs).execute
      environment Reference state = state.mapClassical
      (fun entry =>
        let actual := step (model := model) eligible candidate refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) :=
  Circuit.execute_ifBitStoreRecord (writeInput refs.accepted) (.id ctx)
    (pendingArm (model := model) eligible candidate refs) environment (fun before => (before, ()))
    (pendingArmStep (model := model) eligible candidate refs)
    (fun reference {_} _ current => by
      have idle := Circuit.execute_id_mapClassical (environment := environment)
        (allowAllocation := true) reference current
      exact idle.trans (ExecutionState.executionState_mapClassical_congr _ rfl))
    (fun reference {_} _ current => pendingArm_execute eligible candidate refs reference current)
    Reference state

end

end QuantumAlg.ClassicalRoutines.FirstAccepted.Direct
