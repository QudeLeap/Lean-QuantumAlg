/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.BitWidth.Size.Record
import all QuantumAlg.Core.Execution.Classical.Composition.Control

/-!
# Exact complete joint-state execution of paid size-tag extraction

Actual store records retain every hidden service state, prior history and
quantum-reference block, including subnormalized incoming states. The
source's value selects only the recorded fixed Boolean arms.
-/

namespace QuantumAlg.ClassicalRoutines.BitWidth.Size

open Execution

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind}

lemma predicate_execute (found flag : CWriteRef ctx .bit) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (predicate (model := model) found flag).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := predicateStep (model := model) found flag entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  exact Circuit.execute_sequenceStoreRecord
    (BitWord.instruction (execution := model) (invertFoundOp found))
    ((BitWord.instruction (execution := model) (eligibleOp found flag)).seq
      (BitWord.instruction (execution := model) (invertFoundOp found))) environment
    (BitWord.instructionStep (execution := model) (invertFoundOp found))
    (Circuit.sequenceStoreRecord
      (BitWord.instruction (execution := model) (eligibleOp found flag))
      (BitWord.instruction (execution := model) (invertFoundOp found))
      (BitWord.instructionStep (execution := model) (eligibleOp found flag))
      (BitWord.instructionStep (execution := model) (invertFoundOp found)))
    (fun _ _ _ initial => BitWord.bitWord_instruction_execute _ environment initial)
    (fun reference _ _ initial => Circuit.execute_sequenceStoreRecord
      (BitWord.instruction (execution := model) (eligibleOp found flag))
      (BitWord.instruction (execution := model) (invertFoundOp found)) environment
      (BitWord.instructionStep (execution := model) (eligibleOp found flag))
      (BitWord.instructionStep (execution := model) (invertFoundOp found))
      (fun _ _ _ incoming => BitWord.bitWord_instruction_execute _ environment incoming)
      (fun _ _ _ incoming => BitWord.bitWord_instruction_execute _ environment incoming)
      reference initial) Reference state

lemma selected_execute (capacity : Nat)
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (position : Fin (wordWidth capacity)) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (selected (model := model) capacity tag found flag position).execute
      environment Reference state =
      state.mapClassical (fun entry =>
        let result := selectedStep (model := model) capacity tag found flag position entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  exact Circuit.execute_sequenceStoreRecord
    (ConstantWord.circuit (model := model) tag (wordWidth capacity - position.val))
    (BitWord.instruction (execution := model) (markOp found flag)) environment
    (ConstantWord.foldStep (model := model) tag
      (List.ofFn (ConstantWord.constantBits (tagWidth capacity)
        (wordWidth capacity - position.val))))
    (BitWord.instructionStep (execution := model) (markOp found flag))
    (fun reference _ _ initial => ConstantWord.constantWord_fold_execute tag
      (List.ofFn (ConstantWord.constantBits (tagWidth capacity)
        (wordWidth capacity - position.val))) reference initial)
    (fun _ _ _ initial => BitWord.bitWord_instruction_execute _ environment initial)
    Reference state

lemma conditional_execute (capacity : Nat)
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (position : Fin (wordWidth capacity)) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (conditional (model := model) capacity tag found flag position).execute
      environment Reference state =
      state.mapClassical (fun entry =>
        let result := conditionalStep (model := model) capacity tag found flag position entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  refine (Circuit.execute_ifBit_mapClassical environment (readBit flag)
    (selected (model := model) capacity tag found flag position) (.id ctx)
    (Circuit.preserveHiddenRecord
      (selectedStep (model := model) capacity tag found flag position))
    (Circuit.preserveHiddenRecord (model := model) (fun store => (store, ())))
    ?_ ?_ Reference state).trans ?_
  · intro reference history _ initial
    exact (selected_execute capacity tag found flag position environment reference initial).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)
  · intro reference history _ initial
    exact (Circuit.execute_id_mapClassical (environment := environment)
      (model := model) reference initial).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)
  · apply ExecutionState.executionState_mapClassical_congr
    funext entry
    cases choice : (entry.1.read (readBit flag)).toBool <;>
      simp only [conditionalStep, Circuit.conditionalClassicalStep,
        Circuit.preserveHiddenRecord, choice] <;> rfl

lemma round_execute (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (position : Fin (wordWidth capacity)) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (round (model := model) capacity input tag found flag position).execute
      environment Reference state =
      state.mapClassical (fun entry =>
        let result := roundStep (model := model) capacity input tag found flag position entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  exact Circuit.execute_sequenceStoreRecord
    (BitWord.instruction (execution := model) (copyOp capacity input flag position))
    ((predicate (model := model) found flag).seq
      (conditional capacity tag found flag position)) environment
    (BitWord.instructionStep (execution := model) (copyOp capacity input flag position))
    (Circuit.sequenceStoreRecord (predicate (model := model) found flag)
      (conditional capacity tag found flag position)
      (predicateStep found flag) (conditionalStep capacity tag found flag position))
    (fun _ _ _ initial => BitWord.bitWord_instruction_execute _ environment initial)
    (fun reference _ _ initial => Circuit.execute_sequenceStoreRecord
      (predicate (model := model) found flag)
      (conditional capacity tag found flag position) environment
      (predicateStep found flag) (conditionalStep capacity tag found flag position)
      (fun reference _ _ incoming => predicate_execute found flag environment reference incoming)
      (fun reference _ _ incoming =>
        conditional_execute capacity tag found flag position environment reference incoming)
      reference initial) Reference state

lemma fold_execute (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (positions : List (Fin (wordWidth capacity))) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (fold (model := model) capacity input tag found flag positions).execute
      environment Reference state =
      state.mapClassical (fun entry =>
        let result := foldStep (model := model) capacity input tag found flag positions entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  induction positions generalizing Reference History with
  | nil =>
      exact (Circuit.execute_id_mapClassical (environment := environment)
        (model := model) Reference state).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl)
  | cons position rest ih =>
      exact Circuit.execute_sequenceStoreRecord
        (round (model := model) capacity input tag found flag position)
        (fold capacity input tag found flag rest) environment
        (roundStep (model := model) capacity input tag found flag position)
        (foldStep (model := model) capacity input tag found flag rest)
        (fun reference _ _ initial =>
          round_execute capacity input tag found flag position environment reference initial)
        (fun reference _ _ initial => ih reference initial) Reference state

lemma cleanup_execute (found flag : CWriteRef ctx .bit) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (cleanup (model := model) found flag).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := cleanupStep (model := model) found flag entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  exact Circuit.execute_sequenceStoreRecord
    (BitWord.instruction (execution := model) (clearBitOp found))
    (BitWord.instruction (execution := model) (clearBitOp flag)) environment
    (BitWord.instructionStep (execution := model) (clearBitOp found))
    (BitWord.instructionStep (execution := model) (clearBitOp flag))
    (fun _ _ _ initial => BitWord.bitWord_instruction_execute _ environment initial)
    (fun _ _ _ initial => BitWord.bitWord_instruction_execute _ environment initial) Reference state

lemma circuit_execute (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (circuit (model := model) capacity input tag found flag).execute
      environment Reference state =
      state.mapClassical (fun entry =>
        let result := circuitStep (model := model) capacity input tag found flag entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  exact Circuit.execute_sequenceStoreRecord
    (BitWord.instruction (execution := model) (clearWordOp tag))
    ((BitWord.instruction (execution := model) (clearBitOp found)).seq
      ((fold capacity input tag found flag (List.finRange (wordWidth capacity))).seq
        (cleanup found flag))) environment
    (BitWord.instructionStep (execution := model) (clearWordOp tag))
    (Circuit.sequenceStoreRecord
      (BitWord.instruction (execution := model) (clearBitOp found))
      ((fold capacity input tag found flag (List.finRange (wordWidth capacity))).seq
        (cleanup found flag))
      (BitWord.instructionStep (execution := model) (clearBitOp found))
      (Circuit.sequenceStoreRecord
        (fold capacity input tag found flag (List.finRange (wordWidth capacity)))
        (cleanup found flag)
        (foldStep (model := model) capacity input tag found flag
          (List.finRange (wordWidth capacity))) (cleanupStep (model := model) found flag)))
    (fun _ _ _ initial => BitWord.bitWord_instruction_execute _ environment initial)
    (fun reference _ _ initial => Circuit.execute_sequenceStoreRecord
      (BitWord.instruction (execution := model) (clearBitOp found))
      ((fold capacity input tag found flag (List.finRange (wordWidth capacity))).seq
        (cleanup found flag)) environment
      (BitWord.instructionStep (execution := model) (clearBitOp found))
      (Circuit.sequenceStoreRecord
        (fold capacity input tag found flag (List.finRange (wordWidth capacity)))
        (cleanup found flag)
        (foldStep (model := model) capacity input tag found flag
          (List.finRange (wordWidth capacity))) (cleanupStep (model := model) found flag))
      (fun _ _ _ incoming => BitWord.bitWord_instruction_execute _ environment incoming)
      (fun reference _ _ incoming => Circuit.execute_sequenceStoreRecord
        (fold (model := model) capacity input tag found flag (List.finRange (wordWidth capacity)))
        (cleanup found flag) environment
        (foldStep (model := model) capacity input tag found flag
          (List.finRange (wordWidth capacity))) (cleanupStep (model := model) found flag)
        (fun reference _ _ original =>
          fold_execute capacity input tag found flag _ environment reference original)
        (fun reference _ _ original => cleanup_execute found flag environment reference original)
        reference incoming) reference initial) Reference state

end

end QuantumAlg.ClassicalRoutines.BitWidth.Size
