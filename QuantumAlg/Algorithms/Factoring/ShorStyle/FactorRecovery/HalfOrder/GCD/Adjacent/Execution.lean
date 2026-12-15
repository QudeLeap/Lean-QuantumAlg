/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.FactorRecovery.HalfOrder.GCD.Adjacent
import all QuantumAlg.Core.Execution.Classical.Workspace
import all QuantumAlg.Core.Execution.Classical.Composition.Control.Record

/-!
# Complete store execution of the actual adjacent-word instructions

These records track the genuine widening, adjacent arithmetic and selected
underflow arm. Each theorem follows the existing circuit interpreter on its
entire store-history block and quantum-reference register.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.FactorRecovery.NativeAdjacentWord

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel}
  {environment : model.Environment} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {width : Nat}

/-- Record the path and true update selected by the actual stored highest bit. -/
def trimStep (output : CWriteRef ctx (.unsignedWord (width + 1))) (store : Store ctx) :
    Store ctx × (trim (model := model) output).Path :=
  Circuit.ifBitStoreRecord (highBit output)
    (BitWord.instruction (execution := model) (clearOp output)) (.id ctx)
    (BitWord.instructionStep (execution := model) (clearOp output))
    (fun current => (current, ())) store

/-- Trimming changes the entire store only on an actual underflow. -/
lemma trimStep_store (output : CWriteRef ctx (.unsignedWord (width + 1))) (store : Store ctx) :
    (trimStep (model := model) output store).1 =
      if (store.read (highBit output)).toBool then store.applyOp (clearOp output) else store :=
  Circuit.ifBitStoreRecord_store _ _ _ _ _ _

/-- The two compile-time directions use their actual atomic or sequential paths. -/
def tailStep (output : CWriteRef ctx (.unsignedWord (width + 1))) :
    (successor : Bool) → Store ctx → Store ctx × (tail (model := model) successor output).Path
  | false, store =>
      let adjacent := BitWord.instructionStep (execution := model) (adjacentOp false output) store
      let next := trimStep (model := model) output adjacent.1
      (next.1, (adjacent.2, next.2))
  | true, store => BitWord.instructionStep (execution := model) (adjacentOp true output) store

/-- The actual complete adjacent-word record starts with its physical widening instruction. -/
def step (successor : Bool) (input : CInputRef ctx (.unsignedWord width))
    (output : CWriteRef ctx (.unsignedWord (width + 1))) (store : Store ctx) :
    Store ctx × (code (model := model) successor input output).Path :=
  let widened := BitWord.instructionStep (execution := model) (resizeOp input output) store
  let next := tailStep (model := model) output successor widened.1
  (next.1, (widened.2, next.2))

/-- The actual stored highest bit chooses the same complete store-reference execution. -/
lemma trim_execute (output : CWriteRef ctx (.unsignedWord (width + 1)))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (trim (model := model) output).execute environment Reference state =
      state.mapClassical (fun entry => ((trimStep (model := model) output entry.1).1,
        (entry.2.1, (entry.2.2, (trimStep (model := model) output entry.1).2)))) := by
  exact Circuit.execute_ifBitStoreRecord (highBit output)
    (BitWord.instruction (execution := model) (clearOp output)) (.id ctx) environment
    (BitWord.instructionStep (execution := model) (clearOp output)) (fun current => (current, ()))
    (fun reference {_} _ current =>
      (BitWord.bitWord_instruction_execute (environment := environment) (clearOp output)
        (Reference := reference) current).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl))
    (fun reference {_} _ current => by
      have idle := Circuit.execute_id_mapClassical (environment := environment)
        (allowAllocation := true) reference current
      exact idle.trans (ExecutionState.executionState_mapClassical_congr _ rfl)) Reference state

/-- Both actual adjacent tails preserve every original quantum-reference matrix block. -/
lemma tail_execute (successor : Bool) (output : CWriteRef ctx (.unsignedWord (width + 1)))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (tail (model := model) successor output).execute environment Reference state =
      state.mapClassical (fun entry => ((tailStep (model := model) output successor entry.1).1,
        (entry.2.1, (entry.2.2, (tailStep (model := model) output successor entry.1).2)))) := by
  cases successor
  · change ((BitWord.instruction (execution := model) (adjacentOp false output)).seq
      (trim (model := model) output)).execute environment Reference state = _
    simp only [Circuit.execute_seq,
      BitWord.bitWord_instruction_execute, trim_execute, State.mapHistory,
      ExecutionState.executionState_mapClassical_comp, Function.comp_def]
    congr 1
    exact Subsingleton.elim _ _
  · refine (BitWord.bitWord_instruction_execute
    (environment := environment) (adjacentOp true output) state).trans ?_
    exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- Actual widening and the selected native tail compose on the unchanged complete register. -/
lemma code_execute (successor : Bool) (input : CInputRef ctx (.unsignedWord width))
    (output : CWriteRef ctx (.unsignedWord (width + 1)))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (code (model := model) successor input output).execute environment Reference state =
      state.mapClassical (fun entry => ((step (model := model) successor input output entry.1).1,
        (entry.2.1, (entry.2.2, (step (model := model) successor input output entry.1).2)))) := by
  simp only [code, Circuit.execute_seq, BitWord.bitWord_instruction_execute, tail_execute,
    State.mapHistory, ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  congr 1
  exact Subsingleton.elim _ _

end

end QuantumAlg.Factoring.ShorStyle.Canonical.FactorRecovery.NativeAdjacentWord
