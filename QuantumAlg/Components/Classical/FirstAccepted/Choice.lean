/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Classical.FirstAccepted.Semantics
import all QuantumAlg.Components.Classical.FirstAccepted.Semantics
import all QuantumAlg.Core.Execution.Classical.Composition.Control.Record

/-!
# Exact execution of each selected first-accepted copy arm

The stored program has a fixed two-way instruction. A particular Boolean
selects the same copy or identity body on arbitrary incoming quantum states.
-/

namespace QuantumAlg.ClassicalRoutines.FirstAccepted

open Execution

noncomputable section

attribute [local instance] Classical.decEq

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width : Nat}

/-- Full caller store and dependent child path for a particular take-bit value. -/
public def copyChoiceStep (inputs : Inputs ctx width) (refs : Refs ctx width)
    (value : CShape.Value .bit) (store : Store ctx) : Store ctx ×
      (if value.toBool then copyBody (model := model) inputs refs
        else Circuit.id (model := model) ctx).Path :=
  match value with
  | .bit false => (store, ())
  | .bit true => copyStep (model := model) inputs refs store

/-- Every reference block retains the complete path of its selected copy or identity arm. -/
public lemma copyChoice_execute (inputs : Inputs ctx width) (refs : Refs ctx width)
    (value : CShape.Value .bit) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (if value.toBool then copyBody (model := model) inputs refs
      else Circuit.id (model := model) ctx).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := copyChoiceStep (model := model) inputs refs value entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  cases value with
  | bit b =>
    cases b
    · exact (Circuit.execute_id_mapClassical (environment := environment) Reference state).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl)
    · exact firstAccepted_copy_execute (environment := environment) inputs refs Reference state

/-- Reading the real latch gives the same final store as the fixed two-arm instruction. -/
public lemma conditionalStep_copyChoice_store (inputs : Inputs ctx width) (refs : Refs ctx width)
    (store : Store ctx) :
    (conditionalStep (model := model) inputs refs store).1 =
      (copyChoiceStep (model := model) inputs refs (store.read (cellRead refs.take)) store).1 := by
  unfold conditionalStep
  rw [Circuit.ifBitStoreRecord_store]
  cases store.read (cellRead refs.take) with
  | bit b => cases b <;> rfl

end

end QuantumAlg.ClassicalRoutines.FirstAccepted
