/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Algorithm.ExecutionState.Map
import all QuantumAlg.Core.Execution.Circuit.History
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Record
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Execution.State.History

/-! # Compose actual circuits after forgetting only each newly generated path -/

namespace QuantumAlg.Circuit

open Execution

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {model : ExecutionModel} {pre middle post : RuntimeCtx model.kind} {allows : Bool}
  (environment : model.Environment) (reference : Register)
  {History : Type} [Fintype History]

/-- Keep the incoming history, complete Store, service state and external reference. -/
def executeForgettingPath (body : Circuit model pre post allows)
    (state : State pre reference (model.HiddenState × History)) :
    State post reference (model.HiddenState × History) :=
  (body.execute environment reference state).mapHistory (fun history => (history.1, history.2.1))

/-- Forget a normalized outcome after checking the entire recorded execution. -/
lemma executeForgettingPath_of_recorded {Outcome : Type} [Fintype Outcome]
    (body : Circuit model pre post allows)
    (state : State pre reference (model.HiddenState × History))
    (record : body.Path → Outcome)
    (original : State post reference (model.HiddenState × (History × Outcome)))
    (same : ((body.execute environment reference state).mapHistory
      (fun entry => (entry.1, (entry.2.1, record entry.2.2)))) = original) :
    executeForgettingPath environment reference body state =
      original.mapHistory (fun entry => (entry.1, entry.2.1)) := by
  rw [← same]
  simp only [executeForgettingPath, State.mapHistory_comp, Function.comp_def]

private lemma executeForgettingPath_seq (first : Circuit model pre middle allows)
    (second : Circuit model middle post allows)
    (state : State pre reference (model.HiddenState × History)) :
    executeForgettingPath environment reference (first.seq second) state =
      executeForgettingPath environment reference second
        (executeForgettingPath environment reference first state) := by
  simp only [executeForgettingPath, execute_seq, execute_mapHistory, State.mapHistory_comp,
    Function.comp_def]

private lemma executeForgettingPath_id
    (state : State middle reference (model.HiddenState × History)) :
    executeForgettingPath environment reference (Circuit.id (allowAllocation := allows) middle)
      state = state := by
  rw [executeForgettingPath, execute_id]
  dsimp only [State.mapHistory]
  rw [ExecutionState.executionState_mapClassical_comp_instances (result := Classical.decEq _)]
  refine Eq.trans ?_ (ExecutionState.mapClassical_id state)
  exact ExecutionState.executionState_mapClassical_congr_decision state _ _root_.id (fun _ => rfl)
    _ _

/-- Two resident invocations use precisely their predecessor's complete projected state. -/
lemma executeForgettingPath_first_then_two (first : Circuit model pre middle allows)
    (attempt : Circuit model middle middle allows) (finish : Circuit model middle post allows)
    (state : State pre reference (model.HiddenState × History)) :
    executeForgettingPath environment reference
      ((first.seq (Circuit.forRange 2 (fun _ => attempt))).seq finish) state =
      executeForgettingPath environment reference finish
        (executeForgettingPath environment reference attempt
          (executeForgettingPath environment reference attempt
            (executeForgettingPath environment reference first state))) := by
  change executeForgettingPath environment reference
    ((first.seq (attempt.seq (attempt.seq (.id middle)))).seq finish) state = _
  simp only [executeForgettingPath_seq, executeForgettingPath_id]

end

end QuantumAlg.Circuit
