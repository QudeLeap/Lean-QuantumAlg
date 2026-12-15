/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Retained.Execution
import all QuantumAlg.Core.Execution.Classical.Pushforward

/-! # Complete classical records after actual retained allocation -/

namespace QuantumAlg.Execution.RetainedCells

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- A deterministic tail consumes the allocated Store, retaining the allocation path,
service state, prior history, and complete quantum/reference state. -/
lemma allocate_seq_execute {model : ExecutionModel} (ctx : RuntimeCtx model.kind)
    (shapes : List CShape)
    (tail : Circuit model (context ctx shapes) (context ctx shapes))
    (environment : model.Environment)
    (step : Store (context ctx shapes) × model.HiddenState →
      (Store (context ctx shapes) × model.HiddenState) × tail.Path)
    (tailEquation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State (context ctx shapes) Reference (model.HiddenState × History)),
      tail.execute environment Reference state = state.mapClassical (fun entry =>
        let result := step (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    ((allocate (model := model) ctx shapes).seq tail).execute environment Reference state =
      Eq.mp
        (congrArg
          (fun register : Register =>
            ExecutionState
              (Store (context ctx shapes) ×
                (model.HiddenState ×
                  (History × ((allocate (model := model) ctx shapes).seq tail).Path)))
              (Register.prod register Reference))
          (context_register ctx shapes).symm)
        (state.mapClassical (fun entry =>
          let result := step (pushStore ctx shapes entry.1, entry.2.1)
          (result.1.1,
            (result.1.2,
              (entry.2.2, (allocatePath (model := model) ctx shapes, result.2)))))) := by
  rw [Circuit.execute_seq, tailEquation]
  dsimp only [State.mapHistory]
  rw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance)]
  rw [allocate_execute]
  rw [mapClassical_register_transport
    (R := ctx.register) (S := (context ctx shapes).register)
    (Reference := Reference) (h := (context_register ctx shapes).symm)
    (first := Classical.decEq _)]
  rw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance)]
  congr 1
  exact ExecutionState.executionState_mapClassical_congr _ rfl

end

end QuantumAlg.Execution.RetainedCells
