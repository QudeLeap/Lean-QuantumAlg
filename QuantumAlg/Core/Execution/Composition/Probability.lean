/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Core.Execution.Probability

/-! # Actual circuit sequence Store-event mass and mathematical history reassociation. -/

namespace QuantumAlg.Circuit
open Execution
open scoped BigOperators
noncomputable section
local instance {A : Type} : DecidableEq A := Classical.decEq A

lemma execute_seq_store_event_mass {model : ExecutionModel}
    {pre middle post : RuntimeCtx model.kind} {allowAllocation : Bool}
    (first : Circuit model pre middle allowAllocation)
    (second : Circuit model middle post allowAllocation)
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State pre Reference (model.HiddenState × History))
    (event : Store post → Bool) :
    (∑ record, if event record.1 = true then
      (((first.seq second).execute environment Reference state).block record).mass else 0) =
    ∑ record, if event record.1 = true then
      ((second.execute environment Reference
        (first.execute environment Reference state)).block record).mass else 0 := by
  rw [Circuit.execute_seq]
  rw [← ExecutionState.mapClassical_block_mass, ← ExecutionState.mapClassical_block_mass]
  simp only [State.mapHistory,
    ExecutionState.executionState_mapClassical_comp_instances, Function.comp_def]

end
end QuantumAlg.Circuit
