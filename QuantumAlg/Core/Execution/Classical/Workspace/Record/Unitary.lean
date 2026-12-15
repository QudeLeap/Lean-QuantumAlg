/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Workspace.Record
import QuantumAlg.Core.Execution.Classical.Pushforward.Unitary
import all QuantumAlg.Core.Execution.Classical.Workspace
import all QuantumAlg.Core.Algorithm.ExecutionState

/-!
# Store-selected unitaries through a classical workspace

The body's unitary is selected on the actual store after its workspace cell
has been pushed. The scope removes that cell from the store actually returned
by the body. The full external reference, persistent service state, incoming
history, body path and subnormalized quantum blocks remain in the equation.
-/

namespace QuantumAlg.Circuit

open Execution

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}

open scoped Classical in
/-- Select the unitary on the pushed store and pop the body's actual returned store. -/
lemma execute_workspaceStoreUnitaryRecord
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys)
    (body : Circuit (.quantum gates oracles operations services)
      (ctx.addWorkspace key shape fresh) (ctx.addWorkspace key shape fresh))
    (record : Store (ctx.addWorkspace key shape fresh) →
      Store (ctx.addWorkspace key shape fresh) × body.Path)
    (operator : Store (ctx.addWorkspace key shape fresh) → UnitaryOperator ctx.register)
    (equation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State (ctx.addWorkspace key shape fresh) Reference (services.HiddenState × History)),
      body.execute environment Reference state =
        (state.applyUnitary fun entry => UnitaryOperator.prodTensor (operator entry.1)
          (1 : UnitaryOperator Reference)).mapClassical fun entry =>
            let result := record entry.1
            (result.1, (entry.2.1, (entry.2.2, result.2))))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (Circuit.workspace (model := .quantum gates oracles operations services)
      ctx key shape fresh body).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (operator (entry.1.pushWorkspace key shape fresh))
        (1 : UnitaryOperator Reference)).mapClassical fun entry =>
          let result := workspaceStoreRecord
            (model := .quantum gates oracles operations services) key shape fresh
            body record entry.1
          (result.1, (entry.2.1, (entry.2.2, result.2))) := by
  erw [execute_workspace, equation]
  dsimp only [State.popWorkspace, State.pushWorkspace]
  erw [ExecutionState.applyUnitary_mapClassical_instances (result := inferInstance)]
  erw [ExecutionState.executionState_mapClassical_comp_instances
      (R := Register.prod ctx.register Reference) (result := inferInstance),
    ExecutionState.executionState_mapClassical_comp_instances
      (R := Register.prod ctx.register Reference) (result := inferInstance)]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

end

end QuantumAlg.Circuit
