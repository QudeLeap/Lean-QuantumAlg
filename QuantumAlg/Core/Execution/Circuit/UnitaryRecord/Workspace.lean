/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Support
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Execution.State
import all QuantumAlg.Core.Execution.Classical.Workspace
import all QuantumAlg.Core.Execution.Classical.Workspace.Record
import all QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Core.Execution.Classical.Pushforward.Unitary
import all QuantumAlg.Core.Algorithm.ExecutionState
import all QuantumAlg.Core.Algorithm.ExecutionState.Map

/-!
# Supported actual records through one classical workspace

The body hypothesis is used only on states produced by the real workspace push.
The same actual body result is popped, including its complete path and service
state. Support is transported by the actual pushed Store; no endpoint condition
is used to replace the executed body or to construct a different circuit.
-/

namespace QuantumAlg.Circuit

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

open Execution

variable {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}

/-- The body reads its actual pushed Store and returns its actual record before the real pop. -/
lemma HasStoreUnitaryRecordOn.workspace
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys)
    (body : Circuit (.quantum gates oracles operations services)
      (ctx.addWorkspace key shape fresh) (ctx.addWorkspace key shape fresh))
    (record : Store (ctx.addWorkspace key shape fresh) →
      Store (ctx.addWorkspace key shape fresh) × body.Path)
    (operator : Store (ctx.addWorkspace key shape fresh) → UnitaryOperator ctx.register)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (allowed : Store ctx → Prop) (inside : Store (ctx.addWorkspace key shape fresh) → Prop)
    (actual : HasStoreUnitaryRecordOn inside body record operator environment)
    (enters : ∀ store, allowed store → inside (store.pushWorkspace key shape fresh)) :
    HasStoreUnitaryRecordOn allowed
      (Circuit.workspace (model := .quantum gates oracles operations services)
        ctx key shape fresh body)
      (workspaceStoreRecord (model := .quantum gates oracles operations services)
        key shape fresh body record)
      (fun store => operator (store.pushWorkspace key shape fresh)) environment := by
  intro Reference History historyFinite state supported
  let pushed := state.pushWorkspace key shape fresh
  have pushedEquation : pushed = state.mapClassical (fun entry =>
      (entry.1.pushWorkspace key shape fresh, entry.2)) :=
    (State.state_pushWorkspace_as_mapClassical key shape fresh Reference state).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)
  have insideSupported : ∀ entry, 0 < (pushed.block entry).mass → inside entry.1 := by
    intro result positive
    rw [pushedEquation] at positive
    obtain ⟨before, mapped, beforePositive⟩ :=
      (ExecutionState.mapClassical_block_mass_pos_iff state
        (fun entry => (entry.1.pushWorkspace key shape fresh, entry.2)) result).mp positive
    exact Eq.mp (congrArg inside (congrArg Prod.fst mapped))
      (enters before.1 (supported before beforePositive))
  have bodyEquation := actual Reference pushed insideSupported
  unfold ExecutesStoreUnitaryRecord at bodyEquation ⊢
  erw [execute_workspace, bodyEquation]
  dsimp only [pushed, State.popWorkspace, State.pushWorkspace]
  erw [ExecutionState.applyUnitary_mapClassical_instances (result := inferInstance)]
  erw [ExecutionState.executionState_mapClassical_comp_instances
      (R := Register.prod ctx.register Reference) (result := inferInstance),
    ExecutionState.executionState_mapClassical_comp_instances
      (R := Register.prod ctx.register Reference) (result := inferInstance)]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

end

end QuantumAlg.Circuit
