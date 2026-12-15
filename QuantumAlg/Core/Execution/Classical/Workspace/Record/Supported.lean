/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Workspace.Record.Unitary
import all QuantumAlg.Core.Execution.Classical.Workspace.Positive
import all QuantumAlg.Core.Execution.State
import all QuantumAlg.Core.Algorithm.ExecutionState.Map
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Support
import all QuantumAlg.Core.Execution.Interpret.Laws

/-!
# Supported store and unitary records through lexical workspace

The scope's push must preserve the actual admitted Store predicate. Its pop
uses the body's actual recorded final Store and retains the real path.
-/

namespace QuantumAlg.Circuit

open Execution

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

private lemma positive_workspace_origin {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference History)
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys)
    (returned : Store (ctx.addWorkspace key shape fresh) × History)
    (positive : 0 < ((state.pushWorkspace key shape fresh).block returned).mass) :
    ∃ original : Store ctx × History,
      (original.1.pushWorkspace key shape fresh, original.2) = returned ∧
        0 < (state.block original).mass := by
  unfold State.pushWorkspace at positive
  exact (ExecutionState.mapClassical_block_mass_pos_iff _ _ _).mp positive

variable {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}

/-- A workspace body can use the exact source operator on its actual supported stores. -/
lemma HasStoreUnitaryRecordOn.workspace
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys)
    (body : Circuit (.quantum gates oracles operations services)
      (ctx.addWorkspace key shape fresh) (ctx.addWorkspace key shape fresh))
    (allowed : Store ctx → Prop)
    (innerAllowed : Store (ctx.addWorkspace key shape fresh) → Prop)
    (record : Store (ctx.addWorkspace key shape fresh) →
      Store (ctx.addWorkspace key shape fresh) × body.Path)
    (operator : Store (ctx.addWorkspace key shape fresh) → UnitaryOperator ctx.register)
    (actual : HasStoreUnitaryRecordOn innerAllowed body record operator environment)
    (admitted : ∀ store, allowed store →
      innerAllowed (store.pushWorkspace key shape fresh)) :
    HasStoreUnitaryRecordOn allowed
      (Circuit.workspace (model := .quantum gates oracles operations services)
        ctx key shape fresh body)
      (workspaceStoreRecord key shape fresh body record)
      (fun store => operator (store.pushWorkspace key shape fresh)) environment := by
  intro reference history _ state supported
  have innerSupported (entry) :
      0 < ((state.pushWorkspace key shape fresh).block entry).mass → innerAllowed entry.1 := by
    intro positive
    obtain ⟨original, same, before⟩ :=
      positive_workspace_origin state key shape fresh entry positive
    rw [← same]
    exact admitted original.1 (supported original before)
  have equation := actual reference (state.pushWorkspace key shape fresh) innerSupported
  unfold ExecutesStoreUnitaryRecord at equation ⊢
  erw [execute_workspace, equation]
  dsimp only [State.popWorkspace, State.pushWorkspace]
  erw [ExecutionState.applyUnitary_mapClassical_instances (result := inferInstance)]
  erw [ExecutionState.executionState_mapClassical_comp_instances
      (R := Register.prod ctx.register reference) (result := inferInstance),
    ExecutionState.executionState_mapClassical_comp_instances
      (R := Register.prod ctx.register reference) (result := inferInstance)]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

end

end QuantumAlg.Circuit
