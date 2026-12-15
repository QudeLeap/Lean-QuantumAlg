/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.State.History.Selection
import all QuantumAlg.Core.Execution.Reference.Preparation
import all QuantumAlg.Core.Execution.State

/-!
# Complete history fibers through actual allocation and workspace release

A selected earlier history retains the entire quantum/reference density block.
Real storage allocation and release commute with that unnormalized selection;
no operation reads or rewrites the earlier history coordinate.
-/

namespace QuantumAlg.Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

namespace State

section ClassicalStorage

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {Reference : Register}
  {H D : Type} [Fintype H] [DecidableEq D]

/-- Retained storage is initialized in the same complete selected old-history fiber. -/
lemma selectHistory_retain (state : State ctx Reference H)
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys)
    (read : H → D) (selected : D) :
    (state.retain key shape fresh).selectHistory (fun record => read record.1) selected =
      (state.selectHistory read selected).retain key shape fresh := by
  dsimp only [retain, selectHistory]
  exact ExecutionState.mapClassical_selectClassical state
    (fun record => (record.1.pushRetained key shape fresh, (record.2, ())))
    (fun record => read record.2.1) selected

/-- Entering lexical storage preserves the complete selected history and density block. -/
lemma selectHistory_pushWorkspace (state : State ctx Reference H)
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys)
    (read : H → D) (selected : D) :
    (state.pushWorkspace key shape fresh).selectHistory read selected =
      (state.selectHistory read selected).pushWorkspace key shape fresh := by
  dsimp only [pushWorkspace, selectHistory]
  exact ExecutionState.mapClassical_selectClassical state
    (fun record => (record.1.pushWorkspace key shape fresh, record.2))
    (fun record => read record.2) selected

/-- Releasing lexical storage sums exactly the same selected complete density blocks. -/
lemma selectHistory_popWorkspace (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys)
    (state : State (ctx.addWorkspace key shape fresh) Reference H)
    (read : H → D) (selected : D) :
    (popWorkspace key shape fresh state).selectHistory read selected =
      popWorkspace key shape fresh (state.selectHistory read selected) := by
  dsimp only [popWorkspace, selectHistory]
  exact ExecutionState.mapClassical_selectClassical state
    (fun record => (Store.popWorkspace key shape fresh record.1, record.2))
    (fun record => read record.2) selected

end ClassicalStorage

end State

section QuantumPreparation

variable {ctx : RuntimeCtx .quantum} {Reference : Register} {count : Nat}
  {C D : Type} [Fintype C] [DecidableEq D]

/-- Selecting a complete old label retains exactly the same prepared joint matrix entries. -/
lemma selectClassical_prepareContext
    (state : ExecutionState C (Register.prod ctx.register Reference))
    (key : StorageKey) (layout : QuantumLayout count) (fresh : key ∉ ctx.keys)
    (disjoint : List.Disjoint layout.identities ctx.physicalIdx)
    (prepared : NormalizedVector layout.register) (read : C → D) (selected : D) :
    (prepareContext state key layout fresh disjoint prepared).selectClassical read selected =
      prepareContext (state.selectClassical read selected) key layout fresh disjoint prepared := by
  apply ExecutionState.ext
  intro label
  apply DensityOperator.ext
  ext row column
  obtain ⟨⟨newRow, oldRow⟩, rfl⟩ :=
    (prepareContextBasisEquiv ctx Reference key layout fresh disjoint).surjective row
  obtain ⟨⟨newColumn, oldColumn⟩, rfl⟩ :=
    (prepareContextBasisEquiv ctx Reference key layout fresh disjoint).surjective column
  simp only [ExecutionState.selectClassical_block, apply_ite DensityOperator.matrix,
    DensityOperator.zero_matrix, Matrix.ite_apply, Matrix.zero_apply]
  rw [prepareContext_joined_entry, prepareContext_joined_entry]
  simp only [ExecutionState.selectClassical_block, apply_ite DensityOperator.matrix,
    DensityOperator.zero_matrix, Matrix.ite_apply, Matrix.zero_apply]
  by_cases same : read label = selected
  · simp only [ite_eq_left same]
  · simp only [ite_eq_right same, mul_zero]

namespace State

variable {H : Type} [Fintype H]

/-- Actual fresh preparation and its unique path preserve every earlier-history fiber. -/
lemma selectHistory_prepare (state : State ctx Reference H)
    (key : StorageKey) (layout : QuantumLayout count) (fresh : key ∉ ctx.keys)
    (disjoint : List.Disjoint layout.identities ctx.physicalIdx)
    (preparation : BasisPreparation layout) (read : H → D) (selected : D) :
    (state.prepare key layout fresh disjoint preparation).selectHistory
        (fun record => read record.1) selected =
      (state.selectHistory read selected).prepare key layout fresh disjoint preparation := by
  dsimp only [prepare, selectHistory]
  rw [ExecutionState.mapClassical_selectClassical]
  dsimp only [Function.comp_def]
  rw [selectClassical_prepareContext]

end State

end QuantumPreparation

end

end QuantumAlg.Execution
