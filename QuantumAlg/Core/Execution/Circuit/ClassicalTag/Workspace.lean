/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.ClassicalTag
import all QuantumAlg.Core.Execution.Classical.Workspace

/-! # Diagonal slices of an arbitrary spectator through a classical workspace -/

namespace QuantumAlg.Circuit

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {Reference Tag : Register}
  {H : Type} [Fintype H]

private lemma remap_entry {C D : Type} [Fintype C] [Fintype D]
    {decision : DecidableEq D} {R : Register}
    (state : ExecutionState C R) (update : C → D) (d : D) (row col : R.Index) :
    ((@ExecutionState.mapClassical _ _ _ _ _ decision state update).block d).matrix row col =
      ∑ c, if update c = d then (state.block c).matrix row col else 0 := by
  let _ := decision
  simp only [ExecutionState.mapClassical_block_matrix, Matrix.sum_apply, Matrix.ite_apply,
    Matrix.zero_apply]

private lemma pushed_tag
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys)
    (state : State ctx (Tag.prod Reference) H) :
    State.decodeReferenceTag (state.pushWorkspace key shape fresh) =
      (State.decodeReferenceTag state).pushWorkspace key shape fresh := by
  apply ExecutionState.ext
  rintro ⟨store, history, tag⟩
  apply DensityOperator.ext
  ext row column
  rw [State.decodeReferenceTag_entry]
  dsimp only [State.pushWorkspace]
  erw [remap_entry, remap_entry]
  simp only [Fintype.sum_prod_type, Prod.mk.injEq]
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro oldHistory _
  by_cases found : original.pushWorkspace key shape fresh = store <;>
    by_cases same : oldHistory = history
  · simp only [found, same, eq_self, true_and, ite_true, Finset.sum_ite_eq', Finset.mem_univ]
    exact (State.decodeReferenceTag_entry state original history tag row column).symm
  all_goals simp [found, same]

private lemma popped_tag
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys)
    (state : State (ctx.addWorkspace key shape fresh) (Tag.prod Reference) H) :
    State.decodeReferenceTag (State.popWorkspace key shape fresh state) =
      State.popWorkspace key shape fresh (State.decodeReferenceTag state) := by
  apply ExecutionState.ext
  rintro ⟨store, history, tag⟩
  apply DensityOperator.ext
  ext row column
  rw [State.decodeReferenceTag_entry]
  dsimp only [State.popWorkspace]
  erw [remap_entry, remap_entry]
  simp only [Fintype.sum_prod_type, Prod.mk.injEq]
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro oldHistory _
  by_cases found : Store.popWorkspace key shape fresh original = store <;>
    by_cases same : oldHistory = history
  · simp only [found, same, eq_self, true_and, ite_true, Finset.sum_ite_eq', Finset.mem_univ]
    exact (State.decodeReferenceTag_entry state original history tag row column).symm
  all_goals simp [found, same]

private lemma pushed_oracle_tag
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys)
    {Hidden : Type} [Fintype Hidden]
    (state : State ctx (Tag.prod Reference) (Hidden × H)) :
    (State.decodeOracleTag state).pushWorkspace key shape fresh =
      State.decodeOracleTag (state.pushWorkspace key shape fresh) := by
  rw [State.decodeOracleTag, State.decodeOracleTag, pushed_tag]
  exact State.mapHistory_pushWorkspace _ _ _ _ _

private lemma popped_execution_tag
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys)
    {Hidden Path : Type} [Fintype Hidden] [Fintype Path]
    (state : State (ctx.addWorkspace key shape fresh) (Tag.prod Reference) (Hidden × (H × Path))) :
    State.popWorkspace key shape fresh (State.decodeExecutionTag state) =
      State.decodeExecutionTag (State.popWorkspace key shape fresh state) := by
  simp only [State.decodeExecutionTag, State.decodeOracleTag, popped_tag]
  rw [State.mapHistory_popWorkspace, State.mapHistory_popWorkspace]

end

end QuantumAlg.Circuit
