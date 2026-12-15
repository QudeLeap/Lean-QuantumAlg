/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.SuperdenseCoding.Conditional.Partition
import all QuantumAlg.Components.Gates.ClassicalMask.Native.Execution
import all QuantumAlg.Components.Gates.ClassicalMask.Outcome.Role.Scope

/-! # Exact retained records of fixed native controls on supplied wires -/

namespace QuantumAlg.SuperdenseCoding.Execution

noncomputable section

open QuantumAlg.Execution Gate.ClassicalMask

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {original viewed : RuntimeCtx .quantum}
  (view : QuantumLayoutView original viewed)
  (leaves : List Leaf) (frame : RuntimeCtx .quantum)
  (covers : (partitionEntries leaves frame).Perm viewed.entries)
  (gate : UnitaryOperator (Qubits 1))

private abbrev partitionTreeForView := treeFromPartition leaves frame covers

private def partitionTreeCtx {localCtx : RuntimeCtx .quantum} (_ : Tree localCtx) :=
  localCtx

private def partitionPlacement :
    ContextEmbedding (partitionTreeCtx (partitionTreeForView leaves frame covers)) viewed :=
  ContextEmbedding.alongPermutation covers

private def partitionBody : Circuit controlledModel viewed viewed false :=
  .embed (partitionPlacement leaves frame covers)
    ((partitionTreeForView leaves frame covers).nativeCode gate .empty BitWord.model .empty)

private def partitionViewedOperator (environment : controlledModel.Environment)
    (store : Store viewed) : UnitaryOperator viewed.register :=
  let placement := partitionPlacement leaves frame covers
  Tree.liftSelectedOperator placement
    (Tree.nativeSelectedOperator gate environment.quantum
      (partitionTreeForView leaves frame covers) (placement.store store).1)

private def partitionViewedPath (store : Store viewed) :
    (partitionBody leaves frame covers gate).Path :=
  Tree.nativeSelectedPath gate .empty BitWord.model (partitionTreeForView leaves frame covers)
    .empty ((partitionPlacement leaves frame covers).store store).1

private def partitionOperator (environment : controlledModel.Environment)
    (store : Store original) : UnitaryOperator original.register :=
  roleViewOperator view
    (partitionViewedOperator leaves frame covers gate environment (view.store store))

private def partitionPath (store : Store original) :
    (nativePartition view leaves frame covers gate).Path :=
  partitionViewedPath leaves frame covers gate (view.store store)

private lemma partitionBody_execute (environment : controlledModel.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State viewed Reference (ClassicalOracleModel.empty.HiddenState × History)) :
    (partitionBody leaves frame covers gate).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
          (partitionViewedOperator leaves frame covers gate environment entry.1)
          (1 : UnitaryOperator Reference)).mapClassical fun entry =>
        (entry.1, (entry.2.1, (entry.2.2, partitionViewedPath leaves frame covers gate entry.1))) :=
  Tree.embed_selected_record (partitionPlacement leaves frame covers)
    ((partitionTreeForView leaves frame covers).nativeCode gate .empty BitWord.model .empty)
    (Tree.nativeSelectedOperator gate environment.quantum
      (partitionTreeForView leaves frame covers))
    (Tree.nativeSelectedPath gate .empty BitWord.model (partitionTreeForView leaves frame covers)
      .empty)
    environment (Tree.nativeTree_execute_selected gate (partitionTreeForView leaves frame covers)
      .empty environment)
    Reference state

/-- The fixed arms keep the original Store, wire roles, Reference and chronological records. -/
private lemma nativePartition_execute (environment : controlledModel.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State original Reference (ClassicalOracleModel.empty.HiddenState × History)) :
    (nativePartition view leaves frame covers gate).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
          (partitionOperator view leaves frame covers gate environment entry.1)
          (1 : UnitaryOperator Reference)).mapClassical fun entry =>
        (entry.1, (entry.2.1, (entry.2.2,
          partitionPath view leaves frame covers gate entry.1))) := by
  refine (roleView_selected_record (allowAllocation := false) view
      (partitionBody leaves frame covers gate)
      (partitionViewedOperator leaves frame covers gate environment)
      (partitionViewedPath leaves frame covers gate) environment
      (partitionBody_execute leaves frame covers gate environment) Reference state).trans ?_
  exact ExecutionState.executionState_mapClassical_congr _ rfl

end

end QuantumAlg.SuperdenseCoding.Execution
