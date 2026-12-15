/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Prefix.GateRecord
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Prefix.Hadamard
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Bit
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Classical
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Parallel
import all QuantumAlg.Core.Execution.Context.OwnedLayoutView.Unitary

/-! # Exact selected native H history on the allocated physical partition -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution Gate.ClassicalMask

noncomputable section

variable {oracles : OracleModel} {width : Nat}

private def treePath :
    {ctx : RuntimeCtx .quantum} → (tree : Tree ctx) → Store ctx →
      (layerCode (oracles := oracles) (width := width) tree).Path
  | _, .empty _, _ => ()
  | _, .leaf (.bit input) wire qubit, store =>
      (prefixGateRecord (oracles := oracles) (width := width) input wire qubit Gate.HOp store).2
  | _, .leaf (.outcome input) _ _, store =>
      (Circuit.conditionalStoreRecord (fun current => decide ((current.read input).toFin = 1))
        (fun current => (current, ())) (fun current => (current, ())) store).2
  | _, @Tree.pair left right separate first second, store =>
      (treePath first ((ContextEmbedding.alongUnion left right separate).store store).1,
        treePath second ((ContextEmbedding.alongUnionRight left right separate).store store).1)

private def treeOperator (environment : oracles.Interpretation) :
    {ctx : RuntimeCtx .quantum} → Tree ctx → Store ctx → UnitaryOperator ctx.register
  | _, .empty _, _ => 1
  | ctx, .leaf input wire qubit, store =>
      if input.isSet store then
        (Gate.singleQubitAt ctx.quantumLayout oracles Gate.HOp wire qubit).matrix environment
      else 1
  | _, @Tree.pair left right separate first second, store =>
      let firstPlacement := ContextEmbedding.alongUnion left right separate
      let secondPlacement := ContextEmbedding.alongUnionRight left right separate
      secondPlacement.liftUnitary (treeOperator environment second
        (secondPlacement.store store).1) *
      firstPlacement.liftUnitary (treeOperator environment first (firstPlacement.store store).1)

private lemma execute_outcome_leaf {ctx : RuntimeCtx .quantum}
    (input : CInputRef ctx (.finite 2)) (wire : Fin ctx.systemCount)
    (qubit : (ctx.quantumLayout.wire wire).dimension = 2)
    (environment : (LayerModel oracles width).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (ClassicalOracleModel.empty.HiddenState × History)) :
    let leaf := Tree.leaf (.outcome input) wire qubit
    Circuit.ExecutesStoreUnitaryRecord (layerCode leaf)
      (fun store => (store, treePath leaf store)) (treeOperator environment.quantum leaf)
      environment Reference state := by
  let source := Gate.singleQubitAt ctx.quantumLayout oracles Gate.HOp wire qubit
  let active : Circuit (LayerModel oracles width) ctx ctx false :=
    .unitary (AlgorithmGate.Ratio.includeWord source)
  let idle := Circuit.id (model := LayerModel oracles width) (allowAllocation := false) ctx
  have runActive (Ref : Register) {H : Type} [Fintype H]
      (current : State ctx Ref (ClassicalOracleModel.empty.HiddenState × H)) :
      Circuit.ExecutesStoreUnitaryRecord active (fun store => (store, ()))
        (fun _ => source.matrix environment.quantum) environment Ref current := by
    unfold active Circuit.ExecutesStoreUnitaryRecord
    rw [Circuit.execute_unitary, AlgorithmGate.Ratio.includeWord_matrix]
    exact ExecutionState.executionState_mapClassical_congr _ rfl
  have runIdle (Ref : Register) {H : Type} [Fintype H]
      (current : State ctx Ref (ClassicalOracleModel.empty.HiddenState × H)) :
      Circuit.ExecutesStoreUnitaryRecord idle (fun store => (store, ())) (fun _ => 1)
        environment Ref current :=
    Circuit.HasStoreUnitaryRecordOn.of_classical (fun _ => True) idle
      (fun store => (store, ())) environment
      (fun r {_} _ st => (Circuit.execute_id_mapClassical (allowAllocation := false)
        environment r st).trans (ExecutionState.executionState_mapClassical_congr _ rfl))
      Ref current (fun _ _ => trivial)
  have actual := Circuit.execute_ifOutcomeStoreUnitaryRecord active idle
    (fun store => (store, ())) (fun store => (store, ()))
    (fun _ => source.matrix environment.quantum) (fun _ => 1) environment
    input 1 runActive runIdle Reference state
  dsimp only [Circuit.ExecutesStoreUnitaryRecord, layerCode, treeOperator, treePath, Selector.isSet]
  unfold Circuit.ExecutesStoreUnitaryRecord at actual
  refine actual.trans ?_
  apply ExecutionState.executionState_mapClassical_congr
  funext entry
  dsimp only
  have kept : (Circuit.conditionalStoreRecord
      (fun current : Store ctx => decide ((current.read input).toFin = 1))
      (fun current => (current, ())) (fun current => (current, ())) entry.1).1 = entry.1 := by
    unfold Circuit.conditionalStoreRecord
    split <;> rfl
  rw [kept]

private lemma tree_execute {ctx : RuntimeCtx .quantum} (tree : Tree ctx)
    (environment : (LayerModel oracles width).Environment) :
    ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (ClassicalOracleModel.empty.HiddenState × History)),
      Circuit.ExecutesStoreUnitaryRecord (layerCode tree)
        (fun store => (store, treePath tree store)) (treeOperator environment.quantum tree)
        environment Reference state := by
  induction tree with
  | empty ctx =>
    intro Reference History finite state
    let idle := Circuit.id (model := LayerModel oracles width) (allowAllocation := false) ctx
    exact Circuit.HasStoreUnitaryRecordOn.of_classical (fun _ => True) idle
      (fun store => (store, ())) environment
      (fun r {_} _ st => (Circuit.execute_id_mapClassical (allowAllocation := false)
        environment r st).trans (ExecutionState.executionState_mapClassical_congr _ rfl))
      Reference state (fun _ _ => trivial)
  | leaf selected wire qubit =>
    intro Reference History finite state
    cases selected with
    | bit input =>
      have actual := prefixGate_executeStoreUnitaryRecord input wire qubit Gate.HOp environment
        Reference state
      unfold Circuit.ExecutesStoreUnitaryRecord at actual ⊢
      refine actual.trans ?_
      apply ExecutionState.executionState_mapClassical_congr
      funext entry
      have kept (store : Store _) :
          (prefixGateRecord (oracles := oracles) (width := width)
            input wire qubit Gate.HOp store).1 = store := by
        unfold prefixGateRecord
        rw [Circuit.ifBitStoreRecord_store, ite_self]
      dsimp only [treePath]
      rw [kept]
      rfl
    | outcome input =>
      exact execute_outcome_leaf input wire qubit environment Reference state
  | pair separate first second firstActual secondActual =>
    intro Reference History finite state
    have actual := Circuit.execute_parallelStoreUnitaryRecord (allocation := false)
      ClassicalOracleModel.ServiceJoin.emptyJoin separate (layerCode first) (layerCode second)
      (treePath first) (treePath second) (treeOperator environment.quantum first)
      (treeOperator environment.quantum second) environment firstActual secondActual Reference state
    unfold Circuit.ExecutesStoreUnitaryRecord at actual ⊢
    refine actual.trans ?_
    exact @ExecutionState.executionState_mapClassical_congr _ _ _ _ _ _ _ _ _ _ rfl

section ScopedLayer

variable {ctx : RuntimeCtx .quantum} {count : Nat} (layer : PrefixHadamards ctx count)

local notation "m" => LayerModel oracles width
local notation "target" => PrefixHadamards.target layer
local notation "cells" => PrefixHadamards.cells layer
local notation "distinct" => PrefixHadamards.distinct layer
local notation "scopedTree" => allocatedTree target cells distinct
local notation "native" => layerCode (oracles := oracles) (width := width) scopedTree

private def treeContext {ctx : RuntimeCtx .quantum} (_ : Tree ctx) : RuntimeCtx .quantum := ctx

private def layerPlacement :
    ContextEmbedding (treeContext scopedTree) layer.target.slicedContext :=
  ContextEmbedding.alongPermutation (allocatedPartition_covers target cells distinct)

local notation "placement" => layerPlacement layer

private def scopedBody :
    Circuit m layer.target.slicedContext layer.target.slicedContext false :=
  .embed placement native

private def scopedPath (store : Store layer.target.slicedContext) :
    (scopedBody (oracles := oracles) (width := width) layer).Path :=
  let actual := (placement).store store
  treePath scopedTree actual.1

private def scopedOperator (environment : oracles.Interpretation)
    (store : Store layer.target.slicedContext) :
    UnitaryOperator layer.target.slicedContext.register :=
  let actual := (placement).store store
  (placement).liftUnitary (treeOperator environment scopedTree actual.1)

private lemma scoped_execute (environment : (m).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State layer.target.slicedContext Reference
      (ClassicalOracleModel.empty.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord (scopedBody layer)
      (fun store => (store, scopedPath layer store)) (scopedOperator layer environment.quantum)
      environment Reference state := by
  unfold Circuit.ExecutesStoreUnitaryRecord scopedBody scopedPath scopedOperator
  have actual := ContextEmbedding.storeUnitary_record_execute (model := m) (allocation := false)
    placement native (fun store => (store, treePath scopedTree store))
    (treeOperator environment.quantum scopedTree) environment (tree_execute scopedTree environment)
    Reference state
  refine actual.trans ?_
  apply ExecutionState.executionState_mapClassical_congr
  funext entry
  dsimp only
  rw [show (placement).store.symm ((placement).store entry.1) = entry.1 from
    (placement).store.symm_apply_apply entry.1]

/-- Retain the same actual H paths while restoring the original complete grouping. -/
def PrefixHadamards.record (store : Store ctx) :
    Store ctx × (layer.circuit (oracles := oracles) (width := width)).Path :=
  (store, scopedPath (oracles := oracles) (width := width) layer
    (layer.target.sliceView.store store))

/-- The same H action on every selected physical wire, in original caller coordinates. -/
def PrefixHadamards.operator (environment : oracles.Interpretation) (store : Store ctx) :
    UnitaryOperator ctx.register :=
  layer.target.sliceView.liftUnitary (scopedOperator layer environment
    (layer.target.sliceView.store store))

/-- The actual parallel low-H word preserves every prior Store and Reference block. -/
lemma PrefixHadamards.executeStoreUnitaryRecord (environment : (m).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (ClassicalOracleModel.empty.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord layer.circuit layer.record
      (layer.operator environment.quantum) environment Reference state := by
  have actual := layer.target.sliceView.storeUnitary_record_execute (allowAllocation := false)
    (scopedBody layer) (fun store => (store, scopedPath layer store))
    (scopedOperator layer environment.quantum) environment (scoped_execute layer environment)
    Reference state
  unfold Circuit.ExecutesStoreUnitaryRecord PrefixHadamards.circuit
    PrefixHadamards.record PrefixHadamards.operator
  refine actual.trans ?_
  apply ExecutionState.executionState_mapClassical_congr
  funext entry
  dsimp only
  rw [layer.target.sliceView.store.symm_apply_apply]
  rfl

end ScopedLayer

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
