/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Classical
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Parallel
import all QuantumAlg.Core.Execution.Classical.Composition
import all QuantumAlg.Core.Execution.Context.Embedding.Unitary
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Execution.Time

/-! # Keep the ambient group service live during a service-free quantum stage -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

variable {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
  {ctx : RuntimeCtx .quantum} (services : ClassicalOracleModel)
  (child : Circuit (.quantum gates oracles operations) ctx ctx false)

private abbrev emptyCtx : RuntimeCtx .quantum := RuntimeCtx.empty

private lemma separateEmpty (ctx : RuntimeCtx .quantum) :
    RuntimeCtx.StorageDisjoint ctx emptyCtx := by
  constructor <;>
    simp [RuntimeCtx.KeysDisjoint, RuntimeCtx.PhysicallyDisjoint,
      RuntimeCtx.keys, RuntimeCtx.physicalIdx, RuntimeCtx.quantumWires]

local notation "union" => ctx.disjointUnion emptyCtx (separateEmpty ctx)
local notation "grant" => ClassicalOracleModel.ServiceJoin.leftEmpty services
local notation "idle" => Circuit.id
  (model := ExecutionModel.quantum gates oracles operations services)
  (allowAllocation := false) emptyCtx

private def removeEmpty (ctx : RuntimeCtx .quantum) :
    ContextEmbedding (ctx.disjointUnion emptyCtx (separateEmpty ctx)) ctx :=
  ContextEmbedding.alongPermutation (by
    change (ctx.entries ++ []).Perm ctx.entries
    rw [List.append_nil])

private def servicePair :
    Circuit (.quantum gates oracles operations services) union union false :=
  .parallelQuantum grant (separateEmpty ctx) child idle

/-- Run the exact child and retain the original group state in the idle service. -/
def keepService {allowAllocation : Bool} :
    Circuit (.quantum gates oracles operations services) ctx ctx allowAllocation :=
  .embed (removeEmpty ctx) (servicePair services child)

variable (record : Store ctx → Store ctx × child.Path)
  (operator : Store ctx → UnitaryOperator ctx.register)

private def servicePairRecord (store : Store union) :
    Store union × (servicePair services child).Path :=
  Circuit.parallelStoreRecord (separateEmpty ctx) child idle record (fun store => (store, ()))
    store

private def servicePairOperator (store : Store union) :
    UnitaryOperator (union).register :=
  Circuit.parallelStoreOperator (separateEmpty ctx) child operator (fun _ => 1) record store

/-- The native history includes the actual child and the one idle branch path. -/
def keepServiceRecord (store : Store ctx) :
    Store ctx × (keepService (allowAllocation := false) services child).Path :=
  let placement := removeEmpty ctx
  let pieces := placement.store store
  let next := servicePairRecord services child record pieces.1
  (placement.store.symm (next.1, pieces.2), next.2)

/-- Apply the exact physical operator of the existing service-free instruction. -/
def keepServiceOperator (store : Store ctx) : UnitaryOperator ctx.register :=
  let placement := removeEmpty ctx
  placement.liftUnitary (servicePairOperator child record operator (placement.store
    store).1)

variable (environment : (ExecutionModel.quantum gates oracles operations services).Environment)

lemma keepService_actual
    (actual : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (ClassicalOracleModel.empty.HiddenState × History)),
      Circuit.ExecutesStoreUnitaryRecord child record operator ⟨environment.quantum, ()⟩
        Reference state)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord
      (keepService (allowAllocation := false) services child)
      (keepServiceRecord services child record) (keepServiceOperator child record
        operator) environment Reference state := by
  have idleActual (Ref : Register) {H : Type} [Fintype H]
      (input : State emptyCtx Ref (services.HiddenState × H)) :
      Circuit.ExecutesStoreUnitaryRecord idle (fun store => (store, ())) (fun _ => 1)
        ⟨environment.quantum, environment.classical⟩ Ref input := by
    have identity := Circuit.HasStoreUnitaryRecordOn.of_classical
      (fun _ => True) idle (fun store => (store, ())) environment
      (by
        intro Ref H finite input
        exact (Circuit.execute_id_mapClassical environment Ref input).trans
          (ExecutionState.executionState_mapClassical_congr _ rfl))
    exact identity Ref input (fun _ _ => trivial)
  have paired := Circuit.execute_parallelStoreUnitaryRecord_updates (allocation := false)
    grant (separateEmpty ctx) child idle operator (fun _ => 1) environment record
    (fun store => (store, ())) actual idleActual
  unfold Circuit.ExecutesStoreUnitaryRecord keepService keepServiceRecord keepServiceOperator
  have placed := ContextEmbedding.storeUnitary_record_execute (allocation := false)
    (removeEmpty ctx) (servicePair services child) (servicePairRecord services child record)
    (servicePairOperator child record operator) environment paired Reference state
  refine placed.trans ?_
  exact @ExecutionState.executionState_mapClassical_congr _ _ _ _ _ _ _ _ _ _ rfl

lemma keepService_quantumTime {allowAllocation : Bool}
    (path : (keepService (allowAllocation := allowAllocation) services child).Path) :
    (keepService (allowAllocation := allowAllocation) services child).quantumTime path =
      child.quantumTime path.1 := by
  exact (Circuit.quantumTime_embed (allowAllocation := allowAllocation)
    (removeEmpty ctx) (servicePair services child) path).trans
      ((Circuit.quantumTime_parallelQuantum (allowAllocation := false) grant (separateEmpty ctx)
        child idle path.1 path.2).trans (Nat.max_zero _))

/-- The empty context adds no event and the original grant preserves all shared coordinates. -/
lemma keepService_eventTrace {allowAllocation : Bool}
    (path : (keepService (allowAllocation := allowAllocation) services child).Path) :
    (keepService (allowAllocation := allowAllocation) services child).eventTrace path =
      (child.eventTrace path.1).map (Resource.Event.serviceQuantumLeft grant gates oracles
        operations) := by
  change _ ++ [] = _
  exact List.append_nil _

/-- The idle ambient service emits no query, and the actual child has an empty service grant. -/
lemma keepService_classicalQuery_zero {allowAllocation : Bool} (target : services.Coordinate)
    (path : (keepService (allowAllocation := allowAllocation) services child).Path) :
    ResourcePool.count
      (.classicalQuery (model := .quantum gates oracles operations services) target)
      ((keepService (allowAllocation := allowAllocation) services child).resourcePool path) =
      0 := by
  rw [Circuit.resourcePool, keepService_eventTrace, ResourcePool.count_ofList]
  apply List.count_eq_zero_of_not_mem
  intro member
  obtain ⟨event, _, identified⟩ := List.mem_map.mp member
  cases event <;> first | (cases ‹Empty›) | (cases identified)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
