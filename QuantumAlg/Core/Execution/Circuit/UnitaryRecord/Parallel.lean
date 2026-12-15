/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord
import all QuantumAlg.Core.Execution.Classical.Composition.Unitary
import all QuantumAlg.Core.Execution.Composition.Laws
import all QuantumAlg.Core.Execution.Composition.Parallel
import all QuantumAlg.Core.Execution.Context.Embedding.Unitary
import all QuantumAlg.Core.Execution.Classical.Pushforward

/-! # Exact paired records of unitary children in the actual parallel circuit -/

namespace QuantumAlg.Circuit

open Execution

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

variable {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
    {leftService rightService parentService : ClassicalOracleModel}
    {left right : RuntimeCtx .quantum} {allocation : Bool}
    (join : ClassicalOracleModel.ServiceJoin leftService rightService parentService)
    (separate : RuntimeCtx.StorageDisjoint left right)
    (first : Circuit (.quantum gates oracles operations leftService) left left false)
    (second : Circuit (.quantum gates oracles operations rightService) right right false)
    (firstPath : Store left → first.Path) (secondPath : Store right → second.Path)
    (firstOperator : Store left → UnitaryOperator left.register)
    (secondOperator : Store right → UnitaryOperator right.register)
    (environment : (ExecutionModel.quantum gates oracles operations parentService).Environment)

local notation "leftPlacement" => ContextEmbedding.alongUnion left right separate
local notation "rightPlacement" => ContextEmbedding.alongUnionRight left right separate

section StoreUpdates

variable (firstRecord : Store left → Store left × first.Path)
    (secondRecord : Store right → Store right × second.Path)

/-- The paired certificate retains both real child writes and complete native paths. -/
def parallelStoreRecord (store : Store (left.disjointUnion right separate)) :
    Store (left.disjointUnion right separate) × (first.Path × second.Path) :=
  let entryLeft := (leftPlacement).store store
  let resultLeft := firstRecord entryLeft.1
  let afterLeft := (leftPlacement).store.symm (resultLeft.1, entryLeft.2)
  let entryRight := (rightPlacement).store afterLeft
  let resultRight := secondRecord entryRight.1
  ((rightPlacement).store.symm (resultRight.1, entryRight.2), (resultLeft.2, resultRight.2))

/-- The physical paired operator uses each child's actual local Store. -/
def parallelStoreOperator (store : Store (left.disjointUnion right separate)) :
    UnitaryOperator (left.disjointUnion right separate).register :=
  let entryLeft := (leftPlacement).store store
  let afterLeft := (leftPlacement).store.symm ((firstRecord entryLeft.1).1, entryLeft.2)
  let entryRight := (rightPlacement).store afterLeft
  (rightPlacement).liftUnitary (secondOperator entryRight.1) *
    (leftPlacement).liftUnitary (firstOperator entryLeft.1)

/-- The actual parallel node preserves all blocks while retaining both independent Store writes. -/
lemma execute_parallelStoreUnitaryRecord_updates
    (firstEquation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State left Reference (leftService.HiddenState × History)),
      ExecutesStoreUnitaryRecord first firstRecord firstOperator
        ⟨environment.quantum, join.interpretationLeft environment.classical⟩ Reference state)
    (secondEquation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State right Reference (rightService.HiddenState × History)),
      ExecutesStoreUnitaryRecord second secondRecord secondOperator
        ⟨environment.quantum, join.interpretationRight environment.classical⟩ Reference state)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (left.disjointUnion right separate) Reference
      (parentService.HiddenState × History)) :
    ExecutesStoreUnitaryRecord (.parallelQuantum (allowAllocation := allocation)
      join separate first second)
      (parallelStoreRecord separate first second firstRecord secondRecord)
      (parallelStoreOperator separate first firstOperator secondOperator firstRecord)
      environment Reference state := by
  unfold ExecutesStoreUnitaryRecord
  rw [circuit_execute_parallelQuantum]
  dsimp only
  rw [ContextEmbedding.storeUnitary_record_execute leftPlacement first
    firstRecord firstOperator _ firstEquation Reference _,
    ContextEmbedding.storeUnitary_record_execute rightPlacement second
      secondRecord secondOperator _ secondEquation Reference _]
  simp only [serviceInputLeft, serviceOutputLeft, serviceInputRight, serviceOutputRight,
    ExecutionState.applyUnitary_mapClassical, ExecutionState.executionState_applyUnitary_comp,
    ExecutionState.executionState_mapClassical_comp, Function.comp_def,
    Equiv.prodCongr_apply, reference_product]
  let applied := state.applyUnitary (fun entry => UnitaryOperator.prodTensor
    (parallelStoreOperator separate first firstOperator secondOperator firstRecord entry.1)
    (1 : UnitaryOperator Reference))
  refine @ExecutionState.executionState_mapClassical_congr _ _ _ _ _ _ _ applied _ _ ?_
  funext entry
  simp [parallelStoreRecord, serviceResultRight, serviceResultLeft, serviceHistoryLeft,
    serviceHistoryRight]

end StoreUpdates

private lemma unchangedEmbeddedStore {localCtx caller : RuntimeCtx .quantum}
    (placement : ContextEmbedding localCtx caller) (store : Store caller) :
    placement.store.symm ((placement.store store).1, (placement.store store).2) = store :=
  placement.store.symm_apply_apply store

/-- The original parallel interpretation retains both actual path labels and every joint block. -/
lemma execute_parallelStoreUnitaryRecord
    (firstEquation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State left Reference (leftService.HiddenState × History)),
      ExecutesStoreUnitaryRecord first (fun store => (store, firstPath store))
        firstOperator ⟨environment.quantum, join.interpretationLeft environment.classical⟩
          Reference state)
    (secondEquation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State right Reference (rightService.HiddenState × History)),
      ExecutesStoreUnitaryRecord second (fun store => (store, secondPath store))
        secondOperator ⟨environment.quantum, join.interpretationRight environment.classical⟩
          Reference state)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (left.disjointUnion right separate) Reference
      (parentService.HiddenState × History)) :
    ExecutesStoreUnitaryRecord (.parallelQuantum (allowAllocation := allocation)
      join separate first second) (fun store =>
        (store, (firstPath ((leftPlacement).store store).1,
          secondPath ((rightPlacement).store store).1)))
      (fun store => (rightPlacement).liftUnitary (secondOperator ((rightPlacement).store store).1) *
        (leftPlacement).liftUnitary (firstOperator ((leftPlacement).store store).1))
      environment Reference state := by
  have actual := execute_parallelStoreUnitaryRecord_updates (allocation := allocation) join
    separate first second firstOperator secondOperator environment
    (fun store => (store, firstPath store)) (fun store => (store, secondPath store))
    firstEquation secondEquation Reference state
  unfold ExecutesStoreUnitaryRecord at actual ⊢
  simp only [parallelStoreRecord, parallelStoreOperator, unchangedEmbeddedStore] at actual
  refine actual.trans ?_
  exact @ExecutionState.executionState_mapClassical_congr _ _ _ _ _ _ _ _ _ _ rfl

end

end QuantumAlg.Circuit
