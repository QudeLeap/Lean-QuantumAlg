/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned.Pair
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.Pair.Resources
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Service.Operator
import all QuantumAlg.Core.Execution.Circuit.OwnedLayoutView
import all QuantumAlg.Core.Algorithm.ExecutionState.Map

/-! # Paid two-bank path bounds survive the original service and physical view -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution OrderPreparation.Runtime

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

variable {outer viewed left right : RuntimeCtx .quantum}
    {width : Nat} {oracles : OracleModel} {separate : RuntimeCtx.StorageDisjoint left right}
    {first : Bank left width} {second : Bank right width}
    (view : OwnedLayoutView outer viewed) (placement : BankPlacement separate first second viewed)
    (borrowed : CInputRef viewed (.unsignedWord (width + 1))) (services : ClassicalOracleModel)

private lemma keepServiceRecord_first_path {gates : GateModel} {ore : OracleModel}
    {operations : ClassicalOpModel} {ctx : RuntimeCtx .quantum}
    (body : Circuit (.quantum gates ore operations) ctx ctx false)
    (update : Store ctx → Store ctx × body.Path) (source : Store ctx) :
    (keepServiceRecord services body update source).2.1 = (update source).2 := by
  change (update ((stayLeft ctx).store ((removeEmpty ctx).store source).1).1).2 = _
  exact congrArg (fun input => (update input).2) (service_original_store source)

private lemma preparePair_event_count (event : Resource.Event (BankModel width oracles))
    (path : (pairCode (oracles := oracles) view placement borrowed services).Path) :
    let grant := ClassicalOracleModel.ServiceJoin.leftEmpty services
    let lift := Resource.Event.serviceQuantumLeft grant
      (AlgorithmGate.Ratio.model 1 (width + 1)) oracles BitWord.model
    ResourcePool.count (lift event)
        ((pairCode (oracles := oracles) view placement borrowed services).resourcePool path) =
      ResourcePool.count event
        ((twoBankPreparation (oracles := oracles) placement borrowed).resourcePool path.1) := by
  let child := twoBankPreparation (oracles := oracles) placement borrowed
  let grant := ClassicalOracleModel.ServiceJoin.leftEmpty services
  let framed := keepService (allowAllocation := false) services child
  let gates := AlgorithmGate.Ratio.model 1 (width + 1)
  let lift := Resource.Event.serviceQuantumLeft grant gates oracles BitWord.model
  change ResourcePool.count (lift event) (ResourcePool.ofList (framed.eventTrace path)) = _
  have trace := keepService_eventTrace (allowAllocation := false) services child path
  refine (congrArg (fun charges => ResourcePool.count (lift event)
    (ResourcePool.ofList charges)) trace).trans ?_
  exact mapped_event_count lift
    (Resource.Event.event_serviceQuantumLeft_injective grant gates oracles BitWord.model)
    event (child.resourcePool path.1)

private lemma preparePair_gate_count (coordinate : AlgorithmGate.Coordinate)
    (path : (pairCode (oracles := oracles) view placement borrowed services).Path) :
    ResourcePool.count (.gate (model := PairModel width oracles services) coordinate)
        ((pairCode (oracles := oracles) view placement borrowed services).resourcePool path) =
      ResourcePool.count (.gate (model := BankModel width oracles) coordinate)
        ((twoBankPreparation (oracles := oracles) placement borrowed).resourcePool path.1) :=
  preparePair_event_count view placement borrowed services (.gate coordinate) path

private lemma preparePair_time
    (path : (pairCode (oracles := oracles) view placement borrowed services).Path) :
    (pairCode (oracles := oracles) view placement borrowed services).quantumTime path =
      (twoBankPreparation (oracles := oracles) placement borrowed).quantumTime path.1 := by
  let child := twoBankPreparation (oracles := oracles) placement borrowed
  change (keepService (allowAllocation := false) services child).quantumTime path = _
  exact keepService_quantumTime services child path

/-- The exact two-bank operator record produces every positive complete preparation path. -/
lemma preparePair_supported_path (environment : (PairModel width oracles services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State outer Reference (services.HiddenState × History))
    (outcome : Store outer × (services.HiddenState × (History ×
      (pairCode (oracles := oracles) view placement borrowed services).Path)))
    (supported : 0 <
      (((pairCode (oracles := oracles) view placement borrowed services).execute
        environment Reference state).block outcome).mass) :
    ∃ source : Store outer × (services.HiddenState × History),
      (pairRecord (oracles := oracles) view placement borrowed services source.1).2 =
        outcome.2.2.2 ∧ 0 < (state.block source).mass := by
  have actual := preparePair_executeRecord view placement borrowed services
    environment Reference state
  unfold Circuit.ExecutesStoreUnitaryRecord at actual
  rw [actual] at supported
  let acted := state.applyUnitary fun entry => UnitaryOperator.prodTensor
    (pairOperator view placement borrowed environment.quantum entry.1)
    (1 : UnitaryOperator Reference)
  obtain ⟨source, mapped, live⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff acted _ outcome).mp supported
  refine ⟨source, congrArg (fun entry => entry.2.2.2) mapped, ?_⟩
  simpa only [acted, ExecutionState.applyUnitary_block_mass] using live

/-- On the actual parallel record, the service and view preserve both gate counts and time. -/
lemma preparePair_record_resources {N : Nat} (positive : 0 < N) (within : N < 2 ^ (width + 1))
    (firstInputs : first.InputLayout) (secondInputs : second.InputLayout)
    (firstPrefix : first.PrefixLayout) (secondPrefix : second.PrefixLayout) (store : Store outer)
    (known : ((view.store store).read borrowed).toNat = N)
    (leftFresh : placement.leftOrder.key ∉ borrowed.storageKeys)
    (rightFresh : placement.rightOrder.key ∉ (readWord placement.leftOrder).storageKeys) :
    let code := pairCode (oracles := oracles) view placement borrowed services
    let path := (pairRecord (oracles := oracles) view placement borrowed services store).2
    let expansion := OrderExpansion.canonical N positive
    ResourcePool.count (.gate (model := PairModel width oracles services) .singleQubit)
      (code.resourcePool path) = 2 * OrderPreparation.singleQubitCount expansion ∧
    ResourcePool.count (.gate (model := PairModel width oracles services) .cnot)
      (code.resourcePool path) = 2 * OrderPreparation.cnotCount expansion ∧
    code.quantumTime path ≤ 10 * (width + 1) + 1 := by
  let inside := view.store store
  let child := twoBankPreparation (oracles := oracles) placement borrowed
  let childRecord := twoBankPreparationRecord (oracles := oracles) placement borrowed
    first.record second.record
  let path := (pairRecord (oracles := oracles) view placement borrowed services store).2
  have selected : path.1 = (childRecord inside).2 :=
    keepServiceRecord_first_path services child childRecord inside
  have limits := twoBankPreparation_resources (oracles := oracles) placement borrowed
    positive within
    firstInputs secondInputs firstPrefix secondPrefix inside known leftFresh rightFresh
  dsimp only
  rw [preparePair_gate_count, preparePair_gate_count, preparePair_time, selected]
  exact limits

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
