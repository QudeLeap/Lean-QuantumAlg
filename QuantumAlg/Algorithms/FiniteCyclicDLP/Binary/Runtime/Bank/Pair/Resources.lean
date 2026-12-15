/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.Resources
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Gap.SelectorResources
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.Pair.Paths
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.Pair.Source
import all QuantumAlg.Core.Execution.Composition.Resources

/-! # The exact paid pair adds both gate ledgers and takes their maximum quantum time -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

private lemma mapped_event_count {source target : ExecutionModel}
    (embed : Resource.Event source → Resource.Event target) (injective : Function.Injective embed)
    (event : Resource.Event source) (pool : ResourcePool source) :
    ResourcePool.count (embed event) (pool.map embed) = ResourcePool.count event pool := by
  unfold ResourcePool.count
  rw [Multiset.count_map]
  simpa only [injective.eq_iff] using (Multiset.count_eq_card_filter_eq pool event).symm

variable {left right caller : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}
    {separate : RuntimeCtx.StorageDisjoint left right}
    {first : Bank left width} {second : Bank right width}
    (placement : BankPlacement separate first second caller)
    (borrowed : CInputRef caller (.unsignedWord (width + 1)))

private lemma pair_event_count (event : Resource.Event (BankModel width oracles))
    (off : ∀ operation, event ≠ .classicalOperation operation)
    (path : (twoBankPreparation (oracles := oracles) placement borrowed).Path) :
    ResourcePool.count event
      ((twoBankPreparation (oracles := oracles) placement borrowed).resourcePool path) =
      ResourcePool.count event ((Bank.circuit (oracles := oracles) first).resourcePool path.2.1) +
        ResourcePool.count event
          ((Bank.circuit (oracles := oracles) second).resourcePool path.2.2) := by
  let join := ClassicalOracleModel.ServiceJoin.emptyJoin
  let firstCode := Bank.circuit (oracles := oracles) first
  let secondCode := Bank.circuit (oracles := oracles) second
  let paired := parallelBanks oracles separate first second
  let copyCode := bankCopies (oracles := oracles) placement borrowed
  let embedded := placedBanks placement oracles
  have firstCost := Circuit.resourcePool_count_seq copyCode embedded event path
  have copyCost : ResourcePool.count event (copyCode.resourcePool path.1) = 0 := by
    apply seq_count_zero false _ _ event
    · exact bitWord_count false _ event off
    · exact bitWord_count false _ event off
  have embeddedCost := congrArg (ResourcePool.count event)
    (Circuit.resourcePool_embed (allowAllocation := false) placement.embedding paired path.2)
  have actual := congrArg (ResourcePool.count event)
    (Circuit.resourcePool_parallelQuantum (allowAllocation := false) join separate firstCode
      secondCode path.2.1 path.2.2)
  have sum := (firstCost.trans (congrArg₂ Nat.add copyCost embeddedCost)).trans (Nat.zero_add _)
  refine sum.trans (actual.trans ?_)
  rw [ResourcePool.count_add]
  let gates := AlgorithmGate.Ratio.model 1 (width + 1)
  have left := mapped_event_count
    (Resource.Event.serviceQuantumLeft join gates oracles BitWord.model)
    (Resource.Event.event_serviceQuantumLeft_injective join gates oracles BitWord.model)
    event (firstCode.resourcePool path.2.1)
  have right := mapped_event_count
    (Resource.Event.serviceQuantumRight join gates oracles BitWord.model)
    (Resource.Event.event_serviceQuantumRight_injective join gates oracles BitWord.model)
    event (secondCode.resourcePool path.2.2)
  cases event with
  | classicalQuery impossible => cases impossible
  | _ => exact congrArg₂ Nat.add left right

private lemma pair_quantumTime
    (path : (twoBankPreparation (oracles := oracles) placement borrowed).Path) :
    (twoBankPreparation (oracles := oracles) placement borrowed).quantumTime path =
      max ((Bank.circuit (oracles := oracles) first).quantumTime path.2.1)
        ((Bank.circuit (oracles := oracles) second).quantumTime path.2.2) := by
  let join := ClassicalOracleModel.ServiceJoin.emptyJoin
  let firstCode := Bank.circuit (oracles := oracles) first
  let secondCode := Bank.circuit (oracles := oracles) second
  let paired := parallelBanks oracles separate first second
  let copyCode := bankCopies (oracles := oracles) placement borrowed
  let embedded := placedBanks placement oracles
  have firstTime := Circuit.quantumTime_seq copyCode embedded path.1 path.2
  have copyTime : copyCode.quantumTime path.1 = 0 := by
    apply seq_quantumTime_zero false
    · exact bitWord_quantumTime false _
    · exact bitWord_quantumTime false _
  have embeddedTime := Circuit.quantumTime_embed (allowAllocation := false)
    placement.embedding paired path.2
  exact (firstTime.trans (congrArg₂ Nat.add copyTime embeddedTime)).trans
    ((Nat.zero_add _).trans (Circuit.quantumTime_parallelQuantum join separate firstCode
      secondCode path.2.1 path.2.2))

/-- On the actual two-bank record, every gate count and the parallel depth use the read order. -/
lemma twoBankPreparation_resources {N : Nat} (positive : 0 < N)
    (within : N < 2 ^ (width + 1)) (firstInputs : first.InputLayout)
    (secondInputs : second.InputLayout) (firstPrefix : first.PrefixLayout)
    (secondPrefix : second.PrefixLayout) (store : Store caller)
    (live : (store.read borrowed).toNat = N) (leftFresh : placement.leftOrder.key ∉
      borrowed.storageKeys)
    (rightFresh : placement.rightOrder.key ∉ (readWord placement.leftOrder).storageKeys) :
    let code := twoBankPreparation (oracles := oracles) placement borrowed
    let path := (twoBankPreparationRecord (oracles := oracles) placement borrowed
      first.record second.record store).2
    let expansion := OrderExpansion.canonical N positive
    ResourcePool.count (.gate (model := BankModel width oracles) .singleQubit)
      (code.resourcePool path) = 2 * singleQubitCount expansion ∧
    ResourcePool.count (.gate (model := BankModel width oracles) .cnot)
      (code.resourcePool path) = 2 * cnotCount expansion ∧
    code.quantumTime path ≤ 10 * (width + 1) + 1 := by
  let copied := (bankCopiesRecord (oracles := oracles) placement borrowed store).1
  let pair := (placement.embedding.store copied).1
  let children := ContextUnion.split separate pair
  let path := (twoBankPreparationRecord (oracles := oracles) placement borrowed
    first.record second.record store).2
  have input := bankCopies_both_reads (oracles := oracles) placement borrowed store
    leftFresh rightFresh
  rw [live] at input
  have firstBound := first.native_resources (oracles := oracles) firstInputs firstPrefix positive
    within children.1 input.1
  have secondBound := second.native_resources (oracles := oracles) secondInputs secondPrefix
    positive within children.2 input.2
  have paidPaths : path.2 = ((first.record (oracles := oracles) children.1).2,
      (second.record (oracles := oracles) children.2).2) :=
    twoBankPreparation_parallel_paths (oracles := oracles) placement borrowed store
  have selected (gate : AlgorithmGate.Coordinate) :=
    pair_event_count (oracles := oracles) placement borrowed (.gate gate)
      (fun _ incompatible => by cases incompatible) path
  have selectedSingle := selected .singleQubit
  have selectedCnot := selected .cnot
  have selectedTime := pair_quantumTime (oracles := oracles) placement borrowed path
  rw [paidPaths] at selectedSingle selectedCnot selectedTime
  let expansion := OrderExpansion.canonical N positive
  exact ⟨selectedSingle.trans ((congrArg₂ Nat.add firstBound.1 secondBound.1).trans
    (two_mul (singleQubitCount expansion)).symm),
    selectedCnot.trans ((congrArg₂ Nat.add firstBound.2.1 secondBound.2.1).trans
      (two_mul (cnotCount expansion)).symm),
    selectedTime.le.trans (max_le firstBound.2.2 secondBound.2.2)⟩

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
