/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.ClassicalPool
import all QuantumAlg.Components.Classical.FirstAccepted.Direct.Optional.Resources
import all QuantumAlg.Core.Base.Accounting.ClassicalWeight
import all QuantumAlg.Core.Execution.Circuit.Support.Pool

/-! # Native operation counts of the actual complete borrowed RSA run -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

noncomputable section

open Execution EkeraHastadStyle.Canonical ClassicalRoutines
open ShortDLP.CompiledMAU.Recycling.Measured
open ShortDLP.CompiledMAU.Recycling.Measured.Runtime
open MAU.Addition.Gidney.Measured.Runtime.Reduction

private lemma paidCount_eq (events : List (Resource.Event Model)) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        (ResourcePool.ofList events) = (classicalLedger events).card := by
  have same : Resource.Event.classicalOperationWeight (model := Model) =
      fun event => if keepClassical event then 1 else 0 := by
    funext event
    cases event <;> rfl
  rw [same]
  exact (Circuit.filter_card_eq_weightedCount keepClassical (ResourcePool.ofList events)).symm

/-- The cardinality of the complete independent native event pool has five paid children. -/
lemma runClassicalBudget_card_succ [configuration : Configuration] (N later : Nat) :
    (runClassicalBudget N (later + 1)).card =
      (Preparation.seedClassicalTrace (arithmeticBits N)).length +
        ((later + 1) * ((Source.drawEnvelope N).card + ((Trial.setupEnvelope N).card +
          (membersPerBatch * (Member.Trial.roundClassicalBudget
            (shortLogBits N) (tradeoffBits N) (arithmeticBits N)).card +
            (LatticeFixedBatchRecoveryMachine.runtimeEventEnvelope (model := Model) N
              (arithmeticBits N + 1) configuration.additionalMembers).card))) +
          (3 * (later + 1) + 1)) := by
  have selection : (selectionClassicalBudget N (later + 1)).card =
      3 * (later + 1) + 1 :=
    FirstAccepted.Direct.Optional.Allocation.eventEnvelope_card Model (modulusBits N) (later + 1)
  simp only [runClassicalBudget, preparationClassicalBudget, completeBatchClassicalBudget,
    activeBatchClassicalBudget, batchMembersClassicalBudget, batchRecoveryClassicalBudget,
    selection, Multiset.card_add, Multiset.card_nsmul, ResourcePool.ofList,
    Multiset.coe_card]

variable [Configuration]
  (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
  (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
  (environment : Model.Environment)

/-- The actual emitted operation count uses only the paid classical coordinates. -/
lemma run_supported_classicalOperations_le (wide : 0 < arithmeticBits N) (specification : Input N)
    (count : Nat) {Reference : Register}
    (state : ExecutionState (Store base × Model.HiddenState) (base.register.prod Reference))
    (path : (run base noQuantum N modulus specification count).code.Path)
    (supported : (run base noQuantum N modulus specification count).Supports
      environment Reference state path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        ((run base noQuantum N modulus specification count).code.resourcePool path) ≤
      (runClassicalBudget N count).card := by
  let code := (run base noQuantum N modulus specification count).code
  let selected : code.Path := path
  have counts := run_supported_classicalLedger_le base noQuantum N modulus environment wide
    specification count state selected supported
  change ResourcePool.weightedCount Resource.Event.classicalOperationWeight
    (ResourcePool.ofList (code.eventTrace selected)) ≤ _
  rw [paidCount_eq]
  exact Multiset.card_le_card counts

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
