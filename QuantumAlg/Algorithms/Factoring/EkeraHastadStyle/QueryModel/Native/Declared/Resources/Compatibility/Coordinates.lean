/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all
QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.Sample
import all
QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.Sample.Budget
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.ClassicalLedger
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Quantum.Counts
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Selected.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Scope.Accounting
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Stage.Accounting
import all QuantumAlg.Components.Classical.ConstantWord.Resources
import all QuantumAlg.Components.Classical.Modular.NativePower.Resources
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Resources
import all QuantumAlg.Core.Base.Accounting.ClassicalWeight
import all QuantumAlg.Core.Base.Accounting.Weighted
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting

/-! # Independent quantum and classical coordinates of one paid compatibility observation -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared

open Execution ClassicalRoutines

noncomputable section

/-- Extra native-classical event allowance for the paid generator arithmetic. -/
def normalizationClassicalAllowance (N : Nat) : Nat :=
  if 1 < N then 8 * (arithmeticBits N + 1) + 10 else 0

private lemma unitary_classicalWeight {gates : GateModel} {oracles : OracleModel}
    {width : Nat} {layout : QuantumLayout width}
    (word : UnitaryCircuit gates oracles layout)
    (operations : ClassicalOpModel) (services : ClassicalOracleModel) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (word.eventCost operations services) = 0 := by
  apply ResourcePool.weightedCount_eq_zero_of_mem
  intro event emitted
  cases event with
  | classicalOperation coordinate =>
    have absent := UnitaryCircuit.unitaryCircuit_event_count_classical_context
      word operations services (.classicalOperation coordinate)
    have positive := Multiset.count_pos.mpr emitted
    change 0 < ResourcePool.count (.classicalOperation coordinate)
      (word.eventCost operations services) at positive
    rw [absent] at positive
    exact False.elim (Nat.not_lt_zero _ positive)
  | _ => rfl

private lemma normalized_classicalWeight (N : Nat) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (StoredOperands.normalizedStageEvents N) = 8 * (arithmeticBits N + 1) + 10 := by
  simp only [StoredOperands.normalizedStageEvents, StoredOperands.reductionEvents,
    StoredOperands.stageEventBudget, StoredOperands.setupEventBudget,
    StoredOperands.setupPrefixEvents, ConstantWord.envelope, ConstantWord.bitEnvelope,
    ConstantWord.shiftEvent, ConstantWord.incrementEvent, Modular.NativePower.Runtime.eventEnvelope,
    Modular.NativePower.exponentEnvelope, Modular.NativePower.bitEnvelope,
    Modular.NativePower.multiplyEnvelope, unitary_classicalWeight, ResourcePool.scale,
    ResourcePool.ofList_cons, ResourcePool.ofList_nil, ResourcePool.weightedCount_add,
    ResourcePool.weightedCount_nsmul, ResourcePool.weightedCount_singleton,
    ResourcePool.weightedCount_zero, Resource.Event.classicalOperationWeight]
  omega

/-- The paid allowance counts the original terminal pack and all extra native classical work. -/
lemma chargedMember_classicalWeight (N : Nat) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (chargedMemberEventBudget N) = 1 + normalizationClassicalAllowance N := by
  have terminal : ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (terminalEvents N) = 1 := by
    simp only [terminalEvents, ResourcePool.weightedCount_add, ResourcePool.weightedCount_nsmul,
      ResourcePool.weightedCount_singleton, Resource.Event.classicalOperationWeight,
      Nat.mul_zero, Nat.zero_add, Nat.one_mul]
  rw [chargedMemberEventBudget, ResourcePool.weightedCount_add, terminal]
  by_cases positive : 1 < N
  · rw [StoredOperands.compatibleSelectedEvents, ite_eq_left positive, normalized_classicalWeight,
      normalizationClassicalAllowance, ite_eq_left positive]
    exact Nat.add_comm _ _
  · simp only [StoredOperands.compatibleSelectedEvents, ite_eq_right positive,
      normalizationClassicalAllowance,
      StoredOperands.originalUnitaryEvents, ResourcePool.weightedCount_add,
      ResourcePool.weightedCount_singleton, Resource.Event.classicalOperationWeight,
      unitary_classicalWeight, Nat.mul_zero, Nat.add_zero, Nat.zero_add]

/-- The additional paid operations preserve all quantum coordinates of the legacy allowance. -/
lemma chargedMember_quantumCount (N : Nat) (event : Resource.Event (model N))
    (nonClassical : ∀ coordinate, event ≠ .classicalOperation coordinate) :
    ResourcePool.count event (chargedMemberEventBudget N) =
      ResourcePool.count event (memberEventBudget N) := by
  have selectedCount :
      ResourcePool.count event (StoredOperands.compatibleSelectedEvents N) =
        ResourcePool.count event (StoredOperands.originalUnitaryEvents N) := by
    by_cases positive : 1 < N
    · simp only [StoredOperands.compatibleSelectedEvents, ite_eq_left positive,
        StoredOperands.normalizedStageEvents, StoredOperands.reductionEvents,
        StoredOperands.stageEventBudget, StoredOperands.setupEventBudget,
        StoredOperands.setupPrefixEvents, ConstantWord.envelope, ConstantWord.bitEnvelope,
        ConstantWord.shiftEvent, ConstantWord.incrementEvent,
        Modular.NativePower.Runtime.eventEnvelope, Modular.NativePower.exponentEnvelope,
        Modular.NativePower.bitEnvelope, Modular.NativePower.multiplyEnvelope,
        StoredOperands.originalUnitaryEvents, ResourcePool.scale, ResourcePool.ofList_cons,
        ResourcePool.ofList_nil, ResourcePool.count_add, ResourcePool.count_nsmul,
        ResourcePool.count_zero, StoredOperands.classicalSingleton_count_zero event nonClassical,
        Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.add_assoc]
    · rw [StoredOperands.compatibleSelectedEvents, ite_eq_right positive]
  rw [chargedMemberEventBudget, ResourcePool.count_add, selectedCount]
  exact (ResourcePool.count_add event (StoredOperands.originalUnitaryEvents N) _).symm

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared
