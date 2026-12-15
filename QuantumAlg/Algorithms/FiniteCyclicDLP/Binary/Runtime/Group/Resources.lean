/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Group
import all QuantumAlg.Core.Execution.Circuit.Switch
import all QuantumAlg.Core.Execution.Classical.Composition.Range
import all QuantumAlg.Core.Execution.Circuit.Size.Range

/-! # Independent group verification bounds for all native paths -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalFiniteGroupOracle

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G]
  {gates : GateModel} {oracles : OracleModel} {ctx : RuntimeCtx .quantum}

local notation "groupModel" => ExecutionModel.quantum gates oracles BitWord.model
  (ClassicalFiniteGroupOracle.model G)

private abbrev operationEvent : Resource.Event groupModel :=
  .classicalQuery .groupOperation

private abbrev resetEvent : Resource.Event groupModel := .classicalQuery .reset

private abbrev compareEvent : Resource.Event groupModel := .classicalQuery .equalityTest

private def dispatchComparisons (operand : CInputRef ctx (.finite (cardinality G)))
    (arms : Fin (cardinality G) → Circuit groupModel ctx ctx) :
    (remaining : Nat) → (targets : Fin (remaining + 1) → Fin (cardinality G)) →
      (Circuit.switchWithTargets operand arms remaining targets).Path → Nat
  | 0, _, _ => 0
  | remaining + 1, targets, path =>
      match path with
      | .inl _ => 1
      | .inr next =>
          1 + dispatchComparisons operand arms remaining (fun index => targets index.succ) next

private lemma dispatchComparisons_le (operand : CInputRef ctx (.finite (cardinality G)))
    (arms : Fin (cardinality G) → Circuit groupModel ctx ctx) (remaining : Nat)
    (targets : Fin (remaining + 1) → Fin (cardinality G))
    (path : (Circuit.switchWithTargets operand arms remaining targets).Path) :
    dispatchComparisons operand arms remaining targets path ≤ remaining := by
  induction remaining with
  | zero => exact le_rfl
  | succ remaining ih =>
    cases path with
    | inl path => exact Nat.succ_le_succ (Nat.zero_le _)
    | inr path =>
      simpa only [dispatchComparisons, Nat.add_comm 1] using
        Nat.succ_le_succ (ih (fun index => targets index.succ) path)

/-- The executed finite selector comparisons are charged separately from actual service events. -/
def groupOperandControl (operand : CInputRef ctx (.finite (cardinality G)))
    (operation : Fin (cardinality G) → Query (cardinality G)) (result : CWriteRef ctx .bit)
    (path : (groupOperand (gates := gates) (oracles := oracles) operand operation result).Path) :
    Nat :=
  dispatchComparisons operand (fun label => groupQuery (operation label) result)
    ((cardinality G : Nat) - 1) (Circuit.switchIndexEquiv (cardinality G)) path

lemma groupOperandControl_le (operand : CInputRef ctx (.finite (cardinality G)))
    (operation : Fin (cardinality G) → Query (cardinality G)) (result : CWriteRef ctx .bit)
    (path : (groupOperand (gates := gates) (oracles := oracles) operand operation result).Path) :
    groupOperandControl operand operation result path ≤ (cardinality G : Nat) - 1 :=
  dispatchComparisons_le operand (fun label => groupQuery (operation label) result)
    ((cardinality G : Nat) - 1) (Circuit.switchIndexEquiv (cardinality G)) path

private def groupPowerControl (generator : CInputRef ctx (.finite (cardinality G)))
    (bit : CInputRef ctx .bit) (result : CWriteRef ctx .bit)
    (path : (groupPowerStep (gates := gates) (oracles := oracles) generator bit result).Path) :
    Nat :=
  match path.2 with
  | .inl taken => 1 + groupOperandControl generator Query.multiplyRight result taken
  | .inr _ => 1

private def groupScanControl (generator : CInputRef ctx (.finite (cardinality G)))
    (result : CWriteRef ctx .bit) :
    (length : Nat) → (bits : Fin length → CInputRef ctx .bit) →
      (Circuit.forRange length (fun index => groupPowerStep (gates := gates)
        (oracles := oracles) generator (bits index) result)).Path → Nat
  | 0, _, _ => 0
  | length + 1, bits, path =>
    groupPowerControl generator (bits 0) result path.1 +
      groupScanControl generator result length (fun index => bits index.succ) path.2

private lemma groupScanControl_le (generator : CInputRef ctx (.finite (cardinality G)))
    (result : CWriteRef ctx .bit) (length : Nat) (bits : Fin length → CInputRef ctx .bit)
    (path : (Circuit.forRange length (fun index => groupPowerStep (gates := gates)
      (oracles := oracles) generator (bits index) result)).Path) :
    groupScanControl generator result length bits path ≤ length * (1 + ((cardinality G : Nat) - 1))
      := by
  induction length with
  | zero => exact Nat.zero_le _
  | succ length ih =>
    have first : groupPowerControl generator (bits 0) result path.1 ≤
        1 + ((cardinality G : Nat) - 1) := by
      generalize path.1 = step
      rcases step with ⟨_, selected | _⟩
      · exact Nat.add_le_add_left
          (groupOperandControl_le generator Query.multiplyRight result selected) 1
      · exact Nat.le_add_right _ _
    have remaining := ih (fun bit => bits bit.succ) path.2
    rw [groupScanControl, Nat.succ_mul]
    exact (Nat.add_le_add first remaining).trans_eq (Nat.add_comm _ _)

/-- Charge the actual conditional bit and finite selector tests on the same group path. -/
def groupCheckControl {width : Nat}
    (generator target : CInputRef ctx (.finite (cardinality G)))
    (candidate : CInputRef ctx (.unsignedWord width)) (result : CWriteRef ctx .bit)
    (path : (groupCheck (gates := gates) (oracles := oracles) generator target candidate
      result).Path) : Nat :=
  groupScanControl generator result width (fun index => .wordBitGet candidate index) path.2.1 +
    groupOperandControl target Query.equals result path.2.2

/-- Every actual check separately charges finite dispatch comparisons and exponent branch tests. -/
lemma groupCheckControl_le {width : Nat}
    (generator target : CInputRef ctx (.finite (cardinality G)))
    (candidate : CInputRef ctx (.unsignedWord width)) (result : CWriteRef ctx .bit)
    (path : (groupCheck (gates := gates) (oracles := oracles) generator target candidate
      result).Path) :
    groupCheckControl generator target candidate result path ≤
      width * (cardinality G : Nat) + ((cardinality G : Nat) - 1) := by
  have scan := groupScanControl_le (gates := gates) (oracles := oracles) generator
    result width (fun index => .wordBitGet candidate index) path.2.1
  have checked := groupOperandControl_le (gates := gates) (oracles := oracles) target
    Query.equals result path.2.2
  unfold groupCheckControl
  have restored : 1 + ((cardinality G : Nat) - 1) = (cardinality G : Nat) := by
    have positive := (cardinality G).pos
    omega
  rw [restored] at scan
  exact Nat.add_le_add scan checked

private def groupCheckControlLimit (G : Type u) [Group G] [Fintype G] (width : Nat) : Nat :=
  width * (cardinality G : Nat) + ((cardinality G : Nat) - 1)

/-- The actual final comparison identifies a check whose selector work is covered in full. -/
lemma groupCheckControl_le_charged {width : Nat}
    (generator target : CInputRef ctx (.finite (cardinality G)))
    (candidate : CInputRef ctx (.unsignedWord width)) (result : CWriteRef ctx .bit)
    (path : (groupCheck (gates := gates) (oracles := oracles) generator target candidate
      result).Path) :
    groupCheckControl generator target candidate result path ≤
      ResourcePool.count compareEvent
        ((groupCheck (gates := gates) (oracles := oracles) generator target candidate
          result).resourcePool path) * groupCheckControlLimit G width := by
  let loop := Circuit.forRange width (fun bit =>
    groupPowerStep (gates := gates) (oracles := oracles) generator (.wordBitGet candidate bit)
      result)
  let last := groupOperand (gates := gates) (oracles := oracles) target Query.equals result
  let first := groupQuery (G := G) (gates := gates) (oracles := oracles) .reset result
  have comparison : ResourcePool.count compareEvent (last.resourcePool path.2.2) = 1 := by
    unfold Circuit.resourcePool
    rw [groupOperand_eventTrace]
    change ResourcePool.count compareEvent (ResourcePool.ofList [compareEvent]) = 1
    simp only [ResourcePool.ofList_cons, ResourcePool.ofList_nil, add_zero,
      ResourcePool.count_singleton, ite_true]
  have positive : 1 ≤ ResourcePool.count compareEvent
      ((groupCheck (gates := gates) (oracles := oracles) generator target candidate
        result).resourcePool path) := by
    change 1 ≤ ResourcePool.count compareEvent ((first.seq (loop.seq last)).resourcePool path)
    rw [Circuit.resourcePool_count_seq first (loop.seq last) compareEvent path,
      Circuit.resourcePool_count_seq loop last compareEvent path.2, comparison]
    omega
  apply (groupCheckControl_le generator target candidate result path).trans
  simpa only [Nat.one_mul, groupCheckControlLimit] using
    Nat.mul_le_mul_right (groupCheckControlLimit G width) positive

private lemma powerStep_pool_le (generator : CInputRef ctx (.finite (cardinality G)))
    (bit : CInputRef ctx .bit) (result : CWriteRef ctx .bit)
    (path : (groupPowerStep (gates := gates) (oracles := oracles) generator bit result).Path) :
    (groupPowerStep (gates := gates) (oracles := oracles) generator bit result).resourcePool path ≤
      ResourcePool.singleton (operationEvent (G := G) (gates := gates) (oracles := oracles)) 2 :=
  by
    rcases path with ⟨square, choice⟩
    cases choice with
    | inl multiply =>
        change ResourcePool.ofList (operationEvent ::
          (groupOperand generator Query.multiplyRight result).eventTrace multiply) ≤ _
        rw [groupOperand_eventTrace]
        exact le_rfl
    | inr idle =>
        change ResourcePool.ofList [operationEvent] ≤ _
        simp only [ResourcePool.ofList_cons, ResourcePool.ofList_nil, add_zero]
        apply ResourcePool.le_iff_count.mpr
        intro event
        by_cases same : operationEvent = event <;> simp [same]

private lemma powerStep_size_le (generator : CInputRef ctx (.finite (cardinality G)))
    (bit : CInputRef ctx .bit) (result : CWriteRef ctx .bit) :
    (groupPowerStep (gates := gates) (oracles := oracles) generator bit result).size ≤
      4 + ((cardinality G : Nat) - 1 + cardinality G * 1) := by
  have arm := groupOperand_size (gates := gates) (oracles := oracles)
    generator Query.multiplyRight result
  change 1 + 1 + (1 + (groupOperand (gates := gates) (oracles := oracles) generator
    Query.multiplyRight result).size + 1) ≤ _
  omega

/-- The independent static ledger includes all generator and target dispatch branches. -/
lemma groupCheck_size_le {width : Nat} (generator target : CInputRef ctx (.finite (cardinality G)))
    (candidate : CInputRef ctx (.unsignedWord width)) (result : CWriteRef ctx .bit) :
    let arm := (cardinality G : Nat) - 1 + cardinality G * 1
    (groupCheck (gates := gates) (oracles := oracles) generator target candidate result).size ≤
      4 + width * (5 + arm) + arm := by
  dsimp only
  let block := fun index : Fin width => groupPowerStep (gates := gates) (oracles := oracles)
    generator (.wordBitGet candidate index) result
  have loop := Circuit.forRange_size_le width (4 + ((cardinality G : Nat) - 1 + cardinality G * 1))
    block (fun index => powerStep_size_le generator (.wordBitGet candidate index) result)
  have finish := groupOperand_size (gates := gates) (oracles := oracles) target Query.equals result
  change 1 + 1 + (1 + (Circuit.forRange width block).size +
    (groupOperand (gates := gates) (oracles := oracles) target Query.equals result).size) ≤ _
  rw [show 5 + ((cardinality G : Nat) - 1 + cardinality G * 1) =
    4 + ((cardinality G : Nat) - 1 + cardinality G * 1) + 1 by omega]
  omega

/-- At most two actual ambient-group operations per supplied exponent bit.
Reset and equality are kept in their existing distinct service coordinates. -/
lemma groupCheck_groupOperation_le {width : Nat}
    (generator target : CInputRef ctx (.finite (cardinality G)))
    (candidate : CInputRef ctx (.unsignedWord width)) (result : CWriteRef ctx .bit)
    (path : (groupCheck (gates := gates) (oracles := oracles) generator target candidate
      result).Path) :
    ResourcePool.count (operationEvent (G := G))
      ((groupCheck (gates := gates) (oracles := oracles) generator target candidate
        result).resourcePool path) ≤ 2 * width := by
  let block := fun index : Fin width => groupPowerStep (gates := gates) (oracles := oracles)
    generator (.wordBitGet candidate index) result
  let loop := Circuit.forRange width block
  let finish := groupOperand (gates := gates) (oracles := oracles) target Query.equals result
  have pool := Circuit.forRange_pool_le width block (ResourcePool.singleton operationEvent 2)
    (fun index next => powerStep_pool_le generator (.wordBitGet candidate index) result next)
    path.2.1
  have count := ResourcePool.le_iff_count.mp pool operationEvent
  have last : finish.eventTrace path.2.2 = [compareEvent] :=
    groupOperand_eventTrace target Query.equals result path.2.2
  have trace : (groupCheck (gates := gates) (oracles := oracles) generator target candidate
      result).eventTrace path = [resetEvent] ++ loop.eventTrace path.2.1 ++ [compareEvent] := by
    change [resetEvent] ++ (loop.eventTrace path.2.1 ++ finish.eventTrace path.2.2) = _
    rw [last, List.append_assoc]
  unfold Circuit.resourcePool
  rw [trace, ResourcePool.ofList_append, ResourcePool.ofList_append]
  simp only [ResourcePool.count_add, ResourcePool.ofList_cons, ResourcePool.ofList_nil,
    add_zero, ResourcePool.count_singleton, resetEvent, compareEvent, operationEvent,
    Resource.Event.classicalQuery.injEq, reduceCtorEq, ite_false, zero_add]
  exact count.trans (by simp [Nat.mul_comm])

/-- Every actual group path uses only the original reset, power and equality service events. -/
lemma groupCheck_pool_le {width : Nat}
    (generator target : CInputRef ctx (.finite (cardinality G)))
    (candidate : CInputRef ctx (.unsignedWord width)) (result : CWriteRef ctx .bit)
    (path : (groupCheck (gates := gates) (oracles := oracles) generator target candidate
      result).Path) :
    (groupCheck (gates := gates) (oracles := oracles) generator target candidate
      result).resourcePool path ≤
      ResourcePool.singleton (resetEvent (G := G)) +
        width • ResourcePool.singleton operationEvent 2 + ResourcePool.singleton compareEvent := by
  let block := fun index : Fin width => groupPowerStep (gates := gates) (oracles := oracles)
    generator (.wordBitGet candidate index) result
  let loop := Circuit.forRange width block
  let finish := groupOperand (gates := gates) (oracles := oracles) target Query.equals result
  have pool := Circuit.forRange_pool_le width block (ResourcePool.singleton operationEvent 2)
    (fun index next => powerStep_pool_le generator (.wordBitGet candidate index) result next)
    path.2.1
  have last : finish.eventTrace path.2.2 = [compareEvent] :=
    groupOperand_eventTrace target Query.equals result path.2.2
  have trace : (groupCheck (gates := gates) (oracles := oracles) generator target candidate
      result).eventTrace path = [resetEvent] ++ loop.eventTrace path.2.1 ++ [compareEvent] := by
    change [resetEvent] ++ (loop.eventTrace path.2.1 ++ finish.eventTrace path.2.2) = _
    rw [last, List.append_assoc]
  rw [Circuit.resourcePool, trace, ResourcePool.ofList_append, ResourcePool.ofList_append]
  simp only [ResourcePool.ofList_cons, ResourcePool.ofList_nil, add_zero]
  exact add_le_add (add_le_add le_rfl pool) le_rfl

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
