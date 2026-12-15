/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Simon.FixedSample.Native.Reset.Resources
import all QuantumAlg.Core.Base.Accounting.Weighted

/-!
# Exact quantum duration and retained work of the two reset batches

Only the selected X members contribute quantum duration. Each batch has
zero duration if every stored outcome is zero, and one otherwise. The
maximum over the actual circuit paths is two for a nonempty bank and zero
for an empty bank. Every one of the 2n measurements and each selected X
remains in the native event ledger.
-/

namespace QuantumAlg.SimonsProblem.FixedSample.Native.ReusedReset

open Execution Gate.ClassicalMask

noncomputable section

variable {allowAllocation : Bool} {oracles : OracleModel}

private lemma tree_time {ctx : RuntimeCtx .quantum} (tree : Tree ctx) :
    ∀ (services : ClassicalOracleModel) (path : (tree.code oracles BitWord.model services).Path),
      (tree.code oracles BitWord.model services).quantumTime path =
        if tree.xCount oracles BitWord.model services path = 0 then 0 else 1 := by
  induction tree with
  | empty ctx => intro services path; rfl
  | leaf input wire qubit =>
      intro services path
      cases input with
      | bit input => cases path <;> rfl
      | outcome input => cases path <;> rfl
  | pair separate first second leftIH rightIH =>
      intro services path
      change (first.code oracles BitWord.model services).Path ×
        (second.code oracles BitWord.model .empty).Path at path
      rcases path with ⟨firstPath, secondPath⟩
      refine (Circuit.quantumTime_parallelQuantum (.rightEmpty services) separate
        (first.code oracles BitWord.model services) (second.code oracles BitWord.model .empty)
        firstPath secondPath).trans ?_
      rw [leftIH, rightIH]
      change max (if first.xCount oracles BitWord.model services firstPath = 0 then 0 else 1)
        (if second.xCount oracles BitWord.model .empty secondPath = 0 then 0 else 1) =
        if first.xCount oracles BitWord.model services firstPath +
          second.xCount oracles BitWord.model .empty secondPath = 0 then 0 else 1
      generalize first.xCount oracles BitWord.model services firstPath = leftCount
      generalize second.xCount oracles BitWord.model .empty secondPath = rightCount
      cases leftCount <;> cases rightCount <;> simp

private lemma tree_all_selected {ctx : RuntimeCtx .quantum} (tree : Tree ctx) :
    ∀ (services : ClassicalOracleModel),
      ∃ path : (tree.code oracles BitWord.model services).Path,
        tree.xCount oracles BitWord.model services path = tree.width := by
  induction tree with
  | empty ctx => intro services; exact ⟨(), rfl⟩
  | leaf input wire qubit =>
      intro services
      cases input with
      | bit input => exact ⟨Sum.inl (), rfl⟩
      | outcome input => exact ⟨Sum.inl (), rfl⟩
  | pair separate first second leftIH rightIH =>
      intro services
      obtain ⟨firstPath, firstCount⟩ := leftIH services
      obtain ⟨secondPath, secondCount⟩ := rightIH .empty
      exact ⟨(firstPath, secondPath), congrArg₂ (· + ·) firstCount secondCount⟩

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (n count : Nat)

/-- A single stored outcome vector determines exactly zero or one actual quantum layer. -/
lemma batch_quantumTime
    (half : Fin 2) (path : (batch (allowAllocation := allowAllocation) (oracles := oracles)
      base noQuantum n count half).Path) :
    (batch (allowAllocation := allowAllocation) base noQuantum n count half).quantumTime path =
      if selectedCount base noQuantum n count half path.2 = 0 then 0 else 1 :=
        by
  have measured : (measure (allowAllocation := allowAllocation) (oracles := oracles)
      base noQuantum n count half).quantumTime path.1 = 0 := by
    refine (Circuit.measurementSequence_depth (allowAllocation := allowAllocation)
      (readouts base noQuantum n count half) Resource.Event.quantumDuration path.1).trans ?_
    simp [Circuit.zEvent, Resource.Event.quantumDuration]
  change (measure (allowAllocation := allowAllocation) base noQuantum n count half).quantumTime
    path.1 + (selected (allowAllocation := allowAllocation)
      base noQuantum n count half).quantumTime path.2 = _
  rw [measured, Nat.zero_add]
  exact tree_time _ .empty path.2

/-- The two reused-cell batches add their actual selected parallel-layer durations. -/
lemma code_quantumTime
    (path : (code (allowAllocation := allowAllocation) (oracles := oracles)
      base noQuantum n count).Path) :
    (code (allowAllocation := allowAllocation) base noQuantum n count).quantumTime path =
      (if selectedCount base noQuantum n count 0 path.1.2 = 0
        then 0 else 1) +
      (if selectedCount base noQuantum n count 1 path.2.2 = 0
        then 0 else 1) :=
        by
  change (batch (allowAllocation := allowAllocation) base noQuantum n count 0).quantumTime path.1 +
    (batch (allowAllocation := allowAllocation) base noQuantum n count 1).quantumTime path.2 = _
  rw [batch_quantumTime, batch_quantumTime]

/-- The complete fixed-arm path type attains two layers for a nonempty bank and zero otherwise. -/
lemma code_quantumTime_maximum :
    ∃ path : (code (allowAllocation := allowAllocation) (oracles := oracles)
      base noQuantum n count).Path,
      (code (allowAllocation := allowAllocation) base noQuantum n count).quantumTime path =
        if n = 0 then 0 else 2 := by
  let ones : (context base noQuantum n count).register.Index := fun wire =>
    Fin.cast (congrArg Subtype.val
      (nativeSimon_context_qubits n (nativeSimon_context_wires base noQuantum n count) wire).symm)
      (1 : Fin 2)
  let measured (half : Fin 2) := Circuit.measurementBasisPath
    (allowAllocation := allowAllocation) (gates := AlgorithmGate.model) (oracles := oracles)
    (operations := BitWord.model) (classicalOracles := .empty)
    (readouts base noQuantum n count half) ones
  obtain ⟨first, firstCount⟩ := tree_all_selected (oracles := oracles)
    (outcomeTree (target base noQuantum n count 0) (cells base noQuantum n count)
      (cells_distinct base noQuantum n count)) .empty
  obtain ⟨second, secondCount⟩ := tree_all_selected (oracles := oracles)
    (outcomeTree (target base noQuantum n count 1) (cells base noQuantum n count)
      (cells_distinct base noQuantum n count)) .empty
  have firstTotal : selectedCount (allowAllocation := allowAllocation) (oracles := oracles)
      base noQuantum n count 0 first = n :=
    firstCount.trans (outcomeTree_width (target base noQuantum n count 0)
      (cells base noQuantum n count) (cells_distinct base noQuantum n count))
  have secondTotal : selectedCount (allowAllocation := allowAllocation) (oracles := oracles)
      base noQuantum n count 1 second = n :=
    secondCount.trans (outcomeTree_width (target base noQuantum n count 1)
      (cells base noQuantum n count) (cells_distinct base noQuantum n count))
  refine ⟨((measured 0, first), (measured 1, second)), ?_⟩
  rw [code_quantumTime, firstTotal, secondTotal]
  split_ifs <;> rfl

/-- The canonical maximum observes precisely the same implementation's complete path type. -/
lemma code_quantumTime_isGreatest :
    IsGreatest (Set.range (code (allowAllocation := allowAllocation) (oracles := oracles)
      base noQuantum n count).quantumTime) (if n = 0 then 0 else 2) := by
  constructor
  · exact code_quantumTime_maximum base noQuantum n count
  · rintro time ⟨path, rfl⟩
    exact code_quantumTime_le base noQuantum n count path

/-- Total native work retains the 2n measurements and exactly the selected X occurrences. -/
lemma code_eventCount
    (path : (code (allowAllocation := allowAllocation) (oracles := oracles)
      base noQuantum n count).Path) :
    ((code (allowAllocation := allowAllocation) base noQuantum n count).eventTrace path).length =
      2 * n + selectedCount base noQuantum n count 0 path.1.2 +
        selectedCount base noQuantum n count 1 path.2.2 := by
  have counted := congrArg (ResourcePool.weightedCount (fun _ => 1))
    (code_resourcePool (allowAllocation := allowAllocation) (oracles := oracles)
      base noQuantum n count path)
  simpa [Circuit.resourcePool, Nat.add_assoc] using counted

/-- The original serial work allowance remains a valid bound on all retained native events. -/
lemma code_eventCount_le
    (path : (code (allowAllocation := allowAllocation) (oracles := oracles)
      base noQuantum n count).Path) :
    ((code (allowAllocation := allowAllocation) base noQuantum n count).eventTrace path).length ≤
      4 * n := by
  rw [code_eventCount]
  have first := selectedCount_le base noQuantum n count 0 path.1.2
  have second := selectedCount_le base noQuantum n count 1 path.2.2
  omega

/-- A retained coarse unit-event bound charges the measured work without claiming exact duration.
-/
lemma code_unitDepth_le
    (path : (code (allowAllocation := allowAllocation) (oracles := oracles)
      base noQuantum n count).Path) :
    (code (allowAllocation := allowAllocation) base noQuantum n count).depth (fun _ => 1) path ≤
      4 * n := by
  have bounded := Circuit.depth_le_weightedCount_of_pool_le
    (code (allowAllocation := allowAllocation) (oracles := oracles) base noQuantum n count)
    (fun _ => 1) _ path (code_resourcePool_le base noQuantum n count path)
  simp only [ZReset.Bank.envelope, ZReset.eventEnvelope, ResourcePool.weightedCount_nsmul,
    ResourcePool.weightedCount_add, ResourcePool.weightedCount_singleton, Nat.mul_one] at bounded
  omega

end

end QuantumAlg.SimonsProblem.FixedSample.Native.ReusedReset
