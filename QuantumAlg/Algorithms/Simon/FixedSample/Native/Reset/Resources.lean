/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Simon.FixedSample.Native.Reset
import all QuantumAlg.Components.Gates.ClassicalMask.Outcome.Resources
import all QuantumAlg.Components.Gates.ClassicalMask.Outcome.Size
import all QuantumAlg.Primitives.ZReset.Bank
import all QuantumAlg.Core.Execution.Time
import all QuantumAlg.Core.Execution.Trace.Boundary
import all QuantumAlg.Core.Execution.Circuit.Weighted
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting

/-!
# Actual resources of Simon's two reusable reset batches

Both batches retain every real measurement and selected X event. Their
corrections occupy at most two quantum layers in total, and an empty bank
has no quantum duration. Every visited context is the original context:
the old additional one-bit reset workspace is absent.
-/

namespace QuantumAlg.SimonsProblem.FixedSample.Native.ReusedReset

open Execution Gate.ClassicalMask

noncomputable section

variable {allowAllocation : Bool} {oracles : OracleModel}
variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (n count : Nat)

/-- Count native X occurrences on the complete path of the fixed parallel tree. -/
def selectedCount (half : Fin 2)
    (path : (selected (allowAllocation := allowAllocation) (oracles := oracles)
      base noQuantum n count half).Path) : Nat :=
  (outcomeTree (target base noQuantum n count half) (cells base noQuantum n count)
    (cells_distinct base noQuantum n count)).xCount oracles BitWord.model .empty path

/-- Each real target contributes at most one native X occurrence. -/
lemma selectedCount_le (half : Fin 2)
    (path : (selected (allowAllocation := allowAllocation) (oracles := oracles)
      base noQuantum n count half).Path) :
    selectedCount base noQuantum n count half path ≤ n :=
  (Tree.xCount_le_width oracles BitWord.model _ .empty path).trans_eq
    (outcomeTree_width (target base noQuantum n count half) (cells base noQuantum n count)
      (cells_distinct base noQuantum n count))

/-- Direct outcome controls emit exactly the actual selected X gates and no classical copy. -/
lemma selected_resourcePool (half : Fin 2)
    (path : (selected (allowAllocation := allowAllocation) (oracles := oracles)
      base noQuantum n count half).Path) :
    (selected (allowAllocation := allowAllocation) base noQuantum n count half).resourcePool path =
      selectedCount base noQuantum n count half path •
        ResourcePool.singleton (model := nativeModel oracles) (.gate .singleQubit) :=
  Tree.code_resourcePool oracles BitWord.model _ .empty path

/-- One actual batch retains all n measurements and every selected native X occurrence. -/
lemma batch_resourcePool (half : Fin 2)
    (path : (batch (allowAllocation := allowAllocation) (oracles := oracles)
      base noQuantum n count half).Path) :
    (batch (allowAllocation := allowAllocation) base noQuantum n count half).resourcePool path =
      n • ResourcePool.singleton (model := nativeModel oracles) (.measurement (2 : ℕ+)) +
        selectedCount base noQuantum n count half path.2 •
          ResourcePool.singleton (model := nativeModel oracles) (.gate .singleQubit) := by
  change (measure (allowAllocation := allowAllocation) base noQuantum n count half).resourcePool
    path.1 + (selected (allowAllocation := allowAllocation)
      base noQuantum n count half).resourcePool path.2 = _
  have measured := QubitReadouts.measurement_resources (allowAllocation := allowAllocation)
    (gates := AlgorithmGate.model) (oracles := oracles) (operations := BitWord.model)
    (services := .empty) (positions base noQuantum n count half)
    (qubits base noQuantum n count half) (cells base noQuantum n count) path.1
  exact congrArg₂ (· + ·) measured (selected_resourcePool base noQuantum n count half path.2)

private lemma selected_depth_le (half : Fin 2)
    (path : (selected (allowAllocation := allowAllocation) (oracles := oracles)
      base noQuantum n count half).Path) :
    (selected (allowAllocation := allowAllocation) base noQuantum n count half).quantumTime path ≤
      if n = 0 then 0 else 1 := by
  have one :
      (selected (allowAllocation := allowAllocation) base noQuantum n count half).quantumTime
        path ≤ 1 := Tree.code_quantumTime_le oracles BitWord.model _ .empty path
  by_cases empty : n = 0
  · have countZero : selectedCount base noQuantum n count half path = 0 := by
      have bounded := selectedCount_le base noQuantum n count half path
      omega
    have bounded := Circuit.depth_le_weightedCount_of_pool_le
      (selected (allowAllocation := allowAllocation) (oracles := oracles)
        base noQuantum n count half) Resource.Event.quantumDuration _ path le_rfl
    rw [selected_resourcePool, countZero] at bounded
    simpa [Circuit.quantumTime, empty] using bounded
  · simpa only [ite_eq_right empty] using one

/-- Each nonempty batch executes at most one actual conditional quantum layer. -/
lemma batch_quantumTime_le (half : Fin 2)
    (path : (batch (allowAllocation := allowAllocation) (oracles := oracles)
      base noQuantum n count half).Path) :
    (batch (allowAllocation := allowAllocation) base noQuantum n count half).quantumTime path ≤
      if n = 0 then 0 else 1 := by
  have measured :
      (measure (allowAllocation := allowAllocation) (oracles := oracles)
        base noQuantum n count half).quantumTime path.1 = 0 := by
    refine (Circuit.measurementSequence_depth (allowAllocation := allowAllocation)
      (readouts base noQuantum n count half) Resource.Event.quantumDuration path.1).trans ?_
    simp [Circuit.zEvent, Resource.Event.quantumDuration]
  change (measure (allowAllocation := allowAllocation) base noQuantum n count half).quantumTime
    path.1 + (selected (allowAllocation := allowAllocation)
      base noQuantum n count half).quantumTime path.2 ≤ _
  rw [measured, Nat.zero_add]
  exact selected_depth_le base noQuantum n count half path.2

/-- The same physical bank needs at most two correction layers, and zero at width zero. -/
lemma code_quantumTime_le
    (path : (code (allowAllocation := allowAllocation) (oracles := oracles)
      base noQuantum n count).Path) :
    (code (allowAllocation := allowAllocation) base noQuantum n count).quantumTime path ≤
      if n = 0 then 0 else 2 := by
  change (batch (allowAllocation := allowAllocation) base noQuantum n count 0).quantumTime path.1 +
    (batch (allowAllocation := allowAllocation) base noQuantum n count 1).quantumTime path.2 ≤ _
  have first := batch_quantumTime_le base noQuantum n count 0 path.1
  have second := batch_quantumTime_le base noQuantum n count 1 path.2
  by_cases empty : n = 0
  · simp only [ite_eq_left empty] at first second ⊢
    omega
  · simp only [ite_eq_right empty] at first second ⊢
    omega

/-- Both batches retain exactly 2n measurements and their two actual selected X counts. -/
lemma code_resourcePool
    (path : (code (allowAllocation := allowAllocation) (oracles := oracles)
      base noQuantum n count).Path) :
    (code (allowAllocation := allowAllocation) base noQuantum n count).resourcePool path =
      (2 * n) • ResourcePool.singleton (model := nativeModel oracles) (.measurement (2 : ℕ+)) +
        (selectedCount base noQuantum n count 0 path.1.2 +
          selectedCount base noQuantum n count 1 path.2.2) •
            ResourcePool.singleton (model := nativeModel oracles) (.gate .singleQubit) := by
  change (batch (allowAllocation := allowAllocation) base noQuantum n count 0).resourcePool path.1 +
    (batch (allowAllocation := allowAllocation) base noQuantum n count 1).resourcePool path.2 = _
  rw [batch_resourcePool, batch_resourcePool, Nat.two_mul, add_nsmul, add_nsmul]
  ac_rfl

/-- The independent original 2n-wire event envelope still bounds the actual optimized reset. -/
lemma code_resourcePool_le
    (path : (code (allowAllocation := allowAllocation) (oracles := oracles)
      base noQuantum n count).Path) :
    (code (allowAllocation := allowAllocation) base noQuantum n count).resourcePool path ≤
      ZReset.Bank.envelope (oracles := oracles) (2 * n) BitWord.model := by
  rw [code_resourcePool, ResourcePool.le_iff_count]
  intro event
  simp only [ZReset.Bank.envelope, ZReset.eventEnvelope, nsmul_add,
    ResourcePool.count_add, ResourcePool.count_nsmul]
  have first := selectedCount_le base noQuantum n count 0 path.1.2
  have second := selectedCount_le base noQuantum n count 1 path.2.2
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  omega

private lemma batch_visited (half : Fin 2)
    (path : (batch (allowAllocation := allowAllocation) (oracles := oracles)
      base noQuantum n count half).Path) (visited : RuntimeCtx .quantum)
    (present : visited ∈ (batch (allowAllocation := allowAllocation)
      base noQuantum n count half).visitedContexts path) :
    visited = context base noQuantum n count := by
  change visited ∈ List.append (α := RuntimeCtx .quantum)
    ((Circuit.measurementSequence (allowAllocation := allowAllocation)
      (gates := AlgorithmGate.model) (oracles := oracles) (operations := BitWord.model)
      (classicalOracles := .empty)
      (readouts base noQuantum n count half)).visitedContexts path.1)
    [context base noQuantum n count] at present
  rw [Circuit.measurementSequence_visitedContexts] at present
  rcases List.mem_append.mp present with measured | correction
  · exact (List.mem_replicate.mp measured).2
  · exact List.mem_singleton.mp correction

private lemma code_visited
    (path : (code (allowAllocation := allowAllocation) (oracles := oracles)
      base noQuantum n count).Path) (visited : RuntimeCtx .quantum)
    (present : visited ∈ (code (allowAllocation := allowAllocation)
      base noQuantum n count).visitedContexts path) :
    visited = context base noQuantum n count := by
  rcases List.mem_append.mp present with first | second
  · exact batch_visited base noQuantum n count 0 path.1 visited first
  · exact batch_visited base noQuantum n count 1 path.2 visited second

/-- The reset has exactly the original resident context, with no additional scratch bit. -/
lemma code_peakResidentSpace
    (path : (code (allowAllocation := allowAllocation) (oracles := oracles)
      base noQuantum n count).Path) :
    (code (allowAllocation := allowAllocation) base noQuantum n count).peakResidentSpace path =
      (context base noQuantum n count).residentSpace := by
  apply le_antisymm
  · apply Circuit.peakResidentSpace_le_of_visited
    intro visited present
    rw [code_visited base noQuantum n count path visited present]
  · exact Circuit.input_residentSpace_le_peak _ path

/-- The same original storage roles give the exact auxiliary peak without reset workspace. -/
lemma code_peakAuxiliarySpace
    (path : (code (allowAllocation := allowAllocation) (oracles := oracles)
      base noQuantum n count).Path) :
    (code (allowAllocation := allowAllocation) base noQuantum n count).peakAuxiliarySpace path =
      (context base noQuantum n count).auxiliarySpace := by
  apply le_antisymm
  · apply Circuit.peakAuxiliarySpace_le_of_visited
    intro visited present
    rw [code_visited base noQuantum n count path visited present]
  · exact Circuit.input_auxiliarySpace_le_peak _ path

/-- Both fixed arms and the physical scope nodes contribute to the linear correction size. -/
lemma selected_size (half : Fin 2) :
    (selected (allowAllocation := allowAllocation) (oracles := oracles)
      base noQuantum n count half).size = 6 * n + 3 :=
  outcomeCorrection_size (target base noQuantum n count half) (cells base noQuantum n count)
    (cells_distinct base noQuantum n count) oracles BitWord.model .empty

private lemma measurements_size {ctx : RuntimeCtx .quantum} (items : List (ZReadout ctx)) :
    (Circuit.measurementSequence (allowAllocation := allowAllocation) (gates := AlgorithmGate.model)
      (oracles := oracles) (operations := BitWord.model) (classicalOracles := .empty)
      items).size = 2 * items.length + 1 := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
      change 1 + 1 + (Circuit.measurementSequence (allowAllocation := allowAllocation)
        (gates := AlgorithmGate.model) (oracles := oracles) (operations := BitWord.model)
        (classicalOracles := .empty) tail).size = 2 * (tail.length + 1) + 1
      rw [ih]
      omega

/-- Ordered measurements and the fixed correction have a linear complete stored size. -/
lemma batch_size (half : Fin 2) :
    (batch (allowAllocation := allowAllocation) (oracles := oracles)
      base noQuantum n count half).size = 8 * n + 5 := by
  have measured :
      (measure (allowAllocation := allowAllocation) (oracles := oracles)
        base noQuantum n count half).size = 2 * n + 1 := by
    simpa only [measure, readouts, QubitReadouts.readouts, List.length_ofFn] using
      measurements_size (allowAllocation := allowAllocation) (oracles := oracles)
        (readouts base noQuantum n count half)
  change 1 + (measure (allowAllocation := allowAllocation) (oracles := oracles)
    base noQuantum n count half).size +
      (selected (allowAllocation := allowAllocation) base noQuantum n count half).size = _
  rw [measured, selected_size]
  omega

/-- Both real reset batches retain every stored arm in a total size of sixteen nodes per qubit. -/
lemma code_size :
    (code (allowAllocation := allowAllocation) (oracles := oracles)
      base noQuantum n count).size = 16 * n + 11 := by
  change 1 + (batch (allowAllocation := allowAllocation) (oracles := oracles)
    base noQuantum n count 0).size +
      (batch (allowAllocation := allowAllocation) base noQuantum n count 1).size = _
  rw [batch_size, batch_size]
  omega

end

end QuantumAlg.SimonsProblem.FixedSample.Native.ReusedReset
