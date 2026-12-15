/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Physical
public import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Context
public import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Output.Layout
public import QuantumAlg.Core.Algorithm.AlgorithmRun
public import QuantumAlg.Core.Execution.Input.Oracle
public import QuantumAlg.Core.Base.Accounting.Weighted
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Specification
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Resources

/-! # Public types for observations of the same stored-modulus run -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)

/-- The actual caller context extends the existing store by the borrowed modulus. -/
public def callerContext (base : RuntimeCtx .quantum) (N : Nat) : RuntimeCtx .quantum :=
  borrowedContext base N

include noQuantum in
/-- Adding the stored modulus leaves the quantum wires of the caller unchanged. -/
public lemma callerContext_empty : (callerContext base N).quantumWires = [] :=
  borrowedContext_empty base noQuantum N

/-- The actual completed run observed by the public resource and success results. -/
public def storedRun (count : Nat) :
    AlgorithmRun (model N) (callerContext base N)
      (Retry.Finite.context (callerContext base N) (callerContext_empty base noQuantum N) N count)
      (LatticeBatchRecoveryOutput.OutputShape N) :=
  borrowedRun base noQuantum N count

/-- Admission requires the supplied modulus in every supported local input block. -/
public def admission
    (state : ExecutionState (Store (callerContext base N) × (model N).HiddenState)
      (callerContext base N).register) : Prop :=
  admitsModulus base N state

/-- Independent native allowance, including all paid input operations and recovery. -/
public def nativeEvents (N count : Nat) : ResourcePool (model N) :=
  completedEventBudget N count

/-- The more expensive of a first batch and a reuse batch, including all paid operations. -/
public def maximumPaidBatchBudget (N : Nat) (duration : Resource.Event (model N) → Nat) : Nat :=
  max (ResourcePool.weightedCount duration (firstCompletedPool N))
    (ResourcePool.weightedCount duration (nextCompletedPool N))

/-- Count the first batch exactly once. A zero-batch run has no event. -/
lemma nativeEvents_weightedCount_le_batches (count : Nat)
    (duration : Resource.Event (model N) → Nat) :
    ResourcePool.weightedCount duration (nativeEvents N count) ≤
      count * maximumPaidBatchBudget N duration := by
  cases count with
  | zero => simp [nativeEvents, completedEventBudget]
  | succ k =>
    simp only [nativeEvents, completedEventBudget, ResourcePool.scale,
      ResourcePool.weightedCount_add, ResourcePool.weightedCount_nsmul, maximumPaidBatchBudget]
    rw [Nat.succ_mul, Nat.add_comm (ResourcePool.weightedCount duration (firstCompletedPool N))]
    exact Nat.add_le_add (Nat.mul_le_mul_left k (le_max_right _ _)) (le_max_left _ _)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
