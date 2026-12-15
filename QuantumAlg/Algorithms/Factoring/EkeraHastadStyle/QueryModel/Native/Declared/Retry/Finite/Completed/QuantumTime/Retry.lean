/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Completed.QuantumTime.Retry.Paths
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Costs
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Recovery.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Reuse.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.Sample
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.ClassicalCoordinates
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting
import all QuantumAlg.Primitives.QFT.Native.Inverse.Depth
import all QuantumAlg.Core.Execution.Time
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Scope.Resources

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.Sample.QuantumTime
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Completed.QuantumTime.Coordinates
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Completed.QuantumTime.Batch

/-! # Quantum time of the actual recovery and selection segments -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared

open Execution ClassicalRoutines.FirstAccepted.Direct

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (input : Input N)

namespace Batch.Recovery

private lemma recovery_quantumTime_zero (path : (into base noQuantum N input).Path) :
    (into base noQuantum N input).quantumTime path = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact (Circuit.depth_le_weightedCount_of_pool_le (into base noQuantum N input)
    Resource.Event.quantumDuration
    (LatticeFixedBatchRecoveryMachine.eventEnvelope (model := model N) N) path
    (recovery_pool base noQuantum N input path)).trans_eq
      (recovery_quantumWeight_zero N)

private lemma first_quantumTime_le (path : (first base noQuantum N input).Path) :
    (first base noQuantum N input).quantumTime path ≤
      16 * memberQuantumTimeBound N + 15 * resetQuantumTime N := by
  change (Batch.code base noQuantum N).quantumTime path.1 +
    (into base noQuantum N input).quantumTime path.2 ≤ _
  rw [recovery_quantumTime_zero, Nat.add_zero]
  exact Batch.first_quantumTime_le base noQuantum N path.1

private lemma next_quantumTime_le (path : (next base noQuantum N input).Path) :
    (next base noQuantum N input).quantumTime path ≤
      16 * memberQuantumTimeBound N + 16 * resetQuantumTime N := by
  change (Batch.nextBatch base noQuantum N).quantumTime path.1 +
    (into base noQuantum N input).quantumTime path.2 ≤ _
  rw [recovery_quantumTime_zero, Nat.add_zero]
  exact Batch.next_quantumTime_le base noQuantum N path.1

end Batch.Recovery

namespace Retry

private lemma selection_quantumTime_zero (path : (select base noQuantum N).Path) :
    (select base noQuantum N).quantumTime path = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact (selection_depth base noQuantum N Resource.Event.quantumDuration path).trans_eq
    (selection_quantumWeight_zero N)

private lemma first_quantumTime_le (path : (first base noQuantum N input).Path) :
    (first base noQuantum N input).quantumTime path ≤
      16 * memberQuantumTimeBound N + 15 * resetQuantumTime N := by
  rw [first_quantumTime_parts base noQuantum N input path]
  have selected := selection_quantumTime_zero base noQuantum N path.2.2
  have bounded := Batch.Recovery.first_quantumTime_le (callerContext base N)
    (caller_empty base noQuantum N) N input path.2.1
  exact (Nat.zero_add _).trans_le
    ((Nat.add_le_add bounded (Nat.le_of_eq selected)).trans_eq (Nat.add_zero _))

private lemma next_quantumTime_le (path : (next base noQuantum N input).Path) :
    (next base noQuantum N input).quantumTime path ≤
      16 * memberQuantumTimeBound N + 16 * resetQuantumTime N := by
  rw [next_quantumTime_parts base noQuantum N input path]
  have selected := selection_quantumTime_zero base noQuantum N path.2
  have bounded := Batch.Recovery.next_quantumTime_le (callerContext base N)
    (caller_empty base noQuantum N) N input path.1
  exact (Nat.add_le_add bounded (Nat.le_of_eq selected)).trans_eq (Nat.add_zero _)

end Retry

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared
