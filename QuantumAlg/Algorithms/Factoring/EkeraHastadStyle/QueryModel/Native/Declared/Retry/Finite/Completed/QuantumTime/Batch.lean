/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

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

/-! # Quantum time of the original first and reused observation batches -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared

open Execution ClassicalRoutines.FirstAccepted.Direct

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (input : Input N)

namespace Batch

private lemma reused_quantumTime_le (index : Fin 16)
    (path : (reusedSample base noQuantum N index).Path) :
    (reusedSample base noQuantum N index).quantumTime path ≤
      resetQuantumTime N + memberQuantumTimeBound N := by
  change (reuse (storageContext base N) (storage_empty base noQuantum N)
    N (parameter base N)).quantumTime path.1 + 0 ≤ _
  exact (Nat.add_zero _).trans_le
    ((declaredReuse_quantumTime_le (storageContext base N)
      (storage_empty base noQuantum N) N (parameter base N) path.1).trans
      (Nat.add_le_add_left (declaredSample_memberDuration_quantum_le N) _))

private lemma firstBatch_quantumTime_le
    (path : (firstBatch base noQuantum N).Path) :
    (firstBatch base noQuantum N).quantumTime path ≤
      16 * memberQuantumTimeBound N + 15 * resetQuantumTime N := by
  have tail := Circuit.forRange_depth_le_sum 15
    (fun index => reusedSample base noQuantum N index.succ)
    Resource.Event.quantumDuration
    (fun _ => resetQuantumTime N + memberQuantumTimeBound N)
    (fun index => reused_quantumTime_le base noQuantum N index.succ) path.2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at tail
  have exactTime := declaredSample_body_quantumTime (storageContext base N)
    (storage_empty base noQuantum N) N (parameter base N) path.1.1
  have projected : StoredOperands.stageQuantumTime N =
      memberDuration N Resource.Event.quantumDuration := by
    simp only [StoredOperands.stageQuantumTime, memberDuration, DepthExpr.depthEval,
      Resource.Event.quantumDuration, Nat.mul_zero, Nat.add_zero, Nat.add_assoc]
  have first : (body (storageContext base N) (storage_empty base noQuantum N)
      N (parameter base N)).depth Resource.Event.quantumDuration path.1.1 ≤
      memberQuantumTimeBound N :=
    (exactTime.trans projected).trans_le (declaredSample_memberDuration_quantum_le N)
  change (body (storageContext base N) (storage_empty base noQuantum N)
      N (parameter base N)).depth Resource.Event.quantumDuration path.1.1 + 0 +
    (Circuit.forRange 15
      (fun index => reusedSample base noQuantum N index.succ)).depth
        Resource.Event.quantumDuration path.2 ≤ _
  calc
    _ ≤ (memberQuantumTimeBound N + 0) +
        15 * (resetQuantumTime N + memberQuantumTimeBound N) :=
      Nat.add_le_add (Nat.add_le_add_right first 0) tail
    _ = _ := by ring

private lemma first_quantumTime_le (path : (code base noQuantum N).Path) :
    (code base noQuantum N).quantumTime path ≤
      16 * memberQuantumTimeBound N + 15 * resetQuantumTime N := by
  have setupBound := setup_depth base noQuantum N Resource.Event.quantumDuration path.1
  have sourceZero := source_quantumWeight_zero N
  have setupZero : (setup base noQuantum N).quantumTime path.1 = 0 := by
    change (setup base noQuantum N).depth Resource.Event.quantumDuration path.1 = 0
    apply Nat.eq_zero_of_le_zero
    simpa only [sourceDurationBudget, sourceZero, preparationDuration,
      Resource.Event.quantumDuration, ite_self, Nat.zero_add] using setupBound
  change (setup base noQuantum N).quantumTime path.1 +
    (firstBatch base noQuantum N).quantumTime path.2 ≤ _
  rw [setupZero, Nat.zero_add]
  exact firstBatch_quantumTime_le base noQuantum N path.2

private lemma next_quantumTime_le (path : (nextBatch base noQuantum N).Path) :
    (nextBatch base noQuantum N).quantumTime path ≤
      16 * memberQuantumTimeBound N + 16 * resetQuantumTime N := by
  have head := Circuit.depth_le_weightedCount_of_pool_le (redraw base noQuantum N)
    Resource.Event.quantumDuration (sourceEventBudget N) path.1
    (redraw_pool base noQuantum N path.1)
  rw [source_quantumWeight_zero N] at head
  have tail := Circuit.forRange_depth_le_sum 16 (reusedSample base noQuantum N)
    Resource.Event.quantumDuration
    (fun _ => resetQuantumTime N + memberQuantumTimeBound N)
    (fun index => reused_quantumTime_le base noQuantum N index) path.2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at tail
  change (redraw base noQuantum N).depth Resource.Event.quantumDuration path.1 +
    (Circuit.forRange 16 (reusedSample base noQuantum N)).depth
      Resource.Event.quantumDuration path.2 ≤ _
  nlinarith

end Batch

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared
