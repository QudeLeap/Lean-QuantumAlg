/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.ClassicalEvents
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.Sample.QuantumTime

/-! # Unchanged quantum-time allowance for the same actual borrowed-modulus bank -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

private abbrev quantumClock (N : Nat) : Resource.Event (model N) → Nat :=
  Resource.Event.quantumDuration

private lemma stageQuantumTime_le (N : Nat) :
    stageQuantumTime N ≤ memberQuantumTimeBound N := by
  have original := declaredSample_memberDuration_quantum_le N
  simpa only [memberDuration, stageQuantumTime, canonicalPrep, canonicalReadout,
    DepthExpr.depthEval, Resource.Event.quantumDuration, Nat.mul_zero, Nat.add_zero, add_assoc]
    using original

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))

private lemma batchFirst_quantumTime_le
    (path : (batchFirstSample base noQuantum N modulus).Path) :
    (batchFirstSample base noQuantum N modulus).quantumTime path ≤ memberQuantumTimeBound N := by
  have sampled := sampleBody_quantumTime (storage base N) (emptyStorage base noQuantum N) N
    (storageModulus base N modulus) (Batch.parameter base N) path.1
  change (observation base noQuantum N modulus).quantumTime path.1 + 0 ≤ _
  rw [Nat.add_zero, sampled]
  exact stageQuantumTime_le N

private lemma batchReuse_quantumTime_le (index : Fin 16)
    (path : (batchReusedSample base noQuantum N modulus index).Path) :
    (batchReusedSample base noQuantum N modulus index).quantumTime path ≤
      resetQuantumTime N + memberQuantumTimeBound N := by
  have reset := declaredReuse_reset_quantumTime_le (storage base N) (emptyStorage base noQuantum N)
    N path.1.1
  have sampled := sampleBody_quantumTime (storage base N) (emptyStorage base noQuantum N) N
    (storageModulus base N modulus) (Batch.parameter base N) path.1.2
  change ((resetBank (storage base N) (emptyStorage base noQuantum N) N).quantumTime path.1.1 +
    (observation base noQuantum N modulus).quantumTime path.1.2) + 0 ≤ _
  rw [Nat.add_zero, sampled]
  exact Nat.add_le_add reset (stageQuantumTime_le N)

private lemma batchSetup_quantumTime_zero (path : (batchSetup base noQuantum N modulus).Path) :
    (batchSetup base noQuantum N modulus).quantumTime path = 0 := by
  change (batchSetup base noQuantum N modulus).depth Resource.Event.quantumDuration path = 0
  apply Nat.eq_zero_of_le_zero
  have bounded := batchSetup_depth base noQuantum N modulus (quantumClock N) path
  simpa only [quantumClock, draw_quantumWeight_zero, preparationDuration,
    Resource.Event.quantumDuration, ite_self, Nat.add_zero] using bounded

private lemma observations_range_quantumTime_le (count : Nat) (indices : Fin count → Fin 16)
    (path : (Circuit.forRange count fun index =>
      batchReusedSample base noQuantum N modulus (indices index)).Path) :
    (Circuit.forRange count fun index =>
      batchReusedSample base noQuantum N modulus (indices index)).quantumTime path ≤
      count * (resetQuantumTime N + memberQuantumTimeBound N) := by
  have bounded := Circuit.forRange_depth_le_sum count (fun index =>
    batchReusedSample base noQuantum N modulus (indices index)) (quantumClock N)
    (fun _ => resetQuantumTime N + memberQuantumTimeBound N)
    (fun index => batchReuse_quantumTime_le base noQuantum N modulus (indices index)) path
  change (Circuit.forRange count fun index =>
    batchReusedSample base noQuantum N modulus (indices index)).depth (quantumClock N) path ≤ _
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    using bounded

private lemma initialSampling_quantumTime_le
    (path : (initialSampleBatch base noQuantum N modulus).Path) :
    (initialSampleBatch base noQuantum N modulus).quantumTime path ≤
      16 * memberQuantumTimeBound N + 15 * resetQuantumTime N := by
  let tail := Circuit.forRange 15 (fun index =>
    batchReusedSample base noQuantum N modulus index.succ)
  have first := batchFirst_quantumTime_le base noQuantum N modulus path.2.1
  have after : tail.quantumTime path.2.2 ≤ 15 * (resetQuantumTime N + memberQuantumTimeBound N) :=
    observations_range_quantumTime_le base noQuantum N modulus 15 Fin.succ path.2.2
  change (batchSetup base noQuantum N modulus).quantumTime path.1 +
    ((batchFirstSample base noQuantum N modulus).quantumTime path.2.1 +
      tail.quantumTime path.2.2) ≤ _
  rw [batchSetup_quantumTime_zero, Nat.zero_add]
  omega

private lemma laterSampling_quantumTime_le
    (path : (laterSampleBatch base noQuantum N modulus).Path) :
    (laterSampleBatch base noQuantum N modulus).quantumTime path ≤
      16 * memberQuantumTimeBound N + 16 * resetQuantumTime N := by
  let redraw := batchRedraw base noQuantum N modulus
  have later : (laterObservations base noQuantum N modulus).quantumTime path.2 ≤
      16 * (resetQuantumTime N + memberQuantumTimeBound N) :=
    observations_range_quantumTime_le base noQuantum N modulus 16 id path.2
  have drawnZero : redraw.quantumTime path.1 = 0 :=
    Nat.eq_zero_of_le_zero ((Circuit.depth_le_weightedCount_of_pool_le redraw
      (quantumClock N) (drawPool N) path.1 (batchRedraw_pool base noQuantum N modulus path.1)
      ).trans_eq (draw_quantumWeight_zero N))
  change redraw.quantumTime path.1 + (laterObservations base noQuantum N modulus).quantumTime
    path.2 ≤ _
  rw [drawnZero, Nat.zero_add]
  omega

variable (input : Input N)

private lemma runtimeQuantumTime_eq_zero {execution : ExecutionModel}
    {pre post : RuntimeCtx execution.kind} (code : Circuit execution pre post)
    (path : code.Path) (allowance : ResourcePool execution)
    (bounded : code.resourcePool path ≤ allowance)
    (silent : ResourcePool.weightedCount Resource.Event.quantumDuration allowance = 0) :
    code.quantumTime path = 0 := by
  change code.depth Resource.Event.quantumDuration path = 0
  exact Nat.eq_zero_of_le_zero ((Circuit.depth_le_weightedCount_of_pool_le code
    Resource.Event.quantumDuration allowance path bounded).trans_eq silent)

include input in
private lemma batchRecover_quantumTime_zero (path : (batchRecover base noQuantum N modulus).Path) :
    (batchRecover base noQuantum N modulus).quantumTime path = 0 :=
  runtimeQuantumTime_eq_zero (batchRecover base noQuantum N modulus) path (recoveryEventBudget N)
    (batchRecover_pool_le base noQuantum N modulus input path) (recovery_quantumWeight_zero N)

include input in
/-- The actual first sampling and recovery preserve the original quantum-time allowance. -/
lemma initialBatch_quantumTime_le (path : (initialBatch base noQuantum N modulus).Path) :
    (initialBatch base noQuantum N modulus).quantumTime path ≤
      16 * memberQuantumTimeBound N + 15 * resetQuantumTime N := by
  change (initialSampleBatch base noQuantum N modulus).quantumTime path.1 +
    (batchRecover base noQuantum N modulus).quantumTime path.2 ≤ _
  rw [batchRecover_quantumTime_zero base noQuantum N modulus input, Nat.add_zero]
  exact initialSampling_quantumTime_le base noQuantum N modulus path.1

include input in
/-- The actual same-bank reuse and recovery preserve the original quantum-time allowance. -/
lemma reusedBatch_quantumTime_le (path : (reusedBatch base noQuantum N modulus).Path) :
    (reusedBatch base noQuantum N modulus).quantumTime path ≤
      16 * memberQuantumTimeBound N + 16 * resetQuantumTime N := by
  change (laterSampleBatch base noQuantum N modulus).quantumTime path.1 +
    (batchRecover base noQuantum N modulus).quantumTime path.2 ≤ _
  rw [batchRecover_quantumTime_zero base noQuantum N modulus input, Nat.add_zero]
  exact laterSampling_quantumTime_le base noQuantum N modulus path.1

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
