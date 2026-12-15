/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.QuantumTime

/-! # The actual first and reused completed batch times -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1))) (input : Input N)

private lemma first_time_bound (sampled selected reset member resetCap : Nat)
    (sampledBound : sampled ≤ 16 * member + 15 * resetCap)
    (selectedZero : selected = 0) (resetBound : reset ≤ resetCap) :
    ((0 + (sampled + selected)) + 0) + reset ≤ 16 * member + 16 * resetCap := by omega

private lemma reused_time_bound (sampled selected reset member resetCap : Nat)
    (sampledBound : sampled ≤ 16 * member + 16 * resetCap)
    (selectedZero : selected = 0) (resetBound : reset ≤ resetCap) :
    (sampled + selected + 0) + reset ≤ 16 * member + 17 * resetCap := by omega

private lemma selectionBudget_quantumWeight_zero (N : Nat) :
    ResourcePool.weightedCount Resource.Event.quantumDuration
      (Retry.selectionEventBudget N) = 0 := by
  simp [Retry.selectionEventBudget, ClassicalRoutines.FirstAccepted.Direct.Optional.eventEnvelope,
    ClassicalRoutines.FirstAccepted.Direct.copyTrace, Resource.Event.quantumDuration]

private lemma selection_quantumTime_zero (path : (Retry.select base noQuantum N).Path) :
    (Retry.select base noQuantum N).quantumTime path = 0 :=
  Nat.eq_zero_of_le_zero
    ((Circuit.depth_le_weightedCount_of_pool_le (Retry.select base noQuantum N)
      (quantumClock N) (Retry.selectionEventBudget N) path
      (Retry.selection_pool base noQuantum N path)).trans_eq (selectionBudget_quantumWeight_zero N))

private lemma finalReset_quantumTime_le (path : (finalReset base noQuantum N).Path) :
    (finalReset base noQuantum N).quantumTime path ≤ resetQuantumTime N :=
  declaredReuse_reset_quantumTime_le (Batch.storageContext (Retry.callerContext base N) N)
    (Batch.storage_empty (Retry.callerContext base N) (Retry.caller_empty base noQuantum N) N)
    N path

include input in
private lemma firstCompleted_quantumTime_le
    (path : (firstCompleted base noQuantum N modulus).Path) :
    (firstCompleted base noQuantum N modulus).quantumTime path ≤
      16 * memberQuantumTimeBound N + 16 * resetQuantumTime N := by
  let first := initialBatch (Retry.callerContext base N) (Retry.caller_empty base noQuantum N) N
    (retryModulus base N modulus)
  have sampled : first.quantumTime path.1.1.2.1 ≤
      16 * memberQuantumTimeBound N + 15 * resetQuantumTime N :=
    initialBatch_quantumTime_le (Retry.callerContext base N)
      (Retry.caller_empty base noQuantum N) N (retryModulus base N modulus) input path.1.1.2.1
  have selected := selection_quantumTime_zero base noQuantum N path.1.1.2.2
  have reset := finalReset_quantumTime_le base noQuantum N path.2
  change ((0 + (first.quantumTime path.1.1.2.1 +
    (Retry.select base noQuantum N).quantumTime path.1.1.2.2)) + 0) +
    (finalReset base noQuantum N).quantumTime path.2 ≤ _
  exact first_time_bound _ _ _ _ _ sampled selected reset

include input in
private lemma nextCompleted_quantumTime_le (path : (nextCompleted base noQuantum N modulus).Path) :
    (nextCompleted base noQuantum N modulus).quantumTime path ≤
      16 * memberQuantumTimeBound N + 17 * resetQuantumTime N := by
  let next := reusedBatch (Retry.callerContext base N) (Retry.caller_empty base noQuantum N) N
    (retryModulus base N modulus)
  have sampled : next.quantumTime path.1.1.1 ≤
      16 * memberQuantumTimeBound N + 16 * resetQuantumTime N :=
    reusedBatch_quantumTime_le (Retry.callerContext base N)
      (Retry.caller_empty base noQuantum N) N (retryModulus base N modulus) input path.1.1.1
  have selected := selection_quantumTime_zero base noQuantum N path.1.1.2
  have reset := finalReset_quantumTime_le base noQuantum N path.2
  change ((next.quantumTime path.1.1.1 +
    (Retry.select base noQuantum N).quantumTime path.1.1.2) + 0) +
    (finalReset base noQuantum N).quantumTime path.2 ≤ _
  exact reused_time_bound _ _ _ _ _ sampled selected reset

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
