/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.Complete.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Selector.Resources

/-! # All-path native event allowances for the same actual completed EH program -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

private abbrev roundTailPool (N : Nat) : ResourcePool (model N) :=
  Retry.selectionEventBudget N + ResourcePool.singleton (Retry.packEvent N) + resetEventBudget N

/-- The fixed first batch uses the old selection, packing and terminal reset. -/
def firstCompletedPool (N : Nat) : ResourcePool (model N) :=
  initialBatchEventBudget N + roundTailPool N

/-- The fixed later batch reuses that same physical bank and complete cleanup. -/
def nextCompletedPool (N : Nat) : ResourcePool (model N) :=
  reusedBatchEventBudget N + roundTailPool N

/-- Only the original retained result is created at zero count, without an event. -/
def completedEventBudget (N : Nat) : Nat → ResourcePool (model N)
  | 0 => 0
  | k + 1 => firstCompletedPool N + ResourcePool.scale k (nextCompletedPool N)

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1))) (input : Input N)

private lemma completedSuffix_pool_le {pre : RuntimeCtx .quantum}
    (before : Circuit (model N) pre (Retry.context base noQuantum N))
    (allowance : ResourcePool (model N))
    (path : ((before.seq (Retry.select base noQuantum N)).seq
      (Retry.pack base noQuantum N)).Path)
    (bounded : before.resourcePool path.1.1 ≤ allowance) :
    ((before.seq (Retry.select base noQuantum N)).seq (Retry.pack base noQuantum N)).resourcePool
      path ≤ (allowance + Retry.selectionEventBudget N) +
        ResourcePool.singleton (Retry.packEvent N) := by
  have selected := LatticeFixedBatchRecoveryMachine.seq_pool_le before
    (Retry.select base noQuantum N) path.1 bounded (Retry.selection_pool base noQuantum N path.1.2)
  have packed : (Retry.pack base noQuantum N).resourcePool path.2 =
      ResourcePool.singleton (Retry.packEvent N) := rfl
  exact LatticeFixedBatchRecoveryMachine.seq_pool_le _ _ path selected packed.le

private lemma finalReset_pool_le (path : (finalReset base noQuantum N).Path) :
    (finalReset base noQuantum N).resourcePool path ≤ resetEventBudget N :=
  declaredReuse_reset_resourcePool_le (Batch.storageContext (Retry.callerContext base N) N)
    (Batch.storage_empty (Retry.callerContext base N) (Retry.caller_empty base noQuantum N) N)
    N path

include input in
private lemma firstCompleted_pool_le (path : (firstCompleted base noQuantum N modulus).Path) :
    (firstCompleted base noQuantum N modulus).resourcePool path ≤ firstCompletedPool N := by
  let allocate := Native.Retry.Slots.allocate (model := model N) base (modulusBits N)
  let first := initialBatch (Retry.callerContext base N) (Retry.caller_empty base noQuantum N) N
    (retryModulus base N modulus)
  let select := Retry.select base noQuantum N
  let pack := Retry.pack base noQuantum N
  let reset := finalReset base noQuantum N
  have allocated : allocate.resourcePool path.1.1.1 = 0 := rfl
  have sampled := initialBatch_pool_le (Retry.callerContext base N)
    (Retry.caller_empty base noQuantum N) N (retryModulus base N modulus) input path.1.1.2.1
  have selected := Retry.selection_pool base noQuantum N path.1.1.2.2
  have packed : pack.resourcePool path.1.2 = ResourcePool.singleton (Retry.packEvent N) := rfl
  have resetBound := finalReset_pool_le base noQuantum N path.2
  have body := LatticeFixedBatchRecoveryMachine.seq_pool_le first select path.1.1.2 sampled selected
  have started := LatticeFixedBatchRecoveryMachine.seq_pool_le allocate (first.seq select)
    path.1.1 allocated.le body
  have recorded := LatticeFixedBatchRecoveryMachine.seq_pool_le _ pack path.1 started packed.le
  refine (LatticeFixedBatchRecoveryMachine.seq_pool_le _ reset path recorded resetBound).trans_eq ?_
  unfold firstCompletedPool roundTailPool
  rw [zero_add]
  ac_rfl

include input in
private lemma nextCompleted_pool_le (path : (nextCompleted base noQuantum N modulus).Path) :
    (nextCompleted base noQuantum N modulus).resourcePool path ≤ nextCompletedPool N := by
  let next := reusedBatch (Retry.callerContext base N) (Retry.caller_empty base noQuantum N) N
    (retryModulus base N modulus)
  have sampled := reusedBatch_pool_le (Retry.callerContext base N)
    (Retry.caller_empty base noQuantum N) N (retryModulus base N modulus) input path.1.1.1
  have selected := completedSuffix_pool_le base noQuantum N next
    (reusedBatchEventBudget N) path.1 sampled
  have bounded := LatticeFixedBatchRecoveryMachine.seq_pool_le _
    (finalReset base noQuantum N) path selected (finalReset_pool_le base noQuantum N path.2)
  refine bounded.trans_eq ?_
  unfold nextCompletedPool roundTailPool
  ac_rfl

include input in
/-- Every path of the actual zero or positive run pays its one independent native budget. -/
lemma completedRun_pool_le (count : Nat)
    (path : (completedRun base noQuantum N modulus count).code.Path) :
    (completedRun base noQuantum N modulus count).code.resourcePool path ≤
      completedEventBudget N count := by
  cases count with
  | zero => exact le_rfl
  | succ count =>
    let first := firstCompleted base noQuantum N modulus
    let step := fun _ : Fin count => nextCompleted base noQuantum N modulus
    let tail := Circuit.forRange count step
    have later := Circuit.forRange_pool_le count step (nextCompletedPool N)
      (fun _ => nextCompleted_pool_le base noQuantum N modulus input) path.2
    exact LatticeFixedBatchRecoveryMachine.seq_pool_le first tail path
      (firstCompleted_pool_le base noQuantum N modulus input path.1) later

include input in
/-- The real borrowed-modulus entry uses exactly the same independent native pool. -/
lemma borrowedRun_pool_le (count : Nat) (path : (borrowedRun base noQuantum N count).code.Path) :
    (borrowedRun base noQuantum N count).code.resourcePool path ≤ completedEventBudget N count :=
  completedRun_pool_le (borrowedContext base N) (borrowedContext_empty base noQuantum N) N
    (borrowedModulus base N) input count path

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
