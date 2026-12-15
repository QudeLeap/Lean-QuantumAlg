/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.Counts

/-! # Exact original granted-group-query count of the actual complete run -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1))) (input : Input N)

private lemma finalReset_query_zero (path : (finalReset base noQuantum N).Path) :
    ResourcePool.count (groupQuery N) ((finalReset base noQuantum N).resourcePool path) = 0 :=
  Retry.Finite.Cleanup.reset_zero (Batch.storageContext (Retry.callerContext base N) N)
    (Batch.storage_empty (Retry.callerContext base N) (Retry.caller_empty base noQuantum N) N)
    N path

private lemma pack_query_zero (path : (Retry.pack base noQuantum N).Path) :
    ResourcePool.count (groupQuery N) ((Retry.pack base noQuantum N).resourcePool path) = 0 := by
  change ResourcePool.count (groupQuery N) (ResourcePool.singleton (Retry.packEvent N)) = 0
  simp [Retry.packEvent]

include input in
private lemma firstCompleted_query_count (path : (firstCompleted base noQuantum N modulus).Path) :
    ResourcePool.count (groupQuery N) ((firstCompleted base noQuantum N modulus).resourcePool
      path) = 16 := by
  let allocate := Native.Retry.Slots.allocate (model := model N) base (modulusBits N)
  let first := initialBatch (Retry.callerContext base N) (Retry.caller_empty base noQuantum N) N
    (retryModulus base N modulus)
  let select := Retry.select base noQuantum N
  let pack := Retry.pack base noQuantum N
  let reset := finalReset base noQuantum N
  have allocated : ResourcePool.count (groupQuery N) (allocate.resourcePool path.1.1.1) = 0 :=
    ResourcePool.count_zero _
  have sampled := initialBatch_query_count (Retry.callerContext base N)
    (Retry.caller_empty base noQuantum N) N (retryModulus base N modulus) input path.1.1.2.1
  have selected := Retry.Finite.Cleanup.select_zero base noQuantum N path.1.1.2.2
  have started := seqCount (N := N) allocate (first.seq select) path.1.1 allocated
    (seqCount (N := N) first select path.1.1.2 sampled selected)
  have retained := seqCount (N := N) (allocate.seq (first.seq select)) pack path.1 started
    (pack_query_zero base noQuantum N path.1.2)
  exact (seqCount (N := N) ((allocate.seq (first.seq select)).seq pack) reset path retained
    (finalReset_query_zero base noQuantum N path.2)).trans rfl

include input in
private lemma nextCompleted_query_count (path : (nextCompleted base noQuantum N modulus).Path) :
    ResourcePool.count (groupQuery N) ((nextCompleted base noQuantum N modulus).resourcePool
      path) = 16 := by
  let next := reusedBatch (Retry.callerContext base N) (Retry.caller_empty base noQuantum N) N
    (retryModulus base N modulus)
  let select := Retry.select base noQuantum N
  let pack := Retry.pack base noQuantum N
  let reset := finalReset base noQuantum N
  have sampled := reusedBatch_query_count (Retry.callerContext base N)
    (Retry.caller_empty base noQuantum N) N (retryModulus base N modulus) input path.1.1.1
  have selected := seqCount (N := N) next select path.1.1 sampled
    (Retry.Finite.Cleanup.select_zero base noQuantum N path.1.1.2)
  have retained := seqCount (N := N) (next.seq select) pack path.1 selected
    (pack_query_zero base noQuantum N path.1.2)
  exact (seqCount (N := N) ((next.seq select).seq pack) reset path retained
    (finalReset_query_zero base noQuantum N path.2)).trans rfl

include input in
private lemma completedRun_query_count (count : Nat)
    (path : (completedRun base noQuantum N modulus count).code.Path) :
    ResourcePool.count (groupQuery N)
      ((completedRun base noQuantum N modulus count).code.resourcePool path) = 16 * count := by
  cases count with
  | zero => exact ResourcePool.count_zero _
  | succ count =>
    let first := firstCompleted base noQuantum N modulus
    let step := fun _ : Fin count => nextCompleted base noQuantum N modulus
    let tail := Circuit.forRange count step
    have earlier := firstCompleted_query_count base noQuantum N modulus input path.1
    have later := Circuit.forRange_event_count (groupQuery N) count step 16
      (fun _ => nextCompleted_query_count base noQuantum N modulus input) path.2
    exact (seqCount (N := N) first tail path earlier later).trans (by omega)

include input in
/-- Every actual completed path grants exactly sixteen calls per requested batch. -/
lemma borrowedRun_query_count (count : Nat)
    (path : (borrowedRun base noQuantum N count).code.Path) :
    ResourcePool.count (groupQuery N) ((borrowedRun base noQuantum N count).code.resourcePool
      path) = 16 * count :=
  completedRun_query_count (borrowedContext base N) (borrowedContext_empty base noQuantum N) N
    (borrowedModulus base N) input count path

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
