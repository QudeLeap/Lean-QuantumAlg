/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.ClassicalEvents
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Observation.Counts

/-! # The exact sixteen actual granted calls in each paid batch -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))

private lemma batchSetup_query_zero (path : (batchSetup base noQuantum N modulus).Path) :
    ResourcePool.count (groupQuery N) ((batchSetup base noQuantum N modulus).resourcePool path) =
      0 := by
  apply Retry.Finite.Cleanup.count_zero_of_le _ (batchSetup_pool base noQuantum N modulus path)
  rw [ResourcePool.count_add, draw_outside_zero N (groupQuery N) (fun _ => by simp)]
  simp [preparationEventBudget]

private lemma batchRedraw_query_zero (path : (batchRedraw base noQuantum N modulus).Path) :
    ResourcePool.count (groupQuery N) ((batchRedraw base noQuantum N modulus).resourcePool path) =
      0 :=
  Retry.Finite.Cleanup.count_zero_of_le _ (batchRedraw_pool base noQuantum N modulus path)
    (draw_outside_zero N (groupQuery N) (fun _ => by simp))

private lemma seqCount {pre mid post : RuntimeCtx .quantum} {N firstCount secondCount : Nat}
    (first : Circuit (model N) pre mid) (second : Circuit (model N) mid post)
    (path : (first.seq second).Path)
    (before : ResourcePool.count (groupQuery N) (first.resourcePool path.1) = firstCount)
    (after : ResourcePool.count (groupQuery N) (second.resourcePool path.2) = secondCount) :
    ResourcePool.count (groupQuery N) ((first.seq second).resourcePool path) =
      firstCount + secondCount :=
  (Circuit.resourcePool_count_seq first second (groupQuery N) path).trans
    (congrArg₂ Nat.add before after)

private lemma copy_query_zero (index : Fin 16) (path : (Batch.copy base noQuantum N index).Path) :
    ResourcePool.count (groupQuery N) ((Batch.copy base noQuantum N index).resourcePool path) =
      0 := by
  rw [Batch.copy_pool]
  simp [Batch.copyEvent]

private lemma batchFirst_query_count (path : (batchFirstSample base noQuantum N modulus).Path) :
    ResourcePool.count (groupQuery N) ((batchFirstSample base noQuantum N modulus).resourcePool
      path) = 1 := by
  let batchCtx := Batch.context base noQuantum N
  let sampled : Circuit (model N) batchCtx batchCtx := observation base noQuantum N modulus
  let copied := Batch.copy base noQuantum N 0
  exact (seqCount (N := N) sampled copied path
    (sampleBody_query_count (storage base N) (emptyStorage base noQuantum N) N
      (storageModulus base N modulus) (Batch.parameter base N) path.1)
    (copy_query_zero base noQuantum N 0 path.2)).trans rfl

private lemma batchReuse_query_count (index : Fin 16)
    (path : (batchReusedSample base noQuantum N modulus index).Path) :
    ResourcePool.count (groupQuery N)
      ((batchReusedSample base noQuantum N modulus index).resourcePool path) = 1 := by
  let batchCtx := Batch.context base noQuantum N
  let reset : Circuit (model N) batchCtx batchCtx :=
    resetBank (storage base N) (emptyStorage base noQuantum N) N
  let sampled : Circuit (model N) batchCtx batchCtx := observation base noQuantum N modulus
  let copied := Batch.copy base noQuantum N index
  have member := seqCount (N := N) reset sampled path.1
    (Retry.Finite.Cleanup.reset_zero (storage base N) (emptyStorage base noQuantum N) N path.1.1)
    (sampleBody_query_count (storage base N) (emptyStorage base noQuantum N) N
      (storageModulus base N modulus) (Batch.parameter base N) path.1.2)
  exact (seqCount (N := N) (reset.seq sampled) copied path member
    (copy_query_zero base noQuantum N index path.2)).trans rfl

private lemma initialSampling_query_count
    (path : (initialSampleBatch base noQuantum N modulus).Path) :
    ResourcePool.count (groupQuery N)
      ((initialSampleBatch base noQuantum N modulus).resourcePool path) = 16 := by
  let setup := batchSetup base noQuantum N modulus
  let head := batchFirstSample base noQuantum N modulus
  let rest := fun index : Fin 15 => batchReusedSample base noQuantum N modulus index.succ
  let tail := Circuit.forRange 15 rest
  have later := Circuit.forRange_event_count (groupQuery N) 15 rest 1
    (fun index => batchReuse_query_count base noQuantum N modulus index.succ) path.2.2
  exact (seqCount (N := N) setup (head.seq tail) path
    (batchSetup_query_zero base noQuantum N modulus path.1)
    (seqCount (N := N) head tail path.2
      (batchFirst_query_count base noQuantum N modulus path.2.1) later)).trans rfl

private lemma laterSampling_query_count (path : (laterSampleBatch base noQuantum N modulus).Path) :
    ResourcePool.count (groupQuery N)
      ((laterSampleBatch base noQuantum N modulus).resourcePool path) = 16 := by
  let setup := batchRedraw base noQuantum N modulus
  let rest := batchReusedSample base noQuantum N modulus
  let tail := laterObservations base noQuantum N modulus
  have later := Circuit.forRange_event_count (groupQuery N) 16 rest 1
    (batchReuse_query_count base noQuantum N modulus) path.2
  exact (seqCount (N := N) setup tail path (batchRedraw_query_zero base noQuantum N modulus path.1)
    later).trans rfl

variable (input : Input N)

include input in
private lemma batchRecover_query_zero (path : (batchRecover base noQuantum N modulus).Path) :
    ResourcePool.count (groupQuery N)
      ((batchRecover base noQuantum N modulus).resourcePool path) = 0 :=
  Retry.Finite.Cleanup.count_zero_of_le _ (batchRecover_pool_le base noQuantum N modulus input path)
    (recovery_outside_zero (groupQuery N) (fun _ => by simp) N (arithmeticBits N + 1))

include input in
/-- The first actual paid batch grants exactly the original sixteen group calls. -/
lemma initialBatch_query_count (path : (initialBatch base noQuantum N modulus).Path) :
    ResourcePool.count (groupQuery N) ((initialBatch base noQuantum N modulus).resourcePool path) =
      16 := by
  exact (seqCount (N := N) (initialSampleBatch base noQuantum N modulus)
    (batchRecover base noQuantum N modulus) path
    (initialSampling_query_count base noQuantum N modulus path.1)
    (batchRecover_query_zero base noQuantum N modulus input path.2)).trans rfl

include input in
/-- The reused actual paid batch grants exactly the original sixteen group calls. -/
lemma reusedBatch_query_count (path : (reusedBatch base noQuantum N modulus).Path) :
    ResourcePool.count (groupQuery N) ((reusedBatch base noQuantum N modulus).resourcePool path) =
      16 := by
  exact (seqCount (N := N) (laterSampleBatch base noQuantum N modulus)
    (batchRecover base noQuantum N modulus) path
    (laterSampling_query_count base noQuantum N modulus path.1)
    (batchRecover_query_zero base noQuantum N modulus input path.2)).trans rfl

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
