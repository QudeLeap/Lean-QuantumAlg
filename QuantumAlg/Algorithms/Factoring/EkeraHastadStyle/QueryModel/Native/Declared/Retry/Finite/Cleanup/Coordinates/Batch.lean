/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Cleanup.NativeCoordinates
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.ClassicalCoordinates
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.Projection
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Resources
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Resources
import all QuantumAlg.Core.Execution.Trace
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Program
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Layout
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Program
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Reuse
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.Sample.Budget

/-! # Exact query count of the original first and reused observation batches -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry.Finite
namespace Cleanup

open Execution

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat)

private lemma source_zero : ResourcePool.count (groupQuery N)
    (Batch.sourceEventBudget N) = 0 :=
  declared_source_count_eq_zero (groupQuery N) (fun _ => by simp) N

private lemma setup_zero (path : (Batch.setup base noQuantum N).Path) :
    ResourcePool.count (groupQuery N)
      ((Batch.setup base noQuantum N).resourcePool path) = 0 := by
  apply count_zero_of_le _ (Batch.setup_pool base noQuantum N path)
  simp only [Batch.setupEventBudget, ResourcePool.count_add, source_zero]
  simp [preparationEventBudget]

private lemma redraw_zero (path : (Batch.redraw base noQuantum N).Path) :
    ResourcePool.count (groupQuery N)
      ((Batch.redraw base noQuantum N).resourcePool path) = 0 :=
  count_zero_of_le _ (Batch.redraw_pool base noQuantum N path) (source_zero N)

private lemma copy_zero (index : Fin 16)
    (path : (Batch.copy base noQuantum N index).Path) :
    ResourcePool.count (groupQuery N)
      ((Batch.copy base noQuantum N index).resourcePool path) = 0 := by
  rw [Batch.copy_pool]
  simp [Batch.copyEvent]

private lemma originalBody_groupQueryCount (parameter : CInputRef base (ParameterShape N))
    (path : (body base noQuantum N parameter).Path) :
    ResourcePool.count (groupQuery N) ((body base noQuantum N parameter).resourcePool path) =
      1 :=
  (declaredSample_body_quantumCount base noQuantum N parameter (groupQuery N)
    (fun _ different => by cases different) path).trans (member_query N)

private lemma reused_count (index : Fin 16)
    (path : (Batch.reusedSample base noQuantum N index).Path) :
    ResourcePool.count (groupQuery N)
      ((Batch.reusedSample base noQuantum N index).resourcePool path) = 1 := by
  have sampled : ResourcePool.count (groupQuery N)
      ((body (Batch.storageContext base N) (Batch.storage_empty base noQuantum N) N
        (Batch.parameter base N)).resourcePool path.1.2) = 1 :=
    originalBody_groupQueryCount (Batch.storageContext base N)
      (Batch.storage_empty base noQuantum N) N (Batch.parameter base N) path.1.2
  exact (Circuit.resourcePool_count_seq
    (reuse (Batch.storageContext base N) (Batch.storage_empty base noQuantum N) N
      (Batch.parameter base N)) (Batch.copy base noQuantum N index) (groupQuery N) path).trans
    ((congrArg₂ Nat.add
      ((Circuit.resourcePool_count_seq
        (resetBank (Batch.storageContext base N) (Batch.storage_empty base noQuantum N) N)
        (body (Batch.storageContext base N) (Batch.storage_empty base noQuantum N) N
          (Batch.parameter base N)) (groupQuery N) path.1).trans
        (congrArg₂ Nat.add
          (reset_zero (Batch.storageContext base N) (Batch.storage_empty base noQuantum N) N
            path.1.1) sampled))
      (copy_zero base noQuantum N index path.2)).trans (by decide))

private lemma first_batch_count (path : (Batch.firstBatch base noQuantum N).Path) :
    ResourcePool.count (groupQuery N)
      ((Batch.firstBatch base noQuantum N).resourcePool path) = 16 := by
  have tail := Circuit.forRange_event_count (groupQuery N) 15
    (fun index => Batch.reusedSample base noQuantum N index.succ) 1
    (fun index => reused_count base noQuantum N index.succ) path.2
  have observed := originalBody_groupQueryCount (Batch.storageContext base N)
    (Batch.storage_empty base noQuantum N) N (Batch.parameter base N) path.1.1
  have head := (Circuit.resourcePool_count_seq
    (body (Batch.storageContext base N) (Batch.storage_empty base noQuantum N) N
      (Batch.parameter base N)) (Batch.copy base noQuantum N 0) (groupQuery N) path.1).trans
    (congrArg₂ Nat.add observed (copy_zero base noQuantum N 0 path.1.2))
  exact (Circuit.resourcePool_count_seq
    ((body (Batch.storageContext base N) (Batch.storage_empty base noQuantum N) N
      (Batch.parameter base N)).seq (Batch.copy base noQuantum N 0))
    (Circuit.forRange 15 (fun index => Batch.reusedSample base noQuantum N index.succ))
    (groupQuery N) path).trans ((congrArg₂ Nat.add head tail).trans (by decide))

private lemma batch_count (path : (Batch.code base noQuantum N).Path) :
    ResourcePool.count (groupQuery N)
      ((Batch.code base noQuantum N).resourcePool path) = 16 := by
  exact (Circuit.resourcePool_count_seq (Batch.setup base noQuantum N)
    (Batch.firstBatch base noQuantum N) (groupQuery N) path).trans
    ((congrArg₂ Nat.add (setup_zero base noQuantum N path.1)
      (first_batch_count base noQuantum N path.2)).trans (by decide))

private lemma next_batch_count (path : (Batch.nextBatch base noQuantum N).Path) :
    ResourcePool.count (groupQuery N)
      ((Batch.nextBatch base noQuantum N).resourcePool path) = 16 := by
  have tail := Circuit.forRange_event_count (groupQuery N) 16
    (Batch.reusedSample base noQuantum N) 1
    (reused_count base noQuantum N) path.2
  exact (Circuit.resourcePool_count_seq (Batch.redraw base noQuantum N)
    (Circuit.forRange 16 (Batch.reusedSample base noQuantum N)) (groupQuery N) path).trans
    ((congrArg₂ Nat.add (redraw_zero base noQuantum N path.1) tail).trans (by decide))
end

end Cleanup
end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry.Finite
