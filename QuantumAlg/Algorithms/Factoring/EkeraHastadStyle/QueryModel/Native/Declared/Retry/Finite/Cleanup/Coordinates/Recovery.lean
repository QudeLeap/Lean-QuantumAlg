/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Cleanup.Coordinates.Batch
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Cleanup.NativeCoordinates
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Recovery.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry
import all QuantumAlg.Core.Execution.Trace
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Program
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Recovery

/-! # Exact queries before and after declared batch recovery -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry.Finite
namespace Cleanup

open Execution

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (input : Input N)

private lemma recovery_zero (path : (Batch.Recovery.into base noQuantum N input).Path) :
    ResourcePool.count (groupQuery N)
      ((Batch.Recovery.into base noQuantum N input).resourcePool path) = 0 :=
  count_zero_of_le _ (Batch.Recovery.recovery_pool base noQuantum N input path)
    (declared_recovery_count_eq_zero (groupQuery N) (fun _ => by simp) N)

private lemma recovery_first_count (path : (Batch.Recovery.first base noQuantum N input).Path) :
    ResourcePool.count (groupQuery N)
      ((Batch.Recovery.first base noQuantum N input).resourcePool path) = 16 := by
  exact (Circuit.resourcePool_count_seq (Batch.code base noQuantum N)
    (Batch.Recovery.into base noQuantum N input) (groupQuery N) path).trans
    ((congrArg₂ Nat.add (batch_count base noQuantum N path.1)
      (recovery_zero base noQuantum N input path.2)).trans (by decide))

private lemma recovery_next_count (path : (Batch.Recovery.next base noQuantum N input).Path) :
    ResourcePool.count (groupQuery N)
      ((Batch.Recovery.next base noQuantum N input).resourcePool path) = 16 := by
  exact (Circuit.resourcePool_count_seq (Batch.nextBatch base noQuantum N)
    (Batch.Recovery.into base noQuantum N input) (groupQuery N) path).trans
    ((congrArg₂ Nat.add (next_batch_count base noQuantum N path.1)
      (recovery_zero base noQuantum N input path.2)).trans (by decide))


end

end Cleanup
end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry.Finite
