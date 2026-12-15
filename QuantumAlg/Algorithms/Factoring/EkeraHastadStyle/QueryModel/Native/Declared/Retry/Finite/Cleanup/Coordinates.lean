/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Cleanup.Coordinates.Next.Pool
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Cleanup.Coordinates.Completed.Pool
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Cleanup
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Reuse
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Cleanup.Coordinates.First
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Cleanup.Coordinates.Recovery
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Cleanup.NativeCoordinates
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Cleanup.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Layout
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Recovery
import all QuantumAlg.Core.Execution.Trace

/-! # Exact group queries of the completed declared retry primitives -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry.Finite
namespace Cleanup

open Execution

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (input : Input N)

private lemma first_count (path : (Retry.first base noQuantum N input).Path) :
    ResourcePool.count (groupQuery N)
      ((Retry.first base noQuantum N input).resourcePool path) = 16 :=
  first_retry_group_count base noQuantum N input path

private lemma next_count (path : (Retry.next base noQuantum N input).Path) :
    ResourcePool.count (groupQuery N)
      ((Retry.next base noQuantum N input).resourcePool path) = 16 := by
  rw [Retry.next_resourcePool_split base noQuantum N input path, ResourcePool.count_add]
  have recovered := recovery_next_count (Retry.callerContext base N)
    (Retry.caller_empty base noQuantum N) N input path.1
  have selected := select_zero base noQuantum N path.2
  exact (congrArg₂ Nat.add recovered selected).trans (by decide)

private lemma terminal_reset_zero (path : (reset base noQuantum N).Path) :
    ResourcePool.count (groupQuery N)
      ((reset base noQuantum N).resourcePool path) = 0 :=
  reset_zero (Batch.storageContext (Retry.callerContext base N) N)
    (Batch.storage_empty (Retry.callerContext base N)
      (Retry.caller_empty base noQuantum N) N) N path

attribute [local irreducible] reset

/-- Each further physically completed batch pays exactly sixteen granted
group queries; its selector pack and bank reset add no query. -/
lemma nextCompleted_query_count
    (path : (nextCompletedCode base noQuantum N input).Path) :
    ResourcePool.count (groupQuery N)
      ((nextCompletedCode base noQuantum N input).resourcePool path) = 16 := by
  have packed : ResourcePool.count (groupQuery N)
      ((Retry.pack base noQuantum N).resourcePool path.1.2) = 0 := by
    change ResourcePool.count (groupQuery N) (ResourcePool.singleton (Retry.packEvent N)) = 0
    simp only [Retry.packEvent, ResourcePool.count_singleton, reduceCtorEq, ite_false]
  rw [next_completed_resourcePool_split base noQuantum N input path,
    ResourcePool.count_add, ResourcePool.count_add]
  have sampled := next_count base noQuantum N input path.1.1
  have resetCount := terminal_reset_zero base noQuantum N path.2
  exact (congrArg₂ Nat.add (congrArg₂ Nat.add sampled packed) resetCount).trans (by decide)

end

end Cleanup
end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry.Finite
