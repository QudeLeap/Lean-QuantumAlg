/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Completed.QuantumTime.Completed.Paths
public import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.Sample.QuantumTime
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

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Completed.QuantumTime.Retry

/-! # Independent quantum time of every completed declared EH batch -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared

open Execution ClassicalRoutines.FirstAccepted.Direct

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (input : Input N)

namespace Retry

namespace Finite.Cleanup

/-- Every completed member and every internal or terminal reset is charged in order. -/
public def completedQuantumTimeBudget (N laterCount : Nat) : Nat :=
  16 * (laterCount + 1) * memberQuantumTimeBound N +
    (16 + 17 * laterCount) * resetQuantumTime N

private lemma reset_quantumTime_le (path : (reset base noQuantum N).Path) :
    (reset base noQuantum N).quantumTime path ≤ resetQuantumTime N :=
  declaredReuse_reset_quantumTime_le (Batch.storageContext (Retry.callerContext base N) N)
    (Batch.storage_empty (Retry.callerContext base N) (Retry.caller_empty base noQuantum N) N)
    N path

private lemma firstCompleted_quantumTime_le
    (path : (firstCompletedAlgorithm base noQuantum input).run.code.Path) :
    (firstCompletedAlgorithm base noQuantum input).run.code.quantumTime path ≤
      16 * memberQuantumTimeBound N + 16 * resetQuantumTime N := by
  have first := Retry.first_quantumTime_le base noQuantum N input path.1.1
  have last := reset_quantumTime_le base noQuantum N path.2
  change (Retry.first base noQuantum N input).quantumTime path.1.1 +
    (0 + 0) + (reset base noQuantum N).quantumTime path.2 ≤ _
  nlinarith

private lemma nextCompleted_quantumTime_le
    (path : (nextCompletedCode base noQuantum N input).Path) :
    (nextCompletedCode base noQuantum N input).quantumTime path ≤
      16 * memberQuantumTimeBound N + 17 * resetQuantumTime N := by
  have first := Retry.next_quantumTime_le base noQuantum N input path.1.1
  have last := reset_quantumTime_le base noQuantum N path.2
  rw [nextCompleted_quantumTime_parts base noQuantum N input path]
  calc
    _ ≤ ((16 * memberQuantumTimeBound N + 16 * resetQuantumTime N) + 0) + resetQuantumTime N :=
      Nat.add_le_add (Nat.add_le_add_right first 0) last
    _ = _ := by ring

/-- The same complete code obeys an independent whole-run quantum bound at every count. -/
lemma declaredCompleted_quantumTime_le (laterCount : Nat)
    (path : (completedCode base noQuantum N input laterCount).Path) :
    (completedCode base noQuantum N input laterCount).quantumTime path ≤
      completedQuantumTimeBudget N laterCount := by
  have tail := Circuit.forRange_depth_le_sum laterCount
    (fun _ => nextCompletedCode base noQuantum N input) Resource.Event.quantumDuration
    (fun _ => 16 * memberQuantumTimeBound N + 17 * resetQuantumTime N)
    (fun _ => nextCompleted_quantumTime_le base noQuantum N input) path.2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at tail
  have first := firstCompleted_quantumTime_le base noQuantum N input path.1
  change (firstCompletedAlgorithm base noQuantum input).run.code.quantumTime path.1 +
    (laterCompletedCode base noQuantum N input laterCount).depth
      Resource.Event.quantumDuration path.2 ≤ _
  calc
    _ ≤ (16 * memberQuantumTimeBound N + 16 * resetQuantumTime N) +
        laterCount * (16 * memberQuantumTimeBound N + 17 * resetQuantumTime N) :=
      Nat.add_le_add first tail
    _ = completedQuantumTimeBudget N laterCount := by
      unfold completedQuantumTimeBudget
      ring

end Finite.Cleanup
end Retry

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared
