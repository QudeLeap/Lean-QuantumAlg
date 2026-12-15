/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Util.FiniteCyclicDLP
public import Mathlib.Data.Nat.Totient
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Amplification.Model
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Endpoint.Scalar
import all QuantumAlg.Core.Execution.Circuit.Weighted
import all QuantumAlg.Core.Execution.Time

/-! # Literal quantum time of the original all-order finite-cyclic DLP run -/

namespace QuantumAlg.FiniteCyclicDLP.OrderEndpoint

open Execution

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G]

/-- The same independent capacity and two-thirds calibration used by the original run. -/
macro "orderedDLPRepeat% " order:term:max : term =>
  `(let r : Nat := $order
    let width := Nat.clog 2 (12 * r)
    let denominator : Nat := 4 * (2 ^ width) ^ 2
    max 1 (Nat.ceil (Real.log 3 /
      Real.log ((denominator : ℝ) / ((denominator - Nat.totient r : Nat) : ℝ)))))

omit [Fintype G] in
lemma orderedDLPRepeat_eq (P : KnownOrderProblem G) :
    orderedDLPRepeat% (P.order) = sampleCount P :=
  (Canonical.retryCount_eq_closedForm P).symm

/-- The parallel sampler's independent quantum-time allowance with the original fit. -/
macro "orderedDLPTime% " order:term:max : term =>
  `(let r : Nat := $order
    let width := Nat.clog 2 (12 * r)
    let repeats := orderedDLPRepeat% $order
    3 + 11 * width + 5 * width.choose 2 + (if width / 2 = 0 then 0 else 3) +
      2 * repeats * width)

private lemma retainedRecovery_quantumTime_zero (P : KnownOrderProblem G)
    (path : (retainedRecovery P).Path) :
    (retainedRecovery P).quantumTime path = 0 := by
  have noQuantum : ResourcePool.weightedCount Resource.Event.quantumDuration
      ((retainedRecovery P).resourcePool path) = 0 := by
    apply ResourcePool.weightedCount_eq_zero_of_mem
    intro event present
    change event ∈ (retainedRecovery P).eventTrace path at present
    rcases retainedRecovery_isClassical P path event present with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have bounded := Circuit.depth_le_weightedCount_of_pool_le (retainedRecovery P)
    Resource.Event.quantumDuration ((retainedRecovery P).resourcePool path) path le_rfl
  rw [noQuantum] at bounded
  exact Nat.eq_zero_of_le_zero bounded

/-- Every complete original path meets the literal sampler bound for quantum time. -/
lemma code_quantumTime_le (P : KnownOrderProblem G) (path : (code P).Path) :
    (code P).quantumTime path ≤ orderedDLPTime% (P.order) := by
  let sample := OrderBatch.code P (sampleCount P) (OrderExecution.canonicalExpansion P)
  change (sample.seq (retainedRecovery P)).Path at path
  change (sample.seq (retainedRecovery P)).quantumTime path ≤ _
  rcases path with ⟨left, right⟩
  rw [Circuit.quantumTime_seq, retainedRecovery_quantumTime_zero, Nat.add_zero]
  have bound : sample.quantumTime left ≤ samplingTimeLimit P := by
    simpa only [sample, OrderBatch.code_depth, samplingTimeLimit] using
      sample.quantumTime_le_unitDepth left
  refine bound.trans ((samplingTimeLimit_le_width P).trans ?_)
  let width := OrderPreparation.width P
  let samplerWork := 3 + 11 * width + 5 * width.choose 2 + (if width / 2 = 0 then 0 else 3)
  change samplerWork + 2 * sampleCount P * width ≤
    samplerWork + 2 * (orderedDLPRepeat% (P.order)) * width
  exact (congrArg (fun repeats : Nat => samplerWork + 2 * repeats * width)
    (orderedDLPRepeat_eq P).symm).le

end

end QuantumAlg.FiniteCyclicDLP.OrderEndpoint
