/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.FirstAccepted.Direct.Optional.Distribution.Moments
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Completed.First
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Repeated
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Costs
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Cleanup.Resources

/-!
# Two canonical completed EH batches

The canonical first-plus-one-reused execution preserves the explicit
chronological two-source reference law. Both real packs and physical resets
remain in its event and serial-depth budgets, while the maximum of its two
actual complete segment depths has the separate maximum allowance.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry.Finite
namespace Cleanup

open Execution ClassicalRoutines.FirstAccepted.Direct

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (input : Input N)

private lemma sourceWeight_eq
    (weight : (LatticeBatchRecoveryOutput.OutputShape N).Value → ℂ) :
    (∑ selected : (LatticeBatchRecoveryOutput.OutputShape N).Value,
      ((((sampledBatchOutputPMF input).map LatticeBatchRecoveryOutput.outputValue)
        selected).toReal : ℂ) * weight selected) =
    ∑ source : (Batch.resultShape N).Value,
      ((Batch.sourceDistribution input source).toReal : ℂ) *
        weight (Batch.SourceRecovery.packedValue source) := by
  have pushed := PMF.sum_map_toReal_mul
    (Batch.sourceDistribution input) (Batch.SourceRecovery.packedValue (N := N)) weight
  rw [Batch.SourceRecovery.sourceDistribution_map_packedValue input] at pushed
  exact pushed

private lemma sourceWeight_two
    (weight : (LatticeBatchRecoveryOutput.OutputShape N).Value → ℂ) :
    Optional.Distribution.moment
        ((sampledBatchOutputPMF input).map LatticeBatchRecoveryOutput.outputValue)
        (1 + 1) .optionNone weight =
      ∑ first : (Batch.resultShape N).Value,
        ((Batch.sourceDistribution input first).toReal : ℂ) *
          ∑ second : (Batch.resultShape N).Value,
            ((Batch.sourceDistribution input second).toReal : ℂ) *
              weight (Optional.retainValue
                (Batch.SourceRecovery.packedValue first)
                (Batch.SourceRecovery.packedValue second)) := by
  let distribution : PMF (LatticeBatchRecoveryOutput.OutputShape N).Value :=
    (sampledBatchOutputPMF input).map (LatticeBatchRecoveryOutput.outputValue (N := N))
  have single (selected : (LatticeBatchRecoveryOutput.OutputShape N).Value) :
      Optional.Distribution.moment distribution 1 selected weight =
        ∑ second : (Batch.resultShape N).Value,
          ((Batch.sourceDistribution input second).toReal : ℂ) *
            weight (Optional.retainValue selected (Batch.SourceRecovery.packedValue second)) := by
    rw [Optional.Distribution.moment_succ distribution 0]
    simp only [Optional.Distribution.moment_zero]
    exact sourceWeight_eq N input
      (fun candidate => weight (Optional.retainValue selected candidate))
  rw [Optional.Distribution.moment_succ distribution 1]
  refine (sourceWeight_eq N input
    (fun selected => Optional.Distribution.moment distribution 1 selected weight)).trans ?_
  exact Finset.sum_congr rfl fun first _ => congrArg (_ * ·) (single _)

/-- Two canonical completed batches obey the full chronological two-source law
at every external-reference matrix coefficient. -/
lemma completedTwo_reference {Reference : Register} {History : Type}
    [Fintype History]
    (state : State base Reference ((model N).HiddenState × History))
    (normalized : state.IsNormalized)
    (weight : (LatticeBatchRecoveryOutput.OutputShape N).Value → ℂ)
    (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((completedCode base noQuantum N input 1).execute (sourceEnvironment input) Reference state)
      (fun entry _ => weight
        (entry.1.read (.storage (Retry.factorRef base noQuantum N).toCStorageRef)))
      left right =
    ExecutionState.referenceFiberSum state
      (fun _ _ => ∑ first : (Batch.resultShape N).Value,
        ((Batch.sourceDistribution input first).toReal : ℂ) *
          ∑ second : (Batch.resultShape N).Value,
            ((Batch.sourceDistribution input second).toReal : ℂ) *
              weight (Optional.retainValue
                (Batch.SourceRecovery.packedValue first)
                (Batch.SourceRecovery.packedValue second)))
      left right := by
  refine (completed_factor_selected_reference base noQuantum N input 1
    state normalized weight left right).trans ?_
  refine (completed_selected_reference base noQuantum N input 1
    state normalized weight left right).trans ?_
  exact congrArg (fun scalar : ℂ =>
    ExecutionState.referenceFiberSum state (fun _ _ => scalar) left right)
    (sourceWeight_two N input weight)

/-- The canonical two-batch path pays both independently completed event pools. -/
lemma completedTwo_resourcePool_le
    (path : (completedCode base noQuantum N input 1).Path) :
    (completedCode base noQuantum N input 1).resourcePool path ≤
      twoCompletedEventBudget N := by
  have budgetEq : completedEventBudget N 1 = twoCompletedEventBudget N := by
    unfold completedEventBudget twoCompletedEventBudget
    rw [ResourcePool.scale, one_nsmul]
  exact (completed_resourcePool_le base noQuantum N input 1 path).trans_eq budgetEq

/-- The same canonical path retains the sum of both complete serial depths. -/
lemma completedTwo_depth_le (duration : Resource.Event (model N) → Nat)
    (path : (completedCode base noQuantum N input 1).Path) :
    (completedCode base noQuantum N input 1).depth duration path ≤
      twoCompletedDurationBudget N duration := by
  have budgetEq : completedDurationBudget N 1 duration =
      twoCompletedDurationBudget N duration := by
    unfold completedDurationBudget twoCompletedDurationBudget
    rw [Nat.one_mul]
  exact (completed_depth_le base noQuantum N input 1 duration path).trans_eq budgetEq

/-- The two actual complete segment depths obey their maximum allowance,
separately from the whole-run serial sum. -/
lemma completedTwo_maxBatchDepth_le (duration : Resource.Event (model N) → Nat)
    (path : (completedCode base noQuantum N input 1).Path) :
    max ((firstCompletedAlgorithm base noQuantum input).run.code.depth duration path.1)
      ((nextCompletedCode base noQuantum N input).depth duration path.2.1) ≤
        twoCompletedMaximumBatchBudget N duration := by
  exact max_le
    ((firstCompleted_depth_le base noQuantum input duration path.1).trans
      (le_max_left _ _))
    ((nextCompleted_depth_le base noQuantum N input duration path.2.1).trans
      (le_max_right _ _))

end

end Cleanup
end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry.Finite
