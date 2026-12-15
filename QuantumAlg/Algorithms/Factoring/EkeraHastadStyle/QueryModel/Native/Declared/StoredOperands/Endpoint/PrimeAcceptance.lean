/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Population
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Success.Sampled
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Selection.Decode
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Success.Specification
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Finite.Calibration

/-!
# Declared-prime acceptance of the completed EH execution

The original good-key predicate accepts precisely the two declared primes.
The direct completed source law and its supported-factor soundness identify
that event on every actual output distribution, including count zero.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) {N : Nat}

/-- On the completed run, the original declared-prime acceptance mass equals
the populated mass for every count and normalized caller/service/reference input. -/
lemma borrowedRun_primeAcceptance_eq_populated (good : GoodKeyModel N)
    (count : Nat) {Reference : Register}
    (original : Execution.OracleInput (model N).classicalOracles
      (borrowedContext base N) Reference)
    (admitted : count ≠ 0 → admitsModulus base N original.localState) :
    ((borrowedRun base noQuantum N count).outputDistribution
      (sourceEnvironment good.input) original).toOuterMeasure
          {output | NativeRetrySelection.decodeFactor output ∈ NativeBatchSuccess.accepts good} =
      ((borrowedRun base noQuantum N count).outputDistribution
        (sourceEnvironment good.input) original).toOuterMeasure {output | output ≠
        CShape.Value.optionNone} := by
  apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
  ext output
  simp only [Set.mem_inter_iff]
  apply and_congr_left
  intro supported
  cases output with
  | optionNone =>
      change none ∈ NativeBatchSuccess.accepts good ↔
        (CShape.Value.optionNone : (LatticeBatchRecoveryOutput.OutputShape N).Value) ≠ .optionNone
      simp only [NativeBatchSuccess.not_accepts_none, ne_eq, not_true_eq_false]
  | optionSome word =>
      have sound := borrowedRun_some_sound base noQuantum good.input count
        original admitted word supported
      have declared := good.semiprime.nontrivial_factor_eq_declared
        sound.1 sound.2.1 sound.2.2
      exact iff_of_true ((NativeBatchSuccess.accepts_some good).mpr declared)
        (by intro impossible; cases impossible)

/-- The same completed output meets the original good-key finite success floor
for the original declared-prime event, with zero included. -/
lemma borrowedRun_primeAcceptance_ge (good : GoodKeyModel N)
    (count : Nat) {Reference : Register}
    (original : Execution.OracleInput (model N).classicalOracles
      (borrowedContext base N) Reference)
    (admitted : count ≠ 0 → admitsModulus base N original.localState) :
    1 - (1 - NativeBatchSuccess.successFloor good.bitWidth) ^ count ≤
      ((borrowedRun base noQuantum N count).outputDistribution
        (sourceEnvironment good.input) original).toOuterMeasure
        {output | NativeRetrySelection.decodeFactor output ∈ NativeBatchSuccess.accepts good} := by
  rw [borrowedRun_primeAcceptance_eq_populated base noQuantum good count original admitted,
    borrowedRun_populatedProbability base noQuantum good.input count original admitted]
  exact tsub_le_tsub_left (pow_le_pow_left' (NativeBatchSuccess.sampled_none_le good) count) 1

/-- Calibration retains the original conditional half-target for the declared
primes on this actual completed execution. -/
lemma borrowedRun_primeAcceptance_ge_halfTarget (good : GoodKeyModel N)
    (η : Real) (etaPositive : 0 < η) {Reference : Register}
    (original : Execution.OracleInput (model N).classicalOracles
      (borrowedContext base N) Reference)
    (admitted : NativeFiniteRetry.Calibration.retryCount η ≠ 0 →
      admitsModulus base N original.localState) :
    1 - ENNReal.ofReal (η / 2) ≤
      ((borrowedRun base noQuantum N
        (NativeFiniteRetry.Calibration.retryCount η)).outputDistribution (sourceEnvironment
          good.input) original).toOuterMeasure
        {output | NativeRetrySelection.decodeFactor output ∈ NativeBatchSuccess.accepts good} := by
  exact (tsub_le_tsub_left
    (NativeFiniteRetry.Calibration.retryBatchFailure_le_halfTarget
      good.effective η etaPositive) 1).trans
    (borrowedRun_primeAcceptance_ge base noQuantum good
      (NativeFiniteRetry.Calibration.retryCount η) original admitted)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
