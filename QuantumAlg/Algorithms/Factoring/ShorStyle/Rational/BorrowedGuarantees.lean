/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Run.State
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Run.Success
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Calibration
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Real.CapacityInput
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.ScalarLedger
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.CapacitySpace
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.CommonCoordinates

/-! # The counted borrowed execution retains its original success and restoration contracts -/

namespace QuantumAlg.Factoring.ShorStyle.Rational

open Canonical Canonical.DeclaredSource.Runtime Execution
open RealTarget.CapacityInput

noncomputable section

/-- The complete actual output meets the original source's unmodified success target. -/
lemma borrowed_run_success (width : Nat) (positive : 0 < width) (target : Real)
    (targetPositive : 0 < target) {Reference : Register}
    (environment : (CapacityQuery.model width).Environment) (witness : Witness width)
    (original : OracleInput (CapacityQuery.model width).classicalOracles (pre width) Reference)
    (legal : valid environment witness original.caller.localState) :
    ENNReal.ofReal (1 - target) ≤
      PMF.toOuterMeasure ((atTargetRun width positive target).relationalDistribution
        environment original) {pair | CapacityLoop.AcceptedFactor witness.factors pair.2} := by
  have represented := supported_modulus witness environment original legal
  have granted := legal.1
  subst environment
  let actual := atTargetRun width positive target
  have projection :
      PMF.toOuterMeasure
          (actual.relationalDistribution (CapacityQuery.environment (bounds witness)) original)
          {pair | CapacityLoop.AcceptedFactor witness.factors pair.2} =
        PMF.toOuterMeasure
          (actual.outputDistribution (CapacityQuery.environment (bounds witness)) original)
          {value | CapacityLoop.AcceptedFactor witness.factors value} := by
    simp only [AlgorithmRun.relationalDistribution, AlgorithmRun.outputDistribution,
      PMF.toOuterMeasure_map_apply]
    rfl
  dsimp only [actual] at projection
  rw [projection]
  exact rational_output_success (pre width) (noQuantum width) witness.factors
    (bounds witness) positive (modulusRef width) target targetPositive original represented

/-- The borrowed modulus is restored together with its complete input reference correlations. -/
lemma borrowed_run_restores (width : Nat) (positive : 0 < width) (target : Real)
    {Reference : Register} (environment : (CapacityQuery.model width).Environment)
    (original : OracleInput (CapacityQuery.model width).classicalOracles (pre width) Reference) :
    (atTargetRun width positive target).RestoresBorrowed environment original :=
  (atTargetRun width positive target).restoresBorrowed_of_noBorrowedQuantum
    (environment := environment) (noBorrowedQuantum width) original

/-- The original positive rational count agrees with the same runtime program's actual count. -/
lemma borrowed_rational_count {N : Nat} (source : Canonical.Input N)
    (budget : FailureBudget) (admitted : budget.WellFormed) :
    targetCount (modulusBits N) budget.value = retryCount N budget :=
  (effectiveTarget_count source.modulusBits_pos (budget.value_pos admitted)).symm.trans
    (effectiveTarget_original_count source budget admitted)

/-- At the rational upper endpoint, the same code still executes one charged attempt. -/
lemma borrowed_count_unit (width : Nat) (positive : 0 < width) : targetCount width 1 = 1 := by
  simp only [targetCount, CapacityCalibration.shorCount_zero_of_one_le positive le_rfl]
  decide

end

end QuantumAlg.Factoring.ShorStyle.Rational
