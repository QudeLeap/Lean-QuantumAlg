/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.SevenCoordinates
public import QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Scalar.Peripheral
public import QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Calibrated
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.SevenCoordinates
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Scalar.Peripheral
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Calibrated
import all QuantumAlg.Algorithms.Factoring.Common

/-! # The calibrated original ECDLP program and its complete path bounds -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLP

noncomputable section

open Canonical.QueryModel Canonical.QueryModel.Recovery

variable {p : Nat} {E : PrimeFieldShortWeierstrass p}

/-- A well-formed failure budget defines a probability lower bound. -/
public lemma failureThreshold_le_one (budget : Factoring.FailureBudget)
    (wellFormed : budget.WellFormed) : budget.successThreshold ≤ 1 :=
  ENNReal.ofReal_le_one.mpr (sub_le_self 1 (Factoring.FailureBudget.value_nonneg budget wellFormed))

/-- The original public budget selects the complete actual run; no execution witness is supplied. -/
public abbrev algorithm (I : ECDLPInstance E)
    (expansion : FiniteCyclicDLP.OrderExpansion I.subgroupOrder)
    (budget : Factoring.FailureBudget) :
    Algorithm (Sampling.executionModel I) (Sampling.pre I) (Recovery.post I)
      (.option (.unsignedWord (scalarWidth I))) :=
  calibratedWholeAlgorithm I expansion I.subgroupOrder_prime.two_le budget

/-- One complete original ECDLP theorem includes success, state and all scalar resources. -/
public lemma algorithm_solves_with_bounds (I : ECDLPInstance E)
    (expansion : FiniteCyclicDLP.OrderExpansion I.subgroupOrder)
    (budget : Factoring.FailureBudget) (wellFormed : budget.WellFormed) :
    (algorithm I expansion budget).Solves
      (calibratedWholeProblem I expansion I.subgroupOrder_prime.two_le budget wellFormed) ∧
        (∀ path : (algorithm I expansion budget).run.code.Path,
          SevenCoordinateBounds I expansion I.subgroupOrder_prime.two_le budget path) ∧
        (∀ path : (algorithm I expansion budget).run.code.Path,
          PeripheralBounds I expansion I.subgroupOrder_prime.two_le budget path) ∧
        (∀ path : (algorithm I expansion budget).run.code.Path,
          (algorithm I expansion budget).run.code.depth (fun _ => 1) path ≤
            Scalar.wholeRunEvents (fieldWidth E) (scalarWidth I)
              (Canonical.retryCountForBudget I budget)) :=
  ⟨calibratedWholeAlgorithm_solves I expansion I.subgroupOrder_prime.two_le budget wellFormed,
    calibrated_sevenCoordinates I expansion I.subgroupOrder_prime.two_le budget,
    calibrated_peripheralBounds I expansion I.subgroupOrder_prime.two_le budget,
    calibrated_wholeRunDepth_scalar I expansion I.subgroupOrder_prime.two_le budget⟩


end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLP
