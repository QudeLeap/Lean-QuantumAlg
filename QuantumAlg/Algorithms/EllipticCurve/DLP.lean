/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.EllipticCurve.DLP.Endpoint
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Endpoint

/-! # Ordinary imports for the original rational-target ECDLP results -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLP

noncomputable section

variable {p : Nat} {E : PrimeFieldShortWeierstrass p}

/-- The original paid algorithm satisfies the public input and output contract. -/
public lemma algorithm_solves (I : ECDLPInstance E)
    (expansion : FiniteCyclicDLP.OrderExpansion I.subgroupOrder)
    (budget : Factoring.FailureBudget) (wellFormed : budget.WellFormed) :
    (algorithm I expansion budget).Solves (problem I expansion budget wellFormed) :=
  rational_complete_correct I expansion budget wellFormed

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLP
