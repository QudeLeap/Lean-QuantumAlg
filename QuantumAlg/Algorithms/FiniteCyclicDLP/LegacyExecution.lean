/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Endpoint.Final
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Execution.Seed

/-! # Compatibility API for the all-positive-order fresh-bank circuit -/

namespace QuantumAlg.FiniteCyclicDLP

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G]

/-- Fresh native-dimensional sample banks followed by checked first-success recovery. -/
@[expose] public def algorithm (P : KnownOrderProblem G) :
    Algorithm (OrderExecution.model P) OrderExecution.pre (OrderEndpoint.outputContext P)
      (.option (.unsignedWord (OrderPreparation.width P))) :=
  OrderEndpoint.algorithm P

/-- The original named execution satisfies its complete native problem. -/
public lemma legacy_algorithm_solves (P : KnownOrderProblem G) :
    Algorithm.Solves (algorithm P) (OrderEndpoint.problem P) :=
  OrderEndpoint.algorithm_solves P

end

end QuantumAlg.FiniteCyclicDLP
