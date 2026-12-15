/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Endpoint
public import QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Endpoint.Results
public import QuantumAlg.Algorithms.FiniteCyclicDLP.LegacyExecution
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Endpoint.Literal.Contract
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Endpoint.Literal.Recovery.Syntax
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Endpoint.Literal.Time
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Execution.Seed

/-! # Finite-cyclic discrete logarithms -/

namespace QuantumAlg.FiniteCyclicDLP

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G]

/-- The original fresh-bank solver for every positive known order.

**Input.** The specified order and group action fix the public geometry.
The executable state starts with no input cells, and the secret is used
in the correctness relation.

**Output.** The checked native word of the logarithm, carried in an option.

**Resource budget.** Each independent sample owns its original exponent
qubits and one native-dimensional group system. The allowance includes
the retained measurements, subsequent paid recovery, and all stored
syntax of the same execution.

**Success.** The output contains the exact logarithm with probability at
least two thirds.

**Source.** [Sho95, source.tex:1713-1984]. -/
@[expose] public def problem (P : KnownOrderProblem G) :
    Problem (OrderExecution.model P) OrderExecution.pre (OrderEndpoint.outputContext P)
      (.option (.unsignedWord (OrderPreparation.width P))) where
  Witness := FiniteCyclicDLP.Input P
  valid := fun environment _ _ => environment = OrderExecution.sourceEnvironment P
  initialization := fun _ _ _ => True
  accepts := fun _ secret => OrderEndpoint.accepts secret
  successLB := fun _ _ => OrderEndpoint.successLowerBound
  states := fun _ _ => []
  resources := orderedDLPLiteralBudget% G P
    (orderedDLPRecoveryField% events P (Nat.clog 2 (12 * P.order)) (orderedDLPRepeat% (P.order)))
  quantumTimeLimit := orderedDLPTime% (P.order)

private lemma problem_eq_literalProblem (P : KnownOrderProblem G) :
    problem P = OrderEndpoint.literalProblem P := by
  have recovery :=
    orderedDLPRecoveryField% equality P (Nat.clog 2 (12 * P.order)) (orderedDLPRepeat% (P.order))
  change OrderEndpoint.recoveryWidthBudget P (Nat.clog 2 (12 * P.order))
    (orderedDLPRepeat% (P.order)) = _ at recovery
  unfold problem OrderEndpoint.literalProblem
  rw [recovery]

private lemma complete_correct (P : KnownOrderProblem G) :
    Algorithm.Solves (algorithm P) (problem P) :=
  (congrArg (fun contract => Algorithm.Solves (algorithm P) contract)
    (problem_eq_literalProblem P)).mpr (OrderEndpoint.algorithm_solves_literal P)

/-- The original executable meets the independent all-order contract. -/
@[entrypoint]
public theorem main (P : KnownOrderProblem G) :
    ∃ candidate, Algorithm.Solves (allowAllocation := true) candidate (problem P) :=
  ⟨algorithm P, complete_correct P⟩

end

end QuantumAlg.FiniteCyclicDLP
