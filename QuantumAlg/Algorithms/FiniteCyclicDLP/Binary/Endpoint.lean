/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Endpoint.Execution
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Endpoint.Execution
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.Contract.Space
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.Contract.Space.Literal
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.Events.Counts
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.Literal
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.Literal.EventSyntax
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.Literal.StaticSize
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.Solves
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.Space
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Geometry

/-! # Finite-cyclic discrete logarithms with borrowed operands and one reusable binary bank -/

namespace QuantumAlg.FiniteCyclicDLP.BinaryEndpoint

open Execution
open Binary.Runtime

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G]

/-- Known-order finite-cyclic discrete logarithm over every positive order.

**Input.** Borrowed cells supply the known positive generator order, the
generator and the subgroup target. The caller may be correlated with an
arbitrary external reference and hidden group service.

**Output.** The optional native word of the advertised secret, all retained
sample cells, and the same binary bank after the last physical reset.

**Resource budget.** The algorithm owns one binary bank shared by every independent sample.
Each sample includes its final physical reset, and the group register uses
the minimal identity-anchored binary encoding. It uses only the declared
quantum action and the declared stateful classical group service, whose
accumulator is reset explicitly before each power check. The caller
recovers the borrowed input and its correlations. The event budget separates
gates, measurements, native word operations, quantum queries and classical
queries. Resident and auxiliary limits retain the one physical bank, all
measurement cells, the reset scratch, the result and the reused recovery
workspace. The complete stored program, including each fixed alternative,
meets the independent literal size bound.

**Success.** The exact answer is required with probability at least 2/3.

**Source.** [Sho95, source.tex:1713-1984].
-/
@[expose] public def problem (P : KnownOrderProblem G) :
    Problem (model P) (callerContext P) (returnedContext P)
      (.option (.unsignedWord (OrderPreparation.width P))) :=
  let n := Binary.groupWidth P
  let t := OrderPreparation.width P
  let capacity := 4608 * (n + 1)
  let countBits := Nat.size capacity
  let powerBits := (2 * t + n + 3) * capacity + 2
  let scratchBits := (10 * powerBits + 2 * countBits + n + 4) +
    Nat.max (t + 1) (Nat.max (2 * ((n + 1) * (n + 1) + 8 * (n + 1) + 5)) (36 * t + 51))
  let auxiliaryBits := scratchBits + (capacity * (t + t) + t + 2)
  let borrowedBits := n + 1 + 2 * Nat.clog 2 (Fintype.card G)
  {
    Witness := FiniteCyclicDLP.Input P
    valid := fun environment _ caller => sourceInputAdmitted P environment caller
    initialization := fun _ _ _ => True
    accepts := fun _ witness _ output =>
      output = .optionSome (CShape.wordOfNat (OrderPreparation.width P) witness.secret.val)
    successLB := fun _ _ => successLowerBound
    states := fun _ _ => []
    resources := {
      events := dlpEventField% events P
      resident := SpacePool.ofCounts
        [(.classicalBits, auxiliaryBits + borrowedBits), (.quantumSystems 2, 2 * t + n)]
      auxiliary := SpacePool.ofCounts
        [(.classicalBits, auxiliaryBits), (.quantumSystems 2, 2 * t + n)]
      codeSize := dlpStaticSize% P }
    quantumTimeLimit := quantumTimeLimit P }

private lemma problem_events_exact (P : KnownOrderProblem G) :
    completeEventBudget P = (problem P).resources.events :=
  dlpEventField% equality P

private lemma problem_resident_exact (P : KnownOrderProblem G) :
    Binary.Runtime.residentBudget (Geometry.ofProblem P) G = (problem P).resources.resident :=
  residentBudget_eq_literal (Geometry.ofProblem P) G

private lemma problem_auxiliary_exact (P : KnownOrderProblem G) :
    Binary.Runtime.auxiliaryBudget (Geometry.ofProblem P) G = (problem P).resources.auxiliary :=
  auxiliaryBudget_eq_literal (Geometry.ofProblem P) G

private lemma solves_with_resource_budget {execution : ExecutionModel}
    {pre post : RuntimeCtx execution.kind} {shape : CShape} {allocation : Bool}
    {candidate : Algorithm execution pre post shape allocation}
    {original : Problem execution pre post shape} {budget : ResourceBudget execution}
    (proved : candidate.Solves original)
    (events : original.resources.events = budget.events)
    (resident : original.resources.resident = budget.resident)
    (auxiliary : original.resources.auxiliary = budget.auxiliary)
    (codeSize : original.resources.codeSize ≤ budget.codeSize) :
    candidate.Solves { original with resources := budget } := by
  constructor
  · exact proved.success
  · exact proved.states
  · exact proved.borrowed
  · intro environment witness reference input admitted initial path supported
    exact (proved.events environment witness reference input admitted initial path
      supported).trans_eq events
  · intro environment witness reference input admitted initial path supported
    exact (proved.resident environment witness reference input admitted initial path
      supported).trans_eq resident
  · intro environment witness reference input admitted initial path supported
    exact (proved.auxiliary environment witness reference input admitted initial path
      supported).trans_eq auxiliary
  · exact proved.time
  · exact Nat.le_trans proved.codeSize codeSize

private lemma problem_eq_original_with_budget (P : KnownOrderProblem G) :
    { borrowedProblem P with resources := (problem P).resources } = problem P := rfl

/-- The complete execution solves the independent all-order contract. -/
private lemma complete_correct (P : KnownOrderProblem G) :
    Algorithm.Solves (BinaryEndpoint.algorithm P) (problem P) := by
  have proved : (BinaryEndpoint.algorithm P).Solves (borrowedProblem P) :=
    borrowedAlgorithm_solves P
  rw [← problem_eq_original_with_budget P]
  exact solves_with_resource_budget proved (problem_events_exact P) (problem_resident_exact P)
    (problem_auxiliary_exact P) (literal_budget_le_static_formula (Geometry.ofProblem P) G)

/-- A complete borrowed-input solver meets the independent finite-cyclic DLP problem. -/
@[entrypoint] public theorem main (P : KnownOrderProblem G) :
    ∃ candidate, Algorithm.Solves (allowAllocation := true) candidate (problem P) :=
  ⟨BinaryEndpoint.algorithm P, complete_correct P⟩

end

end QuantumAlg.FiniteCyclicDLP.BinaryEndpoint
