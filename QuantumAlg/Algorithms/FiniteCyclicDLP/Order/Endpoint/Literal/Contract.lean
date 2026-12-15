/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Util.FiniteCyclicDLP
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Endpoint.Final
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Endpoint.Literal.Events
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Endpoint.Literal.Recovery
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Endpoint.Literal.Size
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Endpoint.Literal.Space
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Endpoint.Literal.Time

/-! # Independent resources for the original retained-bank all-order solver -/

namespace QuantumAlg.FiniteCyclicDLP.OrderEndpoint

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G]

/-- Combine the native sampling counts with the actual paid recovery counts. -/
macro "orderedDLPSamplingAndRecovery% " source:term:max dimension:term:max
    recovery:term:max : term =>
  `((orderedDLPSamplingEvents% (($source).order) $dimension :
      ResourcePool (OrderExecution.model $source)) + $recovery)

/-- Assemble independent event, resident, auxiliary and stored-syntax limits. -/
macro "orderedDLPResourceBudget% " source:term:max dimension:term:max events:term:max : term =>
  `({ events := $events
      resident := orderedDLPSpace% (($source).order) $dimension
      auxiliary := orderedDLPSpace% (($source).order) $dimension
      codeSize := orderedDLPCodeSize% (($source).order) })

/-- Expand the native budget of the original fresh-bank sampler and paid recovery. -/
macro "orderedDLPLiteralBudget% " carrier:term:max source:term:max recovery:term:max : term =>
  `(let groupDimension := ClassicalFiniteGroupOracle.cardinality $carrier
    orderedDLPResourceBudget% $source groupDimension
      (orderedDLPSamplingAndRecovery% $source groupDimension $recovery))

/-- The original acceptance relation with width-indexed native event, space and syntax bounds. -/
def literalProblem (P : KnownOrderProblem G) :
    Problem (OrderExecution.model P) OrderExecution.pre (outputContext P)
      (.option (.unsignedWord (OrderPreparation.width P))) where
  Witness := FiniteCyclicDLP.Input P
  valid := fun environment _ _ => environment = OrderExecution.sourceEnvironment P
  initialization := fun _ _ _ => True
  accepts := fun _ secret => OrderEndpoint.accepts secret
  successLB := fun _ _ => OrderEndpoint.successLowerBound
  states := fun _ _ => []
  resources := orderedDLPLiteralBudget% G P
    (recoveryWidthBudget P (Nat.clog 2 (12 * P.order)) (orderedDLPRepeat% (P.order)))
  quantumTimeLimit := orderedDLPTime% (P.order)

/-- One candidate meets the new accounting and the original all-order success relation. -/
lemma algorithm_solves_literal (P : KnownOrderProblem G) :
    Algorithm.Solves (algorithm P) (literalProblem P) := by
  let original := algorithm_solves P
  refine ⟨original.success, original.states, original.borrowed,
    ?_, ?_, ?_, ?_, ordered_code_size_le_literal P⟩
  · intro _ _ _ _ _ _ path _
    exact code_pool_le_width P path
  · intro _ _ _ _ _ _ path _
    exact (code_space_le_literal P path).1
  · intro _ _ _ _ _ _ path _
    exact (code_space_le_literal P path).2
  · intro _ _ _ _ _ _ path _
    exact code_quantumTime_le P path

end

end QuantumAlg.FiniteCyclicDLP.OrderEndpoint
