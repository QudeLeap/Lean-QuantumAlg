/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.Contract.Fields
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.Events
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.Space
import QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Endpoint.Specification
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.Contract.Space
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.Literal
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.Facts
import all QuantumAlg.Core.Algorithm.Solves

/-! # Relational correctness and independent resource bounds of the borrowed-input run -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution
open Geometry (ofProblem ofProblem_fits)

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G]
variable (source : KnownOrderProblem G)

/-- The event allowance is supplied by the independent native ledger. -/
private def borrowedProblemWithEvents (events : ResourcePool ((ofProblem source).model G)) :
    Problem ((ofProblem source).model G) (inputContext (ofProblem source) G)
      (resultContext (ofProblem source) G)
      (.option (.unsignedWord (ofProblem source).phaseWidth)) where
  Witness := Input source
  valid := fun environment _ localState =>
    InputAdmitted (ofProblem source) source environment localState
  initialization := fun _ _ _ => True
  accepts := fun _ witness _ output =>
    output = .optionSome (CShape.wordOfNat (ofProblem source).phaseWidth witness.secret.val)
  successLB := fun _ _ => BinaryEndpoint.successLowerBound
  states := fun _ _ => []
  resources := {
    events := events
    resident := residentBudget (ofProblem source) G
    auxiliary := auxiliaryBudget (ofProblem source) G
    codeSize := literalBudget (ofProblem source) G }
  quantumTimeLimit := BinaryEndpoint.quantumTimeLimit source

private lemma admitted_environment {environment : ((ofProblem source).model G).Environment}
    {state : ExecutionState (Store (inputContext (ofProblem source) G))
      (inputContext (ofProblem source) G).register}
    (admitted : InputAdmitted (ofProblem source) source environment state) :
    environment = proofEnvironment source := by
  obtain ⟨same, interpreted, _⟩ := admitted
  cases Subsingleton.elim same (rfl : (ofProblem source) = (ofProblem source))
  exact interpreted

/-- Once the complete native-event allowance is checked, every other field uses the same run. -/
private lemma borrowed_solves_of_event_ledger
    (events : ResourcePool ((ofProblem source).model G))
    (ledger : ∀ {Reference : Register}
      (input : OracleInput ((ofProblem source).model G).classicalOracles
        (inputContext (ofProblem source) G) Reference),
      InputAdmitted (ofProblem source) source (proofEnvironment source)
        input.caller.localState →
      ∀ path : (endpointRun source).code.Path,
        (endpointRun source).Supports (proofEnvironment source) Reference input.state path →
        (endpointRun source).code.resourcePool path ≤ events) :
    (algorithm (ofProblem source) G (ofProblem_fits source)).Solves
      (borrowedProblemWithEvents source events) := by
  let geometry := ofProblem source
  let fitted := ofProblem_fits source
  constructor
  · intro environment witness Reference input valid _initialization
    have fixed := admitted_environment source valid
    subst environment
    exact (original_relational_success source witness input valid).down
  · intro _environment _witness _reference _input _valid _initialization _requirement present
    exact (List.not_mem_nil present).elim
  · intro environment _witness _reference input _valid _initialization
    exact run_restoresBorrowed fitted environment input
  · intro environment _witness _reference input valid _initialization path supported
    have fixed := admitted_environment source valid
    subst environment
    exact ledger input valid path supported
  · intro _environment _witness _reference _input _valid _initialization path _supported
    exact run_resident_le geometry G fitted path
  · intro _environment _witness _reference _input _valid _initialization path _supported
    exact run_auxiliary_le geometry G fitted path
  · intro environment _witness _reference input valid _initialization path supported
    have fixed := admitted_environment source valid
    subst environment
    exact (original_supported_native_bounds source input valid path supported).2.2.2.2
  · exact run_size_le geometry G fitted

/-- Admitted callers supply the order, generator and target in borrowed storage. -/
private def borrowedProblem :
    Problem ((ofProblem source).model G) (inputContext (ofProblem source) G)
      (resultContext (ofProblem source) G)
      (.option (.unsignedWord (ofProblem source).phaseWidth)) :=
  borrowedProblemWithEvents source (completeEventBudget source)

/-- Success, restoration, events, space, time and stored size describe this one actual run. -/
private lemma borrowedAlgorithm_solves :
    (algorithm (ofProblem source) G (ofProblem_fits source)).Solves (borrowedProblem source) := by
  unfold borrowedProblem
  exact @borrowed_solves_of_event_ledger G _ _ source (completeEventBudget source)
    (@run_complete_event_budget G _ _ source)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
