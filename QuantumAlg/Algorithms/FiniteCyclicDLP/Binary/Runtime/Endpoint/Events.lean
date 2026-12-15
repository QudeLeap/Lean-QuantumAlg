/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.Events.Counts
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.Contract.Fields

/-! # The actual supported path fits the complete independent native event ledger -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution
open Geometry (ofProblem)

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] (source : KnownOrderProblem G)

attribute [local irreducible] Circuit.resourcePool

/-- Every supported path of the actual run fits the independently fixed complete native ledger. -/
private lemma run_complete_event_budget {Reference : Register}
    (input : OracleInput ((ofProblem source).model G).classicalOracles
      (inputContext (ofProblem source) G) Reference)
    (admitted : InputAdmitted (ofProblem source) source (proofEnvironment source)
      input.caller.localState)
    (path : (endpointRun source).code.Path)
    (supported : (endpointRun source).Supports (proofEnvironment source)
      Reference input.state path) :
    let actual := (endpointRun source).code.resourcePool path
    actual ≤ completeEventBudget source := by
  intro actual
  let accounted := @run_complete_event_counts G _ _ source Reference input admitted path supported
  exact @completeEventBudget_of_counts G _ _ source actual accounted

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
