/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Quantum.Query.Word.Execution
import all QuantumAlg.Core.Execution.Interpret
import all QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Core.Execution.Time

/-!
# Actual execution and accounting of a stored-word query

One circuit node reads the existing word and calls one query granted by the
fixed model. It retains its actual token and uses the original query coordinate.
-/

namespace QuantumAlg.Circuit

open Execution

noncomputable section

variable {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
    {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    {allowAllocation : Bool} {tokenWidth arity : Nat}
    (query : oracles.WordQuery ctx tokenWidth arity)

local notation "storedQuery" => Circuit.wordQuery (gates := gates)
  (operations := operations) (classicalOracles := services)
  (allowAllocation := allowAllocation) query

/-- The interpreter calls the declared placed query with the actual stored word. -/
lemma execute_wordQuery
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (storedQuery).execute environment Reference state = query.execute environment state := rfl

/-- The token in the actual path determines the original oracle coordinate. -/
lemma eventTrace_wordQuery (path : (storedQuery).Path) :
    (storedQuery).eventTrace path = [.oracle (oracles.coordinate (query.label path))] := by
  change [Resource.Event.oracle (model := .quantum gates oracles operations services)
    (query.coordinate path)] = _
  rw [query.wordQuery_coordinate_label]

/-- The one actual query occupies one native quantum step. -/
lemma quantumTime_wordQuery (path : (storedQuery).Path) :
    (storedQuery).quantumTime path = 1 := rfl

/-- The query visits the full caller context and allocates no new cells. -/
lemma visitedContexts_wordQuery (path : (storedQuery).Path) :
    (storedQuery).visitedContexts path = [ctx] := rfl

/-- Every stored token shares this single syntax node. -/
lemma size_wordQuery : (storedQuery).size = 1 := rfl

end

end QuantumAlg.Circuit
