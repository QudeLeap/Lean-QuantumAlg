/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Quantum.Query.Word.Execution
import all QuantumAlg.Core.Execution.Reference.Preservation

/-!
# Reference marginal of a placed stored-word query
-/

namespace QuantumAlg.OracleModel.WordQuery

open Execution

noncomputable section

variable {oracles : OracleModel} {ctx : RuntimeCtx .quantum} {tokenWidth arity : Nat}
    (query : WordQuery oracles ctx tokenWidth arity)
    {gates : GateModel} {operations : ClassicalOpModel} {service : ClassicalOracleModel}
    {Reference : Register} {History : Type} [Fintype History]

/-- The complete untouched reference marginal is preserved, including all coherences. -/
lemma wordQuery_execute_referenceMarginal
    (environment : (ExecutionModel.quantum gates oracles operations service).Environment)
    (state : State ctx Reference (service.HiddenState × History)) :
    (query.execute environment state).referenceMarginal = state.referenceMarginal := by
  classical
  unfold execute
  exact (ExecutionState.referenceMarginal_eq_of_quantumMarginal_eq _ _
    (ExecutionState.mapClassical_quantumMarginal _ _)).trans
      (ExecutionState.referenceMarginal_applyLocalUnitary state
        (fun entry => query.localOperator environment entry.1))

end

end QuantumAlg.OracleModel.WordQuery
