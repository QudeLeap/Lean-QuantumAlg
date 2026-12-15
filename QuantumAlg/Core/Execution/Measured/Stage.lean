/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Measured.FeedForward
import all QuantumAlg.Core.Execution.Store.Blocks
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Measure.Instrument

/-!
# Complete stored blocks of a literal Z measurement

An actual measurement writes its outcome into the caller store. A final store
collects the branches of every incoming block that reaches it, with the full
physical and external-reference coordinates retained.
-/

namespace QuantumAlg.Circuit

noncomputable section

open Execution
open scoped BigOperators

local instance {α : Type} : DecidableEq α := Classical.decEq α
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

variable {gates : GateModel} {oracles : OracleModel}
  {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum}

/-- A literal Z write sums all original blocks reaching its actual complete final store. -/
lemma measureZ_store_matrix
    (wire : Fin ctx.systemCount)
    (output : CWriteRef ctx (.finite (ctx.quantumLayout.wire wire).dimension))
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) (stored : Store ctx) :
    (ExecutionState.filterClassical
      ((Circuit.measureZ (allowAllocation := false) (gates := gates) (oracles := oracles)
        (operations := operations) (classicalOracles := services) wire output).execute
          environment Reference state) (fun entry => entry.1 = stored)).quantumMarginal.matrix =
      ∑ original : Store ctx × (services.HiddenState × History),
        ∑ outcome : Fin (ctx.quantumLayout.wire wire).dimension,
          if original.1.write output (.finite outcome) = stored then
            (ZMeasurement.branch (R := ctx.register.prod Reference)
              (fun basis => basis.1 wire) outcome (state.block original)).matrix
          else 0 := by
  ext left right
  rw [ExecutionState.filterClassical_matrix_weighted, Circuit.execute_measureZ]
  refine (@ExecutionState.weightedMatrixEntry_mapClassical
    ((Store ctx × (services.HiddenState × History)) ×
      Fin (ctx.quantumLayout.wire wire).dimension)
    (Store ctx × (services.HiddenState ×
      (History × Fin (ctx.quantumLayout.wire wire).dimension))) _ _ _ _
    (ExecutionState.measureZ state (fun basis => basis.1 wire))
    (fun entry => (entry.1.1.write output (.finite entry.2),
      (entry.1.2.1, (entry.1.2.2, entry.2))))
    (fun entry => if entry.1 = stored then (1 : ℂ) else 0) left right).trans ?_
  simp only [ExecutionState.weightedMatrixEntry, Fintype.sum_prod_type,
    ExecutionState.measureZ_block, Matrix.sum_apply, Matrix.ite_apply, Matrix.zero_apply,
    ite_mul, one_mul, zero_mul]

end

end QuantumAlg.Circuit
