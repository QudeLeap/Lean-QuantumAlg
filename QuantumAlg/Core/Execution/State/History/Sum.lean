/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.State
import all QuantumAlg.Core.Execution.State
import all QuantumAlg.Core.Execution.Classical.Branch
import all QuantumAlg.Core.Execution.Classical.MapLaws

/-! # Complete density history maps through admissible finite sums -/

namespace QuantumAlg.Execution.State

noncomputable section
open scoped BigOperators

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- Relabeling mathematical history preserves every density block in the original finite sum. -/
lemma mapHistory_finiteSum {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {Reference : Register} {I H K : Type} [Fintype I] [Fintype H] [Fintype K]
    (parts : I → State ctx Reference H) (total : ∑ index, (parts index).mass ≤ 1)
    (labels : H → K) :
    State.mapHistory (ExecutionState.finiteSum parts total) labels =
      ExecutionState.finiteSum (fun index => (parts index).mapHistory labels)
        (by simpa only [State.mapHistory_mass] using total) := by
  apply ExecutionState.ext
  intro result
  apply DensityOperator.ext
  simp only [State.mapHistory, ExecutionState.mapClassical_block_matrix,
    ExecutionState.finiteSum_block_matrix]
  have distribute (value : Store ctx × H) :
      (if (value.1, labels value.2) = result then
        (∑ index : I, ((parts index).block value).matrix) else 0) =
      ∑ index : I, if (value.1, labels value.2) = result then
        ((parts index).block value).matrix else 0 := by
    split_ifs <;> simp only [Finset.sum_const_zero]
  simp_rw [distribute]
  exact Finset.sum_comm

end
end QuantumAlg.Execution.State
