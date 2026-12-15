module
import all QuantumAlg.Core.Algorithm.ExecutionState.Map

/-! # Complete density blocks under arbitrary decisions of the same classical equality -/

namespace QuantumAlg.ExecutionState
noncomputable section

lemma mapClassical_block_congr_decision {C D : Type} [Fintype C] [Fintype D]
    {R : Register} (state : ExecutionState C R) (left right : C → D)
    (same : ∀ entry, left entry = right entry) (value : D)
    (firstDecision secondDecision : DecidableEq D) :
    (@mapClassical C D _ _ R firstDecision state left).block value =
      (@mapClassical C D _ _ R secondDecision state right).block value := by
  exact congrFun (congrArg ExecutionState.block
    (executionState_mapClassical_congr_decision state left right
      same firstDecision secondDecision)) value

end
end QuantumAlg.ExecutionState
