module
import all QuantumAlg.Core.Algorithm.ExecutionState

/-! # Preserve the same actual positive block along equality of complete joint states -/

namespace QuantumAlg.ExecutionState
noncomputable section

lemma block_mass_pos_of_state_eq {Classical : Type} [Fintype Classical] {R : Register}
    {left right : ExecutionState Classical R}
    (same : left = right) (record : Classical)
    (positive : (0 : ℝ) < (left.block record).mass) :
    (0 : ℝ) < (right.block record).mass := by
  cases same
  exact positive

end
end QuantumAlg.ExecutionState
