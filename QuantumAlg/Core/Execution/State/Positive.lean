/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module
import all QuantumAlg.Core.Execution.State.Support
import all QuantumAlg.Core.Algorithm.ExecutionState.Map

/-! # Positive fibers under the original register equality and native equality decision. -/

namespace QuantumAlg.Execution
noncomputable section

lemma register_cast_mapClassical_positive_iff
    {C D : Type} [Fintype C] [Fintype D]
    {R S Reference : Register} (same : R = S)
    (decision : DecidableEq D)
    (state : ExecutionState C (Register.prod R Reference))
    (update : C → D) (value : D) :
    0 < ((Eq.mp
      (congrArg (fun register : Register =>
        ExecutionState D (Register.prod register Reference)) same)
      (@ExecutionState.mapClassical C D _ _ _ decision state update)).block value).mass ↔
      ∃ original, update original = value ∧ 0 < (state.block original).mass := by
  cases same
  change 0 < ((@ExecutionState.mapClassical C D _ _ _ decision state update).block value).mass ↔ _
  exact @ExecutionState.mapClassical_block_mass_pos_iff C D _ _ decision
    (Register.prod R Reference) state update value

end
end QuantumAlg.Execution
