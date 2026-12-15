/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Algorithm.ExecutionState.Map
import all QuantumAlg.Core.Execution.Classical.Pushforward

/-!
# Complete quantum blocks through actual classical record maps

Finite fibers retain every original matrix, including off-diagonal external
reference correlations and records merged by a classical overwrite. The
matrix-valued data need no independently constructed density-operator bound.
-/

namespace QuantumAlg.Execution

noncomputable section
local instance {A : Type} : DecidableEq A := Classical.decEq A

/-- The full matrix fiber sum of an actual classical record map. -/
def mapClassicalBlocks {C D : Type} [Fintype C] {R : Register}
    (update : C → D) (blocks : C → HilbertOperator R) : D → HilbertOperator R :=
  fun returned => ∑ original, if update original = returned then blocks original else 0

/-- Actual classical relabeling has precisely the complete matrix fiber sum. -/
lemma mapClassicalBlocks_actual {C D : Type} [Fintype C] [Fintype D] {R : Register}
    {decision : DecidableEq D} (state : ExecutionState C R) (update : C → D) :
    (fun returned =>
      ((@ExecutionState.mapClassical C D _ _ R decision state update).block returned).matrix) =
      mapClassicalBlocks update (fun original => (state.block original).matrix) := by
  have canonical := ExecutionState.executionState_mapClassical_congr_decision
    state update update (fun _ => rfl) decision (Classical.decEq D)
  refine (congrArg (fun output : ExecutionState D R =>
    fun returned => (output.block returned).matrix) canonical).trans ?_
  funext returned
  exact @ExecutionState.mapClassical_block_matrix C D _ _ (Classical.decEq D) R
    state update returned

end
end QuantumAlg.Execution
