/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.State
public import QuantumAlg.Core.Execution.Classical.Workspace
import all QuantumAlg.Core.Execution.Classical.Workspace
import all QuantumAlg.Core.Algorithm.ExecutionState.Map

/-!
# Supported classical reads through actual workspace entry

A positive returned block comes from a positive original block. The actual
workspace push preserves every transported original read, with arbitrary
quantum reference correlations and complete finite history.
-/

namespace QuantumAlg.Execution.State

noncomputable section
local instance {A : Type} : DecidableEq A := Classical.decEq A

/-- An actual workspace push preserves any property of a supported original read. -/
lemma pushWorkspace_positive_read {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference History)
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys)
    {observedShape : CShape} (observed : CInputRef ctx observedShape)
    (property : CShape.Value observedShape → Prop)
    (supported : ∀ original, 0 < (state.block original).mass →
      property (original.1.read observed)) :
    ∀ returned, 0 < ((state.pushWorkspace key shape fresh).block returned).mass →
      property (returned.1.read (observed.underWorkspace key shape fresh)) := by
  intro returned positive
  change 0 < ((state.mapClassical fun value =>
    (value.1.pushWorkspace key shape fresh, value.2)).block returned).mass at positive
  obtain ⟨original, same, live⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff state
      (fun value => (value.1.pushWorkspace key shape fresh, value.2)) returned).mp positive
  rw [← same, Store.read_pushWorkspace_underWorkspace]
  exact supported original live

end
end QuantumAlg.Execution.State
