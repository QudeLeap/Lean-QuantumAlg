/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Pushforward.Source
public import QuantumAlg.Core.Execution.State
public import QuantumAlg.Core.Execution.Classical.Workspace
import all QuantumAlg.Core.Execution.Classical.Workspace
import all QuantumAlg.Core.Algorithm.ExecutionState.Map
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport.Store

/-!
# Quantum support indexed by actual caller reads through workspace entry

Classical workspace allocation retains the complete quantum register and
history. Every actual push preserves any diagonal support predicate indexed
by a structurally transported original input, including arbitrary external
reference correlations.
-/

namespace QuantumAlg.Execution.State

noncomputable section
local instance {A : Type} : DecidableEq A := Classical.decEq A

/-- An actual classical workspace push preserves arbitrary quantum support
indexed by a transported original read, with every external correlation. -/
lemma pushWorkspace_observed_support {ctx : RuntimeCtx .quantum}
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference History)
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys)
    {observedShape : CShape} (observed : CInputRef ctx observedShape)
    (allowed : CShape.Value observedShape → ctx.register.Index → Prop)
    (supported : ∀ original row reference, ¬ allowed (original.1.read observed) row →
      (state.block original).matrix (row, reference) (row, reference) = 0) :
    ∀ returned row reference,
      ¬ allowed (returned.1.read (observed.underWorkspace key shape fresh)) row →
      ((state.pushWorkspace key shape fresh).block returned).matrix
        (row, reference) (row, reference) = 0 := by
  intro returned row reference absent
  change ((state.mapClassical fun value =>
    (value.1.pushWorkspace key shape fresh, value.2)).block returned).matrix
      (row, reference) (row, reference) = 0
  apply ExecutionState.mapClassical_zero_of_fiber
  intro original same
  have absentOriginal : ¬ allowed (original.1.read observed) row := by
    rw [← same, Store.read_pushWorkspace_underWorkspace] at absent
    exact absent
  exact supported original row reference absentOriginal

/-- Actual workspace entry preserves arbitrary support indexed by the whole original Store. -/
lemma pushWorkspace_restricted_source_support
    {outer inner : RuntimeCtx .quantum} {Reference : Register}
    {History : Type} [Fintype History]
    (lift : ClassicalWorkspace.Transport outer inner)
    (state : State inner Reference History)
    (key : StorageKey) (shape : CShape) (fresh : key ∉ inner.keys)
    (allowed : Store outer → History → (inner.register.prod Reference).Index → Prop)
    (supported : ∀ original basis, ¬allowed (lift.restrict original.1) original.2 basis →
      (state.block original).matrix basis basis = 0) :
    ∀ returned basis,
      ¬allowed ((lift.underWorkspace key shape fresh).restrict returned.1) returned.2 basis →
      ((state.pushWorkspace key shape fresh).block returned).matrix basis basis = 0 := by
  classical
  intro returned basis absent
  change ((state.mapClassical fun original =>
    (original.1.pushWorkspace key shape fresh, original.2)).block returned).matrix basis basis = 0
  apply ExecutionState.mapClassical_zero_of_fiber
  intro original same
  subst returned
  have absentOriginal : ¬allowed (lift.restrict original.1) original.2 basis := by
    simpa only [ClassicalWorkspace.Transport.workspaceTransport_restrict_underWorkspace,
      Store.popWorkspace_pushWorkspace] using absent
  exact supported original basis absentOriginal


end
end QuantumAlg.Execution.State
