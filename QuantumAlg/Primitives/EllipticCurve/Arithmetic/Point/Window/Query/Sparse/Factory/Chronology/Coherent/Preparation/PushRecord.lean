/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.WorkspaceRecord
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Finish.ComposeRecord

/-! # The actual workspace entrance retains complete coherent matrices and initialized records -/

namespace QuantumAlg.Execution.ClassicalWorkspace.AllocationSource

open ClassicalWorkspace

noncomputable section

attribute [local instance] Classical.decEq

variable {model : ExecutionModel} {outer ctx : RuntimeCtx model.kind}
  (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)

private lemma terminal_workspace_record_map
    (Reference : Register) {History : Type} [Fintype History]
    (shapes : List CShape) (state : State ctx Reference History) :
    terminalStateFrom transport same Reference shapes state =
      (castScopeRegister (congrArg (·.prod Reference)
        (terminalScopeRegister (model := model) transport same shapes).symm) state).mapClassical
        (fun entry : Store ctx × History =>
          (terminalWorkspaceStore transport same shapes entry.1, entry.2)) := by
  induction shapes with
  | nil => exact (ExecutionState.mapClassical_id state).symm
  | cons shape prior ih =>
      let parent := (terminalFrameFrom transport same prior).1
      let fresh := parent.canonicalFreshKey_fresh
      let stage := terminalStateFrom transport same Reference prior state
      let opened := stage.pushWorkspace parent.canonicalFreshKey shape fresh
      let first (entry : Store ctx × History) :=
        (terminalWorkspaceStore transport same prior entry.1, entry.2)
      let second (entry : Store parent × History) :=
        (entry.1.pushWorkspace parent.canonicalFreshKey shape fresh, entry.2)
      let base := congrArg (·.prod Reference)
        (terminalScopeRegister (model := model) transport same prior).symm
      have push := State.state_pushWorkspace_as_mapClassical parent.canonicalFreshKey shape fresh
        Reference stage
      exact compose_scope_record_moves base rfl state stage opened first second ih push

end

end QuantumAlg.Execution.ClassicalWorkspace.AllocationSource
