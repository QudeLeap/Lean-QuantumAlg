/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Finish.Workspace.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.WorkspaceRecord

/-! # The exact returned scope record reads each original stored value through its lexical lifts -/

namespace QuantumAlg.Execution.ClassicalWorkspace.AllocationSource

open ClassicalWorkspace

noncomputable section

private lemma terminal_workspace_push_read {kind : ProblemKind} {outer ctx : RuntimeCtx kind}
    (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)
    {shape : CShape} (observed : CInputRef outer shape) (shapes : List CShape)
    (store : Store ctx) :
    let frame := (terminalFrameFrom transport same shapes).2
    (terminalWorkspaceStore transport same shapes store).read
      (frame.transport.liftInput observed) = store.read (transport.liftInput observed) := by
  induction shapes with
  | nil => rfl
  | cons item rest tail =>
      let previous := terminalFrameFrom transport same rest
      let key := previous.1.canonicalFreshKey
      let fresh := previous.1.canonicalFreshKey_fresh
      change ((terminalWorkspaceStore transport same rest store).pushWorkspace key item fresh).read
          ((previous.2.transport.underWorkspace key item fresh).liftInput observed) = _
      rw [Transport.liftInput_underWorkspace, Store.read_pushWorkspace_underWorkspace]
      exact tail

private lemma terminal_scope_pop_read {model : ExecutionModel} {outer ctx : RuntimeCtx model.kind}
    (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)
    {History : Type} {shape : CShape} (observed : CInputRef outer shape) (shapes : List CShape)
    (body : TerminalScopeBody (outer := outer) (ctx := ctx) (model := model) shapes)
    (entry : Store (terminalFrameFrom transport same shapes).1 ×
      (model.HiddenState × (History × (terminalCircuit transport same shapes body).Path))) :
    (terminalScopePopRecord transport same shapes body entry).1.read
        (transport.liftInput observed) =
      entry.1.read ((terminalFrameFrom transport same shapes).2.transport.liftInput observed) := by
  induction shapes with
  | nil => rfl
  | cons item rest tail =>
      let previous := terminalFrameFrom transport same rest
      let key := previous.1.canonicalFreshKey
      let fresh := previous.1.canonicalFreshKey_fresh
      let popped := Store.popWorkspace key item fresh entry.1
      let after : TerminalScopeBody (outer := outer) (ctx := ctx) (model := model) rest :=
        fun {_} => quantumCellBody item body
      change (terminalScopePopRecord transport same rest after (popped, entry.2)).1.read
          (transport.liftInput observed) =
        entry.1.read ((previous.2.transport.underWorkspace key item fresh).liftInput observed)
      exact (tail after (popped, entry.2)).trans (by
        rw [Transport.liftInput_underWorkspace]
        exact Store.read_popWorkspace_underWorkspace key item fresh entry.1
          (previous.2.transport.liftInput observed))

end

end QuantumAlg.Execution.ClassicalWorkspace.AllocationSource
