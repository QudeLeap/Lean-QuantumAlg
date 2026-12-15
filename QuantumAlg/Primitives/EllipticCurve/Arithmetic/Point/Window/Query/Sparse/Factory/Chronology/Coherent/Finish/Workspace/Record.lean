/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Terminal.State
import all QuantumAlg.Core.Execution.Interpret.Laws

/-! # The real nested exits map the complete returned record and retain the quantum matrix -/

namespace QuantumAlg.Execution.ClassicalWorkspace.AllocationSource

open ClassicalWorkspace

noncomputable section

attribute [local instance] Classical.decEq

variable {model : ExecutionModel} {outer ctx : RuntimeCtx model.kind}
  (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)
  {History : Type}

private def TerminalScopeBody (shapes : List CShape) :=
  ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes), cells.Distinct →
    (lift : Transport outer inner) → cells.TransportSeparated lift →
    outer.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
      Circuit model inner inner

private lemma terminalScopeRegister :
    (shapes : List CShape) → (terminalFrameFrom transport same shapes).1.register = ctx.register
  | [] => rfl
  | _ :: shapes => terminalScopeRegister shapes

private def castScopeRegister {Record : Type} [Fintype Record] {R S : Register}
    (same : R = S) (state : ExecutionState Record R) : ExecutionState Record S :=
  same ▸ state

private lemma cast_classical_map {C D : Type} [Fintype C] [Fintype D] [DecidableEq D]
    {R S : Register} (same : R = S) (state : ExecutionState C R) (update : C → D) :
    castScopeRegister same (state.mapClassical update) =
      (castScopeRegister same state).mapClassical update := by
  cases same
  rfl

private lemma cast_workspace_exit {C D : Type} [Fintype C] [Fintype D]
    {R S : Register} (same : R = S) (input : ExecutionState C R)
    {returned : ExecutionState D R} {record : C → D} {decision : DecidableEq D}
    (actual : returned = @ExecutionState.mapClassical C D _ _ R decision input record) :
    castScopeRegister same returned =
      @ExecutionState.mapClassical C D _ _ S decision (castScopeRegister same input) record :=
  (congrArg (castScopeRegister same) actual).trans
    (@cast_classical_map C D _ _ decision R S same input record)

private def terminalScopePopRecord :
    (shapes : List CShape) → (body : TerminalScopeBody (outer := outer) (ctx := ctx)
      (model := model) shapes) →
      Store (terminalFrameFrom transport same shapes).1 ×
        (model.HiddenState × (History × (terminalCircuit transport same shapes body).Path)) →
      Store ctx ×
        (model.HiddenState × (History × (withCellsWithQuantumWiresFrom transport same
          shapes body).Path))
  | [], _, entry => entry
  | shape :: shapes, body, entry =>
      let previous := terminalFrameFrom transport same shapes
      let restored := Store.popWorkspace previous.1.canonicalFreshKey shape
        previous.1.canonicalFreshKey_fresh entry.1
      terminalScopePopRecord shapes (quantumCellBody shape body) (restored, entry.2)

private lemma pop_terminal_scope_record (Reference : Register) [Fintype History]
    (shapes : List CShape)
    (body : TerminalScopeBody (outer := outer) (ctx := ctx) (model := model) shapes)
    (state : State (terminalFrameFrom transport same shapes).1 Reference
      (model.HiddenState × (History × (terminalCircuit transport same shapes body).Path))) :
    popTerminalCircuitState transport same Reference shapes body state =
      (castScopeRegister (congrArg (·.prod Reference)
        (terminalScopeRegister transport same shapes)) state).mapClassical
        (terminalScopePopRecord transport same shapes body) := by
  induction shapes generalizing ctx with
  | nil => exact (ExecutionState.mapClassical_id state).symm
  | cons shape shapes ih =>
      let previous := terminalFrameFrom transport same shapes
      let key := previous.1.canonicalFreshKey
      let fresh := previous.1.canonicalFreshKey_fresh
      let restored := State.popWorkspace key shape fresh state
      let bodyTail : TerminalScopeBody (outer := outer) (ctx := ctx) (model := model) shapes :=
        fun {_} => quantumCellBody shape body
      let exit := terminalScopePopRecord transport same (History := History) shapes bodyTail
      let sameRegister := congrArg (·.prod Reference) (terminalScopeRegister transport same shapes)
      let Earlier := model.HiddenState ×
        (History × (terminalCircuit transport same shapes bodyTail).Path)
      let update (entry : Store (previous.1.addWorkspace key shape fresh) × Earlier) :=
        (Store.popWorkspace key shape fresh entry.1, entry.2)
      change popTerminalCircuitState transport same Reference shapes bodyTail restored = _
      have tail := ih transport same bodyTail restored
      have close := State.state_popWorkspace_as_mapClassical key shape fresh Reference state
      have carried := cast_workspace_exit sameRegister state close
      exact tail.trans ((congrArg (fun input => input.mapClassical exit) carried).trans
        (Circuit.mapClassical_comp_any (castScopeRegister sameRegister state) update exit))

end

end QuantumAlg.Execution.ClassicalWorkspace.AllocationSource
