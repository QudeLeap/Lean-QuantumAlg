/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Terminal.State

/-! # A measured effect follows the same paid classical workspace stack -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace AllocationSource

noncomputable section

private lemma pushes_workspace_pullback {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {Reference : Register} {History : Type} [Fintype History]
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys) :
    PullsBack (fun state : State ctx Reference History => state.pushWorkspace key shape fresh) := by
  intro effects
  let update (original : Store ctx × History) :=
    (original.1.pushWorkspace key shape fresh, original.2)
  refine ⟨fun original => effects (update original), fun state => ?_⟩
  have pushed := State.state_pushWorkspace_as_mapClassical key shape fresh Reference state
  exact (congrArg (fun next => next.effectWeight effects) pushed).trans
    (ExecutionState.effectWeight_mapClassical_decision _ state update effects)

private lemma pops_workspace_pullback {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {Reference : Register} {History : Type} [Fintype History]
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys) :
    PullsBack (fun state : State (ctx.addWorkspace key shape fresh) Reference History =>
      State.popWorkspace key shape fresh state) := by
  intro effects
  let update (original : Store (ctx.addWorkspace key shape fresh) × History) :=
    (Store.popWorkspace key shape fresh original.1, original.2)
  refine ⟨fun original => effects (update original), fun state => ?_⟩
  have removed := State.state_popWorkspace_as_mapClassical key shape fresh Reference state
  exact (congrArg (fun next => next.effectWeight effects) removed).trans
    (ExecutionState.effectWeight_mapClassical_decision _ state update effects)

private lemma terminal_state_pullback {kind : ProblemKind} {outer ctx : RuntimeCtx kind}
    (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)
    (Reference : Register) {History : Type} [Fintype History] (shapes : List CShape) :
    PullsBack (terminalStateFrom transport same Reference (History := History) shapes) := by
  induction shapes with
  | nil => exact fun effects => ⟨effects, fun _ => rfl⟩
  | cons shape rest ih =>
      let previous := terminalFrameFrom transport same rest
      intro effects
      have push := pushes_workspace_pullback (Reference := Reference) (History := History)
        previous.1.canonicalFreshKey shape previous.1.canonicalFreshKey_fresh
      obtain ⟨atPrevious, later⟩ := push effects
      obtain ⟨atInput, earlier⟩ := ih atPrevious
      exact ⟨atInput, fun state =>
        (later (terminalStateFrom transport same Reference rest state)).trans (earlier state)⟩

private lemma terminal_releases_pullback {model : ExecutionModel} {outer ctx : RuntimeCtx
  model.kind}
    (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)
    (Reference : Register) {History : Type} [Fintype History]
    (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes), cells.Distinct →
      (lift : Transport outer inner) → cells.TransportSeparated lift →
      outer.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
        Circuit model inner inner) :
    PullsBack (popTerminalCircuitState transport same Reference (History := History) shapes body) :=
    by
  induction shapes generalizing ctx with
  | nil => exact fun effects => ⟨effects, fun _ => rfl⟩
  | cons shape rest ih =>
      let previous := terminalFrameFrom transport same rest
      exact (pops_workspace_pullback (Reference := Reference)
        previous.1.canonicalFreshKey shape previous.1.canonicalFreshKey_fresh).comp
        (ih transport same (quantumCellBody shape body))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
