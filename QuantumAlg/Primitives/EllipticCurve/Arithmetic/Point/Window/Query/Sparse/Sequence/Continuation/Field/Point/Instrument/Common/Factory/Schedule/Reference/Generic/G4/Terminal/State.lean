/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Source.Execution
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.Naturality.TerminalReference

/-! # Actual state exit from the terminal allocation frame

Only the existing workspace exits are iterated, in the allocator's original
tail-first order. The old matrix fibers characterize this computation exactly.
-/

namespace QuantumAlg.Execution.ClassicalWorkspace.AllocationSource

open ClassicalWorkspace

noncomputable section

/-- Exit the original real scopes without discarding any overwritten-store fiber. -/
def popTerminalCircuitState {model : ExecutionModel} {outer ctx : RuntimeCtx model.kind}
    (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)
    (Reference : Register) {History : Type} [Fintype History] :
    (shapes : List CShape) →
      (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes), cells.Distinct →
        (lift : Transport outer inner) → cells.TransportSeparated lift →
        outer.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
          Circuit model inner inner) →
      State (terminalFrameFrom transport same shapes).1 Reference
        (model.HiddenState × (History × (terminalCircuit transport same shapes body).Path)) →
      State ctx Reference (model.HiddenState ×
        (History × (withCellsWithQuantumWiresFrom transport same shapes body).Path))
  | [], _, state => state
  | shape :: shapes, body, state =>
      let previous := terminalFrameFrom transport same shapes
      popTerminalCircuitState transport same Reference shapes (quantumCellBody shape body)
        (State.popWorkspace previous.1.canonicalFreshKey shape
          previous.1.canonicalFreshKey_fresh state)

/-- The actual exits have exactly all the original finite matrix fibers. -/
private lemma popTerminalCircuitState_blocks {model : ExecutionModel}
    {outer ctx : RuntimeCtx model.kind}
    (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)
    (Reference : Register) {History : Type} [Fintype History]
    (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes), cells.Distinct →
      (lift : Transport outer inner) → cells.TransportSeparated lift →
      outer.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
        Circuit model inner inner)
    (state : State (terminalFrameFrom transport same shapes).1 Reference
      (model.HiddenState × (History × (terminalCircuit transport same shapes body).Path))) :
    (fun returned =>
      ((popTerminalCircuitState transport same Reference shapes body state).block
        returned).matrix) =
      popTerminalCircuitBlocks transport same Reference shapes body
        (fun returned => (state.block returned).matrix) := by
  induction shapes generalizing ctx with
  | nil => rfl
  | cons shape shapes inductionHypothesis =>
      let previous := terminalFrameFrom transport same shapes
      change (fun returned =>
        ((popTerminalCircuitState transport same Reference shapes (quantumCellBody shape body)
          (State.popWorkspace previous.1.canonicalFreshKey shape
            previous.1.canonicalFreshKey_fresh state)).block returned).matrix) = _
      rw [inductionHypothesis]
      have released := State.state_popWorkspace_as_mapClassical
        previous.1.canonicalFreshKey shape previous.1.canonicalFreshKey_fresh Reference state
      have matrices := (congrArg (fun output =>
        fun returned => (output.block returned).matrix) released).trans
          (mapClassicalBlocks_actual state (fun entry =>
            (Store.popWorkspace previous.1.canonicalFreshKey shape
              previous.1.canonicalFreshKey_fresh entry.1, entry.2)))
      exact congrArg
        (popTerminalCircuitBlocks transport same Reference shapes (quantumCellBody shape body))
        matrices

/-- Untouched reference actions pass through the same actual exits on arbitrary virtual states. -/
private lemma popTerminalCircuitState_reference_unitary {model : ExecutionModel}
    {outer ctx : RuntimeCtx model.kind}
    (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)
    (Reference : Register) (operator : UnitaryOperator Reference)
    (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes), cells.Distinct →
      (lift : Transport outer inner) → cells.TransportSeparated lift →
      outer.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
        Circuit model inner inner)
    {History : Type} [Fintype History]
    (state : State (terminalFrameFrom transport same shapes).1 Reference
      (model.HiddenState × (History × (terminalCircuit transport same shapes body).Path))) :
    popTerminalCircuitState transport same Reference shapes body
        (state.applyUnitary (fun _ => UnitaryOperator.prodTensor
          (1 : UnitaryOperator (terminalFrameFrom transport same shapes).1.register) operator)) =
      (popTerminalCircuitState transport same Reference shapes body state).applyUnitary
        (fun _ => UnitaryOperator.prodTensor (1 : UnitaryOperator ctx.register) operator) := by
  let initial := UnitaryOperator.prodTensor
    (1 : UnitaryOperator (terminalFrameFrom transport same shapes).1.register) operator
  have acted := popTerminalCircuitState_blocks transport same Reference shapes body
    (state.applyUnitary (fun _ => initial))
  have source : (fun returned =>
      ((state.applyUnitary (fun _ => initial)).block returned).matrix) =
      (fun returned => (initial : HilbertOperator _) * (state.block returned).matrix *
        (initial : HilbertOperator _).conjTranspose) := by
    funext returned
    exact DensityOperator.applyUnitary_matrix initial (state.block returned)
  have covariance := popTerminalCircuitBlocks_reference_unitary transport same Reference
    operator shapes body (fun returned => (state.block returned).matrix)
  have original := popTerminalCircuitState_blocks transport same Reference shapes body state
  have complete := acted.trans
    ((congrArg (popTerminalCircuitBlocks transport same Reference shapes body) source).trans
      covariance)
  apply ExecutionState.ext
  intro returned
  apply DensityOperator.ext
  rw [congrFun complete returned]
  simp only [ExecutionState.applyUnitary_block, DensityOperator.applyUnitary_matrix]
  rw [congrFun original returned]

/-- The native terminal execution followed by those exits is the original complete execution. -/
private lemma execute_eq_popTerminalState {model : ExecutionModel}
    {outer ctx : RuntimeCtx model.kind}
    (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)
    (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes), cells.Distinct →
      (lift : Transport outer inner) → cells.TransportSeparated lift →
      outer.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
        Circuit model inner inner)
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (withCellsWithQuantumWiresFrom transport same shapes body).execute environment Reference
      state =
      popTerminalCircuitState transport same Reference shapes body
        ((terminalCircuit transport same shapes body).execute environment Reference
          (terminalStateFrom transport same Reference shapes state)) := by
  have native := execute_eq_popTerminal transport same shapes body environment Reference state
  have exited := popTerminalCircuitState_blocks transport same Reference shapes body
    ((terminalCircuit transport same shapes body).execute environment Reference
      (terminalStateFrom transport same Reference shapes state))
  apply ExecutionState.ext
  intro returned
  apply DensityOperator.ext
  exact congrFun (native.trans exited.symm) returned

end

end QuantumAlg.Execution.ClassicalWorkspace.AllocationSource
