/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Frame
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Blocks

/-!
# Terminal source of classical workspace allocation

The terminal frame records the allocator's actual tail-first canonical pushes.
Its source state is computed separately. Equality of child factors at this
specific frame and source determines every original pop-record fiber.
-/

namespace QuantumAlg.Execution.ClassicalWorkspace.AllocationSource
noncomputable section
open ClassicalWorkspace

/-- The existing actual canonical lexical head supplies these same six static fields. -/
def frameStep {kind : ProblemKind} {outer parent inner : RuntimeCtx kind}
    (shape : CShape) {shapes : List CShape}
    (frame : QuantumAllocationFrame outer parent inner shapes) :
    QuantumAllocationFrame outer parent
      (inner.addWorkspace inner.canonicalFreshKey shape inner.canonicalFreshKey_fresh)
      (shape :: shapes) :=
  let next := quantumCellStep shape frame.cells frame.distinct frame.transport frame.separated
    frame.same frame.extension
  ⟨next.cells, next.distinct, next.transport, next.separated, next.same, next.extension⟩

/-- Only the actual static tail-first canonical workspace data is reified here. -/
def terminalFrameFrom {kind : ProblemKind} {outer ctx : RuntimeCtx kind}
    (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires) :
    (shapes : List CShape) → Σ inner, QuantumAllocationFrame outer ctx inner shapes
  | [] => ⟨ctx, ⟨Cells.nil, by trivial, transport,
      Cells.workspaceCells_transportSeparated_nil transport, same, WorkspacePrefix.refl ctx⟩⟩
  | shape :: shapes =>
      let previous := terminalFrameFrom transport same shapes
      ⟨_, frameStep shape previous.2⟩

/-- The real pushes are computed separately; the structural frame contains no state or action. -/
def terminalStateFrom {kind : ProblemKind} {outer ctx : RuntimeCtx kind}
    (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)
    (Reference : Register) {History : Type} [Fintype History] :
    (shapes : List CShape) → State ctx Reference History →
      State (terminalFrameFrom transport same shapes).1 Reference History
  | [], state => state
  | shape :: shapes, state =>
      let previous := terminalFrameFrom transport same shapes
      (terminalStateFrom transport same Reference shapes state).pushWorkspace
        previous.1.canonicalFreshKey shape previous.1.canonicalFreshKey_fresh

/-- Any genuine invariant preserved by a real push holds at this exact terminal source. -/
lemma terminalState_allowed {kind : ProblemKind} {outer ctx : RuntimeCtx kind}
    (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)
    (Reference : Register) {History : Type} [Fintype History]
    (Allowed : ∀ {inner : RuntimeCtx kind}, Transport outer inner →
      State inner Reference History → Prop)
    (pushAllowed : ∀ {inner : RuntimeCtx kind} (lift : Transport outer inner)
      (key : StorageKey) (shape : CShape) (fresh : key ∉ inner.keys)
      (state : State inner Reference History), Allowed lift state →
        Allowed (lift.underWorkspace key shape fresh) (state.pushWorkspace key shape fresh))
    (shapes : List CShape) (state : State ctx Reference History)
    (allowed : Allowed transport state) :
    Allowed (terminalFrameFrom transport same shapes).2.transport
      (terminalStateFrom transport same Reference shapes state) := by
  induction shapes with
  | nil => exact allowed
  | cons shape shapes inductionHypothesis =>
      exact pushAllowed (terminalFrameFrom transport same shapes).2.transport
        (terminalFrameFrom transport same shapes).1.canonicalFreshKey shape
        (terminalFrameFrom transport same shapes).1.canonicalFreshKey_fresh
        (terminalStateFrom transport same Reference shapes state) inductionHypothesis

/-- The child factor data is read on the actual unique frame and actual pushed source. -/
def terminalBlocks {model : ExecutionModel} {outer ctx : RuntimeCtx model.kind}
    (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)
    (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes), cells.Distinct →
      (lift : Transport outer inner) → cells.TransportSeparated lift →
      outer.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
        Circuit model inner inner)
    (Reference : Register) {History : Type} [Fintype History]
    (bodyBlocks : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes)
      (distinct : cells.Distinct) (lift : Transport outer inner)
      (separated : cells.TransportSeparated lift)
      (innerSame : outer.quantumWires = inner.quantumWires) (extension : WorkspacePrefix ctx inner),
      State inner Reference (model.HiddenState × History) →
        CircuitBlocks (body cells distinct lift separated innerSame extension) Reference History)
    (state : State ctx Reference (model.HiddenState × History)) :=
  let actual := terminalFrameFrom transport same shapes
  bodyBlocks actual.2.cells actual.2.distinct actual.2.transport actual.2.separated
    actual.2.same actual.2.extension (terminalStateFrom transport same Reference shapes state)

/-- All original pop-record fibers depend on exactly this real terminal child input. -/
lemma blocksWithCellsFrom_congr_terminal {model : ExecutionModel}
    {outer ctx : RuntimeCtx model.kind}
    (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)
    (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes), cells.Distinct →
      (lift : Transport outer inner) → cells.TransportSeparated lift →
      outer.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
        Circuit model inner inner)
    (Reference : Register) {History : Type} [Fintype History]
    (left right : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes)
      (distinct : cells.Distinct) (lift : Transport outer inner)
      (separated : cells.TransportSeparated lift)
      (innerSame : outer.quantumWires = inner.quantumWires) (extension : WorkspacePrefix ctx inner),
      State inner Reference (model.HiddenState × History) →
        CircuitBlocks (body cells distinct lift separated innerSame extension) Reference History)
    (state : State ctx Reference (model.HiddenState × History))
    (agree : terminalBlocks transport same shapes body Reference left state =
      terminalBlocks transport same shapes body Reference right state) :
    blocksWithCellsFrom transport same shapes body Reference left state =
      blocksWithCellsFrom transport same shapes body Reference right state := by
  induction shapes generalizing ctx with
  | nil => exact agree
  | cons shape shapes inductionHypothesis =>
      change blocksWithCellsFrom transport same shapes (quantumCellBody shape body) Reference
        (quantumCellBlocks shape body Reference left) state =
          blocksWithCellsFrom transport same shapes (quantumCellBody shape body) Reference
            (quantumCellBlocks shape body Reference right) state
      apply inductionHypothesis
      dsimp only [terminalBlocks, terminalFrameFrom, terminalStateFrom, frameStep] at agree ⊢
      dsimp only [quantumCellBlocks, workspaceBlocks]
      exact congrArg (mapClassicalBlocks
        (fun entry => (Store.popWorkspace _ _ _ entry.1, entry.2))) agree

end
end QuantumAlg.Execution.ClassicalWorkspace.AllocationSource
