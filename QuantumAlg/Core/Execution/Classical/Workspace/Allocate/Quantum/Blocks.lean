/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum
import all QuantumAlg.Core.Execution.Classical.Workspace.Blocks

/-!
# Complete block data through the actual classical allocation list

The data recursion follows the allocator's tail-first order. Each real child
receives the actual pushed state, and each exit sums the full pop-record fiber.
The prediction contains no execution of the supplied child circuit.
-/

namespace QuantumAlg.Execution.ClassicalWorkspace

noncomputable section

/-- The structural cells and references produced by one actual lexical head. -/
private structure QuantumCellStep {kind : ProblemKind}
    (outer parent inner : RuntimeCtx kind) (shape : CShape) (shapes : List CShape) where
  cells : Cells (inner.addWorkspace inner.canonicalFreshKey shape
    inner.canonicalFreshKey_fresh) (shape :: shapes)
  distinct : cells.Distinct
  transport : Transport outer
    (inner.addWorkspace inner.canonicalFreshKey shape inner.canonicalFreshKey_fresh)
  separated : cells.TransportSeparated transport
  same : outer.quantumWires =
    (inner.addWorkspace inner.canonicalFreshKey shape inner.canonicalFreshKey_fresh).quantumWires
  extension : WorkspacePrefix parent
    (inner.addWorkspace inner.canonicalFreshKey shape inner.canonicalFreshKey_fresh)

private def quantumCellStep {kind : ProblemKind} {outer parent inner : RuntimeCtx kind}
    (shape : CShape) {shapes : List CShape} (cells : Cells inner shapes)
    (distinct : cells.Distinct) (transport : Transport outer inner)
    (separated : cells.TransportSeparated transport)
    (same : outer.quantumWires = inner.quantumWires)
    (extension : WorkspacePrefix parent inner) : QuantumCellStep outer parent inner shape shapes :=
  let key := inner.canonicalFreshKey
  let fresh : key ∉ inner.keys := inner.canonicalFreshKey_fresh
  let output := CWriteRef.workspaceHead inner key shape fresh
  let lifted := cells.underWorkspace key shape fresh
  let head : Cell (inner.addWorkspace key shape fresh) shape := { ref := output, role := rfl }
  let allCells := Cells.cons head lifted
  { cells := allCells
    distinct := Cells.workspaceCells_cons_distinct head lifted
      (by
        simp only [head, output, CWriteRef.workspaceHead, CStorageRef.workspaceHead]
        exact Cells.workspaceCells_underWorkspace_avoids_fresh cells key shape fresh)
      (Cells.workspaceCells_underWorkspace_distinct cells distinct key shape fresh)
    transport := transport.underWorkspace key shape fresh
    separated := Cells.workspaceCells_transportSeparated_extend cells transport
      key shape fresh separated
    same := quantumWires_same_underWorkspace same key shape fresh
    extension := extension.underWorkspace key shape fresh }

private def quantumCellBody {model : ExecutionModel} {outer parent : RuntimeCtx model.kind}
    (shape : CShape) {shapes : List CShape}
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner (shape :: shapes)),
      cells.Distinct → (transport : Transport outer inner) → cells.TransportSeparated transport →
      outer.quantumWires = inner.quantumWires → WorkspacePrefix parent inner →
        Circuit model inner inner)
    {inner : RuntimeCtx model.kind} (cells : Cells inner shapes) (distinct : cells.Distinct)
    (transport : Transport outer inner) (separated : cells.TransportSeparated transport)
    (same : outer.quantumWires = inner.quantumWires) (extension : WorkspacePrefix parent inner) :
    Circuit model inner inner :=
  let next := quantumCellStep shape cells distinct transport separated same extension
  Circuit.workspace inner inner.canonicalFreshKey shape inner.canonicalFreshKey_fresh
    (body next.cells next.distinct next.transport next.separated next.same next.extension)

private def quantumCellBlocks {model : ExecutionModel} {outer parent : RuntimeCtx model.kind}
    (shape : CShape) {shapes : List CShape}
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner (shape :: shapes)),
      cells.Distinct → (transport : Transport outer inner) → cells.TransportSeparated transport →
      outer.quantumWires = inner.quantumWires → WorkspacePrefix parent inner →
        Circuit model inner inner)
    (Reference : Register) {History : Type} [Fintype History]
    (bodyBlocks : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner (shape :: shapes))
      (distinct : cells.Distinct) (transport : Transport outer inner)
      (separated : cells.TransportSeparated transport)
      (same : outer.quantumWires = inner.quantumWires)
      (extension : WorkspacePrefix parent inner),
      State inner Reference (model.HiddenState × History) →
        CircuitBlocks (body cells distinct transport separated same extension) Reference History)
    {inner : RuntimeCtx model.kind} (cells : Cells inner shapes) (distinct : cells.Distinct)
    (transport : Transport outer inner) (separated : cells.TransportSeparated transport)
    (same : outer.quantumWires = inner.quantumWires) (extension : WorkspacePrefix parent inner)
    (state : State inner Reference (model.HiddenState × History)) :
    CircuitBlocks (quantumCellBody shape body cells distinct transport separated same extension)
      Reference History :=
  let next := quantumCellStep shape cells distinct transport separated same extension
  workspaceBlocks inner.canonicalFreshKey shape inner.canonicalFreshKey_fresh
    (body next.cells next.distinct next.transport next.separated next.same next.extension)
    Reference
    (bodyBlocks next.cells next.distinct next.transport next.separated next.same next.extension)
    state

/-- The supplied full child matrices pass through exactly the original real allocation scopes. -/
def blocksWithCellsFrom {model : ExecutionModel} {outer ctx : RuntimeCtx model.kind}
    (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)
    (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes), cells.Distinct →
      (innerTransport : Transport outer inner) → cells.TransportSeparated innerTransport →
      outer.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
        Circuit model inner inner)
    (Reference : Register) {History : Type} [Fintype History]
    (bodyBlocks : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes)
      (distinct : cells.Distinct) (innerTransport : Transport outer inner)
      (separated : cells.TransportSeparated innerTransport)
      (innerSame : outer.quantumWires = inner.quantumWires) (extension : WorkspacePrefix ctx inner),
      State inner Reference (model.HiddenState × History) →
        CircuitBlocks (body cells distinct innerTransport separated innerSame extension)
          Reference History)
    (state : State ctx Reference (model.HiddenState × History)) :
    CircuitBlocks (withCellsWithQuantumWiresFrom transport same shapes body) Reference History :=
  match shapes with
  | [] => bodyBlocks Cells.nil (by trivial) transport
      (Cells.workspaceCells_transportSeparated_nil transport) same (WorkspacePrefix.refl ctx) state
  | shape :: shapes =>
      blocksWithCellsFrom transport same shapes (quantumCellBody shape body) Reference
        (quantumCellBlocks shape body Reference bodyBlocks) state

/-- Supported-state child equations pass through the same actual allocation recursion. -/
lemma blocksWithCellsFrom_actual {model : ExecutionModel} {outer ctx : RuntimeCtx model.kind}
    (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)
    (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes), cells.Distinct →
      (innerTransport : Transport outer inner) → cells.TransportSeparated innerTransport →
      outer.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
        Circuit model inner inner)
    (Reference : Register) {History : Type} [Fintype History]
    (bodyBlocks : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes)
      (distinct : cells.Distinct) (innerTransport : Transport outer inner)
      (separated : cells.TransportSeparated innerTransport)
      (innerSame : outer.quantumWires = inner.quantumWires) (extension : WorkspacePrefix ctx inner),
      State inner Reference (model.HiddenState × History) →
        CircuitBlocks (body cells distinct innerTransport separated innerSame extension)
          Reference History)
    (environment : model.Environment)
    (Allowed : ∀ {inner : RuntimeCtx model.kind}, Transport outer inner →
      State inner Reference (model.HiddenState × History) → Prop)
    (pushAllowed : ∀ {inner : RuntimeCtx model.kind} (lift : Transport outer inner)
      (key : StorageKey) (shape : CShape) (fresh : key ∉ inner.keys)
      (state : State inner Reference (model.HiddenState × History)),
      Allowed lift state → Allowed (lift.underWorkspace key shape fresh)
        (state.pushWorkspace key shape fresh))
    (bodyActual : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes)
      (distinct : cells.Distinct) (lift : Transport outer inner)
      (separated : cells.TransportSeparated lift)
      (innerSame : outer.quantumWires = inner.quantumWires)
      (extension : WorkspacePrefix ctx inner)
      (state : State inner Reference (model.HiddenState × History)), Allowed lift state →
      (fun returned =>
        (((body cells distinct lift separated innerSame extension).execute
          environment Reference state).block returned).matrix) =
        bodyBlocks cells distinct lift separated innerSame extension state)
    (state : State ctx Reference (model.HiddenState × History))
    (allowed : Allowed transport state) :
    (fun returned =>
      (((withCellsWithQuantumWiresFrom transport same shapes body).execute
        environment Reference state).block returned).matrix) =
      blocksWithCellsFrom transport same shapes body Reference bodyBlocks state := by
  induction shapes generalizing ctx with
  | nil =>
      exact bodyActual Cells.nil (by trivial) transport
        (Cells.workspaceCells_transportSeparated_nil transport) same
        (WorkspacePrefix.refl ctx) state allowed
  | cons shape shapes inductionHypothesis =>
      change (fun returned =>
        (((withCellsWithQuantumWiresFrom transport same shapes (quantumCellBody shape body)).execute
          environment Reference state).block returned).matrix) =
        blocksWithCellsFrom transport same shapes (quantumCellBody shape body) Reference
          (quantumCellBlocks shape body Reference bodyBlocks) state
      apply inductionHypothesis
      · intro inner cells distinct lift separated innerSame extension current currentAllowed
        dsimp only [quantumCellBody, quantumCellBlocks]
        apply workspaceBlocks_actual
        apply bodyActual
        exact pushAllowed lift inner.canonicalFreshKey shape inner.canonicalFreshKey_fresh
          current currentAllowed
      · exact allowed

end
end QuantumAlg.Execution.ClassicalWorkspace
