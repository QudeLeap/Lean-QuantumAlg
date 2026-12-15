module
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Source.Terminal
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Blocks

/-! # Complete original pop fibers, indexed by the actual allocator and terminal child paths.

Each constructor uses the same real canonical workspace and the same child Path. The dependent
recursion retains the original circuit path type rather than assuming a global definitional
identity between the allocator's path and its terminal body's path at a symbolic shape list.
-/

namespace QuantumAlg.Execution.ClassicalWorkspace.AllocationSource
open ClassicalWorkspace
noncomputable section

def popTerminalCircuitBlocks {model : ExecutionModel} {outer ctx : RuntimeCtx model.kind}
    (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)
    (Reference : Register) {History : Type} [Fintype History] :
    (shapes : List CShape) →
      (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes), cells.Distinct →
        (lift : Transport outer inner) → cells.TransportSeparated lift →
        outer.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
          Circuit model inner inner) →
      CircuitBlocks (terminalCircuit transport same shapes body) Reference History →
        CircuitBlocks (withCellsWithQuantumWiresFrom transport same shapes body) Reference History
  | [], _, matrices => matrices
  | shape :: shapes, body, matrices =>
      let previous := terminalFrameFrom transport same shapes
      popTerminalCircuitBlocks transport same Reference shapes (quantumCellBody shape body)
        (mapClassicalBlocks
          (fun entry : Store (previous.1.addWorkspace previous.1.canonicalFreshKey shape
              previous.1.canonicalFreshKey_fresh) ×
              (model.HiddenState ×
                (History × (terminalCircuit transport same (shape :: shapes) body).Path)) =>
            (Store.popWorkspace previous.1.canonicalFreshKey shape
              previous.1.canonicalFreshKey_fresh entry.1, entry.2)) matrices)

lemma blocksWithCellsFrom_eq_popTerminal {model : ExecutionModel}
    {outer ctx : RuntimeCtx model.kind}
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
    (state : State ctx Reference (model.HiddenState × History)) :
    blocksWithCellsFrom transport same shapes body Reference bodyBlocks state =
      popTerminalCircuitBlocks transport same Reference shapes body
        (terminalBlocks transport same shapes body Reference bodyBlocks state) := by
  induction shapes generalizing ctx with
  | nil => rfl
  | cons shape shapes inductionHypothesis =>
      change blocksWithCellsFrom transport same shapes (quantumCellBody shape body) Reference
        (quantumCellBlocks shape body Reference bodyBlocks) state = _
      rw [inductionHypothesis]
      rfl

end
end QuantumAlg.Execution.ClassicalWorkspace.AllocationSource
