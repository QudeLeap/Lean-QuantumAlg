module
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Source
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Blocks

/-! # The actual allocator and its unique terminal child retain exactly the same full path.

This equality follows only the original tail-first canonical workspace constructors. It neither
selects a path nor deletes any history, Store, hidden-state or measurement coordinate.
-/

namespace QuantumAlg.Execution.ClassicalWorkspace.AllocationSource
open ClassicalWorkspace
noncomputable section

def terminalCircuit {model : ExecutionModel} {outer ctx : RuntimeCtx model.kind}
    (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)
    (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes), cells.Distinct →
      (lift : Transport outer inner) → cells.TransportSeparated lift →
      outer.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
        Circuit model inner inner) :
    Circuit model (terminalFrameFrom transport same shapes).1
      (terminalFrameFrom transport same shapes).1 :=
  let actual := terminalFrameFrom transport same shapes
  body actual.2.cells actual.2.distinct actual.2.transport actual.2.separated
    actual.2.same actual.2.extension

lemma allocation_path_eq_terminal {model : ExecutionModel}
    {outer ctx : RuntimeCtx model.kind}
    (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)
    (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes), cells.Distinct →
      (lift : Transport outer inner) → cells.TransportSeparated lift →
      outer.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
        Circuit model inner inner) :
    (withCellsWithQuantumWiresFrom transport same shapes body).Path =
      (terminalCircuit transport same shapes body).Path := by
  induction shapes generalizing ctx with
  | nil => rfl
  | cons shape shapes inductionHypothesis =>
      change (withCellsWithQuantumWiresFrom transport same shapes
        (quantumCellBody shape body)).Path = _
      exact inductionHypothesis transport same (quantumCellBody shape body)

end
end QuantumAlg.Execution.ClassicalWorkspace.AllocationSource
