/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import Lean.Elab.Tactic.Omega

/-!
# Static size of classical allocation preserving quantum wires

Every allocated cell contributes one workspace node. A uniform size for the
continuation therefore gives an exact count for the complete allocation,
independently of the transported storage addresses and workspace-prefix proofs.
-/

namespace QuantumAlg.Execution.ClassicalWorkspace

/-- The real allocator adds one syntax node per shape to a uniformly sized continuation. -/
public lemma withCellsWithQuantumWiresFrom_size {model : ExecutionModel}
    {outer ctx : RuntimeCtx model.kind} (transport : Transport outer ctx)
    (same : outer.quantumWires = ctx.quantumWires) (shapes : List CShape) (amount : Nat) :
    ∀ (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes),
      cells.Distinct → (innerTransport : Transport outer inner) →
      cells.TransportSeparated innerTransport → outer.quantumWires = inner.quantumWires →
      WorkspacePrefix ctx inner → Circuit model inner inner),
      (∀ {inner} cells distinct innerTransport separated innerSame extension,
        (body (inner := inner) cells distinct innerTransport separated innerSame extension).size =
          amount) →
      (withCellsWithQuantumWiresFrom transport same shapes body).size =
        shapes.length + amount := by
  induction shapes generalizing amount with
  | nil =>
      intro body uniform
      simpa only [withCellsWithQuantumWiresFrom, List.length_nil, Nat.zero_add] using
        uniform Cells.nil (by trivial) transport
          (Cells.workspaceCells_transportSeparated_nil transport) same (WorkspacePrefix.refl ctx)
  | cons shape shapes ih =>
      intro body uniform
      rw [withCellsWithQuantumWiresFrom]
      calc
        _ = shapes.length + (1 + amount) := ih (1 + amount) _ (by
          intro inner cells distinct innerTransport separated innerSame extension
          change 1 + (body _ _ _ _ _ _).size = 1 + amount
          rw [uniform])
        _ = (shape :: shapes).length + amount := by
          simp only [List.length_cons]
          omega

end QuantumAlg.Execution.ClassicalWorkspace
