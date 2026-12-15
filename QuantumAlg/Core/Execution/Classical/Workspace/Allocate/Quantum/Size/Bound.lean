/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Size

/-! # Size bounds across each actual lexical allocation preserving quantum wires -/

namespace QuantumAlg.Execution.ClassicalWorkspace

private lemma withCellsWithQuantumWiresFrom_size_le {model : ExecutionModel}
    {outer ctx : RuntimeCtx model.kind} (transport : Transport outer ctx)
    (same : outer.quantumWires = ctx.quantumWires) (shapes : List CShape) (amount : Nat) :
    ∀ (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes),
      cells.Distinct → (innerTransport : Transport outer inner) →
        cells.TransportSeparated innerTransport →
        outer.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
          Circuit model inner inner),
      (∀ {inner} cells distinct innerTransport separated innerSame extension,
        (body (inner := inner) cells distinct innerTransport separated
          innerSame extension).size ≤ amount) →
      (withCellsWithQuantumWiresFrom transport same shapes body).size ≤ shapes.length + amount := by
  induction shapes generalizing amount with
  | nil =>
    intro body bounded
    simpa only [withCellsWithQuantumWiresFrom, List.length_nil, Nat.zero_add] using
      bounded Cells.nil (by trivial) transport
        (Cells.workspaceCells_transportSeparated_nil transport)
        same (WorkspacePrefix.refl ctx)
  | cons shape shapes ih =>
    intro body bounded
    rw [withCellsWithQuantumWiresFrom]
    refine (ih (1 + amount) _ ?_).trans_eq ?_
    · intro inner cells distinct innerTransport separated innerSame extension
      change 1 + (body _ _ _ _ _ _).size ≤ 1 + amount
      exact Nat.add_le_add_left (bounded _ _ _ _ _ _) 1
    · simp only [List.length_cons]
      omega

end QuantumAlg.Execution.ClassicalWorkspace
