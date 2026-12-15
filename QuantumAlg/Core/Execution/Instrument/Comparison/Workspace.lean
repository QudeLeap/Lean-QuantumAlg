/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Blocks
import all QuantumAlg.Core.Execution.Instrument.Comparison.History

/-! # Compare identical lexical allocation scopes around different actual code -/

namespace QuantumAlg.Execution.ClassicalWorkspace

open Circuit

noncomputable section

variable {model : ExecutionModel} {outer ctx : RuntimeCtx model.kind}
  (environment : model.Environment)
  (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)
  (shapes : List CShape)
  (first second : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes),
    cells.Distinct → (lift : Transport outer inner) → cells.TransportSeparated lift →
      outer.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner → Circuit model inner
        inner)

/-- Matching real body states agree after each actual pair of pushes and pops. -/
lemma withCellsWithQuantumWiresFrom_sameStore
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes)
      (distinct : cells.Distinct) (lift : Transport outer inner)
      (separated : cells.TransportSeparated lift) (wires : outer.quantumWires = inner.quantumWires)
      (extension : WorkspacePrefix ctx inner),
      SameOutcomes environment (left := first cells distinct lift separated wires extension)
        (right := second cells distinct lift separated wires extension) (fun _ => ()) (fun _ =>
          ())) :
    SameOutcomes environment
      (left := withCellsWithQuantumWiresFrom transport same shapes first)
      (right := withCellsWithQuantumWiresFrom transport same shapes second)
      (fun _ => ()) (fun _ => ()) := by
  induction shapes with
  | nil =>
      exact body Cells.nil (by trivial) transport
        (Cells.workspaceCells_transportSeparated_nil transport) same (WorkspacePrefix.refl ctx)
  | cons shape rest ih =>
      change SameOutcomes environment
        (left := withCellsWithQuantumWiresFrom transport same rest (quantumCellBody shape first))
        (right := withCellsWithQuantumWiresFrom transport same rest (quantumCellBody shape second))
        (fun _ => ()) (fun _ => ())
      apply ih (quantumCellBody shape first) (quantumCellBody shape second)
      intro inner cells distinct lift separated wires extension
      let next := quantumCellStep shape cells distinct lift separated wires extension
      exact SameOutcomes.workspace environment inner.canonicalFreshKey shape
        inner.canonicalFreshKey_fresh
        (body next.cells next.distinct next.transport next.separated next.same next.extension)

end

end QuantumAlg.Execution.ClassicalWorkspace
