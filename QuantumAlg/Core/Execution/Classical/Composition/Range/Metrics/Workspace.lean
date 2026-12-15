/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Composition.Range.Metrics

/-! # Preserve actual resource charges through the current arbitrary lexical scope -/

namespace QuantumAlg.Circuit.PathMetric

open Execution ClassicalWorkspace

variable {model : ExecutionModel} (metric : PathMetric model)
    {outer ctx : RuntimeCtx model.kind} (transport : Transport outer ctx)
    (wires : outer.quantumWires = ctx.quantumWires) (shapes : List CShape)

variable (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes),
    cells.Distinct → (lift : Transport outer inner) → cells.TransportSeparated lift →
      outer.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
        Circuit model inner inner)

/-- The same allocation introduces no charge when each physical callback fits the bound. -/
lemma workspaceScope_le (limit : Nat)
    (bound : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes)
      (distinct : cells.Distinct) (lift : Transport outer inner)
      (separated : cells.TransportSeparated lift) (same : outer.quantumWires = inner.quantumWires)
      (extension : WorkspacePrefix ctx inner)
      (path : (body cells distinct lift separated same extension).Path),
      metric.charge (body cells distinct lift separated same extension) path ≤ limit)
    (path : (withCellsWithQuantumWiresFrom transport wires shapes body).Path) :
    metric.charge (withCellsWithQuantumWiresFrom transport wires shapes body) path ≤ limit := by
  have step := withCellsWithQuantumWiresFrom_property transport wires shapes body
    (fun _ _ circuit => ∀ selected : circuit.Path, metric.charge circuit selected ≤ limit)
    (fun _ _ key shape fresh code previous selected =>
      (metric.workspace _ key shape fresh code selected).le.trans (previous selected)) bound
  exact step path

end QuantumAlg.Circuit.PathMetric
