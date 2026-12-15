/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Source.Terminal
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Source
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Blocks
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-! # Static accounting of an allocation and its actual terminal circuit -/

namespace QuantumAlg.Execution.ClassicalWorkspace.AllocationSource

private lemma allocation_size_eq_terminal {model : ExecutionModel}
    {outer ctx : RuntimeCtx model.kind}
    (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)
    (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes), cells.Distinct →
      (lift : Transport outer inner) → cells.TransportSeparated lift →
      outer.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
        Circuit model inner inner) :
    (withCellsWithQuantumWiresFrom transport same shapes body).size =
      shapes.length + (terminalCircuit transport same shapes body).size := by
  induction shapes generalizing ctx with
  | nil => exact (Nat.zero_add _).symm
  | cons shape rest tail =>
      have terminalSize : (terminalCircuit transport same rest (quantumCellBody shape body)).size =
          1 + (terminalCircuit transport same (shape :: rest) body).size := rfl
      calc
        _ = rest.length + (terminalCircuit transport same rest (quantumCellBody shape body)).size :=
          tail transport same (quantumCellBody shape body)
        _ = rest.length + (1 + (terminalCircuit transport same (shape :: rest) body).size) :=
          congrArg (Nat.add rest.length) terminalSize
        _ = (shape :: rest).length + (terminalCircuit transport same (shape :: rest) body).size :=
          (Nat.add_assoc _ _ _).symm

end QuantumAlg.Execution.ClassicalWorkspace.AllocationSource
