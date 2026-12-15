/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Classical.Workspace.Allocate
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-!
# Static size of heterogeneous lexical allocation

Each allocated shape stores one workspace node around the same body. The
count is independent of storage keys, transports and operand bit widths.
-/

namespace QuantumAlg.Execution.ClassicalWorkspace

/-- A fixed-size continuation gains exactly one syntax node for each lexical cell. -/
public lemma withCellsFrom_size {model : ExecutionModel} {outer ctx : RuntimeCtx model.kind}
    (transport : Transport outer ctx) (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes), cells.Distinct →
      (innerTransport : Transport outer inner) → cells.TransportSeparated innerTransport →
        Circuit model inner inner)
    (size : Nat)
    (bodySize : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes)
      (distinct : cells.Distinct) (innerTransport : Transport outer inner)
      (separated : cells.TransportSeparated innerTransport),
      (body cells distinct innerTransport separated).size = size) :
    (withCellsFrom transport shapes body).size = shapes.length + size := by
  induction shapes generalizing ctx size with
  | nil =>
      simpa only [withCellsFrom, List.length_nil, Nat.zero_add] using
        bodySize Cells.nil (by trivial) transport
          (Cells.workspaceCells_transportSeparated_nil transport)
  | cons shape shapes inductionHypothesis =>
      dsimp only [withCellsFrom]
      refine (inductionHypothesis transport _ (1 + size) ?_).trans ?_
      · intro inner cells distinct innerTransport separated
        exact (Circuit.circuit_workspace_size _ _ _ _ _).trans
          (congrArg (Nat.add 1) (bodySize _ _ _ _))
      · simp only [List.length_cons]
        omega

/-- Direct allocation has the same size formula with the caller's identity transport. -/
public lemma withCells_size {model : ExecutionModel} (ctx : RuntimeCtx model.kind)
    (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes), cells.Distinct →
      (transport : Transport ctx inner) → cells.TransportSeparated transport →
        Circuit model inner inner)
    (size : Nat)
    (bodySize : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes)
      (distinct : cells.Distinct) (transport : Transport ctx inner)
      (separated : cells.TransportSeparated transport),
      (body cells distinct transport separated).size = size) :
    (withCells ctx shapes body).size = shapes.length + size :=
  withCellsFrom_size (Transport.id ctx) shapes body size bodySize

end QuantumAlg.Execution.ClassicalWorkspace
