/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Size
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-!
# Independent static bounds through heterogeneous allocation

A uniform body allowance gains one syntax node for each actual lexical
cell. No stored branch or body constructor is discarded at allocation.
-/

namespace QuantumAlg.Execution.ClassicalWorkspace

/-- A bounded continuation gains one syntax node per actual lexical cell. -/
public lemma withCellsFrom_size_le {model : ExecutionModel} {outer ctx : RuntimeCtx model.kind}
    (transport : Transport outer ctx) (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes), cells.Distinct →
      (innerTransport : Transport outer inner) → cells.TransportSeparated innerTransport →
        Circuit model inner inner)
    (limit : Nat)
    (bodyBound : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes)
      (distinct : cells.Distinct) (innerTransport : Transport outer inner)
      (separated : cells.TransportSeparated innerTransport),
      (body cells distinct innerTransport separated).size ≤ limit) :
    (withCellsFrom transport shapes body).size ≤ shapes.length + limit := by
  induction shapes generalizing ctx limit with
  | nil =>
      simpa only [withCellsFrom, List.length_nil, Nat.zero_add] using
        bodyBound Cells.nil (by trivial) transport
          (Cells.workspaceCells_transportSeparated_nil transport)
  | cons shape shapes inductionHypothesis =>
      dsimp only [withCellsFrom]
      refine (inductionHypothesis transport _ (1 + limit) ?_).trans_eq ?_
      · intro inner cells distinct innerTransport separated
        exact (Circuit.circuit_workspace_size _ _ _ _ _).le.trans
          (Nat.add_le_add_left (bodyBound _ _ _ _) 1)
      · simp only [List.length_cons]
        omega

/-- Direct allocation retains the complete uniform body bound and every lexical cell. -/
public lemma withCells_size_le {model : ExecutionModel} (ctx : RuntimeCtx model.kind)
    (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes), cells.Distinct →
      (transport : Transport ctx inner) → cells.TransportSeparated transport →
        Circuit model inner inner)
    (limit : Nat)
    (bodyBound : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes)
      (distinct : cells.Distinct) (transport : Transport ctx inner)
      (separated : cells.TransportSeparated transport),
      (body cells distinct transport separated).size ≤ limit) :
    (withCells ctx shapes body).size ≤ shapes.length + limit :=
  withCellsFrom_size_le (Transport.id ctx) shapes body limit bodyBound

end QuantumAlg.Execution.ClassicalWorkspace
