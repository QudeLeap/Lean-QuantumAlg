/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Classical.Workspace.Cells.Index
import all QuantumAlg.Core.Execution.Classical.Workspace.Cells.Index

/-!
# Physical keys of dependent references to actual workspace cells

Shape transport changes no physical key. Dependent finite indexing therefore
inherits the original heterogeneous cell list's membership and distinctness.
-/

namespace QuantumAlg.Execution.ClassicalWorkspace

private lemma workspaceCell_cast_key {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {first second : CShape} (same : first = second) (cell : Cell ctx first) :
    (same ▸ cell).ref.toCStorageRef.key = cell.ref.toCStorageRef.key := by
  cases same
  rfl

/-- Dependent reference indexing retains the physical key of the actual list cell. -/
public lemma workspaceCells_refAt_key {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {count : Nat} (shape : Fin count → CShape)
    (cells : Cells ctx (List.ofFn shape)) (index : Fin count) :
    (refAt shape cells index).key =
      (cellAt cells (Fin.cast (by simp) index)).ref.toCStorageRef.key := by
  change (cellAtOfFn shape cells index).ref.toCStorageRef.key = _
  simp only [cellAtOfFn, workspaceCell_cast_key]

/-- Every dependent reference key belongs to the same actual cell list. -/
public lemma workspaceCells_refAt_key_mem_keys {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {count : Nat} (shape : Fin count → CShape)
    (cells : Cells ctx (List.ofFn shape)) (index : Fin count) :
    (refAt shape cells index).key ∈ cells.keys := by
  rw [workspaceCells_refAt_key]
  exact workspaceCells_cellAt_key_mem_keys cells _

/-- Actual allocator distinctness makes the dependent reference key projection injective. -/
public lemma workspaceCells_refAt_key_injective {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {count : Nat} (shape : Fin count → CShape)
    (cells : Cells ctx (List.ofFn shape)) (distinct : cells.Distinct) :
    Function.Injective (fun index => (refAt shape cells index).key) := by
  intro first second same
  have atSame :
      (cellAt cells (Fin.cast (by simp) first)).ref.toCStorageRef.key =
        (cellAt cells (Fin.cast (by simp) second)).ref.toCStorageRef.key :=
    (workspaceCells_refAt_key shape cells first).symm.trans
      (same.trans (workspaceCells_refAt_key shape cells second))
  have indexSame := workspaceCells_cellAt_key_injective cells distinct atSame
  apply Fin.ext
  exact congrArg (fun index : Fin (List.ofFn shape).length => index.val) indexSame

end QuantumAlg.Execution.ClassicalWorkspace
