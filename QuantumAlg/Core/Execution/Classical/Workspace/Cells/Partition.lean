/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Workspace.Cells.Package
import all QuantumAlg.Core.Execution.Classical.Workspace.Cells.Initialization

/-! # Pure partitioning of the same actual heterogeneous lexical cells

No instruction or allocation is introduced here. A fixed shape-list boundary
partitions the existing references and preserves every actual physical key,
initial value, caller-read separation and cross-package exclusion.
-/

namespace QuantumAlg.Execution.ClassicalWorkspace.Cells.Partition
noncomputable section
variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {shapes : List CShape}

/-- Concatenate the same live references without changing their shapes or ownership roles. -/
def append {left right : List CShape} :
    Cells ctx left → Cells ctx right → Cells ctx (left ++ right)
  | .nil, latter => latter
  | .cons head tail, latter => .cons head (append tail latter)

/-- Partition actual references at a fixed shape-list boundary; no values are read or written. -/
def split (left : List CShape) {right : List CShape} :
    Cells ctx (left ++ right) → Cells ctx left × Cells ctx right :=
  match left with
  | [] => fun cells => (.nil, cells)
  | _shape :: tail => fun
      | .cons head cells =>
          let parts := split tail cells
          (.cons head parts.1, parts.2)

/-- Rejoining a partition returns the identical actual cell collection. -/
lemma append_split (left : List CShape) {right : List CShape}
    (cells : Cells ctx (left ++ right)) :
    append (split left cells).1 (split left cells).2 = cells := by
  induction left with
  | nil => rfl
  | cons shape tail induction =>
      cases cells with
      | cons head cells =>
          exact congrArg (Cells.cons head) (induction cells)

/-- Partitioning preserves the complete ordered physical key list. -/
lemma split_keys (left : List CShape) {right : List CShape}
    (cells : Cells ctx (left ++ right)) :
    (split left cells).1.keys ++ (split left cells).2.keys = cells.keys := by
  induction left with
  | nil => rfl
  | cons shape tail induction =>
      cases cells with
      | cons head cells =>
          exact congrArg (List.cons head.ref.key) (induction cells)

/-- Avoidance is precisely absence from the real physical key list. -/
lemma avoids_iff (cells : Cells ctx shapes) (key : StorageKey) :
    cells.AvoidsKey key ↔ key ∉ cells.keys := by
  induction cells with
  | nil => simp [Cells.AvoidsKey, Cells.keys]
  | cons head tail induction =>
      simp only [Cells.AvoidsKey, Cells.keys, List.mem_cons, not_or, induction, ne_comm]

/-- Real cell distinctness is exactly duplicate freedom of its actual ordered physical keys. -/
lemma distinct_iff (cells : Cells ctx shapes) : cells.Distinct ↔ cells.keys.Nodup := by
  constructor
  · exact workspaceCells_distinct_keys_nodup cells
  · induction cells with
    | nil => intro _; trivial
    | cons head tail induction =>
        intro keys
        have parts := List.nodup_cons.mp keys
        exact ⟨(avoids_iff tail head.ref.key).mpr parts.1, induction parts.2⟩

/-- Both actual packages inherit physical distinctness from the complete allocation. -/
lemma split_distinct (left : List CShape) {right : List CShape}
    (cells : Cells ctx (left ++ right)) (distinct : cells.Distinct) :
    (split left cells).1.Distinct ∧ (split left cells).2.Distinct := by
  have keys : ((split left cells).1.keys ++ (split left cells).2.keys).Nodup := by
    rw [split_keys]
    exact workspaceCells_distinct_keys_nodup cells distinct
  have parts := List.nodup_append.mp keys
  exact ⟨(distinct_iff _).mpr parts.1, (distinct_iff _).mpr parts.2.1⟩

/-- The two packages have exactly the cross-key exclusion supplied by the original allocation. -/
lemma split_cross (left : List CShape) {right : List CShape}
    (cells : Cells ctx (left ++ right)) (distinct : cells.Distinct) :
    CrossSeparated (split left cells).1 (split left cells).2 := by
  have keys : ((split left cells).1.keys ++ (split left cells).2.keys).Nodup := by
    rw [split_keys]
    exact workspaceCells_distinct_keys_nodup cells distinct
  have parts := List.nodup_append.mp keys
  exact ⟨fun first second => parts.2.2 _ (workspaceCells_cellAt_key_mem_keys _ first)
    _ (workspaceCells_cellAt_key_mem_keys _ second)⟩

/-- Every structural caller read remains disjoint from both actual packages. -/
lemma split_transport_separated {outer : RuntimeCtx kind} (left : List CShape)
    {right : List CShape} (cells : Cells ctx (left ++ right)) (transport : Transport outer ctx)
    (separated : cells.TransportSeparated transport) :
    (split left cells).1.TransportSeparated transport ∧
      (split left cells).2.TransportSeparated transport := by
  induction left with
  | nil => exact ⟨trivial, separated⟩
  | cons shape tail induction =>
      cases cells with
      | cons head cells =>
          have parts := induction cells separated.2
          exact ⟨⟨separated.1, parts.1⟩, parts.2⟩

/-- Actual lexical initialization supplies every initial value in both packages. -/
lemma split_initialized (left : List CShape) {right : List CShape}
    (cells : Cells ctx (left ++ right)) (store : Store ctx)
    (initialized : cells.Initialized store) :
    (split left cells).1.Initialized store ∧ (split left cells).2.Initialized store := by
  induction left with
  | nil => exact ⟨trivial, initialized⟩
  | cons shape tail induction =>
      cases cells with
      | cons head cells =>
          have parts := induction cells initialized.2
          exact ⟨⟨initialized.1, parts.1⟩, parts.2⟩

end
end QuantumAlg.Execution.ClassicalWorkspace.Cells.Partition
