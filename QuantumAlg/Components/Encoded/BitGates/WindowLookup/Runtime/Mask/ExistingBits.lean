/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Gates.ClassicalMask.Input
import all QuantumAlg.Core.Execution.Classical.Workspace.Cells.Index.Keys
import all QuantumAlg.Core.Execution.Store.Ext

/-! # Describe the already paid scalar parity cells in their original order -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable

open Execution Execution.ClassicalWorkspace

namespace ExistingBits

variable {ctx : RuntimeCtx .quantum}

private lemma shapes_succ (width : Nat) :
    Gate.ClassicalMask.copyShapes (width + 1) =
      .bit :: Gate.ClassicalMask.copyShapes width := by
  simp only [Gate.ClassicalMask.copyShapes, List.ofFn_succ]

/-- Read the exact existing parity cells through the fixed mask selector's typed list. -/
def cells : (width : Nat) → (refs : Fin width → CWriteRef ctx .bit) →
    (∀ index, (refs index).role = .workspace) → Cells ctx (Gate.ClassicalMask.copyShapes width)
  | 0, _, _ => .nil
  | width + 1, refs, roles =>
      (shapes_succ width).symm ▸ Cells.cons ⟨refs 0, roles 0⟩
        (cells width (refs ∘ Fin.succ) (fun index => roles index.succ))

private lemma cast_keys {before after : List CShape} (same : before = after)
    (list : Cells ctx before) : (same ▸ list : Cells ctx after).keys = list.keys := by
  cases same
  rfl

private lemma cells_keys (width : Nat) (refs : Fin width → CWriteRef ctx .bit)
    (roles : ∀ index, (refs index).role = .workspace) :
    (cells width refs roles).keys = List.ofFn (fun index => (refs index).key) := by
  induction width with
  | zero => rfl
  | succ width ih =>
      unfold cells
      rw [cast_keys, Cells.keys, List.ofFn_succ, ih]
      rfl

private lemma avoids_of_notMem {shapes : List CShape} (list : Cells ctx shapes)
    (key : StorageKey) (absent : key ∉ list.keys) : list.AvoidsKey key := by
  induction list with
  | nil => trivial
  | cons head tail ih =>
      exact ⟨fun same => absent (List.mem_cons.mpr (Or.inl same.symm)),
        ih (fun retained => absent (List.mem_cons_of_mem _ retained))⟩

private lemma distinct_of_keys {shapes : List CShape} (list : Cells ctx shapes)
    (unique : list.keys.Nodup) : list.Distinct := by
  induction list with
  | nil => trivial
  | cons head tail ih =>
      have parts := List.nodup_cons.mp unique
      exact ⟨avoids_of_notMem tail _ parts.1, ih parts.2⟩

/-- Real distinct parity destinations give the selector's required disjoint storage. -/
lemma cells_distinct (width : Nat) (refs : Fin width → CWriteRef ctx .bit)
    (roles : ∀ index, (refs index).role = .workspace)
    (unique : Function.Injective (fun index => (refs index).key)) :
    (cells width refs roles).Distinct := by
  apply distinct_of_keys
  rw [cells_keys]
  exact List.nodup_ofFn.mpr unique

private lemma cellAt_key {shapes : List CShape} (list : Cells ctx shapes)
    (index : Fin shapes.length) :
    list.keys[index.val]? = some (cellAt list index).ref.key := by
  induction list with
  | nil => exact Fin.elim0 index
  | cons head tail ih =>
      refine Fin.cases ?_ (fun following => ?_) index
      · rfl
      · exact ih following

private lemma write_eq_of_storage (first second : CWriteRef ctx .bit)
    (same : first.toCStorageRef = second.toCStorageRef) : first = second := by
  cases first
  cases second
  cases same
  rfl

/-- The selector reads the original parity destination including its original storage role. -/
lemma workspaceBit_cells (width : Nat) (refs : Fin width → CWriteRef ctx .bit)
    (roles : ∀ index, (refs index).role = .workspace) (index : Fin width) :
    Gate.ClassicalMask.workspaceBit (cells width refs roles) index = refs index := by
  let list := cells width refs roles
  have actualKeys : list.keys = List.ofFn (fun index => (refs index).key) :=
    cells_keys width refs roles
  have indexLength : width = (Gate.ClassicalMask.copyShapes width).length := by
    rw [Gate.ClassicalMask.copyShapes, List.length_ofFn]
  have lookup := cellAt_key list (Fin.cast indexLength index)
  rw [actualKeys, Fin.val_cast, List.getElem?_ofFn, dite_eq_left index.isLt] at lookup
  have same : (Gate.ClassicalMask.workspaceBit list index).key = (refs index).key :=
    (workspaceCells_refAt_key (fun _ : Fin width => CShape.bit) list index).trans
      (Option.some.inj lookup).symm
  have storage := CStorageRef.storageRef_eq_of_key
    (Gate.ClassicalMask.workspaceBit list index).toCStorageRef (refs index).toCStorageRef same
  exact write_eq_of_storage _ _ storage

end ExistingBits

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable
