/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.Input
public import QuantumAlg.Components.Gates.ClassicalMask.Leaf
public import QuantumAlg.Components.Gates.ClassicalMask.OwnedTarget.Slices
import all QuantumAlg.Components.Gates.ClassicalMask.Input
import all QuantumAlg.Components.Gates.ClassicalMask.Leaf
import all QuantumAlg.Components.Gates.ClassicalMask.OwnedTarget.Slices
import all QuantumAlg.Core.Execution.Classical.Workspace.Cells.Index.Keys
import all QuantumAlg.Core.Algorithm.ClassicalOp

/-!
# Fixed leaves from real allocated bit cells and original target positions

The existing allocator supplies the typed cells and their distinctness. Each
fixed leaf pairs one of those cells with one injectively selected original
physical wire. No operand value is inspected while constructing the leaves.
-/

namespace QuantumAlg.Gate.ClassicalMask

open Execution.ClassicalWorkspace

/-- The actual copied keys are injective, using precisely the allocator's distinctness fact. -/
public lemma allocatedLeaves_copied_key_injective {ctx : RuntimeCtx .quantum} {width : Nat}
    (cells : Cells ctx (copyShapes width)) (distinct : cells.Distinct) :
    Function.Injective (fun index => (workspaceBit cells index).key) :=
  workspaceCells_refAt_key_injective (fun _ : Fin width => CShape.bit) cells distinct

private lemma copied_key_present {ctx : RuntimeCtx .quantum} {width : Nat}
    (cells : Cells ctx (copyShapes width)) (index : Fin width) :
    (workspaceBit cells index).key ∈ ctx.keys :=
  List.mem_map_of_mem (workspaceBit cells index).toCStorageRef.present

/-- One fixed leaf pairs its actual Boolean workspace with the specified original wire. -/
public def allocatedLeaf {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (cells : Cells ctx (copyShapes width))
    (index : Fin width) : Leaf where
  inputKey := (workspaceBit cells index).key
  wireKey := OwnedTarget.sliceKey ctx (target.layout.wire (target.position index))
  wire := target.layout.wire (target.position index)
  qubit := target.qubit index
  separate := fun same =>
    OwnedTarget.ownedTarget_sliceKey_ne_old ctx _ _ (copied_key_present cells index) same.symm

/-- One fixed leaf per logical target position, including the empty family. -/
public def allocatedLeaves {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (cells : Cells ctx (copyShapes width)) : List Leaf :=
  List.ofFn (allocatedLeaf target cells)

/-- No additional leaf appears for the retained spectator bank. -/
public lemma allocatedLeaves_length {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (cells : Cells ctx (copyShapes width)) :
    (allocatedLeaves target cells).length = width := by
  simp only [allocatedLeaves, List.length_ofFn]

/-- Distinct logical positions retain distinct actual singleton grouping keys. -/
public lemma allocatedLeaves_wire_key_injective {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (cells : Cells ctx (copyShapes width)) :
    Function.Injective (fun index => (allocatedLeaf target cells index).wireKey) := by
  intro first second same
  apply target.position.injective
  apply target.layout.identityInjective
  have numeric := congrArg StorageKey.id same
  exact Nat.add_left_cancel numeric

/-- No copied classical key aliases any singleton quantum grouping key. -/
public lemma allocatedLeaves_keys_separate {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (cells : Cells ctx (copyShapes width))
    (first second : Fin width) :
    (allocatedLeaf target cells first).inputKey ≠
      (allocatedLeaf target cells second).wireKey := by
  intro same
  exact OwnedTarget.ownedTarget_sliceKey_ne_old ctx _ _
    (copied_key_present cells first) same.symm

/-- Each whole selected entry really occurs inside the existing strict bank view. -/
public lemma allocatedLeaf_entries_present {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (cells : Cells ctx (copyShapes width)) (index : Fin width) :
    (allocatedLeaf target cells index).entries ⊆ target.slicedContext.entries := by
  intro entry present
  change entry ∈ [.storage (workspaceBit cells index).key .workspace .bit,
    (OwnedTarget.wireSlice ctx (target.layout.wire (target.position index))).entry] at present
  rcases List.mem_cons.mp present with rfl | rest
  · apply (target.sliceView.storage_mem_iff _ .workspace .bit).mp
    have actual := (workspaceBit cells index).toCStorageRef.present
    have role := workspaceCells_refAt_role (fun _ : Fin width => CShape.bit) cells index
    simpa only [workspaceBit, role] using actual
  · have same := List.mem_singleton.mp rest
    subst entry
    have wirePresent : target.layout.wire (target.position index) ∈ target.layout.wires :=
      List.mem_ofFn.mpr ⟨target.position index, rfl⟩
    have slicePresent :
        OwnedTarget.wireSlice ctx (target.layout.wire (target.position index)) ∈
          target.slices := List.mem_map_of_mem wirePresent
    change _ ∈ target.before ++ target.slices.map OwnedLayoutSlice.entry ++ target.after
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem slicePresent))

/-- The leaf family contains only complete actual entries of the strict viewed context. -/
public lemma allocatedLeaves_entries_present {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (cells : Cells ctx (copyShapes width)) :
    (allocatedLeaves target cells).flatMap Leaf.entries ⊆ target.slicedContext.entries := by
  intro entry present
  obtain ⟨leaf, inLeaves, inLeaf⟩ := List.mem_flatMap.mp present
  obtain ⟨index, same⟩ := List.mem_ofFn.mp inLeaves
  subst leaf
  exact allocatedLeaf_entries_present target cells index inLeaf

end QuantumAlg.Gate.ClassicalMask
