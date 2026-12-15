/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.Allocated.Leaves
public import QuantumAlg.Components.Gates.ClassicalMask.Partition.Frame
import all QuantumAlg.Components.Gates.ClassicalMask.Allocated.Leaves
import all QuantumAlg.Components.Gates.ClassicalMask.Partition
import all QuantumAlg.Components.Gates.ClassicalMask.Partition.Frame
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Basic

/-!
# Canonical complete mask partition derived from actual allocated cells

The caller supplies the existing owned bank and the allocator's actual cells.
The complete leaf/frame permutation is proved here. It is not a premise of
the resulting correction circuit. Target width may be zero; the original bank
may contain any number of unselected spectators, at arbitrary positions.
-/

namespace QuantumAlg.Gate.ClassicalMask

open Execution.ClassicalWorkspace

/-- The selected complete entries have unique keys, by allocator and target injectivity. -/
public lemma allocatedLeaves_entries_keys_nodup {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (cells : Cells ctx (copyShapes width))
    (distinct : cells.Distinct) :
    (((allocatedLeaves target cells).flatMap Leaf.entries).map RuntimeEntry.key).Nodup := by
  have inputNodup : ((allocatedLeaves target cells).map Leaf.inputKey).Nodup := by
    simpa only [allocatedLeaves, List.map_ofFn, Function.comp_def, allocatedLeaf] using
      (List.nodup_ofFn.mpr (allocatedLeaves_copied_key_injective cells distinct))
  have wireNodup : ((allocatedLeaves target cells).map Leaf.wireKey).Nodup := by
    simpa only [allocatedLeaves, List.map_ofFn, Function.comp_def] using
      (List.nodup_ofFn.mpr (allocatedLeaves_wire_key_injective target cells))
  have separate : List.Disjoint ((allocatedLeaves target cells).map Leaf.inputKey)
      ((allocatedLeaves target cells).map Leaf.wireKey) := by
    apply List.disjoint_left.mpr
    intro key inInput inWire
    simp only [allocatedLeaves, List.map_ofFn, List.mem_ofFn] at inInput inWire
    obtain ⟨first, inputSame⟩ := inInput
    obtain ⟨second, wireSame⟩ := inWire
    exact allocatedLeaves_keys_separate target cells first second (inputSame.trans wireSame.symm)
  have regrouped :
      (((allocatedLeaves target cells).map Leaf.inputKey) ++
        (allocatedLeaves target cells).map Leaf.wireKey).Perm
      (((allocatedLeaves target cells).flatMap Leaf.entries).map RuntimeEntry.key) := by
    simpa only [List.map_flatMap, Leaf.entry_keys, List.singleton_append,
      ← List.map_eq_flatMap] using
      (List.flatMap_append_perm (allocatedLeaves target cells)
        (fun leaf => [leaf.inputKey]) (fun leaf => [leaf.wireKey]))
  exact regrouped.nodup (inputNodup.append wireNodup separate)

/-- Keep every complete entry outside the actual copied-bit and selected-wire pairs. -/
public def allocatedFrame {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (cells : Cells ctx (copyShapes width)) :
    RuntimeCtx .quantum :=
  maskFrame target.slicedContext ((allocatedLeaves target cells).flatMap Leaf.entries)

/-- The complete actual partition is derived, rather than assumed by the executable adapter. -/
public lemma allocatedPartition_covers {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (cells : Cells ctx (copyShapes width))
    (distinct : cells.Distinct) :
    (partitionEntries (allocatedLeaves target cells) (allocatedFrame target cells)).Perm
      target.slicedContext.entries :=
  maskFrame_complete_entries target.slicedContext _
    (allocatedLeaves_entries_keys_nodup target cells distinct)
    (allocatedLeaves_entries_present target cells)

/-- One actual fixed parallel tree, built only from the real allocator and placement facts. -/
public def allocatedTree {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (cells : Cells ctx (copyShapes width))
    (distinct : cells.Distinct) :=
  treeFromPartition (allocatedLeaves target cells) (allocatedFrame target cells)
    (allocatedPartition_covers target cells distinct)

/-- The genuinely parallel tree has exactly the requested number of physical target leaves. -/
public lemma allocatedTree_width {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (cells : Cells ctx (copyShapes width))
    (distinct : cells.Distinct) : (allocatedTree target cells distinct).width = width := by
  rw [allocatedTree, maskPartition_tree_width, allocatedLeaves_length]

/-- Correct the original bank through the existing owned scope and real parallel tree.
This is only the allocated correction stage; its caller still pays for copy and release. -/
public noncomputable def allocatedCorrection {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (cells : Cells ctx (copyShapes width))
    (distinct : cells.Distinct) (oracles : OracleModel) (operations : ClassicalOpModel)
    (services : ClassicalOracleModel) :
    Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false :=
  partitionCode target.sliceView (allocatedLeaves target cells) (allocatedFrame target cells)
    (allocatedPartition_covers target cells distinct) oracles operations services

end QuantumAlg.Gate.ClassicalMask
