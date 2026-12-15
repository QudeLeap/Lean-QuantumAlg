/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.Outcome.Leaves
public import QuantumAlg.Components.Gates.ClassicalMask.Partition.Frame
import all QuantumAlg.Components.Gates.ClassicalMask.Outcome.Leaves
import all QuantumAlg.Components.Gates.ClassicalMask.Partition
import all QuantumAlg.Components.Gates.ClassicalMask.Partition.Frame
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Basic

/-!
# Complete mask partition derived from actual binary outcome destinations

The caller supplies the existing owned bank and the actual measurement cells.
The complete leaf/frame permutation is proved here. It is not a premise of
the resulting correction circuit. Target width may be zero; the original bank
may contain any number of unselected spectators, at arbitrary positions.
-/

namespace QuantumAlg.Gate.ClassicalMask

/-- The selected complete entries have unique keys, by output and target injectivity. -/
public lemma outcomeLeaves_entries_keys_nodup {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (output : Fin width → CWriteRef ctx (.finite 2))
    (distinct : Function.Injective (fun index => (output index).key)) :
    (((outcomeLeaves target output).flatMap Leaf.entries).map RuntimeEntry.key).Nodup := by
  have inputNodup : ((outcomeLeaves target output).map Leaf.inputKey).Nodup := by
    simpa only [outcomeLeaves, List.map_ofFn, Function.comp_def, outcomeLeaf] using
      (List.nodup_ofFn.mpr (distinct))
  have wireNodup : ((outcomeLeaves target output).map Leaf.wireKey).Nodup := by
    simpa only [outcomeLeaves, List.map_ofFn, Function.comp_def] using
      (List.nodup_ofFn.mpr (outcomeLeaves_wire_key_injective target output))
  have separate : List.Disjoint ((outcomeLeaves target output).map Leaf.inputKey)
      ((outcomeLeaves target output).map Leaf.wireKey) := by
    apply List.disjoint_left.mpr
    intro key inInput inWire
    simp only [outcomeLeaves, List.map_ofFn, List.mem_ofFn] at inInput inWire
    obtain ⟨first, inputSame⟩ := inInput
    obtain ⟨second, wireSame⟩ := inWire
    exact outcomeLeaves_keys_separate target output first second (inputSame.trans wireSame.symm)
  have regrouped :
      (((outcomeLeaves target output).map Leaf.inputKey) ++
        (outcomeLeaves target output).map Leaf.wireKey).Perm
      (((outcomeLeaves target output).flatMap Leaf.entries).map RuntimeEntry.key) := by
    simpa only [List.map_flatMap, Leaf.entry_keys, List.singleton_append,
      ← List.map_eq_flatMap] using
      (List.flatMap_append_perm (outcomeLeaves target output)
        (fun leaf => [leaf.inputKey]) (fun leaf => [leaf.wireKey]))
  exact regrouped.nodup (inputNodup.append wireNodup separate)

/-- Keep every complete entry outside the actual outcome and selected-wire pairs. -/
public def outcomeFrame {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (output : Fin width → CWriteRef ctx (.finite 2)) :
    RuntimeCtx .quantum :=
  maskFrame target.slicedContext ((outcomeLeaves target output).flatMap Leaf.entries)

/-- The complete actual partition is derived, rather than assumed by the executable adapter. -/
public lemma outcomePartition_covers {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (output : Fin width → CWriteRef ctx (.finite 2))
    (distinct : Function.Injective (fun index => (output index).key)) :
    (partitionEntries (outcomeLeaves target output) (outcomeFrame target output)).Perm
      target.slicedContext.entries :=
  maskFrame_complete_entries target.slicedContext _
    (outcomeLeaves_entries_keys_nodup target output distinct)
    (outcomeLeaves_entries_present target output)

/-- One actual fixed parallel tree, built only from the actual output and placement facts. -/
public def outcomeTree {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (output : Fin width → CWriteRef ctx (.finite 2))
    (distinct : Function.Injective (fun index => (output index).key)) :=
  treeFromPartition (outcomeLeaves target output) (outcomeFrame target output)
    (outcomePartition_covers target output distinct)

/-- The genuinely parallel tree has exactly the requested number of physical target leaves. -/
public lemma outcomeTree_width {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (output : Fin width → CWriteRef ctx (.finite 2))
    (distinct : Function.Injective (fun index => (output index).key)) :
    (outcomeTree target output distinct).width = width := by
  rw [outcomeTree, maskPartition_tree_width, outcomeLeaves_length]

/-- Correct the original bank through the existing owned scope and real parallel tree.
The existing outcome cells are read directly; every original cell remains present. -/
public noncomputable def outcomeCorrection {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (output : Fin width → CWriteRef ctx (.finite 2))
    (distinct : Function.Injective (fun index => (output index).key))
    (oracles : OracleModel) (operations : ClassicalOpModel)
    (services : ClassicalOracleModel) :
    Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false :=
  partitionCode target.sliceView (outcomeLeaves target output) (outcomeFrame target output)
    (outcomePartition_covers target output distinct) oracles operations services

end QuantumAlg.Gate.ClassicalMask
