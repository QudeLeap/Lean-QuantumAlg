/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Positions
import all QuantumAlg.Components.Gates.ClassicalMask.Leaf
import all QuantumAlg.Core.Execution.Context.Permutation.References
import Lean.Elab.Tactic.Omega

/-! # Keep the actual bit and physical wire entries of each interval together -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel

open Execution

noncomputable section

/-- The two consecutive scopes of a fixed split contain distinct original entries. -/
structure IntervalGroup where
  left : List Gate.ClassicalMask.Leaf
  right : List Gate.ClassicalMask.Leaf
  bitShape : ∀ leaf ∈ left ++ right, leaf.form = .bit
  keys : (((left ++ right).flatMap Gate.ClassicalMask.Leaf.entries).map RuntimeEntry.key).Nodup
  identities : ((((left ++ right).flatMap Gate.ClassicalMask.Leaf.entries).flatMap
    RuntimeEntry.quantumWires).map
    QuantumWire.identity).Nodup

/-- The original physical and classical entries are neither reranked nor copied here. -/
def IntervalGroup.context (group : IntervalGroup) : RuntimeCtx .quantum :=
  RuntimeCtx.ofEntries ((group.left ++ group.right).flatMap Gate.ClassicalMask.Leaf.entries)
    group.keys group.identities

private lemma grouped_wires (leaves : List Gate.ClassicalMask.Leaf) :
    (leaves.flatMap Gate.ClassicalMask.Leaf.entries).flatMap RuntimeEntry.quantumWires =
      leaves.map Gate.ClassicalMask.Leaf.wire := by
  induction leaves with
  | nil => rfl
  | cons leaf rest ih =>
      simp only [List.flatMap_cons, List.flatMap_append, List.map_cons,
        Gate.ClassicalMask.Leaf.entry_wires, ih,
        List.singleton_append]

private lemma IntervalGroup.context_wires (group : IntervalGroup) :
    group.context.quantumWires = (group.left ++ group.right).map Gate.ClassicalMask.Leaf.wire :=
  grouped_wires (group.left ++ group.right)

private lemma IntervalGroup.count (group : IntervalGroup) :
    group.context.systemCount = group.left.length + group.right.length := by
  change group.context.quantumWires.length = _
  rw [group.context_wires, List.length_map, List.length_append]

private def IntervalGroup.leftPosition (group : IntervalGroup) (index : Fin group.left.length) :
    Fin group.context.systemCount :=
  ⟨index.val, by rw [group.count]; omega⟩

private def IntervalGroup.rightPosition (group : IntervalGroup) (index : Fin group.right.length) :
    Fin group.context.systemCount :=
  ⟨group.left.length + index.val, by rw [group.count]; omega⟩

private lemma IntervalGroup.apart (group : IntervalGroup)
    (left : Fin group.left.length) (right : Fin group.right.length) :
    group.leftPosition left ≠ group.rightPosition right := by
  intro same
  have positions := congrArg Fin.val same
  change left.val = group.left.length + right.val at positions
  omega

private lemma IntervalGroup.qubits (group : IntervalGroup) (index : Fin group.context.systemCount) :
    (group.context.quantumLayout.wire index).dimension = 2 := by
  have member : group.context.quantumLayout.wire index ∈ group.context.quantumWires := by
    rw [← RuntimeCtx.quantumLayout_wires]
    exact List.mem_ofFn.mpr ⟨index, rfl⟩
  rw [group.context_wires] at member
  obtain ⟨leaf, _, same⟩ := List.mem_map.mp member
  exact (congrArg QuantumWire.dimension same).symm.trans leaf.qubit

private def IntervalGroup.flag (group : IntervalGroup) (leaf : Gate.ClassicalMask.Leaf)
    (present : leaf ∈ group.left ++ group.right) :
    CInputRef group.context .bit :=
  .storage ⟨leaf.inputKey, leaf.inputRole, ContextPermutation.slotOfMem (by
    have entry : RuntimeEntry.storage leaf.inputKey leaf.inputRole leaf.form.shape ∈ leaf.entries :=
      List.mem_cons_self
    rw [group.bitShape leaf present] at entry
    exact List.mem_flatMap.mpr ⟨leaf, present, entry⟩)⟩

/-- Each static local selector reads exactly the saved bit adjacent to its original wire. -/
def IntervalGroup.interval (group : IntervalGroup) : Interval group.context :=
  Interval.ofPositions group.qubits group.leftPosition group.rightPosition group.apart
    (fun index => group.flag (group.left.get index) (List.mem_append_left _ (List.get_mem _ _)))
    (fun index => group.flag (group.right.get index) (List.mem_append_right _ (List.get_mem _ _)))

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel
