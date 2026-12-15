/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Placement

/-! # Reverse the CNOT direction while keeping first-active selection on each side -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel

noncomputable section

private lemma transposeLeaves (group : IntervalGroup) :
    (group.right ++ group.left).Perm (group.left ++ group.right) :=
  List.perm_append_comm

private lemma transposeEntries (group : IntervalGroup) :
    ((group.right ++ group.left).flatMap Gate.ClassicalMask.Leaf.entries).Perm
      ((group.left ++ group.right).flatMap Gate.ClassicalMask.Leaf.entries) :=
  (transposeLeaves group).flatMap_right Gate.ClassicalMask.Leaf.entries

/-- Transposing the edges adds no runtime work and uses the original two scopes. -/
def IntervalGroup.transpose (group : IntervalGroup) : IntervalGroup where
  left := group.right
  right := group.left
  bitShape := fun leaf present => group.bitShape leaf ((transposeLeaves group).mem_iff.mp present)
  keys := ((transposeEntries group).map RuntimeEntry.key).nodup_iff.mpr group.keys
  identities :=
    (((transposeEntries group).flatMap_right RuntimeEntry.quantumWires).map
      QuantumWire.identity).nodup_iff.mpr group.identities

private lemma groups_transpose_entries (groups : List IntervalGroup) :
    (selectedEntries (groups.map IntervalGroup.transpose)).Perm (selectedEntries groups) := by
  induction groups with
  | nil => exact .nil
  | cons group rest ih =>
      change (((group.right ++ group.left).flatMap Gate.ClassicalMask.Leaf.entries) ++
        selectedEntries (rest.map IntervalGroup.transpose)).Perm
          (((group.left ++ group.right).flatMap Gate.ClassicalMask.Leaf.entries) ++
            selectedEntries rest)
      exact (transposeEntries group).append ih

variable {caller : RuntimeCtx .quantum} (groups : List IntervalGroup)
  (unique : ((selectedEntries groups).map RuntimeEntry.key).Nodup)
  (present : selectedEntries groups ⊆ caller.entries)
  {oracles : OracleModel} {services : ClassicalOracleModel}

/-- The fixed transposed layer reads the same entries and has the same one-step ceiling. -/
def transposeCode :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) caller caller false :=
  layerCode (groups.map IntervalGroup.transpose)
    (((groups_transpose_entries groups).map RuntimeEntry.key).nodup_iff.mpr unique)
    (fun _ retained => present ((groups_transpose_entries groups).mem_iff.mp retained))

/-- The transposed fixed layer also uses the actual parallel time bound. -/
lemma transposeCode_quantumTime
    (path : (transposeCode (oracles := oracles) (services := services)
      groups unique present).Path) :
    (transposeCode groups unique present).quantumTime path ≤ 1 :=
  layerCode_quantumTime (groups.map IntervalGroup.transpose) _ _ path

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel
