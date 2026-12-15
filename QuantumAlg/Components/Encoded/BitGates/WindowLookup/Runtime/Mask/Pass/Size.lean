/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Local.Size
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Allocated
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import Lean.Elab.Tactic.Omega

/-! # Size of the stored propagation syntax from the original interval lengths -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel

open Execution Execution.ClassicalWorkspace Gate.ClassicalMask

noncomputable section

variable {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}

private def groupSize (left right : Nat) : Nat := 3 + left * (3 + right * 4)

private lemma placedTree_storedSize (groups : List IntervalGroup) (frame : RuntimeCtx .quantum)
    (keys : ((entries groups frame).map RuntimeEntry.key).Nodup)
    (identities : (Identities (entries groups frame)).Nodup) :
    (placedTree groups frame keys identities).storedSize =
      2 + (groups.map (fun group => groupSize group.left.length group.right.length)).sum := by
  induction groups with
  | nil => rfl
  | cons first rest ih =>
      unfold placedTree
      simp only [Tree.storedSize, List.map_cons, List.sum_cons]
      erw [ih]
      change 1 + (2 + first.left.length * (3 + first.right.length * 4)) +
         (2 + _) = 2 + (groupSize first.left.length first.right.length + _)
      unfold groupSize
      omega

private lemma placedLayer_size (groups : List IntervalGroup)
    (keys : ((selectedEntries groups).map RuntimeEntry.key).Nodup)
    (present : selectedEntries groups ⊆ ctx.entries) :
    (placedLayer (oracles := oracles) (services := services) groups keys present).code.size =
      3 + (groups.map (fun group => groupSize group.left.length group.right.length)).sum := by
  change 1 + ((groupedTree groups keys present).code (oracles := oracles) services).size = _
  rw [Tree.code_size]
  unfold groupedTree
  rw [placedTree_storedSize]
  omega

private def intervalSize (limit count : Nat) (transpose : Bool) : Nat :=
  let left := min limit count
  let right := count - limit
  if transpose then groupSize right left else groupSize left right

private lemma grouped_sizes (width : Nat) (intervals : List (List Leaf))
    (bits : BitLeaves intervals) (keys : ((orderedEntries intervals).map RuntimeEntry.key).Nodup)
    (ids : (Identities (orderedEntries intervals)).Nodup) (transpose : Bool) :
    ((grouped width intervals bits keys ids).map (fun group =>
      if transpose then groupSize group.right.length group.left.length
      else groupSize group.left.length group.right.length)) =
      intervals.map (fun interval => intervalSize width interval.length transpose) := by
  induction intervals with
  | nil => rfl
  | cons first rest ih =>
      unfold grouped
      simp only [List.map_cons]
      refine congrArg₂ List.cons ?_ (ih _ _ _)
      simp only [intervalSize, mkGroup, List.length_take, List.length_drop]

private def layerSize (width : Nat) (counts : List Nat) (transpose : Bool) : Nat :=
  3 + (counts.map (fun count => intervalSize width count transpose)).sum

private lemma Layout.layer_size (layout : Layout ctx) (width : Nat) (transpose : Bool) :
    (layout.layer (oracles := oracles) (services := services) width transpose).code.size =
      layerSize width (layout.intervals.map List.length) transpose := by
  let groups := grouped width layout.intervals layout.bits layout.keys layout.identities
  have keys : ((selectedEntries groups).map RuntimeEntry.key).Nodup := by
    rw [grouped_entries]
    exact layout.keys
  have present : selectedEntries groups ⊆ ctx.entries := by
    rw [grouped_entries]
    exact layout.present
  cases transpose
  · have size := placedLayer_size (oracles := oracles) (services := services) groups keys present
    have list := grouped_sizes width layout.intervals layout.bits layout.keys layout.identities
      false
    exact size.trans (congrArg (fun lengths : List Nat => 3 + lengths.sum)
      (by simpa only [Bool.false_eq_true, ite_false, List.map_map,
        Function.comp_def, groups] using list))
  · have size := placedLayer_size (oracles := oracles) (services := services)
      (groups.map IntervalGroup.transpose)
      (((groups_transpose_entries groups).map RuntimeEntry.key).nodup_iff.mpr keys)
      (fun _ retained => present ((groups_transpose_entries groups).mem_iff.mp retained))
    have list := grouped_sizes width layout.intervals layout.bits layout.keys layout.identities true
    exact size.trans (congrArg (fun lengths : List Nat => 3 + lengths.sum)
      (by simpa only [ite_true, List.map_map, Function.comp_def,
        IntervalGroup.transpose, groups] using list))

private def splitLengths (width : Nat) (counts : List Nat) : List Nat :=
  counts.flatMap fun count => [min width count, count - width]

private lemma descend_lengths (width : Nat) (intervals : List (List Leaf)) :
    (descend width intervals).map List.length = splitLengths width (intervals.map List.length) := by
  simp only [descend, splitLengths, List.map_flatMap, List.flatMap_map, splitAt,
    List.map_cons, List.map_nil, List.length_take, List.length_drop]

private def orderedSizes (transpose : Bool) : Nat → List Nat → List Nat
  | 0, _ => []
  | height + 1, counts => layerSize (2 ^ height) counts transpose ::
      orderedSizes transpose height (splitLengths (2 ^ height) counts)

private lemma layer_sizes (layout : Layout ctx) (height : Nat) (transpose : Bool) :
    (layout.layers (oracles := oracles) (services := services) transpose height).map
      (fun layer => layer.code.size) =
      orderedSizes transpose height (layout.intervals.map List.length) := by
  induction height generalizing layout with
  | zero => rfl
  | succ height ih =>
      simp only [Layout.layers, orderedSizes, List.map_cons]
      refine congrArg₂ List.cons (layout.layer_size (2 ^ height) transpose) ?_
      exact (ih (layout.descend (2 ^ height))).trans
        (congrArg (orderedSizes transpose height) (descend_lengths (2 ^ height) layout.intervals))

private lemma sequence_size (layers : List (ParallelLayer ctx oracles services)) :
    (sequence layers).size = 2 + layers.length + (layers.map
      (fun layer => layer.code.size)).sum := by
  induction layers with
  | nil => rfl
  | cons first rest ih =>
      change 1 + first.code.size + (sequence rest).size = _
      rw [ih, List.length_cons, List.map_cons, List.sum_cons]
      omega

/-- Every compiled branch is included, and the budget depends only on word width and layer height.
-/
def allocatedStoredSize (width height : Nat) (transpose : Bool) : Nat :=
  3 + height + (orderedSizes transpose height [width]).sum

lemma allocatedPass_size {width : Nat} (placement : OwnedTarget ctx width)
    (cells : Cells ctx (copyShapes width)) (distinct : cells.Distinct)
    (height : Nat) (backward transpose : Bool) :
    (allocatedPass (oracles := oracles) (services := services) placement cells distinct
      height backward transpose).size = allocatedStoredSize width height transpose := by
  let layout := Layout.fromAllocated placement cells distinct
  have lengths : layout.intervals.map List.length = [width] := by
    simp only [layout, Layout.fromAllocated, List.map_cons, List.map_nil, allocatedLeaves_length]
  have sizes := layer_sizes (oracles := oracles) (services := services) layout height transpose
  rw [lengths] at sizes
  unfold allocatedPass pass
  rw [Circuit.circuit_ownedLayoutView_size, sequence_size]
  change 1 + (2 + (orderedLayers layout height backward transpose).length +
      ((orderedLayers layout height backward transpose).map (fun layer => layer.code.size)).sum) = _
  unfold orderedLayers allocatedStoredSize
  cases backward <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.length_reverse,
    List.map_reverse, List.sum_reverse, Layout.layers_length, sizes] <;> omega

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel
