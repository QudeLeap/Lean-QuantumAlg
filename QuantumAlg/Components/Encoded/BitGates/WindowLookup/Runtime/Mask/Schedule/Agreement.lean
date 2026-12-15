/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.StoredFlags
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Pass.Word
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Propagation.Edge.Schedule
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Phase
import Lean.Elab.Tactic.Omega

/-! # Connect the original stored flags and physical wire pairs to the selected mask forest -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel

open Execution Execution.ClassicalWorkspace Gate.ClassicalMask

noncomputable section

universe u v

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}

private abbrev Operand (encoding : BinaryLabelEncoding Data) := Leaf × EncodedBit encoding

private def marked (flags : StorageKey → Bool) (interval : List (Operand encoding)) :
    List (Option (EncodedBit encoding)) :=
  interval.map fun pair => if flags pair.1.inputKey then some pair.2 else none

private def operandSplit {A : Type} (width : Nat) (intervals : List (List A)) :
    List (List A) :=
  intervals.flatMap fun interval => [interval.take width, interval.drop width]

private lemma split_project {A B : Type} (width : Nat) (project : A → B)
    (intervals : List (List A)) :
    operandSplit width (intervals.map (List.map project)) =
      (operandSplit width intervals).map (List.map project) := by
  induction intervals with
  | nil => rfl
  | cons first rest ih =>
      simp only [operandSplit, List.map_cons, List.flatMap_cons, List.cons_append,
        List.nil_append, List.map_take, List.map_drop] at ih ⊢
      exact congrArg₂ List.cons rfl (congrArg₂ List.cons rfl ih)

private def leafPair (flags : StorageKey → Bool) (width : Nat) (interval : List Leaf) :
    List (Nat × Nat) :=
  let active := fun leaf : Leaf => flags leaf.inputKey
  (pairOptions (fun a b => (a.wire.identity, b.wire.identity))
    ((interval.take width).find? active) ((interval.drop width).find? active)).toList

private lemma grouped_pairs (flags : StorageKey → Bool) (width : Nat)
    (intervals : List (List Leaf)) (bits : BitLeaves intervals)
    (keys : ((orderedEntries intervals).map RuntimeEntry.key).Nodup)
    (ids : (Identities (orderedEntries intervals)).Nodup) :
    (grouped width intervals bits keys ids).flatMap (fun group =>
      (group.selectedPair flags).toList) =
      intervals.flatMap (leafPair flags width) := by
  induction intervals with
  | nil => rfl
  | cons first rest ih =>
      unfold grouped
      simp only [List.flatMap_cons]
      exact congrArg₂ List.append rfl (ih _ _ _)

private lemma pair_toList_transpose (group : IntervalGroup) (flags : StorageKey → Bool) :
    (group.transpose.selectedPair flags).toList =
      ((group.selectedPair flags).toList.map Prod.swap) := by
  let active := fun leaf : Leaf => flags leaf.inputKey
  unfold IntervalGroup.selectedPair IntervalGroup.transpose
  dsimp only
  cases group.left.find? active <;> cases group.right.find? active <;> rfl

private lemma Layout.recordLayer_pairs (layout : Layout ctx) (width : Nat)
    (transpose : Bool) (store : Store ctx) (flags : StorageKey → Bool)
    (read : KeyedFlags store flags) :
    (((layout.recordLayer (oracles := oracles) (services := services) width transpose).selected
      store).map AddressedCnot.wirePair) =
      if transpose then (layout.intervals.flatMap (leafPair flags width)).map Prod.swap
      else layout.intervals.flatMap (leafPair flags width) := by
  let groups := grouped width layout.intervals layout.bits layout.keys layout.identities
  have keys : ((selectedEntries groups).map RuntimeEntry.key).Nodup := by
    rw [grouped_entries]
    exact layout.keys
  have present : selectedEntries groups ⊆ ctx.entries := by
    rw [grouped_entries]
    exact layout.present
  have order := grouped_pairs flags width layout.intervals layout.bits layout.keys layout.identities
  cases transpose
  · exact (layerSelectedWord_ids groups keys present store flags read).trans order
  · have transposed := layerSelectedWord_ids (groups.map IntervalGroup.transpose)
      (((groups_transpose_entries groups).map RuntimeEntry.key).nodup_iff.mpr keys)
      (fun _ retained => present ((groups_transpose_entries groups).mem_iff.mp retained))
      store flags read
    refine transposed.trans ?_
    rw [← order, List.flatMap_map, List.map_flatMap]
    exact congrArg (fun f => groups.flatMap f) (funext fun group =>
      pair_toList_transpose group flags)

private lemma find_marked_id (flags : StorageKey → Bool)
    (identity : EncodedBit encoding → Nat) (interval : List (Operand encoding))
    (coordinates : ∀ entry ∈ interval, entry.1.wire.identity = identity entry.2) :
    (((interval.map Prod.fst).find? (fun leaf => flags leaf.inputKey)).map
      (fun leaf => leaf.wire.identity)) =
    ((((marked flags interval).filterMap id).head?).map identity) := by
  induction interval with
  | nil => rfl
  | cons first rest ih =>
      have tail := ih (fun candidate member => coordinates candidate
        (List.mem_cons_of_mem _ member))
      have head := coordinates first List.mem_cons_self
      by_cases selected : flags first.1.inputKey
      · simp [marked, selected, head]
      · simpa [marked, selected] using tail

private lemma ids_pair (identity : EncodedBit encoding → Nat)
    (leftLeaf rightLeaf : Option Leaf) (leftBit rightBit : Option (EncodedBit encoding))
    (left : leftLeaf.map (fun leaf => leaf.wire.identity) = leftBit.map identity)
    (right : rightLeaf.map (fun leaf => leaf.wire.identity) = rightBit.map identity) :
    (pairOptions (fun a b => (a.wire.identity, b.wire.identity)) leftLeaf rightLeaf).toList =
      MaskTree.intervalPair identity leftBit rightBit := by
  have first :
      (pairOptions (fun a b => (a.wire.identity, b.wire.identity)) leftLeaf rightLeaf).toList =
      (pairOptions Prod.mk (leftLeaf.map fun leaf => leaf.wire.identity)
        (rightLeaf.map fun leaf => leaf.wire.identity)).toList := by
    cases leftLeaf <;> cases rightLeaf <;> rfl
  refine first.trans ?_
  rw [left, right]
  cases leftBit <;> cases rightBit <;> rfl

private lemma leafPair_marked (flags : StorageKey → Bool)
    (identity : EncodedBit encoding → Nat) (height : Nat) (interval : List (Operand encoding))
    (fits : interval.length ≤ 2 ^ (height + 1))
    (coordinates : ∀ entry ∈ interval, entry.1.wire.identity = identity entry.2) :
    leafPair flags (2 ^ height) (interval.map Prod.fst) =
      MaskTree.splitPair identity height (marked flags interval) := by
  have leftFits : (marked flags (interval.take (2 ^ height))).length ≤ 2 ^ height := by
    rw [marked, List.length_map, List.length_take]
    exact Nat.min_le_left _ _
  have rightFits : (marked flags (interval.drop (2 ^ height))).length ≤ 2 ^ height := by
    rw [marked, List.length_map, List.length_drop]
    rw [pow_succ] at fits
    omega
  unfold leafPair MaskTree.splitPair
  rw [← List.map_take, ← List.map_drop]
  have takeMark : (marked flags interval).take (2 ^ height) =
      marked flags (interval.take (2 ^ height)) := by simp only [marked, List.map_take]
  have dropMark : (marked flags interval).drop (2 ^ height) =
      marked flags (interval.drop (2 ^ height)) := by simp only [marked, List.map_drop]
  rw [takeMark, dropMark, MaskTree.ofPositions_representative _ _ leftFits,
    MaskTree.ofPositions_representative _ _ rightFits]
  exact ids_pair identity _ _ _ _
    (find_marked_id flags identity _ (fun entry member => coordinates entry
      ((List.take_sublist _ _).subset member)))
    (find_marked_id flags identity _ (fun entry member => coordinates entry
      ((List.drop_sublist _ _).subset member)))

private structure ScheduleView {height : Nat} (layout : Layout ctx)
    (forest : MaskTree.Forest encoding height) (flags : StorageKey → Bool)
    (identity : EncodedBit encoding → Nat) where
  intervals : List (List (Operand encoding))
  actualIntervals : layout.intervals = intervals.map (List.map Prod.fst)
  markedIntervals : forest.intervals =
    (intervals.map (marked flags)).map (MaskTree.ofPositions height)
  fits : ∀ interval ∈ intervals, interval.length ≤ 2 ^ height
  coordinates : ∀ interval ∈ intervals, ∀ entry ∈ interval, entry.1.wire.identity = identity entry.2

private def ScheduleView.descend {height : Nat} {layout : Layout ctx}
    {forest : MaskTree.Forest encoding (height + 1)}
    {flags : StorageKey → Bool} {identity : EncodedBit encoding → Nat}
    (view : ScheduleView layout forest flags identity) :
    ScheduleView (layout.descend (2 ^ height)) forest.descend flags identity where
  intervals := operandSplit (2 ^ height) view.intervals
  actualIntervals := by
    change operandSplit _ layout.intervals = _
    rw [view.actualIntervals, split_project]
  markedIntervals := by
    rw [MaskTree.Forest.descend_intervals forest _ view.markedIntervals]
    apply congrArg (List.map (MaskTree.ofPositions height))
    exact split_project (2 ^ height)
      (fun entry : Operand encoding => if flags entry.1.inputKey then some entry.2 else none)
      view.intervals
  fits := by
    intro interval included
    obtain ⟨parent, present, selected⟩ := List.mem_flatMap.mp included
    simp only [List.mem_cons, List.not_mem_nil, or_false] at selected
    rcases selected with rfl | rfl
    · rw [List.length_take]
      exact Nat.min_le_left _ _
    · have full := view.fits parent present
      rw [pow_succ] at full
      rw [List.length_drop]
      omega
  coordinates := by
    intro interval retained entry selected
    obtain ⟨parent, present, child⟩ := List.mem_flatMap.mp retained
    simp only [List.mem_cons, List.not_mem_nil, or_false] at child
    apply view.coordinates parent present entry
    rcases child with rfl | rfl
    · exact (List.take_sublist _ _).subset selected
    · exact (List.drop_sublist _ _).subset selected

private lemma ScheduleView.firstPairs {height : Nat} {layout : Layout ctx}
    {forest : MaskTree.Forest encoding (height + 1)}
    {flags : StorageKey → Bool} {identity : EncodedBit encoding → Nat}
    (view : ScheduleView layout forest flags identity) :
    layout.intervals.flatMap (leafPair flags (2 ^ height)) =
      forest.layer.edges.map (MaskTree.edgePair identity) := by
  rw [view.actualIntervals, forest.layer_pairs identity _ view.markedIntervals,
    List.flatMap_map, List.flatMap_map]
  apply List.flatMap_congr
  intro interval included
  exact leafPair_marked flags identity height interval (view.fits interval included)
    (view.coordinates interval included)

/-- The native code retains the exact independently reconstructed pair at each layer. -/
private lemma recordLayers_pairs {height : Nat} (layout : Layout ctx)
    (forest : MaskTree.Forest encoding height) (store : Store ctx) (flags : StorageKey → Bool)
    (identity : EncodedBit encoding → Nat) (read : KeyedFlags store flags)
    (view : ScheduleView layout forest flags identity) (transpose : Bool) :
    ((layout.recordLayers (oracles := oracles) (services := services) transpose height).map
      (fun layer => (layer.selected store).map AddressedCnot.wirePair)) =
      forest.layers.map (fun layer =>
        let pairs := layer.edges.map (MaskTree.edgePair identity)
        if transpose then pairs.map Prod.swap else pairs) := by
  induction height generalizing layout with
  | zero => rfl
  | succ height ih =>
      simp only [Layout.recordLayers, MaskTree.Forest.layers, List.map_cons]
      have first := layout.recordLayer_pairs (oracles := oracles) (services := services)
        (2 ^ height) transpose store flags read
      rw [view.firstPairs] at first
      exact congrArg₂ List.cons first
        (ih (layout.descend (2 ^ height)) forest.descend view.descend)

private def positionPairs {width : Nat} (placement : OwnedTarget ctx width)
    (cells : Cells ctx (copyShapes width)) (word : EncodedBit.Word encoding width) :
    List (Operand encoding) :=
  List.ofFn (fun index => (allocatedLeaf placement cells index, word.bit index))

private def allocatedView_matches {width : Nat} (placement : OwnedTarget ctx width)
    (cells : Cells ctx (copyShapes width)) (distinct : cells.Distinct)
    (word : EncodedBit.Word encoding width)
    (identity : EncodedBit encoding → Nat)
    (matching : ∀ index, (placement.layout.wire (placement.position index)).identity =
      identity (word.bit index))
    (unique : Function.Injective (fun index => (word.bit index).wire))
    (height : Nat) (covered : width ≤ 2 ^ height) (store : Store ctx) :
    ScheduleView (Layout.fromAllocated placement cells distinct)
      (MaskTree.wordForest word (savedWord cells store) unique height covered)
      (storeFlags (placement.sliceView.store store)) identity where
  intervals := [positionPairs placement cells word]
  actualIntervals := by
    simp only [Layout.fromAllocated, positionPairs, List.map_cons, List.map_nil, List.map_ofFn,
      Function.comp_def, allocatedLeaves]
  markedIntervals := by
    unfold MaskTree.wordForest MaskTree.selectedForest
    simp only [List.map_cons, List.map_nil]
    apply congrArg (fun positions => [MaskTree.ofPositions height positions])
    simp only [MaskTree.markWord, marked, positionPairs, List.map_ofFn, Function.comp_def]
    apply congrArg List.ofFn
    funext index
    rw [allocatedFlag_reads, savedWord_testBit]
  fits := by
    intro interval included
    obtain rfl := List.mem_singleton.mp included
    simpa only [positionPairs, List.length_ofFn] using covered
  coordinates := by
    intro interval included entry retained
    obtain rfl := List.mem_singleton.mp included
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp retained
    exact matching index

private def orderedForestLayers {height : Nat} (forest : MaskTree.Forest encoding height)
    (backward transpose : Bool) : List (CnotLayer encoding) :=
  let layers := if transpose then forest.layers.map CnotLayer.transpose else forest.layers
  if backward then layers.reverse else layers

private lemma transposedPairs (identity : EncodedBit encoding → Nat) (layer : CnotLayer encoding) :
    layer.transpose.edges.map (MaskTree.edgePair identity) =
      (layer.edges.map (MaskTree.edgePair identity)).map Prod.swap := by
  simp only [CnotLayer.transpose, List.map_map]
  rfl

private lemma ordered_recordPairs {height : Nat} (layout : Layout ctx)
    (forest : MaskTree.Forest encoding height) (store : Store ctx) (flags : StorageKey → Bool)
    (identity : EncodedBit encoding → Nat) (read : KeyedFlags store flags)
    (view : ScheduleView layout forest flags identity) (backward transpose : Bool) :
    ((layout.orderedRecordedLayers (oracles := oracles) (services := services)
      height backward transpose).map (fun layer => (layer.selected store).map
        AddressedCnot.wirePair)) =
        (orderedForestLayers forest backward transpose).map
          (fun layer => layer.edges.map (MaskTree.edgePair identity)) := by
  have forward := recordLayers_pairs (oracles := oracles) (services := services)
    layout forest store flags identity read view transpose
  unfold Layout.orderedRecordedLayers orderedForestLayers
  cases backward
  · cases transpose <;>
      simpa only [Bool.false_eq_true, ite_false, ite_true, List.map_map,
        Function.comp_def, transposedPairs] using forward
  · cases transpose <;>
      simpa only [Bool.false_eq_true, ite_false, ite_true, List.map_reverse, List.map_map,
        Function.comp_def, transposedPairs] using congrArg List.reverse forward

private lemma flatten_word {A : Type u} {B : Type v} (items : List A) (expand : A → List B) :
    items.flatMap expand = (items.map expand).flatten := by
  induction items with
  | nil => rfl
  | cons first rest ih =>
      rw [List.flatMap_cons, List.map_cons, List.flatten_cons, ih]

/-- The exact selected program uses the ordered native wire word of the source mask forest. -/
lemma allocatedSelectedWord_pairs {width : Nat} (placement : OwnedTarget ctx width)
    (cells : Cells ctx (copyShapes width)) (distinct : cells.Distinct)
    (word : EncodedBit.Word encoding width) (identity : EncodedBit encoding → Nat)
    (matching : ∀ index, (placement.layout.wire (placement.position index)).identity =
      identity (word.bit index))
    (unique : Function.Injective (fun index => (word.bit index).wire))
    (height : Nat) (covered : width ≤ 2 ^ height) (store : Store ctx)
    (backward transpose : Bool) :
    (allocatedSelectedWord (oracles := oracles) (services := services) placement cells distinct
      height backward transpose store).map AddressedCnot.wirePair =
        (orderedForestLayers (MaskTree.wordForest word (savedWord cells store)
          unique height covered)
          backward transpose).flatMap fun layer => layer.edges.map (MaskTree.edgePair identity) :=
            by
  let layout := Layout.fromAllocated placement cells distinct
  let localStore := placement.sliceView.store store
  have view := allocatedView_matches placement cells distinct word identity matching unique
    height covered store
  have same := ordered_recordPairs (oracles := oracles) (services := services)
    layout _ localStore _ identity (storeFlags_reads localStore) view backward transpose
  unfold allocatedSelectedWord passSelectedWord
  rw [List.map_flatMap]
  refine (flatten_word _ _).trans ?_
  exact (congrArg List.flatten same).trans (flatten_word _ _).symm

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel
