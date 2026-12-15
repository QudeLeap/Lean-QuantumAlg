/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Controlled.Cost
import all QuantumAlg.Core.Base.Accounting.OracleWeight

/-! # An all-path gate bound for the fixed parallel propagation forest -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel

open Execution Execution.ClassicalWorkspace

noncomputable section

variable {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}

private def gateWeight (focus : AlgorithmGate.Coordinate) :
    Resource.Event (Model oracles services) → Nat
  | .gate gate => if gate = focus then 1 else 0
  | _ => 0

private abbrev gateCost (focus : AlgorithmGate.Coordinate)
    (code : Circuit (Model oracles services) ctx ctx false) (path : code.Path) : Nat :=
  ResourcePool.weightedCount (gateWeight focus) (code.resourcePool path)

private lemma gateCost_eq_count (focus : AlgorithmGate.Coordinate)
    (code : Circuit (Model oracles services) ctx ctx false) (path : code.Path) :
    gateCost focus code path =
      ResourcePool.count (model := Model oracles services) (.gate focus) (code.resourcePool path) :=
  ResourcePool.weightedCount_eq_count_of_indicator _ (.gate (model := Model oracles services) focus)
    (fun event => by cases event <;> simp [gateWeight]) (code.resourcePool path)

private lemma gateCost_seq (focus : AlgorithmGate.Coordinate)
    (first second : Circuit (Model oracles services) ctx ctx false)
    (path : (first.seq second).Path) :
    gateCost focus (first.seq second) path =
      gateCost focus first path.1 + gateCost focus second path.2 := by
  change ResourcePool.weightedCount (gateWeight focus)
    (ResourcePool.ofList (first.eventTrace path.1 ++ second.eventTrace path.2)) = _
  rw [ResourcePool.ofList_append, ResourcePool.weightedCount_add]
  rfl

private def pairCapacity (left right : Nat) : Nat :=
  if 0 < left ∧ 0 < right then 1 else 0

private lemma selection_empty {count : Nat} (focus : AlgorithmGate.Coordinate)
    (flags : Fin count → CInputRef ctx .bit)
    (children : Fin count → Circuit (Model oracles services) ctx ctx false)
    (positions : List (Fin count)) (empty : positions = []) :
    ∀ path : (MaskSelection.code flags children (MaskPair.skip (ctx := ctx)) positions).Path,
      gateCost focus (MaskSelection.code flags children MaskPair.skip positions) path ≤ 0 := by
  subst positions
  intro path
  change 0 ≤ 0
  exact Nat.le_refl _

private lemma interval_gateCost_le (node : Interval ctx) (focus : AlgorithmGate.Coordinate)
    (path : ((Tree.interval node).code (oracles := oracles) services).Path) :
    gateCost focus ((Tree.interval node).code services) path ≤
      pairCapacity node.leftWidth node.rightWidth *
        gateWeight (oracles := oracles) (services := services) focus (.gate .cnot) := by
  let code := MaskPair.code (oracles := oracles) (services := services)
    node.physical node.sameWires node.left node.right node.apart node.first node.second
  change code.Path at path
  change gateCost focus code path ≤ _
  by_cases left : 0 < node.leftWidth
  · by_cases right : 0 < node.rightWidth
    · simp only [pairCapacity, left, right, and_self, ite_true, one_mul]
      exact MaskPair.weightedCount_le node.physical node.sameWires node.left node.right
        node.apart node.first node.second (gateWeight focus) path
    · have empty : MaskPair.leftPositions node.rightWidth = [] :=
        List.length_eq_zero_iff.mp (by simp [MaskPair.leftPositions, Nat.eq_zero_of_not_pos right])
      simp only [pairCapacity, right, and_false, ite_false, zero_mul]
      unfold code MaskPair.code at path ⊢
      refine MaskSelection.weighted_le _ _ _ _ (gateWeight focus) 0 ?_ ?_ path
      · intro index
        exact selection_empty focus node.second _ _ empty
      · intro selected
        exact le_rfl
  · have empty : MaskPair.leftPositions node.leftWidth = [] :=
      List.length_eq_zero_iff.mp (by simp [MaskPair.leftPositions, Nat.eq_zero_of_not_pos left])
    rw [show pairCapacity node.leftWidth node.rightWidth = 0 by simp [pairCapacity, left],
      Nat.zero_mul]
    exact selection_empty focus node.first _ _ empty path

private def Tree.capacity : {ctx : RuntimeCtx .quantum} → Tree ctx → Nat
  | _, .empty _ => 0
  | _, .interval node => pairCapacity node.leftWidth node.rightWidth
  | _, .pair _ first second => first.capacity + second.capacity

private lemma mappedGateWeight {leftService rightService : ClassicalOracleModel}
    (route : Resource.Event (Model oracles leftService) →
      Resource.Event (Model oracles rightService))
    (focus : AlgorithmGate.Coordinate)
    (keeps : ∀ event, gateWeight focus (route event) = gateWeight focus event)
    (events : List (Resource.Event (Model oracles leftService))) :
    ((events.map route).map (gateWeight focus)).sum =
      (events.map (gateWeight focus)).sum := by
  rw [List.map_map]
  exact congrArg List.sum (congrArg (fun weight => events.map weight) (funext keeps))

private lemma Tree.gateCost_le (tree : Tree ctx) (focus : AlgorithmGate.Coordinate)
    (services : ClassicalOracleModel) (path : (tree.code (oracles := oracles) services).Path) :
    gateCost focus (tree.code services) path ≤
      tree.capacity * gateWeight (oracles := oracles) (services := services) focus (.gate .cnot) :=
  by
    induction tree generalizing services with
    | empty ctx =>
        change 0 ≤ 0 * _
        rw [Nat.zero_mul]
    | interval node => exact interval_gateCost_le node focus path
    | @pair left right separate first second firstIH secondIH =>
        let join := ClassicalOracleModel.ServiceJoin.rightEmpty services
        let leftCode := first.code (oracles := oracles) services
        let rightCode := second.code (oracles := oracles) .empty
        change leftCode.Path × rightCode.Path at path
        change ResourcePool.weightedCount (gateWeight focus) (ResourcePool.ofList
          ((leftCode.eventTrace path.1).map
            (Resource.Event.serviceQuantumLeft join AlgorithmGate.model oracles BitWord.model) ++
          (rightCode.eventTrace path.2).map
            (Resource.Event.serviceQuantumRight join AlgorithmGate.model oracles BitWord.model))) ≤
          (first.capacity + second.capacity) * _
        rw [ResourcePool.weightedCount_ofList, List.map_append, List.sum_append,
          mappedGateWeight _ _ (fun event => by cases event <;> rfl),
          mappedGateWeight _ _ (fun event => by cases event <;> rfl),
          ← ResourcePool.weightedCount_ofList, ← ResourcePool.weightedCount_ofList, Nat.add_mul]
        exact Nat.add_le_add (firstIH services path.1) (secondIH .empty path.2)

private def IntervalGroup.capacity (group : IntervalGroup) : Nat :=
  pairCapacity group.left.length group.right.length

private lemma placedTree_capacity (groups : List IntervalGroup) (frame : RuntimeCtx .quantum)
    (keys : ((entries groups frame).map RuntimeEntry.key).Nodup)
    (identities : (Identities (entries groups frame)).Nodup) :
    (placedTree groups frame keys identities).capacity =
      (groups.map IntervalGroup.capacity).sum := by
  induction groups with
  | nil => rfl
  | cons first rest ih =>
      unfold placedTree
      simp only [Tree.capacity, List.map_cons, List.sum_cons]
      erw [ih]
      rfl

private lemma placedLayer_gateCost_le (groups : List IntervalGroup)
    (unique : ((selectedEntries groups).map RuntimeEntry.key).Nodup)
    (present : selectedEntries groups ⊆ ctx.entries) (focus : AlgorithmGate.Coordinate)
    (path : (placedLayer (oracles := oracles) (services := services)
      groups unique present).code.Path) :
    gateCost focus (placedLayer groups unique present).code path ≤
      (groups.map IntervalGroup.capacity).sum *
        gateWeight (oracles := oracles) (services := services) focus (.gate .cnot) := by
  have bound := Tree.gateCost_le (groupedTree groups unique present) focus services path
  unfold groupedTree at bound
  rw [placedTree_capacity] at bound
  exact bound

private def layerCapacity (width : Nat) (intervals : List (List Gate.ClassicalMask.Leaf)) : Nat :=
  (intervals.map fun interval =>
    pairCapacity (interval.take width).length (interval.drop width).length).sum

private def intervalCapacity (intervals : List (List Gate.ClassicalMask.Leaf)) : Nat :=
  (intervals.map fun interval => interval.length - 1).sum

private lemma layerCapacity_descend (width : Nat)
    (intervals : List (List Gate.ClassicalMask.Leaf)) :
    layerCapacity width intervals + intervalCapacity (descend width intervals) =
      intervalCapacity intervals := by
  have split (interval : List Gate.ClassicalMask.Leaf) :
      pairCapacity (interval.take width).length (interval.drop width).length +
        (((interval.take width).length - 1) + ((interval.drop width).length - 1)) =
          interval.length - 1 := by
    simp only [List.length_take, List.length_drop, pairCapacity]
    split <;> omega
  induction intervals with
  | nil => rfl
  | cons first rest ih =>
      simp only [layerCapacity, intervalCapacity, descend, splitAt, List.flatMap_cons,
        List.cons_append, List.nil_append, List.map_cons, List.sum_cons] at ih ⊢
      have total := split first
      omega

private lemma grouped_capacity (width : Nat) (intervals : List (List Gate.ClassicalMask.Leaf))
    (bits : BitLeaves intervals) (keys : ((orderedEntries intervals).map RuntimeEntry.key).Nodup)
    (ids : (Identities (orderedEntries intervals)).Nodup) :
    ((grouped width intervals bits keys ids).map IntervalGroup.capacity).sum =
      layerCapacity width intervals := by
  induction intervals with
  | nil => rfl
  | cons first rest ih =>
      unfold grouped layerCapacity
      simp only [List.map_cons, List.sum_cons]
      erw [ih]
      rfl

private lemma transpose_capacity (groups : List IntervalGroup) :
    ((groups.map IntervalGroup.transpose).map IntervalGroup.capacity).sum =
      (groups.map IntervalGroup.capacity).sum := by
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro group _
  simp only [Function.comp_apply, IntervalGroup.capacity, IntervalGroup.transpose, pairCapacity,
    and_comm]

private lemma Layout.layer_gateCost_le (layout : Layout ctx) (width : Nat) (transpose : Bool)
    (focus : AlgorithmGate.Coordinate)
    (path : (layout.layer (oracles := oracles) (services := services) width transpose).code.Path) :
    gateCost focus (layout.layer width transpose).code path ≤
      layerCapacity width layout.intervals *
        gateWeight (oracles := oracles) (services := services) focus (.gate .cnot) := by
  cases transpose
  · have actual := placedLayer_gateCost_le
      (grouped width layout.intervals layout.bits layout.keys layout.identities)
      (by rw [grouped_entries]; exact layout.keys)
      (by rw [grouped_entries]; exact layout.present) focus path
    rwa [grouped_capacity] at actual
  · let groups := grouped width layout.intervals layout.bits layout.keys layout.identities
    have keys : ((selectedEntries groups).map RuntimeEntry.key).Nodup := by
      rw [grouped_entries]; exact layout.keys
    have present : selectedEntries groups ⊆ ctx.entries := by
      rw [grouped_entries]; exact layout.present
    have actual := placedLayer_gateCost_le (groups.map IntervalGroup.transpose)
      (((groups_transpose_entries groups).map RuntimeEntry.key).nodup_iff.mpr keys)
      (fun _ retained => present ((groups_transpose_entries groups).mem_iff.mp retained)) focus path
    rwa [transpose_capacity, show (groups.map IntervalGroup.capacity).sum =
      layerCapacity width layout.intervals from grouped_capacity _ _ _ _ _] at actual

private def passCapacity : Nat → Layout ctx → Nat
  | 0, _ => 0
  | height + 1, layout => layerCapacity (2 ^ height) layout.intervals +
      passCapacity height (layout.descend (2 ^ height))

private lemma passCapacity_le (height : Nat) (layout : Layout ctx) :
    passCapacity height layout ≤ intervalCapacity layout.intervals := by
  induction height generalizing layout with
  | zero => exact Nat.zero_le _
  | succ height ih =>
      exact (Nat.add_le_add_left (ih (layout.descend (2 ^ height))) _).trans_eq
        (layerCapacity_descend (2 ^ height) layout.intervals)

/-- Every branch combination in the scheduled passes fits the same interval budget. -/
private lemma sequence_pass_gateCost_le (height : Nat) (layout : Layout ctx)
    (backward transpose : Bool) (focus : AlgorithmGate.Coordinate)
    (path : (pass (oracles := oracles) (services := services)
      layout height backward transpose).Path) :
    gateCost focus (pass layout height backward transpose) path ≤
      passCapacity height layout *
        gateWeight (oracles := oracles) (services := services) focus (.gate .cnot) := by
  have split (layers tail : List (ParallelLayer ctx oracles services))
      (selected : (sequence (layers ++ tail)).Path) :
      ∃ front : (sequence layers).Path, ∃ back : (sequence tail).Path,
        gateCost focus (sequence (layers ++ tail)) selected =
          gateCost focus (sequence layers) front + gateCost focus (sequence tail) back := by
    induction layers with
    | nil => exact ⟨(), selected, (Nat.zero_add _).symm⟩
    | cons first rest ih =>
        change first.code.Path × (sequence (rest ++ tail)).Path at selected
        obtain ⟨front, back, exactCost⟩ := ih selected.2
        refine ⟨(selected.1, front), back, ?_⟩
        change gateCost focus (first.code.seq (sequence (rest ++ tail))) selected =
          gateCost focus (first.code.seq (sequence rest)) (selected.1, front) + _
        rw [gateCost_seq, gateCost_seq, exactCost, Nat.add_assoc]
  induction height generalizing layout backward with
  | zero =>
      cases backward <;> change 0 ≤ 0 * _ <;> rw [Nat.zero_mul]
  | succ height ih =>
      let layer := layout.layer (oracles := oracles) (services := services) (2 ^ height) transpose
      let lower := layout.descend (2 ^ height)
      let layers := lower.layers (oracles := oracles) (services := services) transpose height
      have appended (selected : (sequence (layers.reverse ++ [layer])).Path) :
          gateCost focus (sequence (layers.reverse ++ [layer])) selected ≤
            passCapacity (height + 1) layout *
              gateWeight (oracles := oracles) (services := services) focus (.gate .cnot) := by
        obtain ⟨earlier, last, cost⟩ := split layers.reverse [layer] selected
        rw [cost]
        have first := ih lower true earlier
        have step := layout.layer_gateCost_le (2 ^ height) transpose focus last.1
        have lastCost : gateCost focus (sequence [layer]) last =
            gateCost focus layer.code last.1 := by
          change layer.code.Path × (sequence []).Path at last
          exact (gateCost_seq focus layer.code (sequence []) last).trans (Nat.add_zero _)
        rw [lastCost, passCapacity, Nat.add_mul]
        exact (Nat.add_le_add first step).trans_eq (Nat.add_comm _ _)
      cases backward
      · change layer.code.Path × (sequence layers).Path at path
        change gateCost focus (layer.code.seq (sequence layers)) path ≤ _
        rw [gateCost_seq, passCapacity, Nat.add_mul]
        exact Nat.add_le_add (layout.layer_gateCost_le (2 ^ height) transpose focus path.1)
          (ih lower false path.2)
      · have order : orderedLayers (oracles := oracles) (services := services)
            layout (height + 1) true transpose = layers.reverse ++ [layer] := by
          unfold orderedLayers
          rw [ite_eq_left rfl, Layout.layers, List.reverse_cons]
        unfold pass at path ⊢
        revert path
        rw [order]
        exact appended

/-- An actual placed propagation pass uses only native CNOTs on pairs of the original word. -/
lemma allocatedPass_gateCount_le {width : Nat} (placement : Gate.ClassicalMask.OwnedTarget ctx
  width)
    (cells : Cells ctx (Gate.ClassicalMask.copyShapes width)) (distinct : cells.Distinct)
    (height : Nat) (backward transpose : Bool) (focus : AlgorithmGate.Coordinate)
    (path : (allocatedPass (oracles := oracles) (services := services) placement cells distinct
      height backward transpose).Path) :
    ResourcePool.count (model := Model oracles services) (.gate focus)
      ((allocatedPass placement cells distinct height backward transpose).resourcePool path) ≤
        (width - 1) * gateWeight (oracles := oracles) (services := services) focus (.gate .cnot)
          := by
  let layout := Layout.fromAllocated placement cells distinct
  have capacity : intervalCapacity layout.intervals = width - 1 := by
    simp only [layout, Layout.fromAllocated, intervalCapacity,
      Gate.ClassicalMask.allocatedLeaves, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.length_ofFn, Nat.add_zero]
  let body := pass (oracles := oracles) (services := services) layout height backward transpose
  have keep := Circuit.resourcePool_ownedLayoutView (allowAllocation := false)
    placement.sliceView body path
  have bound := (sequence_pass_gateCost_le height layout backward transpose focus path).trans
    (Nat.mul_le_mul_right _ ((passCapacity_le height layout).trans_eq capacity))
  exact (congrArg (ResourcePool.count (model := Model oracles services) (.gate focus))
    keep).le.trans
    ((gateCost_eq_count focus body path).symm.le.trans bound)

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel
