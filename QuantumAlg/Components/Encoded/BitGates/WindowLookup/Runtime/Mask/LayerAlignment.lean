/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.IntervalRead

/-! # Each actual parallel interval selects only the original saved active wire pair -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel

open Execution

noncomputable section

private def IntervalGroup.selectedPair (group : IntervalGroup) (flags : StorageKey → Bool) :
    Option (Nat × Nat) :=
  let active := fun leaf : Gate.ClassicalMask.Leaf => flags leaf.inputKey
  pairOptions (fun left right => (left.wire.identity, right.wire.identity))
    (group.left.find? active) (group.right.find? active)

private lemma group_ids (group : IntervalGroup) (store : Store group.context)
    (flags : StorageKey → Bool) (agrees : KeyedFlags store flags) :
    ((group.interval.selectedCnot store).toList.map AddressedCnot.wirePair) =
      (group.selectedPair flags).toList := by
  rw [← Option.toList_map]
  apply congrArg Option.toList
  exact group.selectedCnot_wirePair store (fun leaf => flags leaf.inputKey)
    (fun index => by
      unfold IntervalGroup.interval Interval.ofPositions IntervalGroup.flag
      exact agrees _)
    (fun index => by
      unfold IntervalGroup.interval Interval.ofPositions IntervalGroup.flag
      exact agrees _)

private lemma placedTree_ids (groups : List IntervalGroup) (frame : RuntimeCtx .quantum)
    (keys : ((entries groups frame).map RuntimeEntry.key).Nodup)
    (wires : (Identities (entries groups frame)).Nodup)
    (store : Store (context groups frame keys wires)) (flags : StorageKey → Bool)
    (agrees : KeyedFlags store flags) :
    ((placedTree groups frame keys wires).selectedWord store).map AddressedCnot.wirePair =
      groups.flatMap (fun group => (group.selectedPair flags).toList) := by
  induction groups with
  | nil => rfl
  | cons group rest ih =>
      have keyParts : (group.context.keys ++ (entries rest frame).map RuntimeEntry.key).Nodup := by
        simpa only [entries, List.map_append, RuntimeCtx.keys] using keys
      have wireParts :
          (group.context.physicalIdx ++ (Identities (entries rest frame))).Nodup := by
        simpa only [entries, Identities, List.flatMap_append, List.map_append,
          RuntimeCtx.physicalIdx, RuntimeCtx.quantumWires] using wires
      let restKeys := (List.nodup_append'.mp keyParts).2.1
      let restWires := (List.nodup_append'.mp wireParts).2.1
      let tailCtx := context rest frame restKeys restWires
      have separate : RuntimeCtx.StorageDisjoint group.context tailCtx := by
        apply (RuntimeCtx.storageDisjoint_iff_listDisjoint group.context tailCtx).mpr
        exact ⟨(List.nodup_append'.mp keyParts).2.2, (List.nodup_append'.mp wireParts).2.2⟩
      let front := ContextEmbedding.alongUnion group.context tailCtx separate
      let tail := ContextEmbedding.alongUnionRight group.context tailCtx separate
      let selected := group.interval.selectedCnot (front.store store).1
      let following := (placedTree rest frame restKeys restWires).selectedWord (tail.store store).1
      have keptFront := keyedFlags_projection front store flags agrees
      have keptTail := keyedFlags_projection tail store flags agrees
      have frontWord :
          (selected.toList.map (AddressedCnot.placed front)).map AddressedCnot.wirePair =
            (group.selectedPair flags).toList := by
        have fixed (gate : AddressedCnot group.context.quantumLayout) :
            (gate.placed front).wirePair = gate.wirePair :=
          AddressedCnot.placed_wirePair front front.contextEmbedding_position_wire gate
        simpa only [selected, List.map_map, Function.comp_def, fixed] using
          group_ids group (front.store store).1 flags keptFront
      have tailWord :
          (following.map (AddressedCnot.placed tail)).map AddressedCnot.wirePair =
            rest.flatMap (fun group => (group.selectedPair flags).toList) := by
        have fixed (gate : AddressedCnot tailCtx.quantumLayout) :
            (gate.placed tail).wirePair = gate.wirePair :=
          AddressedCnot.placed_wirePair tail tail.contextEmbedding_position_wire gate
        simpa only [following, List.map_map, Function.comp_def, fixed] using
          ih restKeys restWires (tail.store store).1 keptTail
      change ((selected.toList.map (AddressedCnot.placed front) ++
        following.map (AddressedCnot.placed tail)).map AddressedCnot.wirePair) = _
      rw [List.map_append, frontWord, tailWord]
      rfl

/-- The actual checked layer gates have exactly the first-active original physical identities. -/
lemma layerSelectedWord_ids {ctx : RuntimeCtx .quantum} (groups : List IntervalGroup)
    (unique : ((selectedEntries groups).map RuntimeEntry.key).Nodup)
    (present : selectedEntries groups ⊆ ctx.entries)
    (store : Store ctx) (flags : StorageKey → Bool) (agrees : KeyedFlags store flags) :
    (layerSelectedWord groups unique present store).map AddressedCnot.wirePair =
      groups.flatMap (fun group => (group.selectedPair flags).toList) := by
  let place := placement groups unique present
  let child := groupedCtx groups unique present
  have fixed (gate : AddressedCnot child.quantumLayout) :
      (gate.placed place).wirePair = gate.wirePair :=
    AddressedCnot.placed_wirePair place place.contextEmbedding_position_wire gate
  have projected := keyedFlags_projection place store flags agrees
  have localWord :
      ((groupedTree groups unique present).selectedWord (place.store store).1).map
        AddressedCnot.wirePair =
      groups.flatMap (fun group => (group.selectedPair flags).toList) :=
    placedTree_ids groups (frame (caller := ctx) groups) _ _ (place.store store).1 flags projected
  let word : List (AddressedCnot child.quantumLayout) :=
    (groupedTree groups unique present).selectedWord (place.store store).1
  change (word.map (AddressedCnot.placed place)).map AddressedCnot.wirePair = _
  rw [List.map_map]
  exact (List.map_congr_left (fun gate _ => fixed gate)).trans localWord

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel
