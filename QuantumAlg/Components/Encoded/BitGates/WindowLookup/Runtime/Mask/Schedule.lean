/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Transpose
import all QuantumAlg.Components.Gates.ClassicalMask.Allocated.Partition
import Mathlib.Data.List.TakeDrop

/-! # Compile a dyadic level from the ordered qubit and copied-bit entries -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel

open Gate.ClassicalMask (Leaf)

noncomputable section

private abbrev leafEntries (leaves : List Leaf) : List (RuntimeEntry .quantum) :=
  leaves.flatMap Gate.ClassicalMask.Leaf.entries

private abbrev orderedEntries (intervals : List (List Leaf)) : List (RuntimeEntry .quantum) :=
  intervals.flatMap leafEntries

private def splitAt (width : Nat) (interval : List Leaf) : List (List Leaf) :=
  [interval.take width, interval.drop width]

private lemma split_entries (width : Nat) (interval : List Leaf) :
    (splitAt width interval).flatMap leafEntries = leafEntries interval := by
  simp only [splitAt, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [← List.flatMap_append, List.take_append_drop]

/-- Divide each original interval at the fixed capacity of a child. -/
private def descend (width : Nat) (intervals : List (List Leaf)) : List (List Leaf) :=
  intervals.flatMap (splitAt width)

private lemma descend_entries (width : Nat) (intervals : List (List Leaf)) :
    orderedEntries (descend width intervals) = orderedEntries intervals := by
  induction intervals with
  | nil => rfl
  | cons first rest ih =>
      change List.flatMap leafEntries (splitAt width first ++ descend width rest) = _
      rw [List.flatMap_append]
      exact congrArg₂ List.append (split_entries width first) ih

/-- Keep the actual Boolean workspace and physical wires in their own pairs. -/
private def BitLeaves (intervals : List (List Leaf)) : Prop :=
  ∀ interval ∈ intervals, ∀ leaf ∈ interval, leaf.form = .bit

private lemma descend_bitLeaves (width : Nat) (intervals : List (List Leaf))
    (bits : BitLeaves intervals) : BitLeaves (descend width intervals) := by
  intro interval included leaf member
  obtain ⟨parent, owned, selected⟩ := List.mem_flatMap.mp included
  simp only [splitAt, List.mem_cons, List.not_mem_nil, or_false] at selected
  rcases selected with rfl | rfl
  · exact bits parent owned leaf ((List.take_sublist _ _).subset member)
  · exact bits parent owned leaf ((List.drop_sublist _ _).subset member)

private def mkGroup (width : Nat) (interval : List Leaf)
    (bits : ∀ leaf ∈ interval, leaf.form = .bit)
    (keys : ((leafEntries interval).map RuntimeEntry.key).Nodup)
    (ids : (Identities (leafEntries interval)).Nodup) : IntervalGroup where
  left := interval.take width
  right := interval.drop width
  bitShape := by simpa only [List.take_append_drop] using bits
  keys := by simpa only [List.take_append_drop] using keys
  identities := by simpa only [List.take_append_drop] using ids

private def grouped (width : Nat) : (intervals : List (List Leaf)) → BitLeaves intervals →
    ((orderedEntries intervals).map RuntimeEntry.key).Nodup →
    (Identities (orderedEntries intervals)).Nodup → List IntervalGroup
  | [], _, _, _ => []
  | first :: rest, bits, keys, ids =>
      have keyParts : ((leafEntries first).map RuntimeEntry.key ++
          (orderedEntries rest).map RuntimeEntry.key).Nodup := by
        simpa only [orderedEntries, List.flatMap_cons, List.map_append] using keys
      have idParts : (Identities (leafEntries first) ++
          Identities (orderedEntries rest)).Nodup := by
        simpa only [Identities, orderedEntries, List.flatMap_cons, List.flatMap_append,
          List.map_append] using ids
      mkGroup width first (bits first List.mem_cons_self) (List.nodup_append'.mp keyParts).1
          (List.nodup_append'.mp idParts).1 ::
        grouped width rest (fun interval member => bits interval (List.mem_cons_of_mem _ member))
          (List.nodup_append'.mp keyParts).2.1 (List.nodup_append'.mp idParts).2.1

private lemma grouped_entries (width : Nat) (intervals : List (List Leaf))
    (bits : BitLeaves intervals) (keys : ((orderedEntries intervals).map RuntimeEntry.key).Nodup)
    (ids : (Identities (orderedEntries intervals)).Nodup) :
    selectedEntries (grouped width intervals bits keys ids) = orderedEntries intervals := by
  induction intervals with
  | nil => rfl
  | cons first rest ih =>
      simp only [grouped, selectedEntries, orderedEntries, List.flatMap_cons,
        mkGroup, IntervalGroup.context, RuntimeCtx.ofEntries, List.take_append_drop]
      exact congrArg (leafEntries first ++ ·) (ih _ _ _)

/-- Derive every fixed group from a complete ordered slice of the actual caller bank. -/
def layerFromIntervals {ctx : RuntimeCtx .quantum} (oracles : OracleModel)
    (services : ClassicalOracleModel) (width : Nat) (intervals : List (List Leaf))
    (bits : BitLeaves intervals) (keys : ((orderedEntries intervals).map RuntimeEntry.key).Nodup)
    (ids : (Identities (orderedEntries intervals)).Nodup)
    (present : orderedEntries intervals ⊆ ctx.entries) :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx false :=
  let groups := grouped width intervals bits keys ids
  layerCode groups (by rw [grouped_entries]; exact keys)
    (by rw [grouped_entries]; exact present)

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel
