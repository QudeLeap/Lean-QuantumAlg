/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Teleportation.Parallel.Feedback.Block
import all QuantumAlg.Components.Gates.ClassicalMask.Native.Resources
import Mathlib.Data.List.FinRange

/-!
# Parallel correction trees on all original teleportation blocks

Each leaf contains its two actual measured cells and all three supplied
systems. The two correction banks differ only in which actual cell they read;
both retain the same block ordering, Bob position and complete spectator frame.
The empty family has no correction leaf and no quantum layer.
-/

namespace QuantumAlg.QuantumTeleportation.Parallel.Feedback

open Gate.ClassicalMask

noncomputable section

private lemma flatMap_nodup {α β : Type} (f : α → List β) (xs : List α)
    (distinct : xs.Nodup) (each : ∀ x ∈ xs, (f x).Nodup)
    (separate : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → List.Disjoint (f x) (f y)) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons head tail ih =>
      obtain ⟨outside, tailDistinct⟩ := List.nodup_cons.mp distinct
      apply List.nodup_append'.mpr
      refine ⟨each head (List.mem_cons_self ..),
        ih tailDistinct (fun x member => each x (List.mem_cons_of_mem _ member))
          (fun x xm y ym different => separate x (List.mem_cons_of_mem _ xm)
            y (List.mem_cons_of_mem _ ym) different), ?_⟩
      apply List.disjoint_left.mpr
      intro value first last
      obtain ⟨other, member, inOther⟩ := List.mem_flatMap.mp last
      have different : head ≠ other := by
        intro same
        exact outside (same.symm ▸ member)
      exact List.disjoint_left.mp
        (separate head (List.mem_cons_self ..) other (List.mem_cons_of_mem _ member) different)
        first inOther

/-- Every actual block appears once, in the original finite-index order. -/
def blocks (count : Nat) : List (Fin count) := List.ofFn id

private lemma blocks_nodup (count : Nat) : (blocks count).Nodup :=
  List.nodup_ofFn.mpr Function.injective_id

/-- All original block entries, with no separate copied-bit bank. -/
def entries (count : Nat) (selected : List (Fin count)) : List (RuntimeEntry .quantum) :=
  selected.flatMap (Block.entries count)

private lemma keys_nodup (count : Nat) (selected : List (Fin count))
    (distinct : selected.Nodup) : ((entries count selected).map RuntimeEntry.key).Nodup := by
  have result := flatMap_nodup (fun block => (Block.context count block).keys) selected distinct
    (fun block _ => (Block.context count block).keysNodup)
    (fun left _ right _ different =>
      ((RuntimeCtx.storageDisjoint_iff_listDisjoint _ _).mp
        (Block.context_disjoint count left right different)).1)
  simpa only [entries, List.map_flatMap, Function.comp_def,
    Block.context, RuntimeCtx.ofEntries, RuntimeCtx.keys] using result

private lemma physical_nodup (count : Nat) (selected : List (Fin count))
    (distinct : selected.Nodup) :
    (((entries count selected).flatMap RuntimeEntry.quantumWires).map
      QuantumWire.identity).Nodup := by
  have result := flatMap_nodup (fun block => (Block.context count block).physicalIdx)
    selected distinct (fun block _ => (Block.context count block).identitiesNodup)
    (fun left _ right _ different =>
      ((RuntimeCtx.storageDisjoint_iff_listDisjoint _ _).mp
        (Block.context_disjoint count left right different)).2)
  simpa only [entries, List.flatMap_assoc, List.map_flatMap, Function.comp_def,
    Block.context, RuntimeCtx.ofEntries, RuntimeCtx.physicalIdx, RuntimeCtx.quantumWires]
    using result

private def partitionContext (count : Nat) (selected : List (Fin count))
    (keys : ((entries count selected).map RuntimeEntry.key).Nodup)
    (physical : (((entries count selected).flatMap RuntimeEntry.quantumWires).map
      QuantumWire.identity).Nodup) : RuntimeCtx .quantum :=
  RuntimeCtx.ofEntries (entries count selected) keys physical

private def partitionTree (count : Nat) :
    (selected : List (Fin count)) →
    (keys : ((entries count selected).map RuntimeEntry.key).Nodup) →
    (physical : (((entries count selected).flatMap RuntimeEntry.quantumWires).map
      QuantumWire.identity).Nodup) →
    (side : Fin 2) → Tree (partitionContext count selected keys physical)
  | [], _, _, _ => .empty .empty
  | block :: selected, keys, physical, side => by
      have keyParts : ((Block.context count block).keys ++
          (entries count selected).map RuntimeEntry.key).Nodup := by
        simpa only [entries, List.flatMap_cons, List.map_append,
          Block.context, RuntimeCtx.ofEntries, RuntimeCtx.keys] using keys
      have physicalParts : ((Block.context count block).physicalIdx ++
          ((entries count selected).flatMap RuntimeEntry.quantumWires).map
            QuantumWire.identity).Nodup := by
        simpa only [entries, List.flatMap_cons, List.flatMap_append, List.map_append,
          Block.context, RuntimeCtx.ofEntries, RuntimeCtx.physicalIdx, RuntimeCtx.quantumWires]
          using physical
      have tailKeys := (List.nodup_append'.mp keyParts).2.1
      have tailPhysical := (List.nodup_append'.mp physicalParts).2.1
      let tailContext := partitionContext count selected tailKeys tailPhysical
      have separate : RuntimeCtx.StorageDisjoint (Block.context count block) tailContext := by
        apply (RuntimeCtx.storageDisjoint_iff_listDisjoint _ _).mpr
        exact ⟨(List.nodup_append'.mp keyParts).2.2,
          (List.nodup_append'.mp physicalParts).2.2⟩
      exact .pair separate (Block.tree count block side)
        (partitionTree count selected tailKeys tailPhysical side)

private lemma partitionTree_width (count : Nat) (selected : List (Fin count))
    (keys : ((entries count selected).map RuntimeEntry.key).Nodup)
    (physical : (((entries count selected).flatMap RuntimeEntry.quantumWires).map
      QuantumWire.identity).Nodup) (side : Fin 2) :
    (partitionTree count selected keys physical side).width = selected.length := by
  induction selected with
  | nil => rfl
  | cons block selected ih =>
      simp only [partitionTree, Tree.width, Block.tree, List.length_cons, ih]
      omega

/-- The same complete actual partition is used by both correction banks. -/
def context (count : Nat) : RuntimeCtx .quantum :=
  partitionContext count (blocks count)
    (keys_nodup count _ (blocks_nodup count))
    (physical_nodup count _ (blocks_nodup count))

/-- Read one original result per block and correct its original Bob system in parallel. -/
def tree (count : Nat) (side : Fin 2) : Tree (context count) :=
  partitionTree count (blocks count) _ _ side

lemma tree_width (count : Nat) (side : Fin 2) : (tree count side).width = count := by
  exact (partitionTree_width count (blocks count)
    (keys_nodup count _ (blocks_nodup count))
    (physical_nodup count _ (blocks_nodup count)) side).trans List.length_ofFn

/-- Each bank has at most one selected native event for each original block. -/
lemma nativeCount_le (count : Nat) (side : Fin 2)
    (operator : UnitaryOperator (Qubits 1)) (oracles : OracleModel)
    (operations : ClassicalOpModel) (services : ClassicalOracleModel)
    (path : ((tree count side).nativeCode operator oracles operations services).Path) :
    (tree count side).nativeCount operator oracles operations services path ≤ count := by
  simpa only [tree_width] using
    (tree count side).nativeCount_le_width operator oracles operations services path

/-- The bank remains parallel across every original teleportation block. -/
lemma quantumTime_le (count : Nat) (side : Fin 2)
    (operator : UnitaryOperator (Qubits 1)) (oracles : OracleModel)
    (operations : ClassicalOpModel) (services : ClassicalOracleModel)
    (path : ((tree count side).nativeCode operator oracles operations services).Path) :
    ((tree count side).nativeCode operator oracles operations services).quantumTime path ≤ 1 :=
  (tree count side).native_quantumTime_le operator oracles operations services path

end

end QuantumAlg.QuantumTeleportation.Parallel.Feedback
