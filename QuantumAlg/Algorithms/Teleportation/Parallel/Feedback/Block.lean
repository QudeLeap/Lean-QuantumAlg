/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Teleportation.Parallel.Geometry
import all QuantumAlg.Components.Gates.ClassicalMask.Parallel
import all QuantumAlg.Core.Execution.Context.Layout
import all QuantumAlg.Core.Base.Accounting.Context.QuantumRole

/-!
# Disjoint original three-system feedback blocks

Each local context retains the two actual measurement cells and all three
original supplied systems of one teleportation block. The correction leaf
acts only on Bob's last system. Alice remains an unchanged local spectator;
no copied bit, extra quantum system or ownership conversion is introduced.
-/

namespace QuantumAlg.QuantumTeleportation.Parallel.Feedback.Block

noncomputable section

open Execution Gate.ClassicalMask

private lemma wireIndex_injective (count : Nat) :
    Function.Injective (fun pair : Fin count × Fin 3 => Parallel.wireIndex pair.1 pair.2) := by
  intro left right same
  have values := congrArg Fin.val same
  change (finProdFinEquiv (m := count) (n := 3) left).val =
    (finProdFinEquiv (m := count) (n := 3) right).val at values
  exact (finProdFinEquiv (m := count) (n := 3)).injective (Fin.ext values)

/-- The three original complete physical records of one block. -/
def layout (count : Nat) (block : Fin count) : QuantumLayout 3 where
  wire side := (Parallel.layout count).wire (Parallel.wireIndex block side)
  identityInjective := by
    intro first second same
    have positions : Parallel.wireIndex block first = Parallel.wireIndex block second :=
      (Parallel.layout count).identityInjective same
    have pairs : ((block, first) : Fin count × Fin 3) = (block, second) :=
      wireIndex_injective count positions
    exact congrArg Prod.snd pairs

/-- The original measured result cell, with its actual retained role and finite shape. -/
def cell (count : Nat) (block : Fin count) (side : Fin 2) :
    CStorageRef (Parallel.context count) (.finite 2) :=
  (resultCell count (finProdFinEquiv (block, side))).toCStorageRef

private lemma cell_key_injective (count : Nat) :
    Function.Injective (fun pair : Fin count × Fin 2 => (cell count pair.1 pair.2).key) := by
  intro first second same
  exact finProdFinEquiv.injective (resultCell_key_injective count same)

private lemma cell_ne_cell (count : Nat) (left right : Fin count) (different : left ≠ right)
    (first second : Fin 2) : (cell count left first).key ≠ (cell count right second).key := by
  intro same
  have pairs : ((left, first) : Fin count × Fin 2) = (right, second) :=
    cell_key_injective count same
  exact different (congrArg Prod.fst pairs)

/-- A fresh grouping marker names each original three-system supplied slice. -/
def markerKey (count : Nat) (block : Fin count) : StorageKey :=
  ⟨(Parallel.context count).canonicalFreshKey.id + block.val⟩

private lemma markerKey_injective (count : Nat) : Function.Injective (markerKey count) := by
  intro first second same
  apply Fin.ext
  exact Nat.add_left_cancel (congrArg StorageKey.id same)

private lemma cell_key_lt_marker (count : Nat) (source target : Fin count) (side : Fin 2) :
    (cell count source side).key.id < (markerKey count target).id := by
  have member : (cell count source side).key ∈ (Parallel.context count).keys :=
    List.mem_map.mpr ⟨.storage (cell count source side).key (cell count source side).role
      (.finite 2), (cell count source side).present, rfl⟩
  have bounded : (cell count source side).key.id ≤
      ((Parallel.context count).keys.map StorageKey.id).foldr Nat.max 0 :=
    List.le_max_of_le' 0 (List.mem_map_of_mem member) le_rfl
  change (cell count source side).key.id <
    ((Parallel.context count).keys.map StorageKey.id).foldr Nat.max 0 + 1 + target.val
  omega

private lemma cell_ne_marker (count : Nat) (source target : Fin count) (side : Fin 2) :
    (cell count source side).key ≠ markerKey count target := by
  intro same
  exact (Nat.ne_of_lt (cell_key_lt_marker count source target side))
    (congrArg StorageKey.id same)

private lemma cells_distinct (count : Nat) (block : Fin count) :
    (cell count block 0).key ≠ (cell count block 1).key := by
  intro same
  have pairs : ((block, 0) : Fin count × Fin 2) = (block, 1) :=
    cell_key_injective count same
  have sides : (0 : Fin 2) = 1 := congrArg Prod.snd pairs
  exact (by decide : (0 : Fin 2) ≠ 1) sides

/-- Both actual cells precede the unchanged supplied slice in a local block. -/
def entries (count : Nat) (block : Fin count) : List (RuntimeEntry .quantum) :=
  [.storage (cell count block 0).key (cell count block 0).role (.finite 2),
    .storage (cell count block 1).key (cell count block 1).role (.finite 2),
    .suppliedLayout (markerKey count block) (layout count block)]

/-- The complete original block, certified by distinct actual keys and physical identities. -/
def context (count : Nat) (block : Fin count) : RuntimeCtx .quantum :=
  RuntimeCtx.ofEntries (entries count block)
    (by simp [entries, RuntimeEntry.key, cells_distinct,
      cell_ne_marker count block block 0, cell_ne_marker count block block 1])
    (by simpa [entries, RuntimeEntry.quantumWires, QuantumLayout.wires,
      QuantumLayout.identities] using (layout count block).identities_nodup)

lemma context_keys (count : Nat) (block : Fin count) :
    (context count block).keys =
      [(cell count block 0).key, (cell count block 1).key, markerKey count block] := rfl

lemma context_wires (count : Nat) (block : Fin count) :
    (context count block).quantumWires = (layout count block).wires := by
  simp [context, entries, RuntimeCtx.ofEntries, RuntimeCtx.quantumWires,
    RuntimeEntry.quantumWires]

lemma context_roles (count : Nat) (block : Fin count) :
    ContextRoleProjection.wires (context count block).entries =
      (layout count block).wires.map (fun wire => (QuantumEntryRole.supplied, wire)) := by
  simp [context, entries, RuntimeCtx.ofEntries, ContextRoleProjection.wires,
    RuntimeEntry.roleWires]

private lemma context_physical (count : Nat) (block : Fin count) :
    (context count block).physicalIdx = (layout count block).identities := by
  rw [RuntimeCtx.physicalIdx, context_wires]
  simp only [QuantumLayout.identities, QuantumLayout.wires, List.map_ofFn, Function.comp_def]

/-- Different original blocks share neither a measured cell nor a physical system. -/
lemma context_disjoint (count : Nat) (left right : Fin count) (different : left ≠ right) :
    RuntimeCtx.StorageDisjoint (context count left) (context count right) := by
  apply (RuntimeCtx.storageDisjoint_iff_listDisjoint _ _).mpr
  constructor
  · rw [context_keys, context_keys]
    apply List.disjoint_left.mpr
    intro key leftMember rightMember
    simp only [List.mem_cons, List.not_mem_nil, or_false] at leftMember rightMember
    rcases leftMember with first | second | marker
    · rcases rightMember with firstRight | secondRight | markerRight
      · exact cell_ne_cell count left right different 0 0 (first.symm.trans firstRight)
      · exact cell_ne_cell count left right different 0 1 (first.symm.trans secondRight)
      · exact cell_ne_marker count left right 0 (first.symm.trans markerRight)
    · rcases rightMember with firstRight | secondRight | markerRight
      · exact cell_ne_cell count left right different 1 0 (second.symm.trans firstRight)
      · exact cell_ne_cell count left right different 1 1 (second.symm.trans secondRight)
      · exact cell_ne_marker count left right 1 (second.symm.trans markerRight)
    · rcases rightMember with firstRight | secondRight | markerRight
      · exact cell_ne_marker count right left 0 (firstRight.symm.trans marker)
      · exact cell_ne_marker count right left 1 (secondRight.symm.trans marker)
      · exact different (markerKey_injective count (marker.symm.trans markerRight))
  · rw [context_physical, context_physical]
    apply List.disjoint_left.mpr
    intro identity leftMember rightMember
    obtain ⟨first, firstEq⟩ := List.mem_ofFn.mp leftMember
    obtain ⟨second, secondEq⟩ := List.mem_ofFn.mp rightMember
    have identities :
        ((Parallel.layout count).wire (Parallel.wireIndex left first)).identity =
          ((Parallel.layout count).wire (Parallel.wireIndex right second)).identity :=
      firstEq.trans secondEq.symm
    have positions : Parallel.wireIndex left first = Parallel.wireIndex right second :=
      (Parallel.layout count).identityInjective identities
    have pairs : ((left, first) : Fin count × Fin 3) = (right, second) :=
      wireIndex_injective count positions
    exact different (congrArg Prod.fst pairs)

/-- The actual corresponding finite cell in the complete local block. -/
def input (count : Nat) (block : Fin count) (side : Fin 2) :
    CStorageRef (context count block) (.finite 2) :=
  Fin.cases
    ⟨(cell count block 0).key, (cell count block 0).role, .here⟩
    (fun _ => ⟨(cell count block 1).key, (cell count block 1).role, .there .here⟩) side

lemma input_key (count : Nat) (block : Fin count) (side : Fin 2) :
    (input count block side).key = (cell count block side).key := by
  fin_cases side <;> rfl

lemma input_role (count : Nat) (block : Fin count) (side : Fin 2) :
    (input count block side).role = (cell count block side).role := by
  fin_cases side <;> rfl

/-- All three original physical positions are retained in their original order. -/
def position (count : Nat) (block : Fin count) : Fin 3 ≃ Fin (context count block).systemCount :=
  positionsOfEqualWires _ _ ((context_wires count block).symm.trans
    (RuntimeCtx.quantumLayout_wires (context count block)).symm)

lemma position_wire (count : Nat) (block : Fin count) (side : Fin 3) :
    (context count block).quantumLayout.wire (position count block side) =
      (Parallel.layout count).wire (Parallel.wireIndex block side) :=
  wireAtCorrespondingPosition _ _ _ _

private lemma bob_qubit (count : Nat) (block : Fin count) :
    ((context count block).quantumLayout.wire (position count block 2)).dimension = 2 := by
  rw [position_wire]
  rfl

/-- One fixed correction leaf on Bob, keeping Alice and both original cells as spectators. -/
def tree (count : Nat) (block : Fin count) (side : Fin 2) : Tree (context count block) :=
  .leaf (.outcome (.storage (input count block side))) (position count block 2)
    (bob_qubit count block)

lemma tree_width (count : Nat) (block : Fin count) (side : Fin 2) :
    (tree count block side).width = 1 := rfl

end

end QuantumAlg.QuantumTeleportation.Parallel.Feedback.Block
