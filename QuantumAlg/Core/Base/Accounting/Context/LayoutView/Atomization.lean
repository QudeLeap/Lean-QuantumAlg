/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Base.Accounting.Context.LayoutView
public import Mathlib.Data.List.Nodup
import all QuantumAlg.Core.Base.Accounting.Context
import all QuantumAlg.Core.Base.Accounting.Context.LayoutView

/-!
# Actual atomization of every existing quantum ownership role

Each original wire becomes a one-wire entry with the same ownership tag.
A copy-bank wire remains a real one-copy one-system bank. New grouping keys
are above every original key and injectively indexed by physical identity.
Every classical cell and every physical wire remains present in its order.
-/

namespace QuantumAlg.QuantumLayoutView

/-- The actual one-wire layout with its original physical identity and dimension. -/
public def oneWire (wire : QuantumWire) : QuantumLayout 1 :=
  QuantumLayout.ofWires [wire] (by simp)

/-- One actual copy containing precisely the original one physical system. -/
public def oneCopy (wire : QuantumWire) : OwnedCopyBank 1 1 :=
  OwnedCopyBank.ofLayouts (fun _ => oneWire wire) (by simp [oneWire, QuantumLayout.wires])

/-- A one-wire entry keeps the original quantum constructor's ownership role. -/
public def single (role : QuantumEntryRole) (key : StorageKey)
    (wire : QuantumWire) : RuntimeEntry .quantum :=
  match role with
  | .borrowed => .borrowedLayout key (oneWire wire)
  | .supplied => .suppliedLayout key (oneWire wire)
  | .ownedLayout => .ownedLayout key (oneWire wire)
  | .ownedCopies => .ownedCopies key (oneCopy wire)

/-- The new quantum marker key is indexed injectively by actual physical identity. -/
public def markerKey (base : Nat) (wire : QuantumWire) : StorageKey :=
  ⟨base + wire.identity⟩

/-- A classical cell is retained literally; each quantum entry is split in actual wire order. -/
public def entryAtoms (base : Nat) : RuntimeEntry .quantum → List (RuntimeEntry .quantum)
  | .storage key role shape => [.storage key role shape]
  | .borrowedLayout _ layout =>
      layout.wires.map fun wire => single .borrowed (markerKey base wire) wire
  | .suppliedLayout _ layout =>
      layout.wires.map fun wire => single .supplied (markerKey base wire) wire
  | .ownedLayout _ layout =>
      layout.wires.map fun wire => single .ownedLayout (markerKey base wire) wire
  | .ownedCopies _ bank =>
      bank.quantumWires.map fun wire => single .ownedCopies (markerKey base wire) wire

/-- The complete atomized entry list keeps all original entries' physical and classical order. -/
public def atomEntries (base : Nat) (entries : List (RuntimeEntry .quantum)) :
    List (RuntimeEntry .quantum) :=
  entries.flatMap (entryAtoms base)

public lemma single_key (role : QuantumEntryRole) (key : StorageKey) (wire : QuantumWire) :
    (single role key wire).key = key := by
  cases role <;> rfl

private lemma oneCopy_wires (wire : QuantumWire) : (oneCopy wire).quantumWires = [wire] := by
  change (List.ofFn fun _ : Fin 1 => oneWire wire).flatMap QuantumLayout.wires = [wire]
  rw [List.ofFn_const, List.replicate_one, List.flatMap_singleton]
  exact QuantumLayout.wires_ofWires [wire] _

public lemma single_wires (role : QuantumEntryRole) (key : StorageKey) (wire : QuantumWire) :
    (single role key wire).quantumWires = [wire] := by
  cases role <;>
    simp [single, RuntimeEntry.quantumWires, oneWire, oneCopy_wires]

private lemma single_roles (role : QuantumEntryRole) (key : StorageKey) (wire : QuantumWire) :
    (single role key wire).roleWires = [(role, wire)] := by
  cases role <;>
    simp [single, RuntimeEntry.roleWires, oneWire, oneCopy_wires]

private lemma single_cells (role : QuantumEntryRole) (key : StorageKey) (wire : QuantumWire) :
    (single role key wire).classicalCells = [] := by
  cases role <;> rfl

private lemma taggedAtoms_cells (base : Nat) (role : QuantumEntryRole)
    (wires : List QuantumWire) :
    (wires.map fun wire => single role (markerKey base wire) wire).flatMap
      RuntimeEntry.classicalCells = [] := by
  rw [List.flatMap_map]
  apply List.flatMap_eq_nil_iff.mpr
  intro wire _
  exact single_cells role (markerKey base wire) wire

private lemma taggedAtoms_roles (base : Nat) (role : QuantumEntryRole)
    (wires : List QuantumWire) :
    (wires.map fun wire => single role (markerKey base wire) wire).flatMap
      RuntimeEntry.roleWires = wires.map fun wire => (role, wire) := by
  rw [List.flatMap_map]
  simpa only [single_roles] using
    (List.map_eq_flatMap (f := fun wire => (role, wire)) (l := wires)).symm

private lemma entryAtoms_cells (base : Nat) (entry : RuntimeEntry .quantum) :
    (entryAtoms base entry).flatMap RuntimeEntry.classicalCells = entry.classicalCells := by
  cases entry with
  | storage key role shape => rfl
  | borrowedLayout key layout => exact taggedAtoms_cells base .borrowed layout.wires
  | suppliedLayout key layout => exact taggedAtoms_cells base .supplied layout.wires
  | ownedLayout key layout => exact taggedAtoms_cells base .ownedLayout layout.wires
  | ownedCopies key bank => exact taggedAtoms_cells base .ownedCopies bank.quantumWires

private lemma entryAtoms_roles (base : Nat) (entry : RuntimeEntry .quantum) :
    (entryAtoms base entry).flatMap RuntimeEntry.roleWires = entry.roleWires := by
  cases entry with
  | storage key role shape => rfl
  | borrowedLayout key layout => exact taggedAtoms_roles base .borrowed layout.wires
  | suppliedLayout key layout => exact taggedAtoms_roles base .supplied layout.wires
  | ownedLayout key layout => exact taggedAtoms_roles base .ownedLayout layout.wires
  | ownedCopies key bank => exact taggedAtoms_roles base .ownedCopies bank.quantumWires

private lemma entryAtoms_wires (base : Nat) (entry : RuntimeEntry .quantum) :
    (entryAtoms base entry).flatMap RuntimeEntry.quantumWires = entry.quantumWires := by
  have same := congrArg (List.map Prod.snd) (entryAtoms_roles base entry)
  change (ContextRoleProjection.wires (entryAtoms base entry)).map Prod.snd =
    entry.roleWires.map Prod.snd at same
  rw [ContextRoleProjection.wires_map, RuntimeEntry.roleWires_wires] at same
  exact same

/-- All ordered original classical cells survive the construction literally. -/
public lemma atomEntries_cells (base : Nat) (entries : List (RuntimeEntry .quantum)) :
    ContextRoleProjection.cells (atomEntries base entries) = ContextRoleProjection.cells entries :=
  by simp [ContextRoleProjection.cells, atomEntries, List.flatMap_assoc, entryAtoms_cells]

/-- Every ordered wire retains its exact four-way ownership tag. -/
public lemma atomEntries_roles (base : Nat) (entries : List (RuntimeEntry .quantum)) :
    ContextRoleProjection.wires (atomEntries base entries) = ContextRoleProjection.wires entries :=
  by simp [ContextRoleProjection.wires, atomEntries, List.flatMap_assoc, entryAtoms_roles]

private lemma atomEntries_wires (base : Nat) (entries : List (RuntimeEntry .quantum)) :
    (atomEntries base entries).flatMap RuntimeEntry.quantumWires =
      entries.flatMap RuntimeEntry.quantumWires := by
  simp [atomEntries, List.flatMap_assoc, entryAtoms_wires]

private lemma entryAtoms_key_origin (base : Nat) (entry : RuntimeEntry .quantum)
    (key : StorageKey) (member : key ∈ (entryAtoms base entry).map RuntimeEntry.key) :
    key = entry.key ∨ ∃ wire ∈ entry.quantumWires, key = markerKey base wire := by
  cases entry with
  | storage old role shape =>
      left
      simpa [entryAtoms, RuntimeEntry.key] using member
  | borrowedLayout old layout | suppliedLayout old layout | ownedLayout old layout =>
      right
      simp only [entryAtoms, List.map_map, Function.comp_def, single_key] at member
      obtain ⟨wire, present, same⟩ := List.mem_map.mp member
      exact ⟨wire, present, same.symm⟩
  | ownedCopies old bank =>
      right
      simp only [entryAtoms, List.map_map, Function.comp_def, single_key] at member
      obtain ⟨wire, present, same⟩ := List.mem_map.mp member
      exact ⟨wire, present, same.symm⟩

private lemma atomEntries_key_origin (base : Nat) (entries : List (RuntimeEntry .quantum))
    (key : StorageKey) (member : key ∈ (atomEntries base entries).map RuntimeEntry.key) :
    key ∈ entries.map RuntimeEntry.key ∨
      ∃ wire ∈ entries.flatMap RuntimeEntry.quantumWires, key = markerKey base wire := by
  rw [atomEntries, List.map_flatMap] at member
  obtain ⟨entry, present, keyPresent⟩ := List.mem_flatMap.mp member
  rcases entryAtoms_key_origin base entry key keyPresent with old | ⟨wire, wirePresent, same⟩
  · exact Or.inl (old.symm ▸ List.mem_map_of_mem present)
  · exact Or.inr ⟨wire, List.mem_flatMap.mpr ⟨entry, present, wirePresent⟩, same⟩

private lemma entryAtoms_keys_nodup (base : Nat) (entry : RuntimeEntry .quantum)
    (distinct : (entry.quantumWires.map QuantumWire.identity).Nodup) :
    ((entryAtoms base entry).map RuntimeEntry.key).Nodup := by
  have injective : Function.Injective (fun identity : Nat => (⟨base + identity⟩ : StorageKey)) := by
    intro first second same
    have values := congrArg StorageKey.id same
    exact Nat.add_left_cancel values
  cases entry with
  | storage key role shape => simp [entryAtoms, RuntimeEntry.key]
  | borrowedLayout key layout | suppliedLayout key layout | ownedLayout key layout =>
      simpa only [entryAtoms, List.map_map, single_key, Function.comp_def, markerKey,
        RuntimeEntry.quantumWires] using
        distinct.map injective
  | ownedCopies key bank =>
      simpa only [entryAtoms, List.map_map, single_key, Function.comp_def, markerKey,
        RuntimeEntry.quantumWires] using
        distinct.map injective

private lemma atomEntries_keys_nodup (base : Nat) (entries : List (RuntimeEntry .quantum))
    (keys : (entries.map RuntimeEntry.key).Nodup)
    (physical : ((entries.flatMap RuntimeEntry.quantumWires).map QuantumWire.identity).Nodup)
    (fresh : ∀ key ∈ entries.map RuntimeEntry.key, key.id < base) :
    ((atomEntries base entries).map RuntimeEntry.key).Nodup := by
  induction entries with
  | nil => simp [atomEntries]
  | cons entry entries ih =>
      have old := List.nodup_cons.mp keys
      have wires : (entry.quantumWires.map QuantumWire.identity ++
          (entries.flatMap RuntimeEntry.quantumWires).map QuantumWire.identity).Nodup := by
        simpa only [List.flatMap_cons, List.map_append] using physical
      have parts := List.nodup_append'.mp wires
      have tail := ih old.2 parts.2.1 (fun key member => fresh key (List.mem_cons_of_mem _ member))
      rw [atomEntries, List.flatMap_cons, List.map_append]
      apply (entryAtoms_keys_nodup base entry parts.1).append tail
      apply List.disjoint_left.mpr
      intro key headMember tailMember
      rcases entryAtoms_key_origin base entry key headMember with headOld | ⟨left, leftMem, leftEq⟩
      · rcases atomEntries_key_origin base entries key tailMember with tailOld |
            ⟨right, rightMem, rightEq⟩
        · exact old.1 (headOld ▸ tailOld)
        · have bound := fresh entry.key List.mem_cons_self
          have equal := congrArg StorageKey.id (headOld.symm.trans rightEq)
          simp only [markerKey] at equal
          omega
      · rcases atomEntries_key_origin base entries key tailMember with tailOld |
            ⟨right, rightMem, rightEq⟩
        · have bound := fresh key (List.mem_cons_of_mem _ tailOld)
          have equal := congrArg StorageKey.id leftEq
          simp only [markerKey] at equal
          omega
        · have equal := congrArg StorageKey.id (leftEq.symm.trans rightEq)
          have identities : left.identity = right.identity := Nat.add_left_cancel equal
          exact (List.disjoint_left.mp parts.2.2) (List.mem_map_of_mem leftMem)
            (identities.symm ▸ List.mem_map_of_mem rightMem)

/-- A universal atomized live context constructed with genuinely fresh physical marker keys. -/
public def atomizedContext (original : RuntimeCtx .quantum) : RuntimeCtx .quantum :=
  RuntimeCtx.ofEntries (atomEntries original.canonicalFreshKey.id original.entries)
    (atomEntries_keys_nodup _ _ original.keysNodup original.identitiesNodup (by
      intro key member
      have bounded : key.id ≤ (original.keys.map StorageKey.id).foldr Nat.max 0 :=
        List.le_max_of_le' 0 (List.mem_map_of_mem member) le_rfl
      exact Nat.lt_succ_of_le bounded))
    (by rw [atomEntries_wires]; exact original.identitiesNodup)

/-- The actual atomization is certified by complete classical and physical-role equalities. -/
public lemma atomize (original : RuntimeCtx .quantum) :
    QuantumLayoutView original (atomizedContext original) where
  classical := (atomEntries_cells _ _).symm
  quantum := (atomEntries_roles _ _).symm

/-- Every original tagged wire contributes its actual singleton entry to the atomized context. -/
public lemma single_mem_atomized {original : RuntimeCtx .quantum}
    {role : QuantumEntryRole} {wire : QuantumWire}
    (present : (role, wire) ∈ ContextRoleProjection.wires original.entries) :
    single role (markerKey original.canonicalFreshKey.id wire) wire ∈
      (atomizedContext original).entries := by
  obtain ⟨entry, inContext, inEntry⟩ := List.mem_flatMap.mp present
  apply List.mem_flatMap.mpr
  refine ⟨entry, inContext, ?_⟩
  cases entry with
  | storage key storageRole shape => simp only [RuntimeEntry.roleWires, List.not_mem_nil] at inEntry
  | borrowedLayout key layout | suppliedLayout key layout | ownedLayout key layout =>
      simp only [RuntimeEntry.roleWires, List.mem_map, Prod.mk.injEq] at inEntry
      obtain ⟨originalWire, inLayout, rfl, rfl⟩ := inEntry
      exact List.mem_map_of_mem inLayout
  | ownedCopies key bank =>
      simp only [RuntimeEntry.roleWires, List.mem_map, Prod.mk.injEq] at inEntry
      obtain ⟨originalWire, inLayout, rfl, rfl⟩ := inEntry
      exact List.mem_map_of_mem inLayout

/-- Every original quantum position still has that same physical wire and some unchanged role. -/
public lemma exists_role_at (original : RuntimeCtx .quantum) (index : Fin original.systemCount) :
    ∃ role, (role, original.quantumLayout.wire index) ∈
      ContextRoleProjection.wires original.entries := by
  have inWires : original.quantumLayout.wire index ∈ original.quantumWires := by
    rw [← RuntimeCtx.quantumLayout_wires, QuantumLayout.wires]
    exact List.mem_ofFn.mpr ⟨index, rfl⟩
  rw [RuntimeCtx.quantumWires, ← ContextRoleProjection.wires_map] at inWires
  obtain ⟨⟨role, wire⟩, present, same⟩ := List.mem_map.mp inWires
  exact ⟨role, same ▸ present⟩

end QuantumAlg.QuantumLayoutView
