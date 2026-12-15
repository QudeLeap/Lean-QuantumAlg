/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Base.Accounting.Context
import all QuantumAlg.Core.Base.Accounting.Context

/-!
# Complete storage and physical-role projections

The quantum projection retains the ownership tag of every actual physical
wire, including the distinct copy-bank tag. The classical projection retains
every key, role, shape and its original order. Neither projection carries a
state payload or permits a physical wire to change its ownership role.
-/

namespace QuantumAlg

/-- The four existing quantum entry roles, preserved separately by physical views. -/
public inductive QuantumEntryRole where
  | borrowed
  | supplied
  | ownedLayout
  | ownedCopies
  deriving DecidableEq

/-- Exactly the existing algorithm-owned roles contribute auxiliary quantum storage. -/
public def QuantumEntryRole.isAuxiliary : QuantumEntryRole → Bool
  | .borrowed | .supplied => false
  | .ownedLayout | .ownedCopies => true

/-- One classical cell keeps its actual key, accounting role and closed shape. -/
public abbrev ClassicalCell := StorageKey × StorageRole × CShape

namespace RuntimeEntry

/-- Quantum presence markers contribute no classical payload. -/
public def classicalCells : RuntimeEntry .quantum → List ClassicalCell
  | .storage key role shape => [(key, role, shape)]
  | .borrowedLayout _ _ | .suppliedLayout _ _ | .ownedLayout _ _ | .ownedCopies _ _ => []

/-- Every physical wire retains its original entry role and its full wire record. -/
public def roleWires : RuntimeEntry .quantum → List (QuantumEntryRole × QuantumWire)
  | .storage _ _ _ => []
  | .borrowedLayout _ layout => layout.wires.map (.borrowed, ·)
  | .suppliedLayout _ layout => layout.wires.map (.supplied, ·)
  | .ownedLayout _ layout => layout.wires.map (.ownedLayout, ·)
  | .ownedCopies _ bank => bank.quantumWires.map (.ownedCopies, ·)

/-- Forgetting role tags recovers exactly the existing physical wire projection. -/
public lemma roleWires_wires (entry : RuntimeEntry .quantum) :
    entry.roleWires.map Prod.snd = entry.quantumWires := by
  cases entry <;> simp [roleWires, quantumWires, List.map_map]

end RuntimeEntry

namespace ContextRoleProjection

/-- All classical payloads in their original entry order. -/
public def cells (entries : List (RuntimeEntry .quantum)) : List ClassicalCell :=
  entries.flatMap RuntimeEntry.classicalCells

/-- All role-tagged physical wires in their original order. -/
public def wires (entries : List (RuntimeEntry .quantum)) :
    List (QuantumEntryRole × QuantumWire) :=
  entries.flatMap RuntimeEntry.roleWires

/-- The role projection contains exactly the same full ordered physical wires. -/
public lemma wires_map (entries : List (RuntimeEntry .quantum)) :
    (wires entries).map Prod.snd = entries.flatMap RuntimeEntry.quantumWires := by
  simp only [wires, List.map_flatMap]
  congr 1
  funext entry
  exact entry.roleWires_wires

/-- Membership in the classical projection is exactly membership of the actual storage entry. -/
public lemma cells_mem (entries : List (RuntimeEntry .quantum))
    (key : StorageKey) (role : StorageRole) (shape : CShape) :
    (key, role, shape) ∈ cells entries ↔ .storage key role shape ∈ entries := by
  induction entries with
  | nil => simp [cells]
  | cons entry entries ih =>
      change ((key, role, shape) ∈ entry.classicalCells ++ cells entries) ↔
        RuntimeEntry.storage key role shape ∈ entry :: entries
      rw [List.mem_append, ih, List.mem_cons]
      cases entry <;> simp [RuntimeEntry.classicalCells]

/-- Reconstruct classical space from the actual cell roles and shapes. -/
public def classicalSpace (auxiliary : Bool) (cells : List ClassicalCell) :
    SpacePool .quantum :=
  cells.foldr (fun cell total =>
    (if auxiliary then
      match cell.2.1 with
      | .borrowedInput | .finalOutput => 0
      | .workspace | .retained => SpacePool.ofShape cell.2.2
    else SpacePool.ofShape cell.2.2) + total) 0

/-- Reconstruct physical space, selecting auxiliary wires only by their actual role. -/
public def quantumSpace (auxiliary : Bool) (wires : List (QuantumEntryRole × QuantumWire)) :
    SpacePool .quantum
  | .classicalBits => 0
  | .quantumSystems dimension =>
      ((wires.filter fun wire => !auxiliary || wire.1.isAuxiliary).map
        fun wire => wire.2.dimension).count dimension

private lemma classicalSpace_append (auxiliary : Bool) (first second : List ClassicalCell) :
    classicalSpace auxiliary (first ++ second) =
      classicalSpace auxiliary first + classicalSpace auxiliary second := by
  induction first with
  | nil =>
      ext axis
      change classicalSpace auxiliary second axis = 0 + classicalSpace auxiliary second axis
      exact (Nat.zero_add _).symm
  | cons cell first ih =>
      ext axis
      change classicalSpace auxiliary [cell] axis +
          classicalSpace auxiliary (first ++ second) axis =
        (classicalSpace auxiliary [cell] axis + classicalSpace auxiliary first axis) +
          classicalSpace auxiliary second axis
      rw [congrFun ih axis, Pi.add_apply]
      omega

private lemma classicalSpace_quantum (auxiliary : Bool) (cells : List ClassicalCell)
    (dimension : ℕ+) : classicalSpace auxiliary cells (.quantumSystems dimension) = 0 := by
  induction cells with
  | nil => rfl
  | cons cell cells ih =>
      rcases cell with ⟨key, role, shape⟩
      cases auxiliary <;> cases role <;>
        simpa [classicalSpace, SpacePool.ofShape] using ih

private lemma quantumSpace_nil (auxiliary : Bool) : quantumSpace auxiliary [] = 0 := by
  ext axis
  cases axis <;> rfl

private lemma quantumSpace_tag (auxiliary : Bool) (role : QuantumEntryRole)
    (wires : List QuantumWire) (dimension : ℕ+) :
    quantumSpace auxiliary (wires.map fun wire => (role, wire)) (.quantumSystems dimension) =
      if auxiliary && !role.isAuxiliary then 0 else (wires.map QuantumWire.dimension).count
        dimension := by
  cases auxiliary <;> cases role <;>
    simp [quantumSpace, QuantumEntryRole.isAuxiliary, List.filter_map, List.map_map,
      Function.comp_def]

private lemma quantumSpace_append (auxiliary : Bool)
    (first second : List (QuantumEntryRole × QuantumWire)) :
    quantumSpace auxiliary (first ++ second) =
      quantumSpace auxiliary first + quantumSpace auxiliary second := by
  ext axis
  cases axis <;>
    simp [quantumSpace, List.filter_append, List.map_append, List.count_append]

private lemma entry_resident (entry : RuntimeEntry .quantum) :
    entry.residentSpace =
      classicalSpace false entry.classicalCells + quantumSpace false entry.roleWires := by
  ext axis
  cases axis with
  | classicalBits =>
      cases entry <;>
        simp [RuntimeEntry.residentSpace, RuntimeEntry.classicalCells, RuntimeEntry.roleWires,
          classicalSpace, quantumSpace, SpacePool.ofShape, SpacePool.ofQuantumLayout,
          OwnedCopyBank.space]
  | quantumSystems dimension =>
      change entry.residentSpace (.quantumSystems dimension) =
        classicalSpace false entry.classicalCells (.quantumSystems dimension) +
          quantumSpace false entry.roleWires (.quantumSystems dimension)
      rw [classicalSpace_quantum, Nat.zero_add, RuntimeEntry.residentSpace_quantumSystems]
      have same := congrArg (fun wires : List QuantumWire =>
        (wires.map QuantumWire.dimension).count dimension) entry.roleWires_wires
      simpa [quantumSpace, List.map_map, Function.comp_def] using same.symm

private lemma entry_auxiliary (entry : RuntimeEntry .quantum) :
    entry.auxiliarySpace =
      classicalSpace true entry.classicalCells + quantumSpace true entry.roleWires := by
  ext axis
  cases axis with
  | classicalBits =>
      cases entry with
      | storage key role shape =>
          cases role <;>
            simp [RuntimeEntry.auxiliarySpace, RuntimeEntry.classicalCells, RuntimeEntry.roleWires,
              classicalSpace, quantumSpace, SpacePool.ofShape]
      | borrowedLayout | suppliedLayout | ownedLayout | ownedCopies =>
          simp [RuntimeEntry.auxiliarySpace, RuntimeEntry.classicalCells, RuntimeEntry.roleWires,
            classicalSpace, quantumSpace, SpacePool.ofQuantumLayout, OwnedCopyBank.space]
  | quantumSystems dimension =>
      change entry.auxiliarySpace (.quantumSystems dimension) =
        classicalSpace true entry.classicalCells (.quantumSystems dimension) +
          quantumSpace true entry.roleWires (.quantumSystems dimension)
      rw [classicalSpace_quantum, Nat.zero_add]
      cases entry with
      | storage key role shape =>
          cases role <;> rfl
      | borrowedLayout key layout | suppliedLayout key layout =>
          simp [RuntimeEntry.auxiliarySpace, RuntimeEntry.roleWires, quantumSpace_tag,
            QuantumEntryRole.isAuxiliary]
      | ownedLayout key layout =>
          rw [RuntimeEntry.auxiliarySpace, RuntimeEntry.roleWires, quantumSpace_tag]
          exact RuntimeEntry.residentSpace_quantumSystems (.ownedLayout key layout) dimension
      | ownedCopies key bank =>
          rw [RuntimeEntry.auxiliarySpace, RuntimeEntry.roleWires, quantumSpace_tag]
          exact RuntimeEntry.residentSpace_quantumSystems (.ownedCopies key bank) dimension

/-- The complete resident ledger is determined by actual cells and role-tagged physical wires. -/
public lemma resident (entries : List (RuntimeEntry .quantum)) :
    entries.foldr (fun entry total => entry.residentSpace + total) 0 =
      classicalSpace false (cells entries) + quantumSpace false (wires entries) := by
  induction entries with
  | nil =>
      rw [show wires [] = [] from rfl, quantumSpace_nil]
      ext axis
      rfl
  | cons entry entries ih =>
      rw [List.foldr_cons, entry_resident, ih]
      simp only [cells, wires, List.flatMap_cons, classicalSpace_append, quantumSpace_append]
      ext axis
      simp only [Pi.add_apply]
      omega

/-- The complete auxiliary ledger is determined by exact per-cell and per-wire roles. -/
public lemma auxiliary (entries : List (RuntimeEntry .quantum)) :
    entries.foldr (fun entry total => entry.auxiliarySpace + total) 0 =
      classicalSpace true (cells entries) + quantumSpace true (wires entries) := by
  induction entries with
  | nil =>
      rw [show wires [] = [] from rfl, quantumSpace_nil]
      ext axis
      rfl
  | cons entry entries ih =>
      rw [List.foldr_cons, entry_auxiliary, ih]
      simp only [cells, wires, List.flatMap_cons, classicalSpace_append, quantumSpace_append]
      ext axis
      simp only [Pi.add_apply]
      omega

end ContextRoleProjection

end QuantumAlg
