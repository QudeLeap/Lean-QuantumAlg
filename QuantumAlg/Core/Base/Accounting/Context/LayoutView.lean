/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Base.Accounting.Context.QuantumRole
public import QuantumAlg.Core.Base.Accounting.Context.OwnedLayoutView
import all QuantumAlg.Core.Base.Accounting.Context
import all QuantumAlg.Core.Base.Accounting.Context.QuantumRole
import all QuantumAlg.Core.Base.Accounting.Context.OwnedLayoutView

/-!
# Role-preserving views of complete quantum contexts

A view keeps every classical key, role, shape and its ordered value position.
It also keeps the exact ownership tag, identity and dimension of every quantum
wire. Only grouping markers may differ. All accounting equalities below follow
from these complete projections rather than from supplied numerical bounds.
-/

namespace QuantumAlg

/-- Complete physical and classical grouping equality without an arbitrary basis map. -/
public structure QuantumLayoutView (original viewed : RuntimeCtx .quantum) where
  /-- Every original classical payload remains in its exact ordered slot. -/
  classical : ContextRoleProjection.cells original.entries =
    ContextRoleProjection.cells viewed.entries
  /-- Each ordered physical system retains its exact quantum ownership role. -/
  quantum : ContextRoleProjection.wires original.entries =
    ContextRoleProjection.wires viewed.entries

namespace QuantumLayoutView

variable {original viewed : RuntimeCtx .quantum} (view : QuantumLayoutView original viewed)

include view

/-- The complete ordered physical wire list is unchanged. -/
public lemma quantumWires_eq : original.quantumWires = viewed.quantumWires := by
  have same := congrArg (List.map Prod.snd) view.quantum
  simpa only [ContextRoleProjection.wires_map] using same

/-- Storage membership keeps the original key, role and shape. -/
public lemma storage_mem_iff (key : StorageKey) (role : StorageRole) (shape : CShape) :
    RuntimeEntry.storage key role shape ∈ original.entries ↔
      RuntimeEntry.storage key role shape ∈ viewed.entries := by
  rw [← ContextRoleProjection.cells_mem, ← ContextRoleProjection.cells_mem, view.classical]

private def wireListRegister (wires : List QuantumWire) : Register where
  Index := (index : Fin wires.length) → Fin (wires.get index).dimension
  fintype := inferInstance
  decEq := inferInstance

/-- Identical physical records determine the identical full quantum register. -/
public lemma register_eq : original.register = viewed.register :=
  congrArg wireListRegister view.quantumWires_eq

/-- Resident space follows from all actual classical cells and physical wires. -/
public lemma residentSpace_eq : original.residentSpace = viewed.residentSpace := by
  rw [RuntimeCtx.residentSpace, RuntimeCtx.residentSpace,
    ContextRoleProjection.resident, ContextRoleProjection.resident,
    view.classical, view.quantum]

/-- Auxiliary space follows from each individual classical and physical role. -/
public lemma auxiliarySpace_eq : original.auxiliarySpace = viewed.auxiliarySpace := by
  rw [RuntimeCtx.auxiliarySpace, RuntimeCtx.auxiliarySpace,
    ContextRoleProjection.auxiliary, ContextRoleProjection.auxiliary,
    view.classical, view.quantum]

/-- Reversing a grouping certificate preserves the same complete projections. -/
public lemma symm : QuantumLayoutView viewed original :=
  ⟨view.classical.symm, view.quantum.symm⟩

/-- Grouping certificates compose without an operation or state preparation. -/
public lemma trans {third : RuntimeCtx .quantum} (next : QuantumLayoutView viewed third) :
    QuantumLayoutView original third :=
  ⟨view.classical.trans next.classical, view.quantum.trans next.quantum⟩

end QuantumLayoutView

namespace OwnedLayoutView

/-- A strict owned-slice view preserves the same complete quantum and classical projections. -/
public lemma toQuantumLayoutView {original viewed : RuntimeCtx .quantum}
    (view : OwnedLayoutView original viewed) : QuantumLayoutView original viewed where
  classical := by
    simp [ContextRoleProjection.cells, view.originalEntries, view.viewedEntries,
      RuntimeEntry.classicalCells, OwnedLayoutSlice.entry, List.flatMap_map]
  quantum := by
    have slices : (view.slices.map OwnedLayoutSlice.entry).flatMap RuntimeEntry.roleWires =
        view.layout.wires.map (fun wire => (QuantumEntryRole.ownedLayout, wire)) := by
      simpa only [List.flatMap_map, OwnedLayoutSlice.entry, RuntimeEntry.roleWires,
        List.map_flatMap, Function.comp_def] using
          congrArg (List.map (fun wire => (QuantumEntryRole.ownedLayout, wire))) view.sliceWires
    simp only [ContextRoleProjection.wires, view.originalEntries, view.viewedEntries,
      List.flatMap_append, List.flatMap_cons, RuntimeEntry.roleWires, slices]
    simp only [List.append_assoc]

end OwnedLayoutView

end QuantumAlg
