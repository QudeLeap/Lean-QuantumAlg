/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readouts.Groups.Geometry
import all QuantumAlg.Components.Gates.ClassicalMask.Outcome.Role.Partition
import all QuantumAlg.Core.Execution.Context.Layout.View
import Mathlib.Data.List.Flatten

/-!
# Role-preserving contexts for shared measurement cells

Each context contains one original measurement output and the physical qubits
controlled by that output. The original entry order and storage roles are
inherited from the existing atomized layout.
-/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution Gate.ClassicalMask

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (target : Word encoding width) (output : Fin width → CWriteRef ctx (.finite 2))

private def resultRoleLeaf (index : Fin width) : Leaf :=
  roleLeafOfForm .outcome (resultWire physical sameWires (target.bit index))
    (resultWire_qubit physical sameWires (target.bit index)) (output index)

/-- Restrict the physical layout to the actual entries controlled by this cell. -/
def resultCellGroupEntries (key : StorageKey) : List (RuntimeEntry .quantum) := by
  classical
  exact (QuantumLayoutView.atomizedContext ctx).entries.filter fun entry =>
    decide (∃ index ∈ resultCellIndices output key,
      entry ∈ (resultRoleLeaf physical sameWires target output index).entries)

/-- Every selected entry comes from the actual role-preserving readout leaf of a member. -/
lemma mem_resultCellGroupEntries (key : StorageKey) (entry : RuntimeEntry .quantum) :
    entry ∈ resultCellGroupEntries physical sameWires target output key ↔
      ∃ index ∈ resultCellIndices output key,
        entry ∈ (resultRoleLeaf physical sameWires target output index).entries := by
  classical
  unfold resultCellGroupEntries
  rw [List.mem_filter, decide_eq_true_eq]
  refine ⟨And.right, ?_⟩
  rintro ⟨index, grouped, member⟩
  exact ⟨roleLeafOfForm_present .outcome
    (resultWire physical sameWires (target.bit index))
    (resultWire_qubit physical sameWires (target.bit index)) (output index) member,
    ⟨index, grouped, member⟩⟩

private lemma resultCellGroupEntries_sublist (key : StorageKey) :
    List.Sublist (resultCellGroupEntries physical sameWires target output key)
      (QuantumLayoutView.atomizedContext ctx).entries := by
  unfold resultCellGroupEntries
  exact List.filter_sublist

/-- Each group inherits only live entries and each original physical system at most once. -/
def resultCellGroupContext (key : StorageKey) : RuntimeCtx .quantum :=
  RuntimeCtx.ofEntries (resultCellGroupEntries physical sameWires target output key)
    (((resultCellGroupEntries_sublist physical sameWires target output key).map
      RuntimeEntry.key).nodup (QuantumLayoutView.atomizedContext ctx).keysNodup)
    ((((resultCellGroupEntries_sublist physical sameWires target output key).flatMap
      RuntimeEntry.quantumWires).map QuantumWire.identity).nodup
        (QuantumLayoutView.atomizedContext ctx).identitiesNodup)

/-- Each group reads its actual original finite-two cell through the local frame. -/
def resultCellGroupLocalInput (key : {key // key ∈ resultCellKeys output}) :
    CInputRef (resultCellGroupContext physical sameWires target output key.val) (.finite 2) := by
  let index := resultCellRepresentative output key
  let operand := (output index).toCStorageRef
  have same : (output index).key = key.val :=
    resultCellRepresentative_key output key
  have belongs : index ∈ resultCellIndices output key.val :=
    (mem_resultCellIndices output key.val index).mpr same
  refine .storage ⟨operand.key, operand.role, ContextPermutation.slotOfMem ?_⟩
  change _ ∈ resultCellGroupEntries physical sameWires target output key.val
  exact (mem_resultCellGroupEntries physical sameWires target output key.val _).mpr
    ⟨index, belongs, List.mem_cons_self⟩

/-- All quantum positions in a group are original target qubits. -/
lemma resultCellGroupLocal_qubit (key : StorageKey)
    (pos : Fin (resultCellGroupContext physical sameWires target output key).systemCount) :
    ((resultCellGroupContext physical sameWires target output key).quantumLayout.wire pos).dimension
      = 2 := by
  let localCtx := resultCellGroupContext physical sameWires target output key
  let wire := localCtx.quantumLayout.wire pos
  have present : wire ∈ localCtx.quantumLayout.wires :=
    List.mem_ofFn.mpr ⟨pos, rfl⟩
  rw [RuntimeCtx.quantumLayout_wires] at present
  change wire ∈ (resultCellGroupEntries physical sameWires target output key).flatMap
    RuntimeEntry.quantumWires at present
  obtain ⟨entry, valid, inEntry⟩ := List.mem_flatMap.mp present
  obtain ⟨index, _, inLeaf⟩ :=
    (mem_resultCellGroupEntries physical sameWires target output key entry).mp valid
  have inLeafWires : wire ∈
      (resultRoleLeaf physical sameWires target output index).entries.flatMap
        RuntimeEntry.quantumWires :=
    List.mem_flatMap.mpr ⟨entry, inLeaf, inEntry⟩
  rw [Leaf.entry_wires, List.mem_singleton] at inLeafWires
  exact (congrArg QuantumWire.dimension inLeafWires).trans
    (resultRoleLeaf physical sameWires target output index).qubit

end

end QuantumAlg.EncodedBit.WindowLookup
