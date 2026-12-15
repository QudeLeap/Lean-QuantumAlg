/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readouts.Groups.Context
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.List.Perm.Basic

/-! # The local qubits are precisely the original members of the selected cell -/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution Gate.ClassicalMask

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (target : Word encoding width) (output : Fin width → CWriteRef ctx (.finite 2))
  (key : StorageKey)

private abbrev originalGroupWire (index : Fin width) : QuantumWire :=
  ctx.quantumLayout.wire (resultWire physical sameWires (target.bit index))

private lemma mem_resultGroupWires (wire : QuantumWire) :
    wire ∈ (resultCellGroupContext physical sameWires target output key).quantumWires ↔
      ∃ index ∈ resultCellIndices output key,
        originalGroupWire physical sameWires target index = wire := by
  change wire ∈ (resultCellGroupEntries physical sameWires target output key).flatMap
    RuntimeEntry.quantumWires ↔ _
  constructor
  · intro member
    obtain ⟨entry, memberGroup, memberEntry⟩ := List.mem_flatMap.mp member
    obtain ⟨index, grouped, memberLeaf⟩ :=
      (mem_resultCellGroupEntries physical sameWires target output key entry).mp memberGroup
    let leaf := resultRoleLeaf physical sameWires target output index
    have original : wire ∈ leaf.entries.flatMap RuntimeEntry.quantumWires :=
      List.mem_flatMap.mpr ⟨entry, memberLeaf, memberEntry⟩
    rw [Leaf.entry_wires, List.mem_singleton] at original
    exact ⟨index, grouped, original.symm⟩
  · rintro ⟨index, grouped, rfl⟩
    let leaf := resultRoleLeaf physical sameWires target output index
    have member : leaf.wire ∈ leaf.entries.flatMap RuntimeEntry.quantumWires := by
      rw [Leaf.entry_wires]
      exact List.mem_singleton_self _
    obtain ⟨entry, inLeaf, inEntry⟩ := List.mem_flatMap.mp member
    exact List.mem_flatMap.mpr ⟨entry,
      (mem_resultCellGroupEntries physical sameWires target output key entry).mpr
        ⟨index, grouped, inLeaf⟩, inEntry⟩

/-- The group frame selects exactly the original physical systems. -/
lemma resultCellGroupWires_perm
    (distinct : Function.Injective (fun index => (target.bit index).wire)) :
    (resultCellGroupContext physical sameWires target output key).quantumWires.Perm
      ((resultCellIndices output key).toList.map
        (originalGroupWire physical sameWires target)) := by
  let localCtx := resultCellGroupContext physical sameWires target output key
  have noRepeat : localCtx.quantumWires.Nodup :=
    List.Nodup.of_map QuantumWire.identity localCtx.identitiesNodup
  have distinctWires : Function.Injective (originalGroupWire physical sameWires target) := by
    intro first second equality
    exact (resultCellWireEmbedding physical sameWires target distinct).injective
      (ctx.quantumLayout.position_eq_of_identity_eq
        (congrArg QuantumWire.identity equality))
  apply (List.perm_ext_iff_of_nodup noRepeat
    ((Finset.nodup_toList _).map distinctWires)).mpr
  intro wire
  rw [mem_resultGroupWires, List.mem_map]
  simp only [Finset.mem_toList]

/-- The native X arm has exactly one physical gate position for each original group member. -/
lemma resultCellGroup_systemCount
    (distinct : Function.Injective (fun index => (target.bit index).wire)) :
    (resultCellGroupContext physical sameWires target output key).systemCount =
      (resultCellIndices output key).card := by
  have lengths :=
    (resultCellGroupWires_perm physical sameWires target output key distinct).length_eq
  simpa only [RuntimeCtx.systemCount, List.length_map, Finset.length_toList] using lengths

end

end QuantumAlg.EncodedBit.WindowLookup
