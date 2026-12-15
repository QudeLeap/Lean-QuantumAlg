/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readouts.Groups.Context
import all QuantumAlg.Components.Gates.ClassicalMask.Outcome.Role.Partition

/-! # Disjoint live contexts for distinct measurement result cells -/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution Gate.ClassicalMask

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (target : Word encoding width)
  (distinct : Function.Injective (fun index => (target.bit index).wire))
  (output : Fin width → CWriteRef ctx (.finite 2))

private abbrev roleAt (index : Fin width) :=
  resultRoleLeaf physical sameWires target output index

include distinct in
private lemma actual_leaf_disjoint {first second : StorageKey} (different : first ≠ second)
    (i j : Fin width) (holdI : i ∈ resultCellIndices output first)
    (holdJ : j ∈ resultCellIndices output second) :
    List.Disjoint
      ((roleAt physical sameWires target output i).entries.map RuntimeEntry.key)
      ((roleAt physical sameWires target output j).entries.map RuntimeEntry.key) := by
  let wires := resultCellWireEmbedding physical sameWires target distinct
  let qubits := fun index => resultWire_qubit physical sameWires (target.bit index)
  have addressI := (mem_resultCellIndices output first i).mp holdI
  have addressJ := (mem_resultCellIndices output second j).mp holdJ
  apply List.disjoint_left.mpr
  intro key takenI takenJ
  simp only [Leaf.entry_keys, List.mem_cons, List.not_mem_nil, or_false] at takenI takenJ
  rcases takenI with inputI | markerI
  · rcases takenJ with inputJ | markerJ
    · have same : (output i).key = (output j).key := inputI.symm.trans inputJ
      exact different (addressI.symm.trans (same.trans addressJ))
    · exact roleLeafOfForm_cell_marker_disjoint .outcome wires qubits output i j
        (inputI.symm.trans markerJ)
  · rcases takenJ with inputJ | markerJ
    · exact roleLeafOfForm_cell_marker_disjoint .outcome wires qubits output j i
        (inputJ.symm.trans markerI)
    · have positions := roleLeafOfForm_marker_injective .outcome wires qubits output
        (markerI.symm.trans markerJ)
      subst j
      exact different (addressI.symm.trans addressJ)

private lemma result_group_identity_has_position (key : StorageKey) (identity : Nat)
    (present :
      identity ∈ (resultCellGroupContext physical sameWires target output key).physicalIdx) :
    ∃ index ∈ resultCellIndices output key,
      (ctx.quantumLayout.wire (resultWire physical sameWires (target.bit index))).identity
        = identity := by
  change identity ∈ ((resultCellGroupEntries physical sameWires target output key).flatMap
    RuntimeEntry.quantumWires).map QuantumWire.identity at present
  obtain ⟨wire, inGroup, same⟩ := List.mem_map.mp present
  obtain ⟨entry, included, inWires⟩ := List.mem_flatMap.mp inGroup
  obtain ⟨index, grouped, inLeaf⟩ :=
    (mem_resultCellGroupEntries physical sameWires target output key entry).mp included
  have leafWire : wire ∈
      (roleAt physical sameWires target output index).entries.flatMap RuntimeEntry.quantumWires :=
    List.mem_flatMap.mpr ⟨entry, inLeaf, inWires⟩
  rw [Leaf.entry_wires, List.mem_singleton] at leafWire
  exact ⟨index, grouped, (congrArg QuantumWire.identity leafWire).symm.trans same⟩

include distinct in
/-- Different actual selector cells can execute their fixed native groups in parallel. -/
lemma resultCellGroupContext_storageDisjoint {first second : StorageKey}
    (different : first ≠ second) :
    RuntimeCtx.StorageDisjoint (resultCellGroupContext physical sameWires target output first)
      (resultCellGroupContext physical sameWires target output second) := by
  apply (RuntimeCtx.storageDisjoint_iff_listDisjoint _ _).mpr
  constructor
  · apply List.disjoint_left.mpr
    intro key firstKey secondKey
    change key ∈ (resultCellGroupEntries physical sameWires target output first).map
      RuntimeEntry.key at firstKey
    change key ∈ (resultCellGroupEntries physical sameWires target output second).map
      RuntimeEntry.key at secondKey
    obtain ⟨entryI, inFirstGroup, byI⟩ := List.mem_map.mp firstKey
    obtain ⟨entryJ, inSecondGroup, byJ⟩ := List.mem_map.mp secondKey
    obtain ⟨i, selectedI, inLeafI⟩ :=
      (mem_resultCellGroupEntries physical sameWires target output first entryI).mp inFirstGroup
    obtain ⟨j, selectedJ, inLeafJ⟩ :=
      (mem_resultCellGroupEntries physical sameWires target output second entryJ).mp inSecondGroup
    exact List.disjoint_left.mp
      (actual_leaf_disjoint physical sameWires target distinct output different i j selectedI
        selectedJ) (List.mem_map.mpr ⟨entryI, inLeafI, byI⟩)
      (List.mem_map.mpr ⟨entryJ, inLeafJ, byJ⟩)
  · apply List.disjoint_left.mpr
    intro identity firstWire secondWire
    obtain ⟨i, selectedI, sameI⟩ :=
      result_group_identity_has_position physical sameWires target output first identity firstWire
    obtain ⟨j, selectedJ, sameJ⟩ :=
      result_group_identity_has_position physical sameWires target output second identity secondWire
    have positions := ctx.quantumLayout.position_eq_of_identity_eq (sameI.trans sameJ.symm)
    have indices := (resultCellWireEmbedding physical sameWires target distinct).injective positions
    subst j
    exact different (((mem_resultCellIndices output first i).mp selectedI).symm.trans
      ((mem_resultCellIndices output second i).mp selectedJ))

end

end QuantumAlg.EncodedBit.WindowLookup
