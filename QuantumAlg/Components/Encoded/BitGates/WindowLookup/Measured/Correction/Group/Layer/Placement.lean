/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readouts.Groups.Wires
import all QuantumAlg.Core.Execution.Context.Embedding.Selection

/-! # The original physical destinations of all placed shared-cell corrections -/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx caller : RuntimeCtx .quantum}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (target : Word encoding width) (output : Fin width → CWriteRef ctx (.finite 2))
  (key : StorageKey)

private abbrev localGroup := resultCellGroupContext physical sameWires target output key

private abbrev GroupMember := {index : Fin width // index ∈ resultCellIndices output key}

/-- Moving a group to its ambient layout includes exactly the original result wire positions. -/
lemma resultCellGroup_positions
    (placement : ContextEmbedding (localGroup physical sameWires target output key) caller)
    (sameIdentity : placement.physical = Function.Embedding.refl _)
    (original : GroupMember output key ↪ Fin caller.systemCount)
    (inCaller : ∀ i, caller.quantumLayout.wire (original i) =
      originalGroupWire physical sameWires target i.val) :
    ((List.ofFn fun i : Fin (localGroup physical sameWires target output key).systemCount =>
      i).map placement.position).Perm ((resultCellIndices output key).attach.toList.map original) :=
      by
  let group := localGroup physical sameWires target output key
  have located (localIndex : Fin group.systemCount) :
      caller.quantumLayout.wire (placement.position localIndex) =
        group.quantumLayout.wire localIndex := by
    have placed := placement.contextEmbedding_position_wire localIndex
    rw [sameIdentity] at placed
    exact placed
  have localPresent (localIndex : Fin group.systemCount) :
      group.quantumLayout.wire localIndex ∈ group.quantumWires := by
    rw [← RuntimeCtx.quantumLayout_wires]
    exact List.mem_ofFn.mpr ⟨localIndex, rfl⟩
  have nodupLocal : (List.ofFn (fun i : Fin group.systemCount => i)).Nodup :=
    List.nodup_ofFn.mpr Function.injective_id
  apply (List.perm_ext_iff_of_nodup (nodupLocal.map placement.position.injective)
    ((Finset.nodup_toList _).map original.injective)).mpr
  intro pos
  constructor
  · intro present
    obtain ⟨localIndex, _, placed⟩ := List.mem_map.mp present
    obtain ⟨index, member, originalWire⟩ :=
      (mem_resultGroupWires physical sameWires target output key _).mp (localPresent localIndex)
    let memberIndex : GroupMember output key := ⟨index, member⟩
    have sameWire := (inCaller memberIndex).trans (originalWire.trans (located localIndex).symm)
    have samePosition := caller.quantumLayout.position_eq_of_identity_eq
      (congrArg QuantumWire.identity sameWire)
    exact List.mem_map.mpr ⟨memberIndex, Finset.mem_toList.mpr (Finset.mem_attach _ _),
      samePosition.trans placed⟩
  · intro present
    obtain ⟨index, _, placed⟩ := List.mem_map.mp present
    have originalWire :=
      (mem_resultGroupWires physical sameWires target output key
        (originalGroupWire physical sameWires target index.val)).mpr
          ⟨index.val, index.property, rfl⟩
    change _ ∈ group.quantumWires at originalWire
    rw [← RuntimeCtx.quantumLayout_wires, QuantumLayout.wires, List.mem_ofFn] at originalWire
    obtain ⟨localIndex, same⟩ := originalWire
    have sameWire := (located localIndex).trans (same.trans (inCaller index).symm)
    have samePosition := caller.quantumLayout.position_eq_of_identity_eq
      (congrArg QuantumWire.identity sameWire)
    exact List.mem_map.mpr ⟨localIndex, List.mem_ofFn.mpr ⟨localIndex, rfl⟩,
      samePosition.trans placed⟩

end

end QuantumAlg.EncodedBit.WindowLookup
