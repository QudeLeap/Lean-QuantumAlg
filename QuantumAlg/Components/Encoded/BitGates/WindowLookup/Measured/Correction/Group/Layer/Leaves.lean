/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group.Layer.Placement
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readouts.Groups.Context
import all QuantumAlg.Components.Gates.ClassicalMask.Operator.Partition

/-! # Original physical leaves of an actual outcome group -/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution Gate.ClassicalMask

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx caller : RuntimeCtx .quantum}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (target : Word encoding width) (output : Fin width → CWriteRef ctx (.finite 2))
  (key : StorageKey)

private abbrev memberLeaf (index : GroupMember output key) : Leaf :=
  resultRoleLeaf physical sameWires target output index.val

private def groupLeaves : List Leaf :=
  (resultCellIndices output key).attach.toList.map (memberLeaf physical sameWires target output key)

private lemma memberLeaf_in_group (index : GroupMember output key) :
    (memberLeaf physical sameWires target output key index).entries ⊆
      (resultCellGroupContext physical sameWires target output key).entries := by
  intro entry member
  exact (mem_resultCellGroupEntries physical sameWires target output key entry).mpr
    ⟨index.val, index.property, member⟩

variable (present : ∀ index : GroupMember output key,
  (memberLeaf physical sameWires target output key index).entries ⊆ caller.entries)

private def resultCellGroupOriginalPositions
    (distinct : Function.Injective (fun index => (target.bit index).wire)) :
    GroupMember output key ↪ Fin caller.systemCount where
  toFun index := Leaf.placedPosition (memberLeaf physical sameWires target output key index)
    (present index)
  inj' := by
    intro first second equal
    have firstWire := Leaf.placedPosition_wire
      (memberLeaf physical sameWires target output key first) (present first)
    have secondWire := Leaf.placedPosition_wire
      (memberLeaf physical sameWires target output key second) (present second)
    change Leaf.placedPosition (memberLeaf physical sameWires target output key first)
        (present first) =
      Leaf.placedPosition (memberLeaf physical sameWires target output key second)
        (present second) at equal
    rw [equal] at firstWire
    have wires := firstWire.symm.trans secondWire
    apply Subtype.ext
    apply (resultCellWireEmbedding physical sameWires target distinct).injective
    exact ctx.quantumLayout.position_eq_of_identity_eq (congrArg QuantumWire.identity wires)

private lemma resultCellGroupOriginalPositions_wire
    (distinct : Function.Injective (fun index => (target.bit index).wire))
    (index : GroupMember output key) :
    caller.quantumLayout.wire
        (resultCellGroupOriginalPositions physical sameWires target output key
          present distinct index)
      = originalGroupWire physical sameWires target index.val :=
  Leaf.placedPosition_wire _ (present index)

include present in
private lemma groupLeaves_present :
    ∀ leaf ∈ groupLeaves physical sameWires target output key, leaf.entries ⊆ caller.entries := by
  intro leaf belongs
  obtain ⟨index, _, rfl⟩ := List.mem_map.mp belongs
  exact present index

end

end QuantumAlg.EncodedBit.WindowLookup
