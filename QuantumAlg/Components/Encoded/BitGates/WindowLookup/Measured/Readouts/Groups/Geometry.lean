/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readouts.Groups
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readout
import all QuantumAlg.Core.Execution.Store.Ext

/-! # Physical wire groups for repeated measurement outputs -/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution

noncomputable section

local instance resultGroupKeyDecidableEq : DecidableEq StorageKey :=
  Classical.decEq StorageKey

variable {ctx : RuntimeCtx .quantum} {width : Nat}

/-- Use the retained output cell recorded by an actual member of this group. -/
def resultCellRepresentative (output : Fin width → CWriteRef ctx (.finite 2))
    (key : {key // key ∈ resultCellKeys output}) : Fin width :=
  Classical.choose (Finset.mem_image.mp key.property)

private lemma resultCellRepresentative_key (output : Fin width → CWriteRef ctx (.finite 2))
    (key : {key // key ∈ resultCellKeys output}) :
    (output (resultCellRepresentative output key)).key = key.val :=
  (Classical.choose_spec (Finset.mem_image.mp key.property)).2

/-- The compiled selector reads the actual original measurement cell. -/
def resultCellRead (output : Fin width → CWriteRef ctx (.finite 2))
    (key : {key // key ∈ resultCellKeys output}) : CInputRef ctx (.finite 2) :=
  .storage (output (resultCellRepresentative output key)).toCStorageRef

/-- Every wire in this group reads the same original cell as its own selector. -/
lemma resultCellRead_eq (output : Fin width → CWriteRef ctx (.finite 2))
    (key : {key // key ∈ resultCellKeys output}) (index : Fin width)
    (member : index ∈ resultCellIndices output key.val) :
    resultCellRead output key = .storage (output index).toCStorageRef := by
  have addresses := (mem_resultCellIndices output key.val index).mp member
  have same := (resultCellRepresentative_key output key).trans addresses.symm
  exact congrArg CInputRef.storage (CStorageRef.storageRef_eq_of_key _ _ same)

variable {Data : Type} {encoding : BinaryLabelEncoding Data}

/-- The actual original output wires embed in the caller without changing their order. -/
def resultCellWireEmbedding (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (target : Word encoding width)
    (distinct : Function.Injective (fun index => (target.bit index).wire)) :
    Fin width ↪ Fin ctx.systemCount :=
  ⟨fun index => resultWire physical sameWires (target.bit index),
    (positionsOfEqualWires physical.toQuantum ctx.quantumLayout sameWires).injective.comp
      distinct⟩

/-- Two different retained cells give disjoint physical target positions. -/
lemma resultCellWireGroups_disjoint (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (target : Word encoding width)
    (distinct : Function.Injective (fun index => (target.bit index).wire))
    (output : Fin width → CWriteRef ctx (.finite 2)) {first second : StorageKey}
    (different : first ≠ second) :
    Disjoint ((resultCellIndices output first).map (resultCellWireEmbedding physical sameWires
      target distinct))
      ((resultCellIndices output second).map (resultCellWireEmbedding physical sameWires
        target distinct)) :=
  (Finset.disjoint_map _).mpr (resultCellIndices_disjoint output different)

end

end QuantumAlg.EncodedBit.WindowLookup
