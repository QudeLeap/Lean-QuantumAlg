/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group.Layer
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readouts.Groups.Wires
import all QuantumAlg.Core.Base.UnitaryCircuit.Layer.Size

/-! # Native gate and fixed-syntax accounting for one actual result-cell group -/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (target : Word encoding width) (output : Fin width → CWriteRef ctx (.finite 2))
  (key : StorageKey) (oracles : OracleModel)
  (distinct : Function.Injective (fun index => (target.bit index).wire))

include distinct

/-- The actual complete arm has two structural nodes and two per original selected target. -/
lemma resultCellGroupX_size :
    (resultCellGroupX physical sameWires target output key oracles).size =
      2 * (resultCellIndices output key).card + 2 := by
  rw [resultCellGroupX, UnitaryCircuit.nativeLayer_size]
  simp only [groupXApplications, List.length_map, List.length_ofFn]
  rw [resultCellGroup_systemCount physical sameWires target output key distinct]

/-- Every selected group contributes exactly its original target count to the gate ledger. -/
lemma resultCellGroupX_events :
    (resultCellGroupX physical sameWires target output key oracles).eventCost =
      (resultCellIndices output key).card •
        ResourcePool.singleton (model := .quantum AlgorithmGate.model oracles)
          (.gate .singleQubit) := by
  rw [← UnitaryCircuit.ofList_eventTrace_eq_eventCost, resultCellGroupX_eventTrace,
    resultCellGroup_systemCount physical sameWires target output key distinct,
    ResourcePool.ofList_replicate, ResourcePool.scale]

end

end QuantumAlg.EncodedBit.WindowLookup
