/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group.Decision
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group.Layer
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group.Layer.Ambient
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group.Layer.Placement
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group.Parallel
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readouts.Groups.Context
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readouts.Groups.Wires
import all QuantumAlg.Components.Gates.ClassicalMask.Operator.Transport

/-! # A placed group reads the same original cell for every original member -/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution Gate.ClassicalMask

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx caller : RuntimeCtx .quantum} {oracles : OracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (target : Word encoding width) (output : Fin width → CWriteRef ctx (.finite 2))
  (key : {key // key ∈ resultCellKeys output})

private abbrev groupRuntime := resultCellGroupContext physical sameWires target output key.val

/-- The interpreted leaf reads the original cell and applies precisely the original group's Xs. -/
lemma resultCellGroup_selected_product
    (placement : ContextEmbedding (groupRuntime physical sameWires target output key) caller)
    (sameKeys : placement.keys = Function.Embedding.refl _)
    (sameIdentity : placement.physical = Function.Embedding.refl _)
    (selector : CStorageRef caller (.finite 2)) (keyMatch : selector.key = key.val)
    (original : GroupMember output key.val ↪ Fin caller.systemCount)
    (inCaller : ∀ i, caller.quantumLayout.wire (original i) =
      originalGroupWire physical sameWires target i.val)
    (environment : oracles.Interpretation) (store : Store caller) :
    Tree.liftSelectedOperator placement
      ((ResultGroupTree.group (resultCellGroupLocalInput physical sameWires target output key)
        (resultCellGroupX physical sameWires target output key.val oracles)
        (resultCellGroupX_unitDepth physical sameWires target output key.val oracles)).operator
          environment (placement.store store).1) =
      if decide ((store.read (.storage selector)).toFin = 1) then
        (((resultCellIndices output key.val).attach.toList.map original).map
          (XAtQubit (layout := caller.quantumLayout) environment)).reverse.prod
      else 1 := by
  have sameRead := resultCellGroupLocalInput_read physical sameWires target output key
    placement sameKeys selector keyMatch store
  unfold ResultGroupTree.operator
  rw [sameRead]
  split_ifs
  · exact resultCellGroupX_original_product physical sameWires target output key.val placement
      sameIdentity original inCaller environment
  · change Tree.liftSelectedOperator placement 1 = 1
    exact Tree.liftSelectedOperator_one placement

end

end QuantumAlg.EncodedBit.WindowLookup
