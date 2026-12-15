/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group.Layer.Matrix
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group.Layer.Ordering
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group.Layer.Placement
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readouts.Groups.Context
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readouts.Groups.Wires

/-! # Each selected group applies X at exactly its original result positions -/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution Gate.ClassicalMask

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx caller : RuntimeCtx .quantum} {oracles : OracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (target : Word encoding width) (output : Fin width → CWriteRef ctx (.finite 2))
  (key : StorageKey)

private abbrev groupRuntime := resultCellGroupContext physical sameWires target output key

/-- The actual local layer realizes precisely the original ambient group,
independent of ordering. -/
lemma resultCellGroupX_original_product
    (placement : ContextEmbedding (groupRuntime physical sameWires target output key) caller)
    (sameIdentity : placement.physical = Function.Embedding.refl _)
    (original : GroupMember output key ↪ Fin caller.systemCount)
    (inCaller : ∀ i, caller.quantumLayout.wire (original i) =
      originalGroupWire physical sameWires target i.val)
    (environment : oracles.Interpretation) :
    Tree.liftSelectedOperator placement
      ((resultCellGroupX physical sameWires target output key oracles).matrix environment) =
      (((resultCellIndices output key).attach.toList.map original).map
        (XAtQubit (layout := caller.quantumLayout) environment)).reverse.prod := by
  let localPositions : List (Fin (groupRuntime physical sameWires target output key).systemCount) :=
    List.ofFn fun index => index
  have localDistinct : localPositions.Nodup := List.nodup_ofFn.mpr Function.injective_id
  have placeProduct :=
    resultCellGroupX_lift physical sameWires target output key placement environment
  have armAsProduct :
      Tree.liftSelectedOperator placement
          ((resultCellGroupX physical sameWires target output key oracles).matrix environment) =
        ((localPositions.map placement.position).map
          (XAtQubit (layout := caller.quantumLayout) environment)).reverse.prod := by
    rw [placeProduct, List.map_map]
    apply congrArg (fun operators : List (UnitaryOperator caller.register) =>
      operators.reverse.prod)
    apply List.map_congr_left
    intro position _
    simp only [Function.comp_apply]
    unfold XAtQubit
    rw [dite_eq_left ((placement.contextEmbedding_position_dimension position).trans
      (resultCellGroupLocal_qubit physical sameWires target output key position))]
  refine armAsProduct.trans (XAtQubit_prod_perm environment
    (localDistinct.map placement.position.injective) ?_)
  exact resultCellGroup_positions physical sameWires target output key placement sameIdentity
    original inCaller

end

end QuantumAlg.EncodedBit.WindowLookup
