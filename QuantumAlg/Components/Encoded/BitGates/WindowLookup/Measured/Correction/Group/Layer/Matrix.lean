/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group.Layer
import all QuantumAlg.Components.Gates.ClassicalMask.Operator.Transport
import all QuantumAlg.Components.Gates.Construction
import all QuantumAlg.Components.Gates.SingleQubit.Embedding

/-! # The actual group's native X operator after original wire placement -/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution Gate.ClassicalMask

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (target : Word encoding width) (output : Fin width → CWriteRef ctx (.finite 2))
  (key : StorageKey)

private abbrev localGroup := resultCellGroupContext physical sameWires target output key

/-- The complete X layer retains the actual ordered product of its physical gate positions. -/
lemma resultCellGroupX_matrix (environment : oracles.Interpretation) :
    (resultCellGroupX physical sameWires target output key oracles).matrix environment =
      ((List.ofFn (fun index => index)).map (fun position =>
        (Gate.singleQubitAt (localGroup physical sameWires target output key).quantumLayout
          oracles Gate.XOp position
          (resultCellGroupLocal_qubit physical sameWires target output key position)).matrix
            environment)).reverse.prod := by
  rw [resultCellGroupX, UnitaryCircuit.nativeLayer_matrix, groupXApplications, List.map_map]
  simp only [Function.comp_def, groupXAt, Gate.singleQubitAt]

private lemma lift_unitary_product {localCtx caller : RuntimeCtx .quantum}
    (placement : ContextEmbedding localCtx caller)
    (operators : List (UnitaryOperator localCtx.register)) :
    Tree.liftSelectedOperator placement operators.prod =
      (operators.map (Tree.liftSelectedOperator placement)).prod := by
  induction operators with
  | nil =>
      exact Tree.liftSelectedOperator_one placement
  | cons first rest ih =>
      simp only [List.prod_cons, List.map_cons]
      rw [Tree.liftSelectedOperator_mul, ih]

/-- The original group contributes the same native gates on its embedded ambient positions. -/
lemma resultCellGroupX_lift {caller : RuntimeCtx .quantum}
    (placement : ContextEmbedding (localGroup physical sameWires target output key) caller)
    (environment : oracles.Interpretation) :
    Tree.liftSelectedOperator placement
      ((resultCellGroupX physical sameWires target output key oracles).matrix environment) =
      ((List.ofFn (fun index => index)).map (fun position =>
        (Gate.singleQubitAt caller.quantumLayout oracles Gate.XOp (placement.position position)
          ((placement.contextEmbedding_position_dimension position).trans
            (resultCellGroupLocal_qubit physical sameWires target output key position))).matrix
              environment)).reverse.prod := by
  rw [resultCellGroupX_matrix, lift_unitary_product, List.map_reverse, List.map_map]
  apply congrArg (fun operators : List (UnitaryOperator caller.register) => operators.reverse.prod)
  apply List.map_congr_left
  intro position _
  exact Gate.singleQubitAt_contextEmbedding_matrix placement oracles Gate.XOp position
    (resultCellGroupLocal_qubit physical sameWires target output key position) environment

end

end QuantumAlg.EncodedBit.WindowLookup
