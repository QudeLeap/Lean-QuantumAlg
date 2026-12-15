/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group.Layer.Ordering
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group.Tree.Native
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.RoleMatrix
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readouts.Groups.Indices
import all QuantumAlg.Components.Gates.SingleQubit.Product

/-! # The fixed shared-cell correction realizes the original packed-mask operator -/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution

noncomputable section

private lemma reversed_product_eq_fold {M : Type} [Monoid M] (factors : List M) :
    factors.reverse.prod = factors.foldr (fun factor rest => rest * factor) 1 := by
  induction factors with
  | nil => rfl
  | cons first rest previous =>
      simp only [List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil,
        List.foldr_cons, mul_one, previous]

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (target : Word encoding width) (output : Fin width → CWriteRef ctx (.finite 2))
  (distinct : Function.Injective (fun index => (target.bit index).wire))
  (environment : oracles.Interpretation)

private def originalCellFactor (store : Store ctx) (index : Fin width) :
    UnitaryOperator ctx.register :=
  if decide ((store.read (.storage (output index).toCStorageRef)).toFin = 1) then
    (Gate.singleQubitAt ctx.quantumLayout oracles Gate.XOp
      (resultWire physical sameWires (target.bit index))
      (resultWire_qubit physical sameWires (target.bit index))).matrix environment
  else 1

include distinct in
private lemma originalCellFactor_commute (store : Store ctx)
    {first second : Fin width} (apart : first ≠ second) :
    Commute (originalCellFactor physical sameWires target output environment store first)
      (originalCellFactor physical sameWires target output environment store second) := by
  unfold originalCellFactor
  split_ifs
  · let positions := resultCellWireEmbedding physical sameWires target distinct
    have separate : positions first ≠ positions second := fun same =>
      apart (positions.injective same)
    have commute := XAtQubit_commute (layout := ctx.quantumLayout) environment separate
    change Commute
      (XAtQubit (layout := ctx.quantumLayout) environment
        (resultWire physical sameWires (target.bit first)))
      (XAtQubit (layout := ctx.quantumLayout) environment
        (resultWire physical sameWires (target.bit second))) at commute
    simpa only [XAtQubit,
      dite_eq_left (resultWire_qubit physical sameWires (target.bit first)),
      dite_eq_left (resultWire_qubit physical sameWires (target.bit second))] using commute
  · exact Commute.one_right _
  · exact Commute.one_left _
  · exact Commute.one_left _

/-- The complete correction applies the native Xs of the original actual result values. -/
lemma resultGroupedOperator_eq_maskedProduct (store : Store ctx) :
    resultGroupedOperator physical sameWires target output distinct environment store =
      Gate.maskedProduct ctx.quantumLayout oracles Gate.XOp
        (fun index => resultWire physical sameWires (target.bit index))
        (fun index => resultWire_qubit physical sameWires (target.bit index))
        (fun index => decide ((store.read (.storage (output index).toCStorageRef)).toFin = 1))
        environment := by
  let factors := originalCellFactor physical sameWires target output environment store
  let groups := groupedIndices output (resultCellGroupKeys output)
  have order : groups.Perm (List.finRange width) := resultCellGroupIndices_perm output
  have simple : (groups.reverse.map factors).Pairwise Commute := by
    apply List.pairwise_map.mpr
    exact (List.nodup_reverse.mpr (order.nodup_iff.mpr (List.nodup_finRange width))).imp
      (originalCellFactor_commute physical sameWires target output distinct environment store)
  have reordered := (groups.reverse_perm.trans order).trans (List.finRange width).reverse_perm.symm
  have same := (reordered.map factors).prod_eq' simple
  rw [resultGroupedOperator_physical, Gate.maskedProduct, List.ofFn_eq_map]
  change (groups.map factors).foldr (fun operation accumulated => accumulated * operation) 1 =
    ((List.finRange width).map factors).foldr
      (fun operation accumulated => accumulated * operation) 1
  rw [← reversed_product_eq_fold, ← reversed_product_eq_fold, ← List.map_reverse,
    ← List.map_reverse]
  exact same

/-- The actual paid mask already reflects the same cells, including repeated output labels. -/
lemma resultGroupedOperator_eq_packed (mask : CWriteRef ctx (.bits width)) (store : Store ctx) :
    let packed := store.applyOp (resultPackOp output mask)
    resultGroupedOperator physical sameWires target output distinct environment packed =
      (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
        (wordXProgram physical oracles target distinct
          (resultConstant (packed.read (.storage mask.toCStorageRef))))).matrix environment := by
  dsimp only
  rw [resultGroupedOperator_eq_maskedProduct, wordXProgram_resultConstant_maskedProduct]
  congr 1
  funext index
  exact (resultPackOp_bit output mask store index).symm

end

end QuantumAlg.EncodedBit.WindowLookup
