/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.GateSpec
import all QuantumAlg.Components.Encoded.BitGates.Parallel
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.NativeMask
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readout
import all QuantumAlg.Components.Encoded.BitGates.Word.ConstantXor
import all QuantumAlg.Components.Gates.SingleQubit.Product
import all QuantumAlg.Core.Base.Gate.Unitary.Reindex
import all QuantumAlg.Core.Base.UnitaryCircuit
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import Mathlib.Data.List.FinRange

/-! # The full physical matrix of correction by the measured word -/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution Gate.ClassicalMask

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel}

private lemma word_x_role_matrix (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : Word encoding width) (environment : oracles.Interpretation)
    (indices : List (Fin width)) :
    UnitaryOperator.reindex (R := physical.toQuantum.register) (S := ctx.quantumLayout.register)
        (basisOfEqualWires physical.toQuantum ctx.quantumLayout sameWires)
        ((GateSpec.programList physical oracles
          (indices.map fun index => GateSpec.x (word.bit index))).matrix environment) =
      (indices.map fun index => (Gate.singleQubitAt ctx.quantumLayout oracles Gate.XOp
        (resultWire physical sameWires (word.bit index))
        (resultWire_qubit physical sameWires (word.bit index))).matrix environment).foldr
          (fun operation accumulated => accumulated * operation) 1 := by
  induction indices with
  | nil => exact UnitaryOperator.unitaryOperator_reindex_one _
  | cons index indices ih =>
      simp only [List.map_cons, GateSpec.programList, UnitaryCircuit.seq_matrix, List.foldr_cons]
      rw [UnitaryOperator.unitaryOperator_reindex_mul, ih]
      congr 1
      exact native_matrix_equalWires physical.toQuantum ctx.quantumLayout
        sameWires oracles Gate.XOp (word.bit index).wire rfl environment

private lemma wordXProgram_resultConstant_maskedProduct (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : Word encoding width) (distinct : Function.Injective fun i => (word.bit i).wire)
    (value : CShape.Value (.bits width)) (environment : oracles.Interpretation) :
    (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
      (wordXProgram physical oracles word distinct (resultConstant value))).matrix environment =
        Gate.maskedProduct ctx.quantumLayout oracles Gate.XOp
          (fun index => resultWire physical sameWires (word.bit index))
          (fun index => resultWire_qubit physical sameWires (word.bit index))
          (fun index => (value.bitGet index).toBool) environment := by
  rw [unitaryOfEqualWires_matrix, wordXProgram, GateSpec.parallelProgramList_matrix]
  change UnitaryOperator.reindex
    (R := physical.toQuantum.register) (S := ctx.quantumLayout.register)
    (basisOfEqualWires physical.toQuantum ctx.quantumLayout sameWires)
    ((GateSpec.programList physical oracles ((Word.constantOneIndices (resultConstant value)).map
      fun index => GateSpec.x (word.bit index))).matrix environment) = _
  rw [word_x_role_matrix physical sameWires word environment]
  unfold Word.constantOneIndices Gate.maskedProduct
  rw [filtered_native_product]
  have indices : (List.finRange width).map (fun index => index) = List.finRange width :=
    List.map_id _
  simp only [resultConstant_testBit, List.ofFn_eq_map, indices]

end

end QuantumAlg.EncodedBit.WindowLookup
