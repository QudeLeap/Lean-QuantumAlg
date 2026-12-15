/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Gates.SingleQubit.Product
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.NativeMask

/-! # The actual parallel word-X program as a complete physical matrix product -/

namespace QuantumAlg.EncodedBit.WindowLookup

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}

private lemma wordX_list_product (physical : QubitLayout encoding.width)
    (word : Word encoding width) (oracles : OracleModel)
    (environment : oracles.Interpretation) (indices : List (Fin width)) :
    (GateSpec.programList physical oracles
      (indices.map fun index => GateSpec.x (word.bit index))).matrix environment =
      (indices.map fun index =>
        (Gate.singleQubitAt physical.toQuantum oracles Gate.XOp
          (word.bit index).wire rfl).matrix environment).foldr
            (fun operation accumulated => accumulated * operation) 1 := by
  induction indices with
  | nil => rfl
  | cons index indices ih =>
      simp only [List.map_cons, GateSpec.programList, UnitaryCircuit.seq_matrix, List.foldr_cons]
      rw [ih]
      rfl

/-- The original native parallel word has the exact X product on its actual target wires. -/
lemma wordXProgram_maskedProduct (physical : QubitLayout encoding.width)
    (word : Word encoding width)
    (distinct : Function.Injective (fun index => (word.bit index).wire))
    (oracles : OracleModel) (environment : oracles.Interpretation) (constant : Fin (2 ^ width)) :
    (wordXProgram physical oracles word distinct constant).matrix environment =
      Gate.maskedProduct physical.toQuantum oracles Gate.XOp (fun index => (word.bit index).wire)
        (fun _ => rfl) (fun index => constant.val.testBit index.val) environment := by
  rw [wordXProgram, GateSpec.parallelProgramList_matrix]
  dsimp only [Word.xorConstantGates]
  rw [wordX_list_product]
  unfold Word.constantOneIndices Gate.maskedProduct
  rw [filtered_native_product]
  simp only [List.map_ofFn, Function.comp_def]

end

end QuantumAlg.EncodedBit.WindowLookup
