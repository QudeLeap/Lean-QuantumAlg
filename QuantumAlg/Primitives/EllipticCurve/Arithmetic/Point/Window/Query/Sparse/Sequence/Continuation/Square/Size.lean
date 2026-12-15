/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.GateModel.Algorithm.Adjoint.Size
import all QuantumAlg.Components.Encoded.BitGates.GateSpec.Size
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Square.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Accumulate.Size

/-! # A syntax allowance for the actual negative-square child -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

namespace Query.Sparse.SubtractSquare

noncomputable section

open EncodedBit Execution
open Arithmetic.Sparse Horner Accumulate

private lemma square_copy_length (params : Parameters) {Rest : Type}
    (rest : BinaryLabelEncoding Rest) :
    (Accumulate.Square.copyGates params rest).length = width params :=
  Word.xorIntoGates_length _ _ _

private lemma square_copy_size (params : Parameters) {Rest : Type}
    (rest : BinaryLabelEncoding Rest) :
    (Accumulate.Square.copyProgram params rest).size = 2 * width params + 1 :=
  (GateSpec.gateSpec_programList_size (QubitLayout.canonical _) .empty
    (Accumulate.Square.copyGates params rest)).trans
    (congrArg (fun count : Nat => 2 * count + 1) (square_copy_length params rest))

private lemma square_uncopy_size (params : Parameters) {Rest : Type}
    (rest : BinaryLabelEncoding Rest) :
    (Accumulate.Square.uncopyProgram params rest).size = 2 * width params + 1 := by
  have length : (Accumulate.Square.uncopyGates params rest).length = width params :=
    List.length_reverse.trans (square_copy_length params rest)
  exact (GateSpec.gateSpec_programList_size (QubitLayout.canonical _) .empty
    (Accumulate.Square.uncopyGates params rest)).trans
    (congrArg (fun count : Nat => 2 * count + 1) length)

private lemma copied_adjoint_size_le {count : Nat} {layout : QuantumLayout count}
    (copy forward uncopy : UnitaryCircuit AlgorithmGate.model .empty layout) (width limit : Nat)
    (copySize : copy.size = 2 * width + 1) (uncopySize : uncopy.size = 2 * width + 1)
    (forwardSize : forward.size ≤ limit) :
    (copy.seq ((forward.dagger (AlgorithmGate.oracleFreeAdjoints .empty)).seq uncopy)).size ≤
      4 * width + 2 * limit + 3 := by
  rw [UnitaryCircuit.unitaryCircuit_seq_size, UnitaryCircuit.unitaryCircuit_seq_size]
  have inverse := AlgorithmGate.oracleFreeAdjoints_size_le .empty forward
  omega

lemma square_size_of_forward (params : Parameters) (odd : modulus params % 2 = 1)
    {Rest : Type} (rest : BinaryLabelEncoding Rest) (control : EncodedBit rest) (limit : Nat)
    (actualForward : (Accumulate.program params odd (Accumulate.Square.savedEncoding params rest)
      (Accumulate.Square.multiplier params rest) (Accumulate.Square.outerBit params rest control)
      (Accumulate.Square.outer_multiplier_ne params rest control)).size ≤ limit) :
    (Accumulate.Square.program params odd rest control).size ≤
      4 * width params + 2 * limit + 3 :=
  copied_adjoint_size_le (Accumulate.Square.copyProgram params rest)
    (Accumulate.program params odd (Accumulate.Square.savedEncoding params rest)
      (Accumulate.Square.multiplier params rest) (Accumulate.Square.outerBit params rest control)
      (Accumulate.Square.outer_multiplier_ne params rest control))
    (Accumulate.Square.uncopyProgram params rest) (width params) limit
    (square_copy_size params rest) (square_uncopy_size params rest) actualForward

end

end Query.Sparse.SubtractSquare

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
