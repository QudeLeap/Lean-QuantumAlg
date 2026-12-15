/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Size
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Size
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Square.Size
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Accumulate.Size

/-! # A width-dependent bound for the placed negative-square child -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

namespace Query.Sparse.SubtractSquare

noncomputable section

open EncodedBit Execution
open Arithmetic.Sparse Horner Accumulate

/-- Forward accumulation includes the restoration following the last digit. -/
def squareForwardSize (params : Parameters) (odd : modulus params % 2 = 1) : Nat :=
  let selected := selectedSize params
  let double := doubledSize params odd
  1 + (1 + width params + (selected + (width params - 1) *
    (1 + (1 + double) + selected))) + (1 + (1 + double))

variable {parameters : Parameters}

private lemma square_forward_size (odd : modulus parameters % 2 = 1) {Rest : Type}
    (rest : BinaryLabelEncoding Rest) (control : EncodedBit rest) :
    (Accumulate.program parameters odd (Accumulate.Square.savedEncoding parameters rest)
      (Accumulate.Square.multiplier parameters rest)
      (Accumulate.Square.outerBit parameters rest control)
      (Accumulate.Square.outer_multiplier_ne parameters rest control)).size =
        squareForwardSize parameters odd :=
  Accumulate.program_size parameters odd (Accumulate.Square.savedEncoding parameters rest)
    (Accumulate.Square.multiplier parameters rest)
    (Accumulate.Square.outerBit parameters rest control)
    (Accumulate.Square.outer_multiplier_ne parameters rest control)

variable {capacity : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (physical : Call.Sparse.Parameters parameters capacity ctx)

/-- The actual child stores both copies, the inverse MAC and all three placements. -/
lemma square_code_size_le : (code (services := services) physical).size ≤
    4 * width parameters + 2 * squareForwardSize parameters physical.odd + 7 := by
  let encodingWidth := (Placement.arithmeticEncoding physical.within ports).width
  let source : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical encodingWidth).toQuantum :=
    Accumulate.Square.program parameters physical.odd (Placement.restEncoding physical.within ports)
      (SubtractSquare.outer physical)
  let placed : Point.Native.SparseClean.Circuit capacity :=
    (Placement.layout physical.within ports).place source
  have sourceSize : source.size ≤
      4 * width parameters + 2 * squareForwardSize parameters physical.odd + 3 :=
    square_size_of_forward parameters physical.odd _ (SubtractSquare.outer physical)
      (squareForwardSize parameters physical.odd) (square_forward_size physical.odd _ _).le
  have placedSize : placed.size = 1 + source.size :=
    FullPlacement.place_size (Placement.layout physical.within ports) source
  calc
    _ = 2 + (SubtractSquare.program physical).size := physical.native_size _
    _ = 2 + (1 + placed.size) :=
      congrArg (fun size : Nat => 2 + size) (Call.Sparse.Parameters.window_size placed)
    _ ≤ _ := by omega

end

end Query.Sparse.SubtractSquare

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
