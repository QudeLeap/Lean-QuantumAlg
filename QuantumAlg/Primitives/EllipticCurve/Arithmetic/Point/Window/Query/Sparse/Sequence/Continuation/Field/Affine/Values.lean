/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Reference
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Selection

/-!
# The original finite lookup row index

This is the original top/address lookup index as a mathematical Nat value.
It retains the same complete selector and address; it is neither a point
condition nor a circuit, state, execution law or caller certificate.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs

noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup

/-- The same original selector's complete top/address index, as an actual numerical value. -/
def fieldSelectedRowIndex (capacity : Nat) (stream : Fin 2) (width : Nat)
    (bounded : Nat.le width 15) (initial : Raw capacity) : Nat :=
  (RuntimeTable.index
    (selectorCoordinates (selector capacity stream width bounded) initial).1
    (selectorCoordinates (selector capacity stream width bounded) initial).2).val

/-- The compiled numerical index is definitionally the original complete lookup expression. -/
lemma fieldSelectedRowIndex_formula (capacity : Nat) (stream : Fin 2) (width : Nat)
    (bounded : Nat.le width 15) (initial : Raw capacity) :
    fieldSelectedRowIndex capacity stream width bounded initial =
      (RuntimeTable.index
        (selectorCoordinates (selector capacity stream width bounded) initial).1
        (selectorCoordinates (selector capacity stream width bounded) initial).2).val := rfl

/-- The two actual finite coordinate words interpreted at the same mathematical modulus. -/
def fieldWordCoordinates (modulus capacity : Nat)
    (input numerator : Fin (Nat.pow 2 capacity)) : ZMod modulus × ZMod modulus :=
  ((input.val : ZMod modulus), (numerator.val : ZMod modulus))

/-- The finite coordinate interpretation is exactly the original two Nat casts. -/
lemma fieldWordCoordinates_formula (modulus capacity : Nat)
    (input numerator : Fin (Nat.pow 2 capacity)) :
    fieldWordCoordinates modulus capacity input numerator =
      ((input.val : ZMod modulus), (numerator.val : ZMod modulus)) := rfl

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
