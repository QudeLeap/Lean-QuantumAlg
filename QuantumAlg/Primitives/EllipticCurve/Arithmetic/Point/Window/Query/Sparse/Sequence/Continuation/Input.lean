/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Labels

/-!
# Original numerical input values for the actual continuation

The record contains only the two original complete words, their original
control/work/address values and canonical field bounds. It contains no
quantum state, program, operator, execution equality or correctness witness.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse

/-- Original independent numerical values at the third-query continuation boundary. -/
structure CanonicalInput (params : Arithmetic.Sparse.Parameters) (capacity : Nat) where
  input : Fin (2 ^ capacity)
  numerator : Fin (2 ^ capacity)
  control : Bool
  work : Bool
  address : Address
  inputBound : input.val < Arithmetic.Sparse.modulus params
  numeratorBound : numerator.val < Arithmetic.Sparse.modulus params

end Query.Sparse
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
