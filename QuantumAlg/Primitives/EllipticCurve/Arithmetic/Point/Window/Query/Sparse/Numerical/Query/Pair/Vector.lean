/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Reference
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Record.Inputs

/-! # Actual encoded query vectors and their unchanged two-query paid scaling -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section

/-- The complete actual encoded label with its original layout and arbitrary Reference. -/
def input_query_vector {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (source : Query.Sparse.Inputs capacity ctx) (Reference : Register)
    (reference : Reference.Index) (raw : Raw capacity) :
    HilbertVector (ctx.register.prod Reference) :=
  encodedReferenceVector (Data := Raw capacity) (encoding := encoding capacity) (ctx := ctx)
    (QubitLayout.canonical _) source.sameWires raw (Reference := Reference) reference

/-- Two original paid amplitudes multiply the same complete actual encoded vector. -/
def input_pair_scaled_vector {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (source : Query.Sparse.Inputs capacity ctx) (Reference : Register)
    (reference : Reference.Index) (raw : Raw capacity) :
    HilbertVector (ctx.register.prod Reference) :=
  ((NormalizedVector.invSqrt2 : ℂ) ^ capacity *
      (NormalizedVector.invSqrt2 : ℂ) ^ capacity) •
    input_query_vector source Reference reference raw

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
