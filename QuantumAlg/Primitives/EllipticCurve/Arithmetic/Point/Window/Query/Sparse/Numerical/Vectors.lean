/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Kets.Amplitude
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Density
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Labels
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Seed

/-! # Actual sparse numerical vectors -/

/-! # Independent predicted complete numerical vector, with the exact three measured amplitudes. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Query.Sparse
open Execution ClassicalAlgorithms.EllipticCurve
noncomputable section

def predictedNumericalVector {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (curve : CurveSpec capacity) (first selectedPoint : AffinePoint curve.curve)
    (flags : Frame.Controls) (address : Address)
    {Reference : Register} (reference : Reference.Index) :
    HilbertVector (ctx.register.prod Reference) :=
  NormalizedVector.rootThreeFactorsAmplitude capacity •
    windowReferenceVector physical
      (numericalDifference physical curve first selectedPoint flags address) reference

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Query.Sparse

/-! # Independent complete inactive numerical labels and their exact three-reset amplitudes. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Query.Sparse
open Execution
noncomputable section

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)

def predictedInactiveNumericalVector {Reference : Register} (reference : Reference.Index) :
    HilbertVector (ctx.register.prod Reference) :=
  NormalizedVector.rootThreeFactorsAmplitude capacity • windowReferenceVector physical
    (inactiveNumericalLabel physical input numerator flags address) reference

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Query.Sparse
