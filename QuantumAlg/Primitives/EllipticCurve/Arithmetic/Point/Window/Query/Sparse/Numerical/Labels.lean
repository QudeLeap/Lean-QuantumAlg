/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.BinaryLabelEncoding
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Reference
import all QuantumAlg.Core.Base.Accounting.Context
import all QuantumAlg.Core.Base.Accounting.Kind
import all QuantumAlg.Core.Base.Layout.Qubit
import all QuantumAlg.Core.Base.Register
import all QuantumAlg.Core.Base.State.Basic
import all QuantumAlg.Components.Kets.Amplitude
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Density
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Core
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Flags
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Seed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Parameters
import all QuantumAlg.Util.Classical.EllipticCurve
import all QuantumAlg.Util.Classical.EllipticCurve.Spec
import all QuantumAlg.Util.Classical.Modular.Basic
import all QuantumAlg.Util.EllipticCurve

/-! # Numerical labels and reference vectors for the two original branches -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse

open ClassicalAlgorithms.EllipticCurve (CurveSpec coordinateWord)
open EncodedBit.WindowLookup (encodedReferenceVector)

noncomputable section

def windowReferenceVector {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (state : Raw capacity) {Reference : Register} (reference : Reference.Index) :
    HilbertVector (ctx.register.prod Reference) :=
  encodedReferenceVector (encoding := encoding capacity) (QubitLayout.canonical _)
    physical.sameWires state reference

section Difference

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (curve : CurveSpec capacity)
    (first selectedPoint : AffinePoint curve.curve) (flags : Frame.Controls) (address : Address)

def differenceSeed : Raw capacity :=
  (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity
    physical.inversionWithin (coordinateWord curve (first.x - selectedPoint.x))
    (coordinateWord curve (first.y - selectedPoint.y)) flags, (address, 0))

def enabledDifference : Raw capacity :=
  Enable.step capacity physical.stream physical.width physical.widthBound
    (differenceSeed physical curve first selectedPoint flags address)

def numericalDifference : Raw capacity :=
  Call.Sparse.Division.numericalLabel physical
    (enabledDifference physical curve first selectedPoint flags address)

def clearedNumericalDifference : Raw capacity :=
  Enable.step capacity physical.stream physical.width physical.widthBound
    (numericalDifference physical curve first selectedPoint flags address)

def predictedClearedNumericalVector {Reference : Register} (reference : Reference.Index) :
    HilbertVector (ctx.register.prod Reference) :=
  NormalizedVector.rootThreeFactorsAmplitude capacity •
    windowReferenceVector physical
      (clearedNumericalDifference physical curve first selectedPoint flags address) reference

end Difference

section Inactive

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)

def enabledSeedLabel : Raw capacity :=
  Enable.step capacity physical.stream physical.width physical.widthBound
    (Seed.seeded physical input numerator flags (address, 0))

def inactiveNumericalLabel : Raw capacity :=
  Call.Sparse.Division.numericalLabel physical
    (enabledSeedLabel physical input numerator flags address)

def inactiveClearedNumericalLabel : Raw capacity :=
  Enable.step capacity physical.stream physical.width physical.widthBound
    (inactiveNumericalLabel physical input numerator flags address)

def predictedInactiveClearedNumericalVector {Reference : Register} (reference : Reference.Index) :
    HilbertVector (ctx.register.prod Reference) :=
  NormalizedVector.rootThreeFactorsAmplitude capacity • windowReferenceVector physical
    (inactiveClearedNumericalLabel physical input numerator flags address) reference

end Inactive

end
end Query.Sparse
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
