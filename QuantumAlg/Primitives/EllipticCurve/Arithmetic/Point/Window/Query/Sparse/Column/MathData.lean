/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.Accounting.Context
import all QuantumAlg.Core.Base.Accounting.Kind
import all QuantumAlg.Core.Base.Register
import all QuantumAlg.Core.Base.State.Basic
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Labels
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Parameters
import all QuantumAlg.Util.Classical.EllipticCurve
import all QuantumAlg.Util.Classical.EllipticCurve.Spec
import all QuantumAlg.Util.Classical.Modular.Basic
import all QuantumAlg.Util.EllipticCurve

/-! # Actual DATA of the sparse complete returned-matrix family. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit ClassicalAlgorithms.EllipticCurve
noncomputable section
namespace Query.Sparse.Source

structure FixedWindowColumnMathData {capacity : Nat} (curve : CurveSpec capacity)
    (count : Nat) (Branch : Type) where
  point : ClassicalAlgorithms.EllipticCurve.Point curve
  first : AffinePoint curve.curve
  selected : AffinePoint curve.curve
  selection : Branch → Fin count → Bool
  addend : Fin count → curve.curve.GroupPoint
  offset : curve.curve.GroupPoint
  branch : Branch
  step : Fin count
  control : Bool
  work : Bool
  address : Address

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit ClassicalAlgorithms.EllipticCurve
noncomputable section
namespace Query.Sparse.Source

namespace FixedWindowColumnMathData
variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    {curve : CurveSpec capacity} {count : Nat} {Branch : Type}
    (math : FixedWindowColumnMathData curve count Branch)
    (physical : Call.Sparse.Parameters params capacity ctx)

def prediction {Reference : Register} (reference : Reference.Index) :=
  if math.selection math.branch math.step then
    predictedClearedNumericalVector physical curve math.first math.selected
      (math.control, (false, math.work)) math.address reference
  else predictedInactiveClearedNumericalVector physical
    (coordinateWord curve math.first.x) (coordinateWord curve math.first.y)
    (math.control, (false, math.work)) math.address reference

end FixedWindowColumnMathData
end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
