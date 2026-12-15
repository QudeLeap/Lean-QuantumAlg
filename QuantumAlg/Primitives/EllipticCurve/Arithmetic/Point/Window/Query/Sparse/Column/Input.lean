module
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Cycle.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Column.MathData
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Labels
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Control
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Selector
import all QuantumAlg.Util.ExceptionalOffsetAveraging

/-! # Actual initial labels, indices, points and input admissibility on current nominal data -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit ClassicalAlgorithms.EllipticCurve
noncomputable section
namespace Query.Sparse
def affineSeed {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (curve : CurveSpec capacity) (first : AffinePoint curve.curve)
    (flags : Frame.Controls) (address : Address) : Raw capacity :=
  (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity
    physical.inversionWithin (coordinateWord curve first.x) (coordinateWord curve first.y)
    flags, (address, 0))

lemma affineSeed_flags {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (curve : CurveSpec capacity) (first : AffinePoint curve.curve)
    (flags : Frame.Controls) (address : Address) :
    (affineSeed physical curve first flags address).1.2 = flags :=
  Inversion.Normal.Readout.seeded_flags (Arithmetic.Sparse.modulus params) capacity
    physical.inversionWithin (coordinateWord curve first.x) (coordinateWord curve first.y) flags

end Query.Sparse
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open EncodedBit.WindowLookup
open ClassicalAlgorithms.EllipticCurve (CurveSpec)
noncomputable section
namespace Query.Sparse.Source.FixedWindowColumnMathData
variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    {curve : CurveSpec capacity} {count : Nat} {Branch : Type}
    (math : FixedWindowColumnMathData curve count Branch)
    (physical : Call.Sparse.Parameters params capacity ctx)

def initial : Raw capacity :=
  affineSeed physical curve math.first (math.control, (false, math.work)) math.address

def runtimeIndex : Nat :=
  let lookup := selector capacity physical.stream physical.width physical.widthBound
  (RuntimeTable.index ((lookup.stack ⟨0, by omega⟩).get (math.initial physical))
    (lookup.addressLabelAt physical.width 0 (by omega) 0 (by omega)
      (math.initial physical))).val

def enabled : Bool :=
  Control.digitEnabled capacity physical.stream physical.width physical.widthBound
    (math.initial physical)

def prefixPoint : curve.curve.GroupPoint :=
  math.offset * ExceptionalOffsetAveraging.prefixMultiplier count math.selection math.addend
    math.branch math.step.val

def currentPoint :
    ClassicalAlgorithms.EllipticCurve.Point curve :=
  math.runtimeIndex physical • math.point

def admissible : Bool := by
  classical
  exact decide (ExceptionalOffsetAveraging.Admissible count math.selection math.addend
    math.offset math.branch)

lemma admissible_iff : math.admissible = true ↔
    ExceptionalOffsetAveraging.Admissible count math.selection math.addend
      math.offset math.branch := by
  classical
  exact decide_eq_true_iff

def firstGroup : curve.curve.GroupPoint := math.first.toGroupPoint

def selectedGroup : curve.curve.GroupPoint := math.selected.toGroupPoint

def stepPoint : curve.curve.GroupPoint := math.addend math.step

def selectedValue : ClassicalAlgorithms.EllipticCurve.Point curve := math.selected.toMathlib

end Query.Sparse.Source.FixedWindowColumnMathData
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
