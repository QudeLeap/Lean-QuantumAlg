module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Column.Input
import all QuantumAlg.Util.Classical.EllipticCurve.Spec

/-! # Exact width transports of the same input indices, points and enable values -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
noncomputable section
namespace Query.Sparse.Source.FixedWindowColumnMathData
variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    {curve : CurveSpec capacity} {count : Nat} {Branch : Type}
    (math : FixedWindowColumnMathData curve count Branch)
    (physical : Call.Sparse.Parameters params capacity ctx)

def runtimeIndexAt (width : Nat) (bounded : width ≤ 15) : Nat :=
  let lookup := selector capacity physical.stream width bounded
  (RuntimeTable.index ((lookup.stack ⟨0, by omega⟩).get (math.initial physical))
    (lookup.addressLabelAt width 0 (by omega) 0 (by omega) (math.initial physical))).val

def enabledAt (width : Nat) (bounded : width ≤ 15) : Bool :=
  Control.digitEnabled capacity physical.stream width bounded (math.initial physical)

def currentPointAt (width : Nat) (bounded : width ≤ 15) :
    ClassicalAlgorithms.EllipticCurve.Point curve :=
  math.runtimeIndexAt physical width bounded • math.point

lemma runtimeIndex_eq_at (width : Nat) (bounded : width ≤ 15)
    (same : physical.width = width) :
    math.runtimeIndex physical = math.runtimeIndexAt physical width bounded := by
  subst width
  rfl

lemma enabled_eq_at (width : Nat) (bounded : width ≤ 15)
    (same : physical.width = width) :
    math.enabled physical = math.enabledAt physical width bounded := by
  subst width
  rfl

lemma currentPoint_eq_at (width : Nat) (bounded : width ≤ 15)
    (same : physical.width = width) :
    math.currentPoint physical = math.currentPointAt physical width bounded := by
  subst width
  rfl

end Query.Sparse.Source.FixedWindowColumnMathData
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit ClassicalAlgorithms.EllipticCurve
noncomputable section
namespace Query.Sparse.Source.FixedWindowColumnMathData
variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    {curve : CurveSpec capacity} {count : Nat} {Branch : Type}
    (math : FixedWindowColumnMathData curve count Branch)
    (physical : Call.Sparse.Parameters params capacity ctx)

lemma represented_at (width : Nat) (bounded : width ≤ 15) (same : physical.width = width)
    (represented : math.selectedValue = math.currentPoint physical) :
    math.selectedValue = math.currentPointAt physical width bounded :=
  represented.trans (math.currentPoint_eq_at physical width bounded same)

lemma enabled_value_at (width : Nat) (bounded : width ≤ 15) (same : physical.width = width)
    (flag : Bool) (enabled : math.enabled physical = flag) :
    math.enabledAt physical width bounded = flag :=
  (math.enabled_eq_at physical width bounded same).symm.trans enabled

end Query.Sparse.Source.FixedWindowColumnMathData
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit ClassicalAlgorithms.EllipticCurve
noncomputable section
namespace Query.Sparse.Source

lemma coordinate_word_sparse_bound {capacity : Nat} (params : Arithmetic.Sparse.Parameters)
    (curve : CurveSpec capacity)
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (coordinate : ZMod curve.field.modulus) :
    (coordinateWord curve coordinate).val < Arithmetic.Sparse.modulus params :=
  (coordinateWord_val curve coordinate).trans_lt
    ((ZMod.val_lt coordinate).trans_eq sameModulus.symm)

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
