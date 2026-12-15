/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Save.Inactive.Control
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Value
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Input
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Value
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Phase.Sparse
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Readout.Save.Forward
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports.Field.Bounds

/-!
# The genuine reused forward supplies multiplication's original character word

The complete saved product and the actual inverse-X read are used on the
cleared full point label. Their canonical modular product is the original
complete Y. This is the numerical word required by the same stored-mask
operator; it is not a density-level substitute for phase cancellation.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
namespace Multiplication

noncomputable section

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
  (data : Division.OrdinaryInput params capacity)

/-- Full original saved-product and inverse-X reads recompute precisely the original Y. -/
lemma sparse_multiplication_cleared_product_recomputed :
    let saved := product params data.within data.input data.numerator
    let current := Inversion.Call.clearedNormal (Arithmetic.Sparse.modulus params) capacity
      data.intrinsicWithin data.input data.numerator data.flags data.low_positive data.low_bounded
      saved
    Phase.Sparse.extendedProduct params data.within current = data.numerator := by
  let : NeZero (Arithmetic.Sparse.modulus params) :=
    ⟨Nat.ne_of_gt (Arithmetic.Sparse.modulus_positive params)⟩
  intro saved current
  have sourceRead := Inversion.Call.reused_forward_cleared_work2
    (Arithmetic.Sparse.modulus params) capacity data.intrinsicWithin data.input data.numerator
    data.flags data.low_positive data.low_bounded saved data.bounded
  have inverse := Division.inverse_value (Arithmetic.Sparse.modulus params) capacity
    data.intrinsicWithin data.input data.low_positive data.low_bounded data.low_coprime data.bounded
  have sourceValue : (Frame.work2 current).val =
      ((data.input.val : ZMod (Arithmetic.Sparse.modulus params))⁻¹).val :=
    (congrArg Fin.val sourceRead).trans inverse
  have sourceBound : (Frame.work2 current).val < Arithmetic.Sparse.modulus params := by
    rw [sourceValue]
    exact ZMod.val_lt _
  have source := (WordPort.fieldValue_val_of_lt (Arithmetic.Sparse.width params) .work2 current
    (sourceBound.trans (Arithmetic.Sparse.modulus_lt_capacity params))).trans sourceValue
  have savedRead := Inversion.Call.reused_forward_cleared_work1
    (Arithmetic.Sparse.modulus params) capacity data.intrinsicWithin data.input data.numerator
    data.flags data.low_positive data.low_bounded saved
  have savedBound : saved.val < Arithmetic.Sparse.modulus params :=
    sparse_multiplication_product_lt params data.within data.input data.numerator
  have multiplierBound : (WordPort.work1.value current).val < Arithmetic.Sparse.modulus params := by
    change (Frame.work1 current).val < _
    rw [savedRead]
    exact savedBound
  have multiplier :=
    (WordPort.fieldValue_val_of_lt (Arithmetic.Sparse.width params) .work1 current
      (multiplierBound.trans (Arithmetic.Sparse.modulus_lt_capacity params))).trans
      (congrArg Fin.val savedRead)
  have recovered := congrArg Fin.val
    (sparse_multiplication_quotient_product params data.within data.input data.numerator
      data.coprime data.numeratorBound)
  change (((saved.val : ZMod (Arithmetic.Sparse.modulus params)) *
    (data.input.val : ZMod (Arithmetic.Sparse.modulus params))⁻¹).val) = data.numerator.val
      at recovered
  rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_eq_of_lt savedBound] at recovered
  apply Fin.ext
  change ((WordPort.work1.fieldValue (Arithmetic.Sparse.width params) current).val *
    (WordPort.work2.fieldValue (Arithmetic.Sparse.width params) current).val) %
      Arithmetic.Sparse.modulus params = data.numerator.val
  rw [multiplier, source]
  exact recovered

/-- The real inverse-X field at the feedback boundary has its original canonical domain. -/
lemma sparse_multiplication_cleared_source_canonical :
    let saved := product params data.within data.input data.numerator
    let current := Inversion.Call.clearedNormal (Arithmetic.Sparse.modulus params) capacity
      data.intrinsicWithin data.input data.numerator data.flags data.low_positive data.low_bounded
      saved
    Arithmetic.Sparse.Canonical params (Phase.Sparse.source params current) := by
  let : NeZero (Arithmetic.Sparse.modulus params) :=
    ⟨Nat.ne_of_gt (Arithmetic.Sparse.modulus_positive params)⟩
  intro saved current
  have read := Inversion.Call.reused_forward_cleared_work2
    (Arithmetic.Sparse.modulus params) capacity data.intrinsicWithin data.input data.numerator
    data.flags data.low_positive data.low_bounded saved data.bounded
  have inverse := Division.inverse_value (Arithmetic.Sparse.modulus params) capacity
    data.intrinsicWithin data.input data.low_positive data.low_bounded data.low_coprime data.bounded
  have bound : (Frame.work2 current).val < Arithmetic.Sparse.modulus params :=
    ((congrArg Fin.val read).trans inverse).trans_lt (ZMod.val_lt _)
  exact (WordPort.fieldValue_val_of_lt (Arithmetic.Sparse.width params) .work2 current
    (bound.trans (Arithmetic.Sparse.modulus_lt_capacity params))).trans_lt bound

/-- The real true-N selector chooses that same complete original character word. -/
lemma sparse_multiplication_cleared_character (selected : data.flags.2.1 = true) :
    let saved := product params data.within data.input data.numerator
    let current := Inversion.Call.clearedNormal (Arithmetic.Sparse.modulus params) capacity
      data.intrinsicWithin data.input data.numerator data.flags data.low_positive data.low_bounded
      saved
    Phase.Sparse.savedWord params data.within
      (Save.Inactive.Control.normal capacity).bit current = data.numerator := by
  intro saved current
  have normal : (Save.Inactive.Control.normal capacity).bit.get current = true :=
    (congrArg (fun controls : Frame.Controls => controls.2.1)
      (Inversion.Call.reused_forward_cleared_flags (Arithmetic.Sparse.modulus params) capacity
        data.intrinsicWithin data.input data.numerator data.flags data.low_positive data.low_bounded
        saved)).trans selected
  change (if (Save.Inactive.Control.normal capacity).bit.get current then
    Phase.Sparse.extendedProduct params data.within current else Frame.work1 current) = _
  rw [normal, ite_eq_left rfl]
  exact sparse_multiplication_cleared_product_recomputed data

end

end Multiplication
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
