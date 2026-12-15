/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Head.Domain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Measured.At
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.MaskFamily
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Scheduled.Pair
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.CanonicalAffineLabel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Phase.Stores

/-! # Canonical labels and original inputs for the measured affine step -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def canonicalize_recorded_phase {R : Register}
    {operator : HilbertOperator R} {initial actual canonical completed : R.Index}
    {amplitude before after : ℂ}
    (start : initial = canonical) (finish : actual = completed)
    (native : PLift (ColumnPhaseLaw operator initial actual amplitude before after)) :
    PLift (ColumnPhaseLaw operator canonical completed amplitude before after) := by
  cases start
  cases finish
  exact native

private def AffineFieldMatches {capacity scalarWidth : Nat}
    (params : Arithmetic.Sparse.Parameters) (witness : Input.Witness capacity scalarWidth) : Prop :=
  Arithmetic.Sparse.modulus params = witness.curve.field.modulus

private def affine_data_at_scheduled_index
    (params : Arithmetic.Sparse.Parameters) (capacity scalarWidth : Nat)
    (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (index : WindowIndex (scalarWidth + 4))
    (modulus : @AffineFieldMatches capacity scalarWidth params witness)
    (large : FirstWindowLargeOrder witness) (legal : rawOffsetDomain witness offset)
    (good : originalFirstGoodEvent witness offset branch = true) :
    OriginalAffineColumnInputs params capacity scalarWidth :=
  @OriginalAffineColumnInputs.mk params capacity scalarWidth witness offset branch
    (positionForWindowIndex index) modulus large legal good

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
