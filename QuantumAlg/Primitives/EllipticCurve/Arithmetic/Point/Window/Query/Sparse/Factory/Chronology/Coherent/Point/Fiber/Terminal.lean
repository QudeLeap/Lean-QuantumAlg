/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.Fiber
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.Fiber.Coordinates

/-! # Equality of final actual affine labels is exactly the original group and Reference fiber -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve Window.Source

noncomputable section

private lemma same_group_point_iff_affine {capacity : Nat} (curve : CurveSpec capacity)
    (left right : AffinePoint curve.curve) :
    left.toGroupPoint = right.toGroupPoint ↔ left = right :=
  ⟨fun equal => AffinePoint.toGroupPoint_injective equal, congrArg AffinePoint.toGroupPoint⟩

private def terminal_masked_affine_fiber {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (left right : originalCompleteBranch scalarWidth) (legal : rawOffsetDomain witness offset)
    (leftGood : originalFirstGoodEvent witness offset left = true)
    (rightGood : originalFirstGoodEvent witness offset right = true)
    (flags : Frame.Controls) (tail : Address × Extra capacity)
    (Reference : Register) (leftRef rightRef : Reference.Index) :=
  let count := Sampling.windowCount (scalarWidth + 4) + Sampling.windowCount (scalarWidth + 4)
  let leftPoint := sparsePrefixAffine witness offset left count
  let rightPoint := sparsePrefixAffine witness offset right count
  let actual := masked_affine_pair_same_group physical witness.curve flags tail Reference
    leftPoint rightPoint leftRef rightRef
  let group := same_group_point_iff_affine witness.curve leftPoint rightPoint
  let original := sparse_complete_affine_fiber witness offset left right legal leftGood rightGood
  PLift.up (actual.trans (and_congr (group.trans original) Iff.rfl))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
