/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Row

/-! # The physical fed Seed has the original numerical row basis -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve Window.Source

noncomputable section

private lemma affine_seed_of_normal_clear {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (curve : CurveSpec capacity) (point : AffinePoint curve.curve)
    (flags : Frame.Controls) (address : Address) (normal : flags.2.1 = false) :
    Seed.seeded physical (coordinateWord curve point.x) (coordinateWord curve point.y)
      flags (address, 0) =
      affineSeed physical curve point (flags.1, (false, flags.2.2)) address := by
  rcases flags with ⟨control, oldNormal, work⟩
  change oldNormal = false at normal
  subst oldNormal
  rfl

private lemma chronological_seeded_basis_match {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (position : ChronologicalPosition scalarWidth)
    (flags : Frame.Controls) (address : Address) (normal : flags.2.1 = false) :
    let point := sparsePrefixAffine witness offset branch position.val
    ChronologicalBasisMatches physical witness offset branch position
      (Seed.basis physical
        (Seed.seeded physical (coordinateWord witness.curve point.x)
          (coordinateWord witness.curve point.y) flags (address, 0))) := by
  intro point
  rw [affine_seed_of_normal_clear physical witness.curve point flags address normal]
  let math := chronologicalMathData witness offset branch position flags.1 flags.2.2 address
  change ChronologicalBasisMatches physical witness offset branch position
    (Seed.basis physical (math.initial physical))
  unfold ChronologicalBasisMatches
  dsimp only
  rw [chronological_row_math_basis]

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
