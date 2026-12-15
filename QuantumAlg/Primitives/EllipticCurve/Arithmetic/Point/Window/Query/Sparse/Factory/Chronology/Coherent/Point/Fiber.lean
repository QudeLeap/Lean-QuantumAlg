/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Prefix
import all QuantumAlg.Primitives.EllipticCurve.FullRange.Group
import all QuantumAlg.Util.EllipticCurve.DLP
import all QuantumAlg.Util.ExceptionalOffsetAveraging.Chronology
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.Fiber.Exponent
import all QuantumAlg.Util.EllipticCurve.Representation

/-! # Final sparse affine coordinates and the original Fourier output fibers -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve Window.Source
open QuantumAlg.EllipticCurve.FullRange.FreeWidth
open QuantumAlg.Nat.FixedWidth.Window

noncomputable section

private lemma sparse_complete_affine_group {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (legal : rawOffsetDomain witness offset)
    (good : originalFirstGoodEvent witness offset branch = true) :
    let bits := scalarWidth + 4
    let complete := Sampling.windowCount bits + Sampling.windowCount bits
    let problem := ECDLP.Canonical.problem witness.instanceData
    (sparsePrefixAffine witness offset branch complete).toGroupPoint =
      groupOutput bits problem (rawOffsetAffineData witness offset).2.toGroupPoint branch := by
  intro bits complete problem
  have affine := sparse_prefix_affine_group witness offset branch complete (Nat.le_refl _)
    legal good
  have powers := (chronological_complete_powers bits witness.instanceData.basePoint.toGroupPoint
    witness.instanceData.targetPoint.toGroupPoint branch).down
  let seed := (rawOffsetAffineData witness offset).2.toGroupPoint
  have paired := congrArg (seed * ·) powers
  exact affine.trans paired

private lemma sparse_complete_affine_fiber {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (left right : originalCompleteBranch scalarWidth) (legal : rawOffsetDomain witness offset)
    (leftGood : originalFirstGoodEvent witness offset left = true)
    (rightGood : originalFirstGoodEvent witness offset right = true) :
    let bits := scalarWidth + 4
    let complete := Sampling.windowCount bits + Sampling.windowCount bits
    let problem := ECDLP.Canonical.problem witness.instanceData
    let seed := (rawOffsetAffineData witness offset).2.toGroupPoint
    sparsePrefixAffine witness offset left complete =
      sparsePrefixAffine witness offset right complete ↔
        groupLabel bits problem seed left = groupLabel bits problem seed right := by
  intro bits complete problem seed
  have leftValue := sparse_complete_affine_group witness offset left legal leftGood
  have rightValue := sparse_complete_affine_group witness offset right legal rightGood
  constructor
  · intro same
    apply Subtype.ext
    exact leftValue.symm.trans ((congrArg AffinePoint.toGroupPoint same).trans rightValue)
  · intro same
    apply AffinePoint.toGroupPoint_injective
    exact leftValue.trans ((congrArg Subtype.val same).trans rightValue.symm)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
