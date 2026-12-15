/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Math
import all QuantumAlg.Util.ExceptionalOffsetAveraging.Admissibility

/-! # The affine prefix carried between sparse windows -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve
open Window.Source

noncomputable section

private abbrev ChronologicalPosition (scalarWidth : Nat) :=
  Fin (Sampling.windowCount (scalarWidth + 4) + Sampling.windowCount (scalarWidth + 4))

private def sparsePrefixGroup {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (processed : Nat) :
    witness.curve.curve.GroupPoint :=
  (rawOffsetAffineData witness value).2.toGroupPoint *
    ExceptionalOffsetAveraging.prefixMultiplier
      (Sampling.windowCount (scalarWidth + 4) + Sampling.windowCount (scalarWidth + 4))
      (originalWindowSelected (scalarWidth + 4))
      (originalWindowAddend (totalBits := scalarWidth + 4) witness branch) branch processed

private def sparsePrefixAffine {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (processed : Nat) :
    AffinePoint witness.curve.curve := by
  classical
  exact if nonidentity : sparsePrefixGroup witness value branch processed ≠ 1 then
    Classical.choose (groupPoint_affine_of_ne_one witness.curve _ nonidentity)
  else witness.instanceData.basePoint

private lemma sparse_prefix_ne_one {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (processed : Nat)
    (within : processed ≤ Sampling.windowCount (scalarWidth + 4) +
      Sampling.windowCount (scalarWidth + 4))
    (domain : rawOffsetDomain witness value)
    (good : originalFirstGoodEvent witness value branch = true) :
    sparsePrefixGroup witness value branch processed ≠ 1 := by
  let offset := rawOffsetAffineData witness value
  have bounds := rawOffsetAffineData_spec witness value domain
  have same := original_offset_affine_group witness offset.1 offset.2 bounds.2.2.1
  have nonidentity := original_offset_group_ne_one witness offset.1 bounds.1 bounds.2.1
  have goodOffset := (original_first_offset_group_facts witness value domain branch good).1
  have firstNonidentity : offset.2.toGroupPoint ≠ 1 :=
    fun zero => nonidentity (same.symm.trans zero)
  exact ExceptionalOffsetAveraging.admissible_prefix_nonidentity _
    (originalWindowSelected (scalarWidth + 4))
    (originalWindowAddend (totalBits := scalarWidth + 4) witness branch)
    offset.2.toGroupPoint branch firstNonidentity goodOffset processed within

private lemma sparse_prefix_affine_group {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (processed : Nat)
    (within : processed ≤ Sampling.windowCount (scalarWidth + 4) +
      Sampling.windowCount (scalarWidth + 4))
    (domain : rawOffsetDomain witness value)
    (good : originalFirstGoodEvent witness value branch = true) :
    (sparsePrefixAffine witness value branch processed).toGroupPoint =
      sparsePrefixGroup witness value branch processed := by
  have nonidentity := sparse_prefix_ne_one witness value branch processed within domain good
  unfold sparsePrefixAffine
  rw [dite_eq_left nonidentity]
  exact Classical.choose_spec (groupPoint_affine_of_ne_one witness.curve _ nonidentity)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
