/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Util.Nat.FixedWidth.Pivot.Word

/-! # Exact finite-word p-minus-one reflection, with no parity restriction -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
namespace Point.Native.SparseReflection
noncomputable section

/-- A canonical word is reflected to p minus one minus its original value. -/
lemma pivot_value_of_lt {width : Nat} (pivot : Fin (2 ^ width + 1))
    (input : Fin (2 ^ width)) (canonical : input.val < pivot.val) :
    (Nat.FixedWidth.pivotWordOutput pivot input).val = pivot.val - 1 - input.val := by
  change Nat.FixedWidth.pivotFlip pivot.val input.val = _
  rw [Nat.FixedWidth.pivotFlip, ite_eq_left canonical]
  omega

/-- The reflected canonical word remains a canonical residue below that same pivot. -/
lemma pivot_canonical {width : Nat} (pivot : Fin (2 ^ width + 1))
    (input : Fin (2 ^ width)) (canonical : input.val < pivot.val) :
    (Nat.FixedWidth.pivotWordOutput pivot input).val < pivot.val :=
  Nat.FixedWidth.pivotFlip_lt_of_lt canonical

/-- The finite reflection is its own inverse on every binary label, including outside residues. -/
lemma pivot_involutive {width : Nat} (pivot : Fin (2 ^ width + 1))
    (input : Fin (2 ^ width)) :
    Nat.FixedWidth.pivotWordOutput pivot (Nat.FixedWidth.pivotWordOutput pivot input) = input := by
  apply Fin.ext
  exact Nat.FixedWidth.pivotFlip_involutive pivot.val input.val

/-- Actual outer control selects p-minus-one-minus-X; the inactive word is the original word. -/
lemma controlled_pivot_value {width : Nat} (pivot : Fin (2 ^ width + 1)) (selected : Bool)
    (input : Fin (2 ^ width)) (canonical : input.val < pivot.val) :
    (if selected then Nat.FixedWidth.pivotWordOutput pivot input else input).val =
      if selected then pivot.val - 1 - input.val else input.val := by
  cases selected
  · rfl
  · exact pivot_value_of_lt pivot input canonical

/-- Canonicality survives both actual control sectors with the same original pivot. -/
lemma controlled_pivot_canonical {width : Nat} (pivot : Fin (2 ^ width + 1)) (selected : Bool)
    (input : Fin (2 ^ width)) (canonical : input.val < pivot.val) :
    (if selected then Nat.FixedWidth.pivotWordOutput pivot input else input).val < pivot.val := by
  cases selected
  · exact canonical
  · exact pivot_canonical pivot input canonical

end
end Point.Native.SparseReflection
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
