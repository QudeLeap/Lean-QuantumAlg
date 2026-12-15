/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Size
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Lookup.Size
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Unlookup.Size

/-! # Literal upper bounds for the complete stored P-256 query, including every mask arm -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

open EncodedBit.WindowLookup.RuntimeTable
open EncodedBit.WindowLookup.RuntimeTable.FixedInsertion

noncomputable section

private def p256ScopedQuerySize (high low : Nat) : Nat :=
  259 + fixedPartSize 256 low high 8 + 106277

private lemma lookup_half_size_mono {first last : Nat} (width height : Nat)
    (ordered : first ≤ last) :
    FixedLookup.halfStoredSize first width height ≤
      FixedLookup.halfStoredSize last width height := by
  have powers : 2 ^ first ≤ 2 ^ last := Nat.pow_le_pow_right (by decide) ordered
  unfold FixedLookup.halfStoredSize
  exact Nat.add_le_add (Nat.mul_le_mul_left 19 (Nat.sub_le_sub_right powers 1))
    (Nat.mul_le_mul_right _ powers)

private lemma unlookup_half_size_mono {first last : Nat} (width low : Nat)
    (ordered : first ≤ last) :
    FixedUnlookup.storedHalfSize width low first ≤
      FixedUnlookup.storedHalfSize width low last := by
  have powers : 2 ^ first ≤ 2 ^ last := Nat.pow_le_pow_right (by decide) ordered
  unfold FixedUnlookup.storedHalfSize
  exact Nat.add_le_add (Nat.mul_le_mul_left 19 (Nat.sub_le_sub_right powers 1))
    (Nat.mul_le_mul_right _ powers)

private lemma scoped_query_fixed_part_mono {first last : Nat} (low : Nat)
    (ordered : first ≤ last) :
    fixedPartSize 256 low first 8 ≤ fixedPartSize 256 low last 8 := by
  have load := lookup_half_size_mono 256 8 (Nat.add_le_add_right ordered low)
  have unlookup := unlookup_half_size_mono 256 low ordered
  unfold fixedPartSize
  omega

-- The full lookup depends only on the total address width. Compute it once.
private lemma full_lookup_size : FixedLookup.halfStoredSize 15 256 8 = 8861286381 := by
  decide +kernel

-- Only the split-dependent restoration and unary phases vary with the low address.
private lemma restoration_sizes : ∀ low : Fin 9,
    2 * FixedUnlookup.storedHalfSize 256 low.val (15 - low.val) +
      3 * unarySize low.val ≤ 136734031 := by
  decide +kernel

private lemma scoped_query_max_address_limit (low : Fin 9) :
    259 + fixedPartSize 256 low.val (15 - low.val) 8 + 106277 ≤ 17859415929 := by
  unfold fixedPartSize
  rw [Nat.sub_add_cancel (by omega : low.val ≤ 15), full_lookup_size]
  have bound := restoration_sizes low
  omega

private lemma scoped_query_closed_size (high low : Nat)
    (bounded : high + low ≤ 15) (fits : 2 ^ low ≤ 256) :
    p256ScopedQuerySize high low ≤ 17859415929 := by
  have lowBound : low < 9 := by
    by_contra outside
    have powers : 512 ≤ (2 : Nat) ^ low :=
      Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 9 ≤ low)
    omega
  have fixed := scoped_query_fixed_part_mono low (by omega : high ≤ 15 - low)
  unfold p256ScopedQuerySize
  exact (Nat.add_le_add_right (Nat.add_le_add_left fixed 259) 106277).trans
    (scoped_query_max_address_limit ⟨low, lowBound⟩)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
