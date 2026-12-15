/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.QFT.Semiclassical.Partner.Completion

/-! # The original chronological bit blocks index each complete readout once -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open QuantumFourierTransform.Semiclassical

noncomputable section

private def splitOutcomeBits : (head tail : Nat) → Bits (tail + head) → Bits head × Bits tail
  | 0, _, bits => ((), bits)
  | head + 1, tail, bits =>
      let rest := splitOutcomeBits head tail bits.2
      ((bits.1, rest.1), rest.2)

private lemma split_block_outcomes (head tail : Nat) (first : Bits head) (rest : Bits tail) :
    splitOutcomeBits head tail (Partner.blockBits head tail first rest) = (first, rest) := by
  induction head with
  | zero =>
      cases first
      rfl
  | succ head ih =>
      rcases first with ⟨bit, first⟩
      simp only [Partner.blockBits, splitOutcomeBits, ih first]

private lemma block_split_outcomes (head tail : Nat) (full : Bits (tail + head)) :
    Partner.blockBits head tail (splitOutcomeBits head tail full).1
      (splitOutcomeBits head tail full).2 = full := by
  induction head with
  | zero => rfl
  | succ head ih =>
      rcases full with ⟨bit, full⟩
      exact congrArg (Prod.mk bit) (ih full)

private def chronologicalBlockBits (head tail : Nat) : Bits head × Bits tail ≃ Bits (tail + head)
    where
  toFun pair := Partner.blockBits head tail pair.1 pair.2
  invFun := splitOutcomeBits head tail
  left_inv pair := split_block_outcomes head tail pair.1 pair.2
  right_inv := block_split_outcomes head tail

private def windowBitCount : List Nat → Nat
  | [] => 0
  | head :: tail => windowBitCount tail + head

private def WindowOutcomeBits : List Nat → Type
  | [] => Unit
  | head :: tail => Bits head × WindowOutcomeBits tail

private lemma window_bit_count_eq_sum (widths : List Nat) :
    windowBitCount widths = widths.sum := by
  induction widths with
  | nil => rfl
  | cons head tail ih =>
      change windowBitCount tail + head = head + tail.sum
      rw [ih, Nat.add_comm]

private def chronologicalOutcomeBits :
    (widths : List Nat) → WindowOutcomeBits widths ≃ Bits (windowBitCount widths)
  | [] => Equiv.refl Unit
  | head :: tail =>
      ((Equiv.refl (Bits head)).prodCongr (chronologicalOutcomeBits tail)).trans
        (chronologicalBlockBits head (windowBitCount tail))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
