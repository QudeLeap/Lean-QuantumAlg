/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Fold.Program.Gates

/-!
# Shared arithmetic facts for the original Fold word

The pivot bounds and five-block identity are independent of either runtime
execution direction and do not introduce an input-dependent code factory.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.FoldCode

noncomputable section

open MAU.Inversion.SharedEEA

private lemma original_pivots_fit (modulus : Nat) :
    modulus + 1 < 2 ^ (modulus.size + 3) ∧
      modulus / 2 + 1 < 2 ^ (modulus.size + 3) := by
  have original := Nat.lt_size_self modulus
  have positive := Nat.two_pow_pos modulus.size
  have divided := Nat.div_le_self modulus 2
  simp only [Nat.pow_add, show 2 ^ 3 = 8 by decide]
  omega

private lemma original_five_word (modulus : Nat) :
    FoldProgram.sourceGates modulus =
      ((((MAU.Addition.Gidney.packedOffsetGates (modulus.size + 3)
          (MAU.Addition.Gidney.extendedNegatedPivot (modulus.size + 3) (modulus / 2 + 1)) ++
        MAU.Addition.Gidney.lowOffsetGates (modulus.size + 3)
          (MAU.Addition.Gidney.pivotWord (modulus.size + 3) (modulus / 2 + 1))) ++
        [.x (MAU.Addition.Gidney.flagBit (modulus.size + 3))]) ++
        [.x (MAU.Addition.Gidney.flagBit (modulus.size + 3))]) ++
        MAU.Addition.Gidney.biFlipGates (modulus.size + 3)
          (FoldSourceProgram.reflectionPivot modulus)) := by
  have nonzero : (FoldSourceProgram.comparisonPivot modulus).val ≠ 0 := by
    change modulus / 2 + 1 ≠ 0
    omega
  unfold FoldProgram.sourceGates
  rw [MAU.Addition.Gidney.comparisonGates, ite_eq_right nonzero]
  rfl

end

end Inversion.Runtime.FoldCode

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
