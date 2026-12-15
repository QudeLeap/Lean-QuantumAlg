/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.TerminalDecode.Encoding
import all QuantumAlg.Components.Classical.Model.BitWord.Random.Index
import all QuantumAlg.Util.ModuloSampler.Distribution
import all QuantumAlg.Util.Real.FiniteMean

/-!
# Values and complete distribution comparison of the stored-order sampler

These statements describe the existing native arithmetic evaluator and the
complete finite random source. They do not themselves identify an executed
circuit with this distribution. Every sample, including each incomplete final
remainder block, remains in the distribution. No good seed is selected.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetSampler.Native

noncomputable section

open scoped BigOperators

/-- The mathematical value of the actual remainder-and-increment pipeline. -/
def offsetNat (order sample : Nat) : Nat := 1 + sample % (order - 1)

/-- Every source integer gives a valid nonidentity scalar under the real order guard. -/
lemma offsetNat_bounds (width order sample : Nat) (atLeastTwo : 2 ≤ order)
    (fits : order ≤ 2 ^ width) :
    1 ≤ offsetNat order sample ∧ offsetNat order sample < order ∧
      offsetNat order sample < 2 ^ width := by
  have denominator : 0 < order - 1 := by omega
  have remainder := Nat.mod_lt sample denominator
  dsimp only [offsetNat]
  omega

/-- The finite label names precisely the decoder's actual big-endian source integer. -/
lemma decoded_sample_index (width : Nat) (sample : CShape.Value (.bits width)) :
    (ClassicalAlgorithms.TerminalDecode.eval
      (TerminalDecode.decodeInput .bigEndian sample)).val =
        (BitWord.Random.sampleEquiv width sample).val := by
  cases sample with
  | bits values =>
      change ClassicalAlgorithms.TerminalDecode.bigEndianFold values =
        Nat.ofBits (fun index : Fin width => finTwoEquiv (finTwoEquiv.symm (values index.rev)))
      rw [ClassicalAlgorithms.TerminalDecode.bigEndianFold_eq_ofBits]
      change Nat.ofBits (fun index : Fin width => values index.rev) = _
      simp only [Equiv.apply_symm_apply]

/-- The paid private copy and decrement have their exact nonwrapping divisor value. -/
lemma copied_decrement_toNat (width : Nat) (order : CShape.Word (width + 1))
    (atLeastTwo : 2 ≤ order.toNat) :
    (Resource.WordUnaryOpcode.eval .decrement (width + 1)
      (Resource.WordUnaryOpcode.eval .copy (width + 1) order)).toNat = order.toNat - 1 := by
  have modulusLower : 1 < CShape.wordModulus (width + 1) := by
    dsimp only [CShape.wordModulus]
    rw [pow_succ]
    nlinarith [Nat.two_pow_pos width]
  have orderBound : order.toNat < CShape.wordModulus (width + 1) := order.toNat_lt
  change (order.toNat + CShape.wordModulus (width + 1) -
    (1 % CShape.wordModulus (width + 1))) % CShape.wordModulus (width + 1) = order.toNat - 1
  rw [Nat.mod_eq_of_lt modulusLower]
  have rearranged : order.toNat + CShape.wordModulus (width + 1) - 1 =
      (order.toNat - 1) + CShape.wordModulus (width + 1) := by omega
  rw [rearranged, Nat.add_mod, Nat.mod_self, Nat.add_zero,
    Nat.mod_eq_of_lt (by omega : order.toNat - 1 < CShape.wordModulus (width + 1))]
  exact Nat.mod_eq_of_lt (by omega)

/-- The exact evaluator pipeline implemented by the six deterministic word leaves. -/
def arithmeticValue (width : Nat) (order : CShape.Word (width + 1))
    (sample : CShape.Word width) : CShape.Word width :=
  let divisor := Resource.WordUnaryOpcode.eval .decrement (width + 1)
    (Resource.WordUnaryOpcode.eval .copy (width + 1) order)
  let widened := CShape.wordResize (width + 1) sample
  let reduced := Resource.WordBinaryOpcode.eval .remainder (width + 1)
    (.product widened divisor)
  let incremented := Resource.WordUnaryOpcode.eval .increment (width + 1) reduced
  CShape.wordResize width incremented

/-- Neither resize nor increment truncates any valid stored-order offset. -/
lemma arithmeticValue_toNat (width : Nat) (order : CShape.Word (width + 1))
    (sample : CShape.Word width) (atLeastTwo : 2 ≤ order.toNat)
    (fits : order.toNat ≤ 2 ^ width) :
    (arithmeticValue width order sample).toNat = offsetNat order.toNat sample.toNat := by
  let divisor := Resource.WordUnaryOpcode.eval .decrement (width + 1)
    (Resource.WordUnaryOpcode.eval .copy (width + 1) order)
  let widened := CShape.wordResize (width + 1) sample
  let reduced := Resource.WordBinaryOpcode.eval .remainder (width + 1)
    (.product widened divisor)
  let incremented := Resource.WordUnaryOpcode.eval .increment (width + 1) reduced
  have wider : 2 ^ width ≤ CShape.wordModulus (width + 1) := by
    dsimp only [CShape.wordModulus]
    rw [pow_succ]
    omega
  have divisorValue : divisor.toNat = order.toNat - 1 :=
    copied_decrement_toNat width order atLeastTwo
  have widenedValue : widened.toNat = sample.toNat := by
    change sample.toNat % CShape.wordModulus (width + 1) = sample.toNat
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le sample.toNat_lt wider)
  have bounds := offsetNat_bounds width order.toNat sample.toNat atLeastTwo fits
  have reducedValue : reduced.toNat = sample.toNat % (order.toNat - 1) := by
    change (widened.toNat % divisor.toNat) % CShape.wordModulus (width + 1) = _
    rw [widenedValue, divisorValue]
    apply Nat.mod_eq_of_lt
    dsimp only [offsetNat] at bounds
    omega
  have incrementedValue : incremented.toNat = offsetNat order.toNat sample.toNat := by
    change (reduced.toNat + 1) % CShape.wordModulus (width + 1) = _
    rw [reducedValue]
    have same : sample.toNat % (order.toNat - 1) + 1 =
        offsetNat order.toNat sample.toNat := by dsimp only [offsetNat]; omega
    rw [same, Nat.mod_eq_of_lt (lt_of_lt_of_le bounds.2.2 wider)]
  change incremented.toNat % 2 ^ width = _
  rw [incrementedValue, Nat.mod_eq_of_lt bounds.2.2]

/-- Complete PMF domination transports the actual nonnegative nonidentity-scalar payoff. -/
lemma modulo_mean_domination (width order : Nat) (atLeastTwo : 2 ≤ order)
    (fits : order ≤ 2 ^ width) (payoff : Fin (order - 1) → ℝ)
    (nonnegative : ∀ index, 0 ≤ payoff index) :
    ModuloSamplerProbe.θ (2 ^ width) (order - 1) * FiniteAverage.mean Finset.univ payoff ≤
      ∑ index,
      (ModuloSamplerProbe.moduloPMF (2 ^ width) (order - 1)
        (by omega) (by omega) index).toReal * payoff index := by
  have positive : 0 < order - 1 := by omega
  have denominatorFits : order - 1 ≤ 2 ^ width := by omega
  have uniformMean :
      (∑ index, (ModuloSamplerProbe.targetUniform (order - 1) positive index).toReal *
        payoff index) = FiniteAverage.mean Finset.univ payoff := by
    simp only [ModuloSamplerProbe.targetUniform_apply_real, FiniteAverage.mean,
      Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
    ring
  have compared := ModuloSamplerProbe.weighted_domination (2 ^ width) (order - 1)
    positive denominatorFits payoff nonnegative
  rw [uniformMean] at compared
  exact compared

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetSampler.Native
