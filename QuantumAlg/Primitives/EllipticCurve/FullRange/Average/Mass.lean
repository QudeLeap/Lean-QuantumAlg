/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module

import all QuantumAlg.Util.ExceptionalOffsetAveraging.Sum
import all QuantumAlg.Util.Real.FiniteMean
import all QuantumAlg.Primitives.EllipticCurve.FullRange.Support
import all QuantumAlg.Util.EllipticCurve.CandidateOffsets

/-!
# Average full physical-source exceptional mass over every nonidentity offset

The sum retains all physical exponent labels, branch-dependent addends and
unselected zero addresses. It uses the measured program's two-exclusion
Admissible domain and never chooses a favorable seed.
-/

namespace QuantumAlg.EllipticCurve.FullRange

noncomputable section

open scoped BigOperators
open FiniteAverage

variable {G : Type*} [Group G]

lemma sum_exceptionalBranches_card_le (offsets : Finset G) (width steps : Nat)
    (selected : Branch width → Fin steps → Bool)
    (addend : Branch width → Fin steps → G) :
    (∑ offset ∈ offsets, (exceptionalBranches width steps selected addend offset).card) ≤
      (2 ^ width * 2 ^ width) * (2 * steps) := by
  classical
  have total := ExceptionalOffsetAveraging.sum_bad_card_branch_addends_le offsets
    (Finset.univ : Finset (Branch width)) steps selected addend
  simpa only [exceptionalBranches, Finset.card_univ, branch_card] using total

/-- The complete squared-amplitude mass has a SUM bound, not a chosen-seed bound. -/
lemma sum_exceptionalMass_le (offsets : Finset G) (width steps : Nat)
    (selected : Branch width → Fin steps → Bool)
    (addend : Branch width → Fin steps → G) :
    (∑ offset ∈ offsets, exceptionalMass width steps selected addend offset) ≤
      (2 * steps : Nat) := by
  classical
  have total := sum_exceptionalBranches_card_le offsets width steps selected addend
  have totalReal : (∑ offset ∈ offsets,
      ((exceptionalBranches width steps selected addend offset).card : ℝ)) ≤
        (((2 ^ width * 2 ^ width) * (2 * steps) : Nat) : ℝ) := by
    exact_mod_cast total
  have physicalPositive : (0 : ℝ) < ((2 ^ width : Nat) : ℝ) :=
    Nat.cast_pos.mpr (Nat.two_pow_pos width)
  simp_rw [exceptionalMass_eq_card_div]
  rw [← Finset.sum_div]
  apply (div_le_iff₀ (mul_pos physicalPositive physicalPositive)).2
  simpa only [Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc] using totalReal

/-- Uniform averaging over all supplied offsets divides the full SUM by its true cardinality. -/
lemma mean_exceptionalMass_le (offsets : Finset G) (width steps : Nat)
    (selected : Branch width → Fin steps → Bool)
    (addend : Branch width → Fin steps → G) :
    mean offsets (exceptionalMass width steps selected addend) ≤
      (2 * steps : Nat) / (offsets.card : ℝ) :=
  div_le_div_of_nonneg_right
    (sum_exceptionalMass_le offsets width steps selected addend) (Nat.cast_nonneg _)

lemma exceptionalMass_nonnegative (width steps : Nat)
    (selected : Branch width → Fin steps → Bool)
    (addend : Branch width → Fin steps → G) (offset : G) :
    0 ≤ exceptionalMass width steps selected addend offset := by
  unfold exceptionalMass
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

open PrimeFieldShortWeierstrass ECDLP.Measured

variable {p : Nat} {E : PrimeFieldShortWeierstrass p}

/-- Every actual nonidentity generated-subgroup offset participates in this average. -/
lemma candidateOffsets_mean_exceptionalMass_le
    (problem : FiniteCyclicDLP.KnownOrderProblem (GroupPoint E)) (width steps : Nat)
    (selected : Branch width → Fin steps → Bool)
    (addend : Branch width → Fin steps → GroupPoint E) :
    mean (candidateOffsets problem) (exceptionalMass width steps selected addend) ≤
      (2 * steps : Nat) / ((problem.order - 1 : Nat) : ℝ) := by
  have bound := mean_exceptionalMass_le (candidateOffsets problem) width steps selected addend
  simpa only [candidateOffsets_card] using bound

/-- At most two chronological point calls per width unit gives the fixed four-width bound. -/
lemma candidateOffsets_mean_exceptionalMass_le_four_width
    (problem : FiniteCyclicDLP.KnownOrderProblem (GroupPoint E)) (width steps : Nat)
    (selected : Branch width → Fin steps → Bool)
    (addend : Branch width → Fin steps → GroupPoint E) (stepBound : steps ≤ 2 * width) :
    mean (candidateOffsets problem) (exceptionalMass width steps selected addend) ≤
      (4 * width : Nat) / ((problem.order - 1 : Nat) : ℝ) := by
  have numeratorNat : 2 * steps ≤ 4 * width := by omega
  have numerator : ((2 * steps : Nat) : ℝ) ≤ ((4 * width : Nat) : ℝ) :=
    Nat.cast_le.mpr numeratorNat
  exact (candidateOffsets_mean_exceptionalMass_le problem width steps selected addend).trans
    (div_le_div_of_nonneg_right numerator (Nat.cast_nonneg _))

end

end QuantumAlg.EllipticCurve.FullRange
