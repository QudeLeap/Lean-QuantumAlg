/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module

import all QuantumAlg.Util.Real.FiniteMean
import all QuantumAlg.Util.EllipticCurve.FullRange.SampledOffset
import all QuantumAlg.Primitives.EllipticCurve.FullRange.Average.Mass

/-!
# Average numerical laws for the free-width pointwise floor

The pointwise premise is precisely the form proved by FreeWidth.Floor. These
finite mathematical laws do not assume a normalized caller or choose a good
seed. Paid seed sampling and mixed Store/Reference fiber lifting remain separate.
-/

namespace QuantumAlg.FiniteAverage

noncomputable section

/-- Averaging the existing pointwise floor uses Jensen, not an existence argument. -/
lemma mean_floor {ι : Type*} (indices : Finset ι) (nonempty : indices.Nonempty)
    (order : Nat) (error probability : ι → ℝ)
    (nonnegative : ∀ index ∈ indices, 0 ≤ error index)
    (pointwise : ∀ index ∈ indices,
      (55 : ℝ) / 64 - 1 / order - 4 * Real.sqrt (error index) ≤ probability index) :
    (55 : ℝ) / 64 - 1 / order - 4 * Real.sqrt (mean indices error) ≤
      mean indices probability := by
  have averaged := mean_mono indices
    (fun index => (55 : ℝ) / 64 - 1 / order - 4 * Real.sqrt (error index))
    probability pointwise
  rw [mean_const_sub_mul indices nonempty] at averaged
  have jensen := mean_sqrt_le_sqrt_mean indices nonempty error nonnegative
  linarith

/-- The fixed generic error and order margins give the complete uniform mean floor. -/
lemma mean_floor_ge_thirtyNineSixtyFourths {ι : Type*}
    (indices : Finset ι) (nonempty : indices.Nonempty) (order : Nat)
    (orderLarge : 8 ≤ order) (error probability : ι → ℝ)
    (nonnegative : ∀ index ∈ indices, 0 ≤ error index)
    (smallError : mean indices error ≤ 1 / 1024)
    (pointwise : ∀ index ∈ indices,
      (55 : ℝ) / 64 - 1 / order - 4 * Real.sqrt (error index) ≤ probability index) :
    (39 : ℝ) / 64 ≤ mean indices probability := by
  have lower := mean_floor indices nonempty order error probability nonnegative pointwise
  have orderReal : (8 : ℝ) ≤ (order : ℝ) := Nat.cast_le.mpr orderLarge
  have reciprocal : (1 : ℝ) / order ≤ 1 / 8 :=
    one_div_le_one_div_of_le (by norm_num) orderReal
  have root : Real.sqrt (mean indices error) ≤ (1 : ℝ) / 32 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · nlinarith [smallError]
  linarith

/-- This is the same fixed cutoff coefficient, for any public physical width. -/
lemma four_width_div_le_cutoff (width order : Nat) (large : 1 + 4096 * width < order) :
    ((4 * width : Nat) : ℝ) / ((order - 1 : Nat) : ℝ) ≤ 1 / 1024 := by
  have denominatorNat : 0 < order - 1 := by omega
  have denominator : (0 : ℝ) < ((order - 1 : Nat) : ℝ) :=
    Nat.cast_pos.mpr denominatorNat
  have coefficientNat : 4096 * width ≤ order - 1 := by omega
  have coefficientCast : ((4096 * width : Nat) : ℝ) ≤ ((order - 1 : Nat) : ℝ) :=
    Nat.cast_le.mpr coefficientNat
  have coefficient : (4096 : ℝ) * (width : ℝ) ≤ ((order - 1 : Nat) : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using coefficientCast
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  apply (div_le_iff₀ denominator).2
  linarith only [coefficient]

/-- Half-domination of the uniform seed law retains a quarter scalar success floor. -/
lemma quarter_of_half_domination (average actual factor : ℝ)
    (floor : (39 : ℝ) / 64 ≤ average) (domination : (1 : ℝ) / 2 ≤ factor)
    (sampled : factor * average ≤ actual) : (1 : ℝ) / 4 ≤ actual := by
  have nonnegative : 0 ≤ average := by linarith
  calc
    (1 : ℝ) / 4 ≤ (1 / 2) * (39 / 64) := by norm_num
    _ ≤ (1 / 2) * average := mul_le_mul_of_nonneg_left floor (by norm_num)
    _ ≤ factor * average := mul_le_mul_of_nonneg_right domination nonnegative
    _ ≤ actual := sampled

/-- A dense remainder sampler retains four fifths with both losses bounded by one in 128. -/
lemma fourFifths_of_strong_domination {ι : Type*}
    (indices : Finset ι) (nonempty : indices.Nonempty) (order : Nat)
    (error probability : ι → ℝ)
    (nonnegative : ∀ index ∈ indices, 0 ≤ error index)
    (reciprocal : (1 : ℝ) / order ≤ 1 / 128)
    (errorPenalty : 4 * Real.sqrt (mean indices error) ≤ 1 / 128)
    (pointwise : ∀ index ∈ indices,
      (55 : ℝ) / 64 - 1 / order - 4 * Real.sqrt (error index) ≤ probability index)
    (actual factor : ℝ) (domination : (63 : ℝ) / 64 ≤ factor)
    (sampled : factor * mean indices probability ≤ actual) : (4 : ℝ) / 5 ≤ actual := by
  have lower := mean_floor indices nonempty order error probability nonnegative pointwise
  have floor : (27 : ℝ) / 32 ≤ mean indices probability := by
    linarith only [lower, reciprocal, errorPenalty]
  have positive : 0 ≤ factor := le_trans (by norm_num) domination
  exact (show (4 : ℝ) / 5 ≤ (63 / 64) * (27 / 32) by norm_num).trans
    ((mul_le_mul domination floor (by norm_num) positive).trans sampled)

end

end QuantumAlg.FiniteAverage

namespace QuantumAlg.EllipticCurve.FullRange

noncomputable section

open FiniteAverage PrimeFieldShortWeierstrass ECDLP.Measured

variable {p : Nat} {E : PrimeFieldShortWeierstrass p}

/-- The complete nonidentity-offset average satisfies the fixed generic error threshold. -/
lemma candidateOffsets_mean_exceptionalMass_le_cutoff
    (problem : FiniteCyclicDLP.KnownOrderProblem (GroupPoint E)) (width steps : Nat)
    (selected : Branch width → Fin steps → Bool)
    (addend : Branch width → Fin steps → GroupPoint E) (stepBound : steps ≤ 2 * width)
    (large : 1 + 4096 * width < problem.order) :
    mean (candidateOffsets problem) (exceptionalMass width steps selected addend) ≤
      1 / 1024 :=
  (candidateOffsets_mean_exceptionalMass_le_four_width
    problem width steps selected addend stepBound).trans
      (four_width_div_le_cutoff width problem.order large)

/-- The pointwise free-width floor implies a uniform mean floor over every candidate seed. -/
lemma candidateOffsets_mean_floor_ge
    (problem : FiniteCyclicDLP.KnownOrderProblem (GroupPoint E)) (width steps : Nat)
    (selected : Branch width → Fin steps → Bool)
    (addend : Branch width → Fin steps → GroupPoint E)
    (stepBound : steps ≤ 2 * width) (large : 1 + 4096 * width < problem.order)
    (orderLarge : 8 ≤ problem.order) (probability : GroupPoint E → ℝ)
    (pointwise : ∀ seed ∈ candidateOffsets problem,
      (55 : ℝ) / 64 - 1 / problem.order -
        4 * Real.sqrt (exceptionalMass width steps selected addend seed) ≤ probability seed) :
    (39 : ℝ) / 64 ≤ mean (candidateOffsets problem) probability := by
  have nonempty := candidateOffsets_nonempty problem (by omega)
  apply mean_floor_ge_thirtyNineSixtyFourths (candidateOffsets problem) nonempty
    problem.order orderLarge (exceptionalMass width steps selected addend) probability
  · intro seed _
    exact exceptionalMass_nonnegative width steps selected addend seed
  · exact candidateOffsets_mean_exceptionalMass_le_cutoff
      problem width steps selected addend stepBound large
  · exact pointwise

open ModuloSamplerProbe

/-- Numerical margins for a fresh offset drawn from a fixed number of random bits.
`steps` counts the additions in both streams, including any partial windows. -/
structure OffsetBounds (order bits steps : Nat) : Prop where
  orderLarge : 128 ≤ order
  dense : 63 * 2 ^ bits ≤ 64 * (order - 1)
  rare : 2 * steps * 262144 ≤ order - 1

private lemma exceptional_penalty_le {order steps : Nat}
    (positive : 0 < order - 1) (rare : 2 * steps * 262144 ≤ order - 1)
    {error : ℝ} (bound : error ≤ (2 * steps : Nat) / ((order - 1 : Nat) : ℝ)) :
    4 * Real.sqrt error ≤ 1 / 128 := by
  have denominator : (0 : ℝ) < ((order - 1 : Nat) : ℝ) := Nat.cast_pos.mpr positive
  have cap : ((2 * steps : Nat) : ℝ) * 262144 ≤ ((order - 1 : Nat) : ℝ) := by
    exact_mod_cast rare
  have small : error ≤ (1 : ℝ) / 262144 :=
    bound.trans ((div_le_iff₀ denominator).mpr (by linarith only [cap]))
  have root : Real.sqrt error ≤ (1 : ℝ) / 512 := by
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [small]⟩
  linarith only [root]

/-- The actual modulo distribution averages the pointwise floor over all nonidentity offsets. -/
lemma sampledOffset_success_four_fifths
    (problem : FiniteCyclicDLP.KnownOrderProblem (GroupPoint E))
    (bits width steps : Nat) (positive : 0 < problem.order - 1)
    (fits : problem.order - 1 ≤ 2 ^ bits) (bounds : OffsetBounds problem.order bits steps)
    (selected : Branch width → Fin steps → Bool)
    (addend : Branch width → Fin steps → GroupPoint E) (payoff : GroupPoint E → ℝ)
    (nonnegative : ∀ seed ∈ candidateOffsets problem, 0 ≤ payoff seed)
    (pointwise : ∀ seed ∈ candidateOffsets problem,
      (55 : ℝ) / 64 - 1 / problem.order -
        4 * Real.sqrt (exceptionalMass width steps selected addend seed) ≤ payoff seed) :
    (4 : ℝ) / 5 ≤ ∑ index,
      (moduloPMF (2 ^ bits) (problem.order - 1) positive fits index).toReal *
        payoff (sampledOffset problem index) := by
  have nonempty := candidateOffsets_nonempty problem (by omega)
  have reciprocal : (1 : ℝ) / problem.order ≤ 1 / 128 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast bounds.orderLarge)
  have penalty := exceptional_penalty_le positive bounds.rare
    (candidateOffsets_mean_exceptionalMass_le problem width steps selected addend)
  exact fourFifths_of_strong_domination (candidateOffsets problem) nonempty problem.order
    (exceptionalMass width steps selected addend) payoff
    (fun seed _ => exceptionalMass_nonnegative width steps selected addend seed)
    reciprocal penalty pointwise _ _
    (theta_ge_sixtyThreeSixtyFourths (2 ^ bits) _ positive fits bounds.dense)
    (sampledOffset_weighted_domination problem bits positive fits payoff nonnegative)

end

end QuantumAlg.EllipticCurve.FullRange
