/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Util.EllipticCurve.CandidateOffsets
import all QuantumAlg.Util.ModuloSampler.Distribution
import all QuantumAlg.Util.Real.FiniteMean
import Mathlib.Tactic.Linarith

/-! # The same finite offset average under the actual remainder law

The scalar residues produced by the recorded sampler enumerate exactly the
original nonidentity subgroup points. Its remainder distribution dominates
the uniform average of any nonnegative conditional success on those points.
-/

namespace QuantumAlg.EllipticCurve.FullRange

noncomputable section

open PrimeFieldShortWeierstrass ECDLP.Measured FiniteAverage ModuloSamplerProbe
open scoped BigOperators

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {p : Nat} {E : PrimeFieldShortWeierstrass p}
    (problem : FiniteCyclicDLP.KnownOrderProblem (GroupPoint E))

/-- Apply the same scalar addition used by the actual sampled offset word. -/
def sampledOffset (index : Fin (problem.order - 1)) : GroupPoint E :=
  problem.generator ^ (1 + index.val)

private lemma sampledOffset_range (index : Fin (problem.order - 1)) :
    1 + index.val < orderOf problem.generator := by
  rw [← problem.order_eq_orderOf]
  have bounded := index.isLt
  omega

/-- Distinct actual sample indices represent distinct original offsets. -/
lemma sampledOffset_injective : Function.Injective (sampledOffset problem) := by
  intro left right same
  have exponents := pow_injOn_Iio_orderOf (sampledOffset_range problem left)
    (sampledOffset_range problem right) same
  exact Fin.ext (by omega)

private lemma sampledOffset_member (index : Fin (problem.order - 1)) :
    sampledOffset problem index ∈ candidateOffsets problem := by
  rw [mem_candidateOffsets]
  exact ⟨Subgroup.npow_mem_zpowers _ _,
    pow_ne_one_of_lt_orderOf (by omega) (sampledOffset_range problem index)⟩

/-- The nonidentity offsets are precisely the image of the actual scalar domain. -/
lemma sampledOffset_image :
    Finset.univ.image (sampledOffset problem) = candidateOffsets problem := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro point present
    obtain ⟨index, _, rfl⟩ := Finset.mem_image.mp present
    exact sampledOffset_member problem index
  · rw [Finset.card_image_of_injective _ (sampledOffset_injective problem),
      Finset.card_univ, Fintype.card_fin, candidateOffsets_card]

/-- The uniform mathematical mean is exactly the residue mean for this sampler. -/
lemma sampledOffset_uniform_mean (positive : 0 < problem.order - 1)
    (payoff : GroupPoint E → ℝ) :
    mean (candidateOffsets problem) payoff =
      ∑ index, (targetUniform (problem.order - 1) positive index).toReal *
        payoff (sampledOffset problem index) := by
  classical
  unfold mean
  rw [candidateOffsets_card, ← sampledOffset_image problem]
  rw [Finset.sum_image (fun _ _ _ _ same => sampledOffset_injective problem same)]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro index _
  rw [targetUniform_apply_real, one_div, div_eq_inv_mul]

/-- The paid law retains the calibrated fraction of the complete uniform mean. -/
lemma sampledOffset_weighted_domination (capacity : Nat) (positive : 0 < problem.order - 1)
    (fits : problem.order - 1 ≤ 2 ^ capacity) (payoff : GroupPoint E → ℝ)
    (nonnegative : ∀ point ∈ candidateOffsets problem, 0 ≤ payoff point) :
    θ (2 ^ capacity) (problem.order - 1) * mean (candidateOffsets problem) payoff ≤
      ∑ index, (moduloPMF (2 ^ capacity) (problem.order - 1) positive fits index).toReal *
        payoff (sampledOffset problem index) := by
  rw [sampledOffset_uniform_mean problem positive]
  exact weighted_domination (2 ^ capacity) (problem.order - 1) positive fits
    (fun index => payoff (sampledOffset problem index))
    (fun index => nonnegative _ (sampledOffset_member problem index))

/-- The `39/64` uniform mean gives a quarter under every legal actual sample capacity. -/
lemma sampledOffset_success_quarter (capacity : Nat) (positive : 0 < problem.order - 1)
    (fits : problem.order - 1 ≤ 2 ^ capacity) (payoff : GroupPoint E → ℝ)
    (nonnegative : ∀ point ∈ candidateOffsets problem, 0 ≤ payoff point)
    (uniformFloor : (39 : ℝ) / 64 ≤ mean (candidateOffsets problem) payoff) :
    (1 / 4 : ℝ) ≤
      ∑ index, (moduloPMF (2 ^ capacity) (problem.order - 1) positive fits index).toReal *
        payoff (sampledOffset problem index) := by
  have meanNonnegative := mean_nonneg _ _ nonnegative
  calc
    (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * mean (candidateOffsets problem) payoff := by linarith
    _ ≤ θ (2 ^ capacity) (problem.order - 1) * mean (candidateOffsets problem) payoff :=
      mul_le_mul_of_nonneg_right (theta_ge_half (2 ^ capacity) _ positive fits) meanNonnegative
    _ ≤ _ := sampledOffset_weighted_domination problem capacity positive fits payoff nonnegative

end

end QuantumAlg.EllipticCurve.FullRange
