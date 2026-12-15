/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Util.ModuloSampler.Counting
public import QuantumAlg.Util.ModuloSampler.Calibration
public import QuantumAlg.Util.PMF.Uniform.Event
import all QuantumAlg.Util.ModuloSampler.Counting
import all QuantumAlg.Util.ModuloSampler.Calibration
import all QuantumAlg.Util.PMF.Uniform.Event
import Mathlib.Tactic

/-!
# Mathematical PMF pushforward by remainder

The distributions are finite uniform PMFs and their `PMF.map` pushforwards.
This module establishes a mathematical distribution law; it does not identify
that law with a random-bit or paid-remainder circuit.
-/

namespace QuantumAlg.ModuloSamplerProbe

noncomputable section

/-- The complete finite remainder map, retaining every source outcome. -/
public def remainder (M : Nat) (positive : 0 < M) {N : Nat} (u : Fin N) : Fin M :=
  ⟨u.val % M, Nat.mod_lt _ positive⟩

/-- The actual finite uniform PMF mapped by the complete mathematical remainder function. -/
public def moduloPMF (N M : Nat) (positive : 0 < M) (fits : M ≤ N) : PMF (Fin M) :=
  letI : Nonempty (Fin N) := ⟨⟨0, (lt_of_lt_of_le positive fits)⟩⟩
  (finiteUniformPMF (Fin N)).map (remainder M positive)

/-- The comparison distribution is the project's current finite uniform PMF. -/
public def targetUniform (M : Nat) (positive : 0 < M) : PMF (Fin M) :=
  letI : Nonempty (Fin M) := ⟨⟨0, positive⟩⟩
  finiteUniformPMF (Fin M)

public lemma targetUniform_apply_real (M : Nat) (positive : 0 < M) (k : Fin M) :
    (targetUniform M positive k).toReal = 1 / (M : ℝ) := by
  simp only [targetUniform, finiteUniformPMF_apply, Fintype.card_fin,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- Exact fiber-cardinality law of the complete mapped distribution. -/
public lemma moduloPMF_apply (N M : Nat) (positive : 0 < M) (fits : M ≤ N) (k : Fin M) :
    moduloPMF N M positive fits k =
      (Fintype.card (Fiber N M k) : ENNReal) / (N : ENNReal) := by
  let : Nonempty (Fin N) := ⟨⟨0, (lt_of_lt_of_le positive fits)⟩⟩
  have preimage : (remainder M positive : Fin N → Fin M) ⁻¹' {k} =
      {u : Fin N | u.val % M = k.val} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Fin.ext_iff, remainder]
  change ((finiteUniformPMF (Fin N)).map (remainder M positive)) k = _
  calc
    _ = ((finiteUniformPMF (Fin N)).map (remainder M positive)).toOuterMeasure {k} :=
      (PMF.toOuterMeasure_apply_singleton _ k).symm
    _ = (finiteUniformPMF (Fin N)).toOuterMeasure
        ((remainder M positive : Fin N → Fin M) ⁻¹' {k}) :=
      PMF.toOuterMeasure_map_apply _ _ _
    _ = (Fintype.card (Fiber N M k) : ENNReal) / (N : ENNReal) := by
      rw [preimage]
      calc
        (finiteUniformPMF (Fin N)).toOuterMeasure {u : Fin N | u.val % M = k.val} =
            (Fintype.card ↥({u : Fin N | u.val % M = k.val} : Set (Fin N)) : ENNReal) /
              (N : ENNReal) := by
          simpa only [Fintype.card_fin] using
            finiteUniformPMF_set (Fin N) {u : Fin N | u.val % M = k.val}
        _ = (Fintype.card (Fiber N M k) : ENNReal) / (N : ENNReal) := by
          apply congrArg (fun count : Nat => (count : ENNReal) / (N : ENNReal))
          exact Fintype.card_congr
            (show {u : Fin N // u.val % M = k.val} ≃ Fiber N M k from
              { toFun := fun u => ⟨u.val, u.property⟩
                invFun := fun u => ⟨u.val, u.property⟩
                left_inv := by intro u; rfl
                right_inv := by intro u; rfl })

public lemma moduloPMF_apply_real (N M : Nat) (positive : 0 < M) (fits : M ≤ N)
    (k : Fin M) :
    (moduloPMF N M positive fits k).toReal =
      (Fintype.card (Fiber N M k) : ℝ) / (N : ℝ) := by
  rw [moduloPMF_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Every residue receives at least the complete-block count divided by total source size. -/
public lemma quotient_mass_lower (N M : Nat) (positive : 0 < M) (fits : M ≤ N) (k : Fin M) :
    ((N / M : Nat) : ℝ) / (N : ℝ) ≤ (moduloPMF N M positive fits k).toReal := by
  rw [moduloPMF_apply_real]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  exact_mod_cast quotient_le_fiber_card N M k

/-- Even when only one complete block fits, each residue retains one full source-label mass. -/
public lemma single_source_mass_lower (N M : Nat) (positive : 0 < M) (fits : M ≤ N)
    (k : Fin M) :
    1 / (N : ℝ) ≤ (moduloPMF N M positive fits k).toReal := by
  rw [moduloPMF_apply_real]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  exact_mod_cast one_le_fiber_card N M positive fits k

public lemma theta_uniform_point (N M : Nat) (positive : 0 < M) (fits : M ≤ N) (k : Fin M) :
    θ N M * (targetUniform M positive k).toReal = ((N / M : Nat) : ℝ) / (N : ℝ) := by
  have nNonzero : (N : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le positive fits))
  have mNonzero : (M : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt positive)
  rw [targetUniform_apply_real]
  unfold θ covered
  push_cast
  field_simp [nNonzero, mNonzero]

/-- Pointwise domination of the complete uniform residue distribution. -/
public lemma uniform_domination (N M : Nat) (positive : 0 < M) (fits : M ≤ N) (k : Fin M) :
    θ N M * (targetUniform M positive k).toReal ≤
      (moduloPMF N M positive fits k).toReal := by
  rw [theta_uniform_point N M positive fits k]
  exact quotient_mass_lower N M positive fits k

public lemma half_uniform_domination (N M : Nat) (positive : 0 < M) (fits : M ≤ N)
    (k : Fin M) :
    (1 : ℝ) / 2 * (targetUniform M positive k).toReal ≤
      (moduloPMF N M positive fits k).toReal := by
  have massNonnegative : 0 ≤ (targetUniform M positive k).toReal := ENNReal.toReal_nonneg
  calc
    (1 : ℝ) / 2 * (targetUniform M positive k).toReal ≤
        θ N M * (targetUniform M positive k).toReal :=
      mul_le_mul_of_nonneg_right (theta_ge_half N M positive fits) massNonnegative
    _ ≤ _ := uniform_domination N M positive fits k

public lemma density_uniform_domination (N M : Nat) (positive : 0 < M) (fits : M ≤ N)
    (k : Fin M) :
    ((M : ℝ) / (N : ℝ)) * (targetUniform M positive k).toReal ≤
      (moduloPMF N M positive fits k).toReal := by
  have massNonnegative : 0 ≤ (targetUniform M positive k).toReal := ENNReal.toReal_nonneg
  calc
    ((M : ℝ) / (N : ℝ)) * (targetUniform M positive k).toReal ≤
        θ N M * (targetUniform M positive k).toReal :=
      mul_le_mul_of_nonneg_right (theta_ge_density N M positive fits) massNonnegative
    _ ≤ _ := uniform_domination N M positive fits k

/-- Domination transports any separately supplied nonnegative residue payoff. -/
public lemma weighted_domination (N M : Nat) (positive : 0 < M) (fits : M ≤ N)
    (payoff : Fin M → ℝ) (nonnegative : ∀ k, 0 ≤ payoff k) :
    θ N M * (∑ k, (targetUniform M positive k).toReal * payoff k) ≤
      ∑ k, (moduloPMF N M positive fits k).toReal * payoff k := by
  calc
    _ = ∑ k, (θ N M * (targetUniform M positive k).toReal) * payoff k := by
      simp only [Finset.mul_sum, mul_assoc]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k _present
      exact mul_le_mul_of_nonneg_right (uniform_domination N M positive fits k) (nonnegative k)

end

end QuantumAlg.ModuloSamplerProbe
