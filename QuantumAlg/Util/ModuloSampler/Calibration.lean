/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Util.ModuloSampler.Counting
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Real domination factors for finite remainder sampling -/

namespace QuantumAlg.ModuloSamplerProbe

noncomputable section

/-- Complete-block mass relative to uniform modulus-sized residues. -/
public def θ (N M : Nat) : ℝ := (covered N M : ℝ) / (N : ℝ)

public lemma theta_nonnegative (N M : Nat) : 0 ≤ θ N M := by
  unfold θ
  positivity

public lemma theta_le_one (N M : Nat) (positive : 0 < M) (fits : M ≤ N) :
    θ N M ≤ 1 := by
  have nPositive : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le positive fits)
  have coveredBound : (covered N M : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast covered_le_capacity N M
  unfold θ
  apply (div_le_iff₀ nPositive).2
  simpa only [one_mul] using coveredBound

public lemma theta_ge_half (N M : Nat) (positive : 0 < M) (fits : M ≤ N) :
    (1 : ℝ) / 2 ≤ θ N M := by
  have nPositive : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le positive fits)
  have bound : (N : ℝ) ≤ 2 * (covered N M : ℝ) := by
    exact_mod_cast capacity_le_twice_covered N M positive fits
  unfold θ
  apply (le_div_iff₀ nPositive).2
  linarith

/-- One source label per residue already yields the modulus-to-capacity density factor. -/
public lemma theta_ge_density (N M : Nat) (positive : 0 < M) (fits : M ≤ N) :
    (M : ℝ) / (N : ℝ) ≤ θ N M := by
  have coveredBound : (M : ℝ) ≤ (covered N M : ℝ) := by
    exact_mod_cast modulus_le_covered N M positive fits
  exact div_le_div_of_nonneg_right coveredBound (Nat.cast_nonneg N)

/-- The binary specialization permits any public capacity, including slack capacities. -/
public lemma binary_theta_ge_half (s M : Nat) (positive : 0 < M) (fits : M ≤ 2 ^ s) :
    (1 : ℝ) / 2 ≤ θ (2 ^ s) M :=
  theta_ge_half (2 ^ s) M positive fits

/-- A scalar density certificate supplies the stronger factor without a long remainder table. -/
public lemma theta_ge_sixtyThreeSixtyFourths (N M : Nat) (positive : 0 < M) (fits : M ≤ N)
    (density : 63 * N ≤ 64 * M) :
    (63 : ℝ) / 64 ≤ θ N M := by
  have nPositive : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le positive fits)
  have densityReal : (63 : ℝ) * (N : ℝ) ≤ 64 * (M : ℝ) := by exact_mod_cast density
  have ratio : (63 : ℝ) / 64 ≤ (M : ℝ) / (N : ℝ) := by
    apply (le_div_iff₀ nPositive).2
    linarith
  exact ratio.trans (theta_ge_density N M positive fits)

end

end QuantumAlg.ModuloSamplerProbe
