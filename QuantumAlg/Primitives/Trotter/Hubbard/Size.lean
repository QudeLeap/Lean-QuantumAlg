/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Algorithm.Unitary.Owned.Size
public import QuantumAlg.Primitives.Trotter.Hubbard.Simulation
public import QuantumAlg.Core.Base.UnitaryCircuit.Size
import all QuantumAlg.Primitives.Trotter.Hubbard.Simulation
import all QuantumAlg.Primitives.Trotter.Hubbard.Blocks
import all QuantumAlg.Primitives.Trotter.Circuit.Size
import all QuantumAlg.Components.Pauli.FermiHubbard.Plaquettes
import all QuantumAlg.Components.Pauli.FermiHubbard.Onsite
import all QuantumAlg.Components.Pauli.FermiHubbard.Model
import all QuantumAlg.Components.Pauli.Sum.Family

/-!
# Static size of the original Hubbard block construction

The bound counts all four terms per site, both terms per bond, both bonds per
matching, both matchings per plaquette and both colour blocks. Nested list
identities and sequence nodes are included, even when a coefficient vanishes.
-/

namespace QuantumAlg.FermiHubbard
noncomputable section
open scoped BigOperators

/-- A closed lattice-size ceiling for the sum of the three stored outer block bodies. -/
public def plaqPassSizeBound (L : Nat) : Nat :=
  1 + 4 * L ^ 2 * (15 * (2 * L ^ 2) + 10) +
    2 * (1 + (2 * (L / 2) ^ 2) * (14 + 8 * (15 * (2 * L ^ 2) + 10)))

private lemma bond_size_le {L : Nat} [NeZero L] (τ : ℝ) (colour : Fin 2)
    (tile : PlaquetteLabel L) (direction edge : Fin 2) (time : ℝ) :
    (bondCircuit τ colour tile direction edge time).size ≤
      1 + 2 * (15 * (2 * L ^ 2) + 10) := by
  simpa only [bondCircuit, plaquetteBondTerms, hoppingTerms, List.length_cons, List.length_nil]
    using Trotter.blockCircuit_size_le (plaquetteBondTerms τ colour tile direction edge) time

private lemma matching_size_le {L : Nat} [NeZero L] (τ : ℝ) (colour : Fin 2)
    (tile : PlaquetteLabel L) (direction : Fin 2) (time : ℝ) :
    (matchingCircuit τ colour tile direction time).size ≤
      5 + 4 * (15 * (2 * L ^ 2) + 10) := by
  have bound := Trotter.blockPass_size_le
    (fun edge : Fin 2 => bondCircuit τ colour tile direction edge time)
    (1 + 2 * (15 * (2 * L ^ 2) + 10))
    (fun edge => bond_size_le τ colour tile direction edge time)
  change (matchingCircuit τ colour tile direction time).size ≤ _ at bound
  nlinarith

private lemma plaquette_size_le {L : Nat} [NeZero L] (τ : ℝ) (colour : Fin 2)
    (tile : PlaquetteLabel L) (time : ℝ) :
    (plaquetteCircuit τ colour tile time).size ≤ 13 + 8 * (15 * (2 * L ^ 2) + 10) := by
  have bound := Trotter.blockPass_size_le
    (fun direction : Fin 2 => matchingCircuit τ colour tile direction time)
    (5 + 4 * (15 * (2 * L ^ 2) + 10))
    (fun direction => matching_size_le τ colour tile direction time)
  change (plaquetteCircuit τ colour tile time).size ≤ _ at bound
  nlinarith

private lemma colour_size_le (L : Nat) [NeZero L] (τ : ℝ) (colour : Fin 2) (time : ℝ) :
    (colourCircuit L τ colour time).size ≤
      1 + (2 * (L / 2) ^ 2) * (14 + 8 * (15 * (2 * L ^ 2) + 10)) := by
  have bound := Trotter.blockPass_size_le
    (fun index => plaquetteCircuit τ colour (plaquetteAt L index) time)
    (13 + 8 * (15 * (2 * L ^ 2) + 10))
    (fun index => plaquette_size_le τ colour (plaquetteAt L index) time)
  have bodySize : 13 + 8 * (15 * (2 * L ^ 2) + 10) + 1 =
      14 + 8 * (15 * (2 * L ^ 2) + 10) := by omega
  rw [bodySize] at bound
  exact bound

private lemma onsite_length (L : Nat) (u μ : ℝ) :
    (onsite L u μ).terms.length = 4 * L ^ 2 := by
  simp only [onsite, PauliSum.ofFamily_length, siteTerms, List.length_cons,
    List.length_nil, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  change L ^ 2 * 4 = 4 * L ^ 2
  exact Nat.mul_comm _ _

/-- All three original block bodies satisfy the independent lattice-size formula. -/
public lemma plaqCircuits_sum_size_le (L : Nat) [NeZero L] (τ u μ time : ℝ) :
    (∑ index : Fin 3, (plaqCircuits L τ u μ index time).size) ≤ plaqPassSizeBound L := by
  have onsiteBound := Trotter.blockCircuit_size_le (onsite L u μ) time
  rw [onsite_length] at onsiteBound
  have first := colour_size_le L τ 0 time
  have second := colour_size_le L τ 1 time
  simp only [plaqCircuits, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.sum_univ_zero, add_zero]
  unfold plaqPassSizeBound
  omega

/-- The actual repeated symmetric construction stores one complete body, including both visits. -/
public lemma trotterSecond_size_le (L : Nat) [NeZero L] (τ u μ time : ℝ) (r : Nat) :
    (trotterSecond L τ u μ time r).size ≤ 10 + 2 * plaqPassSizeBound L := by
  rw [trotterSecond, Trotter.secondBlocks_size]
  have bound := plaqCircuits_sum_size_le L τ u μ (time / (r : ℝ) / 2)
  omega

end
namespace PlaqSimulation

/-- The two literal block passes share the same independent geometry bound. -/
public def codeSizeLimit (L : Nat) : Nat := 12 + 2 * plaqPassSizeBound L

/-- The actual owned Hubbard simulation retains both full placed passes. -/
public lemma algorithm_codeSize_le (L : Nat) [NeZero L] (τ u μ time : ℝ) (r : Nat) :
    (UnitaryExecution.Owned.algorithm (trotterSecond L τ u μ time r)).run.code.size ≤
      codeSizeLimit L := by
  rw [UnitaryExecution.Owned.algorithm_codeSize]
  have body := trotterSecond_size_le L τ u μ time r
  unfold codeSizeLimit
  omega

end PlaqSimulation

end QuantumAlg.FermiHubbard
