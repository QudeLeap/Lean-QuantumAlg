/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module

import all QuantumAlg.Core.Execution.Circuit.Effect
import all QuantumAlg.Core.Execution.Circuit.Support
import all QuantumAlg.Core.Base.Gate.Effect.Bounds
import all QuantumAlg.Core.Base.Gate.Effect.FixedInput
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Support

/-! # The same prepared Store and bank carry weighted continuation probabilities -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Factory.Prepared

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open scoped BigOperators

attribute [local instance] Classical.decEq

private lemma density_factors_on_basis {R Reference : Register}
    (density : DensityOperator (R.prod Reference)) (seed : R.Index)
    (support : ∀ basis reference, basis ≠ seed →
      density.matrix (basis, reference) (basis, reference) = 0) :
    ∀ left right : R.Index, ∀ refLeft refRight : Reference.Index,
      density.matrix (left, refLeft) (right, refRight) =
        NormalizedVector.ket seed left * density.matrix (seed, refLeft) (seed, refRight) *
          star (NormalizedVector.ket seed right) := by
  intro left right refLeft refRight
  by_cases sameLeft : left = seed
  · subst left
    by_cases sameRight : right = seed
    · subst right
      simp [NormalizedVector.ket_apply]
    · rw [DensityOperator.column_zero_of_diagonal_zero density (right, refRight)
        (support right refRight sameRight) (seed, refLeft)]
      simp [NormalizedVector.ket_apply, sameRight]
  · rw [DensityOperator.row_zero_of_diagonal_zero density (left, refLeft)
      (support left refLeft sameLeft) (right, refRight)]
    simp [NormalizedVector.ket_apply, sameLeft]

private lemma mass_mul_le_weight_of_supported_basis {R Reference : Register}
    (effect : Effect (R.prod Reference)) (density : DensityOperator (R.prod Reference))
    (seed : R.Index) (lower : ℝ)
    (support : ∀ basis reference, basis ≠ seed →
      density.matrix (basis, reference) (basis, reference) = 0)
    (bound : 0 < density.mass → ∀ reference : NormalizedVector Reference,
      lower ≤ effect.weight (DensityOperator.ofPure
        (NormalizedVector.prodTensor (NormalizedVector.ket seed) reference))) :
    density.mass * lower ≤ effect.weight density := by
  by_cases positive : 0 < density.mass
  · apply Effect.mass_mul_le_weight_of_basis_factor effect density seed lower
      (density_factors_on_basis density seed support)
    intro reference
    rw [Effect.basisSliceEffect_weight_of_pure effect seed reference
      (NormalizedVector.prodTensor (NormalizedVector.ket seed) reference) (fun _ _ => rfl)]
    exact bound positive reference
  · have zero : density.mass = 0 := le_antisymm (le_of_not_gt positive) density.mass_nonneg
    rw [zero, zero_mul]
    exact effect.weight_nonneg density

/-- Each retained basis block preserves its own subnormalized Reference contribution. -/
lemma weighted_observation_of_basis
    {pre post : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (code : Circuit (StoredWordInput.model services) pre post)
    (environment : (StoredWordInput.model services).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State pre Reference (services.HiddenState × History))
    (observed : Store post → Effect (post.register.prod Reference))
    (basis : Store pre → pre.register.Index) (payoff : Store pre → ℝ)
    (support : ∀ record label reference, label ≠ basis record.1 →
      (state.block record).matrix (label, reference) (label, reference) = 0)
    (bound : ∀ record, 0 < (state.block record).mass →
      ∀ reference : NormalizedVector Reference,
        payoff record.1 ≤ (code.execute environment Reference
          (ExecutionState.ofValue record (DensityOperator.ofPure
            (NormalizedVector.prodTensor (NormalizedVector.ket (basis record.1))
              reference)))).effectWeight (fun entry => observed entry.1)) :
    (∑ record, (state.block record).mass * payoff record.1) ≤
      (code.execute environment Reference state).effectWeight (fun entry => observed entry.1) := by
  rw [Circuit.effectWeight_execute]
  unfold ExecutionState.effectWeight
  apply Finset.sum_le_sum
  intro record _
  let pulled := code.effectPullback environment Reference (fun entry => observed entry.1) record
  change (state.block record).mass * payoff record.1 ≤ pulled.weight (state.block record)
  apply mass_mul_le_weight_of_supported_basis pulled (state.block record)
    (basis record.1) (payoff record.1) (support record)
  intro positive reference
  have actual := bound record positive reference
  rw [Circuit.effectWeight_execute, ExecutionState.effectWeight_ofValue_decision] at actual
  exact actual

/-- The same final Store observation is independent of reassociation of the actual paths. -/
lemma continuation_store_effectWeight
    {pre mid post : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (first : Circuit (StoredWordInput.model services) pre mid)
    (second : Circuit (StoredWordInput.model services) mid post)
    (environment : (StoredWordInput.model services).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State pre Reference (services.HiddenState × History))
    (observed : Store post → Effect (post.register.prod Reference)) :
    ((first.seq second).execute environment Reference state).effectWeight
        (fun record => observed record.1) =
      (second.execute environment Reference
        (first.execute environment Reference state)).effectWeight
        (fun record => observed record.1) := by
  rw [Circuit.execute_seq, State.effectWeight_mapHistory]


end

end Factory.Prepared
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
