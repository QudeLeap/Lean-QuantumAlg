/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.Outcome
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.First.Point
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Fiber.Path

/-! # The exact six query paths and two reset paths normalize the original word amplitude -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit.WindowLookup
open scoped BigOperators

noncomputable section

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)

private lemma complete_query_outcome_card (index : Fin 6) :
    Fintype.card (source.Outcome (services := services) index) = 2 ^ capacity := by
  let data := source.parameters index
  exact resultMeasurement_card (oracles := .empty) (services := services)
    data.physical data.sameWires data.frame.result data.output

private lemma complete_reset_outcome_card :
    Fintype.card (Call.ResetOutcome (services := services) physical.frame) = 2 ^ capacity :=
  resultMeasurement_card (oracles := .empty) (services := services)
    physical.frame.physical physical.frame.sameWires (physical.frame.words .numerator)
    physical.frame.results.output

private lemma complete_point_outcome_card :
    Fintype.card (CompletePointOutcome physical source (services := services)) =
      (2 ^ capacity) ^ 8 := by
  simp only [CompletePointOutcome, Fintype.card_prod, Fintype.card_unit, mul_one, one_mul,
    complete_query_outcome_card source, complete_reset_outcome_card physical]
  ring

private lemma original_point_amplitude_expansion (capacity : Nat) :
    let word : ℂ := NormalizedVector.invSqrt2 ^ capacity
    Inputs.originalPointWordAmplitude capacity =
      ((word * word) * word) * ((word * word) * (word * (word * word))) := rfl

private lemma eight_word_factors (word : ℂ) :
    ((word * word) * word) * ((word * word) * (word * (word * word))) = word ^ 8 := by
  ring

private lemma complex_power_norm_sq (word : ℂ) (length : Nat) :
    ‖word ^ length‖ ^ 2 = (‖word‖ ^ 2) ^ length := by
  rw [norm_pow, ← pow_mul, Nat.mul_comm length 2, pow_mul]

private lemma eight_words_norm_sq (word : ℂ) (length : Nat)
    (rate : ℝ) (single : ‖word‖ ^ 2 = rate⁻¹) :
    ‖(word ^ length) ^ 8‖ ^ 2 = ((rate ^ length) ^ 8)⁻¹ := by
  have block := (complex_power_norm_sq word length).trans
    ((congrArg (fun value : ℝ => value ^ length) single).trans (inv_pow rate length))
  exact (complex_power_norm_sq (word ^ length) 8).trans
    ((congrArg (fun value : ℝ => value ^ 8) block).trans (inv_pow (rate ^ length) 8))

private lemma original_point_amplitude_norm_sq (capacity : Nat) :
    ‖Inputs.originalPointWordAmplitude capacity‖ ^ 2 = (((2 : ℝ) ^ capacity) ^ 8)⁻¹ := by
  have power := (original_point_amplitude_expansion capacity).trans
    (eight_word_factors (NormalizedVector.invSqrt2 ^ capacity))
  have norms := congrArg (fun amplitude : ℂ => ‖amplitude‖ ^ 2) power
  have paid := eight_words_norm_sq NormalizedVector.invSqrt2 capacity 2
    NormalizedVector.norm_sq_invSqrt2
  exact norms.trans paid

private lemma chronological_point_recorded_mass :
    (∑ _outcome : CompletePointOutcome physical source (services := services),
      ‖Inputs.originalPointWordAmplitude capacity‖ ^ 2) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    complete_point_outcome_card physical source, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    original_point_amplitude_norm_sq]
  exact mul_inv_cancel₀ (by positivity)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
