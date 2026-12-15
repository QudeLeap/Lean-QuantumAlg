/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Born
import all QuantumAlg.Core.Execution.Instrument.Quadratic

/-! # A fixed physically supported pair test determines the quadratic weight of the same event -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution
open scoped BigOperators

noncomputable section

private lemma observed_sum_quadratic {Frequency Mask : Type}
    [Fintype Frequency] [Fintype Mask] {R : Register}
    (operator : Frequency → Mask → HilbertOperator R) (event : Frequency → Bool)
    (test : NormalizedVector R) :
    (∑ frequency, ∑ mask, HilbertOperator.quadraticWeight
        (recordEventEffect R event frequency).matrix ((operator frequency mask).applyVec test)) =
      HilbertOperator.quadraticWeight (recordedEventMatrix event operator) test := by
  unfold recordedEventMatrix
  rw [sum_operator_quadratic]
  apply Finset.sum_congr rfl
  intro frequency _
  rw [sum_operator_quadratic]
  apply Finset.sum_congr rfl
  intro mask _
  exact (quadratic_weight_sandwich (operator frequency mask)
    (recordEventEffect R event frequency).matrix test).symm

private lemma paired_retained_test_weight
    {Original Frequency Mask Returned : Type}
    [Fintype Original] [Fintype Frequency] [Fintype Mask] [Fintype Returned]
    [DecidableEq Returned] {R : Register}
    (chosen : DecidableEq Original) (source : Original) (test : NormalizedVector R)
    (output : ExecutionState Returned R) (pulled : Effect R)
    (record : Original → Frequency → Mask → Returned)
    (operator : Original → Frequency → Mask → HilbertOperator R)
    (observed : Returned → Effect R)
    (sameWeight : output.effectWeight observed = pulled.weight (DensityOperator.ofPure test))
    (blocks : ∀ result,
      let initial := @ExecutionState.ofValue Original _ R chosen source
        (DensityOperator.ofPure test)
      (output.block result).matrix = ∑ original, ∑ frequency, ∑ mask,
        if record original frequency mask = result then
          operator original frequency mask * (initial.block original).matrix *
            (operator original frequency mask).conjTranspose else 0) :
    HilbertOperator.quadraticWeight pulled.matrix test = ∑ frequency, ∑ mask,
      HilbertOperator.quadraticWeight (observed (record source frequency mask)).matrix
        ((operator source frequency mask).applyVec test) := by
  let initial := @ExecutionState.ofValue Original _ R chosen source (DensityOperator.ofPure test)
  let realWeight := @retained_effectWeight_two Original Frequency Mask Returned
    _ _ _ _ _ R initial output record operator blocks observed
  let pure := @initial_pure_sum_two Original Frequency Mask Returned
    _ _ _ R chosen source test record operator observed
  exact (Effect.weight_ofPure pulled test).symm.trans
    (sameWeight.symm.trans (realWeight.trans pure))

private lemma paired_return_quadratic
    {Original Frequency Mask Returned : Type}
    [Fintype Original] [Fintype Frequency] [Fintype Mask] [Fintype Returned]
    [DecidableEq Returned] {R : Register}
    (chosen : DecidableEq Original) (source : Original) (test : NormalizedVector R)
    (output : ExecutionState Returned R) (pulled : Effect R)
    (record : Original → Frequency → Mask → Returned)
    (operator : Original → Frequency → Mask → HilbertOperator R)
    (observed : Returned → Effect R) (event : Frequency → Bool)
    (actualObserved : ∀ frequency mask,
      observed (record source frequency mask) = recordEventEffect R event frequency)
    (sameWeight : output.effectWeight observed = pulled.weight (DensityOperator.ofPure test))
    (blocks : ∀ result,
      let initial := @ExecutionState.ofValue Original _ R chosen source
        (DensityOperator.ofPure test)
      (output.block result).matrix = ∑ original, ∑ frequency, ∑ mask,
        if record original frequency mask = result then
          operator original frequency mask * (initial.block original).matrix *
            (operator original frequency mask).conjTranspose else 0) :
    HilbertOperator.quadraticWeight pulled.matrix test =
      HilbertOperator.quadraticWeight (recordedEventMatrix event (operator source)) test := by
  have compared := paired_retained_test_weight chosen source test output pulled record operator
    observed sameWeight blocks
  rw [compared]
  exact (Finset.sum_congr rfl fun frequency _ => Finset.sum_congr rfl fun mask _ =>
    congrArg (fun effect : Effect R => HilbertOperator.quadraticWeight effect.matrix
      ((operator source frequency mask).applyVec test)) (actualObserved frequency mask)).trans
    (observed_sum_quadratic (operator source) event test)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
