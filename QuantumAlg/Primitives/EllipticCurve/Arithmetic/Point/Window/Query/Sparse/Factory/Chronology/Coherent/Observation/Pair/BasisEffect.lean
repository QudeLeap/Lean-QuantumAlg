/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Certificate
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.ReachablePair
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Same.PairColumns

/-! # The actual event effect gives the source matrix on both supported columns -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth

noncomputable section

private lemma paired_kernel_observed_weight
    {Original Returned Outcome : Type}
    [Fintype Original] [Fintype Returned] [Fintype Outcome]
    {R : Register} (original : Original) (test : NormalizedVector R)
    (start : ExecutionState Original R) (finish : ExecutionState Returned R)
    (actual : AlignedMeasuredColumn (Outcome := Outcome) start finish)
    (decision : DecidableEq Original)
    (pure : start = @ExecutionState.ofValue Original _ R decision original
      (DensityOperator.ofPure test))
    (observed : Returned → Effect R) (pullback : Original → Effect R)
    (identity : finish.effectWeight observed = start.effectWeight pullback) :
    actual.kernel.output.effectWeight observed =
      (pullback original).weight (DensityOperator.ofPure test) := by
  rw [actual.exactOutput, identity, pure]
  exact ExecutionState.effectWeight_ofValue_decision decision original _ pullback

/-- Retain the exact source coordinate while fixing one local basis label. -/
private def pairBasisEmbedding {Local Source : Register} (basis : Local.Index)
    (row : Source.Index) : (Local.prod Source).Index :=
  (basis, row)

private lemma pair_basis_embedding_injective {Local Source : Register} (basis : Local.Index) :
    Function.Injective (pairBasisEmbedding (Source := Source) basis) :=
  fun _ _ same => congrArg Prod.snd same

private lemma pair_basis_slice_matrix {Local Source : Register}
    (physical : Effect (Local.prod Source)) (basis : Local.Index) (left right : Source.Index) :
    (physical.basisSliceEffect basis).matrix left right =
      physical.matrix (pairBasisEmbedding basis left) (pairBasisEmbedding basis right) := by
  rfl

private lemma paired_source_effect_matrix {width : Nat} {Local Reference Output : Register}
    {Mask : Type} [Fintype Mask]
    (evaluate : Branch width → Output.Index) (event : Branch width → Bool)
    (physical : Effect (Local.prod ((Geometry.branchRegister width).prod Reference)))
    (basis : Local.Index) (left right : BranchIndex width Reference)
    (real : ∀ test : NormalizedVector (Local.prod ((Geometry.branchRegister width).prod Reference)),
      (∀ row, row ≠ (basis, left) ∧ row ≠ (basis, right) → test row = 0) →
      ActualPairTest Mask evaluate event (fun row => (basis, row)) left right physical test) :
    (physical.basisSliceEffect basis).matrix left right =
      (branchEffect width Output evaluate event Reference).matrix left right := by
  let Source := (Geometry.branchRegister width).prod Reference
  let embed := pairBasisEmbedding (Source := Source) basis
  let injective := pair_basis_embedding_injective (Source := Source) basis
  have measured := @actual_same_mask_entry_by_tests width _ Output Reference Mask _ evaluate event
    embed injective left right physical real
  exact (pair_basis_slice_matrix physical basis left right).trans measured

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
