/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Reindexed.PairTest

/-! # Reindex the retained pair test at a certified pure input -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth
open scoped BigOperators

noncomputable section

private def actual_reindexed_pair_test_at_pure_input
    {Original Returned Raw Mask : Type}
    [Fintype Original] [Fintype Returned] [Fintype Raw] [Fintype Mask]
    {R Output Reference : Register} {width : Nat}
    {source : ExecutionState Original R}
    (decision : DecidableEq Original) (original : Original) (test : NormalizedVector R)
    (physical : Effect R) (kernel : MeasuredColumnBlocks Original Returned Raw source)
    (pure : source = @ExecutionState.ofValue Original _ R decision original
      (DensityOperator.ofPure test))
    (evaluate : Branch width → Output.Index) (event : Branch width → Bool)
    (basis : BranchIndex width Reference → R.Index) (left right : BranchIndex width Reference)
    (index : Raw ≃ Branch width × Mask) (readout : Returned → Branch width)
    (observesWeight : kernel.output.effectWeight
      (recordEventEffect R (event ∘ readout)) = physical.weight (DensityOperator.ofPure test))
    (frequencies : ∀ raw, readout (kernel.record original raw) = (index raw).1)
    (numerical : PairNumericalColumns Mask evaluate event basis left right
      (relabel_column_operator (kernel.operator original) index)) :
    ActualPairTest Mask evaluate event basis left right physical test := by
  subst source
  exact actual_reindexed_pair_test decision original test physical kernel evaluate event basis
    left right index readout observesWeight frequencies numerical

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
