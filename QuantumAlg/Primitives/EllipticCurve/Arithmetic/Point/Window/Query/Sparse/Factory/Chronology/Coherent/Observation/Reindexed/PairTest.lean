/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.BasisEffect
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Same.PairColumns

/-! # The finite same-mask operator is the measured operator of the tested paid record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth
open scoped BigOperators

noncomputable section

private lemma record_event_after_reindex {Raw Returned Mask Frequency : Type} {R : Register}
    (record : Raw → Returned) (index : Raw ≃ Frequency × Mask)
    (readout : Returned → Frequency) (event : Frequency → Bool)
    (frequency : ∀ raw, readout (record raw) = (index raw).1)
    (tag : Frequency) (mask : Mask) :
    recordEventEffect R (event ∘ readout) (record (index.symm (tag, mask))) =
      recordEventEffect R event tag := by
  have seen := (frequency (index.symm (tag, mask))).trans
    (congrArg Prod.fst (index.apply_symm_apply (tag, mask)))
  unfold recordEventEffect
  simp only [Function.comp_apply, seen]

private def actual_reindexed_pair_test
    {Original Returned Raw Mask : Type}
    [Fintype Original] [Fintype Returned] [Fintype Raw] [Fintype Mask]
    {R Output Reference : Register} {width : Nat}
    (decision : DecidableEq Original) (original : Original) (test : NormalizedVector R)
    (physical : Effect R)
    (kernel : MeasuredColumnBlocks Original Returned Raw
      (@ExecutionState.ofValue Original _ R decision original (DensityOperator.ofPure test)))
    (evaluate : Branch width → Output.Index) (event : Branch width → Bool)
    (basis : BranchIndex width Reference → R.Index) (left right : BranchIndex width Reference)
    (index : Raw ≃ Branch width × Mask) (readout : Returned → Branch width)
    (observesWeight : kernel.output.effectWeight
      (recordEventEffect R (event ∘ readout)) = physical.weight (DensityOperator.ofPure test))
    (frequencies : ∀ raw, readout (kernel.record original raw) = (index raw).1)
    (numerical : PairNumericalColumns Mask evaluate event basis left right
      (relabel_column_operator (kernel.operator original) index)) :
    ActualPairTest Mask evaluate event basis left right physical test :=
  let actual := rename_recorded_outcomes kernel index
  let seen := record_event_after_reindex (R := R) (kernel.record original) index readout event
    frequencies
  actual_pair_test_from_recorded_kernel decision original test physical actual evaluate event
    basis left right (recordEventEffect R (event ∘ readout)) observesWeight seen numerical

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
