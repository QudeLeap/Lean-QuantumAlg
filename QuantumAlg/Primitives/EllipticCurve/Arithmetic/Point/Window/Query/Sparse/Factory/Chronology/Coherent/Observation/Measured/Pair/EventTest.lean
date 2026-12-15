/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.BasisEffect
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Trace.Frequency
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.TestPureInput

/-! # Apply a measured pair test to the actual recorded event -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth

noncomputable section

private def test_measured_pair_with_event {Original Returned Raw Mask : Type}
    [originalFinite : Fintype Original] [returnedFinite : Fintype Returned]
    [rawFinite : Fintype Raw] [maskFinite : Fintype Mask]
    {R Output Reference : Register} {width : Nat}
    (decision : DecidableEq Original) (original : Original) (test : NormalizedVector R)
    {start : ExecutionState Original R} {finish : ExecutionState Returned R}
    (actual : AlignedMeasuredColumn (Outcome := Raw) start finish)
    (pure : start = @ExecutionState.ofValue Original originalFinite R decision original
      (DensityOperator.ofPure test))
    (evaluate : Branch width → Output.Index) (event : Branch width → Bool)
    (basis : BranchIndex width Reference → R.Index) (left right : BranchIndex width Reference)
    (read : Returned → Branch width) {masked : Raw → Mask}
    (frequency : RecordedFrequencyIndex (fun raw => read (actual.kernel.record original raw))
      masked)
    (pullback : Original → Effect R)
    (agrees : finish.effectWeight (recordEventEffect R (event ∘ read)) =
      start.effectWeight pullback)
    (numerical : PairNumericalColumns Mask evaluate event basis left right
      (relabel_column_operator (actual.kernel.operator original) frequency.index)) :
    ActualPairTest Mask evaluate event basis left right (pullback original) test :=
  let weight := paired_kernel_observed_weight original test start finish actual decision pure
    (recordEventEffect R (event ∘ read)) pullback agrees
  actual_reindexed_pair_test_at_pure_input decision original test (pullback original)
    actual.kernel pure evaluate event basis left right frequency.index read
    weight frequency.frequency numerical

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
