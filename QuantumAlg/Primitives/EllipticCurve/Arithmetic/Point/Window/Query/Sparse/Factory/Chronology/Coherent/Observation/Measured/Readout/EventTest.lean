/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Measured.Pair.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Measured.Pair.StoreEvent

/-! # The actual observed event on a measured pair and its own recorded readout -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source ClassicalRoutines.EllipticCurve ClassicalAlgorithms.Modular
open Query.Sparse.Source.PreparedReset
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth
open QuantumFourierTransform.Semiclassical.Window.Source
open scoped BigOperators

noncomputable section

private def measured_readout_event_test
    {Original Stored History Raw Mask : Type}
    [originalFinite : Fintype Original] [returnedFinite : Fintype (Stored × History)]
    [rawFinite : Fintype Raw] [maskFinite : Fintype Mask]
    {R Output Reference : Register} {width : Nat}
    {start : ExecutionState Original R} {finish : ExecutionState (Stored × History) R}
    {original : Original} {read : Stored → Branch width} {masked : Raw → Mask}
    (observed : MeasuredPairReadout start finish original read masked)
    (decision : DecidableEq Original) (test : NormalizedVector R)
    (pure : start = @ExecutionState.ofValue Original originalFinite R decision original
      (DensityOperator.ofPure test))
    (evaluate : Branch width → Output.Index) (event : Branch width → Bool)
    (basis : BranchIndex width Reference → R.Index) (left right : BranchIndex width Reference) :=
  let measure := @test_measured_pair_from_store Original Stored History Raw Mask
    originalFinite returnedFinite rawFinite maskFinite R Output Reference width
  let actual := @measure decision original test start finish observed.measured pure
  @actual evaluate event basis left right read masked observed.frequency

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
