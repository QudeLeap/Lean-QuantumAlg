/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Measured.Pair.EventTest

/-! # Observe the Store component of a retained measured record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth

noncomputable section

private def test_measured_pair_from_store {Original Stored History Raw Mask : Type}
    [originalFinite : Fintype Original] [returnedFinite : Fintype (Stored × History)]
    [rawFinite : Fintype Raw] [maskFinite : Fintype Mask]
    {R Output Reference : Register} {width : Nat}
    (decision : DecidableEq Original) (original : Original) (test : NormalizedVector R)
    {start : ExecutionState Original R} {finish : ExecutionState (Stored × History) R}
    (actual : AlignedMeasuredColumn (Outcome := Raw) start finish)
    (pure : start = @ExecutionState.ofValue Original originalFinite R decision original
      (DensityOperator.ofPure test))
    (evaluate : Branch width → Output.Index) (event : Branch width → Bool)
    (basis : BranchIndex width Reference → R.Index) (left right : BranchIndex width Reference)
    (read : Stored → Branch width) {masked : Raw → Mask}
    (frequency : RecordedFrequencyIndex (fun raw => read (actual.kernel.record original raw).1)
      masked) :=
  let testWith := @test_measured_pair_with_event Original (Stored × History) Raw Mask
    originalFinite returnedFinite rawFinite maskFinite R Output Reference width
  @testWith decision original test start finish actual pure evaluate event basis left right
    (fun returned => read returned.1) masked frequency

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
