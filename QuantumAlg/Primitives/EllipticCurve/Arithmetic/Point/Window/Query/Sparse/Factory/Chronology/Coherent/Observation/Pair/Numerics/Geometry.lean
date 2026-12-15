/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Pair.Test.Fields

/-! # Pair-test numerical geometry from one measured record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source ClassicalRoutines.EllipticCurve ClassicalAlgorithms.Modular
open Query.Sparse.Source.PreparedReset
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth
open QuantumFourierTransform.Semiclassical.Window.Source
open scoped BigOperators

noncomputable section

private def pair_numerics_geometry {width : Nat}
    {R Output Reference : Register} {Stored History Raw Mask : Type}
    (basis final : BranchIndex width Reference → R.Index)
    (weights : FiniteMaskAmplitudes Mask)
    (readout : Stored → Branch width) (phase : BranchIndex width Reference → Stored → ℂ)
    (fields : RecordedPairFields Raw (Stored × History) R)
    {masked : Raw → Mask}
    (observed : RecordedFrequencyIndex (fun raw => readout (fields.record raw).1) masked) :=
  let after := fun row (returned : Stored × History) => phase row returned.1
  let read := readout ∘ Prod.fst
  let assemble := @actual_reindexed_pair_numerical_columns width R Output Reference
    (Stored × History) Raw Mask
  let operator := @RecordedPairFields.operator Raw (Stored × History) R fields
  let record := @RecordedPairFields.record Raw (Stored × History) R fields
  let index := @RecordedFrequencyIndex.index Raw Mask (Branch width) _ _ observed
  let amplitude := @FiniteMaskAmplitudes.amplitude Mask weights
  let finite := @FiniteMaskAmplitudes.finite Mask weights
  @assemble operator record index basis final read amplitude after finite

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
