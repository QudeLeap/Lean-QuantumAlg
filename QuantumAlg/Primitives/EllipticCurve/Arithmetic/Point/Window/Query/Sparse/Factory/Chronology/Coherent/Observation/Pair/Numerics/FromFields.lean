/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Numerics.Geometry

/-! # Reindex the numerical comparison using the measured record fields -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source ClassicalRoutines.EllipticCurve ClassicalAlgorithms.Modular
open Query.Sparse.Source.PreparedReset
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth
open QuantumFourierTransform.Semiclassical.Window.Source
open scoped BigOperators

noncomputable section

private def pair_numerics_from_measured_fields {width : Nat}
    {R Output Reference : Register} {Stored History Raw Mask : Type}
    (basis final : BranchIndex width Reference → R.Index)
    (evaluate : Branch width → Output.Index) (event : Branch width → Bool)
    (left right : BranchIndex width Reference)
    (weights : FiniteMaskAmplitudes Mask)
    (readout : Stored → Branch width) (phase : BranchIndex width Reference → Stored → ℂ)
    (terminal : ∀ row returned, PLift
      (phase row returned = readoutCoefficient width (readout returned) row.1))
    (fields : RecordedPairFields Raw (Stored × History) R)
    {masked : Raw → Mask}
    (observed : RecordedFrequencyIndex (fun raw => readout (fields.record raw).1) masked)
    (action : ∀ row : BranchIndex width Reference, row = left ∨ row = right → ∀ raw : Raw,
      PLift (ColumnPhaseLaw (fields.operator raw) (basis row) (final row)
        (weights.amplitude (observed.index raw).2) 1 (phase row (fields.record raw).1)))
    (fiber : SameRetainedPairFiber final evaluate left right) :=
  let plan := @pair_numerics_geometry width R Output Reference Stored History Raw Mask
  let geometry := @plan basis final weights readout phase fields masked observed
  let selection := geometry evaluate event left right
  let columns := selection (fun row allowed raw => (action row allowed raw).down)
  columns (fun row _ returned => (terminal row returned.1).down) observed.frequency
    weights.normalized fiber

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
