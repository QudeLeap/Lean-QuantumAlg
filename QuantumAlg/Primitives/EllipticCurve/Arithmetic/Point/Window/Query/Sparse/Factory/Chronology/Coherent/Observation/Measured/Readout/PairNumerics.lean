/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Measured.Pair.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Numerics.FromFields

/-! # Numerical columns constructed from the measured pair and its own recorded readout -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source ClassicalRoutines.EllipticCurve ClassicalAlgorithms.Modular
open Query.Sparse.Source.PreparedReset
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth
open QuantumFourierTransform.Semiclassical.Window.Source
open scoped BigOperators

noncomputable section

private def MeasuredReadoutPairAction
    {Original Stored History Raw Mask : Type}
    [originalFinite : Fintype Original] [returnedFinite : Fintype (Stored × History)]
    [rawFinite : Fintype Raw]
    {R Reference : Register} {width : Nat}
    {start : ExecutionState Original R} {finish : ExecutionState (Stored × History) R}
    {original : Original} {read : Stored → Branch width} {masked : Raw → Mask}
    (observed : MeasuredPairReadout start finish original read masked)
    (basis final : BranchIndex width Reference → R.Index)
    (left right : BranchIndex width Reference) (weights : FiniteMaskAmplitudes Mask)
    (phase : BranchIndex width Reference → Stored → ℂ) : Type :=
  let actual := observed.measured
  let operator := actual.kernel.operator original
  let record := actual.kernel.record original
  let tag := observed.frequency.index
  ∀ row : BranchIndex width Reference, row = left ∨ row = right → ∀ raw : Raw,
    PLift (ColumnPhaseLaw (operator raw) (basis row) (final row)
      (weights.amplitude (tag raw).2) 1 (phase row (record raw).1))

private def measured_readout_pair_numerics
    {Original Stored History Raw Mask : Type}
    [originalFinite : Fintype Original] [returnedFinite : Fintype (Stored × History)]
    [rawFinite : Fintype Raw]
    {R Output Reference : Register} {width : Nat}
    {start : ExecutionState Original R} {finish : ExecutionState (Stored × History) R}
    {original : Original} {read : Stored → Branch width} {masked : Raw → Mask}
    (observed : MeasuredPairReadout start finish original read masked)
    (basis final : BranchIndex width Reference → R.Index)
    (evaluate : Branch width → Output.Index) (event : Branch width → Bool)
    (left right : BranchIndex width Reference) (weights : FiniteMaskAmplitudes Mask)
    (phase : BranchIndex width Reference → Stored → ℂ)
    (terminal : ∀ row returned, PLift
      (phase row returned = readoutCoefficient width (read returned) row.1))
    (action : @MeasuredReadoutPairAction Original Stored History Raw Mask originalFinite
      returnedFinite rawFinite R Reference width start finish original read masked observed
      basis final left right weights phase)
    (fiber : SameRetainedPairFiber final evaluate left right) :=
  let prepare := @pair_numerics_from_measured_fields width R Output Reference Stored History
    Raw Mask
  let withPhase := @prepare basis final evaluate event left right weights read phase terminal
  let fields := @recorded_kraus_entries Original (Stored × History) Raw originalFinite
    returnedFinite rawFinite R start finish observed.measured original
  @withPhase fields masked observed.frequency action fiber

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
