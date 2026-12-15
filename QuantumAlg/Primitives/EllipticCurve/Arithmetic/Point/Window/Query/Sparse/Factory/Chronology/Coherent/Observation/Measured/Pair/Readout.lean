/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Pair.Test.Fields

/-! # Bind the measured pair, its outcome records and its recorded readout -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source ClassicalRoutines.EllipticCurve ClassicalAlgorithms.Modular
open Query.Sparse.Source.PreparedReset
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth
open QuantumFourierTransform.Semiclassical.Window.Source
open scoped BigOperators

noncomputable section

private structure MeasuredPairReadout
    {Original Stored History Raw Mask Frequency : Type}
    [Fintype Original] [Fintype (Stored × History)] [Fintype Raw]
    {R : Register} (start : ExecutionState Original R)
    (finish : ExecutionState (Stored × History) R)
    (original : Original) (read : Stored → Frequency) (masked : Raw → Mask) where
  measured : AlignedMeasuredColumn (Outcome := Raw) start finish
  frequency : RecordedFrequencyIndex
    (fun raw => read (measured.kernel.record original raw).1) masked

private def measured_pair_readout
    {Original Stored History Raw Mask Frequency : Type}
    [originalFinite : Fintype Original] [returnedFinite : Fintype (Stored × History)]
    [rawFinite : Fintype Raw] {R : Register}
    {start : ExecutionState Original R} {finish : ExecutionState (Stored × History) R}
    (original : Original) (read : Stored → Frequency) {masked : Raw → Mask}
    (measured : AlignedMeasuredColumn (Outcome := Raw) start finish)
    (frequency : RecordedFrequencyIndex (fun raw => read (measured.kernel.record original raw).1)
      masked) : MeasuredPairReadout start finish original read masked :=
  @MeasuredPairReadout.mk Original Stored History Raw Mask Frequency originalFinite returnedFinite
    rawFinite R start finish original read masked measured frequency

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
