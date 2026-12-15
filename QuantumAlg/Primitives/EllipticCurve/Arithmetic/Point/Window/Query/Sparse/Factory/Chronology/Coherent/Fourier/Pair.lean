/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier

/-! # The original inverse row extends one actual stream and keeps the other -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma measured_paired_rows_step {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
    (ports : Ports ctx totalBits active) (stored : Store ctx) (outcome digit : Bits active)
    (source otherSource : Bits totalBits) (other : Fin 2)
    (different : other ≠ ports.stream) (otherRead : Nat) (otherWithin : otherRead ≤ totalBits)
    (input : Partner.prefixBits (active + ports.start) (by have := ports.within; omega) source =
      Partner.blockBits ports.start active
        (Partner.prefixBits ports.start (Feedback.start_bound ports) source) digit) :
    let first := retainedStreamRow ports ports.stream ports.start (Feedback.start_bound ports)
      stored source
    let second := retainedStreamRow ports other otherRead otherWithin stored otherSource
    let returned := outcomeStore active ports stored outcome
    (first * second) * measuredWindowScalar ports stored outcome digit =
      retainedStreamRow ports ports.stream (active + ports.start) (by have := ports.within; omega)
        returned source *
        retainedStreamRow ports other otherRead otherWithin returned otherSource := by
  intro first second returned
  have activeRow := measured_row_appends ports stored outcome digit source input
  have passiveRow := measured_other_stream_row ports other different otherRead otherWithin stored
    outcome otherSource
  calc
    _ = (first * measuredWindowScalar ports stored outcome digit) * second := by ac_rfl
    _ = _ := congrArg₂ (· * ·) activeRow passiveRow.symm

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
